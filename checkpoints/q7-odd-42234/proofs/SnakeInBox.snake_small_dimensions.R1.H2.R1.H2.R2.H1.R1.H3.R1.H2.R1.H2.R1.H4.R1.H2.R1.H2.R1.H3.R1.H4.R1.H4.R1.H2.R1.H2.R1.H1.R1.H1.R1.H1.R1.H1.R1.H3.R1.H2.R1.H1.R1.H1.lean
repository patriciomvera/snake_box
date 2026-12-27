import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1071986469458690250) (lf 155653) (lf 155653)) (node (lf 3422855203) (lf 3424579) (lf 3422855203) (lf 3422855203)) (node (lf 33539064422427) (lf 126456320278586) (lf 33539064422427) (lf 33539064422427)) (lf 16174948557)) (node (node (lf 647175) (lf 8855513644349823500462) (lf 647175) (lf 647175)) (node (lf 31339370061861) (lf 3539303) (lf 31339370061861) (lf 31339370061861)) (node (lf 35738356244511) (lf 16913350780) (lf 35738356244511) (lf 35738356244511)) (lf 999917878962176150)) (node (node (lf 117110136316053) (lf 16980345020) (lf 117110136316053) (lf 117110136316053)) (node (lf 3154468903) (lf 15435874309) (lf 3154468903) (lf 3154468903)) (lf 14161584323) (lf 139103053717661)) (node (node (lf 120409073868947) (lf 3195163) (lf 120409073868947) (lf 120409073868947)) (node (lf 29140480991253) (lf 14630469649) (lf 29140480991253) (lf 29140480991253)) (lf 120410416455883) (lf 59930162520101))) (node (node (node (lf 1597603) (lf 132507057873101) (lf 1597603) (lf 1597603)) (node (lf 8338730055520019054755) (lf 3342667) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 102816351084699) (lf 139650862661696) (lf 102816351084699) (lf 102816351084699)) (lf 14698602707)) (node (node (lf 139273) (lf 132507192107217) (lf 139273) (lf 139273)) (node (lf 128105521225897) (lf 3506547) (lf 128105521225897) (lf 128105521225897)) (lf 140200686117023) (lf 52233044189211)) (node (node (lf 14429659287) (lf 140203706269886) (lf 14429659287) (lf 14429659287)) (node (lf 8781505959783715651750) (lf 10200743943) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 55530505183301) (lf 14967038159)) (node (node (lf 10537361557) (lf 3260711) (lf 10537361557) (lf 10537361557)) (node (lf 828761849185206420) (lf 92369177608216) (lf 828761849185206420) (lf 828761849185206420)) (lf 6241787981) (lf 1062977070778040516))) (node (node (node (lf 1122439) (lf 8855504637150434525356) (lf 1122439) (lf 1122439)) (node (lf 125905692565667) (lf 3408215) (lf 125905692565667) (lf 125905692565667)) (node (lf 35738221977629) (lf 131955623329876) (lf 35738221977629) (lf 35738221977629)) (lf 119311307530437)) (node (node (lf 5570256915) (lf 1007699) (lf 5570256915) (lf 5570256915)) (node (lf 129204361715875) (lf 3441023) (lf 129204361715875) (lf 129204361715875)) (lf 96716463925156082222497824) (lf 122610245001371)) (node (node (lf 10330428900450345582600) (lf 3514795) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 106114751783081) (lf 14630469639) (lf 106114751783081) (lf 106114751783081)) (lf 43435608825923) (lf 14967054545)) (node (node (lf 6375596059) (lf 3309873) (lf 6375596059) (lf 6375596059)) (node (lf 104465551376534) (lf 102265856147496) (lf 104465551376534) (lf 104465551376534)) (lf 8707854109071898132676) (lf 131407277777063))) (node (node (node (lf 630829) (lf 132507192090831) (lf 630829) (lf 630829)) (node (lf 10847144907794593103878) (lf 3514795) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 139100906021021) (lf 16644784218) (lf 139100906021021) (lf 139100906021021)) (lf 47834326425623)) (node (node (lf 46732801122323) (lf 8523849851) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879686315) (lf 12080021509) (lf 11879686315) (lf 11879686315)) (lf 869299194305118384) (lf 12839492372788972978204)) (node (node (lf 32437539397651) (lf 3490067) (lf 32437539397651) (lf 32437539397651)) (node (lf 3959840787) (lf 10200743953) (lf 3959840787) (lf 3959840787)) (lf 1035945575395639430) (lf 6778806307)) (node (node (lf 1318945) (lf 3506491) (lf 1318945) (lf 1318945)) (node (lf 16711622825) (lf 116560312827956) (lf 16711622825) (lf 16711622825)) (lf 16040730831) (lf 136904835899561)))) (node (node (node (node (lf 286739) (lf 1071985919098699946) (lf 286739) (lf 286739)) (node (lf 6644097059) (lf 3227973) (lf 6644097059) (lf 6644097059)) (node (lf 94905178124558541550665754) (lf 138550948364346) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 6107603027)) (node (node (lf 9961593105864873607174) (lf 1974385) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 10920688686960707141640) (lf 3309935) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 69823216705583) (lf 139654083887216) (lf 69823216705583) (lf 69823216705583)) (lf 14564384981)) (node (node (lf 7822230218758660702340) (lf 69827243532351) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 7449468967) (lf 16107044869) (lf 7449468967) (lf 7449468967)) (lf 15235342531) (lf 69825364451415)) (node (node (lf 1286173) (lf 3522845) (lf 1286173) (lf 1286173)) (node (lf 11363464596172608782356) (lf 15435874321) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 129207314784459) (lf 1603340847750594596))) (node (node (node (lf 172037) (lf 130307900350637) (lf 172037) (lf 172037)) (node (lf 55528894275619) (lf 3457359) (lf 55528894275619) (lf 55528894275619)) (node (lf 846779546229620890) (lf 15301640264) (lf 846779546229620890) (lf 846779546229620890)) (lf 14698569875)) (node (node (lf 1187977) (lf 132507191877809) (lf 1187977) (lf 1187977)) (node (lf 8560118009301034123400) (lf 3187075) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 140200551866543) (lf 104576584825608357357961290)) (node (node (lf 14429708439) (lf 3195139) (lf 14429708439) (lf 14429708439)) (node (lf 62126769446959) (lf 12080021511) (lf 62126769446959) (lf 62126769446959)) (lf 97926681079912863791333380) (lf 17114587295)) (node (node (lf 12684894365) (lf 3424553) (lf 12684894365) (lf 12684894365)) (node (lf 12416606375) (lf 10201137176) (lf 12416606375) (lf 12416606375)) (lf 7315628109) (lf 1062977070777794724))) (node (node (node (lf 1122313) (lf 1957999) (lf 1122313) (lf 1122313)) (node (lf 125906229469349) (lf 3539287) (lf 125906229469349) (lf 125906229469349)) (node (lf 68723570810925) (lf 119861129461846) (lf 68723570810925) (lf 68723570810925)) (lf 121510599237781)) (node (node (lf 12013707411) (lf 679987) (lf 12013707411) (lf 12013707411)) (node (lf 1053937981860438178) (lf 57349) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 11806208975238511067168) (lf 999920078253801626)) (node (node (lf 101715631349911) (lf 3178765) (lf 101715631349911) (lf 101715631349911)) (node (lf 132503030833321) (lf 15435874311) (lf 132503030833321) (lf 132503030833321)) (lf 56630151028807) (lf 14832836769)) (node (node (lf 86441664369572614550798358) (lf 3424565) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 31339638497305) (lf 117659019165736) (lf 31339638497305) (lf 31339638497305)) (lf 6376005711) (lf 1071984270166999206))) (node (node (node (lf 1679505) (lf 132507192058031) (lf 1679505) (lf 1679505)) (node (lf 11745435815) (lf 3309923) (lf 11745435815) (lf 11745435815)) (node (lf 139101174472877) (lf 15705342052) (lf 139101174472877) (lf 139101174472877)) (lf 1540282755446358038)) (node (node (lf 46732801187861) (lf 8523833403) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879686309) (lf 12885426181) (lf 11879686309) (lf 11879686309)) (lf 869298094524989600) (lf 14832853149)) (node (node (lf 50031738707987) (lf 3227925) (lf 50031738707987) (lf 50031738707987)) (node (lf 12148170915) (lf 12080021521) (lf 12148170915) (lf 12148170915)) (lf 1477224663142154308) (lf 15504023779)) (node (node (lf 10625612834976808796176) (lf 3277119) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 136902151184565) (lf 126455917625396) (lf 136902151184565) (lf 136902151184565)) (lf 14966972615) (lf 1117020816129425576)))) (node (node (node (node (lf 1204357) (lf 62129722662957) (lf 1204357) (lf 1204357)) (node (lf 11476967587) (lf 3375433) (lf 11476967587) (lf 11476967587)) (node (lf 105016045559979) (lf 117660629778496) (lf 105016045559979) (lf 105016045559979)) (lf 5839151171)) (node (node (lf 1302663) (lf 62129722499121) (lf 1302663) (lf 1302663)) (node (lf 97318121824421) (lf 3441009) (lf 97318121824421) (lf 97318121824421)) (lf 12953575611) (lf 14564384921)) (node (node (lf 47830433718291) (lf 1720444884831944766) (lf 47830433718291) (lf 47830433718291)) (node (lf 12819243183) (lf 16912449541) (lf 12819243183) (lf 12819243183)) (lf 1613893) (lf 69825364418639)) (node (node (lf 6241361947) (lf 3178785) (lf 6241361947) (lf 6241361947)) (node (lf 103916265447603) (lf 16107044881) (lf 103916265447603) (lf 103916265447603)) (lf 129207314768067) (lf 130307766132963))) (node (node (node (lf 1220741) (lf 132507057823949) (lf 1220741) (lf 1220741)) (node (lf 55528894341157) (lf 3342673) (lf 55528894341157) (lf 55528894341157)) (node (lf 35738222026781) (lf 2031688) (lf 35738222026781) (lf 35738222026781)) (lf 51132995624981)) (node (node (lf 1204243) (lf 132506789224625) (lf 1204243) (lf 1204243)) (node (lf 10994520702001000833058) (lf 3416479) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9371810785588751483038) (lf 122610379350227)) (node (node (lf 13745439023113) (lf 3260675) (lf 13745439023113) (lf 13745439023113)) (node (lf 62126769446953) (lf 12885426183) (lf 62126769446953) (lf 62126769446953)) (lf 125908377182403) (lf 140202699612367)) (node (node (lf 14832607389) (lf 3162411) (lf 14832607389) (lf 14832607389)) (node (lf 12416508055) (lf 125354526933016) (lf 12416508055) (lf 12416508055)) (lf 14832738507) (lf 1612349146651181126))) (node (node (node (lf 756683911430455428) (lf 69826572574799) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8412526037914533249156) (lf 3490139) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115557187765) (lf 131955757547606) (lf 106115557187765) (lf 106115557187765)) (lf 8117540287063797563540)) (node (node (lf 14161207443) (lf 1728691) (lf 14161207443) (lf 14161207443)) (node (lf 3020251173) (lf 139269) (lf 3020251173) (lf 3020251173)) (lf 106115691421857) (lf 51133398294605)) (node (node (lf 6789122479188201341064) (lf 3293453) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8855234388183685070992) (lf 16107044871) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 56630687948871) (lf 999920078052524192)) (node (node (lf 14966595743) (lf 3178809) (lf 14966595743) (lf 14966595743)) (node (lf 12953526453) (lf 15704850472) (lf 12953526453) (lf 12953526453)) (lf 7449731147) (lf 132506789404901))) (node (node (node (lf 1417373) (lf 131407411994831) (lf 1417373) (lf 1417373)) (node (lf 127005338427555) (lf 3457381) (lf 127005338427555) (lf 127005338427555)) (node (lf 7084401006900703232156) (lf 139653278580836) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 122610110882003)) (node (node (lf 86321931657363) (lf 1711436586065690716) (lf 86321931657363) (lf 86321931657363)) (node (lf 15906218149) (lf 14227767301) (lf 15906218149) (lf 15906218149)) (lf 6644342851) (lf 139103053766861)) (node (node (lf 102815008792731) (lf 3277079) (lf 102815008792731) (lf 102815008792731)) (node (lf 1466515) (lf 12885426193) (lf 1466515) (lf 1466515)) (lf 1477224663142154248) (lf 15772475619)) (node (node (lf 12953329823) (lf 3408193) (lf 12953329823) (lf 12953329823)) (node (lf 106115288604825) (lf 138550545711156) (lf 106115288604825) (lf 106115288604825)) (lf 1712209) (lf 131407546245323)))) (node (node (node (node (lf 1335431) (lf 68726792429613) (lf 1335431) (lf 1335431)) (node (lf 12013854883) (lf 3490121) (lf 12013854883) (lf 12013854883)) (node (lf 103916399583387) (lf 15705047104) (lf 103916399583387) (lf 103916399583387)) (lf 14430150867)) (node (node (lf 1695903) (lf 13577312605488510795824) (lf 1695903) (lf 1695903)) (node (lf 128105521160359) (lf 3359091) (lf 128105521160359) (lf 128105521160359)) (lf 12953575599) (lf 136903762026649)) (node (node (lf 10268893331) (lf 140203773386943) (lf 10268893331) (lf 10268893331)) (node (lf 16040452267) (lf 139271) (lf 16040452267) (lf 16040452267)) (lf 46734412128323) (lf 14967070935)) (node (node (lf 6241361941) (lf 3227941) (lf 6241361941) (lf 6241361941)) (node (lf 101716973625493) (lf 16912449553) (lf 101716973625493) (lf 101716973625493)) (lf 1679437) (lf 130307766132933))) (node (node (node (lf 73735) (lf 139104127590605) (lf 73735) (lf 73735)) (node (lf 95119098552483) (lf 3473749) (lf 95119098552483) (lf 95119098552483)) (node (lf 68723570860085) (lf 119860995244116) (lf 68723570860085) (lf 68723570860085)) (lf 1531274456545771540)) (node (node (lf 5570207763) (lf 1085498367919390896) (lf 5570207763) (lf 5570207763)) (node (lf 102815948431523) (lf 3539325) (lf 102815948431523) (lf 102815948431523)) (lf 35738356260897) (lf 121510733439131)) (node (node (lf 84626873552489231146975240) (lf 3350935) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 91882494649641645356941328) (lf 14227767303) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 1026937276495052932) (lf 9371950412022486253726)) (node (node (lf 4228128799) (lf 3309867) (lf 4228128799) (lf 4228128799)) (node (lf 104465954128038) (lf 16644243480) (lf 104465954128038) (lf 104465954128038)) (lf 15906513101) (lf 13208364209366475784230))) (node (node (node (lf 237573) (lf 13503521126143398363182) (lf 237573) (lf 237573)) (node (lf 56627600613411) (lf 3342685) (lf 56627600613411) (lf 56627600613411)) (node (lf 103916399665325) (lf 125358956118106) (lf 103916399665325) (lf 103916399665325)) (lf 990910679573102740)) (node (node (lf 1220629) (lf 16712007864) (lf 1220629) (lf 1220629)) (node (lf 7315267629) (lf 10200743941) (lf 7315267629) (lf 7315267629)) (lf 106115557171361) (lf 68725718605853)) (node (node (lf 7969822190145161576584) (lf 3244303) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3959857203) (lf 16912449543) (lf 3959857203) (lf 3959857203)) (lf 127008023044291) (lf 120960776274080)) (node (node (lf 12819095703) (lf 3309881) (lf 12819095703) (lf 12819095703)) (node (lf 12953526441) (lf 139649252048936) (lf 12953526441) (lf 12953526441)) (lf 100949364644900102929465414) (lf 132506789404841))) (node (node (node (lf 253969) (lf 140203773452495) (lf 253969) (lf 253969)) (node (lf 1384489) (lf 3408231) (lf 1384489) (lf 1384489)) (node (lf 9298010295745849426076) (lf 138553901154406) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 122609976631447)) (node (node (lf 117108525670547) (lf 1711436585126035516) (lf 117108525670547) (lf 117108525670547)) (node (lf 3288719403) (lf 14630469637) (lf 3288719403) (lf 3288719403)) (lf 6644392003) (lf 14832803997)) (node (node (lf 120409073885339) (lf 3473689) (lf 120409073885339) (lf 120409073885339)) (node (lf 31339638579237) (lf 14227767313) (lf 31339638579237) (lf 31339638579237)) (lf 50033081278531) (lf 15772442787)) (node (node (lf 7084274890716363292816) (lf 3522881) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 9150449853405299277976) (lf 116560715481146) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 12396716465226540220432) (lf 131407411962059))))) (node (node (node (node (node (lf 286725) (lf 1071986469458690218) (lf 286725) (lf 286725)) (node (lf 6644080675) (lf 3457347) (lf 6644080675) (lf 6644080675)) (node (lf 67624059232283) (lf 15704997946) (lf 67624059232283) (lf 67624059232283)) (lf 1080978823360118928)) (node (node (lf 385055) (lf 9372026984762365821102) (lf 385055) (lf 385055)) (node (lf 26940786647049) (lf 3309933) (lf 26940786647049) (lf 26940786647049)) (node (lf 69823350956091) (lf 17047568510) (lf 69823350956091) (lf 69823350956091)) (lf 972895731106496662)) (node (node (lf 117110136348821) (lf 139104060407996) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228243499) (lf 15436128358) (lf 4228243499) (lf 4228243499)) (lf 15235326147) (lf 9298154428528259072156)) (node (node (lf 837756402579759250) (lf 3244315) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 31339638464533) (lf 14630920282) (lf 31339638464533) (lf 31339638464533)) (lf 129206509478091) (lf 55531981545509))) (node (node (node (lf 873787397950718084) (lf 132507057873069) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1351717) (lf 3490125) (lf 1351717) (lf 1351717)) (node (lf 855787295844221098) (lf 14227767368) (lf 855787295844221098) (lf 855787295844221098)) (lf 14430134467)) (node (node (lf 270353) (lf 132507192107185) (lf 270353) (lf 270353)) (node (lf 6789194545579406164104) (lf 3539315) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 12819325103) (lf 51133398278171)) (node (node (lf 10671546515) (lf 140203706269886) (lf 10671546515) (lf 10671546515)) (node (lf 1450033) (lf 10201653272) (lf 1450033) (lf 1450033)) (lf 55531042054213) (lf 17114587351)) (node (node (lf 12684861595) (lf 3309863) (lf 12684861595) (lf 12684861595)) (node (lf 846776247694688404) (lf 98966247473176) (lf 846776247694688404) (lf 846776247694688404)) (lf 7315529805) (lf 1062977070778040484))) (node (node (node (lf 1237127) (lf 9298240007368015970476) (lf 1237127) (lf 1237127)) (node (lf 125906229436579) (lf 3424599) (lf 125906229436579) (lf 125906229436579)) (node (lf 68723839311925) (lf 16644735060) (lf 68723839311925) (lf 68723839311925)) (lf 119311307530389)) (node (node (lf 82814444134824463330082835) (lf 1007667) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 129205167055019) (lf 3473791) (lf 129205167055019) (lf 129205167055019)) (lf 11806208975238779568176) (lf 120410684874907)) (node (node (lf 88520954929301) (lf 3547567) (lf 88520954929301) (lf 88520954929301)) (node (lf 132503030849705) (lf 14630838362) (lf 132503030849705) (lf 132503030849705)) (lf 47833655337027) (lf 14967054497)) (node (node (lf 4228112407) (lf 3227955) (lf 4228112407) (lf 4228112407)) (node (lf 1515577) (lf 105564391079976) (lf 1515577) (lf 1515577)) (lf 1695823) (lf 128108608413863))) (node (node (node (lf 9887797121271134814212) (lf 132507192090799) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 96218610196643) (lf 3162467) (lf 96218610196643) (lf 96218610196643)) (node (lf 106115557138605) (lf 138553095848026) (lf 106115557138605) (lf 106115557138605)) (lf 52232641372183)) (node (node (lf 29139004497941) (lf 8389615707) (lf 29139004497941) (lf 29139004497941)) (node (lf 11611234469) (lf 12080685108) (lf 11611234469) (lf 11611234469)) (lf 869299194305118368) (lf 14832853205)) (node (node (lf 50029725442067) (lf 3522835) (lf 50029725442067) (lf 50029725442067)) (node (lf 11289668610479358230546) (lf 10201735192) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 1035945575865442438) (lf 6913024067)) (node (node (lf 35736342749209) (lf 3522875) (lf 35736342749209) (lf 35736342749209)) (node (lf 16711622809) (lf 117659824472116) (lf 16711622809) (lf 16711622809)) (lf 13893198023) (lf 136905372803241)))) (node (node (node (node (lf 548883) (lf 1941613) (lf 548883) (lf 548883)) (node (lf 3422904355) (lf 3342661) (lf 3422904355) (lf 3422904355)) (node (lf 94905178124558541550600218) (lf 139650460008506) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 5704933443)) (node (node (lf 1302673) (lf 62129856946257) (lf 1302673) (lf 1302673)) (node (lf 10920724715757726105608) (lf 3342703) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 69823216705567) (lf 16913465468) (lf 69823216705567) (lf 69823216705567)) (lf 136903762043093)) (node (node (lf 7822230220957683957892) (lf 69826438225983) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7449600047) (lf 16107217008) (lf 7449600047) (lf 7449600047)) (lf 14161633475) (lf 52232909938719)) (node (node (lf 2214830107) (lf 3408159) (lf 2214830107) (lf 2214830107)) (node (lf 11363446580124630417428) (lf 15436226662) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 120410416439491) (lf 1603336999258325028))) (node (node (node (lf 303109) (lf 139104127639757) (lf 303109) (lf 303109)) (node (lf 29140078370853) (lf 3178833) (lf 29140078370853) (lf 29140078370853)) (node (lf 855786745484361882) (lf 15435874376) (lf 855786745484361882) (lf 855786745484361882)) (lf 8043744303020015894674)) (node (node (lf 1319057) (lf 132507057856721) (lf 1319057) (lf 1319057)) (node (lf 8560118009301034107016) (lf 3219847) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 140200551866527) (lf 104576584825608357357961242)) (node (node (lf 7895918115861830975622) (lf 3219847) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35737416605737) (lf 12080701492) (lf 35737416605737) (lf 35737416605737)) (lf 97926681115943859833552900) (lf 122610245099727)) (node (node (lf 14832378013) (lf 3457321) (lf 14832378013) (lf 14832378013)) (node (lf 12416606359) (lf 116558433779736) (lf 12416606359) (lf 12416606359)) (lf 100344827939109294114947140) (lf 1892455))) (node (node (node (lf 40134926082057) (lf 69826572574823) (lf 40134926082057) (lf 40134926082057)) (node (lf 125906229502117) (lf 3359067) (lf 125906229502117) (lf 125906229502117)) (node (lf 68723570810909) (lf 125358687682646) (lf 68723570810909) (lf 68723570810909)) (lf 119311307415701)) (node (node (lf 14161191059) (lf 1666398938913718322) (lf 14161191059) (lf 14161191059)) (node (lf 1053944579064430763) (lf 1105925) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 11806208974138999439392) (lf 990912328639266970)) (node (node (lf 101715631349909) (lf 3195149) (lf 101715631349909) (lf 101715631349909)) (node (lf 132504104607917) (lf 15436144742) (lf 132504104607917) (lf 132504104607917)) (lf 56630687899719) (lf 14832771233)) (node (node (lf 10805829787) (lf 3473717) (lf 10805829787) (lf 10805829787)) (node (lf 35737953443865) (lf 119858042454056) (lf 35737953443865) (lf 35737953443865)) (lf 7449747535) (lf 1044962122311188646))) (node (node (node (lf 1286277) (lf 140203907735759) (lf 1286277) (lf 1286277)) (node (lf 127005338443943) (lf 3375461) (lf 127005338443943) (lf 127005338443943)) (node (lf 139101174472861) (lf 131956697071716) (lf 139101174472861) (lf 139101174472861)) (lf 1540278906820018198)) (node (node (lf 83417800140907063963435012) (lf 8255135803) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12685025453) (lf 12885991488) (lf 12685025453) (lf 12685025453)) (lf 1597507) (lf 121510733455565)) (node (node (lf 10404224882845128286226) (lf 3277077) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12148170899) (lf 12080783412) (lf 12148170899) (lf 12148170899)) (lf 12101424440460528091144) (lf 15772459235)) (node (node (lf 88521357631641) (lf 3309887) (lf 88521357631641) (lf 88521357631641)) (node (lf 101716973658265) (lf 15704948788) (lf 101716973658265) (lf 101716973658265)) (lf 16040714439) (lf 1117024664621465768)))) (node (node (node (node (lf 1335429) (lf 68727060930637) (lf 1335429) (lf 1335429)) (node (lf 12013838499) (lf 3408201) (lf 12013838499) (lf 12013838499)) (node (lf 105016045559963) (lf 119859653066816) (lf 105016045559963) (lf 105016045559963)) (lf 5839151123)) (node (node (lf 1433735) (lf 1657386792662171728) (lf 1433735) (lf 1433735)) (node (lf 101716168335525) (lf 3457393) (lf 101716168335525) (lf 101716168335525)) (lf 106115691405487) (lf 136903762043033)) (node (node (lf 47830836387863) (lf 14093884496544365527102) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040468655) (lf 16912523388) (lf 16040468655) (lf 16040468655)) (lf 42336097181763) (lf 69825364418591)) (node (node (lf 2214830101) (lf 3211553) (lf 2214830101) (lf 2214830101)) (node (lf 101716973740197) (lf 16107315312) (lf 101716973740197) (lf 101716973740197)) (lf 981897982156300482) (lf 128108474425541))) (node (node (node (lf 1351813) (lf 132507057823917) (lf 1351813) (lf 1351813)) (node (lf 88253503491431971867082756) (lf 3375445) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 68723839311931) (lf 16912449608) (lf 68723839311931) (lf 68723839311931)) (lf 46734814781461)) (node (node (lf 1543675923) (lf 1085498367919587536) (lf 1543675923) (lf 1543675923)) (node (lf 1342097980676988962) (lf 3441021) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 1581121) (lf 122610379350219)) (node (node (lf 31337759301653) (lf 3285391) (lf 31337759301653) (lf 31337759301653)) (node (lf 91880723694654925561987088) (lf 12886007872) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 125908377247941) (lf 140202699612319)) (node (node (lf 8117414157133615939732) (lf 3195179) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12819259559) (lf 126454038577176) (lf 12819259559) (lf 12819259559)) (lf 15906480331) (lf 1612349146651181094))) (node (node (node (lf 237585) (lf 69826572574767) (lf 237585) (lf 237585)) (node (lf 8412526040113556504708) (lf 3178845) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115557187757) (lf 16644751446) (lf 106115557187757) (lf 106115557187757)) (lf 990910679573217428)) (node (node (lf 12013756563) (lf 15168323762) (lf 12013756563) (lf 12013756563)) (node (lf 7315234859) (lf 1187845) (lf 7315234859) (lf 7315234859)) (lf 106115691389105) (lf 68725718605909)) (node (node (lf 7969714099905612644488) (lf 3326221) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8855301943827497320592) (lf 16107233392) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 98530627489893313900199942) (lf 122060556402848)) (node (node (lf 10671579287) (lf 3211577) (lf 10671579287) (lf 10671579287)) (node (lf 12416622761) (lf 131952670539816) (lf 12416622761) (lf 12416622761)) (lf 6375989319) (lf 136904835916005))) (node (node (node (lf 1679517) (lf 131407411994799) (lf 1679517) (lf 1679517)) (node (lf 15503515811) (lf 3506533) (lf 15503515811) (lf 15503515811)) (node (lf 9298023808194401697964) (lf 15705358438) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 119311441748167)) (node (node (lf 99516071190675) (lf 1711436586065690684) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906349229) (lf 14228168788) (lf 15906349229) (lf 15906349229)) (lf 5033746499) (lf 139103053766813)) (node (node (lf 120407194837147) (lf 3375385) (lf 120407194837147) (lf 120407194837147)) (node (lf 12550824099) (lf 12886089792) (lf 12550824099) (lf 12550824099)) (lf 1477224663142137864) (lf 15504007363)) (node (node (lf 10805813401) (lf 3440961) (lf 10805813401) (lf 10805813401)) (node (lf 136902151184553) (lf 139650057355316) (lf 136902151184553) (lf 136902151184553)) (lf 62127843434569) (lf 131407546245291)))) (node (node (node (node (lf 1597575) (lf 13429734148748914294828) (lf 1597575) (lf 1597575)) (node (lf 15235080355) (lf 3539273) (lf 15235080355) (lf 15235080355)) (node (lf 105015911276715) (lf 131954281152576) (lf 105015911276715) (lf 105015911276715)) (lf 14698586323)) (node (node (lf 1695919) (lf 1657386792661942320) (lf 1695919) (lf 1695919)) (node (lf 101716705222821) (lf 3391859) (lf 101716705222821) (lf 101716705222821)) (lf 12953575583) (lf 16711884953)) (node (node (lf 118207768879251) (lf 17114710238) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819226791) (lf 1187847) (lf 12819226791) (lf 12819226791)) (lf 55530505150531) (lf 14967070927)) (node (node (lf 6241624093) (lf 3309861) (lf 6241624093) (lf 6241624093)) (node (lf 103915996881045) (lf 16912621692) (lf 103915996881045) (lf 103915996881045)) (lf 5167996997) (lf 130307766132901))) (node (node (node (lf 188423) (lf 139104127590573) (lf 188423) (lf 188423)) (node (lf 99517145063587) (lf 3490133) (lf 99517145063587) (lf 99517145063587)) (node (lf 68723570860077) (lf 125358553464916) (lf 68723570860077) (lf 68723570860077)) (lf 1531270608053633044)) (node (node (lf 1812127763) (lf 1085498367650955440) (lf 1812127763) (lf 1812127763)) (node (lf 129204227498147) (lf 3359103) (lf 129204227498147) (lf 129204227498147)) (lf 35738356228145) (lf 121510733373595)) (node (node (lf 10330428900450345598996) (lf 3416479) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 97318524526761) (lf 14228185172) (lf 97318524526761) (lf 97318524526761)) (lf 8412670172895966150788) (lf 14967087321)) (node (node (lf 6375612447) (lf 3178801) (lf 6375612447) (lf 6375612447)) (node (lf 104465954128022) (lf 138548666662936) (lf 104465954128022) (lf 104465954128022)) (lf 14832738501) (lf 128108608643271))) (node (node (node (lf 368645) (lf 13503584176538181550126) (lf 368645) (lf 368645)) (node (lf 56628003282983) (lf 3211615) (lf 56628003282983) (lf 56628003282983)) (node (lf 103916399665309) (lf 126458467762266) (lf 103916399665309) (lf 103916399665309)) (lf 1761367)) (node (node (lf 29138736029715) (lf 16711876792) (lf 29138736029715) (lf 29138736029715)) (node (lf 4094009381) (lf 10201636888) (lf 4094009381) (lf 4094009381)) (lf 106115557105825) (lf 68725718556749)) (node (node (lf 7969822190145161560200) (lf 3260687) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3557187619) (lf 16912539772) (lf 3557187619) (lf 3557187619)) (lf 127008023109831) (lf 1859683)) (node (node (lf 14966579351) (lf 3359035) (lf 14966579351) (lf 14966579351)) (node (lf 12953526425) (lf 102266661453876) (lf 12953526425) (lf 12953526425)) (lf 14027448523) (lf 136904835915945))) (node (node (node (lf 385041) (lf 140203773452463) (lf 385041) (lf 385041)) (node (lf 26940786663461) (lf 3424615) (lf 26940786663461) (lf 26940786663461)) (node (lf 9298023808193998979228) (lf 139653412798566) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 118211661586583)) (node (node (lf 117110136283283) (lf 139104127525053) (lf 117110136283283) (lf 117110136283283)) (node (lf 3288719399) (lf 14630821978) (lf 3288719399) (lf 3288719399)) (lf 97322144410151951708749891) (lf 16980353229)) (node (node (lf 102815008776339) (lf 3490073) (lf 102815008776339) (lf 102815008776339)) (node (lf 31339638579221) (lf 14228267092) (lf 31339638579221) (lf 31339638579221)) (lf 1486230763086635074) (lf 8634112179769926238370)) (node (node (lf 1335331) (lf 3547567) (lf 1335331) (lf 1335331)) (node (lf 1531963) (lf 117660227125306) (lf 1531963) (lf 1531963)) (lf 14027448525) (lf 131407411962027))))) (node (node (node (node (node (lf 155655) (lf 1071986469458493610) (lf 155655) (lf 155655)) (node (lf 2886000675) (lf 3490115) (lf 2886000675) (lf 2886000675)) (node (lf 32439015923739) (lf 131953878499386) (lf 32439015923739) (lf 32439015923739)) (lf 1728595)) (node (node (lf 647199) (lf 9372026984762097385646) (lf 647199) (lf 647199)) (node (lf 89462576903014139050622984) (lf 3342701) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 69823350956079) (lf 16644964464) (lf 69823350956079) (lf 69823350956079)) (lf 999917878962077846)) (node (node (lf 6641530511650192507012) (lf 139104060407996) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449468971) (lf 1916933) (lf 7449468971) (lf 7449468971)) (lf 13624729795) (lf 1826911)) (node (node (lf 981871590655615122) (lf 3277083) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 93089501971846011145191444) (lf 15301640209) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 120410282221763) (lf 59930162274341))) (node (node (node (lf 1089541) (lf 139104127639781) (lf 1089541) (lf 1089541)) (node (lf 29139809902627) (lf 3359055) (lf 29139809902627) (lf 29139809902627)) (node (lf 855787295844221082) (lf 14362001480) (lf 855787295844221082) (lf 855787295844221082)) (lf 14430134419)) (node (node (lf 401425) (lf 132507192074449) (lf 401425) (lf 401425)) (node (lf 8560081976655523119240) (lf 3252619) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 12819325087) (lf 51133398212635)) (node (node (lf 118208171532435) (lf 3162371) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737416622121) (lf 11274616839) (lf 35737416622121) (lf 35737416622121)) (lf 55531042086981) (lf 14967038111)) (node (node (lf 14832345243) (lf 3375401) (lf 14832345243) (lf 14832345243)) (node (lf 846777897163456660) (lf 102264782405656) (lf 846777897163456660) (lf 846777897163456660)) (lf 6241755205) (lf 1044961022799544484))) (node (node (node (lf 1368199) (lf 9298226494919463764140) (lf 1368199) (lf 1368199)) (node (lf 99517413531813) (lf 3473751) (lf 99517413531813) (lf 99517413531813)) (node (lf 68723839311917) (lf 138552693194836) (lf 68723839311917) (lf 68723839311917)) (lf 121510330785989)) (node (node (lf 10134659219) (lf 811091) (lf 10134659219) (lf 10134659219)) (node (lf 129205167022243) (lf 3506559) (lf 129205167022243) (lf 129205167022243)) (lf 11806208975238779568160) (lf 999920078253867210)) (node (node (lf 101715094462613) (lf 3383707) (lf 101715094462613) (lf 101715094462613)) (node (lf 132504104607919) (lf 15301640199) (lf 132504104607919) (lf 132504104607919)) (lf 56629748359235) (lf 14966988961)) (node (node (lf 6375596055) (lf 3375413) (lf 6375596055) (lf 6375596055)) (node (lf 35737953542185) (lf 11274879016) (lf 35737953542185) (lf 35737953542185)) (lf 5436465227) (lf 131407143297191))) (node (node (node (lf 1286289) (lf 140203907735783) (lf 1286289) (lf 1286289)) (node (lf 11342766243) (lf 3195235) (lf 11342766243) (lf 11342766243)) (node (lf 106115557138589) (lf 139652607492186) (lf 106115557138589) (lf 106115557138589)) (lf 1540282755446358086)) (node (node (lf 46731190542357) (lf 8389615675) (lf 46731190542357) (lf 46731190542357)) (node (lf 12684992683) (lf 12482723845) (lf 12684992683) (lf 12684992683)) (lf 869299194305052832) (lf 14832853197)) (node (node (lf 50031738724379) (lf 3178773) (lf 50031738724379) (lf 50031738724379)) (node (lf 1482931) (lf 11274616849) (lf 1482931) (lf 1482931)) (lf 44535120453701) (lf 6913024035)) (node (node (lf 35736342732825) (lf 3178813) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115288703145) (lf 119858847760436) (lf 106115288703145) (lf 106115288703145)) (lf 14966972619) (lf 1117024664621465828)))) (node (node (node (node (lf 548899) (lf 68727060930661) (lf 548899) (lf 548899)) (node (lf 6644129827) (lf 3211591) (lf 6644129827) (lf 6644129827)) (node (lf 94905178115550791936065562) (lf 12885491776) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 5704933395)) (node (node (lf 1433745) (lf 62129856946225) (lf 1433745) (lf 1433745)) (node (lf 10920724719606218145800) (lf 3375473) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 11732417495893935505438) (lf 17047683198) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 119311441764505)) (node (node (lf 7822230220957885309060) (lf 1720444884832075870) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11879702699) (lf 2031621) (lf 11879702699) (lf 11879702699)) (lf 15235375299) (lf 69825364451407)) (node (node (lf 1946378261) (lf 3440927) (lf 1946378261) (lf 1946378261)) (node (lf 11363464594523139899412) (lf 1916945) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 129206509461699) (lf 13134568224772871192612))) (node (node (node (lf 565253) (lf 139104127639725) (lf 565253) (lf 565253)) (node (lf 55528357437477) (lf 3211601) (lf 55528357437477) (lf 55528357437477)) (node (lf 1548349) (lf 1917000) (lf 1548349) (lf 1548349)) (lf 1744981)) (node (node (lf 1450129) (lf 132507057856689) (lf 1450129) (lf 1450129)) (node (lf 1400875) (lf 3375485) (lf 1400875) (lf 1400875)) (lf 17114325167) (lf 104576584816600607743361050)) (node (node (lf 1253401) (lf 3227907) (lf 1253401) (lf 1253401)) (node (lf 62125695672361) (lf 12482723847) (lf 62125695672361) (lf 62125695672361)) (lf 117111747289283) (lf 140202699612375)) (node (node (lf 12684861589) (lf 3506473) (lf 12684861589) (lf 12684861589)) (node (lf 12819308711) (lf 117657945423896) (lf 12819308711) (lf 12819308711)) (lf 14027432139) (lf 61029808365639))) (node (node (node (lf 79790579942186610048679940) (lf 62129856897103) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 6641602578041397330052) (lf 3391835) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 95507501207548606221221916) (lf 126458199326806) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 121510330671253)) (node (node (lf 10403111059) (lf 1859795) (lf 10403111059) (lf 10403111059)) (node (lf 1053944579064422562) (lf 1089543) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 106115691421881) (lf 999919527894007962)) (node (node (lf 119307280490633) (lf 3244301) (lf 119307280490633) (lf 119307280490633)) (node (lf 132504104607913) (lf 1916935) (lf 132504104607913) (lf 132504104607913)) (lf 56630151012419) (lf 14564335777)) (node (node (lf 10805829783) (lf 3506485) (lf 10805829783) (lf 10805829783)) (node (lf 1405154423310975000) (lf 125355600674856) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 5302214727) (lf 1071984270166769830))) (node (node (node (lf 1417349) (lf 140203907735727) (lf 1417349) (lf 1417349)) (node (lf 15503532199) (lf 3391845) (lf 15503532199) (lf 15503532199)) (node (lf 139100905971885) (lf 16644866148) (lf 139100905971885) (lf 139100905971885)) (lf 1540282755446259734)) (node (node (lf 83418980732527781374738436) (lf 2072701) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 15906250925) (lf 589829) (lf 15906250925) (lf 15906250925)) (lf 4765294659) (lf 139103053766869)) (node (node (lf 10404368998033204142098) (lf 3162391) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1532083) (lf 12482723857) (lf 1532083) (lf 1532083)) (lf 12101424440460528091144) (lf 15369789635)) (node (node (lf 10805829789) (lf 3350935) (lf 10805829789) (lf 10805829789)) (node (lf 136901614280873) (lf 131953475846196) (lf 136901614280873) (lf 136901614280873)) (lf 16040845519) (lf 1117024664621449384)))) (node (node (node (node (lf 1597573) (lf 68727060930605) (lf 1597573) (lf 1597573)) (node (lf 15235063971) (lf 3424585) (lf 15235063971) (lf 15235063971)) (node (lf 103916399648939) (lf 125357211287616) (lf 103916399648939) (lf 103916399648939)) (lf 6107586627)) (node (node (lf 1695879) (lf 1657386792662171696) (lf 1695879) (lf 1695879)) (node (lf 128104447402149) (lf 3482023) (lf 128104447402149) (lf 128104447402149)) (lf 106115691405471) (lf 16711885013)) (node (node (lf 10256524826167014998022) (lf 1720444884026638398) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11745452199) (lf 17046683653) (lf 11745452199) (lf 11745452199)) (lf 46734143692867) (lf 12913148743045081579550)) (node (node (lf 6241394717) (lf 3277089) (lf 6241394717) (lf 6241394717)) (node (lf 103916265447589) (lf 2031633) (lf 103916265447589) (lf 103916265447589)) (lf 1053955576194228418) (lf 128108474425509))) (node (node (node (lf 1613957) (lf 139104396091597) (lf 1613957) (lf 1613957)) (node (lf 88255274378863047984037892) (lf 3391829) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 33539064504365) (lf 17046683720) (lf 33539064504365) (lf 33539064504365)) (lf 51132995510293)) (node (node (lf 1812111379) (lf 1085498367919587504) (lf 1812111379) (lf 1812111379)) (node (lf 102816082665643) (lf 3473789) (lf 102816082665643) (lf 102816082665643)) (lf 35738356260921) (lf 122610379350171)) (node (node (lf 18143619768329) (lf 3293443) (lf 18143619768329) (lf 18143619768329)) (node (lf 91882494582086001678942224) (lf 589831) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 954875284410613892) (lf 140202699579599)) (node (node (lf 1302559) (lf 3244331) (lf 1302559) (lf 1302559)) (node (lf 12819259543) (lf 15704719384) (lf 12819259543) (lf 12819259543)) (lf 14027432133) (lf 1612345298024710182))) (node (node (node (lf 368657) (lf 69826438291535) (lf 368657) (lf 368657)) (node (lf 8412526040113757855876) (lf 3195229) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115557187741) (lf 138552827412566) (lf 106115557187741) (lf 106115557187741)) (lf 972894631594852500)) (node (node (lf 14161240211) (lf 136904835801273) (lf 14161240211) (lf 14161240211)) (node (lf 3288703013) (lf 1089553) (lf 3288703013) (lf 3288703013)) (lf 106115691323553) (lf 51133398294557)) (node (node (lf 7969822190145161576596) (lf 3162383) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8855301943827497287824) (lf 2031623) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 118211393151171) (lf 122060556337312)) (node (node (lf 12819095707) (lf 3227961) (lf 12819095707) (lf 12819095707)) (node (lf 12416622745) (lf 16644374568) (lf 12416622745) (lf 12416622745)) (lf 7449731143) (lf 128108608659625))) (node (node (node (lf 1679533) (lf 140203773485263) (lf 1679533) (lf 1679533)) (node (lf 15503581351) (lf 3539301) (lf 15503581351) (lf 15503581351)) (node (lf 9298023808194401697948) (lf 131956831289446) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 119311441748119)) (node (node (lf 117108257235091) (lf 1711436586065559612) (lf 117108257235091) (lf 117108257235091)) (node (lf 8707709976289488486564) (lf 14362001413) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 5570617411) (lf 14832804045)) (node (node (lf 102814874558611) (lf 3408153) (lf 102814874558611) (lf 102814874558611)) (node (lf 12550824083) (lf 589841) (lf 12550824083) (lf 12550824083)) (lf 1663051) (lf 15504007331)) (node (node (lf 12953329821) (lf 3473729) (lf 12953329821) (lf 12953329821)) (node (lf 136902151184537) (lf 105565599039546) (lf 136902151184537) (lf 136902151184537)) (lf 62127843418185) (lf 130307900334283)))) (node (node (node (node (lf 1335443) (lf 132507057873125) (lf 1335443) (lf 1335443)) (node (lf 12013887651) (lf 3162443) (lf 12013887651) (lf 12013887651)) (node (lf 105015911276699) (lf 16644571200) (lf 105015911276699) (lf 105015911276699)) (lf 14295916739)) (node (node (lf 927837191354318982) (lf 1657386792527724592) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 128104984289445) (lf 3424627) (lf 128104984289445) (lf 128104984289445)) (lf 17114341567) (lf 1117012018962530456)) (node (node (lf 10671562903) (lf 17114710206) (lf 10671562903) (lf 10671562903)) (node (lf 16040452263) (lf 1105937) (lf 16040452263) (lf 16040452263)) (lf 55531042021443) (lf 17114587355)) (node (node (lf 85837127663781805736280084) (lf 3211559) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 846777897163571364) (lf 17046683665) (lf 846777897163571364) (lf 846777897163571364)) (lf 7315497035) (lf 128108474179749))) (node (node (node (lf 319495) (lf 9298240007368016167116) (lf 319495) (lf 319495)) (node (lf 125905424130211) (lf 3539285) (lf 125905424130211) (lf 125905424130211)) (node (lf 68723570860061) (lf 126458065109076) (lf 68723570860061) (lf 68723570860061)) (lf 12544200348022960848916)) (node (node (lf 5570224147) (lf 1085497268139327664) (lf 5570224147) (lf 5570224147)) (node (lf 129205167038635) (lf 3383707) (lf 129205167038635) (lf 129205167038635)) (lf 35738356162593) (lf 122610245066955)) (node (node (lf 10330428896601853558792) (lf 3449251) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106114751783085) (lf 14362001415) (lf 106114751783085) (lf 106114751783085)) (lf 1026937276964839556) (lf 14967087313)) (node (node (lf 2080595991) (lf 3211569) (lf 2080595991) (lf 2080595991)) (node (lf 101167016493206) (lf 139648178307096) (lf 101167016493206) (lf 101167016493206)) (lf 15906480325) (lf 128108608643239))) (node (node (node (lf 368669) (lf 132507192090855) (lf 368669) (lf 368669)) (node (lf 56628003266595) (lf 3318163) (lf 56628003266595) (lf 56628003266595)) (node (lf 139100906021045) (lf 15705260122) (lf 139100906021045) (lf 139100906021045)) (lf 52232641470535)) (node (node (lf 46730922074131) (lf 136904768684216) (lf 46730922074131) (lf 46730922074131)) (node (lf 7315234853) (lf 11274616837) (lf 7315234853) (lf 7315234853)) (lf 106115288670369) (lf 68725718556701)) (node (node (lf 1269787) (lf 3293455) (lf 1269787) (lf 1269787)) (node (lf 3557187603) (lf 17046683655) (lf 3557187603) (lf 3557187603)) (lf 963883583311200390) (lf 6913040483)) (node (node (lf 14966841503) (lf 3391803) (lf 14966841503) (lf 14966841503)) (node (lf 16711688377) (lf 105565196386356) (lf 16711688377) (lf 16711688377)) (lf 14027448519) (lf 136905372803301))) (node (node (node (lf 647185) (lf 9372026984762366017742) (lf 647185) (lf 647185)) (node (lf 31338833174565) (lf 3457383) (lf 31338833174565) (lf 31338833174565)) (node (lf 1564735) (lf 16108044400) (lf 1564735) (lf 1564735)) (lf 122609976533143)) (node (node (lf 99516339658901) (lf 16980476124) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228259887) (lf 15301640197) (lf 4228259887) (lf 4228259887)) (lf 13356277955) (lf 16980353181)) (node (node (lf 120407194820755) (lf 3522841) (lf 120407194820755) (lf 120407194820755)) (node (lf 33538661834789) (lf 14362001425) (lf 33538661834789) (lf 33538661834789)) (lf 1486237360290627659) (lf 1876069)) (node (node (lf 2617548835) (lf 3359043) (lf 2617548835) (lf 2617548835)) (node (lf 34638710399003) (lf 119859250413626) (lf 34638710399003) (lf 34638710399003)) (lf 132505178595533) (lf 131407411765419))))) (node (node (node (node (node (lf 286727) (lf 1062978719843958954) (lf 286727) (lf 286727)) (node (lf 3422871587) (lf 3195205) (lf 3422871587) (lf 3422871587)) (node (lf 94905178124558541550665770) (lf 16644522042) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 5839167571)) (node (node (lf 647215) (lf 9372022478413690945710) (lf 647215) (lf 647215)) (node (lf 10920724719606218145828) (lf 3285391) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 69823350956063) (lf 138554572243056) (lf 69823350956063) (lf 69823350956063)) (lf 999917328870719638)) (node (node (lf 7822122132367603810436) (lf 2089087) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4228243495) (lf 1917061) (lf 4228243495) (lf 4228243495)) (lf 14161600707) (lf 52232909938767)) (node (node (lf 981886983818403986) (lf 3375389) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 11363464596172608782372) (lf 15302008932) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 129206375243971) (lf 1603340847750594628))) (node (node (node (lf 73733) (lf 130307900350669) (lf 73733) (lf 73733)) (node (lf 55528088969251) (lf 3440975) (lf 55528088969251) (lf 55528088969251)) (node (lf 855787295844155546) (lf 14630469704) (lf 855787295844155546) (lf 855787295844155546)) (lf 14698569923)) (node (node (lf 663569) (lf 132507192074417) (lf 663569) (lf 663569)) (node (lf 8560118005452542083208) (lf 3449251) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 17114325179) (lf 52232909905947)) (node (node (lf 14429642899) (lf 3187075) (lf 14429642899) (lf 14429642899)) (node (lf 62125695688745) (lf 11275395112) (lf 62125695688745) (lf 62125695688745)) (lf 97926090784102505085681668) (lf 17114587343)) (node (node (lf 10805813397) (lf 3408169) (lf 10805813397) (lf 10805813397)) (node (lf 12819308723) (lf 105563317338136) (lf 12819308723) (lf 12819308723)) (lf 7315497029) (lf 1062975421309026468))) (node (node (node (lf 1630343) (lf 9298240007367613317292) (lf 1630343) (lf 1630343)) (node (lf 125905692598437) (lf 3490135) (lf 125905692598437) (lf 125905692598437)) (node (lf 68723839311901) (lf 139652204838996) (lf 68723839311901) (lf 68723839311901)) (lf 121510599237829)) (node (node (lf 10403094675) (lf 811059) (lf 10403094675) (lf 10403094675)) (node (lf 837765199746654370) (lf 3539327) (lf 837765199746654370) (lf 837765199746654370)) (lf 11806208975238779502624) (lf 999920078253867162)) (node (node (lf 119307280507029) (lf 3211529) (lf 119307280507029) (lf 119307280507029)) (node (lf 106114751766697) (lf 15301927012) (lf 106114751766697) (lf 106114751766697)) (lf 47834058006599) (lf 14832836817)) (node (node (lf 6375858207) (lf 3391797) (lf 6375858207) (lf 6375858207)) (node (lf 35737953542169) (lf 116559507521576) (lf 35737953542169) (lf 35737953542169)) (lf 5436465223) (lf 1071984270166999238))) (node (node (node (lf 1417361) (lf 132507192058063) (lf 1417361) (lf 1417361)) (node (lf 127004935774371) (lf 3228003) (lf 127004935774371) (lf 127004935774371)) (node (lf 139101174472885) (lf 126459138850916) (lf 139101174472885) (lf 139101174472885)) (lf 12617996332616565440534)) (node (node (lf 46732801155093) (lf 8523833435) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906218155) (lf 12483338298) (lf 15906218155) (lf 15906218155)) (lf 869299194036617376) (lf 16980353243)) (node (node (lf 50031738740763) (lf 3195157) (lf 50031738740763) (lf 50031738740763)) (node (lf 12550840499) (lf 11275477032) (lf 12550840499) (lf 12550840499)) (lf 44535120453641) (lf 13060754226330580041762)) (node (node (lf 10625473221738958618640) (lf 3277117) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 106115288703129) (lf 125356405981236) (lf 106115288703129) (lf 106115288703129)) (lf 16040714443) (lf 1080992019110461608)))) (node (node (node (node (lf 9518817198302440767492) (lf 62129722662989) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11208532131) (lf 3227975) (lf 11208532131) (lf 11208532131)) (node (lf 94905178124557991190806554) (lf 116561118134336) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 6107619411)) (node (node (lf 1695889) (lf 62129856716849) (lf 1695889) (lf 1695889)) (node (lf 10920724719606218129416) (lf 3408241) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 11732696719070832476190) (lf 139654889193596) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 16711885015)) (node (node (lf 1237015) (lf 1720444884832075838) (lf 1237015) (lf 1237015)) (node (lf 11879702695) (lf 2031749) (lf 11879702695) (lf 11879702695)) (lf 8338874188302428700867) (lf 69825364451359)) (node (node (lf 4093878299) (lf 3522847) (lf 4093878299) (lf 4093878299)) (node (lf 11363464596172608667668) (lf 1917073) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 129207314800843) (lf 1603340847750348836))) (node (node (node (lf 1122437) (lf 139104396091621) (lf 1122437) (lf 1122437)) (node (lf 55528894308389) (lf 3244369) (lf 55528894308389) (lf 55528894308389)) (node (lf 35738222026805) (lf 16107044936) (lf 35738222026805) (lf 35738222026805)) (lf 51132995625029)) (node (node (lf 1712273) (lf 132507057660081) (lf 1712273) (lf 1712273)) (node (lf 32438747488291) (lf 3391869) (lf 32438747488291) (lf 32438747488291)) (lf 17114325151) (lf 104576584825607806998102042)) (node (node (lf 18143619768341) (lf 3252619) (lf 18143619768341) (lf 18143619768341)) (node (lf 62126769446957) (lf 12483354682) (lf 62126769446957) (lf 62126769446957)) (lf 125907840311491) (lf 122610245099679)) (node (node (lf 14832345237) (lf 3522857) (lf 14832345237) (lf 14832345237)) (node (lf 12819308695) (lf 119856968712216) (lf 12819308695) (lf 12819308695)) (lf 13758980293) (lf 61029808365607))) (node (node (node (lf 684626317392527492) (lf 62129856897071) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8412490009117514285188) (lf 3440987) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 95509714816837451367415836) (lf 15705227350) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 990910679573217476)) (node (node (lf 12013723795) (lf 1859763) (lf 12013723795) (lf 12013723795)) (node (lf 1417261) (lf 1106053) (lf 1417261) (lf 1417261)) (lf 106115691421873) (lf 1810525)) (node (node (lf 119309428007061) (lf 3260685) (lf 119309428007061) (lf 119309428007061)) (node (lf 7084346957107568115856) (lf 1917063) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 56630687883331) (lf 122060556402896)) (node (node (lf 12819112095) (lf 3522869) (lf 12819112095) (lf 12819112095)) (node (lf 1405158271937216536) (lf 126455112319016) (lf 1405158271937216536) (lf 1405158271937216536)) (lf 6375989323) (lf 1071983720075411622))) (node (node (node (lf 1679493) (lf 140203773485287) (lf 1679493) (lf 1679493)) (node (lf 11745419427) (lf 3424613) (lf 11745419427) (lf 11745419427)) (node (lf 139100905971869) (lf 138553766936676) (lf 139100905971869) (lf 139100905971869)) (lf 12617996332616565440534)) (node (node (lf 83418980840616371454885892) (lf 68726792364093) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12684992677) (lf 1089608) (lf 12684992677) (lf 12684992677)) (lf 5033730115) (lf 121510733455517)) (node (node (lf 87421711769747) (lf 3211543) (lf 87421711769747) (lf 87421711769747)) (node (lf 1466531) (lf 12483436602) (lf 1466531) (lf 1466531)) (lf 1477220814650114056) (lf 15369789603)) (node (node (lf 10805829785) (lf 3375425) (lf 10805829785) (lf 10805829785)) (node (lf 136901614280857) (lf 16644472884) (lf 136901614280857) (lf 136901614280857)) (lf 8781650092566125297862) (lf 131407546245347)))) (node (node (node (node (lf 1204359) (lf 68726792429645) (lf 1204359) (lf 1204359)) (node (lf 11476983971) (lf 3457353) (lf 11476983971) (lf 11476983971)) (node (lf 103916399648923) (lf 126456722931776) (lf 103916399648923) (lf 103916399648923)) (lf 6107586579)) (node (node (lf 1433759) (lf 13577312605488510795824) (lf 1433759) (lf 1433759)) (node (lf 128104984289447) (lf 3506545) (lf 128104984289447) (lf 128104984289447)) (lf 140200686117051) (lf 14564368537)) (node (node (lf 10256777031044682629126) (lf 14093884496544365527102) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12819226795) (lf 17046741118) (lf 12819226795) (lf 12819226795)) (lf 55530236715075) (lf 12913288357382577569822)) (node (node (lf 4093878293) (lf 3178789) (lf 4093878293) (lf 4093878293)) (node (lf 103916265447573) (lf 2031761) (lf 103916265447573) (lf 103916265447573)) (lf 1053962173398221003) (lf 130307497681093))) (node (node (node (lf 1105927) (lf 139104396091565) (lf 1105927) (lf 1105927)) (node (lf 88255274414894044026257412) (lf 3424597) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 33539064504349) (lf 117661971955796) (lf 33539064504349) (lf 33539064504349)) (lf 1531274456545771588)) (node (node (lf 3422724115) (lf 8892402629997261095088) (lf 3422724115) (lf 3422724115)) (node (lf 129204361732267) (lf 3506557) (lf 129204361732267) (lf 129204361732267)) (lf 35738356260913) (lf 121510733439179)) (node (node (lf 31338296188951) (lf 3326211) (lf 31338296188951) (lf 31338296188951)) (node (lf 91882494649641645491191824) (lf 1105992) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 1026932878448541828) (lf 140202699579551)) (node (node (lf 2214846491) (lf 3260715) (lf 2214846491) (lf 2214846491)) (node (lf 12819161239) (lf 131951596797976) (lf 12819161239) (lf 12819161239)) (lf 14832771277) (lf 1612349146650951718))) (node (node (node (lf 630801) (lf 69826438291503) (lf 630801) (lf 630801)) (node (lf 1368103) (lf 3277149) (lf 1368103) (lf 1368103)) (node (lf 139101174472891) (lf 139652339056726) (lf 139101174472891) (lf 139101174472891)) (lf 990909030104334484)) (node (node (lf 7748434236364146507923) (lf 16712007896) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094042157) (lf 1187973) (lf 4094042157) (lf 4094042157)) (lf 106115557171377) (lf 68725718605901)) (node (node (lf 7969822186296669536392) (lf 3211535) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1466419) (lf 2031751) (lf 1466419) (lf 1466419)) (lf 127007486173379) (lf 122060287901856)) (node (node (lf 14966579355) (lf 3277113) (lf 14966579355) (lf 14966579355)) (node (lf 16711622837) (lf 138549740404776) (lf 16711622837) (lf 16711622837)) (lf 7449862223) (lf 136905372803303))) (node (node (node (lf 918828892453732484) (lf 140203773485231) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8486285992611741450374) (lf 3359079) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 9298023808194401632412) (lf 16644882534) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 122609976631495)) (node (node (lf 99516339626131) (lf 14020088513050138345532) (lf 99516339626131) (lf 99516339626131)) (node (lf 1433647) (lf 14362386518) (lf 1433647) (lf 1433647)) (lf 6644359235) (lf 16980353237)) (node (node (lf 120407060603027) (lf 3424537) (lf 120407060603027) (lf 120407060603027)) (node (lf 1482805) (lf 1187912) (lf 1482805) (lf 1482805)) (lf 50032947060803) (lf 15772442819)) (node (node (lf 12953329817) (lf 3506497) (lf 12953329817) (lf 12953329817)) (node (lf 136901614182553) (lf 12482838586) (lf 136901614182553) (lf 136901614182553)) (lf 12396576851988690042896) (lf 130307900137643)))) (node (node (node (node (lf 1597587) (lf 139104396091627) (lf 1597587) (lf 1597587)) (node (lf 15235113123) (lf 3195211) (lf 15235113123) (lf 15235113123)) (node (lf 105015911211163) (lf 138551351017536) (lf 105015911211163) (lf 105015911211163)) (lf 14295916691)) (node (node (lf 1187857) (lf 132507192107241) (lf 1187857) (lf 1187857)) (node (lf 128105521160357) (lf 3473779) (lf 128105521160357) (lf 128105521160357)) (lf 140200686117039) (lf 1794139)) (node (node (lf 118208171548823) (lf 17114579134) (lf 118208171548823) (lf 118208171548823)) (node (lf 16040583343) (lf 1187975) (lf 16040583343) (lf 16040583343)) (lf 46734412161093) (lf 14967070879)) (node (node (lf 10805813403) (lf 3227943) (lf 10805813403) (lf 10805813403)) (node (lf 846777897163571348) (lf 17046839422) (lf 846777897163571348) (lf 846777897163571348)) (lf 5436448837) (lf 130307497435301))) (node (node (node (lf 581639) (lf 9298240007368016167084) (lf 581639) (lf 581639)) (node (lf 99517413499043) (lf 3359063) (lf 99517413499043) (lf 99517413499043)) (node (lf 35738221977645) (lf 15705210964) (lf 35738221977645) (lf 35738221977645)) (lf 1531274456545656852)) (node (node (lf 3422773267) (lf 1007715) (lf 3422773267) (lf 3422773267)) (node (lf 102816082649251) (lf 3408255) (lf 102816082649251) (lf 102816082649251)) (lf 35738221944865) (lf 122610245066907)) (node (node (lf 10330428900450345598984) (lf 3482023) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 132503030849709) (lf 14362402902) (lf 132503030849709) (lf 132503030849709)) (lf 1630279) (lf 14967087265)) (node (node (lf 4228112411) (lf 3244337) (lf 4228112411) (lf 4228112411)) (node (lf 104465954029718) (lf 98967321215016) (lf 104465954029718) (lf 104465954029718)) (lf 15906611405) (lf 131407277777095))) (node (node (node (lf 630813) (lf 140203907735787) (lf 630813) (lf 630813)) (node (lf 10846892702916925472774) (lf 3342687) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 139100906021037) (lf 131956025983066) (lf 139100906021037) (lf 139100906021037)) (lf 52232641470487)) (node (node (lf 46731190509587) (lf 136904768684216) (lf 46731190509587) (lf 46731190509587)) (node (lf 7315365933) (lf 11275378728) (lf 7315365933) (lf 7315365933)) (lf 7121298999747529801888) (lf 12839352759550854397980)) (node (node (lf 32437673631771) (lf 3326223) (lf 32437673631771) (lf 32437673631771)) (node (lf 3959840803) (lf 17046757502) (lf 3959840803) (lf 3959840803)) (lf 1035941177349128326) (lf 6778806339)) (node (node (lf 8191210140627843104918) (lf 3440955) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12416524441) (lf 12080185396) (lf 12416524441) (lf 12416524441)) (lf 14966989007) (lf 132506789388457))) (node (node (node (lf 385031) (lf 9372026984762366017710) (lf 385031) (lf 385031)) (node (lf 22542605918217) (lf 3506535) (lf 22542605918217) (lf 22542605918217)) (node (lf 35738356244527) (lf 2031850) (lf 35738356244527) (lf 35738356244527)) (lf 999917878962176198)) (node (node (lf 117108525703317) (lf 16980476092) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449485359) (lf 15301910628) (lf 7449485359) (lf 7449485359)) (lf 13624713411) (lf 139103053717709)) (node (node (lf 120409073901723) (lf 3162395) (lf 120409073901723) (lf 120409073901723)) (node (lf 33538661834773) (lf 14362484822) (lf 33538661834773) (lf 33538661834773)) (lf 113813212455107) (lf 59930162520133)) (node (node (lf 2885984291) (lf 3391811) (lf 2885984291) (lf 2885984291)) (node (lf 33539064487963) (lf 125356808634426) (lf 33539064487963) (lf 33539064487963)) (lf 16174948559) (lf 129207851638955))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x36fe2b78add0a9609b45804dbd8bfe22e26ddc53300ed36de0168029139a250451d8db715ba0f8446d869515e236e6303863a9b6f271c49d89a70056009c1454db586ca0f5c1dd4db3886623d26d8c93f135536be46589c5157a2a626d6c72b0b1e1b326d5c45719a536a6391891e9b4f14b43274da5907601da6d1c7db1b430fcc46c4d9f8e0a24326cec8651239366e2ac86869b331bfc47e4d9795622aba6cac93b155e23d26c8cd571389362657a8b0d000604dc0de805900022b2408b896f125626040b58d891b222b726c9c68b11b536460158029004e1a3c6c68ae106b20e2c6c7c9c71276269c1454d8d87ae236a678ccf11575362e34787230eae1a0434286230bba157a692c02d005234926c4c3e11b0f1a3c46d4d858c321a0a6bfc36507a20eea6a5c6190d121c8c3404ca584920e72499c34d09d10ac642487c8800704dc0de810f0562000c499499f8c3635fa001cadd04ae07840ae8ad3159600ac0148b0d07c2347c1de83bf15c20d5c468836d1a9611f4572899f071e271c49d8a13194a2c0400188e911d62c545828af9095a333c6c1c5910d99329601680270fb6329429f8d818ade2bb24cfcad3004a10b421c842f16222ba447f890109d216fc1a3892f8dfa01da001c05915a200ac014800300022b241c789c5128a276c51f84070602097c4ce899f125624bc4c0895902da34b40444d7f8dc61b1a4e7c943139d35f634788d69af7251455d890e934311a403b493385622b7412b8137037a043c02c8ad100060004564811712da25bc4b88927125624cc4c88981134205ac0b6825f11d60c1c1808d7915c20d646a489c5128a276c203842f03d135e61b283d3077935de31d8d75928228ea6b9ca6d0f1535c63c58d6f8c7635b65388a95147135ae31d838b1ad328ec6b3ca61139935965098d63956228d26b0c90f1abf355c5084d5d87da23726adccdb1395356641788fe9aaf2af455d4d558e5a1a1a6a9c5490f6135463ae878a99eb240421488ff0dfa16fc67a4d4b959600941b8836f0045350e56880031592022413089591a7f2a944cf438587ba2362158c2b104ae04dc0de810f00b22b440158029004e00045648d4b161a347c5708385051e26944d3894512762aec4e38d4315ca05ac1b68d3f13020f042e1892b08fa129c4ab8b1501120c2448788c30715350e68f8d4915c112f61ac838a870b095c02c8ad10006000456482fb070a350c13084bd0112255c49589811a8305ac475816c870b095c6a082fb1a3e2b8402c8ad1000600045648d4304c212f40448957125626040b583591a7a0e146a7c4071a5325144ed44bd9a3e2b842e18d4f15d212fc69f8ae506b212f41c288bf1182251451f8a771a5134fe1b68d4d078112f62e18d4f15d212fc25e8d1f15c20d641c28abd1a7d350e02c8001133a24ac4c0816b02da23ac6a14d4f95a62b2c1ee83bf0936126404e4d4d95a62b2c25284a30139352e1588257026e06f408780590056009c0008ac9022e25bc495898102d605b44758b0d1a3e2b846a489c71276269c6a1828e9a930d646a3c02b00520e2a6a2c3dd11b5350e12b8d1f15c20d6469e8385128a34fc6a0c47d097a0efc1ee8ae89a7b0c8c0f08d3c9a7f0c8c0f089db080e34f621684bf15d20f742744d3b8ade34e669989ac9a6f1f4c46b4d358ade34ce4a08a189a57209447f4d298aa219942eb87b0941f245c4dbca43154e2b02202c3e911b110065528a0e856306f418082b10802101412b8137021e016c02c8ad10006000456489b702da34a457a8d2b070a251451f8d2d1a63022469389569a5f2bb42a5856e9a5b183c38385510cc90e160158029138a0e145708d1f161934ae180805b00062b241308d27133934a6180805b00060004564865b022e25bc693c92b13660aca692c6090c75346601680271a31348e3048af09a43119c27449b78602016c0018985126626dc1594d1f86ca0f5c1de4d1d8d1e346e3eb88d69a3315bc2e385728563016c02c8003000205ac1588985150e26da68bc35908720e1a68acabd14ed344e2dd80769a23148c3c54d0f8eba1e22686c69b11b5342e231807699df16c46774d098c321a2c3404d078f4a1e8c2de883300ed34163d287a30b7a14d267cc5eb19f1340e43d85eb01393406162880899ff099c3ed87ca99fb0c7c433809c99f721744044cf9863e027267bc5b319eb0b9c03b4cf394ee33c655e89a499df16cc47e4ced91a2105c3634ceb8ede234a674c86b1235339e54a8a7c99cb088c3d34ce389561cdc4914ce18c3e234a66fc1810d8d3376253842499b724fc5384cd98a4618da66bccc5147d3356253892299a70db42124cd18836234a667c7330e6202723fdc7fb123933363b888d2999724a40074cc9927628d431c4cc781c218e2662c945146532b600782311959330e3148627004533063788076997f11846554cbd9006202417985b300ed32ee253842299730db42114cb792ae252e031892b129532d649380e1124b24940074cb38eee16444034cb181d232be0078cad80c624945548948995720b441580769953163c39886c4994f0d9c2288424994b233c6494ca3901a328622188f2993f003c04489291556255a64ec9570111326e49e8ab29933140c27f8800992f188c3128022992b04843414c9384da1f2a648c031018e06840c1808b00ed) (ReplayFast.packedGroup 6 0xa3c23e8d3d081126ae02c810f022612fc50c8ae907ba009c0158d7f1a3e34bc23e849d04ae251458a8a771c062b741458de515d912f6015802912ea25e449d893f138e26ac50b8dbf0979286601580290d2a2bc45648ae11b8a28e451d893f128229c44e6838f071610b4221842f06ae231c5888ae515a600b4015802519ea23fc48081a5101616fc03b878d10762bf225fcd19199e07846c68ae1005a00ac014802711b6235c1f08aed15ba12fc14789a7135a24ec4a089c7146a28641c78573088617c458887590d9e1bdc31f8af0897f00ac01484bf06620e3c58489cb0fae1f7449f8b0115fa29c46ff4de5805a009c4d289ad128a250455d8a191a872444331856e9a33333c0138029028225e449f8a17135600b401588db07c22bb456e8d190ade0a2c14783250a96350a25cc8cf100501660878af500b21a3c25c8b1511ce2be46efc6211bc936065808dff15f9016657a8df300b134961e188da80b32bd43478059199f35145744059821e000402c8af489732b4c56587230d0a235c48f891b19f21efc0e78d8a80b312e45788aed1a4a00b40148027146628d44a2893b149625d450981410ade15cc0f0853f0be21a1434187590e0a1c6430286cf00b112e60158029004e186468486830e0a236c6c0893f12f2272c0a08d4b162a377c25c838f199d360630c86830a7e00b40138a171b01377e29f8dde9c1313f42af4ddf805a009c6ef4d4187ae2372692c02d00523492667c3d715c1279622e8902935f060421549a9906201da4c0c467120125fe4a189ae889f21544864403954e26a202dce0511e901663558af880072aec4a28a6b0f15000608781bd000600044c08b0d02ba333c5748d4112fe249c4f28d3502ba333c57488c300b601640158029004e05044ba8977127624f44e389f307162b846da847d098a10b42018ae5089e2b444708b149c0f35bc688400180022c326ffc02d005635426fac83111790a4641a8de08003000c4c0810f000211f46da8ae105222ba41ee8dc9077e2b941fe88d91bea0f246fd8add128a29dc6ff4e0599362722148c47d02ba0f1c6fa842d07fa334c57240019302000c0de810f05220f0c0008b151a6a2ba424e8dfb1b6a0efc4a28ae114ee0f2446c8dff15b934d61e1802d004e0f1c1e58ae115ba347c13688d916022bb46ff854b1a6a29fa6b0cc9b146d000608781bd0006260414883c31ac22ba46fd894514ee2aec0008ae107922b74701c8d91b461f8c3f08b0115da2c2457e854b1c03212c69dc75d0f6100060878d1f04ae23646ff8add15da06f4016802b004e244400086631a760a226ffc25704da1f845808aed15fa152c6fec75d0f6937ee1e18a111a5e2b841e48db715b934be5358a11134a00b401580271a3e095c46c8db715ba0a246978b010fa61f5c5768afd161215cc448878e9a5f00b40138d2e9b6f00b40138da31a5e2c026b0c3c3005a009c1e383cb15c22b7468f826d11b22c043f18aed1612152c4258d610add337634a8dc515e10ffe3ae884b0f650a460158029004e05044bc893f1356285c6df8ae11bea10b41488b1519ba2ba41ee849d09c20efc19182571b6e2362148c027005205044bc893f1356285c6df8ae11bea25d449d89c700560a4457483dd1b922b941ff838a9b9312446e44dc184da1f226dfc02d0056009c68f8257051636fc5764cdd82ba10b45688ae5085e2b245704ad186da3372148c027005205044b98945157625dc49e89f305212b2668f82571b810a46264800180b22b440008ac91222243c388870905fe0a426fcc879123537de1368d78897b12f45704df5805600a40138141071e35266f3897493032c3402c81bd00022b2408b896f125626040b58af5000635246f9c3c31b0d37c618d809c998b331455d4d498052009c0a089751276271c6a48ae11bdf1a3c6c64ded9bce27c26f5c5cb121937a61f488da9bcf2ac44e34d258c7634943028af91bcb1c643404de3942629b65588a6c9bc320dc03b497b94c225ea6efc91115da34d45624ddd9096243a6edcaa912fd375648885d7121d370e3678d89885a24024abc36708490a46044816d12ae04de5558980800706f40878137000636246e18290999f333c24e84911b572c544748ae4999f2b4c5658dab1622238c47288e115f22b9458a836d0856247c1e08315199d36ae5698acb1b562b9447488eb162a2c1457c891d123e21dc6674d4180b200046a04dd1805a00ac013828b15da2b742b7854b1b462c026e7c80d1a1d372e6ea89c49b6f0a5c6e74cfd8fae09da148cae903c20164568800103d22644493897f02d6372c5868291162200ac6db8dc11a2e2b82148c02b00520a4457083591ba10a465698acb0932126c04e802508ce0d941e884e9073a0ef4174820f0522093c1a88277105e17fc3e88cfd1165372e574802b00522c341ee8db509c62b842168dca9bb319942ea890c9baf21444864dd5928a2aec4884dd3869a139a6e8cdb70715373e1428adc9b9b11742124dcb9b6e0e3a6e4c36d0775370e6c48003026e0574087802b00522c346e18b111b822b846db8443071d371e4d584c3127e27d26e2c02d005236e26e1c10f005600a46db8dc115c20e2c1c7835706b210b45728cf595a6009467a4dc1805a00ac01480271a3e0f5c46d869515e22bb4303863b146a24ec4d38a130516)) (q (ReplayFast.packedGroup 6 0x3c2e4258b8f199a2e2a784c97f051d3c1e1f181589e0b1bdc49f4d018ef23402781c42d101623fa780ceef11a53b7e1178d0e927f3b7c391893e9df31a4c70d4ef390922432768c27b11293b3e3e98884998b202c3c34c9781ce0e2a49fcb9f1de63b7c5bd87050d9e1cec38c8b830c122e5c46d88d7192e2e2c6c68b6b198a24fc1f08b66927f2e2c5c3875d045e2ddc2918d1114e224fc51c863d01ce3b3a662c8e70c121f745c9884b07c62d8c0738cc50c7139e65608a7b954e29ea64bc8d70c12023c58f8ad70fb61f4c5bb8b67170e39e44058b8f0ee23be41ab88d31cee325c40382c516de0d647684ef98c12236c46b8b770fb62d9c3e98b871cf2202c47f842d07863be47688eff845e0e1c6ad8d109df3202c46d83c30f0223fc2168d8d16d60e1c4e289451df139e673c822f1da13bf65628d750c6d39e62918e790f1d3bee09083db02b13be64738a4b15322aec35488cb121a15d43ad884910022e3a77bc84b17162e3c77ac77110013bce76f806900ca1c643814ef180ce2b5c109824c9ddf007400f877a9ddb29045588a9a9dd7039c774c3d716d5335e303854b0a46199466b86369d873b0c5c74edf8e763b7a773c3651dcb1da44694edf972e3b7c46d4ee3885a23d276fcb7f16f61c143678edf1d9d25064a08a3b1d553b8630387d316ee2e2c2a58dd19ba23aaa76fcd8d16d60f0c30380e71d5628cc51a8945127628fc4d383dd07c22dcc5b388d71db6199276ec22f071d3b6e76b8b8b0fa61f5c5bb8b8717263b66025822f1b553b5e2a58b769dab08bc6a84ed386620a32768cd8d16d53b3e1f18b629d9b0364073839f16d53b2e04580651d9303540c24ec781162c7c068812a9d8b129c2384ec3815e02b442f881f11713b0619888949d7f043c6da4ebd8e3a1d5275dc6070c6d3ae610a88d29d6f02b40548eb587c239ba759c62903053ac6382884912353abe1f083bc9d5b0fb446c4eab8c0e18e2754c2730f9d3a9e13987ca9d4b1b9c48049f98b2a1b324a1c94313f133f65b98b671d4e0364111808d163e019456b812d07963a941b2810f073a10b468f83bb04ae11f446c8ea9026a0a3434a8331020e2e4c00e8cfc9d530f2c0a0828309813a9e1118e2c9d4b04f40258b769937326c5374ea387ae0d941ce4e95815a02a474a4ea18a421e1a74fc5170a8615ba74ec61112493a6e0328ad7073a0e941b581069d332c6c569809f01ba03946574e978d162ddc2918b7a9997003c4ce8929955624a2495c92b0a3a332a65bccb701113a561f082aa9d27181c5bf4e9181c60e226dcc0e71b713a3e12b87b29d1b088c4058d0e9d1709b41e049499292018a744c6071d0f039c31c4e858a461e1a493cd6f0f0d249649389249d07152c3324e81956e35d431c4e7f888623d273ec0e7071139ee29187871cf335b431b4dad8c4236b2544c08910b2257452e8a889cef234c2858e5d0d6e23f273ac483122528765548a1c88eb13fc2d7853a88e711d403884729ce7186c3634d999ce2268441a8d989ce3240447f8701052137d63008df49cdf09b415449a188d62682736c5b90b6a1e82735c6210c321c0a734c86904e21f22733c3d90771398e7318e658df620e447e4e639b4a397a730c1f50dfa1d4a72fc8fd11fe1bf44d04e5d99de164a715c55b1c55396e2df80770dfa211272cc5bb0a69395e31185590f8e1a1c43488670252027272ac68f1895394e3478c249ca316ec29d4e4f90d222ea726c0ab015e2dfc34787569c8f390c41c883b1c8d392e3b487a49c93390c41b88351c8f330403b8e4588d62402721c8fd11fe11a46604e418792012c0a04cc18de6330271fc49d123d380e233839e938f380c4e34d858d1a361271ec7210e9d38ee1b283ba9c73095c1454e378d9e24026f0c1ab0b7e378271ac47d077538ce13283bc9c6323441dd4a17952a285a717c2451c5b0d941d04e2b90ce1f1a714c80b0f41389e1b38ccc9c4b09cc1de4e2385de01da710cb0d0002383c56c4e1f909634ba70ec3e311b5386e1f788da9c3323c470bcd571559385634988dc9c27212c6bd4e11928a29dc3da4e0f87c63432706c85f1235382e6e289a49c072ac44d34dfb936e19926f5caa7148537963da8cf30515374666b86649b8b2af451f4cc5998a24326dfc2571a3d36de01580271b570cc41474d819a2a29aa6b9c7d70fba36026a1c1e102b100060008b0c93d30224246895b150e27a269ec5f10ea934d62fd85c09a5f152c3d84d198c36234a66ec76b11a52b2612487df0ed620743d14a198b9237aa499c3e51265276e2f8856a92bf0d0426f493986ce11441ce44bf94be0166044893912bd00060878059022600044ed8ae1097e0f0c1e383c914322ba225fc9db15c2230c0158029071612fc4e68941147633724edcdb507ae2b2469a8ae91b9212746d5400180b2043c00083c31a6a2ba44ed8ae10792286656e802d005623646db8da30fc2284c5808afd12761d746b949db821e016400083c31a6a2ba46fd894511b62aec576869515e236d424e8b1508fa00b40138dc5146a24ec5098d42935710e420444bd94ee2af45084001804e00a408780590002044c25f8a1915d20f746e48ae5097a05044d589db15c133d63038d6a93b70f746e48ae506b200ac0148027071627144e389451276276c4d38a131ba236dc12b8add077e) (ReplayFast.packedGroup 6 0x2d3c04e8737123e073c0ec8d8a9f2f1f743d44f95895e247a7c9c6210d8d3e46391891a9f1f186434586529f1b08bc7c18ede9f1707643434f898d8e1b2428585949f0f1d746394f8583461b2a4aacaa912a93e0e6ad83869f0313fc2ca4f7f8f6236043c34f79806206b41484eed91963bb43324f71806200d432b4f4386b20e1a661c6371ada1e2a53ec10f0cd529c625383c0872724fc3738392946f23844784393927e1b8c1c94a35866222721c9cb9b1ee228dc5c5893f0cce02bc05586cf16f6181c3ab869b16c62ddc2a58a71170e330c5c98a7d1e861edc3d88257117e1d6c3b18765146a2ac4520866b07262e7c48f810f1e52129c68f8b7316de2dac6d9894181ce250455b439384ae3d0c30380af01561d5c34d8b6316ee152c5388b870726235451a8ab114822afc335890f021e3dd623e83be946b28d455786370c7223c428f88151d313d0e424884b12362e7a53ec607011a2c7c53c8a7d15622a5451a8a450c7219ac06c80e7021e2dac68f836507ae23641d087e1048609da661cb8b0c0e152c5388b87015e02b43ee88bd103a2e3a538c0af015a1d742918637146628d451c8abd15622a5453b8a1314e21ec42b78f591092012c5c98b670fc622ea55dc36d078128de5bb8f710cce2e3c49f8f5b173e1b9c5cd88e10dc62dec3038f750ee2196c0468067163e023c3678f79109221745c98f7d170e0e4e47080af015a02ac56b8b1f0eae1a6c5b188d9198628cc51b8abd154e2aec559890f11e223d423e880b085a1e8c27283931e85330e56b8b1f0c7218dc073851119862daa7bec80d0a4623c46b086369ef72a9c51b4f798ee21f1c2ae80210c4e164440486cd058e3dde21088d29eeb24fc7b886cf0fa61f5c5c38b9316ee3d3c5cd880d0dc62dec30385230c6e28dc51c8aa7152a2acc5388787117e23c2331c6630ae129be5538a6e99871e941c9c3930486330c4694f73875e236a4bbcaa712ed3da67b48ac29ee32e5c3338e4c9edf23844068e011e3a23c27b6cab3142b2a9c50a4f6b8eb61ec27b4cce70f613d9e3ff842a9ecb212c5c58f638ee22e3a49dc82512753d861ec84e89ebf0d642178efe9ebb0dc40c14f5b90de246a7acc75d101a3a127abc36d11a53d5642488029ea7148c31f4f439e862daa7a8c0cd08493d3e373893e9e9b08bc1c54f4b8a9619943d88f4999ce29127a3c0ad015611f47924f459c0239e44884ef790923bda7a1ce7f16e53d0613387c8927f24fc3338f329e7f012c1454f3d9092243a79dc47d07713ce63e987c89e6f1e544694f358c1e3a0a799c0af01561d5a798cac31e5f226c549ca9515253cb61b388d29e570dac4694ef38b26201a74dc6190cfd24fe333893f1acf39345cb4cfd8ed209243ea87a4947728ec6b38388947f120c487493f9706199c033806515ae01a4367860f172e1a5434d8b7b0e062ddc67e8b870a4618dc5198a39157a2a5451f8a4b14ee2aec538893f173e239c38486650d52335c29f857517163bcc5c787710f8e1f3c46a87db04e62d9c1278801101623ec3c7822f1d362daa49fc91b109224fc5c58f218a9634ea78fc825171d3c2e425854b1dc337ec4864cfd972e01a403286950e062ddc34d8b6316f62e0c30786cf19fa2e7c47387091e162dac6908b630cb6023404586cf07ae0d9446c8ee101b23b341d0845d0f2a234c2588ec71b693c2e0738eab1dc228cc55e8a3f1576199429f854b17161da477987c699fb2e5c7948cfc9a4302b405583e91a4133f60348065172e1a543818667123e2ddc34d8b6316f633f42538b6e9cef0074010862a99fb2dcc36783fb1cee3aac51a8a3b156229844ba89a713e2273467e8b6b078e10bc782c359071133f65b983d711b21f743f08b9316ce0f2c198804b19fa0a3a73bc66712360234033808f01b2039c5b583d706ca0e7c1d088d911f6090c3ee87d30f2a39dc1638807110125664ac80889db71f443d04ecb8112256c5438971022925161b288d2927f21bc5c7493d803e06044fc493b91a2164465984210d99199e3338b97127e1fee34a8d8c8ccf3cac78f8f050116019c0328b6b08f6199c5b78ad106da129c35a81851d960074046806711a6108c3fd82c88ccf3c145cd8f2b16e6110c5cb893f1e422e4c7858b7f0e0a1b3c6d98359155a2abc5598945127624f451f89a713e2272434a86e311ae236c5c183c307c60f84307838916c62d9c1988edb099604bc3334f2b9e3e2e5c794c0ad01561274792c3dd09cd3c8e472843911e936ce4728db29e433c145cd8f1f0d9e02bc056806700ca3c845b98b971e461f5c3ee87e317162e1c5b3875d1e523c94559893d14de2e3c42f891d1172129c40584771dbe1e245b582231d453ca649f8f05173610b42218b6b07ae36341b28649073d3c8e05780ad1e453c9e253891c9e4b02bc0568f2511f13c8624e8f2112393c964058f2111713c8e45d8f2190be2e3a78fcf0b127e023c04586e30e713c7668a8aac9e37273c1c34f1991263c5e55d8f15957a2a32789c88510013c46080815a9e173c2c5cb4f0f9c2e23d2785c93f0d163c2c46d4f0d89222dba785c93f0d161c8c5cf8f051736238430c87050d9e0f741eb83e116e62dac5b3844311ea2ab45598945127a2aec537890d122221242418b6f06da3c2c5c980af015a235c3eb88b90fba2e2c4058edf170d))) (q (q (ReplayFast.packedGroup 6 0x102027c02f009d0136050803900990276567809c8037006c04e40198032027200bc0170139008e5a9802295472cfc0114aa19676008a54fcb3300452a765ad802295372d5c0114a9996be008a54acb4f00452a1e59b802294d32cac0114a679646008a532cb4b0045298e5a3802294c32c9c0114a5d965e008a52acb430045294658f8022949b2c7401140938126008a048c0910045011e0238022808b01140114037806e008a4f6cacb0045025604a80228087010c011406393da018a007c9ed001d022652e8088926b297449a494f950e253a49bca87126d24c6543893093fb2a944fe4363954a0d8a496caa51259275655289d493332a944cc4969954a25a23b3caab0ecd292e5558a54943f2aac50f49b3955626ca4b3caab12cd27fe55489fe93632aa44d8496d955225b2502caa7140926265538988948f2ac454d498b9562262a514cab11499277655889dc94072af4501498f957a263a4b1cabd12c527ee55e8a4a839327ec0e4495b93f6256a061c9fb0185278e4fd89e292fb27ec4be45ab94c216aa4c3ca61130d254e5308952944f29845284a2594c2291a2ecca950bb113ee54a84fa91972a8c4654a239542232a502ca9d1195280e54c88ca94032a7c465476794ca1d9a4ffca630ecd27f65338766938729a43b345d9945217624c7ca250bb1263651385d88b57288c2d544fb940613ea4c5c9ff09f5262650084fa930f281427d496393fa13ea1b1c9c306c507264c781c892c3262c0e4495d931a07220cec9870339256e4c4819c8187258c061495392c2030a044c95d0111253e4ad808880c7254c031494d929a018a49bc94f00c5003e49b800e926b24d400749319262003a496c92d001d3dfe3ae8f7e9caf006c72b4de1815637827dcc0471f713c060698f00927b18a449e4e7591d239d27dbc0471f6d412e3f08da09f930dbc7e44fad87b63eb26e6c3671b9939a63ba8e689a07011c6814337814a0cda67dc77119f50cd605283348673029419c41e9814607a20f3c0a303cd03b601480ec81df00a40774333814a0cca11bc02b046d08ce0158232846b00ac11a41178076045a08ac03b0229097e01e825e84c300f41304553807e154a294c02d0a51149e01685268bef029c2fb4cff8eea33fa026c027009917e605385f881d700a4075504991c23282823c8e1121d3fde1718ff69d6f0fa449c4e09808e382272cc0351cb139463ed8eb68ac700d4728455d808e15722b0c0470ac1157e02385628a73011c2af4051806a14e2020c04100a1180e0578602820b00c4082410980620422083c031020d042e018810a86a302b41a8434f815a0d3a1aac0ad06a907e605581f8809f01040274cf9808e33e2095c043025514d601a8534821b00c40864353815a0d4a12ac03304a909de02282768a7700d429d4537806a14da29ec0350a79094e0198252849f00cc127425180660942126c03304993fe60188ff89f0316bc7c04475806a11d2822c7e111b9410e1b68fcaa08301d423d503f8b1e1b1281ec58f100d40ee2ad87cea0731d543a781f70d3940de78b890ea06b163c40050338bda177c45d5031916a178445e502f8aca224a816c58f0ee221c44004fd589223f52815c58f0bdd40a612b853f0f95409e3f987a2a04b0e1c4e4caa71391408e3078dfaa0431c2461c501f833e138a80ec1d70849378647f8de11201406e410882300ed406665588fea02f0af4211495592aa022280ac5831001404e17382c8a023152c7e8452b8ae215cc276852aa01f112c47a500d81c6112c1c4500b83320e224a8c06314ba2542804c709200f183c332500591a21092801c74d117940066cb8a409fff23844794ffd8eba30ea494c929001d12e625c842294132a945044a079556281a7fdc45711fd290e5538a430cd13fe606381a102153fde10882529feb086410b84229fe7212429f87c69fe33c5c44a4fef9c2e23ca7f6c42d155f2ac455788f29fd70b8c2114fe990de248a7f3c84912453f9618a842a9fc70b142114fe186ce108a7a8c3751ea13f7e39689229fbb18844694fd19fa21ec27eac3d918863f647ea8c411fb71f8c46c4fd98fc223627eac36d07b237241dc825704da30f46218b7b167609a47ea8c4718760ffc53c8ab1155e236461d8b7b16760f646e4836d077209a47ea8c47052e13842168457188a238440688f29e2b20347e74a779e2a29da7ebc58d0a1d3f5648e891f0bda076c04e4fd38c1e30e27e8c8c50cd532961ec836d08a232927e7c89511e63f366cb8a8e935310ac21181a3197920fe41989a8907b20f403a883e9e0303547804fcb84da0ee27e4c27307813f1e039807110813f1630d86ed120239cc7e1c6c505e6068c67780769f8307640ee8d089f7f1c4c4884ea78eea3a9a7dec8c3118e3da44874fbb8662120c2614ec986da234c2118429094a3b227dcc55d0bba17ac45b4fb7894a33e27dac7010dfe01da497c6fb125d3ece039807508e13ec60ee84b09f5f0e841ce81ad020d3eb624d811d07753eae6018433183134166828fa9806a1e9273dc75d1cf53e9e1ab88d29f4b1f8c7564a9b9536232a7d1c23d0f4535966b2856e9bc7378c2b74df1808a37c255dc4a715753e8643684a912393e7e3f18f9d87c223627cdc86d1f3312b448e4f91806200d432a4ec38c1233626c5cec31f2221ac436885f10ca) (ReplayFast.packedGroup 6 0x1024203820d05660174115816d234b03841c6519f86b210e48d18dd515822afc4e48d9713ba44f48718f2308121b6c8cf8ddb1291468e1ac8439129e25544c291a31e4623cc36d86dd1292353e87182d31a9e27128d1c35915662ab44e48d29233e10228d0c0e90719467e1ac913d07124676070816ca33703a48ccc38d0c7208948bc4cc78c1a331a8cbcce7140146562a39190a3271d7477f4dd98e2237628c8c7111bf6113a8c7c2b3081914664aa8519193946363b887cea3172fb44258be8a31303940a05187920223fc41d8cc0a30b148c2b751838eba344228cc9490a3224a28c0c2d3081945fe8be8a030f160d7c495517d8ec21d7c494517b878a10bc24188e906b227144e68de71a52355c6ba89f10812101c4878911098a130c0e083050bae062c1958955193a01644c88949026e297c0f3816d0e2a039c3098eab0b4a18ea8bcc60b0c1a24a28bbc76b0f4545d610b82c6a13b122c84e51738c421a4c87c50d18c0e43441c251718c0e315a8b7ca3b1d5545b61b78371153145ae139855b227145a67228e43195631fa8b3c5230c75459605080a5051d458e2918637118a34428b0c2ff06120a1a28cc60b0a3218da8afc0e10c75457666d8788a2b71f5c1c251598a461e3a8abc84b182d455660a910d0fba212c60d51539e3e2e1a8a8c0e71ea5453e3d3914d8ed62c1a722c6f31c89452e57b90a515b545263108fc2a28f2bfc4128b06a28b2bac6558c18a2871de415d8802a283181c334513f8c0e281289ec359086e44ee0748388a273006c00b8044a1db1e943d0820f21d944de09b89b30566103405a816ca26b26cc64e512d8ed2207489651338ed620a43d35131809615ca897c769225b1f443d1512b845e1e3a7e2c3dd09c53f0e48088fd1f861b1a72fd09f0de21bcc72f4f858dda240447e82f30c363dc47e28f85104a20e403b81a3035a1b2c32b91298bca3e02893d11d08113e16376890111fa0bcc30d8f711f8a3e140d6807719de1b2c063906a9f0b0bcc30d86ed1ee2195c2de853700ee13fc7c2512585de0932891c765193d44863689092a23f21743e3511d93c62b1a88dc8251905438e1ac90e2a2330e2c319c8c50c661e2a88bc13d12fa2a0288aca1712f1444e6ad838aa2231f4c725510f8c16183449250a58d264292886cc150fa6305a885c12102a944260738ba0a20f2e84882c6931c39185e30b892ca2072bac5b98c1911fe24043808caaa20338745d050ff8d16235a87ecb89169232da87dc6190d1a43e60908680a1ef185452350f584b6096464f50f38be222e2878c51121df1e943d090ed85e20932875cbd5219a3212874c3310985436686c8652a1cf193c48285331341439609083baa1c710d41158386a1c30a3c14681fd04c1436e41290db1f6a23f286fc6170c2a059c64f50dd87ba303286dc83b0ed623fc17782e50f4e200c40385310bce397286cc64f01b21e641c4842d1209435e28882231c9543564db890ca1a7250c56350d18fba1f4c6438c791e1630ca867c7dd0f45433619883c50985432e1fa88dea193291c863cabf121943162f5855ca1871da43e987c6a1831da43d050bf8916122465b50bd961e2e5c8568c7ea1771f5c46c50b991b60f741f18ba6a16f1a6470e50b5821e0eea859c169195d42c6494896f022942be34c90a4a15b427c38086ff1cbf32ac72f50ab9706006c00b801914a942a64e28acea14f0d6452350a587ea236a846d08d02d5428e1f188d8a14323a44758c64a13f23f4480846b195542762448ecaa137095c1465099948e2afa84bc80b11f9425636788fca127149431b50918eba291a847c4831b962b3a846c13719392b3e2178acea11723a44738bfca1130adc40250878e6a1cdc00d5085a0de14243415083858a26a2840c10308ca0e7a83fc83f00ee14cc3d3507d86320c74110507b84e21f3a83cc2c52036200a83bd01b100141d604d85e520e7202455e82c6a0e32394601506f808e010c341506d91c63172835c1d70305414e8298c7c9f5300cc7d45069806600c41d050678ef241961b488d2a0c723944708c0aa0c3187482fc77711a541760ed812aa0b71dcc3e3505986d2234c10a839ca0af0e7c1d28369049d41560548040a0a720346345051961e2e5c03b504f8c361dac29885910cae200455e86cb104e3242826cbd5180e2fbc5a58c6c9fef1ddc3bc80229caf00d42988b4699c319540d7864e96bf0dac6704b5b824e0eea5abc8e311ca2ff25a9c2e110052c7e00e836b163d2d3e4728f2311e220345f34b4b887223944068b271c0a23ca5a3c043008a0efa5a1c07303052cfe02380450f9d2cee4008abd108d2cde54d821707712cce4018b2f8f4e2ac61088ab096571dac40187a3043a2ac2593c22f1a2d2c8e1f18bb0963f03ec58ec3a1073e0bbc1274ad78c3616442c486b30a6e193a567c359078a08bc1c34acb8b22143a55ec80105ce2022558c2e304992aae64c876b0a66164c4004aa9845a343a553c7731cad008e585802295472bdc5514aa195e62a8254fcaeb153d2a765898a9c95372c3c54d4a99962e2a6254acb0715292a1e5778a8694d32b8c5344a6795b6299a532cb0314c9298e57f8a6294c32b7c5304a5d95ce297252acafb14a9027656b809c94a32b5c5284a4d95aa293201bcacd006d27b601289ec954b00cc7fb4041805e)) (q (ReplayFast.packedGroup 6 0x369641c8da4a58f45941178b84a54707dc1ed84e2a5371c1438490bd170702ac0578b830dce1d5285ed29f18ba2c1c7234cb5a0aa32d462992c518624a9c636822f172a2d5458690bd18fe310c291929b158229bc4e492a125463442962c3c91df62ee294dcc3120aa23a41ac83fb121a21244258efb18ee2ee494d83c90096039c29f838b0ade4b0e69989cca583069c3ac50e78dee18648734cb598624a9c636822f172a2d5458688e906b242f463f8c430c0e148c9608ac114de3dec4e48a05254244ac31d91a10ebe1d844088cb4a58330c42918607172a2d5458688e906b20fec488890d09161224424884b10a2327463b929b0a7e19947768a4122fa358c8af52bf8a3e15a294fd29f1e671dac4128033006a1e9a333c6671e654af6018803515e61bdc32c4667815602bc3338758a5772edc0738c40a5471d7c3b092a2a5731bdc95bc6190ca53bee0fb8efaa2931b9c8a452a7972e2c3c9535169972e2c3c384916918c14ad684f901908d224ba959c60906b203840b48952a5631bdc48052af807e00ec33552ad8b3e42fa955c28f05160bec19b52a98dce1c643a952a7a53e31fa952c063146146861ac843723414a8e1ac90e3227a0e2c65accb512914a86292880f22554a7e695846b1cc54a26944929da52a321494c8c1ca5371dc43e787c704ea09cc3f6882510062ac416387a700ea0b9464c91f90dee14d294cc8e909064a4486989109df71a4477d52978d2e186c37186c50ea2163c2c486028cc73a4402590e311d21c4c3889297121e214c4a78c9d132a48ac0f485f50cc604fa94bc90b217e17d444985a722614a561e28c1ca5134a245aa8b95183a43ac217929393e627c44f789c913ba355c8718f43249f10249278406a52310bc874528f981e2b3c61d528d98264a2e5678c58a513120c60e5287840a0aca875cc1d085e43aa942c54b25071ec446286649e63214c1938f30a3fb0dbc8fe5281887649fe40a88f29da30ffc4068ed11a1d49f617f8309051949ee4aa8959137634fc8709279866e0b6421d88f2a4ef12242458a8890b32a2c42c4f319e62243a93ac1150cd149ce3b282590f6549c6327926f89fe49b62d78536a4d71b1c934d1fb0cad499e2a18664a4cb48d42b452638c1218da921c543248549863b487eaa40b48140f3525f930a26e43b58cb3100e16249258223071a0384318816d140a020c92ec20d056547561ac86cf0d423e3c20480d923a9496e4e48388a4b303a428f90bea4af1b6c36e832d217d469611791a522f949561ac8439248e1b6c36e90bf086a038484e9140a38325444dc843906b24702929c43911d227144e78d571572243479188f310a21b6c36e8815217d4946244848b11d2477272bc76b0c36194c32788d301ea0dbc72b52138912122c21c8359079248ac8068d17071247ac8e8894d044a036c2f9892d0a82484a927cdd5121e08940e083051a6149362d786caa34f0d645568d29080e0c142048ab3139248fc044894f193a26e44c291a70c1a45e40b682252341492e29a87a6a49338147915247879239f2922ce050711477689b91eaa383345c8ee91c09ed321542a48f69089d490e3088664a4830a0444d4b2f8c36313c625876b11a60dc41b78aa31cae2cbc659432d865a205444a523f805200ac1c6523d814a226a91dcdeb0cdd48e64a8822f246f2a0c40d52359b8a2842919c7d311b948c60879140a45f181c3324f0782421a4c783522d86e20dbc54f4d43821e350a915c3c91d22438c4a552298906433621790cca387120c488443586b210d48e152278bc61652903d2070d89489640e87a0a4470b944015221925247aa90fc7a7243b2ac4403521b95621e8a90cc0e91d55485e314921586e2234a909c94b1292327449288510af217627a6c0d91e9948461b7920f8ef2234a08bc13f01b6045a906c36f19d5482e025856ea413075c06b520783ae1b2a902c94f1329480e1b8836f0b222a7a900c2750f9d47fe2ba8800a3fb09bc1dc51fb8342031c082496d92da045a805c359201547068e0840c9c63048471890f8a3f32094481500b886e402a8fbc5a9129547d641287a69d230d6421b8e90a3e710341568802a3e32ee48f7c62121f1001e00382b2a3db10ec47982d3080d47ae245848919392aa640c8aa8a3d32dac00b801b003229a2595cb2b11a5479e2bb86a8a3cb27748ed51e38c32195258cce171221003e2bd8a2100c62c6400741bd837a02ec0b651e18426234a8efc2fd051947760df91aaa3b702d420691d986060aca8ebc35908723c8c47985a91a9e47440c88199081247561c489c913bd474e1ac84391e4623cc2d489c723a206540cc900d1a9205028e8c6df126e295a4e3c22b21c60b644e3828ea39f006453051cd80322a6a6a7c3591a9d0b460ff82d1056536163468d84a397326c47951c98166184c33451c79032205461d8c41238b1f741c251c384560e326c2c121077636141df836f06e2193c27e8044a09f310c30d8b97161e31b48dc876b209e03fc07a864f10062a6c29982bb00ed470611282b2a37f00a40138001027946f65988b39215e2c828ddd137193946e6621861b0ca546de2b98b74a36b27344bd813ca3673d0c87191b1844a32ba8d7c613017619a28d6c5310c9d46ae1ac90e3071224dc05a91a9930a05b28d3c35915662ab44e48a051a52) (q (ReplayFast.packedGroup 6 0x2f0c217848311d20d644888ac712862b044e48389098a03640f08e4d178e039c8804e4d8dee19643ac87530bbe16d43014d8995be2d9c9448bd095f732d447483591b122bec7268b591732321c60f8483085e0f147304e4d8e0a0d641fd917b1c9a1a6c34a868f1e5e46ec6088c37175a10bc1e290d91bda491a797c6e711fa24047d982f308e2068c0d486c90eaa176c3014e4da2f61c14474835907f64b3c8dd91351e5e272c4e289cd1bce336c4fd8d5713e24b2c86c8ae916e22cc46098c111c9a1c343878c15193a08bc50f8c19251a303c30492a122fe280c00592b302d21d742bd810f182e1ab4342855b0d9e1d3c47e882b0c054a3637b92b91a124a340a18752a1b3120c9484e4d9a6e0fec38292cf237644d479789c51aae4b2c4e6897b1aea2dc45988c1318221c34387894f132a387485c8c0d251a436430480e71c82393431c528d8dee4ae46848753018a069c0825135878a3d361e490b89e5f46ec1ac928d1e5e3d349479135085e2b3c9238c4b220a2ec289ac359182a08bc1c580e721713d361ac8f4d085e2b3c1c48c4b01b24ae27a6cc11182a3d3495c4f2f8e1e1c34871870511d20d6469b8f2f21b24a4c241842f25223d0c4f889ef044a27746ab84072596243c42582b316922e2489a5293a1720d6494950d991d2303c61e84832522212c6bd89ee9e5f34dc1ac86f70e9e17c486c8c11189a120c198929110963cbc4fa50d9a1b243fa946c8e918264a3424192911a6e27bc7098c5aa37723a41ac87130e221c246098b411702120c21783c5252227cc4f889ef139227746ab8f430712438c20492cb044a06348dd517b86b22d445848b91183610bc96b869b0d2a1a3c5db8c4118a2491c384917aa5af306c1e2842f09062e445a8870511d20d641fd92cf18be1c34387870918a24b5c4e28de71a52355c4f884070812243c26186a7060a0cac5018c9d041a349a96bc8d7078a10bc1ac8acf18d643646209247220a2eda967c6e70ea623f448081a91e6b0bcc2384afb89662bec6438f351a894aee7c786550dea4a7e27e8536a22b23a464e91eb1e61434630d86e30ca53cd65888b9916b223a434d86950d1e2eec6228c5518664a6407387130e222b049658c9d129e26545c189cd1aea25ec7448e411c9b06540f44b8381ce0f2489e922b03d217d428f8e41222a44c257dc7051a8a1a3c57d8e4d15ee4a246274afba1a2351434a869b0e0a1c245c18afb07924aea57dcf3515f627346ba929f25772ed456d9288a53f4a7c9448af325362bba94fcc3f185a4a6e303915581ce459a868d29f1a8a1a3c94d8c4e897f12fc38a4afb9e6a2bec117842d1e852bee57d8ea518b92bee94489010dce2bea79acaff251231a26c4ccb51b123cd464390dd183d3cd64748f3521ba2ba45b88b3121a21a6c34a868f174e303c6088c0d0792039c303929915822444486915510a230548f5852325a64b3a94cc04b0c0e039c1e483591ef625dc4e48a050c7604f41c58e9121c6147c27881112361455648688491096306460b876b104a430c40091458a0a178c2ae50d19e6a437486890b8a2071bf448050d19e6a43748688c15045e23a41ac83fb0792451456089c91e860e2c21680e72206303a8a2c3c9045e2434606804b228a303c07385230716272c66d8db12256223414751458cce1bdc88188fd1f6645140d487530eb2177c30150dd878a4a62868c77d21a22b044e4835911ae236c1e192992172443486e9155250a304486c8c0f2527491c2168d2b1831436637b861921b14a1653d8deb250943464748911121a120c8aa88d69e6b23a41ac83fb1836120c21783c5211e24446358ac113920e2479a869b0d2a4aea79acb0b172638745db80e718823e1486d8c7c9b1332d41ac92931b123cd4637822f1a8a1a6c34a868f1776311462a8cf5186535ae2918d6a9e6b23a46a286950d1e31148688c549b133cd46c4835918d230b46a2822f0d361a543478bb5187e33d46274d8986b24b5c56089c925b2362494452d993920d6457f822f1a8a1a6c34a8adb15e60f2464b52d791d20d644888f4725122bbc57f822f1a8a1a6c34a868f15b62bcc57b8cf58792039c2918cf4a5a735a431d4f3586b24a7c9698ac113923cd46c4c3930cce1a6c34a8b6316f636249234f35a53e3cd46a292d58d1e313a79acac125a237ac94f8c2d217a3cd463952d391d24a9c968c7d307094a7e94f8825256b0e4c47e52a7921a212c6395293990e2e4c585928918f932d665a8bd4a513427c37e92b4a31f1c943909138a2d3036431d4cb5996a4a544748359251139869499290996b32146459055196a1c145878b9722d2314c9628e6118864a9c63687ed18fe30c4291835911d245a46298b9516aa2e5c5878b0d0e0a397c630870f0c124b4438692d31396271466d8d291aae280c950912b2596243c3b08811193a42fc4d9843702ca463a969c22f172a2d5458688e906b20e2c96780e7193a47ac5dc8f3103ee1a442f88756a5a308bc5ca8b55161a23a442485d71096214c63b87710f92095c64e92cf1396336c6d8912b111a0a1a967c22f06b2438c89e838b12960384950917d21cf336c5004e618dee1a2430c90e71cc21d4c3a792b90c9e07dc08285b5003e14da966c039007a2d14117828aa47b029c91e52cb91d21224964c853121d439e34490e71cc2) (ReplayFast.packedGroup 6 0x310c923913d177207dc6938c530e22477227cd0e3172a2d545868705087223a41ac8f2311e6402c4098937217e295c38687110dbe3184629924723e1045657d843911d20d6494e84f9190a2c345aa8b951a7224445608abf080627246f58d9713ba3c8c4799281080e10244098191129625244b78ddb13fe0f245dc86910d2e314c6218115209b06f48a04d39972a2d545868d3907922ee434886971862314c6218f318c0e10d45608abf1bd6365c33285470ecd10d6929860711d224344258851086a1d9c0708ab3213a290a69cc43911d20d6469c8d170712089479886890d2e30c46298bb900963db442885f30a8e24346af85709edb12242458b9516aa23a48f585138a262562798c43906b2310c826924718a61a445dc4513972a2d5458684390d2e30c45dc80db245624b440985f50a2623cc7b69130956f16a42d5c951246d15de7308bb889f32bec21c88e906b2321427c857712222b0455f84031392365c4ee8f2311e64a042038409102616ac4ffc19106b210e491f88e91a2e0e241128b951296252449b8a2d136225ac1598083010e0c9c7988301235617dc14686d300963cba2bbc5770b572e5c020cc5300824b122bbc489087223a41ac8d391a8e0e2487180d90aee2afc6cb89dd1e4623cc5ca8c530d9e402c40991c10da64adc62145779a7223a44868b9510a20d6421c838901b2345c1128d4711d22d5462991eb20aa30c477d8bb901ce036c9158c431252204c2fa85130c324344479865318c22adc36785770b55278669f803921c113e657d8c85087223a41ac89e107922c345aa8b95177207dc27c891115822afc6f58d9713ba3c8c4799281080e10244058813101a0ab40c8894b129231b463f896f1bb626c43b5811523a206f440186070cde201c2f38a0509ee08344ff82b30f560bdc44241159bd6183c0b38169140a0454106866f09ee249227cc9e107922ee45ca8b55161a10e447483fb09f227144e792531aae2ae44868f2311e64a04424885118fe1b3c405880d24aa413c63044f98912122c4f083c917722e545aa8b97161a0f0c21c88e906b213e46218607251a2b0455f8ac31bd6365c4ee8a931e464a043b386dd0db6214449b8951130a25c44dc92750da64a3c1c652758c0e038493a528f86b2089414082b3113610342e381bd0cdd4a3630388e9121a212c428843501b2476e020815a8ecf23a479192811cad10d68f5843911d20d6421a838d044a08bc72b8f2315663dec502863d09e21d9a72bc6dd0db642fa27cc47d13c20f245dc8b9516aa2c341e1843911d20d643168e5718c213e455f8ac31b2e27745498f2325021b5c36c9255129224dc42889b112d64a341c680ed0012476a946c281113617cc61844f98c1e23a4486884b10a213e406c8155021e19a45208d971e464a0492a44f9a3d610e44748359086a0e34112822f24aa3c8c5598aad140a27ec3b384f90d51495636b86d9217d395e1e48bb90786434437180d9071a08bc6368e5718fd278621c88e906b234e46a3838921c62784826891115822afc6f58d9713ba3c8c2048b9518861b7436d86310da625243348ddb037941365aa904d0c1e2e5492a8abf1b2e3c8c93bc6d318854956474890d10a2345c11290e306b210e41c48d4723d6310c89e80e10da642fc4948f230aee47ce55689fb0d51413624490e306b2351c474904d157e365c4ee8f23172a310c36e91bb8db64702826cb55172a23a448688510912122c68b822521c60d6421c83891a8e47ac8268a41188644f492a913722ff3c8c885c9e3157141361ac84390712365c4ee8f23201644da69cc43911d20d641fd89c5139e34a46ab8ab91222243479188f3250221244288c7f1016204c5868b55172a41343b590bf032247ca4f0c43911d20d641fd8d470712036486889e112222b0455f8d9713ba3c8c479840708122d545ca904d18c21b3c80586d710160ab40b486a30ca6196463f91b3140a233430e85330ec6201c4018c7710e2164a4f0c35908720e2468b822521c6351c31688e913c22afc5618d971e462d545ca8c6120161b5c4a48937136225ac61891e5242603b24f0c4891a2e0894871835908720e243168b4b11d2243442588511a72318430789e1172a2d548f549e192ce26cc1598f2f081a277c4f08a05144e1d9c27c86ae9e5f05a40b280ec9a7323a448688510912122c68b822521c60d6421c83891a8e196c80680db18c2183c69c8aad13f62d545ca8959217e24b436b91e69a730d64806885110962124244848b08720e2406c90e31a8e2d2c4748f2311e61b3c36b880b111a222c329865921fa233430f861d006a2cfc69c8b45170a42fa69cc51121c6122424583591a8e43f4096847d1e5e48ac85f899d007e00e459a90e11a7215b2797cb8d15563f2404c812a9cc307dc693c3db221532d62a3927695f70fec65a8afb17ae2d9c56f8bd31cc21c14693868f17921c245e586e71e5e427c5e851018c7636266ba8a229a4f1c145928b6511d20d641fd8d8917864b3c241842f1a4a2f2c386870f0e122f249468bc70c1244044e28de71a52355c50189f1080e4b2c10684c3193a0cbc6935101979210bc1ac9101071145ee19484c2a20f07dc3a94e6191d20d646c48bc3090610bc4888ac11392398434d869517422f1c73ec3c71cf939866928e60a203039c8834e619b12))))) (q (q (q (ReplayFast.packedGroup 6 0x101c2048813032224dc4c2807f07922eac5d686d3209901fe1ac8439247e06444a889b9129a345c1c48225016a0acc041807f235624b436986a3186e499c611443586b210e42bb843507922c8456c8bab175a3cc45d4443586b210e42bb90dd11d22d2c013852b15662ab44e48d57121a212c4f09247164210d45d649e19876303c9688c3c8aef028c5b08b790aee2dd2295c8e9087223cc40992811e462d2c4f08b830a55009e01480271c42351c8da8ad897073c8c369843911d223cc94089e11026122c86e89371706265401d803916422cf40f49141027e357e4be8a488a5723a45d58b3915e2308c4a690bf0096282442885f3121a357c29545d9887223a41ac8b5116122e445db8c4118a230bc1e492470c0e4a6402589cb138a280c5598ac11b623714488890d0cca122c24484830f5a175493d4513887223a41ac851321ba17644888ac1157e2b0c6cb89dd15263c8c4799281080e10244098d491c0a27241ac84390712345c1128191247e100c49b8951129625ac4dc8a2d0566020c0438853064e0c048d586d31e5e226c146804b0bed3db6406889c8bb3144c2ec8e05a1ba3d322ecc4890916437421c88e906b234c46678d490bb22acc55689c91a5227ec6ab8d170712438c486822510a232744d982b3081a063405a894b226e24a436b90df23cd35266a28b708bb323a421c88f310263c8c367928121ba333c698848906b2278485f8937129a2544428896b1a7e26e44868ac1157e2b0c20189c91bd6277468b83892382089406c91e50da624b407686150af2484c50284f70ec617641308891051a04c43358c231f1e35146084d319a8a2cc25c1c4391e4623a4479928113c2204c2448e5724a621448e0911d12192786244848b11d20d648058191139627146d88d291aae1034486884b10a222345c182b3137226d44f080889707089410282868a2710e4474835916122e4427c891115822afc6cb89dd1e4623cc8f684090a2604561e281148a2706442d4895115062724593881a89f3120c08acd451835010657d843911d204546428b0d16aa2e5402084f91706144c1e48bb90d221a5c6188c5318861c4c38889fd855e2ab48d38d7a855f181c21c88e906b23c8c47992810dba1b6c4068937129a252c4c28c9d25962b0455f8deb140a27742038409055e05b40de800b0cd6152c4fe4b8389f22e545aa8b0d08720d643848e3118a62acc348868913922ee49238c428a2713e45ca8b55161a10e4474835917062acc55689c91a52355c4ff8d17071210249658dd5188608940e0851319392e0e27c8b9516aa2c3421c88e906b23c8c8eb86dd0db627fc4e292471a722ee4389869118a513e65ca8b55161a242c5c184f907922ee434886971862314c62187110ece2acc55a8f7b15260cb492b8ebb24b23aaa693c0e9217d2e0e241848909162e545aa8b0d0e1a1c248f5895518a62644348868918622ee46218b831c0a1d9a27ccb9516aa10e41ac84f915662ab44e48d291a2e0e2487182251a4e310c923913d17721a44629871124a1349e3448f6d0e22314a27cc48309162e545aa8b0d087223a41ac8f2311e64a0440984f90ece1b74388893718a6265434881e918622ee42bbc0e7248e352472044f9972a2c34621869718622ee402591d280832e5c27c8d27252a15dc38480408aef32141e48bb9172a2d54382843911d20d6463091ef18a61c4c3888577155a34a46ab8409121e05748d3899f188515de630929507922ee40fb8b9516aa2c3421c88e91e4623cc94086cf10261d4463f85f10aee1b744a591149a4f13e46428b9516aa2c3421c88e906b2349c386870f1c622acc55689c91a52355c68b90e3080e4b2c1128d309c631c3c386843911d20d6479192810d421b5c36c84091296278c64e8ac72595349e6428b9516aa2c3421c835918c2349c5598aad139227fc1c48c4301b24342693cc85172a2d54586843911d20d6479188f323ae204c36e89ff13de27148758389248e03645dc81f71a721c4c6938c529a7310e44748359233e46ac89392ca93ff10e447483591a52355c20492cb1baa07048d144f9990a1c1423e84f907860f245dc89ff156638c44e48c530e1232141e48bb913fe2ab46948ab515262acc2418c1d03ee242c5ca8b55161a1c1421c88e906b231848f78c530e22427469c8607140641444498813102a42fc92091a0a0a3181c5aa8b9523d631847bd848909162c3447485f10ea21ba43729051059e017c8cdd1eb06b2466c85f405f826e0d6402f859f0c7a038489b816d041a103269ccc430dc634e284ec483183a2e545aa8b0d0d9e495c69c504f901a224a69cc57718fd27fe5ca8b55161a23a4791928118fe34e43678483183a2e545aa8b0d0e0a15dc72b871123de314a27ccc85172a2d54586843911d20d6427c89c5139e34a455c8f2311e64a0440989ff1a733184386925493ff31fc3678483183a12245ca8b55161e2c3438288e90aee1b7472b89490e2226c462986211bbe19fc36286c7024e14140ae8043081a07ec1594577988646e473991fb03ee4a5a27cc483183a242c5ca8b550e0a10e41ac8d170712089406c84f9156a2ab454989ff0e1a1c248f58c531a72310c92385769a732e5458690fb177248ac4098c310bea224a4ffcd2906b20e2406c90e309063074244848b172a2d544748c6121a2) (ReplayFast.packedGroup 6 0x17662418c8b183a2e5c587928918fd15de0fb83db09ce0bac23c81ad23b51466300875889ef07dc1ed815a89e32434227884918f21f443e388b30f52180427e8534822b20fc0fa8114860b182435542af818a0412141cc0f15e62dec9448c3e841b307c9518bba822f0d2c45c411589ca22bc3ac40858e32452203fc8e906b22bec21c800716ca2b745928bd300fe021408b8bd5022a1a6c3478911259637545d08bc9178a1c4c38480e701120abc4dc8ab3155a2724694838d04070b442034117978e1a545ea4085964a2b745b2843911d20d640428bd5022a2444965890f1baa21244258bd1179e045c5598aad139234a420384090382253c0448c9d130a26e41688d17071a46841e180e102da1824502917d24662f3208bc771087223a4479880b101a2f3440187d3243504563168add16ca10e41ac8ac1157e27246cb89dd1e4623cc940840708121b4c36d86dd101620341568bcb126e25445e6925f17a102165928add16ca10e44748359178e2f5408a8085157e4b2c4878dd51092212c5e88bcf022e2acc55689c91a52101c20481c1011226e41688d251a2d045e3b88b2515ba2d9421c88e911e638c4405880d17962f3430d87d3165504565e38b2515ba2d9421c88e906b224445608abf139237ac6cb89dd1e4623cc940840708121b3c0c88813101a474449b8951129a1a8c0b4896b133628141068235125a345c1c684f701b23cbc7c781330cda2f2203fcbd3164a2b745b2843911d20d642418bc317aa351434d86950d1e2e845e38bc9178a039c03f890b0e221d9c5598f7b13923a241c68e57102a0b547e7407f8c0e039c244848b087223a41ac9253071a0184044876715663dec6f58a050c761994101852309e2152c4e1406190a2151c770405f871a46742064041840608d2003cafb06b2010403f811500be018434d86950d1e001c56c83c9004d001e1ac84390aee23a400383c916422eac5d68ba905061c4c38489fc800f0d6421c857711d2045c141800715662ab44e48d291aae491c204890f16422eb40e08709234d001e21c83591e46001c36986db0dba27149238b21175a1c4c69c411786b210e42bb8b39022e02142ec4087a34a3272030d13500c1021621c88e906b2365c4ee8f2311e64a047188409102602060c891d080c30c140308663087223a41ac80810a320184331800713de271486c8084800f3c8c36e88e925021b6c4a889b908721b4c1ac8d291aae27fc20392cb000d0216030843906b2491c85c408191d2021404080870e1a467a030c663060a0182331c3591a8e379c66785d993e24362182cb4b11d22e141828d3717110c1642590372479018621c88e906b20184182851995662ab455c89c91a52355c4a18d1721c6101c20492cb21b208940e082b3137234c40444305887223a479191d70e1238c459c91d516790186474870d1baa385c8eb405f822a01fc21c83591216018434d86950d1e15dc18283c917562c8456c82830ece47ac5598ab5155a3dec4e48a931a52355c92b832d00be46644098d26860b0d6421c85770906009c08b8283060a27344e7897b15721d9c01d80391642039c09e43058912122c21c8359248e44f468b838921c62c8411280e11cae1d9c6b0851885071c442e985c91ca62eb40259247258615c208bc359087215dc4748bab167230dc61187090096474c5598ab5155a25dc4e48a151526355c331406180fe045408b82830609017e1ac8439139248fc7bd890b11d2224c50c91eb24ae017c30480611f9e0cb414091a1129501862cf863680bf122c244805914be0d6421c89c9247e242c92b91eb1ef623a438a8607140a017c1ac8439247e495c196919a80bf018402f43059216120c244843911d20d645a58ccf1a6235241828ab3156a2ab44e48a931a52355c89e8d170712438c11280e10bb225c44498813217e1c348e049719ef6122424588e9143214622ecc9c921c644f436991ba860b120c6a48d31199e1c1479187670d9e1b4c3888d450906305460c8c1318221dac31088d324061b1208bc1170507120c7a6411780fe242c24184890916045421c88e906b22d2c6678d311a92144c1828ab31392345c1c480d921a210d4386870923d625544a7899112e242e4915900d102607a41418977022d0a0e1418fce886b351460943058906144c6a48d31199e1224382843911d20d6479188f325021b3c4058813060a062436c900b033206540c889c5139a34a44bd840d086a1c448f589b305660834501865f027642e2289cd45181d10d6241847d086a13e67c78d09018a43ec0824435982231241ee8b2e860b474438690be822b01fc5a88b09172210d408a869b0d2a2edc62083c9060904565c88b0916a213e408a8305887223a41ac8513087223a41ac8f2311e61b6c36e8d4f12a2252c541881b164e27146948d57080e10244878dd503820c1464e452b81c246ca27ccc4109f20f2485b8bb689f32e445a8843911d20d6427c851395662ab44e48d291aae345c871924e89f331045c88b09087223a479191d70e124754628443597222c245a8807f087223a41ac848b0912120c27c869b0d2a1a3c5db8c4118a230bc92380e70e224a644e68955156625ec4c88f231c821b740f4407f887223a41ac85130d361a5434785d90aee10d44888ac1157e27246f58d9713ba48fc79188f32502)) (q (ReplayFast.packedGroup 6 0x15de2a185472441150602583c9172a2d54586843909061224245888911d20d6479188f30b5215044e289cd1a5237146ab897b0aee390409f80e301b61c5430784f10e12280c3328765196a243238ac5a90dbe474452982d31bb606f42064577832a07a44c8899312aa292c3888547200e1b7a2a0c8e9087223cc79183c906b2345c1c48e910446036c2a0451387f6083447680bd08e6199c23e857712da0fec10688ed017a11cc333847d0a2615de2bb8bb88bb307dc0ad4513841a10e4241848909160d6428980e7248e2d545ca89c5139a273c6e2897b15723c8c36786d30dba30c46308e4103c207a43a989910e0a1c644aa8c530a8e48ba289c07f041a02f433383c908720d646218c310096144c5598aad139228546f58d170712088c11280d901b61762353c70d089d17668688c61172a2d545878b0d09e2314c30c86530caa1be4288883f225e31dc2b785490a8a4882278cd5711d2183c3848a0309e22434332875b0fa23fca289c12d18862e545aa8b0d11d2144c4e28dc50bb223a421c88f310163c8c36783fb11da04b4618804b172a2d5458683c908fa314c3538c77138e1cfa353d12f05de093423c801d1f9206a482e87528a273c8c474843911e616a440586cf07920d647488d1721c60e244a48223044a474406c80db124a44bc34f86530c2a144a2ecc619087223b41fd8f2311e61b3c40586530c9e06b40828479018a0bbc3408683225e1c8470440bd890611f405e8715183902f605e820d0872120c24588e906b2039c92389cf15723c8c47986a7186102f6106807f111202f42ec876717721a5c62147678906122445745d98906307423e871518860f2421c88e90d1230c4629804b0ece273c55c88f3138e17624fec85d0f9117664e78ab91e4623a421c88f3101627146e28b9516aa2c343be847d11121cfc63b912f0bb2038c55b473f9e46012c1e488e90e7e474a3b3c04b172a2d5458683c908720d647488d1721c60e2411180db13fa1d9c79149fd8872345c11190e3172a2d5458688e90a8223cc3b3cab3155a28546ab89db225e31dc2a5876693b7207463f4541a1c62e545aa8b0d11d2202c2d4912f23a246cc85f8c770c1e15048c840bd8906307423e80bd0e2a25b603f820d127f120c2448889115f22bc1e4843911d20d644e589c5139e36c46948ab91e4623cc2d48b0d172a30c4636804b045e2064145828f24f226ec4de89b112960644943840c915f0f245938c6c817b11f405e8715a5462ee208ac031006a196205ecb0f188601fc1068115139e2ae479186cf017a30c438a86190ca603644748439139e2ae44798f230906122c3534715809623a421c89cf157223cc79189cd12f627146e283c9237e2d545ca8c530e2a1f444e391d318ee1cfe69692548e2b314c1e489cd12f646fc4e288e906b2280c3ad880b0d9e3714241848b0f461e8429886a701b2036c868865318c2187c3848a9b0cca07ec107853f0f9613c2353cb95079227344bd91bf009616a4720819503d2264c4e3894a8bb3012c4e6897b0792390409e81e1021e13947e4834b049902f610689cf15723c8c36786050ca6193c28880d9041a273c55c8f230d9e27344bd89cb142e120c2458c310bb2196c05e46618bfe38f205ec04b0792390409e819503d202f44b689908bb3012c1e48e41027a314c0f0866113b61d62235c683050717a4704411580fe199c1e4820d087211f41ac900d1a2e48fc87183890446089406c80db188643441418115225e144c32986550d9e1be437a8f2300ee2ab41a584e50e7e1d2c45c846b1d3617ac7044513988610e4474861908d62ab479188f30b522d545ca8c3118ee314c8ca90be88d723a41ac8dc5140611ac6298c6109e31c24332803f0a96150c2a38b89244111ae6138b75166a30ac61287631a5a488208ac667107e1be408a42838c0a199c21c88e906b2434432986cf0df21bd4791883f00ee2ab41a58d291aae139417a874b055a22e42068849121a1a9c630420d890601fc1ac85d90506307c2348c45041a10b46a2869b0d1e2eec62a8c3301ce491c30389cd1aea18ec29191c518dd08361418483183e11a462283dd17362c445898b9916b211f44748359041a138c27083c903c207d41a580770b32039c6a2868f18aa30cc94c86071c822b044ba8d631bce291c31d922b07161d6c29191eb044631bc457871109e111a634a8d448507120c4748359050610b428989fd0d361a3c2348ba71822303407392470c0e27144e68a031aea1d6c31d85110a46305441787dd0f4111a6347869b085a3d1c2348adb15ee0e1492386070fba1f5c4e28a0315fe1d74581446988d611a4497829111f9144e1418483127e144c34a8b7b15e6303c84f8c3e8a27120c49f842d06b24af468d85130e2a305c85c88d707921f7460a90971f191c563338d988507120c1ac828313fa1a6c3478715174e304460683c901ce181c6ac8c15045e35aa38ac68f0d3611f47a38d590e2a2bfc56d8af715de08bc67a471593fe1c5448249ff852207d47e249fd89060d6468d8d45182e42e446b83c901ce1f7460a8c0d045e148c4f0c38b1ab63542141c9e10d2a0a0a4f0d2b10a25270e2998eda92e3029c05091b6927f1bdc37d86e7127e2bcc4d08c0e915f2074640476791d215c42b78a1925591c563a484e5069624ba331c7091895) (ReplayFast.packedGroup 6 0x4c00a8891153a0f0c57b8357078e0f2454f8adf06da11a41c28fd91b461f8c5738af315fe2994577802311ca181c3ae90e71eb1224657b835711a201b40358015002600444488f7111fa2404579880b085a181c7ad88db0d36299c577836506da29a423880e7200e0f2456f8fd91b462bfc53285230eba249a803cd0b0a46451a7adc89112020e44036806b06da0f742384891802a004c0088a870dee2bcc57b8011002a004c3738a552072427457f86070d9e148c31b8a331b8a224446b873b20a21c2458b83a7123d224657b86f715e640e484e8aff0d9e3d6c38288909eb740e43678af70dee2bcc008801500261b9c52a909d15fe401c5818a951eb62c5c384889191220f8c56d50078c0e148c31b8a331a2a1d742a58cd70f621c24803509d919e427281ccaf70dee2bcc008801500261b9c52a86cf119e01bc01988db0d361cec5338aef2072425e84b8afea07323641ab80150026004429188910e122c5c48f9039093a2b9c575836514d20f1c2178d0a9123181c29186371472285c6d88cdb002a004c0088cd716061f6c3eb836514c2008c534804b22620f24117912b11220a3a828ce830cca2c0c29f9050a13f0d94571509d802a01bc01990978efa451c92550738a4608bc6615051919e0ea446a87caa09b15743e75039923e246c18f84ab013a21d4583503786da2972817c7b5022643d2803c84912362c5a7f9c705123d3f1640680229ad30e1c6b486369edf005400980110fae1f8c5328a6123262bba7a4c0e91e8f149428e8cae9e63202c40687a715fd3b865018aac9da317943654e5791a21a2c7c84e4d83f21d0c0e7891e9c7b1a2495b4e319052209c03b4e2387de3886080839e9c0b01cc03888449bff19ac6ddcf490f6935ae2a78551193d3566236846f00ed344e47f88fd08da11bc6894d4f91fe23f43d181b11c45352622f84611f6a01dc2de88fc9a733e14376890111fa117c23085bd00ed333e1778cce9a6305e43654d2783e61d62685c60701ce33d651d863a999f068c23d4cb5884a0b942154cad92ae10a418b9012970709243d14b5988860f141178b12965f3b045368a8e9657111c0f284ca962729bc4e4878915af231c1c34a778c36434437191fb0d8e2b5c36544d98dee23f448082f314ee01dc2dc874f0eb213640e8c1d103f129de0d481ad1c99294e2918609141b439c3c34a07849220a4413839d074206b403b49ff8ec20d6c50248af845232b2293c65b0f6a095c1dc83bd095e04aa25bc3ff121e095c79d42d78ee2447a140c449103223ca077c76106b6291a002c8e1101a1d744258a53121e24340e389ff05ae1ec47bf8f6f14f229fc53d802d0b4a29b46cb897b1522343c479923d112622540cd82db12a225340318949143212dc4e089691462255419985f7000a00ec01c8edf0502148c077813d237a2d5216bc84b11c2294c48789ff08fa24343ae880d007e0b5c2e98a7715222a3c5378a7b1b2e343c3c38dff07fe23c447984ed04ae16940cd82db115e149c50685530cba2c4a293c5a504ae07f423e8a071252149c3068b13940a2e541ab837d16d22bee1eb83b8915f00fc4574a7791c2212c529890d0ba60b5c01f890f13fe071c3ae880d247a224c4aa8a2b14ee1e1c66d8ab511e216842fb4a778ba6167c2fb4a5390961d74470880d15822afc5618a6f14f6365c5498d0f0f0e37fc1ff8ed111e223cc91e889505b607f42d282fb0336252c4a889bd13360ccc824823285af212c3ae88e1101a0b5c4868ac1158629bc549902f0f0d0b5e2a5884b11c2294c382854b109623844068a7711260b5c2f88dff15ea336c55a88f1161a1b3c347874e94ef00fc425875d11c220345488a8f151a29bc6cb8d571a1e1e1c6ff88f111e6243c16d8521033627fc457c94b115d294e3ae880d247a2df45488a8f14de365c3c38f5911e214445bc86cf0c32292e344864e85af00fc425875d11c2203444988950bea15943c38a6b19b6355c55a890f11e223cc4ff88af03360b5c4a549ff9096203418382fd07fe29dc44a49c788721b4c4b6c3891ad218e249cc3e7127124fe43c892291631dcc3ba8a94915f174c0e38c9c8ecf18442a1866a8e7f09b41f082a68e2b036c1ae83888a83110c1e389c914de0e3c1c380e301b6231c1ad87890f16205c40c8517195d144e3298655036236ea278d0811a1508363cd879d0b8102f64679072810f083421c88ed0912122c23e807f11d20d641fd80bd08e6144c2788b0d161e2e5c5aa8b9518da08bc49f8bb90d221a5c0fb83db20aa30c462184e70a460bac1a28479036206b40a8810f023a04642a0857714d627142e180870f1513c61fd88ed08e611f44748359161e2e5c2788bb90d221a5c0fb83db20aa310c27382eb068a11e40d881ad02a2043c08e81190a822ab479186d318c215dc2ff871b207115de00c801b008515066218c530c0e30c46e28a030cd219ac3ad87050a7e152c81c8c77116222a43e344f1972a2c3421c8483091623a41ac83c909e2039c92389c5139a273c694897b15723c8c47986d30db61b74618804b1c8204f40f489911326376c4a581bd230113c61e48b9516aa2c3421c8489091623a41ac8c430d1230c4629804b0a822acc55689c9142a37ac6948d571a2e438c1c48e91044a036406d84f118c2186c37186570a2215dc2b58a1923b9))) (q (q (ReplayFast.packedGroup 6 0xa5c27381cd1b0e04aa94cc3b70d36055a943c013002200541e18b0f20d229a4943929914c14a1e58783c3250e2362961c607002a004c008866b0a962a1a959c3c311b14a661e283c9153e176456d528f9fe64502834c89120d14a1e01a8aff002a004400991d514ca1d746b18a6d078622443f1802315de3d642918d11153a1e1c405906914d20e0c84a863ea3ab00bc019873f8fb61cfa8a7c6070cd53fb63628fa98bda2002799c8750e62248a0ddc1b903762442798c31106a535a61ed81211b912c1e09086911bbd00d6799803480df0c6c13b40358026004400a8b0f256629a4448806d006a01bc0198a9d1ad22c5c9438b070046475479887e10fa62984532884b000e4adc52e8a9f07ba12441dc825704ee026c18e83151f521e9c4218cdd101210ac36185929f531d6c3d984231fda29e26b4cb0f00da00d40198d69161647143ee88d91c960f8494784ad095e0d3c04e8fa92066246a6b4d14f08fa35a28a7cb0f111200d40199299229d4af618e8276a56f0cc42218fcea56722440188033255b0f5c1d05299a3aa1f4c951889100da01bc00887911086234c94c83b907820f8c48f867920b94a6600a801300de09dc04d831d062a248c94c8808a3ab01b401a806f00664752951c3e11fb135a60088013002a2a747988889161e2244036806b006200cc24e84a715d611dc57383a311ca29a46508ab91286433456f83e10fc235a2950c4c311e64a766cb89f0a5331af42c9529787b607dc26f529391ca23ca947c8910026247448f8fa910da076c8a6c2770781425e44883b9078204841fc4b07a29a425c5835287802a004c00888e1250d0bee18382faa51b081c0fe838685f70bec2615287953a3cce7998b06a3eb1dac8fa45c78b8e17e293fc515195d425e01a8033212d3cc600a801300223cc293dc51d0c6d3cc64068f31152a1dac57f52798da6238c47a52678c121b4c31c525f85aa130a92cc0e10185495e2168424a3c71a348f15255858610aa929c5d30f6149464f88d971cfd493e18a8802a4830b0c254842aa47f1b3c3a94b1991c21b4c3848b19229148ae22184c2a4430b2421451b1845646c289dc4412275486e38885470cc9484e3ed88dca407147449651f19222375425f51ef8dc6195a51dc0e714763a228f3c01500260044216844312022a728f2c80d11f1176634d85d8a3bb4914479509f8fc6427a8edc44924fd475e2fa8cb6a3ab1ea442191d38ed61e928e0c61b0cad46fe5508f918d1618647c845d987ea176281cc01500260044347869b15ee40e453351bb8a46342a8dcc015002600445508695257946de36d88f08bb300c401785d8a36b1a6c2ec51ab860225528d3c3a1099a0e8a8d2c2c30139279e30491a4889b24dc4f3844ca34b039c4e351a388a2108a448c015002600444488a9aa33f005400980110d9e1b9c52a86090c7146762cf85a11d75466e20a82c680c31c4403051998e3a247a8cac26909320efa798c03500663cc28c0c2c3100528fe4748a3e8eff365c3bf88f0a29718d41c5477f9ac6291c3bf8636a293238473f514783ee13a284fc02f0066427a89ac1dd03ae109a88fc72719d1427e1a682aaa12f20743d34fa990da21ac04e48919122427a7c1c68f1bd1265e8878997046527de69989f69caf28542b94dc38ebe1d844924d6980da00bc0198d25854e0aac18783529123004400980151a4a2a744488e5715e6233c6b48fa911ae236457f869307862bbc533852301ce370c7c183e115bd3e0e57783571be708bc7c14d698022004c00a8d25153a224472b88cf00de00cc84b88911be635a27c1c5231a220e2c46292d29dab005400980110fae1f8c5328ed514c135a657788911cae2bcc2918011002600546928a9d06ae35a43ed8a650eba3e0c53380e71b861e1c40588fd11fe1b3c2169115947618fa6e1c35714e629d46ba89cf0712370c31f4f838d263dbe1fb88da9ad32bbc4488e5715e6148c0088013002a349454e835714c208bc6b48a7314ea35d44e78387085a240436786e724c629526b4c22f0a460d5c8958d111016231447e88ff0d9e10b46b44d25802a004c0088d25150d3d6e5ac8a609a4b224472b8af3226a2bfc29191151a4a3d6c32d8357002a004c00888db1ede110c54f914b07e6039c530911f045e23bc889878e9edf224472b8af3226a2bfc2918d251eb60d5c00a801300223dbc011880d228e1f6c530822f1f0644aa8a3d1351eb644de1f087e6a26b44547ad88911cae233c00a801300de0044019924b0fa61f843ee880b14ca008c46d8d45002a004c0088a6115d6110c1989127162e0e9c6d4512791c2212c7e7511f802a004c00885230c7e28e451e8cdb139e0e2c1178adf0fc61f6c0118f5914c9349669291158d1e2242875c3e121b31a3c46e5037918a18ea803c75f0ec232ba7adcd7d112322447ad8afe9123004c008801506ca29a48038af31c1e299c57b8891153a0d5c467803500661e943e987e115de2994530909d206e491a6afcd5f027942762a5804b01ce181c4e589c5139a285c6e28d7512f615c474186391c8217c438286cf03c21d527adc011002600544488a9d06ca29a48038af31c1e299c57b8f5b06ae40dc81c5051a36a0e2a81bc439206d40e600a80130022342c2918a86a00f23447b8c6951f213d6e84f83c31eb6343456d4f5b8022) (ReplayFast.packedGroup 6 0x4a22585c3d3049d2c0e6558a9495ff1c4c243891491f3110c47c48af8a4a147445745d38cd6174c3344af7845a089c6574aef87b212448214a7180220114021835706b229c452e4adb87b20efa56ac0e71599228609483ba91231f8c46f452791923bfa012c7e311ad00569248d1680271dc443991808023004400a80130a4e009476c8ada804b149c00a80130022009496f443f90de2472036ca2d005f012c89885c70add009621f8011002a004c0178aa1025a009454e91b9161d01ae0e9812a806b22843aa402589660ddc0128b030a4e0054009801115aa00d4559806b152900d6293802516060ddc2598ad5002a004c0088a9b006a2bfc00a801300223d6a035c06d00d60ddc25988ed08f6224400a80130022328482488e311ca2c5c52a8a5d094e2b4465d8f3302fe469256ac03515fe00540098011101620345858a9510ba1dc456a8aeb8fb2370256ac77110ba01b400a83f91f221f5c16b87c904ea12de1a78fb8887f004400a80130a4e4b5c54f402f81ce00d457f802f002a004c008843f14c212dc5438acd8a4635bc96744b7806a2bfc11788c90716272c66d8df315dd10fe00a8013002210fc29340258a4e00540098011004a10fe1f08a9a822b10fc118838e813b14e43434025a5b22bac293803515fe2b545668015002600940088a6115ee12dc1eb83e314d2299c117809d1542186c52a86952372045454e86cf11c639fc5598541150d3dc608783c095ef00540098011013a2a847b88a9a813b027457b803515fe0054009801114c24b645758527005e467c5398a751aea273c58783d707c629a4533822f01ce3a241c786cf23cd467e01a8aff002a004c0088a610a4e467c11792dea33f00540088013006a2bfc3ae8d11150d425e08990968393059c24081c8a12f1c2c8a04ed987c62a6a579c54b0a46482a220c71d1235027600a80130022149c01792d9013a188438c8b0724ae0054008801314ce29845758a6907f23e443478af30d02039c087844112ea04f40258a8695c729b46884441806a2bfc1178a6d1bce3b7c6a8838f07160b7c2209298813b0054009801114c2295404e8ae295cf012c76c4ae395ce4b64575803515fe1d7484b92db15c5425e475803515fe00540098011159e0d644e28a03161e18248df4fe583ca03944ad409d802200540098a55006a2bfc53092d915d6149c017806d1fca11f4253809d09462c5c1a792db14d208bc84b8d0f14e629d466d8b0f1aea273c55a83e31f2241245338af3153a039c1c7919f23cd425e0098011002a29a44738a6125b22bac293802f101612dc1f18f9114ce2bcc0739097157e243c424884b1b7a2c2a84bc609006a2bfc117875d15aa00945368d631bce291c6a88639071e169c28e86d5087e425a7f2c011002a004c3d5852700d64b4c0c292dd1fca4b7e92b8ae29fcb0054009801114c200d457f8fe51ab63b7a96ec01100d61eac9698185002a004c52a852710164b6c5348fe5139a35d458783e31f22299c57980e70c12499c31c909515394b6e00880150026149c92bc3d715353f9600a801300222984293802f006a2bfc4488377045e3f941f18f9114ce2bcc0739257071d4a6601a8aff15aa00942d3851d212f4a644a44fe5a5b21eac4488013212e3f9413b52d98a4e0054009801125af0f7454d52d39122004c04b812922994b1609483c09fe712747f9528f8896038c1c7524f8e22113a8eac00500453b5676a8276a0d30c3c2734ed5863a493a293c015002600442938a9a8bb3183c9474527a58a149c01785d895bf126c09545d9806a2bfc0098011002a41a45348aef0bb2299c2348af30a46039c76a8a7314ea35d44e7863f0c761b3c30288c90c12181c1c58a55154608bc38c868f15be19fc3a791d52073177429c4ed5802a004400985d914ce41a4534846915e6039c01a8aff0a463b5401192cf15be4754532875d1eb21e1c54e880b1ff6236c573835911fe10b481c52cf845e37cc4638d10a58b236458752c38a2e1d7c3c55299959a00941ae835b1249027625284a301394a3e3848668a50f17fc459509f943217e2293c015002600442938a9a9db315142b74527806a2bfc84f8af315d600bc4488015002600448348a6911b6236434d868f14ce2bbc57b80e70a46181c31d8a331472345466d8db11daa008c76c8adf23aa29943ae854b0a4e380458b4f5ba3aa3d6a84fcf31096d38d60878e349e631a5446d44b7802a00440098a9a8067121c65b403191ce1c24488402f802a004c008802f15422a6c1e18015002600448348a69216e299c1e38469153d00be1e1803515fe224400a801300222c3c8348a69250e29e455f8f31162e00bc53383c9078e2b7c54f91d5213e299401183ff1096095c25b83b911d2124452e402fa50e2904587928f0bb2004c0088015078641a45348031005e2bac1e2803315bd4a3e0098011002a0f0c8348a6911220eec087812115ee176457583c515be47549618a649e63004c008801507862c3c8348a69251e2bac1e283c715be2b6c8ea8a651e624b145434f31806200bc019d29900da00bc01982a3054e1f8c79852c5806a2bfc3ae889107760ee4087812104ae2bdc303854b1bfd4a3e9438a4107862c3c448849d0776043c9628121251e2bda962c3c3112212741dc83bb0026004400a906914d2299c1e48adf2566)) (q (ReplayFast.packedGroup 6 0x23c5cf87391d4a10b478f8b870a462e3c40f8b931dd234843c3878f0eba4c3c1118b8b16ce1f6c1554d218c0e02340458a6b14e637146ba86690c76043c0738b6b1a4211742588db4a61f10b4046808b011e22fc463930f23d24cb61e48d0aa61f10b4690845d16e62dbc241833107964c3c4884ee987863bac3c388c71a163ba2775c60714e635d4775863aa64f3d3c47e42998f9e1f1c14c87eca56b26440f3406780ce2e5a92bc3a1018a3eba7b2c5090a713d8e1e0829907753b5e40f88fc9d2f078c2624e95830210a2749c14f02191fd6046808b011e1b4c38e90aa8c872034996878680cf4c9c333869516f62ddc0338b930c861f8c5b386670a463d8c5c5875b015e02b43fa88b910161e1c5398d330d1e1a6c5bf8af316c51fd63338f6317161d6c4248393015e02ac347875516fe1c143f7c6071e95190e0338b93015e02b45c786430fde22f2321c0af015a22ea033c77d07262334034864316d64ca40338b7b0cae2e3c07d87790eee2942033cf6300ce2e6c4068b8b000a2e7c5bb83930eb60234045808f265e1b4c75e90aa80cf3d8c5c588890efa199c1c9875b00ce01a447e880b10821fbc3fa8b9f12361c146b347f58c862dac1c9890108ba2dbc6908b7326462dfc7b18b8b1eca28fc5608a7b1dae3802321c66707261d6c7498b8f0ee2190c5c5868b1d2e2ddc5bd87871eb2202c99c464396fe2e2c749877d0cce01a45bb93290c864ad45cd8f590d2a2dea321cb8b0a961de43bb8a5100ce0ddc3be82530cce0e4c46788cd0eb60234045808f10161fd43c38edf0a462d9c5bd92570d32195c12b91fb018a1ed474a83e107761b2c673864308fa42ac5618031173d4ce647e8b9a9d272ddc3338e930d362d8a749c0690726199c3be8e9326722dec2918a731aea039c31d86070d1e2dfa99cc8cd2652195a749ca731aea199c34a806506ee2ddc06c8b7b021a148c3498e930c754cde94e84c4a66b140c29d533383021b2a998ce79121d4cbe2918e7b0f0e2304996ccdb156a23c2995c64f2653140c29b5327971e1dac5c34d678d2a359c5bd8b770c0e152c29186650f0e29b452053258a063ee2991c68f0ccd359e5bf87231acd4266307909900614c866e28d5724362144460890ca63f18748d6531d8aba1f1a98dc5111c5223c298cc1010ca54c5e413852f100217ac287531589224c4c0d08ca6a6270f441cf5311869a22d27f0c45d1fc149b664c926ca61f2b1c986c94309854c2e1de806f07754c2600f8106a60f0b1440352ff87420e740d692fea60b0d9c1ce930388b2116c03b530186d21dbc1d0839d0f461e940d685bd25ff0bcc03b4a8b80b22a2a964c2fd25914bf63ed8d5ca5f723c447a8813087a2522817cd151b8a4a0c332866d10aa23143088613205d4a0e68a8dc525054be63c0881aa5eb186497a52f78ede1e9a97ac68b0c9d4bce2df81b100ed185e30a8616a5e328a447386a9060a24442e881bf016a0634185894f12b232744c2892d22fa05ac1af8a46a5df4bb437e892f0522117c47f508d8d5e1aa40df819121194bb648088fd08c20a42975ccab08de2402974ca6f13922b5c3c552e78fb209ae13587c8a5cb205c75044a18942247a24fc87b093e2472971c90f1baa06ec17f8c9ca5c300b4015878ea5bf2b645b089509da3186c7688e72a5bb034482e52db96c6006400d801714cd4b6646883b9077a0764095529981960422762c1ad0209190e12b87e1170e1f6c5c58b7711aa4a641c987e300ce01a43f08841108e240414a8b870fb62e2c3ae8b7711aa246c48e86431923019c032849d1d89190e405808d0116019c047806908ba09941b282c7074203646488643119a1ddc3fa86cb14a242ac07d8b7b0c1219c629189268c872024469850b0196190c35e86710c554a66405875d10924a6296bc3a125a7032c7d752998f6629e453687870a463cc45bd5257815a02a415288d50545344e1978cb6802300446894d39802234e26a4c0111a9113c600884f09ab300446ac518f8022463a2bbc0110aed36960088da49c630044718501980224062856c011215902160088084940f00445034d4f8022353a289c0110a25136600884d89f8700447e151878022461a6c2c0111b09397e0088e5e9c870044721516b802245aa89cc011227141fe008907ea1b7004486d5079802241e2841c0112105024e0088092a0ef004483b409180220242021c01100852d1e0088b46812b004404a404580220112837c01120dd011e0088046967f004459f5085802242126f0c0111bc13ed60088fb4907f004441f492f802224ba4d4c0111351406e008901a9f5f00447d74e71802239c272dc0111cb50a4600882909b3300446cc4e478022391a731c0111cc5268600889a09c9300447244cc18022330267bc01119ed341e0088d0680ef004403b4cbd802232f2655c011195532fe0088cbe9d7b02bc0558ebc96072c0c34a8a9a9f7316f429b4b038022495c5288b0311a23ee432981ad12014a26473870912193ee6008925714a223ec3808fb8a4af1bdc47e51bf802223448df52498b5e164a8cdc2e52335479e1758352a37f1a2c83751b98346060a8d2c8490f9d467e17182c69db3004476c4fb9a0322a527c8c1a709c93d6e0d281849db321244258b3f14c937ce00880450086347a58bc39f07460fb41274b0f8022) (q (ReplayFast.packedGroup 6 0x246a9c9cbed17c22fa47ac8bdea723019400b8576a71f1d743c3538d8c1608a4658538b84d20ee29c4c1ad08f54e1e1f093858856085c13b5291959e37b4948537f895a4dfa9c1c735270321d448d537f90ee24729bec31f11014dee43a8c80a6f336bc567537780ca006400d801715394dd60ec8cf8a6e721d46275371863a44e29b7c1290d0144e60329138a6db011402183c0a6d72d645e7408786ee021a003c279000d271e30489c680ff241c03f53178eee4c5a774c6191dd12d6e1b88b5a90ff01940d0807690fb21f404d887ea4eb039c93a408784f2021a997c75d265d001e4838006a11f23a48474af780562bda457c02b115d35ae01f8d6a938f0d644e3407f86ee01fa8f6c8e523d943d601e90f4a62f15fc98b49e786b2279a87ecb0121f9470e47491c2938720c44e1528191ca4a026c2c6191b0941d62f69074a10b2334842511191ca4442973c86925cd1a9e47386a6a0f71dd483d53078ef24c1a9b4c86f231946561ec9194a5731a2495c4cbb86da32ea92ec2d324b945d618a917496c7178c5b153258f2e4c928cdc21d2335467e108919e91631dc4458536790ea31ca9b2c0650032005c00d8a64a6c7019400c801700362a7a035c0cd00d54d861e38d0aa6bf019400b801b00322cfa9aecbd504da31da6f8c0651be144e600c9138a6b725f451e535988ae24029abc47d121d3dc67b8866aa6ab00741218faea6a70dcc46953518c32234a9a7cd631d754d361c3838f06ba03b29a5cf810d894d2633988d6a68f012c1e5828ea68b0db425383b8a6870d9409083d507794d0600e81049b1f012c6c78c96a67f0d947d79257003a4c2a99ec2230f494cee472843923b94ce6080932787d60e82956c3d30739444621c88f29fdf0fdc46e4f2986ea234a786c36d19b90ac612b82b09d9b1f7446e4ec78422093a75fc0d907493af616288029aab18846aa4e9984ca0ee2728c01d0215344e1eb88d885fb131426582fd0669332e42f8b9f892e24725cdc01d041e3eba545c76103fa1e2242dca8b10b52e5e665825e9727186c4a24b8f803e04125c5ce7912292e1e787890e84c326741304b7f8eba1eca5bdc3e302552dde1b28afa96e7083c1274b6f86da3f725b5c81112912d9e5608deb22812d8e28285389637202c6724ad38d2e3c423fac60f0e123a0a333c19923a10e4e4428802815f00740c1406580ca2dec3338695172d02ae48881c30cd102a6223809f8dba23d2047c6db0a3e18da046c3291a25022e40a832f1129019603286670d362e5a033c6a911e215d4405880080cb2e5c0328b9f0cce2dfc3038b6301522e6c05780ab011a022c04783930eaa3af45bb87050fea42ac471806714823a0c3348b8b021e027c5598f7b0c6e3a242918b6b170e1dfe1eb80ad8fa6236204fcf2916e639fc6d98b6b16de129c6da406791c6181c0338d631b2e18e431b927911e21444291851f0a2a10b440582df170e3a643d087d311aa2e2c766854b0eca0d5c77640698efe14a2032c0a9173602bc05680ab11c201945c980690eaa1c145c7890d109222ec5cb8b7f16c62c6c04f8ad30fba1f8c3eb8b77170e2d9c5c58af30a9640bc5084b8f96fe02bc05580690eaa1c140328b930c0e2b046f586650a7e2e5c5bb8e8317161f5c16b8b8e80d30e4c5cb4065972e22240548b9b11c22dfc30380af015a02ac1c9875516ee1c147858b8b00ca2dcc03483e911b213a427387d3085a11f45c38911101a3fba034c08f011a022c8f48907015a02ac72883dd00fe3c34273406596c6181c4708b770e0a3c2c5c5865b120e023c0458739072618b4046806523d20f1c0738e5116ce0cc40258acd22222e1c3e9806880cb12cc38289070cb60234045806516de12c42418911158229466f58ebf0cd10196047808b0e72019c032836711a618a43138ec7020e2944956820f1a3d4c8e31388d2a223110c8248ab31ef627245ac863b071e2e1c2888223222101a6033880b00d21e8c560822308060a3a98dc05914be1c5a987c0e7071d4b4e08987130cd1454e1ec8fca9bb337146ab8dd899bf18a466f4ef784860e8a6d5c04b079636aa034c06700d2202c5c787a10a6a189c2c886c51dee367a5bfcb7f26462e5a7d3cac1157e3dec6cb931b0c6d38a62888e289e9f35849334f1f8da6498a778c8e112193bae472843311e53ba646886251acf041c1d14d2191a618a40834c938b221b12054c0a9172d32461638808887f1f5464943918662132a054d327101602bc0558f4f0eaa1c14333868f0d2a1a6c5b180a91d7a240421f839117163c7c6b38b86872310b45bb8067192234845c387d307222362690cb7b16fe181c40580670efa148c3c38a731dd635d472883650c76234c06c8e77163932465bd8b7f0c0e2ddc405808d0116023c8f480e7192219c45c34c9196f6023c046808b23d22dfc03387d311b20f0c64887a51a0a14442808fa71a1532463e9879f1ca2324221fcb7716fe202c21f91529923019c8778ef11cee33aa1c8c39507221e94682850111a510fe5bd860716c61df4291875d171e2e2c21f886f1a4229ac5398eeb1b8a35d446c86650c761f6c29f80d9231a32441b2827316393486033878f044639445b3912b16d60f5c1b28e2d25a6234a054c6670d2a2dec3478b7f0d362d8c5bb9327101602bc0558f4f0eaa1c1405680a90116) (ReplayFast.packedGroup 6 0x92c97f87a6a10f421c311868682c31c7c0b0548387e207dc0aa54818c0e3bb2a3fc30f06a14afe1f984e109c60d1c0d58076a33b467495f547d9f4224744359390a8f703f41cf547984da0ef2a3bc6d30d5951d6232846300ed51c6a3886c6a8e7186c73994718d8a05e4971c58900ed47de22188e113e62acc560922b098a412473f82d925c606548fb523f83c248faa37c8cd28db202455e91749bdb130c6f68386a8d71a2c74d501788be405aa34c3e111b9519e1e9836525fd07463ac81d10e9d519696c826500895166738945911fe23f4a31c6ff1ab10b2e17282caa8c307bc257811d03bd517e207840b06be0d8421e843b195d517611d839ca8b7240447e9459906a3562a2bcacf0eba36ba862c7c9218a1f2aa2ac2430f4d514e36c8cb6a8a312b400c544f85820062a26c87b1239512e13982650fd551262518018a88f11542298076a88b240ca21c46108be01daa20c6f7120223f42308da4a87f10ac0e983c0a87b144432c493f8e4e24faa1dc4910771497e3848f4a85b70b6c92f54398572108a979c86110c6005a032c06525e54bfe03292fea60b019498252ef80ca4bba976c06525d94c060329300961f0194587401180ca004269cc0651a7135260328d4889e301942784d5980ca35628c7c065231d15de03285769b4b01946d250bd80ca42f2718c0651c6140660329018a15b0194856408580ca0212503c065140d353e0328d4e8a27019428944d980ca13627e1c0651f85461e03291869f0b01947c24e4380ca390a8b5c06522d541fe032907ea1b7019486d507980ca41e2841c065210541de03290768033019400c401780ca005a00dc0650035421e03290869f6b01947da483f80ca20fa7dbc0651f6d24be032892e935301944d4501b80ca406a7bcc0651ef12a9e0328aa69ce301947384e5b80ca396a148c065052136660328d989c8f01947234e6380ca398a4d0c065134139260328e48998301946604d0380ca340a67bc06519ed341e0328d06809f01940274cf980ca33e203bc06500ed32f60328cbc995701946554cbf80ca32faa1bc2df08993d6e214842303aa3d6aa1acc630062323aa19c0652272005c00d8019008e1f32a18c0650dde1bac03b541f87aa0404a0f415f929a057c4ac542f85de094aa08c61906da352c3918689024e04a4491867f0bd64e44a088319085650b60d18184a8570f7c8725429878e1c52a13c0651ab223fca12c2f107454736032801b2399508e48e9371078150863a987570b6e180a981c0652605507e0328e21074213c4a0ec2ef036211daa0dc2f305e20e92a0cc0651956200a8e7c0650036473a9bac065077a1f2c9ba87c89f9b3f3444954178bce355631086cd1aaa1b14a0ac1a5272d504625484230632248a80ec1dd20394996932866aa81f14dc32b540d80ca1bd437c8076a8070dc400e8d1f07ae031458e4b8b90962e2c1ff53ff8dd61b2a585c8fb0c52189c54e88e1153123ee1498c8f11c63192149c8e111ce318a05ec06525d6503441288fb195620b40d281af017a0d9c9ff842907460b1458540bd80ca500c97594012116302ca068cab0e0206bc47d85bf017a00843bc836920ce0e8c73b82112706164c4048877281212bca0740bda8064baca00908b18164dfc032940325d6503465594012116302c41281af105a23ec149891d12360774a0485e5017a2c5c603429380ca500c975940d195650048458c0b035e23ec43a886f281212bc48f81db06ca0f041d1839f052609daa06c06528064baca0088ff08da356422e85b12116302ca0694112826233c3bb891f123a29742f68877002e48240ed83970775504e403880106320b1aa08c065281a500c47f845d25d650048458c0b1ab216c42368fb50ef2201c400831910ea5024a07c91f20ce1cdc73b540d80ca500c47f845d25d650048458c0b08da35642d8940728170c7c43a84af2813019400c801700362972a01c06525d6500c236892ea80f20044028779280b0c5c163540380ca23ac9759401203206bc1b2839f07ae3182a00c0650de21bcc6ac9018a5d7019497588fca7ff019422e9019120206bc1cf4e5f80ca397a448c3f31121482646788cd03b648229fec5e30a0a164a9fdc0210b1a0b220b0c0650b1201dc37481730d8d030e4a5892901be058406153f9824e0f029fbc23d20f94fd604b809b27e715749f8c01f02554fbe43d8922a7db180c3aa539783a64e5a9f5c1a703f14fa63e887c8a7cf1b4c51b53e581ba45f29f1c17908514f8615e8802a76307749d853df895e12b48f453dd888a0cbc26153db933208da9ecc1f70ead4f5e4d88948a7ab1c8439291e8824b049404853d395663dec75d53d183b2035a9e7c80b0be222ca495c36112554f363038f7ca797180c3a753c9800a2fb29e3c2e1069d4f16032874503ea406c45c53c384d2399a9e0c0bf02d535960258d64a77f28fc70b8eeaa77b1a3c33f53bb8a463dfa9dcc2750f914ede5238abf122d4ed617784228417082c15941c38e2624440e1866ea76715d440453b18e3647a29d7ceeb275b385c8e153ab9b2e3baa544cd5713f6244448686a90616174454453a98b1e16442ae53a78a464e962a58f7ea747181c73d53a18b6216529cfcee111e14e765ff822f17814e6e36686c5034a060a9cccc05101a2ffa9cbc0cd03054e56032891f26ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x55ee028853d003e2d0aab1c5b50a795516039807508ed33ae67595452b260064abd95812b1e558aac0c76f0f3a5632ab1d57b19d65514ac980190952546c20989030c363e04362870506e6124c188831f08fa144463f95492b023e1caa795630fc6565c640559994de1e1aacbd053190624445608abf14de365c3c388f32b2b30542218be6ab035524010958128ba1f9aac0c8b90b6a14daabdcceb2a8a564c00c83171be255ec3b7879d2b01564e0ee81d51ce556461988c14aaf755ecac7c7792b0555ee04b954500420074a8d818300e614daaa2cceb004255ecaa2876f0f3a563400c817f03ba1b247c085890a6956361b9831b2b170afc1105589895212ac00c5587a0a63202aa9c00518f9553eaa9954eaaf733acabd5585a0c623a46045583863e0c5c401558186de0882aa7d54f191d55fe6ab92a7190555ee01080510a6a1dbc3ce80730b5e55ecabec1dd03aa1b22abdc01d003237c40c183170d9623441105451895e5142a9ec1a1030533aea9e8ceb0c364832abcc5e7117133ae04c8ceb2a7a008400e853700e6060c768556586b226aaa9ec0212a7a1dbc3ce95650b02492aabbcbcf1802305c8668be882af055c0ac81a7021555d6620860718a155ce310867eaae3181c627556599d61c6cab2556f9342240aab6d4752ad70f441ce556997f6181c5fc55658132008400e954d8d9254fe0c180730a6954f6675809908ea0074010853b00e6060c38d86c899d70dcca9e861b19d654f4aa680212a7e14dc03a85af0b6a186c36285ed09225592ab3cac1122155963f1809b069e22e2ab1cc832a9e2444560956194de31a4aafcf872ab71e2caaacbeb045e2f42a9fd53f0bca552aaa7c8e1190154fea9e861b0d8a163c63f553daa9a0084a9e87dd00a154f638d954d2a8a557c01085350b5e4c1c3e8879d0ede0dcc23e953f2a9e1b24a9e841f1092088412b8c8d190255545608a7b2ab631daaafc73110d6553ca9e5555aaa6243aaa8c39d07460f54083554d86e6554430d8ceb06e6554430d95491da2104c48184a70a22553438285e5260e5554640545d87da5172aaacf8720a6554c63e8c832aaa4a9aaaec3ed07395536aa8861b004255343625551aa8a1c6caa8555b8f6e30b42a58c4eaab3152c616555798ea152c6174f879f0e31a2aaacac12a7729bca9d555391c2320aaa8d54f0f3a1dbc2538373004214d4a9e85af260e1b2443e841f0f820882aa7c76f16dd55362c08536aa974c1c63f55498eea234aaa3c265044155160108050aa871c6c36243eb873a0e8c1f58106aa831dd49a9553faa7e1604a22553f8d92104c481553d8f3a1dbc1b980210a6a16bc2da86c90bde107c2b087c3044154ee3c38c68aa73118403b55378b6a14d276cced9109622c453251d5a3aa298aa9ac0770b1241da9f1d30327c554ce0ec81d3085554c663c86d318b554be2a586070ad234cc511552d80e601d423c552b82b6411482a5529845e0f14145510386ea10aa649c6271925398e8818e62aa4f23343b495258d061a042f48f64a9870064a6155238b6a16ec3ac55218682547e24c84e6a71b3444663863f271a18daa8ec46d106e23faa8dc61b1da23e0436555198dda186c8c388fd104a36940d181ad1da21b2c7c08656aa2f22e4459830d05c21f7c1a7547b9d7618dc3048c489cd701dca3a947a830f188431281a51cd6061c2df85b1260d545646783a0aa271da43ea823d1a0954463469318891f27ac24751e38202478aa87c7690faa1f22859c1652165543639b87352271542e1b8836f160554260dc9204aa0f12bc3948922aa0b075c1b6842b203a0b9416454df8e6e1cd4a82827529be233c1b794e30f9d537e13a83c129be19f483d550586e2005c13a93f8aa0701141e05501887244448858408a9ff0dbc04854fd87b60efaa7dc86d123953e602782a2a9ef12b4257801aa9eb19546708104a9e709a41df54f18cae051c32754eb87be53aaa77c727123553b6a068653292e0412843c01b0aaa421aa75c4af29d304741df54e78b222002a72c0e717ea271c60f54e38ab2011aa43c129290d538600d8a94a9bf4b141e093f9290e5254a688042a58b12bc96254dd88861312a6dc3df20aa054aa6cc55b1f6e128c25294a2a98b5304a6254d7a6e21f2a99ec511267910fe3b4843ea9ab1dd43e7886710d20062a69c12909360f02a5dc55b09361264a5d54d18ab21f3aa67c7590e42180aa66c4910849532e3018758a993049ca4a54c7862222e2a62c1dd0bda0c7ca61c01700362a62a60c5ed03ba0c7c00c432b85b60cac147518983ca4622a5fc1270c4a1a1aa5ec49b1be20d941e8849927220ef2a5dc019295152e64398871272152de4338869272152d645d88b305da0d3aa59c999129952c639b8129095e025c7e487c5210e1a1c3128090a95f1644a09530da61a2ae2a56c36507a63f2aa55c3311f9d52a62ac855b002e011aa53c1a903f1529600d801700322a8aa51d43326be1eec4668686a94309d48b586868b8f15bc2e3857286a70aa415382e906a5527e1b283d327155276a4e81af281a041aa4ed497020e526e03b85330c9d525e03981a7292d526623b8073035206c4a4bc6030ea152563ba87730085524e7d78107292301c4127548f85d20d42a46c5dd0ab9522e34b940d0ca5522612183a0a90f21e443d9390a90b) (ReplayFast.packedGroup 6 0x580eac182bd20eb200c403858f1109334620f86cc923307649c8441b883633443c989192b0657f4010841d20ea077400d55e1abc2315a90acc071e462fba20ec627003e164420e491999a2106c3678511242a57f4298891918fe1f743f087190dce1cec6c69602ac1f2f645f99247177958363748076923357f448c9215883657f400f86272429582e3a385eeac075794aff8c832bc23aec7bd8ab32c0558266f887ceac0f06bc0d883a2abfb106c37195fcac0b0f4c716560397d63c8c60155fd99a21e743c995fd083555b61b2956cac03088404955ff97f2311c03f8be0abfb16ec92555fb87aa38b281ec2bb00321de481e55c586ca5712ae6c1d903aa02441b880d6ab8310e42198bdcab6b035c048559f97fe36cc60a4cd188361b8c6685593a8ea0e7aa63c31f298d538600d80192b4d49363ad87cf1f0d485627f841c9d9f0bd468f847299d73bbc20e4cd1883616ec29e4b439f5623d220ec41d0d99246639894f6883b06940ea8182883733ac90a8b43249a1e4cac18ecf0a62186cac98919083a575c04a95d30fba1f4c44288030836337248cc61b083a24646688802883b186c739841d19b9411e8fc845f08c2104403b85af100d3b3e82381dd1686485492687932b06570467595ef29c217b400d8ecf2ba5411e90a924d0f261e745a18c93208e162492554c5a6060e8a926cb432b3e186ca62890308be1184209924d00ed5316ae0959f168656d4afd921519d6564caeb87050c3611f493794e10d9621242f694c5083e006c9bb88e1100e2a1cae9875b0ee24d9448b8ac114f634bcae694a4abf7128c5a155c1894e2d0aa70c801100a233420f86caa08f1b1436488cd083e201a5a1cb4329c214c46759593242a1e4cac1879d0a66411c83a95c1096211a4ae9c01715355706a709593242a2d0c3c98ceb0f3a14c4299871d208f186cac1847d1ce61b1481f815d0306163c52e80710346067ca02890310062a7442488e52b8212c454c84f123d255944ee8abf208d3b3e3ee8eceab831b142c7885f27d9538690a8b430f26560c67594e103ba41d400d926cab031884ae054e1a42a2d0c3c98ceb192649b281fc629207e005aa03c1d5012218a4363526dabde574c29a4b43a9c233ac90a8b432b2656cca03801f002e17b4936540799d648545a195930c3649bc365818300e601c49949412a4db49b4a038536a9c3485418f926d29c14cd66368c8d1916560463b4b4388ea55f4a708b432b561b1483a85ed266a501e03a9406968711d45a1801b0d9614ec46695d380ea504aa70c31f2112501a90acceb29c2574c90a55f999be56b4afbccdf2b621b12aebc0170bca4ccaae9c79306da575c4695597a6662a529d8c36d26454cce3149332a42b538490a93b119d614c4ae984992b2e1c6cad355f598e6212c63e55978c361e4cacb44f186ca0f44278839cabbb30b45e88c73189e57745da554dab9e320a9d8d21509325534ae994e10f3a33ac63f87dd0fa61f8413b95ef2bea4ec41ee8d1f267e38b40a38e1cabeb1f4c3f0827707ba1e4c36495f51a8a1a6cadd83bd11a2565aafac6212b2d4ec638d93b1298601fca0455f391064d7aaf8c6270c522a6aaf1d5e3181157be2d784ff0a6956e634095b92ae557b6600884b180957ae9cb86c8abd355b41e885af1c5a568436455e7980e323403f8beeabbf243c64155d9a8ea0e8aabbcc0717de0d642045215aba655342588ceb2b3653843c995770a6248540495577abb21c14ae9954d09620c6ca70847d18fe1f743e987e10e32577cabb55e59812323caf1c07f17e155de61f95a319062444af08ac1158e181c63e8deb128619945f595770a9601fc5fb55e197f601fc5f155df9a3e043cad18c3f190624445608deb2282313aaeec54b2415576e1b2925707795766ae9954d0962026c7c08ceb2b361b124fbc9f70add5536a70879319d6553430d871d2b2d575e31395d58c522a52aa6c71d2a99574e04c8f812af957461ac842f0811573e5f5807f18055536a70879319d612bcacb86270c5256c4aa6559791a61b1c36280d32b615386acf861b2b2e33aca8d81812b621b14ac984a30e365382ae6c68b20dd56c67c084ff0129565e47e959f19d6565cac984992b6256ca9ced39d17b5572e34495beab8f186cae386c8ab8b0f4458e55c18e56006c00b906eab7f1a0474d93912b73049c2aa8046ab2f56e4acf95930c3633ac23e84b1063e0c6cadf87052b8a1c64acb86952b81565e04d95bd20e232043f285110f9e1d6c3b995972a36024c0668df70fd957261f088daab8f568432955c1ab82194aae2d59f2b2656e4258831f062256fcae1951b2b424342ae1c74111715706ad0951aab7f567c30d809b269556f627e855cab77033409555b9ab3e33aca8d81d52b6a1cc425695a8ab6f320463490531f0e1e1c66d8ab51f56563aadad59f2b67186c93786c4ab631c6cad455af80864c2aacfd59f08ea014431385030d96107446955ad8c4e2a52acfcceb2b3e56b2701c3651c0556b623a957d2b5a2d0cad59542ab5b11d4365862700a156ae313862901292d0e00d8017168614eaad4c01b2b4f005c54a55a583464e5aad1cc8311d2300aacfcceb2b3d5686063953cab3f11d4acd959dab3a1b2a838d0711901567604b957aab37189c3148092ab1f414c479558d99363baaac0c0051909)) (q (ReplayFast.packedGroup 6 0x18a45b38106abd31a6c6f44b67a0e236d47d6810f2bd21c146418c7d187e313c5b392a6ad8f01cc3f087dd2a8a5b1caa656c9ac7e5a4c1f192dcad8f3d74b5d83a30c525922b62c7f911a55b0e6338bcf182e2b3c5f456c199361e1ab5fc36507ae38b4469821516395af61988f14ad770e8c1ce83ef020d3d7646886cb240e3d72b5cc94321994eb69d68db2ad6b418c47a40d3ad6a034ab5bcdb31c2e28fab5ac6e31cb15ace4258a3ead63418c47a95c118162f6c8a48bf4ad5f5704b4c8bda968741c45a18c80ad5b106c8cc56aba7a636cab54c11d2721434e8698a3eaa17542c46940d391fa034ab53c8e92386399c48656a380fe28fc5ee4145877205141e0568f97ee120c60656878d2e4c62b34d13927220efab2dc5e90a71593e31087190d89593638c86c90e9e1a44b345615a7d61d4aae9c6292d25545e602807f17d945c60668042952f34cc54b40d381a631fa8abcc010906305a83fc1db03a61b223a2d171188d0ade38f86c881a758543c991570a66034c3ce841b2d46186c7f6907f2a2e200cb2a82b71ce6574c08b82e506961d1427255d3858e59341a295c30ca5545e43192f32cb541fe30d8fed2c9e200cb2a82b71ce641fc32996872ba541fe3a09516856f5a3c83f82b72c495a8eb0a879322ae186c7c05517aa2e200ab28c71f1ce6590c0e5926d914a1d528abd61501a61e4c20d95ef24da2004403821710c2513c10e965122ae0f02b50c71f0d92072c3aa568b833e3d72b00c0ff29153fb62c78fec867b0adc19e82f48287513cb0040d381a658543ce879308365a2cb3881430c3614cc3f595432d425a8cb4a836f2896513c110568b81a658543c9841b0faa5a2c30d8ee722d9455e0ed86c89f53163c7d44e67a2ae306a0a1d6150f26106c73387d5205a5a2c30d85331dce234c30194ff06de0dc45a381430d2e0fe2b45d02d0a6a49b4b4585b51f921c7c0e687549ccf034c73396150f3a1e4c20d87eb2ce2186c29995432d42180c0a1864b0d2e5a9c3a196a90032574ab54d6850d8206cc03b82b706760bd2b53ce730eaa067cb3441438ca61d649f5814b01ea050c1df944b00894ab61b292acad4b0bac23c569f807a1edab38d5ef0a6a49b440088072d0a01cc00e967101322212b46c1a31eb959f631080992cfa1cbc3634e6781a658543c9841b2d3e399c3ea968d28ea0d941e885af07721f04400568daa5a14d430d916da2da234a733d69f01a658543ce879308361fac733952d0a6a186caa196a12d465a341b79696ad470f6400b8269232a0d0408c94f8ad43550c38f967d0d8d399ea3a846306ca16bc4039413042e399a8b6d16d06de0dc452e807f14d1550e2c79542ad1b5804a2782e52d19580640193712c022212b4fd6152a8a11ccb4f8ee70c3614d2b4fc4732a8a58543ce85350fd6186cb02864b2c9206b4080858f0c060742b4ec37101255a6e20381bf02d95a4e46883c122725a4c02242d991360b6444940d38836034c399891ea3b310348ec8408acbb2f246288391182146ce2d491b2aa7f2394b2e4f81a9fe234a069d6150f26106ca9f861b0e3a3e0430d8ca91ce6234c49180d310ee47327c0c71d1f015a662218bf4ad2f0dc4b4ac3d9168d407e0d1901eaa7f58543ce879308361c74b4a88d10c52248cb48953f0d92179c9b8939107815a5638e95ef0d895a4e468826f07815a46468907d2b353e460d68f90ad1f01c40bb968d81260b1ab45d5ef24da5a1400c5689a96608caac8d59117995a0e9af907b167d589e0628042ac2b5854b1388fcac2b5984b0a56718306513c2f686c8ac2b5854b41967126695a1eb4285892caa200c15b964cad0b200418c8806ace359c463f56838e3a58ba8eac01726ee4d9400c91d529855a0662a8c4517e236e45dd567f84720882b3ec097110a590ab3dc097110959e643b9677856e200ab3ac17d012153fe1b894feace720348885671a05a1dc4b38926f0a6e58bc40093ff00e621cc0eb9624ace31dc481685630a7611d403a8807240e513ca0945778aee59be13483b907820f7cadd4f8192463e04362566d848a0e72b35c7191d3559a63aa81cb03f1599e0028c1aaccb0da4aa45663ab66546cb1e86529f03179c7c05615ac2a598630d8050acbf49bc903565d88721032b2dc019153559661e183beacaf1a0c062906eacab1de4b23d44f10055856b0e8c7f2c8e585403980750b5e0144b1786cb2c92481c835801d25e6201416386530686570ab29d2070b12590c38f8e72ac8705cc0be964300ed59460e9817d0782085c0485647ac8e31fab27c86325e64732b26c077058e03e4049564b8d06234c093877900855926362963d0d95591e93787e910ba3bd2b22c0172399590e8a18090ac8356841d1563f87760ee4021826f272158f60eb95a0ac7758e43f483d32c0a0a541df563991a61ef41e04577802e15dc89c83c0ac6f58ac48856358d921d440e595c6ac671a246ef563197fe120c60a562fa4de14dc2dd86c4ac5b30242418c1eac57300c2418c18ac5308bc5f856278dda158ab12c0170305588e1a18269064158861f4839e8bdf1c6c2f7561f80322a52b0ec5bb0dc614eab0dc7dd0a6d4886251836d244158662818f56abfb0af4403441b883657f4b0bc503276158563ef8536ac271e4c46955b5919e1de4ada54c586ce5312b08c2b91529) (ReplayFast.packedGroup 6 0x44ac5e855f38786575e63495d5985a2f446278beb187e2ed43038ad4aaf704147f5847509fe189c38f87dd2baa55ec36555d58d2a5b2aac5c9c9248d54d68dc9640a873310c3038c52a6db088cab650af9aae3714b1b8c3518ae31ec3a28e829fd7041427f850307d631fa7bbc87b24013d9e5f0822f178d3bc63038e82972708bc5ea4475ac2e041220ac5df0bda22e21f5c627240e3fb4b42801a820b3fac06981052baa58ba082c8fd01a63bc47f5841522521b2c20b8179240e11d41f596612a92041439880191f42584c46982150436014429b87e700ea11ec857834107e653e2082c0d31fd63bc420a91290d96105c21696612a921c1408295d52a9e2e4a082c41501a60fac7f584751de244a4365817926661f74b0d805100ea11ec85781050d2a194a778c4151fd6034c20d8ef12bee5a441b994389de344a4acb83730846087c7ab441588ea3fac069841b1eee105466f86c50d8e51c4b1d8ced02fe10641778ef12d8a248a778c5af2c36163c0698ef10ef2562c0a14ef18b5e586c2c7809326da200c3c995d6882b23f420d80d31ece3bc47bb91990836034c7b38feb082a54d499996e32baf1dc4b565535a4de105620d80d31ece11d47f587930fa63fb420a8cdc9de311d43ee80511a723bc27bbcfeb01a6106c4818f7728e20af465c536d910a1f4c9374f778836034c7f18feb26da5b7c02280432dce1b2ca9a8f76a6db4db420d80d31fc63facaf9926f26661b2cb5687711eef3ddc403536d8836034c7f189031de311d43ee80d324de4ccc53187e314c21f5c532851107d629a41178d5114d6355c54e80950126010c0228feb2c5e1c14903961b00ea01cc20d8ef088eb5b4c20d80d318fe5b6c7b396e51fd611d27b3d3070d8224fa23ac475119e1ff4999936c8ffb233c3608f6688eb5b8c23a96e30d820db421582c30ffa2a6cb2995d6ada731fc069841b1fc65ba2778cef12a6b233c1e04ef1ada654d4a6188491de13f8e1b98fe2add35b6c069841b2dda5ba2b70d6e30d8224fc7f6841508560af41618077035a2a6cb7095d6882b0dd420a839381260e4ab77d6cf2ddb1b0421296eb86ea2a6ab74d33315355b9e3608ad0adcb31fc7f58f0d01a55b8e3658419100d24fe1b9893eadc3076c06b56df8e660dd40c092412bad5b6e7f596db2c5d5b761b98a9aadb7034c63f8feb28e20af420d8cb918fe034c7f58ced19b95b661318320adaf09941dc829f04415b36afa890cad930dccb6b56918d8a1b1c2d7817900ed59868949596ac9b05fc215563b9fd6034ca38845f120558e63b88f569d531dd475456298bd217b43e7561f86e6562e3ba958b04e20062b08c2b9044157ce0698feb2bab1e4c7ab554b86e649927f5d6610c3618a446880d3083657bc7f5930726d93fae4668feb0c361e7492585b50c4253142b095ef0fba034c20d95d5233221f446888cd056e17bcb6b54c58fa6014298cd62917ad49960498095012257ca7f5c62911a2106c9b6861b2bde552c069439198fa30641c88bd0927f0b1421543eb81a6106c1b383eb127e16ec326943126063faca62493f81a60fac30d893f06ce1a5486880fb24ca22c4469526587d624fc34a90d101f6040c20d91990c365a1c069926513ca49bc29b962f240e01d42da871b26325ab43f1824f1d6e074298cc36700320afc211845103a149961b39612927f0fac30d893f01a6192c932926f26660d9c20d96870d1241fcb1d52658f3a14cca62493f87d6186c32980fb2632034c1b3841b127e4994937964f20fe58e2932c61b0ca624fc07d931924ca49bc3f4804f2c5e481c38d961101260f4cb34561186ce08ec00c82bf04c60d0c2118397054549963f2893f81f6040c1b38533260601dcb08842287d739641f580510f3a034c20d96cd26660d9c49f88d50d363eba1f5c3eb00a1473610b87ce927f034c20d96cd266631fc9838a9a856f05fc15b43eb81a6106cb6687930f3a0fac3ee87d3249616d449f4d678a96499249fd33323325b547ab964f0ac2466443e85ef26660d9c3a7871f2d9124e6acd82c887d71e74069841b2d9a4ccc1f5853500e616d449c893f0f3a44bc3c980d3266659343a796a10e3656f46b391cd1ead562eac58018a39b5a0cb4895f29acf5a148e6493fa6661c7449f86c91fd24fbc0bf961e87d7034c20d96cd07d614d403985b500ea1e4c6b38c7eadaf006415f826f0441359e99995352d0a2184b5091cc92730d9c22889391acd5b4e42f953487d7034c3c9841b2d9a14d42da83eb2da55b5698380952d9d5b4e3a7871b2da331fcb67c8012d0a22121f5c0d30a6a01cc20d96cd26661fac3ce836707d61e4c38e86c90832201c63f5611857a5842b66c3670b5e11d4981879d0846255ca62818110fe0af415c95b0a0ff41fc09556cb8c36592432956ad8126025404891d4ac3b00145ff516d84ea0ee2069c0d322da1a548688b672c3a186cb38d26f2c9155feb13930aa2db2d9c0284b93990231f4ac7957f15592d9e5b3951916ce396447e4b6781a65ab43c987dd0fc22d9c30d8b9322d9571e30180990bbe571a789d6851fda3c4a5c9c79317262d9e06987d30fba1e743c996ad0836492c72c967116cd5b1e84e8439248d57ae1f181d0aa9b57ac3404b6780e657bc72c87e10fba1e74b63954d2bde3d743e987dd0f3a0fa41d096490c42))) (q (q (ReplayFast.packedGroup 6 0x5c5aa55c43329555c766038c8b190a2e545868c7f17de4854940876b22225594b8985a9101606441568803100e25442c789b9110a0bdc159571b84921dac50387a6ae330464021557f86ca1e9c1d0876d0ede55fab8bd07507715c563cd882725fd5a5e3b187b0a0eb3b54b8a826f20e948b61b7969724592c6e6f38d9722222c6c68b51ef90163d5213ecc8d18fe20743b589db2e1a09f43d3824b0486504c2c891ef15355bde3b58944a3df18a44a24ce58c422512599c61b02065bda583c1770d8d09f64ed958518fe20743ef88892e1a322c13e8c30956f0164518859e84fb2fbc603835908722f5463b876b0efa021c7aa89c914f62c1c629854b19ca2ccc5f78c0706b210e45ca8b0d121e1edc55f827d1b2e27741c6921523da3ffc0cc8ab699cb27246728d16960f18845838bb90792491c1c48c4301b247ba7aac9df1582101c48782ad1ea95c5610b8ed4ae2710e41ac8406a3bf096c8ef4b3390922cca2cfc56f0ae2167c2fc57118e26245ab87c1e5196d5c363cc82ccae170f2409e51d7980610e45f549db8d661e443cd89db18fe209c71881792dfe2dbcb85818910162c345aa8b9518ee32146468c8b18622fbc6298c1d06aa212c4709049224e2ad4556832f06522a4c6ab889315fe493c8eb570b82f20d9c98196072e1310a43fb93330d9623443138429058a2a6ab83d4710d9223443fb8428ae0b320cb81d5f5121d5c0622982e70845276e4ed86b2adff511ca66c36d29995be6a188e72addf06a43aa56e98a1e024ab70c73119d15b7e619854b18a951262529448abe31b9c4814e9586ea3a527d4c36d08511ace06996e918fe1dacaf886b28d83189cb7d46b38d823ea4359958303ba5912af8c76b06e64c1c16296f90b12163c401824100ee22140bc9583127d1b06af896fb2dbe2a6a359cfa92d9e164436086bd0d66162449f96e12ddd5b7e1ba81812de2337c36696032b0616242c780772dbe005ab7ed60d28e15bee2c8850f100217acb6756f9a60e0b14110858f10060c744424e199c32243ab7bd4310cad5bd63b68a94ade7189c36386c502f2161403b56f18302337c65a960caa070414a8156eb88a63fd4b084e6b87ce39aab74cc7f0ed64604b1d87df01a65914b7583670f4e090cb7456df83b25b7ab75c76b2c764604b2287a702fe2ac465996eb049a129449f56eb85de0904b758428add33374313862901215b7e0d780d6a303218c8c0560d8dca58329ecc69127b14ed69da824cada32d8c343409d80364e4404e563b8b1e21844005637a3f610aaa7ec49129f9584e65a9430866f25544dd8336ab63162c00d554b92ae10a418b82c8a763045c03b505798322fac767cb8d169a2c148fb8c809aab041446944758302329a20dcddf16c61b340c08b6f020b1db43b7804281a70b3406981050b761b8cb3040d388360b3423a80d31fd231fa5b3c627003605fc36640d3820a16ec069963a8ac74ca47ab40d388ea041420d879316ce186ca18853101a6355435d8563057a415a6aac10516ce0b3429880d30c361e4ca1887d108ea1b34afe81812a96584a5b3c2cd0fa21f543c981050b7614d431393b11dce579a166c1050b7658dc166853c86ab30742218bee859b0414373841b233204142dd84752c6e1e74b6f8b670c4e13fc6aa96530fc2008400f879308361b340d29397030601dc04c809703965b3c13b82cd06aa508446a84e305d6139a1aac3551d9d355608286e72dbe2d9c27e84ff0c4e007cb1b8475020a16ec367841b0d9a06940c180770132025c0e596d11aaa56c4b748cb305ca0b84272851119165bb66218c07183a5aac62956e99102248aad8d6df16ce5b44ad88c7eada35b7c5b384ff0c4e11d4366801f020a06940c180990f265b44b6f8b6709fe189c23a86cd003e04140d28183039616ec03b86cf083631fc64c8cb31092229c17284e52dcf322c6468c072d6e3072b72c8d10d7232d2b71c09311015b7e3ce87932c6e04142dd93b124955b76afa8c82adb74c0c1b396baada7365cb48cc8317d6452460c56638bfe17baad8c85f1931158e3668563196a0dd4ad85057a862201c35d9056acc31f4c29e56538fba14f2b20c2e5100d58665e98c8718d630145f68bb7045e0f2400a5555a88e109a23ac41b233211d25a1cb4318d111d608286e708e92d0eaaa8cc288eb11d408285bb2c7511d623a87d30f26590408286b30d621c142dd86cf0dc61cec38d85352d9e320caa796cd157e365cb0c8d451685590623a81050b761f74b1dc6e30a7955461b2955088eb11d463f56378dc6041282bc36d196914ee5ac8ab288eb11d428181050d665a14b0d4475820a106c06984750b761ac482b853b2c260dd4b6e50578d6a50c42b18cb506ea2a522b1c373057210aa23ac1050836034c1b686b50d6210acb0982bd2862158a082c105003e189c27f850320ae11d436255b787c641faaced01f11aa1d4aabdc6950ea5415e48186cb240e234c20b91b888eb106c8cc84749fd73b045eb447588ea55ec08284ff0a060fac7f5841b20ae586c27f86272b6e5672a9dcf872a7556de28186270fc2320c601894500fe2faa82bc4ff0c4e007c2989056a0d717b44415057a0e2144436592072c92598c83591b911aa01c480f90570fb656da82bcc8320ae573ab0dc71b0e3e006ab0bd587158229bc63495f797d6) (ReplayFast.packedGroup 6 0x8e41198bef067a0a0440c96c0867b2c345aa8b95180e0d64470875d067a2acc5378f7b140a4b94688860d0c1608a4496894d0dba03a47a9433d980e0d6421c85230eba5ad436d833d0f1629ac53a8a03139e18c41c6433d972a027c58689491362376c1ac84390a461d745aa869f0b9e08a4519910f140a277c8ec81c122be05b2119c7051f265d2411c870504660a86a5780d32c1a258a119c23919160b3c1bb8c072e9230c413e8c6d1886148c4708c770eba2e545aa8b0d0e0a09e434f800315662ab45378f7b14f634a49728d11046618dc50286dd06be5a22119c8e1132e182c0fe81ff16fe242c2eb945f038246a2001c245069201c41678377180e30c4621852311c22e5458682791dc6324c19e8c1d2ea23bac0548a9b102e25440fd9143133621241198003147d08e66218c8b0e0a0a8411c8f939156208c7c9901a847308e4676526d96fe0c1c4874cedae9a034c6bc960d00ee51c466f8179119a2a6c49f82c52c76073c936880284735d345f79749186209f4636852311c231dc3ae8b9516aa2c3416783490472114c60e8ced1cfe2acc5378f7b25ca4e32676d74d0d9e337c6768a9b228658ec452817f0eaa073c65a42a1ae921c1458382a111565bc480d42a185425d22583c8232e9508e615e8e9504722a6a4b1cd7900ee5c1c5838a9a8b9f148c3ae809f045225248878a1d14060d74492854512c6173c2be4ee38d9e3b8c6d992f318395d6e30d864eaeb311641228367073910ee40c843b1ffd5d5e7758c189d0b3a146164f93ac1a1d3c3aa81f3033e3e4c34e570784760da4b1d81ed02e61d4c36386212e0d46a6464860d132e07f40ff8b7f1216215c2078407129e063c8d45755a8625be4362858910fe4702ba9c281129158ee3bc963b2ca3594400c4ebf84463afaa57c0210eee52ba583c629160d5c1e34e80fd264d59464319654a5e70f94499974f074a4bcc083503f8c3601d4371899f19265944ad0940e847308e415d82f4867b09141a4807100ea0f94a3a97072e9e0cf41d2903f020d5d4612286290d8e031cb0252f383e21d2c97988b8ae9f0fc48a3570783e224cab78c1792c1a5bbcb8342a18e0a0a829e8c3752de24f4400b574d8eee1644b1d918116cd4f8e1b393e300ed5c5e1b995468d6f233435b95fc8543034c1508d798c025c5a150cd79053a0a84982574b88b20d24ba54d7986ce4c0cba580772c1a05e46498cdf08520b1402180451af15d2e15e824505e95c261b393032e115d2613e87e899a30db430d8cd12e8a539c43088632c8a05fc65a96f8a9cf420c54d877729cd334625284a32c8a163c4308cd1100936b60c083752de236b4215872f0586005a841c77906e6420aba3d3071fc61624a23574586ea5bc2ba1c8e1156647dcba0c48500655cfe4e491f6ae7b21542a887b0ae7712942519644ae732aa464d9724ae6f29b44ee8aa912a2252c4dc8c9d0382102c1058408a8e750c4a395735966601dab93c0a3014a1322a9ece7319263c4c8e096432a79473e00b91ceaa735c9c80b9538ae6735644815731889e42fc488572f887a42fab96d01b27615cae431834509264f142725729a6060d9cb93c425084605e4b8e5725903211147ff4acb8eee2b2ab91c25b10ae2dfab90c5a90f0d5c7615e8076ae2f20842c496fb8dca1702b6bc03f007a1ed2b5cc6e71dad027e225809e998b144466282cc9d8f0b8c7634033815200cab3ec525102e1e1aaf8c1cb2adf067c0fc5485821e04fa971d4bd077548b603a94849fdb321c60293bf183509f613e8c8c9e2703ec8e046b39fda48b213ec27d2e1a3c4c3598c7f0ed6209436087a718ee3214603884b25c608f41238c311536504c66086290b1247e4ab78077183a06b40d18a3f23821b1c5608c430e0a1c646f58ef118a54b8e5ea8b0f180e32144128c1d2be228fc2418fed158e5ae45f7522d849633048fc4fed85de20943b582431ab21624a094fd181321c7c7c446b384fa1acc4128c7e9e2709f44178b478dce23f213ec27d1919276e36e86db129109f6b868c7f2e2e09f41b283d32e3509f6b8b8c3118fe1dac63b827d190a212c4ed8c0719165614b868bef1e262d1c629854b1fa22b0455f8deb14f6365c4ee8d2f0f6e1d9412b971d08fa0efc08790109fa35c5c6188c772e1a09f464589db180e32144258c7f0ed62fbc7898b4718a6152c13c8b9516aa2c34ac2890f147e4b2c927848b23d6253c04489d713823fb421c835910963ffc8938ab3066627246f58a7b05aa345c1c68fd102660f3a7f6c76b1016205440987a7129608f4123818925c6504a789c3c307b2307451f8b1b157d2d1e3108bef18fe1dac4ed8c07191609f4b86922d157e365c888921510161b3c3608f131fda1624b3e96452b0647f45ad8b46a45b1884b8b8c7f0ed631dc13e8c851096276c60395852e1a243c51f890d08fa30743828b5b2df648b459b96d72d295bee3b585912df6324cb8fc6cd034a38c2b8bc9db180e322c13e8c8517aa01fc5f79717158e250cb8f83c307a230742198fbaae3f5c5c563894304fa276c603807f17de0d945ea8c7f0ed63214b8697150d8255fc125824328262a6c2c4862900ee03dc0bb839f01ae10b42328119183a2ee419884830796130ab8bcc7f0ed609f44ed8c0700fe2fbc1b28c77190a212cac2890f147e11f460e83d12e2a)) (q (ReplayFast.packedGroup 6 0x583441497772cf25912bcfd7510fc958ee074963aaf3b246c001579b99525d26a839749124544fe89f8c5286530ca44278f14af33092c3d357978bce1652bcac2492c095b8e31486272b565b8abc9c60718955e46b688fdeaf1f026400f858b03061b32bc6d1f90d8e0bbc0d18076af1704a49c857218b4a5c82bc4cbe70eba2fa2bc3c5eb0bce143c04a57858132025c440577f9c621fc4374977eaf075834363503590ea40d2bc0d60d02c21b12bbfc1730d91505e2f59416ae3f186cb8f882922660b8e1718cb2aefb202c71887f111e205cc36786c8ae3f1644649971f295d5d5630d97552ef7091c899575d8ed65d72bbcc3e52e355dde2c78abca6f7246c9bd9709923e0c7cb8457758b1e2ceabb9ccbd05ca11dabb8c1cf03b20562bb7d59f2edb23c447a9399101a10cc60d44ed89da1ec27e2c01700323f14531559387ca564abb5c34709bd1946ad08650aed301cc2df89aaaecf311462a8e8917e15d9636387550396067cb12576383965682bafc4af095a5d7abb0c5b10d995d7eb7094e0ae2747a421c9408a83f2394b8951c186ca507a739ce7323820754ad0575d9006467c3d352f38b1e4bcaba8c0030e3a5d367068c7eae9712bc25696e12c895d262569644a8fb0db4a3e573b97125cd66768b74a8fb129ca3e9422ae5b006400d8a62ae535ca461456138d6a584ab94cc6718763bc46254cd1984630945ef860719a15c5e61e8c371e42308a4fcd625003627e2b84c4af26ed5b4639681d903aa5b4436646358c6a1e2ab83c1f50ea95bbe254908301254a4eae09292ab6756ccb6cc61b0d8e568432b43eb8eee16441f556b39006233c2154b3380e22cca565c62715955a5608d8042acdf217c220563b81c222bab08c6ed0c36240447e845d1ab216f42d995c3ac924702379ccab0de632fc480553da3f6546aa80ce91129553f615e8e948de31bc4a2188fea18f23a45cb90c684fb060404a400384fa000c3f250a784ae53f25cbc8e9214d13d6425875d17de2d545868c0711d2120c1ac8a3f15822afc53d8a0513ba0ffc70084f52aee101c060820506022e5aa73c6f111f951ce17782eb0545517e07f90d0a80332ac48153e391d2120c21783591ea94f163109142a71b500497552f3957a51ca8d4c779058a5c5a8afc3810f15296624c966e8dc3018c52c86e0a287189c3149464a2330b1411050898ef2088281fcc87183e5acc6044f93988200146224f7998a2001462a4f75817203b2771c10f2329000e0018c8c9d670dccb084e9986e610a26bcc8ab2dde0a42698c317084933461ac8a0294af0d6451d4a4b868a218c9e249c187a20d9403a89ab0bce22e417892fe93571b1475986c8932f1bb47388ed711fa0a447bc81a32a36470236fd01b10c642222cfd4470926139223aca6d1bce4464523433d803a041a001c00318fd0bf67778f28859b2de4291897084674ccc5504003ad72000a09ac3d902622d6cb4a4003800631fa098c36f1d31000eba48c310466322c4708c7704fa31b43ae8b95161a000c316869f0472292c629854b0262301c09a8ac1157e29bc4e48deb14f6365c4ee8cc525ca37f46978257109210ec6bc8e830cda2fbc90a88c9021e4744805819107863dd44d54135921a24448e1884908fa11d2098d749186231dc13e80031496314c2a586e30c36550c11c823318da0b3419e8131158237ac336810f06da5cec7b1413197de152c3718c8b11c21d747b48b9516aa09e4444890d1222212442b847d2eb61a5c4cb8bb9183a0d541e38487129e01640448a571462270436f89f1142629042cf8e830cda04d409888c905fa20648ee46df99162384316869f14da365c9728e7f20921b7c405818919a234c403b4dad97b6470c5ee4d798dc6186c32791c10206406c03b953d1a630d24ae14a4b8dc6593c93786e30c36292a676c0a701422df42a58570859b0b349378d3120350cf6583833c932f0d34a2384e50e9a07d4b96433da8625ca49f18077083e2cccb8482cc800708cc13e97490d3e2c345aa8b9518ee31b46188c8b18861d744708f6900062fbc1508a41157e2434488884908fa0cf460391c308eb30741ec834d0472139c27081f503e207dc03b972d009e0bbc2ff82a304d244e219ec47d188630c47788c531b5a1c647c994e68543148c3ae8a6d1b2e3444b3e8281013e08a44a4894d143a443c2be8a4706ba24b42a2898a8007322c4708c4308ea301c0018abf0679000e621875d180e30c42918a6d1b2e1e1c4058997158237ac7788c530e32000c150499791c20cf648891c308fa0cf460e447599162384618847514822afc4868911109211f4b94882129ce3bc46d68c5288eb2c1c61888e10eba3da42918a6d1b2e3444b3e878705ba202c23a8ac11bd63bc4629871919d911d64708b9516aa2c3448689111092215c23e803329ce11d460e4963a5ca231404745cf870218ea19ec239069a0f94a3a84e0847320840698d78846731fc64588e10e0a5d24119861b04722fbc2e78c0706b20cf4a1896f919261b140ae85890b1e01dc0b981772c8a2a6c431834305825b64b1d847d1016540219ec27d0e0a0cf22e7c70528e6208c66842398466186c382827d047250c464986c52c5e1624b9a4239ae921c14119823904fa0cf6411903e84732c1ca3942339916238413e8c6d18ee1d746188c430a46) (q (ReplayFast.packedGroup 6 0x35cc1af8fbd109224ac40595baabbb0d941f6811901e6347c14a83a0ab775514401977505ca5262ad3c36520c60fb4027914320ce234c3bb95a72b9a501c06c86cf1d563584bb655a787da450c25882691a3e51ccadd9782ab2736d40878b42ab1b0a843598fed2af70fb41b28e0f2286419c46987772d5a5584ab69593048a03dc03b556180e601d42c486e52f0226aa7f6c2a10fcd3f367e688f093832704605492ba0c61d746288c8916122d445c88c4118363fb49d78eeb10ae21543898ab3193a29bc502892b0f0d54ee1b290751a3e2bec0ec9583096136fe0878dbea6db005cb9651efab1a3d6289ec22301b238b24e0d61d18090a86359936d054231e435989c11c1a5584aef8c0117d210e41ac86b30fba319c6158c3d0a4631ec3f18bcf189a4cb45d9957b17d22e245a48b01179e300460b91572d860f14b9f4d7391d2283450291ee85431acc9b686b30fba270470682a118e21d746479063181630d43f18bd9188e577c3a286352bba2fca150c6b326da0a8462286b30fba31bc3ae8c331812270470695850fc6577c62a86070c6a2fc498c83592b4d0a86359936d054114ae1ac96c685431acc4e095df0fba3834ac287e305422bf45a28c29170a30ec5ff8bcd1896181c6b98be706b210e48548bb12af63054b1883c523ee3dec4e48a05011e0e2489e87630a5542a684e92469ae71f74a9d42a18d662704aef87dd1c1a56143f1875d054255846b98ae516da2fec5e08bf92ad22cb45fb8bf517b64e742a585232e720f142218cc323224ba436d97429ae71d743f18d73178a303466890a917bd35ce3f1977d2b821d746b99361979230445f183c506b23bfa6b9c5232b821d743f1854b0c0e464470797551ae62efc5e1835926c15df65788b7916722f1c5f08c0f159e0f14241973eaac3270435987dd2bbe54ee3f18634a2d3358c8b446359b1a0f5c278869b0c52189ca9d933e85431d7435995df04721f8c82a869f0c6a2b945b68bfb17822fe4ab48b2d17ee152c8c8956117b60a845098a4115e619ac5d2810f07ba07dc34d8158aac30fa4a3a8ebe8c6b1d7435995df04721f8c3ee95612efa2f146118cd117be29ac55689c506b210e41178f230c6a0e32bbec75d0fc61a7cabd9763179230dc5d68be306b210e4bbdc3c91dfd5d8e3ae87e30a960654291860723225d546b98bbf06b236246dc4d738c0e148c3ae8af3142628445368d63172e34546e28d7325ca1e1c75d8b2916d23c84b918e830dba23bc4859736aeab2e8c5d095dd86b208bcad3ca030cbf29ac68841958eba2bc45bc8b39178e2f847b38bab06b210e41e48f8d1e8600548e38817138a27348e8902f140625ec07181950cbe04eaabdc3dd0fc641540fb869b02b2056c3a981190dd2042a75fc5231c0e0d5c5018a6b1466344475f863a9c0f148c1cf839d01b2088c703556187d213c4ab695e90c52189ca9dd2d9282f083c02250578a96464424184330eba29e453f8a6d1b2e291c51292e501523ef474188572e6d13c61eb906706ca5afc469930b0eee589a0c1d0b709e21bac364907f030607546da4ae3a2e64cfa4e0c6b31382186c37186950e9e193c45580d2938331cc35987dd1382569c3f18ae30d1e363464188db078630fc82b957b18d1415e537962b20ad2b8e5718c809f57358ca0b8eba95c730b46348c3f1f0e41c42918c83160a2d345c68bd1189e30647d597390c0e152c8c8953b102e55841eb8d8d0d364cfcaee822315c6284aab0d56117d60f14ba1553baa765d465598ffeaaf730b4873c5232abd270635987e30fba577c4e0936d189e439c639536d8c361b8c4cf86952af65d8c32950e7a0e230b41ee854b1f0e30fc63486070a462d0c0878db50776557c1ab90e6968737fc335825714820ee41ab8a4693831accaef8c4f18e6569c9b689c1109211f48388b42a82f505c31d4b438d661f745a155df8d1e18846ef867f16c640d29b6c499093653824e0c6b31382313c34786211bbe55cc2f19034938341c4640975113812d0e6168f871a5e339c56195de93831acc23485ff01321f747c387e3187e181c6348c2d0a462d0c367875503ea135403b88b91382202caaf8a0d124e336c55a8beb06fe23ca5a1c52319864db45a15751813201cc37285811355569e48d886d2dc2247c257945129ee569ab8fc2e905de1392b3cc61b0dda3f0aa0ac91b282a247aa73c83929cd505e0cc86e08d671acc63f5415a82e4df281ac6c5282a1b327c0c24705e91acebcf970d00061dac7c08825206a1e9c35996791562200cb76c8771f2a5912b3cc76b104a1e9cbbd823d198252bc54d94130c521624bc64f81aea23e0431386291536188462988d1180e322c472979f0ed65c3463b8003047a30c43d3854b2f3a212443a88770fe65914110977d04ae2acc53d87b69f033e0471f80029f035e7cb8680032cf221d443b96451f02324c36386c502fa05cc2c48a9b00ee09048994f8180065e7cb868c8b2cf221d443b96451f0231dcb7680032da2247a7c0c76b2e3e3e02b3cc0032f365e7cb8697512eaa322c63b96792dd95d46ba887eaaddb310c62986070d9e301c60e843311ca23d45598deb1ef61dac5aa8b0d18625bb42a585150cd6199475581c52f2225145f757918166181c21988e511ea2acc7bd8aad06b23a245018765216159e63b580032f22) (ReplayFast.packedGroup 6 0x200c2c78885093247f4b4e83b8a07b465c6974fed86ae231c7de847d168742d45a14e2f998a2b8a0c1c1830d66186c3718ae32cbe56ca0c1c18301860a8434f8e3f013a0c868cc891b10920c8425784ad1c5e31a443a94f728a2005c5314e2f90923fb481e880d1c5e2fec8ced3a717ed427e9b994a4a07b1d746028c512aea30bc5f688e51e420d648cb4fed9e3a310204ec621013938be406875d252623945598aad14de3d646684a5994b20014b6e8c47277630d252ccc89188230bcafa93ba83071acc06182a10d3e060c7c3958714b218849de868f0a7e35147178c6f188a30cc57d93ba9c5f27049498ab314de31a46b987871882148c6174a59a13e40f20c1cfed054229640c18e2f2c19427eac38c832bea31a4789cf79000a3e4c61795572775060e7f68a592ac214f40c14a5999261acc06182a10d3e3c4c8ce8a59207a377683189c11bba35cc61d8c2918e2312c303854b1e16018438991aa9bbb27048318c5119122c245c88c412aea31ac6178c1b17da1d74291848306b22e5c5068ddd2a5e2afc40c85a30dba4a9484f4a5987c2383c8a195610d8e550c3019765012e29628cecc930c421b144698b630ef241c634394bf0085419642596a28767545c644418383060eca3fccc51188231ac9d18c2e87671b3c15095871f0e41c406186b30d3e4194aef83b3187e27e44e08beb06b21fe24fccb111732321c6378c3318aa2bec67547f993824e7c3fc97928767577c1f086e90dca58341a38e0f1a8a013c8a187492a4213a4273947309360ecc13289f911a65e3c3bd50659906545caf189c1000a40ae03f8be695f7321c4258c8e8fff31ac4258c708ff31d746b99575273d0cee04c967a86432c445cc8c8718de31146198ceb18a9060e3598fed0d9e030c150869f07c22becb0695df0dd238bc0c18f1311a61d6c3bc96ad1c1e0434815858f0d761fe43ff80d702464754134833b064211f46ee903d96222e646438c6f188a30cc6478c55109633aa6eed06313825ac45598aad14de355c5998359140a55d46ee8744a05740d436683bb077a05f413484b09e270dbc1b896ac9c5f233446886290c4e5ab413282bb2cfd2bee3598fed07c21b3c06182a12c1a577c374834711b6383c3a38749009e450c086952109ce13a40c1847d09360bcca39856123aa40f412b83b3076e40acb5688d301ae21243ad815d0f6629e45368d6313ba2bec83189c12aca2cce9c98be695f75d9c5dd492b8b7e211a3cac76f20c9060e565978f0abd030e061861b0d660f5c1b2892b2e1a1f845998791245a50c403b92f51e26193c34c818308ee0e74121930b0086161483f41838c360d941eb922d2862193c34c8f1325ea2ccc03b879504861e9c2d981828f2b0d941eb930b1c5e04aa3c8c7950f2255fa495c3650d660f5c061861b054224ac9c188d3233a20f477780d3166647bc3bd821b042a347c57d8e2d095e040409551ef86ca234cbc7850d29ee40d46da519da3de247a495c92b107a3cde0698ae29c5f0d9404b849b04ee2bea571c61b0dc61a54327492b86ca0f5c30d906709e24184b1796ad1e2603ec71794308187030c359892b0fc20a841eb836515c6343448d933f26aa5b8c79b4ae386ca5c343b59715128a55fc3148627048656ba061c6b3018624ac3f082a107ae0d948b98ae326aa092c985812722e60d941eb86211f061a3cadc9499293a0e7a061d5a71902569c359892b0fc25c3415080c29493176c2d686028187320c616907118fa57d41eb80c3189e300c2a593bf1492043c5828b4d171a30fc30380610cd629045228deb1ac6365c50b8ac1233a4a047ff972f121d29261b283d726164d54af48c18818757d41b2880b102a204cabf8c03160a2d345c68bd1187e313c12195710a960184985810f0cd629145248deb19ce2b049398d2f121e231c3b180c323d5569e359892b05425052aa9c36926a93cae3b587a70d82092c12194130b1e554cacd8f2b0125554e442975ca82b1dac3f0970d07ae0d944a297150c52189c3d390750486010c68f492b925650547f695a719012b8e1eb8ae2a82b24ac9c1955318d25054ad3d3832b2550567d58c68a7071884150809d923e505448d96d127060c7c04e5395a72a19faac6d6271639554e49582a10d662704ac68f831ae6554c644558dab1a564c49555a18a4630d2ac9c6b30c42419c150836511a61ddcb5694bf024e2d8c29c8d1f0d9a026414a95a12c095636150892b2b1a3eae31084f10d6524ae150869f12562c445cc8c8718de311462a9593123621247d5559398de0a846438b9916221a7c647884b1f5730cc675c6070a463c849d28a791022203c7d5492b854224ac675959318d133ae359919912364df42f387e707da34341b2914311a633ac362559392560a84ac6d553190524ae359892b18765634625860717fe23941508c6b0d6631c47f68c290a963c2c03087132af646ae4258bff11ca2e145a28afd182a58c421993bf147e5adc7de881510262b0455f86dd14f627744a487b72356101a495c6b3125656368cc91ef923621dc43a8ff69e3b20345fc8c0f2e2e3c747754ff7895e4dc49c88d1e92570a844e0958d125635ce4068005188e30d48f78c2092570a84ac689c120c61acc7f683ed0eba31446448c412aea30bc60d95570a463afc21984832b26569c34d95dd1fee))))) (q (q (q (ReplayFast.packedGroup 6 0x1e8caf7921c9d9f57045da8beb06b239f44e48c832c563b3a8e9caf116f22ce46238c2317c22eac5e3848323ee152c02589c9142a15bc7a18c3f0a22088c8e951978906465a916c51521e946763b5881d0f421e8caf7824b0486504a8a1c76b103a1e843d195ef048e08f4a0950b18a96181c4e48deb140a0e34778866b0ec61d9407081c5216138a607383c71a1638a499d50cb8486341278ed5ef1bbb5a148cf8806804f577c0138c4518aa31e4604809d0d3e3774647958513f231546378c79186633441ac8d1317e13346303875d19a137760138c7918de31145cc8b110d3e246c4248c3319d6321cb709708804f577c04e8385004d0c8634d90ca804f009c1908c66804f3c740138ddd18024e644e08bfb123621248ce4ddd9e3a009c04e832118ea305c6268c2b101a148c7758ab31ef627248a18d130d362fa46dc8bb28643009c04e8d131bba0274689869f0641465e21983592459450e46f8d8d07c25b0a7c9d575000a1d1278ec027187a30ec6208f93188e246c4248f1c804f450c1ee809d1afa450c8cb83d707c20f8c0138bff2ad22f6c5e08ba523df4a945fb4027a2860f8c1f083d7232e009c82bcc67164731345f48bcf1766181c9528c2a804f450c1eb95c111ca0f848cb802715fa2d145c28c151646312c5f38bcd0c0e0d6492389c514063e1c7068c712c6248b2013c09d11ae1d748a183d72b820f848cb802726c2394a013d14307c20f5cae088e507c6465c1e1809d0c0e4dcc0138ae116522da45ee8ba317be2fcc5df854b09064644579905723de284c50897230dba1b6cb9b902ea6e74664706975ea6cf22f445d8823110d465e1ee8bf918760f5c1f0977d232d4d5630392a587922b52941d77b179146ee073843906b223943038a0314662ab44e28db922221e141c6419591ca308c61b8c470a960652801c34d05520aac107942f04a613a41789002a32f311c7068c3ea287027446c4cd1a32e450a013c3592b82009c6688c11174e46ec6064cd18eba0d64472928301ce0e244e589c51392339c5018cd122861d145be8b3d090647da941c35911ca2ef45908b6117522eb424191f714f6450a040d1ed0102102292dcf93187548b61e380e72407496c8fb51ef8c0e1d746d996b7275a2acc42a88570e263dec50289590c6e0d7c1b09202a357181c8a8d1c3172e2afa7d7c3650c52189c96c94171f5d450e303875d1402336c2918f212a5e1e1c42493ce820f031c0d08106a13b30348a88ba6a0eb0f245de50658eba148c6c447f98ff231d2359cf010d653fb65df8ec117b91ace00f86292f2e1b3204ec09d0d661b9c75294e711fa20946d28fc3834606a47c486c90bb61d527d5c127261539169418a8d113535e68c394e71ab12a5e75286e71c8a268467785b92d4226aa359c6b3013a35e41f086e72bbe2a5a6c4cd890c6d35e604e87e71d4a1b9c6bc88fc9bdb2fcc61a8bd90e8a41ca6a1c52319852b5e3738ea511fa35642d985b92d425da254bce0f22863f0a061c2f12836030c1ce46c1aa3a3304a2d43cd8fc20f5c3c88944813b1acc04e83cd2e1a2b8a1e6c2a1013a1acc371869515c649bc06985bd2b8e58d205dc3311bd9027604e80bb2332246c9b3891b063e12bc9b240c38192041a05dc09d187a02ec5f482a1013a31ec60086b30186319c0c1c7e100fd030e04e8c79180223941508c7517122d2458086b3101a44445598a6f1ef630acaef852322b231343c382310c0e4f34047863b0dba038480340bb813a31cc1bb82a1013a31e463d8c3d1802239463a8b8916922c04359941518ce203405d8c4d0c0e030c13c957b1856305c8ab8523279a4efc9d78eeb0dba1b6c03088530e262acc55c90fd12b232745378f7b12864f744ea87870c764f941e640c385421acca0a87e681771acc15094152b263eaa04ec6b303065c3457182a10d66060c05d809d0fc25c340618e3f1c1e2a5c6048c4518662f5c62a8bf10d82307c1ac842f15ad2a5e54b8beb180630fc5e8843906b2313c6168ad7a1522ed254bc91b233212bc67c831f10ea14ac56594a527be5144b89801725b60d645508a8721522982360c91b10ea5c22295c91f2816246a05dc0bb2bbe1aca05dc6b303065c3457186b303061f8406182a12bca0a8406186b303065c3429587e120c657fc1d995e10c0e02ec3608a9715ca2db46058c03165a2f045fb8bf510961dac03083c5088640f495b880b102a204c3d397430446272456b4a978c0e1f8482a843900fe41d46418c3517b2308434d83e30ed6152c1e28331163627c452084cb1a8619aa360c60720c6231c1ac8ae516da302c5968bc117ee2fd44258061078a4adc6978815102629ecba140bb8c0e418c5ed8bf323162efc5ee8bdf15c22ca45b495c120ca120c9df96b70a962b0455f8fbd102a204c36e8deb14f628144ee894d0cd649cc3b18409017624b2295c6b3152e1f84707852b07ba418cb8695ff2bc2181c7f6907517822fdc5d280e7213a0f24854838b085a300c11186c1226638c40fa90b589c613a424c8350a0eb10e403f960f186a2f6484e8bbc9fdb0d646058bf71096152c7f6452b980a31446208bd3185e14ac5db4a978d66383c1ee87e12e1a2fcc5f6918b177e2f7c5f18ba30a96012cae786c1101620a4718960d03ea1d542f88893152e15c2360c76b0f4e1b0483a8ab1100e) (ReplayFast.packedGroup 6 0x3a0405441bd8eca1d8c3ae88e50c0e174c40a832f25022acc55a8aad1bd62a4c69487ad0cd619942e481bd10964efa2e4c5d70b9222620dec1c50e2e296c52f813700b206f423f95d08f5b1eb404545d391ca10bc1ac89990db615442e989c50906384a4ccc8e5085e0d643038e7f15662ab47bd8deb1a52331c4968983136a47640de816d038219a22e9c8e5085e0d643038551126e25244e289c9130a26c44928d291b8a2acc8ec81bd235e174cab7496f804e31b404e87b986ee26222a8c949129a24944cc80e107120e341e282348a53009c60e80271886301c64588e506b2314c3038a471482280467388cb13c6280c5568a05085e31dc5aa8b95161a1a7c4798db30152202c2d495651946476c63f8c6d129624dc4a4894d0ed625bc4c289b114124f8c294956f0aa2175c2e987b9037a4ffc10291d88a530d643038a4714823a0c294556f885e23944798db30b520d64ab781c124eb1204ae8452986b2181c5238a411196278c5018a331dda45042a781bd0a52574431d848124e955960138c07085e23946218c530c0e0d645018aad11e636cc2d4880b015228145608c77190a55946369571191a120c63f876b1ea955c621788e50c0e0d645018aad11e636cc2d480a9138a291c5208a0119ce232c4f18b55172a2c3434f89071862152c778866b038a043cab785d70f72095c2d582dd23da3d0c23e9658aadf1c5c52d8a5f1296016423f91ecaacb23945aa8b95161a206463f894b2aca323451f91c310ae1c4c8c88c9caacb217cba58920aa7f212c863552f902208c468752f18c124bc2857d5a3215d4bee94092faaa3b0694a9f509991aa54ba823c825208d3ebe47390989f5718847d74793803a3eaa3c8c7930f2154663979580a94712b4a51549983ba5262a3bc77728ed5176304945ca4b30d7492c53f986e24fe298ac45b2629436ea8c90da9ccb5474497945a9cc7398c73289a0aabf21bc48d871d0ee21c9c48e81dd1be21f3c9af83171012560c2d993fca5e300a49784a8991ce2a22aa6c8e12e813d564748f54a5f7239497d53d183024f421e6cee7079952ae47294aaaa9701c4b78553f83ea5672a97c3dd2bd55486310954caa271df4aaf4d8f8792363a990c7112641021e483808689b31a5426c51918aa246427e1c8e91f853eae1b88faa8f231da43c84337814a0cdaa82c3672a95537e1b996eaa9b71864adf54bf8c32572a8eac01b23a9528e43d94dea93b4e44a515499812e5412a4bc1af292d509e03a9426995b0d9c656400786ee001a7e2c01b1f89522638f977e9fef0c7c7fb540783ba501aa3bc8cd2b6951ce31395d2a8c30084a89545fa9b60552a2ec8e328ed50462539410a6770d6499d52598c1a4962a0dc69728bd1b7e03886dea81721dcb7744a18e5212829ffc3592a7d4fee344966a883b107464953f791ca55929f2c36928b94f7e3949460a79f0f64a904e618d2239829ddc76f27ed4e4e30d93fea62b0d9498a516b84ea45aa83cc77920f14e0e376975a9c070f44701537d86d252229bdc09b27f5270e3b489c2882f105cb46533d920e561296ec1cb2d1519e633c92dca49313fc924406585e6019212ec94b1292327412e8924a60323a4ba68c8ca3a7028c05284caa28720948bb425d909e09743d942fb909e0bec3d9511d909a327279ec48510ae2452148c0b523b1009e01382911e7a397c3738ad71d4a23f47d98cab034606a484fc6c90eaa163c3014fef8ed620943d08f1d9e3a1e8a7e1c483147e4474ae84f9d919a189c6824f898b66210279ec0270dce2b5c75288fd05e62a5c7d98fc308e10a4601396b9004e392436086e71d4a23f47d982910352068c3aa85ff1f1100ce8c3882f006623f43b68cc105de0bac7cb95371179353e2918bf68067539c4178d4e804f00cc013809d0d1e23743108681075635560938d549d9f0eac4694e9d84924ab2714c6131d3929a61219300806700cc04e8384928325047914033813a344c0198c79183e3114604809d17e20d642178a6921462eec73e89c51aae4dec81f8c8e94d300cc013809d1f3e48746404989a2864872019c09d1a2600ca295cd571e7900ce013809d1d9e14ac83190a323a626245d28ae516da30045fc8b2d17ea302c5ed8c05078e110c601876b14d22acc56091f72292476c92784850db600ca534c0e71ef627246dc933d071d2626295809d1d9e26245ee8f9d18412626ae0852b013a009c85191d31d9e3fbc3b592171c522fa45f68be115c22ca45b48bf31746212c3038a3f277e5adc560880b1026205436786dd1ef61e843d1894919261444534863b03f6084406e8925100e153c3b18575131138a63b590a31c523e767ce807e9c530d646238e2917793fbeae08c3f17d60d64641807f2bea0f8451f88dd15821a6c4e48e7d1769295e34d8fee8a57466448d831f095e14ac9b18875183114ae013809d11b23b3c46b919912360c7c257869b078614ac52b909e8a5714ac6014a57895e246c18f809d2b82295c3b58875242e4f7ca7b92db28a20d647148aa094af57049be85e10bce30fc5da93730d9e295c5f553738eaa55bc3644ecf804e02749b990a31f3e23641e1921d23a63b3c6008b0116922e2461e8c1717d231ec8cb8bb2a3a730dc5fd8af516fa2cf46088be318ae465c5d64ecf9832300cae08ecf23a548763b5881d0f42)) (q (ReplayFast.packedGroup 6 0x358c6f3808f0a5202044138e310c0607d43ac869b279e583a040c8c70eb60ddcb4295ef0f421f84707960e8067231c38e871b0e0a0ddc04086e71d4a23f421682f31f6611c40d48033037a30f463d8c172d4e2b044e48e7d17661a6ca6541bd918a22fc3ae81bd1312180c3ac869b1b22384c4128b4318f9384e3ae88c5117e2bb66358f0b185100ce0198ed71f0d262661f8825187506f688d8c708103231c45f871d0e361c7c382869f010206f45808b8926ca31ec60b8c7905ee455c9d693af12221b6c36e8abf1b2e27748f6941f12a226e492e41bd8d3e1c1438e8081118a1d6c45f871b06ee1d744c481bd2d4e01fc6d78ac10fc237ac7098aed18a9384eb538abf1b2e0ddc949880b0f4257bcb678c7d189e2d0e7858c2c837b020445f8c5716ba322458a8b9d1842323c61a8ef1037a29046cb80a89313262c6d787dd131258ac6278b43185936beb188c4b18522d0e4888a97936e3bc24c5cc71190625063ee89888683012438e871b0e3e1c141a08c3d189a300463d8607172e2afc4a0898b1c2631e24c5cc3d189a181c6008c7b11d20d6450189c5144635d41bb8439131633445d98c2b01ce36e492383890a462f3c1e18fd918cd262e600843918f623a41ac8a03155a2e5c55f8b8916022d2463a9111218e5ad404f91db122216a442890be9283470c60b434180921c7438d871f0e0a0d045fd9569181650244a08a9717f25024ab48bfb267a2fdc2a5948106ae0f7424c8b429283302c5fc869f12821b9c47e8bf71de22914673898b1c3e30124c5c81f180525065fa82f716da2b945968c09267a2fdc2a58ef1290246445208deb06b60d746b18ac1011e24442438059193a2884494857d0a2a262a1a0c0490e3a1c6c38283590682250472f8dae92831b9c47e890105e610b41ac83771f6611c40d48f912372180c3ac869b1b223e4c4748c35128242f26c8c35918ae30446288bad109639f46c88e74a373303c61b8c47188223a4241884b122e2b0453d8d2f18453e4637388fd06b2207c6d7d5a3187e313c3038a23144a26667788c2c86830d64024871d0e361c7c3828377133206541a08c55191e181c4748a23144a2bb67788c32868323941bb871f0e361c743828999032a2bb47c883411f26312c3f095e08683239438283211b5e0fcc46f8743009e3e4ca52834109ce37c41544f9386b2181c776854b2aae54fc61a4daf91ca10e41ac837700fe1d146d7960e9f2323941ac8f931406291c5568abf1e46027c88882810db620345a88b0917225cc46444aed91ca0ddc4cc819506b2334457691b90c0e288c5128ef11f221f7461451b9a38a312a7c8c60714463bb4512854b2e5226246164cd1864207dc1fa869b0fc641540ad815902324e44085834509323e42576c43906b22bb43f18cd1175a2f24bbd8c2499a323941ac86071dda46ec2a58ba895db1df421c835906ee2bb45d68c25009e400c9414aed91ca0d643038cd11406291c5568abf1e46027c14086db186a2dd45768b352e6106564f18c45188e065492d91aba09657fa0cac69f032a30ec3ee8989187d06561a2819503ee0fd4a8f41958efa013c0ca90f38fc6400e1f99003112126661ac869f010226645be8c5715ea2cf46088c5511d24eb4241842f0db61b748e18ac1157e27245028d9713ba1834305863123da101c1c6894d03fe24b285ecc211cfa2ef24ccc60706b226644728a23148e289455f8ef1181a470c61a50b1982a39f45d8405f8686017a040c359181e2de45788c47188a10bc47493ad09064ebc8e185a9157e365c4ee80809eab47146024f019c8e397c7c34e139cbe31ca658cabf23852a5e72f8c0294bf1b2c78091b894b71274b3449e3802e006c4f14a09802e006c00c8a8693c700645504999983e31548d58c8e92df30942179360928327146e28ef08f7310bc1ac8e7d159e2e823d6c2eb1171110619190f280671f74019405f8fc622d2024c027013a31dc220805f0f5a3214603869f0eba31b485e8c8b087231fc3b287630eb622fc259835918a6310c5aa8b95161a0ddc71f8c8d2bce212c00387b9025a0124405911115662ab44e48d57249e4b2c487848b23d6256449489d501c20f3c1c44049887204b43038b95161a0f64425835916aa30c4030804915663d54479809f23b6204c85f40498a96285453d90b10f6e088c12b87a9054e1444024856e8f730ddcaf383d9180e314c5dc93c5128255843678c932a861b1c0359195110a5914b2181731c611eb63ae8c6d0f7231fa294c6cf2c1a18e466382cf1961017e22080270a5231b473180270a5231b42208c0706b2314c621860718ee322c47284391406232c5028aad138a278c63f876b1c7e3234479880b1582301c21c88e506b22d545ca8b0d06ee1a7c4799215013e493c7aa86db217e47ac24582dd05a604dc02f45298882009c603809d0a52172654b8e428a531df41ac8c77191623942948e3f266914a662185c918a5110629486e7004e11046368c7f0e2f209447e44f5957e28fa220c52911da009c6038c1d18a6310c63b8b95161a027434f8717190a13d46468441109233ac61844f5990a301c2178377000e13d238bc359260217266688c308a53009c2948c8b0b9230722e9d74910ee59122e4c02718ee31fc3ae8c0711ca314c621860716aa2e54586869f12de32140de80e90dba) (ReplayFast.packedGroup 6 0x55fe3d282f10f4127e64fc8c78aaf73f440bf9745127e02427e8c09701322d9a52fc17f012e0db42528d79085632d4ba28425023a5834b79907f0122297c10b8fd116ee55d6039847a8de31b9c75286f126b21184a2185b919de1d543a782b70d3607e224bc497123d55c6253891e9ddf2c744698eef29254f265f48bf317e24f245f3556f81ce0e32ab2c07300e2211a749c3750302005c06b8d31035a3a4aab0cb05169a2e3465b553f95fa2d145c28cb69fb70fcc7ed553b82420f8c92090e4aa3312c4b344343868609a415454f398f2460c63753538ede4d4a698cd31085136562168d94a9cf22f44598313069d532e2a091f6a90b23249525481ada62afaa0ad09d1829483e1b9920ea817039c0a053e39a3e37c46da53a18d9a4e84363538ba90a1a1a9c3c72b0e5e0064a8c536186da128c9c55323894612948ea530185de0952941c6210cfe2d8c362525b85e611ea719c1211c6549162de853c8de71bcc37852419be20ef2918c043008a0ef28b9c6930c4245cc0908b6f0e563d943415225a48a23d28fec75d1c0d46ee3b5849106da0f7457692171b920ee40218ff52e8e115471851b9849255727f5cc1f1fd6321a6e8c6071ba11b063608c3c9be7485c5768df2a33b01cc0388842a2a31dac1b382432231446e038824b1a0d43ce1b39303260a0e7c12581072a0908ce2d7852f0b7608ca857c3ef20d30d9c9819305073e092c07e8076a0bf1e9c06987a2957744e49c88aba9f2732d41644f9187c241127bcc36d07713d1666e8c189e57153cb4b4f018fba262a771c7330956247a724d4e72885387e3148f568993250c2644e1386da3aba597cb2f1dbd1bc637888fc9b5f36bc1ba818124812d9e2c88b669b5f21dc161940b0eee16444044d7986da0eec9c383c096872444486847d1092420a576c7772645297e2c882c5012125067bc8c4a8d83496c623465f87d235141b294bd07721d0c8349668832b009c38e870517d22f8c5f08bf311d2065432f918b15da243232fc94117d50656013871d17e62fa402f871b0e3e2f9c0ca8bed000a2fc472f8bea832b2f9c4748be317d21a7c7248cd117e22f7cbb1838480bf009c38e870500be2fec6008bdb17f22fd4605865f1af24cf40ca865f0fba4674601465f804e1c745fc87050cbe30045ff875d18162db45728bfb165a302499e8bf71de2335c5208deb0db63da46cb8ac12e4a0faeaa6891080bf009c38e871b0e0a2d0c02f8d790d82305c63d8c79275a4ebc367880b028631cc3b583eb2d9e162492582492a751b06013871d0e361c145218a5f1b5e050cb538ac1157e37ac6cb83d71c26387c77886c1189d384e4628c3718823c2c6114daf94be009c38e871b0e0a050cb538ac1157e37ac53d8d971b5e387c7788c1118aa3bac4058e13189d387e6198c0d1dd6202c6168e139e561dacaf796ce9b5f30dc6208e1f184535ce3f08b8294bf009c38e814307ae320c360d4152dee428c7d541438fba344a02fcb430286305c02f865f18f1017e63380270e3a31ec38f871b26ca1c149d7880b101a31d402f8c7282872d0c0a1865f8dce24046ac8cef25d6009c38f83d71c1e3eac52f4143804e1c7438d871f0e0a050c62b8c1118aa312ca5293af1ef2202c627805f90c6017a0a1c0270e3a290c360871b0e3e1c1432f875b118e1d743b187651f0e30546378c71170a2bf45a28433275a4ebc24191c30d9e1b6c36e880b157e0fac6cb89dd23da101c4a68063055a24b454288070162206c35e8a63111213c41b4823b0285290e47288e9191d197e36080270e3a1c6c38f87050cbe35ccb538ac11bd63bc461996a7157e365c5608deb14863646b338c1494870f5c8ea84332b1e290c18d92311a3d35ce013871d191e31c46b98c888cbf1b04013871d0e0a0f5c7078f9f0c6a4cfc1118c831b5e42bc32f8c2c8d83009c38e8705181e30dc6238c3b11d2120c6c886c118823d142a58c229b23009c38f871b13c61c746238c0f0e0a311461f925b275e218c405805f80be18d25a1cbe3004e1c745f98be117d21c146d68aed95822f7c6f58ef09487527c1b283bb23fa5634acd905e93171dac9124989895a527a294d6f709e10d0612b8b768093012438280331886314c63b8c070c0e1c7c38d871d2c8a323400188e9068214a43ae8c6d18fe1c5c642884b00fe24348ca8ac1021e290a38bc345103a218c45a452998a631dc38e8c8d0e0a181c5cb8a411de230c21a0c03300921c746038c4318a6181c63b870506821d743b1876518da31fc0408c8d183a120c217835916aa2e545868c8b275e4eb48e185a90dba2b0455f89c91b2e27748f68550868332348a88c1c837b0f7ca79403380921c141bb871d068222fc0198bfb18022fe4605875d17fe300c4a08195980a212c4868ac11bd63bc45fb40818dce1c5a019c75b117e1c7438d871f0e0a00cc7808081187a31349b28c7b18f210e40ca8c7500fe06f4479880b101a31ccb678c672bde1f843d041bd956637ac7719140832b4d941a283dd238a12647c38a4b09cd020678088c706ee1d740ca8081037a14a4825807e8a531d7446288bf15da312a0dec37719a24714027837718de312c6148bb108723bc45208de7248e43cc5e6408186ee3c040ca87650ec61d7446388c518ae2d7458a8b9d191e530c6388c830872262c61a8ef11482))) (q (q (ReplayFast.packedGroup 6 0x56525c3cc55188a31bc6198bf117ae4d545dd4b23a5b6473c9b694a51412278c9aa91e894cf297c1b6974502560f046bc8277227205e47fa85ff24b611ec17588bc94cb23845c349f9869e0b8417584228d6f0264abd88868d6b3e7c02f46b1ac1a5bca32fc02121dd06563aa95f103f21b1c0d490048293017c3ee92ef1c1e4a8c68988d711b248740a4871b0e3e1ceca7084a3043e1adc0ca8f511d25087e33c9472832b0db47ab86b70eda060453293328293017c9518e0f0fba4bbc52f8149013617fca5a85e726e61b94374960d107e22f41748f971a0e140c29a414980be4bbc52f87dd2546344c90e8e0f0292128ca2495a882935d1435b812b28e5017e0a480338066009c02f871b0e3e197c0ca8bda8293052438d871f043e104e6a2849107ba1d0c2738f79061e59a210fc1490e36087c35a86e72c1a104c1b693231969104e10f960d02921ba435a86b10e76104a4ccc76b057a38c4403441386da38746c688db19ba32d408683af01ae299a1c9c69b1ede08ce3f388d6843f08cc0a48705043e320c209954f12825b345608deb0725104e10f81490466240447e8e0f288616cc209457786da0f847098df10775104e999905d08ba0db438f871b16461b2c20983bb0aee57ca10fc36d0466052438d8aed0de64c8c10f87fd0ef24cccb564393987e266463942339c1e27e40a4871f0e360e4c5918a6704664ccc68995ef07992c8e31386290cf251cca248a948467052438d871f13f2383c1c992a32a9e1c1464196cd1902306455f8d9717d641244058b23176a0db446982330eda235453393330b2a16b403981d096470db459188d8846727e4aa781490e0a4a8c64196cd15822fac7bd836d0e364d4c469876d04661654acb423380ea09343d485112bde08cc9998db915452c8eb868b23119a189c31492d90f4e083c9184b2386da4d4c469930b0eda01ac9c886cb094634c4532c595196a55d24fcce4912010e4e3b5821f82921c7c38d836d1eae485c57686bf14c9052634f86f1043e0e4caa781490d82561c7c38c8313f257d44a0860720b21b3c372944711e24e7c55683571aae5c0c23e92bf08461f9c7638c6906423adc7898b22a0b3052410f90590fce0e1282cc21f029241641f993c51b9201ac363505986421a6c7b787e6966755fc3d085b300ed1fe61fa81f70d3605520a4c21f0922554410f8491043e0e4c43e8cdf06da0f7435b81491ef237243138091042e54ca1c9c21f0de21fe4599869f0d8227e436786e52c1a511ca7e9059092a124c8ea90af119a1de41c950af88fa1b04b0197751016212487988e11c314166b0694fd1fc65b941c94b338de21fe410f8cdf19262cccb564941928231325bdcbb3176e00145d84b3389220f741c281310fcd1fe68dd821e8bdf20349974393ad5a1ddc2c88c930dca14f459d8acb2f0e157a10fc69f0de20e4c36089f92b022cccaa7887d2b0e320cafa821f0c4e18a4b5685ef08fa563448783d7157e3eac6cb90a32b0a563a2f7c6290ff21b0c35c85ee8ff30db421582bf042e35e45bd8f788bdf189c2b086292bea0db436481792a0617bc2f885fb00ee0ae4211842d2b1e2ad4549889318f9087e59986f10726320cafa95872a9e1a7c36089f92b023d5c10f847d0946563448783d7157e365cac788f1085a1b3c82c86c52b621dea10fcf5716660e4c17e86f11906553c1b6869f0d8227e43fc96ad043e086c6a6c42b078235347bc47f9abea561c28686cd0d8a1b3c3fc88f1156a2a4c60c90af1d8231a47898bcea15f0f841dd8e0f00d52cce1b6869f0de20e4c36089f915da2a7c46686292d5a0b14857847d2646163cb6a88091016212487988e1121e2ccc55f83d71b2e3eac7ff90a32b0b10b49f287e6a1e731ec62b8c35274e31c2599c8e1121e2b0455f8a6f1b2e2ccc6508d919b22305a857c6292d5a233449f8fe302f21b0cb6a925b16ee0f5c1328fab0fce428a54fc36d15da483cb5681812e8a1b342c7932287270e4c54f960d0dca0db485788cd0c4e18a435c95ad057209042148065249542beac2847d153e1b9436786f10726553c9a990af2e0a2afc6cb8c19190239fc5f550af87ae42bc8795585953e5546b0697452dca1ada54fc393153e56143788cdf08fa56b4313856111a2233443e954f2892562c0bc86c3082617bc2fd807704825544925880b19065636afa890f157e365c60c8c8120922faaac5ccdf0de21b24af785db0b02562c03882b9048210a492596db24b5562e03b88430f4e1d5410881a90851561654f839310fa56040a4c6270ac2234466f814902f21b0c21095030bde17ec03b85350572090421182f325ed540e468963f2d2635361f1806a8843189cad584208293234466f86c9196a10ac49c82bf042e00646bc8f790bb604ac0a48754953f337c1c98a67a6a65bd47ab46b7a6a60db47ab876d2a050e4e3b583930dd2583471886b72bfa0af4b0193530b1e1aec2c896b32e8a024c44243938ed6337c649839314ce05e43618e312da9299e1c98c9319be1dacac086f10d92163c53241bb83761312532c8d12b0a11f4a2484a31a9a37cc5438023006e2a845328aa3153a2a7c5268a9924623b648f4854b07860f841f1844323ee3ef48e7958b14cd561649f842180865a4a1c9cc9319be1dacaa186c728e24d4c66e842110520e4aac0c6f114bd) (ReplayFast.packedGroup 6 0x4ef23fccc69187e561caa78c8111e22acc53795f70ff2148c1178bc496171084ad58f568f1b29bc3c6838114091ac6873858f10e25ddcad5960d0d89108601384210fae1ac458580211cd200640bf93a10c4215747534b0b804e10843eb90131ead2a8e3a388d68d631f5c42e82d70d665bf435886210ab91ace15e88231005108655186210d660dcc0108421004e15745858d4d2c3e025c0bf8883239a10a26a6c373041e08446a687ce96172a8c31086b30042009c2ae84211616587c04b88831d512c2e216802716161bc421087d32b0e553c1118c81150e23ca6a6cff508452c2e55180270c421acc01084210aba37b2551d0f30d652a1e5598a6f0ff330fc74a8c688d67108401390591ead11369e68c2c8843009c21094492af635e2210c6f107f6009c6a687db0fa61acc31386290c422c2c59f8023153a27b45268a991542298c5518a61150e21244068523279a1b7436d842108fa243c5608abf158629bc6cb8a9322563ffc760832d08991086313862901221082359c0271a9a1f4c3ed86f10d665bf479680711e5246ec085910322e621cc3df94b9277a1fe459151bb99be53f400b8065002545ce881884910e647a4a61937726c6006c8e788e11f8a4adc0115103967e164459d4d4d8de2009c80986b32dfa440c80297451a9a3d444148591003621cc59d5103804e404c794cfd11e52024249ec181127a337a820c0732081439e2c790e6a1e70dccaa48026a1cf21c468050af8aae143a49ed7611279417661090e917b14166313862924c9404e31386291ea140165b78df119f21f22801cd3127a13fd618f88829edf148c6124f51808a011c3e54f1395963fd4a2385c10bc217743e34eef8bce178c7544eb384e63aca74ad15918593a4e1398aca9c93311c61a8bf317b22ef49528c709c0b09cc7548fc90772179cadb4d4dae8a55ec009801b0032011c6a64ded8f961f1c18e88829af3420c43980189a9b535cb414cf78f9e5a0c10b964c99a30f848214b6f8f964dc43e34a9f8ed2157454f8d04965f179c2f187c695971f242f587ca953f505c3e54a67ab1256a252fc3ef1a19009e20d871d004e129c8cc4a59a88e138a2bbc6b5272215da422c7e314ad1ad61f093608d6701d43729470883700cc3478d4500661c640138621277a1acc20d836711a6142438c802706ce18849de868f25062d8c37286e92c1a1b3498181812d7608fc02346b38e3218849de8b630d9a1a3c5b791731eca57c42ff8756883700cc38c80270de2106c31093bd0a7e1a3c94186cf14be553cac386b308fa32044228a9e8d6700cc38c80270de218849de853f08361a3c94186cf14be561caa78b630d9a06049e48a67190657d463486b30d6a23c45598a5926d52a7e63d8a5918e1299e1b68b6f07c204c4284923094bf00cc38c80270c421bc454f841b8c421c649de868f083526be18684229273073c3ab4845a9025c0a35ad667182d1ace63c8c6f190e307c5f88b2f17ad18d602f809288331db43b78094829358342ca841880bf0dd44d740338066052402f836708a20fa41cf849108a2329c27181f7020d017e0a4849100bd0fae2ff871b11760d2c26a960d0ea9017e02f814907d6026c04b8cd10c69106615f841912721b2a31ac3dd08263724ba2812a8ac30d2cb06875509ba23621f5c05f029247140ca836d07ba383c6e483b900d64e1211cc71b0e3e2c8a0cac7e32006295c027414982921ad42b083eb032a0c6418f831d14bd06561f584a30329087e47089111c2e3ffa0cac19507d6026c2af805f0292087c3a088d70472052435a8e0f2be6236a17ec2c31351087e0ca83eb0136157c02f92ef0292211411c809701364bbc1b68e0f043e0bf482e83c1062a0c3c211842b0c6a22e211cc2c30472299cb2996b303021aca422c8bb11660c3419f8a671c0a211492d85b30b7a108c74a88cf11a20dccb744a679042406c29e817922061aca52fc36d1a991ade035842a832b0fac25183eb0136157c02f81492e8a0654ab186b300be4bbc0a4974507d6025c04d86b506da383c5c3812b28e60f047ab826f0ef6143436286cf185a5a445598c3f14de439c6344195812e0654b0682b5067e22e40328cb88d67420c56580928c6b05e492d43eb8d6a05241f5856186ce383c31a83d71f564cfc7ab82151ddd0fae02f92ef02921ad41f58a670ac2227c45388a510921adc23e836d1c1e297c5c38b230bce21849b98f870d9e1b94374960d0d6607e4095875711aa0ef4985820f042e0bd42168a65188e37b4638456180be4bbc0a486b507d64bbc1b68e0f14be2c8c2ff8cf711720d3c175807105c2158267bc5ff25de297c707836d1c92381467b925b0ac307e421487550d761ae4b318f570a12158235bc05f25de052435a83eb14ce5d146bc88a50d6e0654b0696e506da383c7ab812b0782086c13b4d7980be4bbc0a486b507d635e20cac1950d361d3a67bd01319ee008400c85612cc53926aa5901a9af34bbcba2836d1c1e297c4fc8b23025617fc1e08195117209dc0328ff487d71c1438d871f2c36005c9bb91cf26c600649b694a51412278c9b294c311c25ce44f68037149a1d7466b8ef11ed21b6c5208deb1b2e2b041f54a679a26017c97781490d6a383c5c38a5f11b20f0c533847d164617fca5a884910c2179c9b986cf1af229946414d79abaa)) (q (ReplayFast.packedGroup 6 0x2cfc371861b1952441a3c2c7850ad14736649962f2db146ee1259132a333186c9354e299c52291a8bfc80b100945ce12b8dfca20f36bc55d5103a5024a749ee50f387aa0eea873c697220d42663aa86972be1159e29f8567271541ee0bf8abaa06b1dbc12087a29fbf369403b890305de1e8a79ac34905560bc445b4e7397d210e463c4ce389c65a94273472d9f8e3cd2328cd4912010afe81a8fdf057e1cb432886e31fd21dc430d8ca90d8e39cc0ea8b67200919467ef90350e5a3fa415f841d0c3658bc3719633133e1a240ec8650857f21bc3b8872d057e4bcc671949c9fbf40d4396861b2c66267c9fd80cd03a6156c2ac8d03008e24f4ac48fdea06b186c59f86e30e3a267c6548c931fd207542ae8df126d13dde2578df09e671dcc3ba809096cf1e640694b3f84fa31fa31ac7690a624d4c46983751ea10e9ea23842284fb0e9c30d86350e5a3424a35855b0ab209f449e8ccd076a3fa249ed0350b2a4e84039939684fb0e9c396946b0ab2156c345861b2a8209f449e906e84fb0e9c30d8ccd10de1dc49078daf06ea09f459f8f3316cd387e282905a963f1dcc4694731963e22c231ac61b074e41ac79883e307c20f5c31a87690fa6485c70f8f508c6b0e9c30d8ae324de426431a87310e6656f47bb8073272641ecb124f778a6e4ca47bb8f328c6b49bcb17863529ee247a84cd26f0c360e9c8358f570ee64ca4b1786eb0e621ccc9998093157541ee256944ca0d70dbcaa4505984da0d4a7f3c7bd07793f1660f8bd718de30249488bf09f3b01ac1e04f93878a2e82799c7310e66006a794cc75146a2f3a13ec61b0e6221d42c792f30d9a1ddc13e4f1388fa3f9a771c8290f4539a61f08f30874f39a49bf83a71dc6129c7998aba874f186c734919926fe12bc38e891b013a21d446c8017074e5b149cd4ec5a4de20149379325101139a67348731123e129c7624f0f87da5d62762ce690e6259e430d891b0bce1b14366815d0d9e247c23e809d1a26300c6408beb22fe4fda759d6c3180139a630d86e315c61c749a54d399a724e0a70fc53121de2354a7a4e138c361bb4b0889011a723b1432b4e058e6237e2135c87304d537ce2ae8b6e9bdb3414877824d00ea14d269ac26d07c24dd47e5444d889a313a67bcb2f0a0a2dba585c0271616034a54ad4931639299e4398808808b011c02280931ea21f343b888828c6b1b3436281a52f1d052602f8ee3029115de89c804726d22a52254c4a928990afe25493ee85735644261414980be009caaf871d233237e42548a6680bf009c15c82bf0ee61dd43b8805f02fe0774379405f804e017c3eb82bf0ed21dcc15c87190e36428c2bb8d130472157443482750f99017e01382bf0ee21dd43b988cf00be12441ee916d2462060435c405f804e0afc31a87bd0fb61da43b88773119e0ae438d88b10302005c6988181002e500c67b84a32082017c65a814899ef1b9ca2187f999de4cca31ac027057e1dc43ba877305721c6438d855d0c6a37c47fa87cc8c6b18d4a1987cd01260c5402f4635a0d60c6431a46f3812e02441ba86b88d7f39a400c441391c23c3c48642bf85721c7c15f82b90e36104a210c7451c910afe15c8027057e1f5c1f584211cd200640ee81db1f911ac6405912e8843009c15c82bf0fae0fac210885d05ae1c7c80286b12865108601382b9057e52643eb83eb200a10847a88017083e017a210c7d707d6006c4348561084222ea1f5c5e90bda1f1a15fc2b9004e0fac70f86f300420dccaa48fdd0d7e0afc04b81dd127e220c2ae8cf68de7009c3fc8e1f1eae189c3799264961716f4b3047f987d60ae40138f5711a2189c31086bf0ff20afc04b81dd085624fc10b888320990afe00c82bf08560c7c543c55d20f51fe67ab86290c4e23441f582b9004e566c80992650fb61f4c6f9871f2c36005c9b191e926be530c9bb91cf004621244708fc5256d1d0647a880d2b291ae67c9842a8d6321cc161880900be1644023456186260c3c3e444218e82235a20fc31506321f221f5c2b9004e58a47ab82732b550ae601382b9119a1dcc3ba87710ed2107c3eb88d70d1e1a6c2108fdb080a0fac49e809301222c8a1f5c09510ce0facba244218fae23643b887750ee6233421087d70136025443385ff2e8a52d41d683af1c25133636e8cb6883f009c15c8771119a107c210c93d1161107e378802705721dc43b487750ee6233404a81812e8a337c36686cf0bce178c20f87db0f7a500c3fc8bea883f1f341d688d88573009c21082b90fae219c2ff8b2f117622cc176960d0eaa1d3c364869b0ac257c215cc02708421ac43788b0b004237b420f84cd0fa6531441e84910d722a1ca2382b88d735b94b0644cd86e600840138acb11b2083c10b8f9d00a220f435c84cd09a60bd4214960d02f22a1c03b46b99596083c59794df2c1a3c4a20fcded16160dcc010802708421ac43788f290fa6531441e86b9083e2a1c9818eef07ae1b241ce839f047e21fa543c5811a69107e0138421161637b435c8f290fa618841b986b10de209cc77786c902f2381420f8221044632045f595872a9e30645438ca09c0b09cc1b9801d1ef238142ee909885730dcc2118425057205e43618d3500ed1ae61b9960d0d720ae421482ef1d653ca658580271d2610826f6d0f3161535e66358bb717a64a946174d4d8ab6) (q (ReplayFast.packedGroup 6 0x3e0c46d92db23d20fcc07388e700fe243452e8ac11ef6499c31c8a9d0d9e4d62489c01b002e006483786212156530c473841b00463b6402393910d0a1c144688605210a2a8489c8d1f2d260ef4a9d91e908fa0f0c1f092db1226473c0738ac1158e0cc47bd8943098648ac31c842d1c6e2a7220dd3910036006489c80171a3e47a458183dd238a372491883bf14c629741ab849d070a3f6ca6187d7239e23a45049365045e1d742348aa11a22106c53590ab0c12280a581d3912272347c8f480190036005c52689ed006e4d8c70792db078e362c84294a50d2a3e7c50488d71a36473c3ee936514c608bc3ae936d29862c0c1b692ef07824ddc23e94ca9607530c9b1801b0032005c52689ed006e4e4489c8a5d0962120c56783c113922c0c8fb9376a6db006c00c801702fa51f453890ab14ba183c4759378a10b1a2cadd4d8b8032006c00b8aa11b1654641f093912272347c8f48e0f25b6039c9b183c72b16529484280270032006c00b8aa1215618248e793912272347c8f48a09159a4db4ae3c7dd1af9421600c801b002e011c9c891390fae1a3c842558b8032006c00b8aa11b1654641f08e0f25b64e4489c8d1f23d2011c32d95c72b162c8aae3d4c30032006c00b8aa126ca009c85587092b8e039c6e8854b1411571e01390ab0032006c00b8aa10d9e1b4cae38a9c9b174e4489c8d1f23d24d8c70792db078e006c00c801702fa51f453890ab14ba279c2178a9d1b16529451d86cf2b8f3b5ca7055bf8dee3b5aa8cc01b0032005c918836d2a3156ee30c906eab734ac437b82f311f956de37b8652a10b42143e5541980e20af4a0c53e190524f82891c7b70f6a213c89155b58b6a16ec3aa55b38d2e46b208dc11f02361afc02154f79ac239faa64c67d03b62dba9fcc36507d22ddc6bf82732b514bc647392f112194eee21692789ea31f6c1b28df7299234d2542c43f0ab209b43ea8769159646649fc8f5106de3f249dd978a94171d3c3ab84ff835607e20cbc06503621ddc3d385bb09fe590403b40eb8c3a14c432b80650f4d02de5c0817d173901a66cb8d6311c6182493c88f10c6e0b7c0cb85a7129224dc031896b14162a14ad9806901d60dfca7b8a4680d3002c05b8068ab67358c30486370b4e206e291881a96cf2d9c57155b1946e326c89555af96265d42a19c69521a14d3e9a78a40a63b387c7998b2f26393cce3ba8f3303960254a1955ad919a189c8098273218956a658e80c51529569e384922e8e8b1d140be8fd2ab431b4c62e4fd39fa651c461b559da4ce18ecacbcc330a4631baacac60129cd3f4ea388fd2ab27307c3698c0eab1b1f5c6894e4f8ac2393aac5d2bf10ce39ca920c7250d1e1a020f5c11d03d603f40a84fc18fc63572346c3e321f63614090868d06de17a47e09240ab134cecb4c91dca71332d49c484248ca31bdc32855858d561aa4a1bc8e1146e23d42ce818f286d56064738c5caaf759b403b55758d1618642358d08a9eb186432a94f5018a007c684965b0d052dae4078b6aaac72404416892e82af04840ab55518d2a235aaa5c24b00ed552610790c4aa0708bc4068b12951715142a48c9e85ab343c44a8a8b05aa09ecb4454fd91fe23f422f892ea9ef370c40d52038886480aa75c7db11b1537e3b894d78fb634d2a62c52314da358c8ac94b5a27a18eaa4ecb2f0b29526626184c5064a5c3aa49c7691b8210fc24d8cf8a903233c468850ea8e7126c271400382fa000aa38c6090c0e3122a12c94118ad4fbe11d8265054d4fa647e85b90eb14f462f085ed0ead2a6630e861f15314f161a7830d0622108a9d0c60918c94e6e47f88fd27271bec6ac538b87ee484a346c68d19294946221833124a2130a9c2c3c708861b4c51d4219843223444678acb0f9221cc3f8920700314dae603933b17dd38163b58e310f4e092c12194130b6201da171c2e3295d1cce62395a118e11c768838c4282fb4dac38e817d004e38149a5955f0e654e0ea558bd0a6e7557c601536b8e3a31fc9c0871d18fe5bb448d535f835a5dca5a9c82316a622d2902c24b0f452e0e3ea8b82836f06dc0c592048e671ccca7051b7902646da9aac223268d4d2e43d891a9f2b57045ed47338e663e52999c7db1d594cbeb0396baa64714142ae52fb944a19aa97bc9dd2ba14bce0bf93a0a5b320cc45b52bf8ed21f443e349dba502276c97d52918eb6291a935c16d081949960799794a43b1dd458e51d58486404a4f1cc41123e33a425789e2a1e70d948794d03887e09b48cc94eb1a054666136950ea1e70474879514f807e00ec8a78b3c931b151c4c651079862148c636507b8ed24fa2826cd07048e01da765c769209939ce3e9876916dd15de00b80190aed36be01d8eca99531384273944728ea0bcc0d4847892df25bc5f1472d92021cb447e4b3f8a06014254dcb69258e2d922e9c06528490afe12192f684fb39cc60041cb8ee61dd4049417d967e59bc37182bf0e3a36bc04e8b3f04fa186c2e9817d0395174e59f871d0c361b8c654827d0ba505f664986c50d8e16240b9817d00ee38c481a8a9a9b5f1c7459f86e30c3632a44cf8daf20f5072e30d8b3f0dc61c74649899f220e05f404890670e3a186c59f86e319521b142c48603133e441c0e587510d2e324cb179198a39b2fdc5ff8f2117f5441e38e861b0dc6441c8e68b3ea20f) (ReplayFast.packedGroup 6 0x25c0ec827716ed51963b48e4b0f4616f497f43cd8d26235434595530fa60d9499f930b0f3a19d41e6527f8c12499c31b808f01ca037493f4d838c4e360a74cc2c51d3143de3b190f6a8af1344a5354278ee615649eac67f0e421a0ca64867ea7235034a4d53818f461e84125853300ed4de608186f90ca54dde178824ea6db0fac5b75367977a2ebc52d8baca5af234496b4c918ee2026c4388c90a3df1dc42d993fd23dd4d965ab88f2a6c7358431e5359892a108a997c87125ef21cc01b52db892a00da7c5d4e30f9e3e2c6f852c1991a314c52d8c60a5171f24565888295bf031456f52318c52189c0484f8b83ba3e2a061cfc7018621026e9c60f1ba5487e1b280950b7a16fc91883e5243e008411d87752672234c30c9464a46303ec30f8656a43f0d9404a85bd0b6602443b9861d0a1e155c049d4bd295902460488092812b0f9484094752af5024e04a8093006d4826a1a8c54a3df1fc43e351e990ba1dc441088b70b5a20028e7c1730d95405680a8036a39b208430088b2a273511c24a84e4a24709b43ec89fc9c2b0fd470a50d58d36346a855c6d318c9427662186d318c121a64348867006d421634e8752a0df463c34350298e12318a811d1eb2e2232727adc5a1146927f63b889fc9e072eb45e48c25186e4a946254ef39916104c6464ed985c20d42758c3d521c9397696081d089ff13fc3a74e458d2e56da6fdc031136e17626e9c7091bf600c26c5c9fb155932b68cc8a8504da10fc67c81d9077a1564a7f4b238e12408a58bd4312b852c0e486830b12212aee1f88dd29547183c81e4aa1806e1c9c9c049e1845e1bdcadb864f01b214444f04a9da9fa369437e8461120129c66d88a171da640a42b74a6387c22f42530c88d0995297625780369413240437e90188f730ddc217838714e21ee47b3496f98264a2c5e549279dae207c37d86fd125e1b9c47f82eb05ca14344318861006e298c4938a611cca29745f9801b17b62c3c5ee8ed70dce2f9437b8be1103e1bec37e88ff125e0bac172850d10ba2fa443088630d9e4d9c46a87dd0fc62f9c5ef8a0912de1c2466b4a09806e2c3c9ea875703de57c40e6810d28ee28247794a638dce1bdc3028fd30d1e1c949208a61039a1d5a493c81f1dae1bec37e86e711fe24bc17582e50a1a2184431885d14ba1bdc00d892706b20f8c1f08bf9174a2f0453093670fba47bc5ff4927903e3b5c37d86fd0dce23fc49782eb05ca14344308863006e21744248a5d085a1bdc3678e6500362c3c530936711aa1f8c49387dd100e164c28588d307c60eac72492412116291c4658a0314f2273c5198eb3239a298c538d0b11875298eb8b87b92139249e40f8ed70df61bf437388ff125e0bac172850d10c2218c53080370dee39944938e0f0219249e3bb8779124e2c3c904875703de57c40e6947694c32294551450d900a32f445c850d0bfe164a52eced7125e207c47f82e50dce217c88f88fd1006201437d87770b2527b62de864e922b24544f6891094ab0cc41e58286949b212c52d4a098c461a024f6c8e71096317a4b0c3d7073d084622e890112c208440be86ed8dda017a4b0c45d11fe24042df891306ce00744b0901900ee32b4063942692c301c40d78b168423117447f89010b7e244c1b38f5b05ce3ed403b932f035e084458b4927812a024c048801692270d9c22e88ff120234ac6d2883b034a581c12195048f5f431428387ca8de311b447f462ba36e252a2bbc1111251106e0258ab6808b231c1ad835d125a43d44ac88570f6500de00b9644804720943b5921e803753f465f9562802f4e442bb8913294a00dca61804526c6006400b801b0836008c9c891390c56473ca8c8ed907c64b6c3d78a3f14ba0db41e0847d0062243c48a8a5511c21c143788a9c8f5f0f8c1e2802306622b045638f7b128648a452e836d078211f491584c3153a10b448084d90d9e3a24550462b806e01141f09518806f01149b18913294a006c00c801702fa42ac01b86950d362a8431592db0f5e0ddc53883c7270a2a7472e89611b16006400d80171542039c5048913294a183ca7089ed14c6148c3ae8d0b1e06249a4f6c7e1104a53f47f7496192262c8ca70876b1a562094469919b100d1ebe9c88577a7c647a201bc01b0032005c01b95c914c100de48994a502fa42ac307804526c6006400b801b0836008c52689ed006e4e4489c857726ca2aec68f8a5d23d223ac1ac83c51c1e282496d854b00962c0c3d78eed1d6240f24aec8eb02ce078c240870b02264bdc4b047af878a10bc19887630f5e391473990f502ce078c240870b02264a144ae4e7386b2183c0b4811101b61c544a9c953139939162a587070be63912581c60f1da626944d68d151b8a2c0c3da8d2d0222044c3b191229c6f0d64a2b4b0392f6289409f866903c21c14a104045808a351252dc5d90e124352023c60f1c6d011648980190036005c02393910d2a1a6c0228a5b298641bc73987db27c62c8a52dc04511aa296a022d39122722c0c20d801b0032005ca61804520df244ca5280190036005c34a8aa10c0e282420d802326ca009c8558e3791ce1c247854d8ba6ca15de00d857696070f7424e83be92271a3c00c801b002e011c9c886850e46006c00b801920de1884855804727221a143828605210a2a8420d802329863b644899363214a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x181414d882f0fae42dc6c694f50dfe236c1d5d575075639c44698fb326512786a2c8695119218144cb882f0fae1f8c14d88db078659343078c5917962f944f08c5aac9b23243028c4b179231344f08be2ac8b315c3078c64ac872fac347892711b5590661c88eb29f558fe3ae854b19ae3bb43678ed7274158d65f98c71181630845ec8c7b214238dab19cc4b17f62f8c6088bc91c6e3132b18cc2917be2fdc5e28c0d1c6e30aaa7dcc3b17f22f1c61e8be11c6e303a4cbc82f0fae265c01346ff8dfe39c2a2dc609187d447e5f2860917c13c0e7818be295ab2f6c5fc8bff17822b545fb4837a23e53ec7cd8a5c905f235c34788d70d3623641e1883728b63e7c417881f05365544aeb562f97820d645df559f974e2f749528c0eaa03304c2418bfc81af035c04854fba9f6396ea4a891e906f20bc40f829b106e396aa73cba717864a94606412398160d645f940438246010a9d0cc0311d63172986d3a1188d3e5e626870918b5198e3318c58905f23f447f81b111ae1bec03b82eb0e8e22f214dc7dd105e4c3446c88fd11fe06c417584d700ee16ec2db8f970536539a986c82f0fba22f446b874711f91efe3f387bf0d0a1a0c3908725119a23445c586230c4a00dc1389683063e0f023dfc7ed0fce30a43df930d18de31c463587c30ab61eeca8092412b3e4ae437b93eb0c9e58a6a91929eab3f2ec460a83cb1b1a3d5c5f38bff24520d644f989c90f715406468867728424f2c8f981f88f7f1c8c48d87bf0d094c365d88c15079631ac1988ddf18b231c4634950118761b4cacf930d08fa0db47e483c117161f0c341530d8da6238c5d883cb066249445f384f1085a4c3493c559f982a2ffcb18959f08664c32a80cddf18b2238c60a83cb00960cc45c28afd0f56186468492410d0617a43e1803705ee58a440588151026004c5ff96310866130c4f984031392438468f899d2a022f9ab14cc150796012c1988d1f17ce4adc824885115662ad455c84031526250c147889d165648ac11585f5090e54fa9e5d42100e606ac9e554bd91c6365c51488f50d5610b40ae8426935f16fc03294bc85c30db426f89af05c2108a4d7c36d135e0d42a8fc3452a3d58965018a6b14663444b07c3830c75128671f84a12c1d587e3b28a47040e1ed2b0ec467120958464248cbcac1f1c9c01b5607961e31a2011c023296d57ae29f95ea9a4b1da41f6824917060aac1768d24ac0733746404d2584923492865c0210ede432aaf9c52f00ed57ae42490c2abc71f8475655df85d20d3a76dc7691db557765c58f5686d70da41b58090abab5754236846f1b4a5772489cc471096399462040fd81fa244aaeec92f11f9244e1ea839e8023244c41292eb1a5600440d88e04abab23fc480883b125d03de07b8090aba720ec90254958e4e5252ae5ce7726a5570e083839ea737383c1eb8d1327364cfc3cd87e693c7222488f8f9b006e1ca44f14dc787960cc421984831b8e36aaaddcb8b1e59433e3b5881d219d56de0d390b4a96f1dac4128d2b11fa06c403b82ef032e492a011c82b11fa33bc2dd8022a92b1ca401b437586ea024297dc5e903b600da79ad2fb1445046613687d91f9651e40ec9375296e52543ba87cd024e0464a46804f1e6a094c15354e987be53a2ac5c0210eea431294ed29d099541d606c80ff20ea0e22abdd2490bce200a82ecc210886202c40e8e311912328455c894320ba11f4ab1cfe3034624fa31ac63521dd197e56587cb218a56f432f552f80420074a0b87c10f45515e4308863006d4e4e0b09206a61f383c646525597163b928f9c1cf039a0f028b3d1f311e118ae4f98ab327ba02a4315451b9252146c4a5503b86ce10a27fbc8cd1c9b200c2f388069c0721c481d44f186ce13c43b888d30c322e2c74c810712c136fe46686230c42359e40188090b66164a278c36707ae0e741cf8ec70852041c30c84f097171894311809095bf110c9874a0f87b237224c4c4a324a91bfea2186ff25d90bee04c809b09610b56103875d0da21b5416a894d1e8e34fc3c5968906fa0bea16ad52f10220b5217dc2072d120de417d825e853b4bac9c98a08818b1f6c34a80270d361f8410883ed06ca262414e9257048a0a5449780c525d630a4ad18ade853b1f6c32d87e10d2a26241b280271fa61f8c10883ed11da36d41de847d052a55741d08d5901b21bec97595a3190657d414e891715823dec6f58a7b2e525c5c8b38ade853b1c24afa8af9170230e462f8d67184d031632d829d06ca1f6c0138fd30fc61f8410883ed11da576c5bb8d1f048a11f408781d9125e12c409592eb01360314ad18739073e515c3aa85f1141e2e2c38495f515f22e0461c8c5f1acf316c6758c58971731ec3998d66941f320c33495f5141d2b7e3ed87e30cb608446178c2b184e30d434d870910960a74b478b8b1b7e296a14ec36507da119c701839d053a0a542708adf1a3d26263f183ed01861c9c3948989002d030e9cd869b1c7e246c48f8ff710ea17847e38e4d0eaa019437d80c2aa3330bc6198c29000a30aaa82ca6f1ef6281468883810c7948869108424a9ff212c94454e18b624ff2a65c3e129d5532639b8036a9871bbc01354bd884a5c040d28076a35b1a549c88653235a03e607c809099bf324c66f8090a94b357c8a0549baa9e5b32a3ecf4f27cd51de1b283d72616) (ReplayFast.packedGroup 6 0xb1446888cd04421e6c7fb415784c62e2c46883e302ae38cc82a4a738a4629ca0abc6930c3218941f181569b170f1465184432a062aca539c80d2b61278e7a78e7e93c32fe45d28bf717824a945ff49979b161aaa456c9e11879098e3478d4504c520d65dd8c451d7230ca220c42b285a108a131cd7d03f21c8439280370cf22e2c468844104c63aba220c1f90e421c9401b86790e0a1a3c4cb86190c4218943118b8b0c0a3ca441a82610fae1f7447d8e492d26512418f8cff13c63e1c53984411ce258c475c8ad51cb24eb241ac1f90e421c9434791550fce20d4456515583f21c8439286790cee18943118b8b119a5a0ca608fc8915b265c33c86190c4218943118b8b0c0a22b4a2496929f8b364460f4e059f8a321a0fcc68f132e2e2c0fc8d7d233a4554a24855b1c0946763eb8b8b0d1e3f2433d81291d5216dc27fd3d10bc213fa8aac7d70d1e0bec88fc5b7039f073ca10505793e248a27cacbed1f2a2efcb5e8be69f27234446694d69993462436a8cc912e93a060738e811cfd3dce40a8445224d22b679495e52bfe33fc4568e592d622acc5568f7b1aae3a1c5f98bdb231628fa794ce0d174e3e4c5d14e0d9c1a0f241e38bc29c1b2f741e58bbe999f333c21548ad97462ef41d9c07f174907e6347862311b60f847068e050d0a04a41d985b704c218144cb86190d1e236c1f088d70c46383434281291c0a0ecc2db87dd006e0f0c3108b8b11a2233447d81f900e2095483e96c913c633fc7c38a73088258c47388eb91cb222b275ccbf117ae4a946374e718c0a39c45d241f983f21d4c3ab86010e0516dea1093cb03f10ece34788db0786235c4cb86190c42188c46888cd0b6e1d3c3a985f10bfe176c2fd85e12be2529c0fc87e70a6a240421288fb2bca33fc1d995ff0da62ebc72cc6d315f22d045c08be518ca465c5fe45b78d1e236c1e188d7132e1864310862311a2233472c8eb903f21d5c2ff85b70fce20d43814eb98d9e1bf40d581a5036223ec3ab93d1084a17c42ff85db0fce33fc1d9d5e52d622ad45498eb91002202c79483b31f9a28d44258bd89d7357948ce87a70446300c00a8bea9c1b14e42ee80991415265e5c589970d1e1c8c48d94510bd638167b9868494e730f45398c2a9b7f1cd46744cff981e2e9c5ee94e51825278e5c5944f1b7d265e3128623123e1cdc39a86792d25249e43a8877006d20eea28855b1d5120e65c587db269233fa41ac8351076369441c891384c224bc48081a911ff533c3a94835919a186431188fd11fe1bec49782ef249520be6d586391aea26b226cc3ab09b21bfe008802289b335f43e9868b0c32337426c92f529ea33841088e0489b31f4c2989575019e0dbc8df43ab8fc235f214dc771062e48049918a6684ff098434a84d911b5098641a82611bde4bbc130910504fe1bfc4cb882f0fae1f8c14d84410d16186446d83ab29e91106b208bf884c34bbc13f86ff132e20bc3eb87e30536249c1308bf517fe2f045fe8c0117f22fec3ae90b7174a244c9ce8441106e58d2220c04b0a962b945968b6d0e123d2c8178c0310922694508881f268e11042b8491384fe51645fc4261924e09fc37f8997105e1f5c3f1829b04c230ec61c8c3d0eba23aca7d8c3713c6244c92f8c4684c3249c37f8997105e1f5c3f1829b28b2098462c8bcb18b6304c5f28c4912de271471b8dc521424e8474187051c190986475892728b242dc37f882f0fae1f8c14d96331d722c046338b49179e2ecc60b96c317d2012c11783c91396273c21783591b62232c7399529268e1d848be832504c13d7e1ac8a229d730a6c37f88eb28b21bdc34a8ed711b631a45f58a631c6e3062738cbb1174242e471b8ba29b77152c6dd8e829bc345545d049e198ce278461548ad9f0e30b45f58c0318d2148c1ac8d8884ff09fc41ac3dd105e20d447f88fd0df6268241ac835115a26846f084e884ff09fc7cd8e71123e33a452e4e7184fe3e6ca4a4a7397d2319c60b8bcf18020f147af4927905e1f5c4cb8c270dfe1f8c14d8bf711d6249a13fc82f132e09fc6138c3511ce1f5c37f87e305364bbc493ce652c611e4e33a88d284ff399431686ff132e20bc3eb87e3053609fc8828e49124e2f9c5e68c1518b22ec41e288e725de039c56a83590f2627144e68a031aea3e1c31c86cf1dad249e13f91050dfe265c41787d70fc627844938bcb17ca4a945d749e197d22f3c9528bb2924f0a6c41786ff0fc618b413f91051c92239c291875d124e2efc5d080e70c7628cc50192ef2c5d249e14d882f0dfe1f8c316827f220a3924473959f124e1d74b2149278a464a941178e371aa22e9453992ed1aea1b3c761427f8c5a1bfc4cb882f0fc60a6c493827f261e3922493cc5917962f949528e0f175d09fe97788e7105e1f5c37f89970fc60a6cb1987091c1e415c3168e831482379c13f8be717fe2ec460a879386b20f1c3dc427f9d0629146738a17148229b42a585230eba58fc6fe856f1a2209fcb1746ff905e1f5c4cb86ff05361f8c7e98605220a249c88f83d706ca4cfc3c98eb91529249e4cb86ff1fa644144f0882f2c9a0a6c73887e31b32232446283c9045e249c6888d5b192d249e4cb86ff1fa6231434788db124e30fab29c68f1a8959366138609184539c662c8609187536665e58609178d27865d58609175d1bfe6cc89e10d16)) (q (ReplayFast.packedGroup 6 0x2f645ce8b5d1a8a30846f98443256e0f1419892510b96213c740950909952a665f98825191e2f6400c88fb1c62202caa887990d2a338454c8d45216e30847948ca10886417437c8ab3024619644e49074a3ab304c3048c0ea39737b428090eea37f39dc906502597ca4cec5fe4aa19fe24dfc2578aa0a0471be48d65003848608827f8c91f123a21dca4a4b5f96be41840484df3946a3f347338c2099270d941eb97151a25290e6438c8f18aa31e46318047186518a662f8bcb18ca2ebc5fe8c131b8e309a2bbd53118790bde274902509c508663148209a42e484404841619816311c5de8bd917e60f24073933a80932d6c0988090803320940be9003043a20a4718881d1016583410c801902c2012430d941b2a8632145218c93006e0bdc5f78c8b16aa32345868b95180e31dc6298c3117724444425854b15662ab46f58a7b1aae4c8479587b71a5e404481182090aed324eb069392948720a480180490c52186c3b58b5f0f2a02421d9d2cb064e3fc2024c1610432310c629880b103a2094718818902fa400c10c801902c2321400188292c1a08744138607191632345868b95180e31dc024884b17de4efc60e9475076624345608abf158637ac6cb8a931de246dc940894b145a224c8c885f687671c14649836507a20eca313cfbf12a90586414960d1c621884b27871902c21b1c2c8817782ee02421d9ca6901ee0e7a10eca4320c630220b0c76b06de3f7200cc627043a163c3f8816100321884908427187662e8a00cc01904e2472a0b0c21d0fe2163c31380211052058431082731d950876313801d103a05f410c88292c1a400c3b5964f1be646fc404919f22ea08748e580990e361b24a9a950f2bcd472e0108ecaa37f189c4389489003137ce1608a66962f46fc00c46298c3616442988b168c4f20740be82191052583480186290122189c649961b10e63b9c8cc95e68c531dac90b421990525834718876b0432007400f862902ee1b1caa191ad0e321c7c01387d31be50866414960d0ed60864048862719261644b0d91ad004e1f4c20f8a6684334754414960d200638c4413876b10fe05cca1980270fa6086446986c3239621c4a378acaa3ab20a4b06876b241a186c31080270fa6475436487f12639475638f871b0d7a472e00b91bfa89e299a801d0031c6205e4414960d0e3e1c6c01b91bf0b220dd44c451bfa33a566c365519d927e5304680518786ea33728aac5e52891400e7188179200624fc74c81b10d92163ca2450039c6205e46c183751052337c8aa809100ca06bc3149002a2ab337cad5858f0d9a06940c08077262e024283fc7190c42593c36395f10eaa176c2d693ec86eb0dcc1ba462f918a2304478862f0f0d086e46783bd04364c2a812c311291d406682a91b4a0271c2454b8030a00b1d4c3ac87270c053f9e08095fa9fbf48ec5604f8ba68a129c48f891d0e521c9c9b84f499e920e3a277c6ab0d5206342778cae9d1b3a341104f8988fa355c48a4f338e02117c65f8fb511f91c06480870120313ae608785d89d271f4c8514e718bca340202dc05b070d390e8fb8443204933e61f1812119f223447128b8a99f30f8c34990f9192a156c72181dd19f2233ca9d4e4396b6390a67cc693192a156c87c81dd2a7633e41b783711f15391ea5d849b0f964db41db94a09c87538c33e8fc89c3f07748024e1b84461cfa67bcb1f0fcd2a7e58f87e30b921a5446f85c907ee0fb454f4b1f8b92017c41e8f3707c2172456bc69511b92a568e5878e93032a542d9804f0d161f6c4c048b18fb60f84458425385520a9cac5834904a52a7ea198ae30dc654f254ac699271526861fb89a08b9317241fb802713431a6c90945c9804e17244d08621150f1f6c1f0906b009e22c639f88b11cdd26862e480270fb6013c4c0c3e104da1cfc737958b11630ba412945c9a666009a0e5c3d706ca41ac54a88d30f7a500a02fc6e704c2384c013817d00be072c34d8d3711b6386c1fa872c8b670f84909423984da1f320e5c1cb1c26009c11c8769242d08e61308e13004e05f40e5823900be1cb4999862911fa24041798f892c925afa11cc1cb0c520984709802702fa017c7238e431f8e24044d08cef0d963d749cb88d307ba3f9c1c241cb84c2384c013817d00be072c45885b31c8e390c6d18fc7120226047ae930111a6189c04888d30c4e3f742e482390e3641f454345b39c26009c45881cb02fa017c2d987d3153e36947ae8fdf12061e8c46991d51f652a7e70980270b661f4c45881cb15ae3a4c7098027039616cc56b8021004e1f4cb278a9e95af1f4c45890130d96068c8c345b384c2384c0be805f0e5a09842d980731f8e5cca2d9c1cb1c26009c0be805f1eba16cc0488627163d16ce7098027039605f402f8f5d0eea3f7483f8ad70e361c7c9f141cb91fa0984709802702fa16cc0e587d310820bcc48041cb8396387c799949c9107156482d41cb8bce220cbcb8097039633da709c6ed1f0911c60d682ef073611c23fcce7102fa553cad186ed82fa1bb40a48d3912021a64a2187f91c253abe53194ea9ce34e847388eb91d5e41b48aa944d292945569d084a71ce141b648f8df9269612ac01b4eb9a0da3202757ce712742098406648818d1e3122066c36d094e55c448e85ed2f0a2204a118319197610ac23080cd030939c6ac08c829cb3) (ReplayFast.packedGroup 6 0x9845a38c091802302c7b28bff15ca2db4596868b0dbe2ff46a28bf51b1a42dc7cf8bf717b64e745d28f291782150429d973915662b048fb88171cfe1a9c243848528a51b7e6018f650d16270477a87770b225b2ca61943120ee1b7ca2b93870252342277acf650c3248443458ef5024e34243958538938330044e08c09247e3d9692f802717fa300497683dd18162fe45ff8bf71eca361c5fd52ed804e497c605908b18022ff45fc8bff0eba2fdc7b28bfb0d1e4bb446b913711b54bb6291860904c230246c686d32d622f6ca828ab2a4cb2c3c601525f9542300a7b2c7090eba335c3f786d310963d9460452519bba417a686c7e10f450fde1fb8d0ca4974a8c011c023180548fe707827ea0ff180c04c85df2c29353e6028c09168e362c5e08c01181230145a38ca3156629bc5fb8f591cd22fe25abc04f116114ee29d8ca088eb08a423a80ee918307dc1ed84e6817b2d1c05e88c127412d1e604821d02fa2d5a05ec0bd1542302a05ec0bd168e422a05ecb0f105a24bc4128bff103e230c5fa8aa11816422c6038e0f1f0a282405e8ba520fe2fe42168bdb078e2fec6a78d0aa47703ec46952178bae0bfc4aa5213902208b48ac518f97164d0c8118269231d32de8e58cb71f7f121c7df51cb90a6121448751ad895e21aca04519da0c64e6447851558e0a19f48d2890c80d3358c0349266918305f4ad144759182231446484749ecb0984602451ba2fa1e243c382290a351eee3dd8f64a21738c49c05087a22241d6885941ea0df272473e416f808605bc06b505d8d2e194c98f80f4a07f180c2ee87211d35408e34890f88f7b1ef413990038212234a7ecc75d1b750976b6b825c89df00a42774fab87965262066c17d019933260728cc88f7312cc3dc4f778212472a783c90729353bd607d964a9d732e2c8374eb1821246b2738c3c524a133de67b800295bf0f1c56f4e5f8c4256b2719c36f1c651bce0bd86f29c7f2e2cb2b493b92760dd270cc369200503f61b280fc96b7188ca13403382fa00ca59bc61b1f55061e0c38b8a94ab05f4a08498986da262239bc3651d61187e4378ef48103020402f43719cbe017a084c61d06e103ee1b78108812303ec048417582ea02420b7c16f012105ee0bd8090824f049c04840f181e2024207ac0f5012103ce07980908303060404840c98192024206ac0d50121033e06780908197032c04843718c3e0242063c0c7012104261b8809081a3034404840b18162024200fc01f0211042e00f810a830b007c0c2401d803a0612095c01d025510665e78bb3185631d46d58c168277321c59b8bd6820b0d9409d84190e6e1cd46f8810488330d9409d84191eee04161dd8b5b020a2512220ca551789106609d8441024e10644a24dbf990e2f5c60f8b379b5630ca47fcbab175e49e45dd479597961b4c5e34675ab26304a220c4410132554c1b2813b29424c2c7ec836504920e74216979501b205f4aea8c611886322c312cf4f24f111061b2813b1d6204849a184af095a421ca8694a10f2a09dc93280908277233446886190c4a2e2c311813b077a0eeca0b94511b0e34146df944a827719d45c586190242554c0ab86790252043c311862511a218145dc8c4317de1104603813b1c7e3072220c17d094e2cdc220413b878e039c2178359071227346ba897b0c7248fc09d47398df238f40d388fe89434dfc250468da5460c9a1d5c3ab064d178619384358d2a3e42193c327103a20944138e311542071c54c801910161dac21a85e118f22bec81f8f171fd517863b5881d104e38c400c8aa1038e10d41938825153223ec64988291016178430c90230e721a322f0d5e10bc21c246f9cbe500fe2ff2346c01d0d2a1be430c8e3d0d1a51aca7681a70bba1d5239cc76b103a209c71880191542071c21a8327104a2a6447d8c9310161c142f0d6af0bb62afc6cb93648bb72434b5395ec886b1a5437c836d1eae418430c861f0122067c21a87510c06176c2f08d00886b0b141b68435034605c42118739298239c221ac93f22aa46720cfc1a9033e3a62193c469038f2a644128019154223ec64988291c62209c40e880b0ed6071c63c8c6315f657947ab83271fd62a346ab9289121e315423e95631715071e54c882500322a8447d8c93104e207440581c717da2f948c58bbf17c21b4c9f38e19156a11f45498ec1112a2f7419183dd1951071e54c882500322a8447d8c93105238c4413881d1016071c6208c3d2bfe2f1c42592b7181e0c9e1ee81f5288e42d20e3c81d20aa2a644128019154223ec6498e3110161dac6f984350da64f9c5598ab5155a37ac53d8a931aae0c9c03f89eb1096071c9448bc11792055c7ab49eb9c1e2eda0e3c84b038d0c9e5d983e30d3607cc78381591d7231320e3d2b7247a225419381c7182e2ecc246c69b1a89071e353807f1c3224340e3848d13d6022401f969e886b317c5e58c5b175e212c34d92b7086937ce405881d104a38c400c8aa1153223ec64988270ed6039ca3e8c5f1796316c6138df30792212c32d86071e16409495b87051eae572c60991cb09225474b7f4df3979631241e481571eae409254cc82500322a8447d8c931c62062440e880b191e2fcc6328a99261a311c3698df311e22acc7bd926701ce1a6c5de4df398ca323c3698bf311f6323c4788ab912862ad45498c8918f6))) (q (q (ReplayFast.packedGroup 6 0xd2c03b4bfda92a24825fdcbfb03a600725fdd17103a606125fccc3f27ce31725fbc6890ab619fa5fac94916d608c43c74bdb8b7614da227c44f10aa494a5e0d37507712e963ea800296af1a4464a4b4790aa354a572c70f090e244255dc75d14da365c5238dcf06fa23ca3c1c1f715751b7e22192788a4f1e0c8a540238dbe008c29389138fa635f2293cbf70d6230145ff916917f2148c36f80230d1e16cc5e080bd19f22e9439c80851a8a2fd41e58643180630245048d8d085a2f6c2938912950f3d44543482f87c232b2011d16917f22fdcab48739010a1b7c05e8e0f00462ffc2918d891986300c1ab82230ee22784469891307ae4b5a011c0bd1c1e2e944178c0922d255a49518e632baa008c5fa482fa2d22fe45fb8bfb2ad22b943588c05010a1b7c7be8bff0fa64a8c1c28d1317ea20bc55996b095cb4dcc36f47398dbe1ce49b98c0a8e731b7c5a38bff0fa62d5c5fe8ae50e712d5e5a38bff0dbe1f4c3ad8b5695cb1b7c5a38bff0fa62fdc8b48bf921462e94462875b117e1ac4602808515ca2db43848c031fde30247d3890d1092430c6e0853f178219946e88a41148a039c6cb8a2914e256125abce5f18060b8e00c820905c61e8a5a3c90722d22fe45fb85230dbe1d6c3be8c0313c223143588085122618dc7bd8ab3233a0a746044913a2d2244c5ed49e18fb634d4851836f06ca2d5a358c6b11a361b7a358c69b04c230248b48bf9010a1b7c5d2804f2b1a1a3c5ed8bfb2ad23a2451e89cf0d6227840ca8dd717e91ac636f958d17b602145d2916917f21a3c5fd8e891ef62acc51e89cf04c22d1c604915b17ea5abc56f88f704461ac28add15b0dbd45a636f91690fa655428b4d0b7009e45a436f87fb11623e4c9088c0284131dc4104516997822ffc85b827f08d22fd43fd8bdb0dbe45a4602923f8fae55428b4cc09168e362a7eec3d706ca09cc7ee50d787963b4a803c3651fe741ac469877301213f761dc8d1f165b07640954085810a2fe434a8d8d16592cde1b2861919992cb636f808517f21a542d98bc1166e2cb2784d16b07812cde707808504fe2fe2596c08517f211a460486df0d2a346c5ed8bf5180a02f46c58d3717fd1eee83380908eff3c2453a40858efe02149328c08810b1dfc36f808507d202b499995e90c5a10143698bfd166e072a3bfc6df010a1dfc34786cf1afa2cb460486d317fa188438c8d4d0cfe15643dd836b1fb92cb69758c028eff1b7c042933317ee0214596877f0dbd29c61e5804b0ed236c453890d71b552cb65968bf49d3f0a342b782570a7e1f3a65bcab515865c9465b4b2d97fe148c36f80852b1a30145e083310c5a55a452f8ba500960f2c596810f07ae0d9468f825704e60a3458e9169134d2cb60428ff317f618b4ab485230dbe297c5d2804b07963d54ac68c0515ca2db4596881b03323a7c522923f1b56269c5369213200e1e2a91fcbfb16da2cb43b38af69fe71b3c36d86d118122ff4975805e9d3f012c6d88a171b563a7c89885f515ed3d5608880dd103718ec9ad813c810b18b436f8bdb10361f4c3ed80852ad2244e70789e0810b1b7c40d87d317fe1f5c60287db17b61b3c34781571226021460486d317fa1c646a6874f2796180c2d69520810b18b404290a517fa18244f049138d1e2f045ed80bd17ea362c6048c0314123ecc47e82f3122632aa40dc81b0e712b560fa93969037206c1c28bf49037235c34d8ba50c0e02f4316881b181223641f0802397b60f1c0118ad490372e945ed83c7009e2fdc30386df15ca2db459686d30dba1b6c5fe817d1816397c7aa8ab323ee41247f9954d12a237640308a831466206c6dc4ff382fa302c824880b059e5c945ff8c030ed252bc1044f5597b61b7c4e4882f1baf386c56f4c018e22375a417cbdb1ef627246dc8adf0a22088c725939c8e7335f45fd46df8e72009c5fe8bf90dbe20bc3698c092baa492a417c739004e2ff45fc86df1fe648fc417842d24f25754604482f9fe60d941eb8f55180a30045fa8bf70e722fe40138bfd0c121b7c751839f2372088c06c8bc1105e297c5d2523f87ae3d546028c0117ea2fdc39c86df1566100c52f95e3174a4cfc5e091ad844636aa7f9c0bd18022fd439c8bf9004e2ff430486df17b6492c6048e7f15663dec7438e0f17493d566008bf50e72009c5fe8bf90dbe09843ee8c09168e1b4c6be90a31a262fec5d28bdb29ee3a22600c6df1eaa30045fb965317f6152c39c8bf9004e2ff48d695a71de23fcc60551ad9802594c5fd8739004e2ff46f58ac118062a84a7f8c0a8e731ce492f8c0a8e731b7c34a88d716ce2ff45fb90b711b636346008f9b180a300c3b5804717f653d429985310f3a55d439c80771eca0ec415d80fb04413e6e3ee88d69ecb049caba4d4f8eda024236fcf650dbe11a45fa46df8dbe353c7cd9495123e46b448d4d4f9eca48fc13f869517fe353c6c68bdaa47f42dc7b24ef58e02518c9754caf8eba29b497292c3195d34b62a5860f142629043358d2d02262ada657ca6d1bce2aa49478715195d342628894f49383186c8688ae30dc659c236fcf6508d23d9434a86df17f627046058f65180209845fa8b4718122ffc5728b6d165a363485b8f9f17b64e745d28f29178214ecb9c8bf7102e15046018ab3158247dc73f924f1f7e121464e894b0db229dc5fe46df9382) (ReplayFast.packedGroup 6 0x157e62e8c3f176a2fac5e883c913cd0a562af83130f9a2d3c7f886950d3605f414a8a411ac629146398c5d185a30fc5da93330da62f4475d852318d202b43e983e914e2306214acb4f120e1a3c34a87450d360a521a8c1f109c6139c2318350852b2ddc68983d706ca36d408792570cd20a5410787052b52248405692bc8cf31b4c93f455f969e1eac1898ff1120e1a3c34a87450d3605f45bb8d1307ae0d946da810f24ae0a54107947704ee4fc418e962712420e7c382842d0cd230fc5208d9723390c4e7f88c81169e13343e68ff10d1e1a5434d891d123e5254393873b0e860c4c18e890111fa0bcc216855f123e1c14444891d2f0a008c3fc89070e8a05f45bb8f250e5a3ecc8df92a30b2e0934794879911aa2fac6ce83592846043c33c866911a64a445204d9d919e0d5c3d28511176a342c61f479991b20ee41df87992902033a5c4cbe906b21a6c5d98695187a2e245808b491856398c6d292a3182e3ca40c48bcf1cfa342c73989cb0a2a147c6d891b108311f367f88c7d00462d3c7f8869b0d2a05f41308d9d190231cc62e8c2d187e2ed43698fa10fba23641e189e70f993e86634821527453e5663391a70a464f4c47b4ecf975e039c61c4e0d842a1b4c9d14b4f9fe24b52313cfa11cb51336a268e5a895341b4254949484172fb41fd84cd04162fba266c4cd0d1e2fba266cbef1572250c1fd8bed120e4f245df8cf91a8a5abc5ee8f291f75082e5f3880d0046594c949405daa2e008c47489072bca40ac406807f15c22ca45b48be300ba10ec94988f3169e3514234843d0d362f845d18bdf0c0e1b6c29189db00c242fc0db8ac12596189a0dbca6f1ef61e1c31d80dd1b8501760119517205601fc5f18bbf16d22ca44748ab3155a2ae45378deb1aae34a44a192cb099a3884b578f9509060cc47df88510986131c4aa8c9d1c1a06dc4c889b30812102c0f3805d041513365b48b2915c23514234869b17c22e8c5ef8607279a1b6c909921b25a61332710c07f17b9387683a8f229bcb1dc41b68f570026042498382c51dde512401b95331f91375e76089e39e2e4a22129d58d07c209b41294215842a30b23e6cd1317d51c1e307870b022619a2034c6d300d116ee392936e8a7b1ed418487b08377121c0dd4215842a31fa24bc3d51c410a0e99b88f4842b085462787cd13c636343838157092e43e41418c94892f125c4f18d8d042a313c0ab87070f9a414c0e893290a7a55d476788da83a301cc30085bb03a1278e10a92d48e0f38746c68beb0e0e317410a8c4f0ff2125c60c87cd176a53d461f80e70da6278a383c215189e1f344058707004d1e4e34583e307ae53d2383cf371af908568398beb07ae469c2a5865b092e30643e68f871bae414c4768a5f1f3e36345da8bd1042a1a540258c3f004e3f4c99f8c5d0446332492f87070e161e4c12d8de4a4bf1b4c8d38cd718d141ce8398f9f20a541ce8d388ed17a2085492f803d04b241cc5da8c690096125c60c8443234e152c3e68f87160a414c405822f171a32bc4d38a1314f20a3c2b88d2f064617c442488b8a0e7196c63490b70f9a2f447c38c3f004e3f4cad09072a4bf1f341bb91a70a963e1c3da8a7914da497c5da90b718d230fc291955aa4bf1f345e891a70a963e1c3da8a8112fe125c60c804b2a5231a224bcc7f092e1a546a28c7ea2e31a2c6f4449798fe45c461f87cd004e31743698497234e31a47c18c4f19ae30b28b8cbeb18fe414c8b8819524bd45c663f8c69187e1f340138c5d0da6414c8b88c2ca4bf2f4463f8c69187e1f340138c5d0c122ed49528c2c892f414c63f87cd092e320c92f8c3f004e317438486d30c12313c6348f83185a2fac0ca917117a24a945da52659bd253d224bc49724bf11a463f449798fe1c1424b817d18ba1fe43e68f87187e1b4c3048c69185a148c31b8f7b156649e421691d707d23afa39ac7352991403e36c900ea34f1f3463951718a460fd4304869b108a41548da80d90c7a28e466d8d8d2a2545a69528bd0a29707c4454860122711f363e68c7e9baf205c63447cda4be469c6279171185a414cac687d717d649943e68773277200dc91f8c3f0c0e45a23e6c7d70aba3aa43e387cd1bae09d4011914b006d499682987d722e2202c943525fa2e2414c57588cf0ee631fcac683e10231494e7548127076e1dcc3e7524b8e421c9401b51a7a0a6347463f519da4f231728adcea91106049c8ad42398fb208e28b8cc7f20a621a48b88c4f025233e4ac68263248145c68298c7f2b1a2fac4348c2d247e30fc30394cb22d341548b4811d0d360f8c0f78158a2d330fc5e88bb5254a31a28adc7cd04ea3ae28a5c4a50de53d464348df10f99221e45a9031110d375e3b48bd104c208543ad958d247e2fac61f8c2d06b210e477f8c689b130d2ca064c0590d24a1c6024d3587ba3722602c869006e0d1445a411b8ab2156c08d4c038ab203ea3c9cc691032558210ac21518fd02ae38980aa842b383c10a46498932126c01b45fd86ca4b8a10acbd1176a0f2c60c8bb517a20f245f58c7f0786561c40590bb042a301460142158932126c01b90bb1a8a0d9460282151d46469cab6933f099e17f4324864b2af2170210ac365049e2dcc10a8d1f0f2604aa602d58d06ca01d4ab6823f261611a4ad44c0388d22ddc5b9933e97ff51d427184e103ea)) (q (ReplayFast.packedGroup 6 0x119c7514577941657d43ed87d3187e2f446348c2d254a2ed42468a0b2bea1f6c3e98c3f17a231a461692a5176a306467c8377141657d43e987db17a20f1470795d68393044c0e444c984463ada042ca870fa602140be8c692b0e20f43ed8c7d1902320c42988511e6e30fc2648e0f176913260a48023185a148c0be8c8317a22e345828b4d0ff2012c0db8c4f0d1e188438c93bd0a7e15bc5098a6d0aee37a4afb41b78a464f3430386db0dba13245598a6f036e484c4a444c98c0e276c9408955036e42fc3899566810b2a1c3e987db010a32045e884c9176a030c62e8c8318fa31a45e88c2d216e57a461f8beb0da629ca264cc7d18d23174616884909922fac1e48b4b00462e7c6418b4f14e62bea5a7c6d315f711a461f44c998fa31743fc8f831bd21a5461f86d30899058e34a8de8810b2a1c3e987db018631a4ac387f918fa32045e88c5d1832320c6c5833110a2214c5f58163146e19a47ff972517f21b6436b8085085a0a54ab08367189e121c7118fbf176a2b1c1e581e30991058e63e87f90186320c6168ab3156a2ab45378deb1526355c4fd8a350bea2bec3c3878f045a058c36c8ae52ac1058e3af88c5171a2c145a68ae52ac2016464e8a2122fa15ec0b186ac95f7030c6418c2d0a46159461f900915470a546274a87abea282e0618c8292c3326c51b49398d2a3cdc46e4935a00e5afa3fec36d15da1ff2490cafb18f11ff630d8f572422337c0c089890d963b4401b94070ff924663e990c091ab036446a49018ee2339246ac42d0f7d22b642e8802905f20bc543486d824216ec87d91950e4200da24fc49f1cb521aea1991fb2711144e075824b0a2619541cf853106d503ae1d080eb07490a4607680090521213e68c81488f9b107c9e388b68f7f0d944b047999092223c84d87ce81d7233c075836a8e771dbc6a74739919e0dac394c5310f4d1a0e3698f7c8bbb00146c58bce87e7323c6108c711912362c5ec42958c320a549de87250e4200dc9fd868f0d0643fc46d8def1c1e030cb2983e107621f9c1f986f50df21bdc47d85b70caa1444994920110e6585c8aa8c828b6f2e3c9a08e3e87e7383c34792f51c7a4fac3ac9523207d0a5634788db078643fc6f786191c1e030c2db80d92ca60f842dd87e727d6156c2ac87c3284200dc07d867d078211f42518023052a58a497a42958d9e1bdc70282952c3220341f945b78c321a3c95d43f3a676082c5f942958f7e2f320fcc8fb191e31c463d873318ca1d743698642833b1a3c06188fb0e324a0c37180268187383c06140e3a6821962061c0c31a8a2a84071872307e6030c46d8f9b07ae07e42dd93bd0b6e177450540e381860fcc69b8c73189e038c3fc80c311b605f462e8c2d07ae0a545f5802306b212bc4248aa281c70fcc06188d70fc2236c46380e3033a30b45e88c4f18322ed464083d7052a09fc5f58023187e10bc854419d81860fcc69b8c7281c7030c1f988db11ae1f8469b8f9b02fa038c14a873881c7231c3fc83c307ae570463987630eca2d345c68b0518ba31f45e88c4f18322ed45f58e7312ba24a449a892513721ca495b8813102a42cc4a491d903ca038c36c8d2903391ca6427911c89ff01dca06874f0b6a193a1f9c4af01860fcc432887b10f21334a4a8037039f02640e743f3895e030c46b8729123e0c7c1f9886b114a24e401b43f38186236c46b84af07261f9c1f9911f013213fa394c0c311b6235c257949510da44da393c31f12311ade51685f88cd3203477544afa9de541c7cc8036852b129c7c59571123a36a41f187290529052ea21865902964fa213ec8d3163a4b5c06594912611030e061827d095a12bca4a8df9006d157eade8e4a86271d7429181c59aee3d7a061c68f01862a8462740c38626008c13e89070d1e1a543a2869b093a2a8425687f9292a0714130891b1092157c95183e101861cb461f86cf0cd22fac7c38359207a31ca334cba9181a2f7c1ac842f078e28ea2afc27d095a52540e2891b1092098425780370b862a843fc849d0626008c483868f0d2a1d1434d817d273630fc3348c2d1e52157c4638763169a2e345828c5d176a2f445f58c19009610bc4ae8e73265a332451d90f50b4a46c46c7466982fa1a541898023154209f40e28261273630fc24e869b1e52241c347874518b62ecc60b88ad17d20d642178a3b171242522afcf290a9634bc81e8a7f15020d641b0962f1a6628944bf8ba317da2f745708b6917ca012c2b79097245a3b4a0e2c27d095a12bc01b949515421274189847d0d1e1a5434d81c519d2008c483874502fa30fc640855f1b2e30642548c5c8abf27c45208c19086631f42af8bb3179e189e1e590e88abf157c68983d706ca1f9caa9930b021e556433541c58b861fe401192a31f0e3e7cac38627148207146408c192e5230fc7758ab314de3a12313d587004632042bbcd972ead07160be8a13148229e460c8c81086607146158c3d0aee3e520e2c907185a1d149578f870a9619ac0e28c69187e5cec29e8e0d263512a63698db28627129c13ec68f0d363fc413e84a9123a189c48f9785052b5254393831906da1adca11427d969e3fc43fc86950d3605f4011831311da0a5426686690abe2fa46158c3d176615dc13e83c91f2a4a8c5e7455f985a317461f855f0da64a8c7d04669987e31745f589e71769) (q (ReplayFast.packedGroup 6 0x30d45ec8b9d162a2d740ce86951a6e31ec54c82b718ae152c6a28e0f1b1a235c6108f29177a2fcc5b38443009623ec63283f30046048c73980e302120aec288856f1426365c6f390f72d62328474891b285771e9c32782230d9e0052071cc8300a231c40fc8c8f033a1a546c68bf31c1e35147948bbd1842110c15b8c5711ae2d9c632876b1a6e2a641f980231ce623ec61a8bd9009631ec2a5802101c62e240918bf31842110c3b58bd9173a2c545ae8ab105761e9c03b8511031215bc5098d971bce43dcb5891b31941038e34a80730a661bd407143f39eae0db48308109058a2e247fb8b4e856f0144638819d19061a5446d86191a6e1e4c29892111ec90676641805118e207e46478c471c1e2ef415b868f1a6e009c0ce8c65261a1b4c6a28d8d18423a045f942b79c1e320c0288c7103f20adc6108c57186a311c5de8c830ed62f641f987d31a26197c5388bf321da28e42888db887e72ef45ec874518ae30d46238c8f18f6009c2a588fb18ca1b4c7408bf307ae0d94aa9933f2616088c0878dab1c1619aa15bc74518ae30d46238e0f177a2f64641805118e207e4647838507ba1f4c63d80270a9623ec63286d304662fcc1b2955328ee4c2c9f8810f2c4e19ac3df8d95148108ce36983dd0792279c7448023146637246e28a7c83f3436c37f4051990630d45ec8051191e006c587829d004630845f9822f159e272c6d88dab02c3383c5de4051911230d440682b70efa320c02881f9188e08cc62b93cd0da63194013877107e6058413ec3d706ca3f7413e43f391121df44768c3517b2203415b805103f208cc6238c57279a1b4c632802719061dc43998023091a30841f9843329562fcc54a884904463a8c9af95fa8467383c3478733004622246418c3517b22ef40b0804b1f0630841988eeb29560f2c6a08ab310921f9c2018a150ee23a7a0fcc6951112203415b88ed0efa11a41f98ce480a3222461a880d056e1df4641805103f21dc41198c5719d217ac43984c88bd7320c476877d15c617ac1b38c9b16be41840398071058a211c5c445eb8d2a23b43be868317e507e647688890fce55440fc44c980a2222461a8bd9101a0adc476877d10922cfc63d88850bda17ac0fc8ae328d6591462b8f2114f229ec5368abb1522373c5f984c914c107e6623814903f12cfe4448c35101a0adc641877110e208cc62b8b3f19d3311c0a490ab27992cfe424888919062f6440682b70d2a2cfc5f983671bd22d7c61082c506623c542168aa2967f1a54476877d0d0735141f942338efa222461a8295188e0524986868318c901464448c83186a203415b88ed0efa49bc1198c4702924c340fc8b3f248a014463296851002140436988711e5a4f3401b8e4918ae047c9204233911220343be869519d208cc64182c5021258e2674cc830efa0a5462b926f0a2230d47628849274a31ec3b888071f7218747ab48bf83e244e215bc8ed0efa320c61a88bf20c623ec0a4861b0dc6550c57182950a2249bc62b8787056e29ac01b8d1505863b1442488731e4231ea672cd8d17e5326e1b38b5f2106326c66fc1d50039326e1b38b5f058a32f474c4c2b86da213a5fcc42d08b6584478a4b9f87ea07dc27384e32a5a0bac03b81ad20312e2640188070bce164a5a7d04115452d2e3698b1f8e12104a4f1c9e311352bee69c80269547108c543c4a5094600da539cd31006d298e0a488fa94c332247608c2094170fb482249b78226044464f488f8a2214fc2bb462b889a282a2bbd34f245d15ce0738670889b31f4226857321451136afa844d0aee4ccc5e845778ae657d422684051832223c61f8bb50aee32045c68b05169a214442987ab0ff20cc41e58d410d1e30b4627804b0c0e222c044862b134611f448590e11b6a26940878dc52281222e7df89b725a518ae1988089193a268c315840321c111364478c3f176a15dc640885110a62fac073844d0da631740a4802323ae222c60c8a612b0e2c7c99d83c917a1298682595ce91170d6407383c71cfa4cec6f389f1111511364478c3f120e2ed45f580e70aee3204afa857310921fe422682790792298460c96910886362c559922518d23dec46487691e7218f413990f094c315cc1c2444d911e30fc2bb8c812bea15cc3fc8a63015a237c634868f0899223e2b99550911b121c0f194dc91172234409881514c22cac0f195608aef15ccaa88573214615da3ccc53f201115de2b988d90aee1e6413c8a628f330f0c1eb95cf153a575a2bbcd7d0ae715dc2b9808508d23062042ca0b2bea1f6c5e885770ae6021402f8c5d0fa631a434a8295189e1c240a58023211e36345f5414b8d2a236c37b86512562052c13f4577810a017c5058c5d2bea1f4c304860f154630fa2b9cc3f0f3215dc5f58a5f0ae62ed23c5ca6d1ac652d43c54573941657d43e98c69185a148c3ed8bd118fa231c04287f9254a012c5f5821107ae3afc2168467183258ac1e58331098627cc4f88a15298a222c2b94799941630fcafa87d318d21f6c042805f0ff215dc5f58a5f18fa2d345828b8d18ba2f446168bb50a461e645368d63148e484c31d875f0ec20374496863701ca1b444a64799941657d43ed8bd1185a297c5da804b0fa631a4291808500be317463e88490ff2269c50985730ade223c445853f14a61d6c926879904ae0f2c1448c190446) (ReplayFast.packedGroup 6 0x10e41ac8c0f0f0259cc60d87d70f2a237c1e1838901ce383c5d347958d1e1a6c6068c1125362e9a3c0c0270f56365c1fd8c15221a1da4888880b18323c7448c43f591fe365c47683f50cea3c8a1fac3dd07e918ce21c83590712345c1bb8b2722123d9a1facd970c660fd421c80ad12d259cc85d8d9711ca10e4620879516122d44369878111ed25a66cb927918750fd66f38d9712d20fd419080ad0fae3164b398c5e92d330e421c8359175e3b3c923838917960f0ca75463391fe379c21c83590c6625a461c8c59182612345d7924725462f2a4b4c63311fe0ddc1fd8969181e30ec8e28907235525a66cb843924f118ce6cb84390c6630f493c8c5a8f03205c40c89e113ba379c472843906b22e5c077875f0f0242cc8ec91a127ad18ce47f88e508720d64002875d148e3f4c8ea87951872317c3198d990d1e2242319cde714da08bc319838c8f2b365c3048c411e4618247e989dd1bce239421c88ed06b20ddc1fd86a30d1e1024448847d1ece1e545cf8f4307922eaa47fc9dd1b2e23941ac904909064524405941f27ee0ab44b48ad70efa085447f8c2112de30f4013875d1a9e30e24b7c3591b2e4524824880b13ba120ca0f82ad12d22b5c3be821511fe379c56793f7032216a48f689e112de1a7c6a38add23a125be6cb91492092202c4ee8483283e0ab44b48ad70efa085461093f70966351c3be8de711ca0d641bb83fb12de3acc35190909a8f25a4686c7e32aa123fe2598de71b2e10e41ac862d1cfa49e447f802718431dc445648ff9bce365c21c88ed12de211447f4ad792d222246cb914913ba120c9fb8191209216a41ac91ed13c2379c56b8d470b552b5e4b484b306ee0f0c1e28ad718422f1c7948bcd0d323b32610cd97229241244b483c71112277424193f7032216a41ac91ed108a4b7c91b4ad78966379c21c835915ae211495190b095af0f1425983771e522f3434d8f9a92d3365c8a489dd09064fdc0c890490b52507c1ac91ed13c2379c472843915ae00a405a8951129a25244cd89b912d2376c6108d8f194634347a183c701da12a4318816d010649745234d0d83fe343411a4d8f988239f44f54d0da2920644241837707f609e4a8b90cd05a227bc04188531aae05b43508e749843365c82491490b52277424193f703220d648f689e1087223946f3941f15ae00a44a6896912a2266c4a480b501b21b3c3168f8f01da0f1c68b81ff000e08d4020880d16a238a46284ad787120e341e283c7005607fc4f58951194630824f0cde71b2e239421c8359014602944f08b79172a363c5b88d952092120c8a48ad71016131c3678b9113de328c6ab8b85171a36743b580d907120e341e282231a1a2d926cac0c317392b5e6c78b7113c22de45ca80a50146379c6cb843906b2120c8a484c70d9e27bc6ab8d9516ca1f8c6ce80d907120f0c56b4d9d9f1e2df401894331701365603e807b00f2015c0298055159e0f145c28d170446433cab04d8f972a27842348b789aef26d48ec4d4f8d46291a69cc7d9262134de405911093c3365c7918de70da62e045ca89e101ce383c5b049e18c5a009c03e807b00f2015c029805508720d641c4838d078634dc5b0869b246654fc11789e116c934de316802708720d641e48e7d16ca2dc482589e1953e169e3b889e080831e0402045a58b4e169447b45a1809644c42e385a30b4223da037c365268601bc8724647802600da085c10d02165c6407d83ba8a27193432385129a5b48c4afc91290d9534663e8800299e31f640014437886e4762674c46706ca55aa672c7a12afe210a657c76b0032417a64dc76106be280a610c99b046906c691881b1035a473c2c880d6971304841e08fc904ea2e2401b4bd9a2da5aa41dd4b898d222e2c2dd4b4f8ee21a3c46d88d324760ea42ac918c967f28fc6788daa962b00843bc8b8895775c8c42b84852661258640b89612cf92a66a1286631f2e1c240028c6294fb28dc8b38aad13f61aac4068a37155a355c5598f7b121a24445818851037e327450f8a7d0b3614742bd4a7d8c8618f405a917c94c719249fc421d91f6052410e4a61a512313a46ace1727cd221636987092759211e8108c368e8b1dac8a1882515621e84abd88068dff48c446946b1845e0f142218e7f0a76016c559881906ba0d6c4e48f4925d11a0e13981088bd70dd44694563973656a2264c24100ed10865319062857704042894233a4f22354933416181b21efa091c68b1a364992071c0e30d2a363461a8bd900a2038c5f9812302c2322491f8c7b18ae152caa887dd18e21d741178261191e2e7458a8b5d00960f242348c21088606742888ae318ca0adc1c3835b195e29e411942b78a96272c6f38ce7046714f4696419d9bc63542091cbd917e6014464480e32aa21f74638822f04c2323c91f8c7b0d2a186446d83c31c1e53d42888d5114ea273c2348b2703a2158c35840e380a232240718d1b0246009c98680511912038c7cd8e0f1c91048e6c680e3988e01446448261191e30d45ec868f0d36315c3a28bbd01c631ec0138c650da6048c5f98d1307ae1f7499f8c710e66088c3ae8cc2824732241308c8f0da6152c0258b9d16ba08cc7448c211466358c9c28d151a5a231c29e40e38d361a3c0288c890fae56342108769015a197c13983a91eee234a028cc8300a231c40fc8c8f0ed6))))) (q (q (q (ReplayFast.packedGroup 6 0x864115802b16aa08943e88c7721ee24b44da89dd23b2059c4928a2b125230c402585a5008247ac87a8c9f283e0be414689ad1a661682148cd1919e22e4c636421996aa00ac11791b118da1f4487b8c76800717fc10c896f013202e4015804113c2365c4728439222223d440585a905ba000c63086d918fe16aca2b822f11720d345ea400390163464001902d0429086605c822312de379c21c83591772086462180e7248e0e245ea83c3069a013c155421992de02e447283590bfe088c10c8bd5045e31b4148871b0bda1c8463088b318a6183c5238d9d0eb60faa148c5ff052240c43d4834b0a665034b838076843317fc1a68218852320cc41f940d2e0d08d682a8150843322ec4308c7e82670d3432484e703e200dc027834281db17fc81888bb2066019401a40b99bce0d6421c838d005201044f08d9711ca444447a85a9033202e43be85ab1bce0d6421c838d1b2e239447a819922223d0c350896f13ba0b4c8f6840d037e02d407686d32ade05b44c189d5191a120c10c40ed9bce0d6421c838d11ca27746cb911105a6103405a91ed11ea06647a186a112de32346218483026603b44b389d30433021c1e741338606365c888880b017225bc63f876b06b227748f686a1191a120c60e84891bce10e41c688e505a6103405a815d037e04cc06c8f430786278409683c9009e2f546a787df224608d411e87a1068631dc2988a470eca1d8c07d8c9f01ae170c0218036826702e46f3835908720e346cb88e511ea4444020896f13c227741fd86050c6204cc16782d3081a1a8c63f8c4318c21dac10c41338efa06642d480290b5503be09380d68173379c1ac8439071a365c47288f503321b3c88885a9060603640148f430d4225bc4f089dd042a03bc31880b9052203b409983c916aa32346368c4317aa0a048918c770cce102485f885523a21a7c71e92c08e7f515c40146678d464742148cd9711ca10e447a91110b521a844f089dd06b225944b58ddb126e0a0416991ed18e2103424586a302d903be6f3835908720e346cb88e511ea066488885a9005225bc4f08a4701de036c5aa8c6d1b865d4a077c3591bce10e41c6896f18da365c472843911ea066488885a9005227844ee8359050203bc49b8951130a25ac4dc829123b21b4c39f4303808225bc6424235919a2344084823d11fe551a020c6a112de27844ee8de71b2e239421c8359222223d48ed85a9046a18b4333869f0db201047a1838d005203644a5893712a225ac4dc829102662d546468df91862314c307806123d637ea020c66713ba365c21c896f0d42222447291db11ea44442d489e10db200ac4a889b906061a8c4cd835906ee0fec523804104f2579a43ac76b20bd199e1fd83771b2e25bc35088892222202c40688e5087223d411a862d0b52476c4f08de706b22c346308c7f18da579c3b58ba50f46088c333838c846b365c4f0896f161a1a844448c4313b626c46ed88e5013e323443a843911ea44444ee8de706b2001c11a838d0c62038439f8a47131a102211ac02b1b2e444440688e5087223d42d491db13c227741ac893712a22e7c4c2899b1372291c11a8303018207fcb4d473f9b2e239404f843911ea44444ee83590c620384523816d037e1cfa4c6c48909164974935473fa83e4fdc39f925c90eb365c472843912de49dc47a485f9b2e239421c88f50db244442d489e113ba0d646a38e048d4b0b44a0f430391ca10e41ac840927fe0c0c16846a190ea1a8423e8d848d43365c472843910be25bc6f188f5222216a4586817d18c21b644f08c8523b6252c60e887509022d5423f8c9d0b8642744068c6d18fe1dac4a889b9101627746f383591a2e0e2458d82d101b24924555840d1bf230c430f88490d4a1a8462985f318ee4a144c64d8592de378c60e8d9711ca10e442f88f502fa318436c91110b5227845868c8523b625444dc893712d649e484e86cf13ba379c1ac83c3252a0f1c5dc82911b0a0e346d48e05973e291a43acd9710be25bc6f1817d222232144068c6d18fe1dac60e880b13ba507c9fb82ad02ba200c403887510ee492401b8b1b078e4f7c5dc4df98d9e38f484e4de392de128463f485f92de31fc42f84ae9b5305f44b78c610c1e314a6d2cc3b0da631626cecc7718fe291c40e875d18d9327e5aa8b0d193d36663ef93109a9f1f7c1a683d90555351e351861703fe4ffa4b7c0c312dd2e7e16e94b300812b7656e83f51b2e10e40618c6524f2311a56ec17d12df25a41fa8c711b2e25bcb398c8892df3e7c071496992de05f41fa89691bce10e41ac869501c6311c34d904b21792b5e1f58e1e92df25a41fa8d970872030c63292790d2a311a4b4c3f51f22030c07148ff855a085c79d840687eb25a44b783f50d2a23fc6cb8c1b2222203460a8f9100fd25be1fa88ff12d225bc3ca8c1492df0fd447f89690d2a379c7cf8bc31e9a2c9a4b4c46907e91e5634a8f9a8f034714609473f810605b21fac78107ea009c39f879525a230ea3cac73f0f020fd40138de71b2e0ddc3be967318821f5c19081950c672eac31983c9178d1cfe3c083f5004e365c39f96731bce0f741ac843911b21f5c3ed89eb248e2f4a39fc78107ea009c6f383dd015a0ddc39f87d70fb640aa39fc0ad08720d641908bb12ade491c02782230e7e2f323c0c3f5004e23fc6f38d971ac6) (ReplayFast.packedGroup 6 0x2e12128c25116d202dc5cc813f13fa095c142838716e2110c1664387816e2e6409f89fd04ae0a144d389e116da0db43b88491299a2e5442783dd1b920bc680f8bfa859b36c44fa83c523a50946128801716d204fc3b8807d00f601e402b805300aa44b4a9f82cd083e466a166c2e5085a04fc05280a313fa095c8ba82851b6227d41668b9d19962dc41e284ca859b04fc05b8b99085a27f412b8285134e365c3b88b95109e2e047ff9279101637945bc425190ba2da405b8b99027e1dc403e807b00f2015c02980550b4a54fc1788251070e0b341424387885a029405189a71b6227844fa8b6d135232f423e845516e20f1426042f180aa015c03c807b00fa014c09f85a52a7e02dc5cc82d713fa33ec282825706ea0a145b68003134d094602a805700f201ec03e8053027e1694a9f885d16d202dc5cc877104a2095c14289a713c22db42148cfb1006406c0bc91ee850b08bc05280a10511094609f89fc802f2da43b8827900fa01ec03c805700a6015455882852a7e094412a93010426083c1788017115a2e4200bc0b7173204fc3b880a5014e20345ca87c9159621244398897002e2a445478b5912de2dc49ac8b6c850b09e45588223016e2e645b4813f0ee2029405080a307d62dc422183c509962e544f989f1080627244b78285070e2db412b83570f922b2c3e58aa31f6e333a2d2c81d18410fae13c8ab116d204fc1f585a513162e422d2cb6904f22ac41f580b7173204fc3b880a5014e2e54877891921da084c40587c91596212443788730172005c44c8a8f1b2e25bc7ff8b6d085a4d621f5c79f18421dc413c85a502fa0c0c659880707d6186caf743eb8bd60faa2d2c7711006201c438924887d701fc5b640b787d62e143b8813f104a02dcae985a5125e27922d2d1432ba620943d08ddd0b5e57bc7da9732816f09e409f83eb170a1dc441287a122862da43a28ab10d3e40b44018807016e217443985af000e00dc5b686e70e3e24ec823953887d704fc5ca92b3053a0faa158c13f0ee2029405089f313ea100c54982b087d704fc5ca838516e20fac5c8877d0ee209e405280a716d22a6c4d38db10806379c4fa8a91159e474c44e923d16da10b440588492832240c3e3880119825382158d23d05620a321f5c26117290b3612b89fc827f09e409f82cd172a2c3c14e8e0f1e510b365cc8b9500aa015c03c807b00fa014c1f5953f027e0f0c05280a70fae2e44406889d1522285446d8b750d2a0b320a3c2e5125d04fe5ca8b750fae2e4402a805700f201ec03e805307d654fc13c813f16d22a6c4d389ad0806379c6998a9112e2148c5bc8147173242b45b88acf00362db209fcb9516ea1f5c5c8805500ae01e403d807d00a60faca9f80a50142029c09f8257051a26b42018d33152225c42918b791dea3db45cc413f972a2dd43eb8b910ee20284053813f135a100c6998a910ae214fc2d2413f972a2dd48b28223027d051e05280a71ed904fe05280a10146029c1b28ea316ee0f5c68f842d08fa07641d0810f081a14fc2b88a1b12fa250c09f84c116c22dc40a38d448b4b469491e45a1858e160c402440d8ee21f3ca5c83bc87d71f4c5ca439391a62e2c283855d0bc62af46484333a5920cca181c0b919190be63b5920485a70d949894219a4e609646fe85d50aa507fe0f8874b02db515c45c40e387ce451a05cc0b92546038a05cc0e30172169c64140b98172315c347816c817307fc013930d18ca31c463d875d186a1ccc62380e30a96086413088450fc63e946478bbd009e2fcc36980b91b72330c51982231a2a45cc153421998f630d40ff8c47004e4c346328c711912320c10c8c8f00360a741c98c0b17e62ef4850829181ce0c4a10cc6d3101a4e8a0ffc69502db02e446d413394d62ab43c488f3044610b4aae40b987c2038a041c04f1cdd010641f88332c01000e4b786a1191a365c4b780032222239421c88f50b5202e416e802b008227844ee8359183a120ca0f93f703fe06444a88a830266291c351808282670b7497c40c18d2e1a44a1c40038082000c05c802b13c227746cb88e50872444447a82dd0b520304099941f03fe48e46cb911111ca10e447a85a901720b7401589e1129a25bc5aa8359173e217c0418a46826702e40158d972222239421c88f50b520b744f08003018224dc4eb896b12de04b42598de706b2021c5cf83cf0712291c3188f74818327746f388e5087223b41ac837707f606240c8900b08120f0c0fb847d19c5020e05c8d9722220b74472843911ea16a44f0802b12a226e449b898513ba0d648ec80c102da020c0df86a4800701044b78c85017201044b789e111ca10e41ac821900062ee46cb8223045e31b46f3924707921c548068133052223dc36b8c6118fe207443a429190160a42099c22f18da08ac5aa802b0446365c8d8813323a216ac47b4133a1ee31dc8968c7e800725bc10c800317aa0f640994291a2ee31fa10cc0b9005625bc4f089dd14da239421c835916aa2ee41488c6104322f543ef87d918da30c463b8231045243dc3ae8a4725ca185c8598d76843325bc05c829118c227846f38d9711ca10e41ac822f079231b480687150fa208646188c770b4a1b5c02588f70b46167416985490e1a21544c78a110ad90b4e4b780b90522379c1ac8439045e31b46cb88e518c227841e4900d0e2a)) (q (ReplayFast.packedGroup 6 0x3c0445985ff24922002028c2a11682183c02887ab007a00e401d803f16aa0a6c3378a45142e339c6fe87b50f6e2d143ad8849169a1a343d0851101862d744258b51116617c42b68b34859b3f7ca7f42a196aa01443d582a08563009c34a8afa8543554401340518f5600f401f8b5500a22d143ae8dfd14f229fc5368a2502822ce41508e2f16810a865aa803f007a01445a28dfd14fe289401d860f0cde0a6e38480c3017101465aa87dd16a21f8401e803b007e030c028884b0f6e29fc512814116722d9c5a0860f0e1219ba0a0c65b229d029e05387ab0fcd029e5a2875d007a00e43f18b35164a54a496683c9045e34448de40a587ae2344466827d2b524c2a051c2fb09620c7c14d40a1858a0af40bd81710b0e01da03ec099154501ee62f826118c101e68148c5480af015c33a8ca31b49015e3a08a3680ab1e9427e8d0480a71b6c849401796ea02945c08b950542009c57185112866036434a82cd05622df403c807b00aa01f4029805721fa005c5b280a10146029c2a5856b1426286c536897d02820f0c7c888dd2a7e1d7466240a586822e6403c807b00aa01f40298057054243f41588b7d172a005c5b280c3173a1c24052869516f22dd43698cd725462e12052cb9501862e741c38b95002e2d943f180a4870f2e5400b946916c90d065ca83411702384c1c3434186822e52052cb9105622df403c807b00aa01f402980570542029487e4387972a0a840138b81068309845c882b116fa01e403d805500fa014c02b82a121fa2e5406180a517390b365b08e0f17290ac65ca801716ca0f846c38b948543005c5b294cb17290a3637a8518851323343d7428582ea01da09cc13f027109463ef8df4827f4ce411d81088273040499c82452915005e00b8b9482470db4a1d40179b2a048c5cc8261172204e45b8801700f201ec02a807d00a6015c87e884b027e48f45c28a8d1aae28fc54e8b6c827301e403d805500fa014c02b812302722e6209fc07900f6015403e805300ae005c87e8123173209845c8884b247a2a346ab8a9114f6100c53782790efa0ffc12b813f16d22a6c03f8edf078a2db44058ffb16e104fe1088b7716da11f4474890e814b212c05280a713c504e65879560824704e45be81231722005c5ba807900f6015403e805300ae43f42a580a50142029c0618b9d109648f44f18a91170228540138ae30a2215b209cc13916d2048c5c8807900f6015403e805300ae005c87e80a5014204fc20180c31f062e745b888e1109648f45468d571c1e243c5b0847d07960d04146413f82462e4403c807b00aa01f40298057002e43f405280a7027d04e60918b9100f201ec02a807d00a6015c00b90fd014a029c09c813f9522226c4258d948273383c00b8139142a25dc5ba837701462d8409f8b7912e23424b9d413f81ce390209cca1512ee005c05080a32e761a4c3458b6116f20f24a05412382722dc400b80a3027e2da45ba825112e25cec28890a502462d845bc802701ce2e04720935b24cd094603c807b00aa01f4029805702722dc409f8b691426286c001897f16da0f748e284911ef254fc12b8284827f04e45b888ed00f201ec02a807d00a6015c00b90fd070a4714a9f8b750eba0944248849d173a3e0c5be8ced027e152c50882571b8a347c804810f170219b438282a084a301e403d805500fa014c02b801721fa4714a9f875d16ea0d941f4827916ee36d412b813f0e6e45c42b1413f96fa33b42a58e11142104e603c807b00aa01f40298057002e43f405280a3027e2da409c83cb16c22dd485b8b79004e2e04128927915662ae450a8943098e11f439b8cec84a30f2c5b083c300f201ec02a807d00a6015c00b90fd04f210b425a84331d462db412884a7173a404c5be806f041e4d0a09cc13f16d2005c13c813923a65c9c216843308fa2db4128c3671d462ddc107827701360c545514139827e27cc50a840312ee2da403c807b00aa01f40298057002e43f405280a101464594146822304ae0d941eb8d1f0742043c06c813916c24d0cb9a413f84f20ddc1e2844323a627cc2018a9b171a110c1e291d313e6100c867822322c9005e03e807b00f2015c0298055002e558205bd71f0499005e09f8017016e10145ca40b7972a2dc409f80b707860f2c46e869b16c102de00b958d17222dc409f80b717321dc415891d32e4e10b4219847d16da3f8c1b28b5f0f7e428c0838956802f02dc5cc80a500fa01ec03c805700a6029c02a82511722005ca9f880d113a02dc5cc8b6904a22e4402a805700f201ec03e8053002e54fc117880d027e1dc405280a115222a3c2018b5913c24b1c1448b7116da0f0c12b8acb0c923de200bc017016e2e645b4813f0ee2029405182cd085a2e541f587a3070e0b9440580191c621f248ba8b8108aa238c5b888f3078a4a72166c2cd172a0fae1288b91002e02dc5cc813f0ee2029405383eb0f462124437880b00322e745c08899151e365c9f3955116f10fae00b813f0ee21e8c00c91ef10110b361288b9116d202dc5cc813f0ee2029405183870f920b345b88443078a0ac42654387802e04fc3b89026859b1dc409f841f002e085c16682bd299a0e1c43887f326e21ea40bd81712be50e1e3b887c7070e38c40ba81710aae00da1c3c7a9100213f42d7818127f90b3610b8ee3058d094600b8251225a) (ReplayFast.packedGroup 6 0xec607d83b101ad2cc603892d905d2341a596c5cd0b8a15c2594d54b2ad929762568a5c897b30cc62a96df1a5e12f490547a98f4e49843d44b2582061cecbcc807696432334a2a8108963738ac4348afba77200da4afcdad17e51bce0c08d2c8d7318ac63f459581360f64324895e836316540d8861b1fa216443bb920728620af4afe82f3226916560d8802102fe0e5e04b836d094a1ae210bc21511e106c60bf81b12df20dd42528cb48363085c1ba861b03ba076cb0981b1240d085e30d837501324bcc0ee9613240e1654039817f08561bcc10b901d0c3605fca8d865703b6077457d8397077d2bee30d817f2a36193c32b81db03ba4d040a783be836305fc2128cb50b1224fc0d8807695ef186c29891872a352ade162908895575a5434048339066261254dcbe30c1e2f92546cffd18792a2e3a5868c9513282462e4a8398d609846374a818a4634443c382dd12b1253657c894d18b129fe399868c94fb2f8c5f287f517bd286e6af85d8942b2f245e58bcf17a6011c5e249e9a88e13822d5d4250e122a6462f4017802e327a034c0170b5500e601c801700d10ade00b8039056d26de01c8017136d279600b8bf493c700e400b91f0836f005c01c81b68d63005c01c86b093c300e400b8cb68a37005c01c851a93b7005c01c921693af00e400b89e889df00e400b84ee93ab005c01c8e4285ab00e400b82d4935b005c5b5498f802e00e48d8498d8072005c54546798072005c33c49838072005c9784045802e00e4022485b802e00e442d497f8072005c7a3497b8072005c90149718072005c7d54967802e50da20dc039002e106a4acc0172d11255600b89da92a3005c6d745518072005c2a8425d802e0972046c039002e02324a7c039002e465a4a6c01719d5252e00b80392c751b8600b86e0866f00e419b49498072005cba144bf802e00e425f493b8072005caa64937802e00e455b49318072005c859492d802e00e48fb49298072370a0afc0170072057a492c039002e2a2248ec039002e423230bc0390c2d23fe00b8039205d23de01c801715ed22be01c8017115d150601c80170a81229600b8d6a913b00e48bc48998072443a44bc03922f921d601c801723d5217e00b8039217d20e600b91d0906700e4498482f807224a23d7c039002e437a3cfc03912591d2e01c89248e8b00e400b8c9c8e8300e400b89588e67005c01c895480b300e400b80588de300e400b894e811300e400b80888d4b005c49b46a3802e2542031c01700c51a8600b894c8d27005c4a5468d802e252233ac01721e919b62a58dd08ccf2efc5e1896f09e900ce37180328bab07bc34d815911be22940ed87568adf22e4a63834e8adb0ef459683b8893b1274327449fa81a38f224ec1d10a6d119e68f8b771c1e2cb21c3c8090bca359a176ce0325ed00fe23390b5007e1bc20a0c30d1db1029e62f86d31881014600b80390da61824470880d14f900fe27482ed216900f61ec8cac807300e45aa403b893a127a01ccb350072383c590403981862d740a080a7167a00e401f812d00761c143848b4115c61b8c30d94330a2215bc50d897f007a47ec363403b814e2cf401d803f0cda29146d8856d165200f61c3814100a22d2401e803902c61a5459892fd21ae2c922b6c03f014e2cf401d866d148a36c41c3814100a22d2401e803908d21a5459885b3078e3b4c5924387828201445a4923f16a105060538b3d007200fc59c838702822d121c3c05116920e1c7498b20870f01445a4856d078602b41c38b448adb029c59e8b390c0e00e401f8667166217545a285230ade15b450845d59672029c59e805116921f4c2ea84051651199e096804f014e2cf459c860700a22d242598387168a1f4c2ea8b292b1a34945a88b2514e2291495745d58c0e00e401d80e7027a25cc2b6cdc5255d0e1e0538b3d167200e401f81418a4615bc5088dc50281029e0288b49007a00e401f80a7168a2cd41c38b210ada2cc42ea8b250796199c59c85230ade286c4bf8ed31a3a2d42333c0511692029c3458d1b052917561c38051169220e4417456d80a22d246d18b250d1e2cd40538b45070e2c846f48b2907924b344d38a6d07ba364c59c83ab81ce4b3a1c3c05119f22d22053c05112262d22028c051167a2d543d5803d007e029c3ad875d169a2d141d5856d0f6e21242ea8b5d10960e1a2eac91d1236560c39a40a796aa014459e803d00725b5c53c8a8114da25fc2b68b450baa199c59280a7259a54a41e48b311c2a2c82333d6d70ada2d1453f8d3316aa0f8459a8051167a2d5401c803f0ccd1756b6b856d168a29fc6998051167a2d5401c803f165217541f68b350ccf364c8c28b388bab2d5459496d70ada2d1453c8a6d00a22cf43d583d70cce364c1118b391a222cd22b6ca8112fe014459e8b550f5600f401c856d1652578c59285d50516088c333cef907ae364c99f45d580a22cf45aa95e3078623641e688da8adb2a0453f897b0ada2ce45aa8051167a00e401d910525462c8459280e72e1515b64bf8b5500a22cf401e803921fe364c3ee87e107862d445928ed307ba2cc22b5c8612105158e3909022898f0f7c71944b584924ab41f287df04920d341558a6908ca341c3b6951501e6013a1f5c53101f50e8665e82c52ee50e1eae38b50868333cc3db42a1831e003a14dc76b0d1a))) (q (q (ReplayFast.packedGroup 6 0x317c29d880b06da23648208c5d08f623e426b8077057a32d42868b1517f6218c8a644d78f02318c05c84cf182631741298bcb03f231642f781a117ca362c62f853b1016236423d88f918b62aec40b8819184e0f141178af90312068c349893f131209dc7bc83e3175e012c2a089f3156622348a4874510721524291819c88f70db417589f908f6068c4c444cf91b210b41298bcb03f231640d08be5045e1e0463180b908a6133c62f880d2b5e0f0c1e48baf02461244a3f88c0899f236422a944703422f9462e8253099e268c26b85d5239a41e43eb834504ee048a2eac25320aa309c5e581f918b2515c45385d52aa2237c5d78c390d1e51c495249a39042180445c945703e23c92267d4471042125424984cf28ae22fe45c85ff0c0222fc01b48d991b2094c5e581f918b206845f2822f18ba1e0463185ef15f20bc460983c50886309c29d880b134611f425284a328ae00dc2ff88b90646130c4f98e0f0a822eba4d1c36d1fc6108c21282bd05864f1447c82770782074ca2b894d9b7a00da47cc7d710ba22d246cc1a117ca1e0463185ef04a62f2c0fc8c5918be362c60982f187ba372424882f1299906861eb81a0915f203419892a083433cc40d04881885a116cb088fce834307e41298c5d06ce068458e90671b0e39da0d0c1f904a6317400e845b0736297c98492d70bd61dc499f401d86ce0e7c1ce8ec7207601f408381a1003a061407947e384a62f2c0fc8c59045e48fc3eb8c2718720c845d783c9290a325a3c0c01b18b917be05c87f911f6006c845442190a21d121fbcf9320d622c2129d4cb18b65724613825300f623b47348c3903f2030c34780b91892212c4a642538f02316c6d18c6303f231641298c5f101a39a41fb80c30f02316c21080b918721b7436d8af9182617bc5f28a5f25fa1a3c6248fd3184e013c03089e119b6386c8ac45ef98261e0462d87db14ae094c62f81f918b2318c73483f7018610846518ab912862ab46ab8ab313923dec2218377101a1e0462d80b918721b745d78ecf078e50a456f888d204a22bc6688db9239611f44f142538f02316c3ed81f9108a17bc347804f04a517be2f78781818602e463181f918b2001462f87e30f0243ac6244781984e39a461c860707ee030c05c8c6303f231640028c5f108a2ebc3f18ead17ca039c3ae84210db62be42918671032a36e48c8881918263dec1e389488bdf16cc62d43f787ee39a461c43f78bde0fdc5d745ef8f022f941f685ef18c6236446d80c5110117be613878117ca17bc7d28c5e8bdf17bc47681f918b2030c34788fb279a31222f7c78117ca07e462c8fc125fa317c2f78c5a8f03039c0fc8c59184e3d4c51e89cf11f2304c1e3878118c6317400d8a09004610b478247819ef62acc0fc8c590f02110c3f191e518bd23e60fc8c5901ce309c7a98a3919b63f6c62f884318c61e047ac87db18b5210e5878c5c8f033dec5598f9f03f2316462f880d11f2368460942f38a0a2e72155d5532b7505363f083ed0492282c155804f029a4c9ca8a83a506d635cc3d282f30a5e324c4214715a1060422314c76f0ed22da21e6c7691ead0c9e55893b4861f1dac19383f2855709243f083ed054e0aac18791e71d4508ae7ab802283f34a8c1158c6303f23172115d2a3018602e43c0822b220a1a3c6c682631be63c3462e422ba5461e0406183cd04560d941eb8d8d015a317452f86952aa64cfca3b930b04464fc4314867581a2461a115d2a301861e046138c4901722f2c62f83cd182623844768af917ca37cc1e2836d045641248ed880b102631743b58cdd07e6181473b8c3900c23ddc707893b12921f4c5d78ecf12f63dec53d8c5b1b72222c28a8044845723846248aad1aae3efc8e58ab314f627242018be508860f141988af9264202244d1822b216e2ebc02587151da6438433a884b1e5508ae4708c49155a355c7df91cb26421ccc55c89431566100c7bd83c506622be461c8fd3011e383c5d78dab165608ac3464781818602e41e68c1325462f2c57c87dd11b2428c68983c3175e2f9422187951afa309c61c8fd31892012c4a780230f022acc7bd8977139236e404791890e2a2b7c28a898e8f03030c05c8c3917ca0f3460988e12092452405485a911121df457c8c5d00d2433c16795cb04990f360618469079a2e6462d43cd98c2412c2468781080a37a41e683e92aa61eac1b294770f224c2c9f880d124751e065f28c2718c2412c5e580b909662ebc76783c900962e7c624854b0f020f7462f884b174a048c6e48257021e445c3db4ba59be602e25cfd65318c12e762aa96ce97334b446304b9586ce468a5c9c7411a7e097a5c8c7692a921e8a3a6c74d05ed2e36bbc853301292e168ba88050f824af25c0c6751b752df66df8bba96e30f5c1259303073915b61b7856c8d1704243458b711f222de43b68531128a53d25bcc0fb024e4c2a34cc367058a400a1f7c69907de0aea5bac33b09612dc65b885310f252dc630c8793241a3d925b6c1090cad2dae30c894496d31db4b8c821a96cb00649284b618ed6442a5aec23b2c092d661b2849696ab129c7ce8ad096a302443294b4d8ee22d3215dc10105764df40844935926a3f740844b4d90e220225a4c407055a201a09fc8d1027d2d160848619168309cc1444b3d9092466259cc681292e0aba59ac76b1001) (ReplayFast.packedGroup 6 0xb8e91f80d381a600cc14a40d388d2034a09dc6f11329034e01982e301a642dc49a813a85c71a542d980d381a600cc06182951485034e0198c6f18f21d740618921216e2eec14a8ae32dbe144425e8bd71efe2b8c34a880b2b0e034c6ae8a768537186c49c8ae3264a234a0e3c1dd1be104ee01980c3191e0174640836d1bca1dc4ab2925b2006213c1628ec8806700cc3e990a30066071c34a923305c61e5464387690fa6307c09d8c551866030c6478bbb05362f5c53889f515862d146a08bf10cbe48a41d48c091856337403d862b25110a6e01981c70d2a0f8491941c780661da43e9829b0292397c0e3429b986604ec62a8c450186323c03c82e3053614a4a1a8ac11bd648bc29f8ac3190e00cc3e98c1f214610fc5dd8a7117ad14a6171829b190e30cc09d8c55188a00cc3b487d3183e030c647847d2c5a334461590a317ae01ec03c8bbb14e22914561846b245d0a6e09d8c5500661da43e982e30186323cac690d5053611f4b168cd11856197c03d827321da37b428884fd114e5a0214dc03321aa563409d80c3043a1da43e98c8f2546197c13990ed1bda144427e9681218614ac51940338276030c0198c8105361e5434a8f912bca14a4521429b8186323c17180332c5a04ec63c8c5518663114013901300f500ce09d80c30066323c03c829a8067009c57180330c3614c43fe920d0de50a6e1b688d91582320466e80c3191e320409d88df043a009c4868a4310921f7414d48df8276030c3ca861b1485236663c813b18aa30cc6f58e830c0a580a453d0c314661a2e4248d5725110b8e171846918890b8e96880c3070a1f744908c3318f2412c5eb813b2dbe0b8c47d8c8f00f231547788a451bd6339c56089170f6e11f412b83dd1c1e2ddc1df8bbb17e2012c07383c9021e5292235d5eb25110b8e171834196ce5542171d2d1004d04eeae3813a838f0b8c640413b92261a3c7c8868b188a030c013807b0c1230cc63c89211c1e2eec347821d0efa323c5eb804b038e0ddc6f48c1f07963324453890f08d60f5c23e853f267e2ddc1118257068204ea453cbd7190e307c1988b1115822b0c2018a7b15262df49398feb11360b742d193db0d4111ae34780c312421a2c707821d191e24341eb87052aa62e2c33f41c79c1e2eec6198bd70096030c490868b188a08746478bf104c60f2407388a7021e04f44b98d57038e14fc6cf93bc838f1a2c6228e0f17762fc40738bd7079230cc02588a7021e04f44bc8ce70d1e030c013807b0c12098c2358c7912423dac0e348a78d1631143478e0f177630cc061802700f618245eb804b04c62fc41e480e708d6248410e8c8f2a4e1a0438288a7038f383c3458db11902071c3d3965304462df240dcd650c7511ae288881b021e11ac34048a795862432345d0ff0fa6383c34586192419218e10782769087129c84146238eda188c796436986d23bda31ad5410ed21f4c31a47e38a4635bc8ac441d86d610746c192dd09c51eb607080e9151514a6013861b0a511e0640281810b1e17be4c480368bab095c0878dfe8adf23444668f210a9621246fe880304ae3a3226bc5551fad133e06c943c85d3233432942a987be5c641de42a7854e0ba41544471926a1f9a1d0c77907410686061807b8342008c05c8253179607e462c8af9099e01ec63184d7182654042388be5045e0d641e289d488e311c43fd8c3888e3133c62f958d18b6309c23881f918b218b46c6836507ae1a3c7e991fc89af133c62f84710bde07e462c84691872135c5f28f8307d256347e98c5b184e1d7475f44d7899e11a461c8c5f04a62f2c0fc8c5909ae316c3eb87e30642272c6138baf19b60f241d544d78342008c267807b18c610e41ac8253179607e462c84691872309c8c983c9091a2eba267c8890baa135c26781630add135e23881f918b2203426b45d5834202e41298df28adf42dc5d784710342008c2f780b904a62f2c0fc8c59182654041e58c5d14121e02267c889034202e41298df3099e068412980b900462f2c1d985d50add1e066318433115d15be6248fd30add17560d08253017222246f78df28adf07e462c8c39184e11c40d080230bde02e41298bcb15f201840db84d79512318a238c1a1004617bc05c8253179607e462c8af908e2135c631856f14be058c7c18baf187231247e98c270baa317c4068061036e0ece42983b28bab07e462c84710ade058c61c8c270a463e0c7e98c4914be2ebc1f482531796563462d875d15e61e2c509456f88e2094c5e581f918b22f94117856f18be17544e58cdb0f022ebc1e4846918720eac613478183f2316485b832118721f5c613918318b5175626b8c630342008c1ac8253179607e462c822f08e210b468b838d07860f2406c9019175d15be0d080230172094c444807e89af210c238c42d08e2068405c95011826008c1298bcb03f2316403d8e0f06622ebc1e584c313e627245678be5053a3172238c1a1085a094c0fc847306ca0f5c26b847105de2c745b98d8d0d1e119a26bcc130172318c0d095010bde094c5e581f918b211ec62f88af0796133e52f8bae88f70f5cac687fb14be4cfa0d0c5ef04a62f2c0fc8c590f02318c62e81a117ca23642678c131b16317c29d880b08f612942519457006e17fc3d6856e88f7133c60985ef0f02318c0fc8c5903422f941298bcb1b16)) (q (ReplayFast.packedGroup 6 0x94e653845106ce041cb1041c5862a09da00cc14900322d94af78918833b263420d414b887a217a062cac115863dec53d8a93017749cc196867880f74c2403895b6807f00cc707803f029602ec0e2827f00f5020672e85b520fd01ee03d8bdf053a30b203dc0c30172008c24188e90966383c0628ae117462f840408be704a62f8c303888b00c20a4403d8709008e00c40698be915822b1c5f58f7b128628242d3819d085a3ca404684c2852312cc13086e70562017c75288fd1f6632ac0d181a90522427c171d2310ee21c6c38f86bd162d0a4636585910411094e34788db07c21a3c46d8e0f04c635f413087e70b762fac6668771169e0ea417640819c1e0314061808103f2094c26c8bea84a72e8c05c802309062f8c023803125462fa45618bbf0fa629c2062c0c30172008c24188e91c1e098414e862b00be01ec6c683d706ca1a3c06295e32aa602b4985933f021e088c6fd9367167e2f22062c29d00be36343478fd3018601ec130862b0172120c25982531582031461f425394c202e2062cd8d0d1e030c14e805f00f602e462780311e2e37ac7bd8d131b1a1a3c1b283d701860a7402f807b04c218ac70780b9201203143f38fdd163a036431d85230aca564444d41c5817600cc1308bed053a31f205dc14b006602ec06180b900460984951807e8307060c05c40bb807e052c0198e0f038a09fc06180b9004610bc1ac83770966383c02780bb185230ec8588de713e248a45e68c690626094c17182b08177008c06180b904c202ec315805f00f60a447c3835911d228fc560945b14090a4606180b904c201fc0038eae8177030c05c802304c202ec1b882910b4e01fa148c42f06b2030c05c848311d2383c158807b28e20eac6128bad052231321d5cfaf00621d74560906f17650dc605d80c3017209846118c3700fe169c06180b9056230f4023807a8177030c05c842f06b20ddc241868f11b60f0c1b883e11ece02ec5e343718d1e236c1e18e0f06b20dc41f087b886e31a3c46d83c31c1e030c05c842f090627346f38d7513e248a426281e1255201ec30483e1042337845e241c5807e052c011842f06b200cc707826118d627ac61783c704fe31046c785231396342c66d8c5107561a3cae48bd2829700cc00d8211185a052c0e28bea8297006c0a58c3e838b030c01986ed00f6182454e94fd1016006c130862b042200fc70780b9038a2ec45418afd078e039c1898bcd1bae012c7608c4b19922a446be82631ef6100c3f38f5720d618ec6d587730a2a147c058898e86270f84a7588db18ce011c72a41c581861bb403d860929fa202c00d8a9d176a4a942b98f871d5e2f4201fc033007e006c60c86ed08ae0bc201fc033062600fc7319607006500fe0e28f83080a37a41f4877d161e383c1308ce9189e03143f3803f1fba1d249bb961c838b383c13f8b0f004630fc5878e0f176a2c3c61680c306e201ec304877d161e02e4474852307fe368c7c38beb01ce07121ffc0c306e201ec587860922d22faa189c0231c1e30345d3831301020ac402f8f851d4a30549c68c0f085a2f7407383590b4e3ca45e183891ab60eaa189c313053a3062189ce0f181a013c60c8bdd174e030c05c802311d228247d9827f296e47546078c1501ce4a945e182e30626305a1beca411bd6358c5608ebb0c7214744c1429382f610920cec5250da23aea069cabf14522b047bd86d50c720634355407995ca2c0c3a240339c1e320403c8c450186067403d86090066565c619821d18de323c5888bbb009e0a4c5f88835254a039c31d8a33147228f468a8cdb12860b8c63c80d329e61d74189835706b60d74111823106fa0de4604852904ae0ffc6fe87b3190e151442b8195105e263460f89bd03c6121c19a84c08a530f841dc82a3024611f419184c3183d12f61328ab685c7537c1b788b0852730cc03c8c4517763204061819d00f61824019959718de2c441b283d705265634a6f8c8717ae012c1718223097a594c60f8b7d079633244d38a6d1ac61e2c8ac92c30c761d844d680dd0e9512f61b28c810526537c019877100f209f2171c36519020a4ca6f8bd70066030c03c8c33033a01ec1eb8c4517761824acb8ea31c5a576c92b80d9035a0cf413a8db50c76206c23e8a330a7e355c75c92088527030c0ce807b191e30cc03c8c4518f200cc63783d72b2e18243ae878b14821fd46f78c54833b32040198c6f018601e42e48bd7033a4c640a4802317e20d640138c452b2e087464787710526307cb1683c5085e2b3c97489cb13be27cc66d8407245244ac1568c87101622b2149c03300f217240ce96531c1e2e1a0cec0790066172403c8027033a01e4013836505263f7464087710dfd0a4e061905507ae0d9403c802702921a6caf48c810ee21bfc13983b92ee2028a0cec901190104ee09d81e681a7030c03c821d188a00cc6378c79004e1d7403d8609220101e60198c6f05c631e43ae80c301a6222485b8bbb191e2c4414987fb1f3e2fc498c8c3317ae012c25e8c552dbe067428885170a422b8c03d80790c1e23fc7768f4b14220d6c1ae88550ae220bc35b44bd81a63e7c5eb803318de0b8c2348c1f0ff64c645f88695216e31e430c94f50a2207446a8932914ea273c5678f5718110a4e3fc933d05260db43fe81b10c362bb4a61943128ae484480d82bd0f01) (q (ReplayFast.packedGroup 6 0xc2115d05507ae030c115827d0d3602120dbc143018606dc05c422b86ca028c37f827316ed0846389822d14fd06de22693bf18310676707805707ae0d94476862d028605340ce87d32466519486c8223042206847e9820b134e06dc6288c111ca62eb46d58bc884230f5caa983650dfd06de02b83d70fa60d94476862d0186087405c86d304161c247d38a41122238d42ec419d80ae0f5c316955306ca23b40a1814d0186087405c8027267e4c2c0d08223021e06dc5e98bb7185e306c5848c750796012c1058975134e284c55f813d268e0a2c3538ae501ba0c9412c819c836f18b401381a100ae0f5c4768143029a4cfc12595530186087405c81b717862e9c6068c1715d2399c2ce868f11ba2e2c062879b121e243423e870518322ddc33f8f57052106de31680270342082c02b862d07ae23b40a1814d267e088caa983650186087405c89a7157e1064425890f147e11f40118b7704ae09dc18e8315036e26a45da41b780ae18b41eb933f04461104316805707ae554caee81b68417015c6b18d97046506de02b862d07ae4cfc111802703420d9498594770286030c05c8a1527e236acb1389a70f7e365c9dd414380ae050c0db41bf919a54920dbc1b700ae297c7d2958d0c5a06fc347847b06ca0f5c4318d1f08ce56a2104c0752b2906fe6c68056836f015c6f780970136015c52f8fa50c5a0d941eb93e3025656a20c1c1af0eb102160f7811d02b101763908d4c80af030c05c88ed010a383c02b8f9f00ba068430486d3030606dc6148bb1179a012c07383c9138e56740118a3d1ef625f4559813d2292043c69a8c14836f060c02e81a10da6182402b8f9f1c1e021431681b7156629bc7bd89c9042208bc0df8ba91d122b7c7819653282906fe1179162836f06843698609018602e4791914924f2008c21682f129cd060e02e81a10da6182402b8f9f1112383c04280c301722b845f38bdf17462efc291804b0c6e28e47bd8a17156644c49f392790b46206421685c7145a1a4c21e844700460bc45ee405d80ae3e7c70780850c5a060a02bce0f010a030c05c862d11da06dc11580570292008c02e95170d1e055cb298719041655cc794855904120854226933b2706039c5d34057810a383c06180b90342015c617827f18522034a3e405783421b4c30481b71c1e0214476862d0186087405c82b11af2015c7be84b32ca635145d8902b1caa198c0df42b18da618245f38f7d17d9015e31688ed1af2015c7be8ab317623dec743422b836e383c04280c3017218b4476802716f64f243f381a101ce0e14304959d05623f120dbce0f009e021406180b90c5a23b42e483f703422dec9e486090da6039cace8f7b15663c8c8a4927900463f1421682f0831f01840db4183804e052468d87d721761a3c1e195d70ee221744fe82d716a645d49d48cfa826f1b4c30488ed0c5a030c10e80b9149e2acc560818f146d02162b281a1018602e42b987d30fba021409b8bdf17c62fb40238be8826f030c2b987d3010a1f843ee856503421b4c476862d043a02e40c18023045627ac2b8869b07c635142ce84430dbe2acc5568ab91ef6355c4a18ae50c1218e466380d901d254ac09b81e117920f14b2e4571975a2ea40238bb2845706843698609018602e409680e7142a0f242b883dd1b92043c31c8a33147a37144be85d9027a012c61240858ae61f842b281a10c5a23b40ab96531c1e3ca4115808519fe0db47a240858fba1b4c30486df15663dec0428e87176d021636f8ab912862ad45498ab31ef6110c3f087dd0da623b431680c3043a02e4333836d19ba021404585a71ce20cc495b8485090e226c2658813185a2ed42f981e52ac1169e2d38ba08ccf1b4c30480c30172008c7439229174108ae2b987dd1c1e594c0ab87e10fa615940d080c301722b845ef8bbf17ba2e8c5f68be9231603145f58a3f0ed608aa2b9cd7d0ae5169e0738c191e9e1b7a2b9c38521464a8c2b9459d981a30440238c168ae715940d086d30c1223b431680c3043a02e4794857115c22f7c5df8bdd17c62e8c0258709111633249d6857301ba04dc5198aad1d7628dc2888515101624643d08be90eb646445c041378e12355c4fd8dd900f21aac09b816a8ae71c24304866d1ba218e45f4853f114d15c60d086d30c1223b431680c3043a02e42b88573174e304438481bf9d1206fc51945738da6182436f8ab3155a3dec6f58d5715ca3a1c3698609175a2ea458c921b0bb2331c24289508ae3068406180b90c5a23b41fd95c115ba33fc55f84830a5600c45d645658c5a030c05c8027029200643e9876900464a8c96896af2146159432f827321da37b428884fd218621243338beb15ba0d6455f8a3f174e4cb460845658c5a244c013452b86b2253c1e3802d1a162bd2294cbe318962f246c58c108a3f0f7424882f107760ee422a8bfb127e262413b44d9805a00a431e44c19fc60b1422bccdf08510ffe4fd8304875729049174371a9461cd2189c3710626248a1b8c87910f6521c52e80371f9252c45c592c518061a1a189ca5d1076156c5c592530d0d0ac66b086de837f355c4fd8911121a2c0c35486ab037e17444eb429d82ba5332148cb63170909fe5ef80e71751006601387690031063605a818d02d5063e16f86ab031e202c354859d0aea24444868b03037e21242e88b352ac1) (ReplayFast.packedGroup 6 0x308c61b8fd3108e222c8c8854b1fb23d2c7768309040e2e4a06ec057018630ec0138c39008a1b5c36c80b9187a303c2218af111c20ddc5e38f67078a2aecb9c8c230d4a1a344b580c5158227242a0934c818b2b943538732808b030c05c8057187a009c61c8c0f08862bc4470837711da45245598aad14de37ac53d8d5715ca1a9c062877d0d82308c0528025178e3d9c1e2805b25860112062c0571846015c61d80c3017245245568d57156637ac61e802718720ddc0528f9b1882212ca7f96b7186e30fc01181571e19029606180b90d1e1fd461b408b9fba02940e5407b965e4c8a02ec7750ee603cc90e40579c1e01ec04580c50ee231a402b868f00f6031406e81a10c5a0524011877101162a7c06180b90286113410a875b11da08740ce813680af01ec06280dd034218b40a480230ee2022c54f80c30172050c22682150eb6015c476821d1bd208ac02e8137826e29bc3c38523185e4e0c606413795662b047758c0d15d2306c6088ba717864b2c303818e80bb1dcc3b888cd00ba377c38c893c81bb030c05c814300f603143b8844d011608549f38aad1aae4a2455a8a931566100c7bd86d30c121a7c3ba87730162015c31b80dd18522ec418a8e550a2a4bf415840dd8c121b4c06180b9011601ec0628771042a4f9c5598f7b0c6e050c2268aad1aae4a2455c8943156a2a4c34f80570a460bc47298f8304fd031606180b90286022c476951916f618b401381a104162afc53c86d30c1201ec3ad821d018a2acc7bd84d92b3a08cc047863701ca0374635831518ce305428a80bb0d4e2b9412e40c58c5a009c0d0820b14f2015c1eb86d30c12030c05c814311da546403d88cf0eb6087493c8217085a1de43bb839f1c0e589c6338d1f0ffe3a3a05dc32f1ee5022e316807b0ed2009c0d0808b156649e421680c4811723b43168057028604dc045807b0ed2009c0d0876d0ede030c05c8f7b14f603142169279156a2a4c1eb80ba826f412c0a640bb8da6182426c8b7901762852062c07b0eda1dbc3b488cf00ae46e41eb821b2c4e1efa045c62d00f61da401381a1018602e40a1876b089a0a44944407b8286015c06180b90c5a022c1f495e91f0606dc82580ad004e28540d08fd30da601ec5598ab5155a3dec6f58a7b1526355c26c80bb0bb200c4087847d1c7502ee6288c4d184a2eb442580ba80f718b402b808b07d206dc05680270342030c05c88ed209657a47c18143142a087493c93e7085a0b7c03d824b05ee07d403b8599026e31446268c2515ea2eb442580c50d4e243c23e814b04a6008a09bc42d0c5a015c04583e9036e02b401381a1018602e438481371ef6058493341b780ae022c0a1862d05c60c540db8c68862b015c7c18c4b0c0e57a40a18c6b18522bf4259837711da18b4061821d017206843318da5008e319c6d18315149e2acc56083050d5249e401883fd12cd0c560d08c4b0c0e3decace80d91fba5712171c05701163e0caf483e9028623b431680c3043a02e417181a11fa61b4c18a8ab31ef61364a3d8523185e30943848050862b1b4c93c93e7085a20345db8c2f18a2148c75f87090c6e1d741be8a33212e2492178c6d30c5a3f4c17893e7101a30bc62885231dfa4a22178cab3155a3dec6ab947b25123dba171c08b0286015c06180b90c5a06dc226819c836f009c6d181491bd257a41f481b700f60bdc0fa8743083a3484b1041b788c651d4232960d0b123d7446982e31356025cabe8350833b18b402b80271b46101458595e907d2050c4768215107a06745378e95044601eca3a8a630b0217ecb7d407b874a0e7403d836a833b18b402b80271b4657a447680c3043a02e4560935727f1022e0a1805711da18b4061821d017206740db868f1c1e022c0d080270292377c38c862125fa008c33f8d4d12021564226836b04560bc4559958f085a049c3df949706790bc610a80570c5a29bc74a822307ae495a115c215182a4e0c635408b80ae050c0db8e0f0d1e0674476862d0186087405c86090da608ac5598ab5155a2ae47bd84031526355c4a1827f185230546358bb10c6e5674047851501ba039415892fd18ce1ffc3538ae52396022ca9f42b198d6305461486d30c1213645e695910796012c6d58ed303fa19e44178f730116267442990e084ff1b4c304814311da18b4061821d04fe30347be8c1a84ff050c02b80c301721824369823325fa136413f8ba9185e2f14406833107963b0451a8b2b10a6214478f85250bee28ac51687330d26121c9ee427f8da63b0a119c8ed19b25462115c6d300ae050c0db8e0f033a23b431680c3043a49e410b976f085a3cb427893e5171506de0ce814300ae030c05c862d07ae06dc6288c111896309413f880d0a4606847e993e70da62acc5378f7b22b244f431e41b7833a050c476862d0186087405c86070466383c6358bb7185e306c4458523036e0684053947b0e1228cc66b8924836f067402b862d004e05242e48023045608540db423380ae0f5c1b2819d0c5a08cc23e83bb021e0ac40d080270292172413f822b18310ac606180b90bb2082c5204233833a030c05c8233182a09fc0d080310523082c55f427f833a050c02b80c3017218b401381490b92008c1158215089a4e0a119c0c301720674316880d045a06840a485c9033a18b40138057004608ac0db422d91aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x50c81143f7a33e44ba1f9d3030a661e9c121839b16d90ede3449390874b1edc3b28b9285771a5c1ea82ba834306846304391a51a2e4a1c3c05910b10e16161876b13510df61ed836d17b10dce03a80730d2e50343a885ad27224c1c0844285863e07742f6803684a30d3412840a185860af405080370b064dec142435189264b6a19dc8170d250cde75492531d710cd66bf931517f6329a18ac365012a1bd409b85190e9e0c542688131065f04246d3822a862b0d9404a834d09c20e74324823b082a04244f642f783ee1a5c1468f1128ea24cc82a42f1a0aa3bea175d2cb0e662552174c6970c3221b2066caa11e4e033448f887b29290b7644d889505ba168c34942e393760cd216fc4db09ba0e92164c7650f3d0ac61b9911885232e2c343428f90d241ea13fc41f059109761db937484a7201c401833b0bce4dc2119c07f177d08ae0848b50843b0224247421b8eba37f429e8b92842f29c44fa420b86ba044406d905083f30d9466641cb9a46185a0dcc6db0d2506de26181b90995067e3b485a510ba1f320cec8131eb5063e36c86d729fe212c5608abf158629ec6cb89dd14522a4c795927325021a3449889b1143a1d2c357836123b215ec47785c5112505360fb83d508a2124427140c7818e00fa0a1c4c7171504de1e886010bfe19245ff40a7869a5d3a022c37711da030c05c80450d2a031c09b8fc51f2201fc01180a7061e306209bc0c30172031c60b8ae9008a1a5444487951f3e305446d90b9178630341e1804b026e050c60c869511b60f0c117875d1c1e1e5406180b911c20ddc53b819d0342008c4b78359164e269c53c89c505162d1cb918d29140609643d793f68287012c3ae8ae90c32186c0848c1103421c242a582b7201223fc5938c19148a29ac01182c519ce15ba09bcf9f181a2f0c34a90b90096236c1e18795182a1d7444480c3017211f409b86050c32186c0848c1103421c2415b8f4b164e212460c9083004504de09b8f9f181a2f0c34a90b90096236c1e18795182a08bc3ae8889018602e41bb821510320674011896f0912122c4d38a79051e2d1c19b41379f3e2f0c34a88db07861e5460a83771dbe29d44e78b270046067460c40c7818e2c0409b8143018602e4022869506ee052c0d0814d0046455c4b78abf0062313414a8f9f11b63acc1e18161939224b20a6c045026e050c0a581a1018e2c046338443018602e434a88e111da0fec1b69061029a00941f08c75052a20346518a9912822acc556821f0c1e37ac4ff8d5713f611f42428b43121a0eec0588851021e247403c866f09e620ba0a6c045026e050c0a580c718ce030c05c88e106ee23b45e785dd0a7631d4405819d119a0fca063c143026e011434a80c301720ddc476814d018e235c46d83c3029605840c7802306da41840ce88cd02120fcc162901b113e22ac1c386f9033e1d520cec36d20c2052c70786951eae127437a86f9281a4ca480d82bd0caa47ec2158429094a0baca2b850c831f0684241896f06b22afc8e180310cc62f2457a822f13a9058606380451c1e1a5406180b9026e0ddc30c94f503a24ca494f8f571d36008c382896f1961031e0a180c30172053403f8023026e01141bb88ed018e233430d810907e60b14ab2925b1d91031e0228143018602e40a6807f00460db483088ed026e0a544a0869506ee483c7ab80c7031e1c140b095190296194c2a581a1271211f45918914831f030c0228695026e02e40a6807f0046050c14a836d20c2483c7ab80c711da25044cf95190fce06842d5854b214605845bd8a150c9e144480492352415031e05c88ed128206042d580c682c31b3ca0686e3229232d47c48aac818f23840ae8181018e0684174860f0d9e265c8a4414d808a1a5401280c30172050c09b88ed2a320a544a0854b07c223740a581a10b56183c0a6836d02c200c4a7f847d18d63d8c1dc875d0ba905860d08157958237ac3fa414d91c2008c2ed896f157d052e3718ae32866186c3fe9670828704dc06180b9008a1a54476821520922ab46ab8143004a2a7c06180b91e0e0a542d5414398e6030c05c8137042a41245598a6f18d23b7c5e84137808a1a547c880450f2a110c06180b911c20ddc476813700fe008c05381f9061e11340a1814b160a2f441e283310176449c409814d157e2b0c5638d9714522a4c4a1969111360e4491586d9090e121435286a12ac226144ca870d0b8a079c56089c914f649cc30b86af285205aa0a6cae50d4e4a248e5890d2ac2313c382818909f1052e02280c301721e5403f802311da0ddc053830f18f9050e06180b90f2a113403f8023014e07e422188e10d9e50348a48a6508260b3c5598ab5155a2ae424287050e12100c5498d571286031463e8bd108860f146db83311d82132c627881321f61a340f28bb4826f01143ca80c301720ddc4768c75179e037401180a7061e31ca06ec96920ad029e34a86e315c6186c57b931f26a60602022c057004e30f402280dd00ae4a8c61c81430fba029c70781368287015c5e38c39018602e460788e121462eac09b8d7d186e3f4c4238c23111646443fa854b009629145128ac5142e3cf449b413780ae030c05c8377111257fc61f8c2306da011c66e8263186d037606180b900ae30f40138c0f11c223b461d86c101ba21145d582790eba030c05c80250d1e) (ReplayFast.packedGroup 6 0xa5434a80c301720074707951708e23502131c27104c6306a138c695078623743f38295003a008c06180b904e209dc710414b807e007401188e5018602e435c8851029606846fd860f006226dc560835f0ec22812138c695078623743f38295018602e400e802304e208cc13bd0b7126909c600e8023007e10cc06180b909060a5447283cb066242dc5d88bad101a3c5410f86b90e12052c0d0426393d60f2c5e94253807e23b40618045279107460e882951c1e1dac12986192ded094e00e8023018602e401f807f2d5e2efc5ef8bdd04e22fb402583310906130c4f989ef0806355c7698a3f04ae212479c918a83a30074011803f11ca030c05c868f247e1e5468680451b26052c3c991051b1a06840e8929f17462fa4bc48be72d5e2efc5708bdf17ba3a6cb9c84830e0a24449d68f69158e1b5c4a18e9712e1093e4df92aa836316fc4f6410b900232642c38ce100ed017e2d78656803b0074085805f0dc61ff202fc10b00be0db400e824f07ba0f8c1eb886b049e0f5c08583e3003a06c4251803704a647eca1942538dc63b42127c01d02160db414d410b8186042c01f41498ef20ac2099c61906da41849078126821723b405c81a1003a0db434a8469021604cc2d9923f029230541558bcd18d6093c1eb8731052a312c6eb88490d72379434c90032aca32f422b424f98d616cc60a8c69055600741b68ccd0c32093a0a4c01d0d2a1f4c6a085b3168a18d2099c01d08d21a54476804502663e440a4830f17d5052600e86951f223e6c23481a101720db41eb8d410f2205243158263281a3ac41219305073a14cc1f992f51016094c50a8c7d1bae3062131c36d00ea2dc2129c01d16d6313a0a4c01d06da178434c900304a63862099c01d08d2011408587fb17cd042e3be801d11da068405c88e702160524099826304ee48fc7078bd3126a2fb429d82ab803a202c6f2821484ef23b408581490266098c05c877d003a11a40d088e7018e09dc5f48bbf15362f8cbc48abb0e12383c5ef8ba314fa152c7b48a45111609f650b841a84ef1fec00e42638efa007423486950b66009406393c91e1e31f4a0682768267052405c810b0efa0074234869511da0684473836d1112001440682630b66031c7cb93c91e1e503413b8f87254e355c099427786da4184115823b0979098e05c88890292042c3be801d08d21a544768263018e4f243f38d4084c720343be801d08d21a540d088e706da093c49a84971fce0404216845904462a54a06943c849f222447681a111ce00741b68529049e1ae46f28ccd2aca042492d84c0849f4a2455f8ac31b2e2a4c8248fec82931df400e86191eae052423486950ff648fc70794f503a24ca20a4c2950039042e3be801d08d21a5447680b911b636341e183e117ba2f0c022822f247e306c40695af085a042c0848c191bca3f8c74c956519bd042e1b68ccd1831007627c803300ae042c127801d04ee2f8200ec24f003a05242a082630a4613c41b683d728ee13649f886752b5109de01984b30089093e00e80c3017213e4019810b096605242a082630a46015c4238fd309e22f1c0d088e306da33343b8824f2b1a217435987d717c24ee43e3824d069e433c8f48c3b27fa2004405853a849f00cc47180571882093c5d580b9186e2f1c611827704fa29c45228ac308d61992127c7d304fa09da00ec0c3017213e4019810b02921504131852300ae30dc4238fd309e22f1c0d088e306da0f8c1278ccd0ee24354620833104ee428c3e98c3b003a2034216888111e610445288ab284ef015c5e38be11b1630ec3e98f76849f0f8c06184f90066042c0a4854104c6148c02b8c3709e22f1c0d088e306da4c2c087811d2e321ddc469850b0a0209dca2b86b31e02200461d824f1016208429d92ff17c109de0198057187a02e44718a4d1881042e0a4854109f200cc02b84f106da303c28f81490a82098c29184f90066015c60783dd1b9209dcb8c836d0eee234c283850b1f5a124419a84f1217652e482a90c31002559408591b484ef13e40198057181e0f746e48123092205242a082630a4613c41b6806b131210ac13b8ccd217603440a093f1039a139a131c54109f200cc02b84f102920db41558c0f07ba12446b4833504c63d5c666850c8557030c2a084f90066015c1b684b30d1e154c2b283d71c1e15bc360876b055515be27c803309661a3c2a9836d00ae15042b28e0f188213c45e383d7066205240d088e3199a1dc420a923325ae30ec7638bf88acb12cc5f080c719f2098c666455380ae346c6c6804517c1150627c803300ae30fa291ce772421146628387c301a20f02286d20f0eee2de2278c4f109f323b401f44f19f3e4a8c01980571faa1ad41f080c30d821f6c82c90a3009d115e22b842289bb008c60344d986ca0ef45cd930a89a3420c1b389a9103a0fcc40080a112ad0ec63bc8ebc829f04840a78b8b1f925364754414f82420db487c86870ab2536487283c11f92053c1d8817b22d5127692b8f62891f0d9c1ea84a701fa2b445fd83ba89131db4394447b86ba1e7a231c77104da380c324915315b603ec09494b929a11136248836d1fc62e2c66644418f661edc3b18552883b0f441b283b888332e2c1628ff6882b0d943b88e27171609cc1628e031545104e2f9884d11250ff6124876919fa2e0c2de94668287)) (q (ReplayFast.packedGroup 6 0x30c2129c01918a5093e00c869c846f0064621423380322fba115c0191771089600c87ea842f006463b421380321f920e8c01918d9072e00c87ec838300643f4419d825238920cac6a90d5a07049e0418f821202441158bdb0ca901ee03d87c682c71d7c498412f8eda14043d34045803201140d088e3191503761b680210956188c4a290f30a021e9c1248ed5268a0e545aa40c386ea0a4a05cc80301422002056c38517f90296a4a8fe880af095c0a4404582fa00fc4708302807f00646454033a03622ca013c2c30946588a011c865095d007663f8019803200740b18023003a0064af48f83008a00cc00e8365004600fc02b80191f0630dc06180b92bd237a420283e9033a009c61e84d9034202946f58ac12b521f74a7f8c40806700741b280192bd23e0c1f48b9b08cd008e01f805711da006400e840501861f6c8258fdb0d81007600e803f01ba015c0618023003202b46d195fe804702b400c92d101ba09840198057003202b43eb8321175606740978bc700962f841e4801d0046000c4d38c3b1ece0a2c12b89fd187d04be00c904b032902b60568027025e1e54056802703961b8c0c741cb815a1a54013418f815a009c30d801d0ca659c4327412f825e02b40138341216e1a5453b412f815a009c1a08cf72aa102b60e8818f015a037461e40ad8d1e00640c780dd025e1234056412f807e23b40618019003a22248d5812e815b063c5d5801d004600fc5f08003134e10e41ac80190342067425980ad18823e6c4488a8d18762f1c3198f6700960f244e2828b1f1a280c12c91c70396093a0e8c18f003207442348be083a3063c00c81d108d230f20e8c1a1018602e40c781d1003a008c01f800314821fd40ce41d1803211a461b419d81ba308c0c7c057007d04be01980570d8103762348018818f212c94240ad803a008c47588e9034205f4181409d86e20c4a045c003196101760be81a0808b0f5c68980ad01150096467805c803300fc02b80c3017200740118045181e120c00c809d17c20fb4a75803f00ae030c05c8027187a0684012868f186e052c6114025807e015c47680c3004a282c360409d803200fc02b8045181e031c04e89a11755027601f801d0046030c05c83f513e21f6c2198483025a0f1c2618323009e3ad200cc01d0046030c05c803f00ae01146078bc700322f8406383f513e248a4620809d21aa2eaa04ec03f00ae011400e8023181e2f1c00c8be1018602e41fa89f124523104611848308660f142618325098a2afc5208359018e2bc4472888d1a3a30dc6ea89d512f61d0411280db025e1d9c3cf4019808a00fc02b8bc7003a008c6078433018602e42418af111ca0ddc6118e0f17560f2c025809d188222bc19891031b8e30ec26189f313e227d42018d9715263b4c6d9819d03fa30fc11b80191336068436c86a2813b011401f809d0d1e154a04ec045007e015c5e38c0f013a0f2c7078baa813b00fc02b8045178e00740118c0f0866030c05c848311ca383c5d5809d2b1a31044578331184630ec26187d3042d0276022803f00ae303c70783d7186e030c00e80230172120c01384d90342043c6fd40458ff61a5406e88db0786235c01f923f008a343406180b9003a008cb578be917ba120c0c78eeb043e2acc5f587051bd6074404e8a7c831f007401180c3017200fc06e923f008a2f742418be917be1e54686869511b60f0c46b880b042a3cdc0e881a117c6052e2a58dd281bb1a5406e8f9101ba052c0c78695007e23b406192fd14160a54a12414b81ba1a5400e814b1416270400e8023007e23b406180b90d2a03740a58a0b25fa3f140d0848300622afc6cb8ac11bd623b4a8c8dd30fea555c3348c66829703740a5818f9302094a0a5c43501bb1a5406180b9003a008c0a5826301ba01fc138951704662fac3b5818f0c3643443718caf263e234c10980c8831f0cc457080c30172196c00e8023007e10cc24188e503422a6c3848031158e250c26183c32466462c0c78be884e3037400e8023018602e4131848302961a5413b82711a821f4c5b395571ba6068213bc65b0d2a350406180b90fa62d9c50a427187de030c05c801d004600fc21984830d2a23941988d410fa62d9c0d087090c1e00c4563894309860f2c56c8bb31096063e0c796b681bb09c4131814b003a030c05c951701ba1a545e48bbf0c3209dc06340dd803a008c01f8263018602e40a580dd17c6383c79481d117d509c600e8023007e098c21980c30172120c0a5869507de09c46a08bc918a22eb43e9833107963134261884b21a5098e60d829b04c6068214dc14b0d2a030c05c801d0046186c8688b6700fe2f749bc873b22163062131cc0d02961a5406180b904c6304430c8695007e09c45ee804504ef1f4c3b48b5b247509c630c869506ca35041eb879111a5098e3be801d00463884023910d1a81052e06180b9007e0074011829504c609c413b8c1115d230345e18c151b22203471083b3216e2e9c025829b07ae052c1b28fdd08fa2c746da80d9021e286a0a5c01d004600fc47280c30172183c03087091ba637ec2a18111022626dc3a2814b112e0d7c9db429b8d2a00744e081a084ef09c41318295003a008c01f88e5018602e4241843304ee068414d8bc9115e312a14dc43309061c2401893af158e20344a182b884ef007434a89c084e3) (ReplayFast.packedGroup 6 0x114c15e8f808f731dac0fb87a906a21ee4229976a8f7307dc35687ad0ae2511c3b380768f5b5a1498380370ade16fc1f647a98b1e17f4983872a8843214c210470b8ee221c438547938f2620023cac8010d661e4e2b880768f231b4c34d478b94da358c3c0d60f22b117ce2f988511e3230023b7c75d109643223b3c1791d3206cc2b780f10e9315cc0d0460382e617822dcc5b90c050b36384860f0a960b3239ac58107d91cc63b48e2a8e5f01dc0bc85e08e571ab42b787298b1e1c7e2d983ec8e3b114c22a93908e371a445ad47198ae20fb2385c58f10011c0e3b4950b1dce483489284888dff46647fa8a848de7153c3a546ef8ed210fc3ea95bd0f41105e2d386790342234c48185bf082d1bb63cf8a2e87ff1b540b283ff0c6d19e62d386788dd70f2c1e482632c3a08ca148cfc905211ba6115804b23111b9e8b6978b07751b9681186891c7a16ec98f867f27d614e42ff87508dc71c843448e3d0c9e4c7c70486d1a41a38fa366cd2f04b1055e12c82530d96055c94446cb83021782364c7250ce61d42363c86915d64ee401b85ff2bbe22da25bc7d10ed221a457592bf277256f42ab84b68d8b00dc43492008d87066437046c18e123bc235ec3d520d11aee03a80710bf51ade01087730ab22e2c28745078d0a141c29c46b58ed21f4458d46ad8b3a16ac03b4343809e0d0c44346a384da2b6a2f3c5ff0bce5c1c9d8431d868a0c7445c469f8fa2301218cc345063222e234ed5ef16651a6e2ff85b30ea91a660bf85bf084a23442f046958fbe0d340f88df52271141628292268d1f1c142f045b1814e1f7c1a68d99009e221c18e82a488570c5c2f085b12939107e1ba80370d7e107c21545c5954e171458d46798ade0fb233ac26d251519b63ef88bd110e22d418f8319084e108c0bc88cf1cda0ed2333c76f1f4519963b685310f41198e36786368cbf06040d0420f841e08f414582e48857060421546458aca3b9231ac48903010ffe1ff8a328c6711747f08dcd020e0e7c1d183d31d8d18ae1b692e7094609d414583b88c4717142c480368bc70f24115451987da58f40d0411984660f0c149811904ed0b2e165822085cb15b406883bc804b1dd43b9836507aa5c64a3c802485830074405823306ca1dc4437880305ca4ee425692010582146466642e590161dc443788030c3e0d94a839495014a00dc66a85e31dde50148cf87cf05ca0eb41ce46218e6626b2033c6d30c12365c51480668c3b1824770927882ab0fc427481ad02a90a3e6f8828e804b1da401245a38eea09cc5e0453d912a168c44d431ba6860c6c39b40098f6a14f45c9800912a1050e92581428c37380473c94fe8a4f08f48d443398586123206ec76b01b90cce199833882171ddc08544d18ed613420cac8c90329067e3e8819e85e7156417943af918e149a170c49105c107260f181c881730ec405c425d875e09720f5c3d503d5033625380cc88e31c8423845fd80e226622fdc69f0e05061634f81848bdb1a7c73b45978d3e165a2c9c69f0b25068636581a08bc31b1c0d045ddacea06820c0c181034105de0bb81a08b17162c0d045db8dd606822eac6ef0341172635d81a082e705cc0d0417982f206820bfc17f0341171e36181a08b0b16140d045c58e5e06822dfc71f034116ce38d81a08b5b1c640d045ab8dd206822d3c6e70341167637281a08b231b8c0d0458f8b1e06822c4c72b034116062c081a08ae716440d045718b1206822b7d2310341159631081a08aa7186c0d0454191da0114651452b91da011447a452991da011473f410b8c3a042a10cc00d0431148e3b4865e832b230c0ca419f903a067a16ec42f0a5501e64738078805700ac16e451f80422e42179c77705e5146e3048cc88a274b8428d42e187b60b82286c8e322cd034e30480d2818b239c062431587ca0c52285c36d16a9072638581c8891f18347aa43b58fbe41320bec17d091d09761da825c85530c7c5ba402980521eb20eec0fb055105be07d816e80df0f540374001800226da0e7c1dd039d14264738ae489f31dd4a9744f191ce296a016c02d12fd135e01589588983492ca5f436f89324f0a0cec36f03390df6324837c819b4bbc06642f787ce0bda25ec77709ad12ae3b994d0892f191428942ed8ee20bb2246c36d154511c630c8bf688d70f442fe44698ed21cc2233c3d327dd115e263918e886b1dc470144118c3a56ca202c7d5292509ae3b8826a87f31dc4533428587be0a12050c2c501410be641482f887eb1dbc70c43f38ed22e0a1f7c4fd2a6d0f864348118850b04842638b8b0509071ea1581c707c10fb636281a087d31b240d0428584da51e41df88cf01f61564a6882850d0d0c5e36681a0837b04842638b8b20462d5c9258269037a0f8418b831f119e03ec282880882331f6413682392a1e370428488cf02310f8e81c868687c304841ef83bc87af233c3ba82750ee60f5a1eec8e912210f5e09383c0803300643d440178032005a060c01901810e5600c96e686e30064842435580323bca1a0c01926d50cd600c871c864b00648834321803244fa189c01906a90c3e00c933485730064abb42b180324852155c0192bcd0a6e00c944a853300649ae429580320a62149c0192529021e00c8086851700641fc427780322f52138c0191619098e00c8c1c84c3006464242598032))) (q (q (ReplayFast.packedGroup 6 0x1174131804d0af1190613183c3078e51e47e587010455080e26e8263046610bc1ac82531a1608ac13683df28f21c041dc404d89ba08cc1ac85a7017a181c13888ed101632ac50687610ebe01348ac87e314d603846ab882f121e1904210404d8c0e02f426e823306b228343af8761085e08c4026878b07062afc31d890f0c82472c51984211a5226cc101404d8312137411983590c0e09c4685822b03e61b442fa8cf501b203840d9882f02ba251c15c804d1cae277a368c0290dc245ba337c5a725d516f65a0856e88bb181c138845d0466140c47380310e12374c56080d30a8629bc7bd8deb13fe18ec32891c90b6f1d2c4f245038ee2169c2db866f0b7e16cca0c85bd006e11840bc82c31a6220242b9837488bb181c1b3845d0da200c45608a6f1ef63aec31d86cf01b2240c28183a28da311741b385a70b6e50042df85b302f229ca365c5a70a9a15c4b99441588ba105224ec36507a6092424e468f925e16b42b2854d0bc215c433ec17900ed19e643988710dce00dc5c4828b02523a2a319c36d08ba18cc07e94008cdf21cc438866f0ceb16fc01b45b78b4e1dc433794190b6d19be4398871006e05fc1f485710fe2511205ec8e90179194630491208c831c4c7df91c30179186ea568df703b2028a2deccab0f2516de2d385b70ae215cca218077095e05e474c45b79a0219e22dac76b104a1ea42d385790f5a15c4a2145798b4e240a2b1c7690faa4664542831f0ce913ce92a8a8504e613cc7e4454d8b5a169c28cc56507d9140e405822322b113ce1dc8121051512be2b786ca88ff1dac43788030c3e206c8a287d526d22ac424480fb0f7911ee1b6943e886f057434743c586b611ea173c6191ead059e475816724e90b962a68579130d0b2e23f917a855f0d6430b8931136a10dc350429f84660f0c1e28299268909be4078ea0841f057449f400b801613cc48e41c782ba334a0d4c7770b0e20020a2c571034203363e9817f28ad01f641d86f700fa20dc95880cd2b7223f42578aa10ffa3ecc03b8841035a06a40a28109004223444668fb3200a1a5c320820f0f4a41f414d82ca828b195c2988797247501f603e95bf003901f603e829f0dee1a2430c864f192a13f407d85bb0ac600dc95c80f504de051425190f9038e20ec155429f80fa4ae437b86890c32193c2dd883b27d60a7c98f85b501f61d4466e924b0e420abc29c86d0855f1da413a86ff05160ef41dc867d0fc90a7e41d807d25721a2430c85bb27d60a7c42286f70c9e03642da87510e0a098c18182330456137447383c706b210bc2418dcb07110a7e95c91fb0dee1a2430c864f0b760db47ab85b50a064ca43a8807324964d0415785b709462624784877a80fb20ec316827104c60c0c130823304a601f446688d10aa604244738709053e13741ac842f0906470c86e8ac1157e09dc4e489dd04ca0ae42038169055a0884111823d03a23ebc7a1838d12520f1c4b28f2e853f5104063c55304a6098412c81d1018e0a7c10b854b0c350a7e2a98109053e2b046f5870911a218145a2827303960f7c8219479094a043c337853f081a007214fc70911ce4a245a186b8818f042401082530aa623441308259008e085c5a2827303960b9414f91a9003901f641d830304c61bdc03e82e709ba120c129823304c209640638709008e374c86e82170a7e10fc13b40c789ba120c119842f11d2094c13082590a322b0455f8ac713ba250c15c922902ba09dc0d085e1228a1c1421f80c7042d146624188e904c228fc48886b910961c1441291f9042e0e7c377870285cf098c26e8483107608cc21788e906b2094c37b82e70d2e391432780ff24de14640188faf157e1d6c00e89dd19562d22173c1d11076098c26e8483046610bc474835904a6098412c822b078e0b9c3078dd300623ebc4ae8e7300c2150c5638761002e250c8bd42e78b7a0b9a03ed4410dee01f434b86510c9d01f612982610606096403e8047042e1cb6b1c801c80fb1bdc4238f3312063f1c03e4701823a028a2dec6f70e0216f465588fc8b7b06b40d1865724de0682214c4a503bd0b9e37b883b0e5901f61b6807d00ea16f432b91fb2682488203ec36d00ee0b9c214848d00fa47eca0781850e3d1ff630c86890e461ff2429d26f2652201a427c5ad0aa649c41f646b78aa606b40d186b70cad211e2a986f7288633bc6a49269034121162a986f7257216b48fd85e08fdb0f4c3f6408d898613140f1808c907b3bbc5a646b7834244a42f045978d6e15642cb85e51d3516d62da903e8e3f162c38f483b9dea007241ac32f00ed206e30f886f00f51ffe83087bb07451ff69ca86808ff71864a88431186ca08ec18847f9890637ea3f6c36511a604fe30c8109027e15b6132856c8b0b1614048431184ca04c41de82a303b20c4425847eb83ee1a5c14644f7892207dc460869709ee0a341a5887f2dfd1fa63ae884d1aa51f9e139856c811b079404647e59fea58223f0c563150e2e221cfc58f07d9060e03b8e6b073e093c0c141ff8b3a1ab4a3a834b104607fc27447dd8ae2201a39cc2490e722e323edc0b9194d1f5e228870b00260d4401b817f12ad1f4e0bc87cf20f206023e7c5730eee20023bac7751e81172615e95fd06a21724aaa47cd8b1e0d423e1d5b50a691efe161887710051c6e348924b17161c6c5554347868e) (ReplayFast.packedGroup 6 0xf8413b442f87da15cc257425590ba1dc489196390d662e2c12a827302910ffe22a83fe822b001c217827104c600fc0e88233046e08ac18182530886253c1e380e709ba0454405801d22462174b1c827707623b742b789cd1aea499a08ac04501ce0f1c221904923ba2acc1ad835d1ef627247448db9022a1b74016442f83a208cc11b822b04a6039c30383e104ee0f24566825887c30d341ec841507c101160228007800e2c3c00e441786a200dc0f884e285532afc154441583e2126c27343ff86a21392041c3d9050a020a1cfc6490dcd0cf63b585c90b1e17f219bc31b10c64d0a0cec64917b101f65c5807d033a4cba195c10f214d0a463e28290864b159431182ee863f18647f942f38ae60c5a177c39f0bc205fc01b42ed8aca15cc179850e85ab225c3c342c98c76279407089288553239c2598709015600c4581847d13ae454c03f41fd8b5e164a003c181000d06f66b180ef198e20ca0cbd0f70592291a0c0caa1003904be3bf878881975e54124812f019504161e98249020a4d0caed414790ba41ea077c6091ac628a431c818d060902f62d1856e80fb1dc45c582731d521f2433d8df70395001e03e800704c60c0c11b801d103e051c73281d1046607f410b875d0302137405e8359085e065c0de86091c6e232c13b89cf01dd06f62d3854d0b5a15944828b630bc2569434341979cca08cc26e82170eba094c3038b971482065c0de429586da1f820a3c81f028d09be195869284130704104425f821e13c20a3c8fd028e169a103c5bf0e7d065e3608258828f399440f92ef0ed634ac47e81471f66065c49741fd903e21743b88803028f3b5c0a38a08832f0bbc7268807032e164a0dec5a71dad06a60bf85bf0bc106069778006829f098c1e3829303790436473870d0b9a1aa2069c5650b5a19fa059c77703b90236103825e80230d6c5c9400780fa0074131830304c208dc0038011042e212c046825301663fbc26e8225147e2b044e480d304660d6421780ef9cfa06a2069c01104c20c0c10b884b04c602cc26e8a3f15823dec003807d003a3fbc112808d04a61dac41282370d96092430491f50a2257bc40082a901a6198c8fc40d3904a1dac2369413098e1272059ca9d000d023613082171096096441282370c0e011c2a585b50af202f47f784dd085a01847858225090628fc38982791f7a2b0455f8a7b13ba587c3db840706022e4a008c01d000e01f454e801080370db427940119fde1f5400882aa800f01f411b8261060609641318271003a0c940e88007003611f42438483090a13741b69017125e1a3c31988e7046602cc10b884b011a212c30488e701a61dbc832870d0daa1882069c75d06b60d744c68d3b14f229b46b180d2811b1d747bf8a530a9215141ad835d002d006e00381d100fa08dc1928261060609641318271003a03bc10b884b003608cc0a785a70aca16b42f0815d1f861374086808c829f1d7442588e70c12243c5608ac3158e29bc7bd8a7b140a2a4c4a18d1116fe0d741c0822f05aa18f2046c5a70aca153434785ad0bc20e7c2b9845f057a05fc01b818106ea108c18f96548037074407782170eba0984181884b000e01f411b832504b2098c138801d003602f426e890f15822b1c5378a7b12864e3c688826f16fe38043f4880b1022088c0fe82570a8a1b2c3048a0506c24d0caed879f04560f0c350843101190436425880b105a4e3c3478a6b11ce35ea077c00703a201f411b83250606098c00e80ef017a1374086823306b210bc14a814f05550a5621783590b4e15942d685e102ba57444ef89c9159e39f40dec277035306f4115414f846618240de822b01ce0f1c67a410d800e01f411b832504c20964131801d021a07e45c58273268608ac0a7842d1ab211bc37d833d16ba072c13b8ea706621bac025853f13ee130a0a7cb8b120624bc37e823f1dd1043600e80070ee220b4655882b125e11bc0fc83651716043413981cb086a1f2c3e485b90cee19cc17681ed0ea104363b888d31716099c11d843504420e8c97f85b90fe6513c0d386c9052903be00e8007082a02ce3b8807d06da0134059867900260ec405c924b171610940a7944308c204340d480ee809b128c54388710ab60cdc21a400783a201f411b832504c20c0c12c826304e200741298607000e11f42438483090a13741b69017125e18cc119804d042e212c3ae8f210fde29e4484820394da358c52380d38b9e3442026c6070ee2140c473870900c21ccc05980d3251221244009145009a01ea069cac101a629bc7bd865113c902ce3b8836d195632fc7f18425084605c40ba87f3058600dc2ab87c7009b0a5482181ca800f01f411b825904a6181c0e8832504c20c0c13888ed000e085c42590131e424e9c53c8811101e358c75d86c30c75001e03e823704b2094c30381d1064a0984181826304e2007422e80bd09ba001c01887f90e12374c56083ff0a8629bc7bd863b0ca202cc026823313fe16da026c253046e00c45608f7b1d761b3c975400780fa007412c830304c208dc19281d104a6117426e87710cde08cc1558007009a080c20b86408407013403e8259060608dc129845d0ee2080c20bc8d101f648442b98416809b013403e8259060608dc129845d0466169c65581a30da2190410146d191a21d2407d404d80fa0964181823704a6)) (q (ReplayFast.packedGroup 6 0x1148ed460d808a493a305c04513fd01860228060860b01141824605808a3282301c045232117e60228f688bbb01146ea45db800e2cea2e7c045140117360228a228b73011450245b7808a232a2dac0451405169e0228fce8b1301147be4579808a3bb22a6c04514311516022890c8a8701144874539808a1aaa292c0450d51144e02286ae881301142044503808a244201fc007007d13ce0038c8e88f3001c23c440f808a103a205c0450815101e022840688e7001c2394477800e11da263c04511e10e9e02288f2828b18640a280cd06a21624263433b90320cea177c591084a0bbc2b9857105860e9a212c5530b220fb2013c19b0d1218642dd94570762066c34486190b7613041f18027038106862a980cd028a1f340d040d38b221a2406985ad0ea61d3c87381f50bfe382429c8b8f0cb105160a280cd288e555421282bd06ea01dc2b985d5034105162ed88210289131e2c783168973011455743a786ea0e9a230d457004d117645c88bf0c020b0ca2384b883371a2480d86f903ea11540cd875287071a241b6836f07050ba6011834d07b20ba422494f916c6088c552917f1a1d11263448e9b2496292c9e740d38d12034a1f1d457116622d42ff8052875f09b49a283df0a150bf617e80a4870f45148c641d38e1619248a986a30da209540e9932e8707492c74d43818172160cb7f434f8e16191a135c68904d508e63ec8aeb04721dd43b991450cbd0c364018b53116a0c341a7437f83661d0c2f042d790ba0952135c7d916b6217416b826b0eea52a492581250d0102ae0228dc51aae183c38492891bb202ac581838686f71f64405821510ba4c42061c0c3006d066eb95924a833306640cd838e86f316fc30143418bfe0b260fa83fe850303d432c41b987b607dc34b951f0d36021401b4053868a00da014c5dd03bd008e003802303a200a41878261000e011401f823700ba1b4c10b875d101a08cc32188f1156629bc7bd8dcf1296001c01f805d24ce08da014c029037200ec02941b9800e01140e8803f0046098440682370466098c1898541066a2acc54a8a6f1ef60e0c81b878680a7001c18181d1007e008c130880d046e08cc0298ab314de3dec0dc88c5066a1e1a0dcc23703a2096419a878080a7001c01f880d27ce014a014c1d10046098411b8029029f001c022803f00ba1b4c04e8259279a094a014c0070606074401f802304c2203411b823304e2053c4f88a8f157e00a413183130a8256bc5598229046229bc7bd81b9040701148e581bb028506e644e81b90dba03a424e863d06ba147441741b98372080a0ddc0450375080e34985130a4a038431e402983a208dc011826100520c0a0a8c44904622c4a0a1c0450e8a108450c904e8053001c01f8233101a00a4138805315663dec4e4814309ba0d0468b80d901ce08ac0a8894b1cc23aec1294143800e00fc577814304ee10b4a814151808a1b7436d89c91ef629bc4068d172676252c31882c90f19014e0038045007e2034b3988f309ba10b40a140298c121b4c9f3947d156629bc7bd80530c6e14744a58b130f1211243b08028829f001c0e8803f0046098411b823304e201146cb91b7101a23c404f8a6d0c5e379c6b18461075e0b220a1c01d2c7215bc7f182c5107a5122060c14f003900b60fb8efb2a3e050c82a4023800e074401182170eba08dc1198259066a054441b802d0786030430286070c12094c2d6902304560f241e3827704c600741a684152422515c101882310421cac3248ca8840716b445c87cf024e0f8a060c0452c4900b600382170eba00fc13888890606080c306860b01820a04114879f06f208c401686db0d410de622586dd22290a068898d108183001c4448271007e0c0c10186090c0e094c2d6860501ce08ac06090f8840701143ae820320ca11bc5018a0d08ba284c53c86db14d620640708b471a2208a403141518eba08dc1408151106e0c0a140c8c906f20dec6b84151800e1d7411b88c9040629e45a38a1306b2137401f827111120a0456686710c7635c413b880b003a206440b8f7b0446252413184910f060542140c007008a0d741ad88c90eba08dc01f827101d20e041bf8d4325d21b6c559828100c500b63068899005a1a3431f8d6d2cf9128e36d8960893b011422586dd01d2489223ac449046256ba237c44b0dba03a44b6446d808a215c9364461808a29b46b18d9708ea291c140809f06ba00b48af863a854304848ca814280c7018c3468a310e9617e428b85450ad103360bc901b0199080e022820282a30d341ec841529f2515c134894c804720dc11b823303a2008c0a88007008a1a4401f8271050a048413b9055022a3bec36986b104c5054611b823303a2008c00e8335000e011412c885d04a6181c181803f04e2448c13b822f08c2054406c863b0fc628cc51c8a3d1016206440b8dc513f6336c4e782552436344496186d30e12231c3b086ab0d520e348d782a088c3001c022803f04e2098c29d86b110161b4c12a4151a246415442e860703ee0f6ca8f8151021e047401b84610c6e28cc51c8dc519b617648ac880b04a91186367879088bf16b42b2902284ab1c2c3e7855d01f63aa42b78ccc822b16b42b286808047008c08a82370456007400382590466074401f912304aa09dc26e83c9254a0d6421c88c51dfd117602291008887) (q (ReplayFast.packedGroup 6 0x74411983030016098c1898889026a137401186190d1200747ab8133037d04d61ac8003090627c455f83dd2456150c4ea81bb13b60bfc117823105c5044624881f70fd60f6c52c40db870612440de85550269018e12982590a96183c384822f0eba00fc138822b00963d2c47f8579056e082c42a8a6b14220d6c9478aa925ca018a050c09b10c222fa046c34d07b2192446094f9077e138420a812b285d002e005801c804f124465c400b804e094c181823300460234187815f02d200fc0e88261101a2bbc13b822f2b5e10b41fd877104e212441b694cd0846057415e814101424a5c115800b0b32176c03b8171265d002e40695af0896183c23a86930d1a1a8400581431252044406d89530715050e8ae85ce8017183c384880d118e0f143c48a6b14da355c6e289fb151e1dd401886af0286002c0e141698ee2154c2c881a90e520fe401b415f807e07441198303004e0234130880d08ea0c3c12982710046137415583592ce6000c21c8ab3155a2afcad78d290eea08a40a2860f006216e443a8897136605a432841458aa61644394864903a61dbc8a986a3272e1b42046c2530466074401f8023011a0514384815f040a1374135827720aa08bcad7842d04b21eac444825309220db427b94cd045601ac02580ab0782269471c426b90ba0d343ec8d3911760d0480d4205846600fc21c821f010e110a0afc85d0ee2094c0e8803f04e2202c1bd8277045e185426e8013100222fc8a2832310ba1eac444918d04ae0a1c05589a4828b08cc0e8803f0046057c26e8439028a56bc1178442828b21743b881d1007e202c1bd880304ee0ab45938087138a34a4a0f408d84a608cc0e8803f0046085c3ae808d028a13740af87090c1e081436b84c70a1a2acc2cd9598840b094c01181d10466085c046814509ba057c307803f08ea1d742598271040a09dc1178edf2b5e29ac2258d571a2a37142da86a10062183423683c513ae153c0e1420584a6008c0e88233042e02340a284dd02be1c241a682af203607d422a8f6082bf16440d04145807e11d43ae827106b2000c21c911114f22afcad78ab3155a5cf4236822914de16e469487870c22184c12c85210f3e26d40af8650811b074410b875d04a608cc01f80231016206440b81450e12183c102808d055e09dc117826b0b9a016c513842d053a14e2135c277045e094c3078709007e09c41ad835d04d60f14350844b0ef62acc55689c925d227ec2778edc855f094c30781d10eba0d3412c8f4b1092124422e408d84a6183c384803f102e206410b875d04e223bc36c833b0d4226740468277045e09ac1e28f1b0b6d09ae13b821704a609c42a7825920aa4b0c27b8a6b11fe08aa046c2530c1e1c243ae827904b236ec2a58f4b061202342bc42058c1e1c243ae8233007e09c426e82b106b2431c36c8faf10aa217a0a2c03f03a2205c40c875d0466008c3168591034213741ac800314f22afcb9e846d040a09dc1178b27010e00544e283dd028a16d432e87b4840b074401f8233004616440d084dd000629e455f846d0eba5cf450988171032202c316834d04b23c842a588490f6a22e42f881450f0a00520a2c03f0466137421c835904e220e48058191138a34a42da93ff0572184430982050916005a013c01d00460c0c013830f028a066e30c9638828b118c1554027804e008c344823303a2051413584dd03360abc3b8885d0efd0abe0e8878104d7186401f827108720abcad78217045e09ac13b42af8eba0d640018439222229e455f95af15662ab4227846d046208a453785b91a5218fcb9082ae804f008c34486190466074401f8271101620341308145004e09ac3b8885d04ee185426e877f802602e4359924b117e5334a0684db0ea518561178003002a021c4d38abf0db20f742a185dd06761c3c8b08744804f008c01f81d1101a09840a28817103208cc10b875d0efe009c158c233007e09c426e82b106b200545598aad045216e469482af8c2a0aba3bfc1d1042e00fc4068261102e206413886d906761dfc3c0c02709b91dfe3ae800314f22afc227846d10be1d1435dc70f07b9051634486190b2216b40a287530bc22b54340463f86b218fc30b87af136a19422f5d12300390fe616183f90ae617aa0dec36d141e0dbcbc54045808a06f20cbc045032d03be02280ee8017011400542af808a0aba003c0070d7517ce02285f28ef70114807461d808a1872033c04500cd17ee00385fa8eeb0114600476f800e55921d0c00707411d4602288ae8e93011464d4333808a0cca39fc00719c90a0e02282828e0701144f1444f808a113a380c04515751bfe022888a8dfb001ca0e46fb808a2a5202dc04500b51bde0228fbe8dd701148e544ef808a13ba370c0451b1514ee022853a8d9701148aa4395800e0e52364c0451e691b0e022961e86ab001c1aa46b1808a5622357c04516051aae00393888d530114832468f800e32a233dc045236d19e602292248cef001c8204671800e24aa337c0452079198e0228fcc865301141944321808a0c8232fc0072381027e022809e861f001c18742b9808a0ae2328c04523b1191e00395448c87001ca964187800e061a0e1c0450385190602293cc8c7f01149cf463b808a2472054c045015118de0228f148c6701143214631808a3c2a317c0451f4d188e02292b68c43) (ReplayFast.packedGroup 6 0x82c00e41158b2208dc356803f04e20454114822b0e8e253c45e834b04c500a612685bf09ba0c0c119803f01a605cc115802902360a5c11b411b81a600fc11984dd00060c0c0b9822b049a00a402d8099157e0d6413887d10ed2046c1318483147e275442482230abe1f1a08dc2950b7e1f443b4820b023607c424d85230ea609cc87780b70a62192c0b78d06805300fc11984dd04e2016c1148689046e253c0148262845315942dd417380b6034c119824d036a00fc26e8003157e27c41ac83030fa21da409681150452094c11b860708de05cc13184832456470c1478a3e82e7016c3b487d1022a05ca14bc2dd04c607c41b8424d807e08cc26e8003157e27c421c8359060609c402d80d30fa2093436785910b5608dc41f8c0504c60e5424e8483037648ac8e1894f051f53744ed92b4849b034c434805b0fa21da49dc803700b61f443b485ff1c5616cc3e4919900f61f1c13983e90aae05dc598824d1a0d0a1e11787d110d20a5414385910b561ab441f828f052e00da14ac7d10b790a1e43482950fa21da42ff85b3050e17844e18179166201da14bc33f11690a5643487690fa22bea147c22f0fa21da42ff85b30b7a0a1c59886ac850f1da42f083ed02f21a72135c553079908be3e887690b5a159471585c5045e05fc0d4842b0b56217440e8794845f1f443b4828f083d08a64e185530b221a5c0208653225e417407f84c8822b1594348811482e707dc34d83db2a3e19d41ed81f70d36074c3aa864917b222a4468807b07d9046e2c889c30ed20ed40fa869b069a154c3e886b70bc20fb427281730a0a3d42014c7d10ed238ac2d686b50c9217140f881291f9200a208ad3d502360452105c7d10b4a207438b83f681a7016c069801d04130db43b5881d019a1ea48c08a87006e32d449f86ad0ade06a2103c989006e16fc0f7811d0851030e3b5881d019a1ea41a880c3127e515c2b781a90b3a081619e86ac81a70c0c0698233042e08dc26e813b040a0072101c7df069a080a102c05b103a1dac119803f00062afc1028543109236644018801156257bc3d34205810e09dc3ef834d07b2080e20a81c2827700fc0018abf13e210e41ac827104c612744a78483147e06ec26285dd10ae04ea0eec6cf037315942d6872907da2d8c2b98687025259440934143903a1dac78e898a81a7034c18181b9028600720dcc03f0626098c02d8259042e08cc13885910aa6137423983590906000c4bd89f114262afc06c922b037628fc32982ff0e06007434b854b03ba1f7c2c885530ed620744c581a10cca14cc1da80f902ee0dfc32941a18fbe199a069c59100b6154c06981a109ba00fc119821704b2094c001854b142606e400e881d0e5208140eec81d0ed609dc12c85910aa608ac90585110cae1e9c8fd8ab1040e17820dcc1dd003906862c881a10406415410485910aa606a401b8345059206e4248836d107e082c3008533063258dc32b420ba88e01dc15a848c841316442a985ff0b665c1c1f6883f0b02179a102c69721ce104432985bf2ca203d2101c34d04a2511c336883f03ea1a6c1ff41dd8fbe09442c885530ed6070c1bc83b483a71a6c32484e6838720741f1419b833600720dfc17f072e0084215419b8b4a2ac489641619ac61b4c74480388187033449f880310021e543e782c30b1e1154061415f87b212440de96ff262e012209ac36d0c32337400e41338baa01da059c6191e19018e3ef876b103a262c33386650a660ed40ba96fe80b720dc005c3030016016c187802303a208cc131803f0626098440695af045215045598a6f13922ab46ab8ab912862ad45498203026611d44d98063003a1dc426e80b3033604d4129413384e21a5c09941358d9e1644a068b1f0e12183c28682bd10924eca059c03f0466098c13081d1101a11d418995af045215045568d571572250c55a8a93040626cc03184dd003a088c37082772352001414c8ab3139229bc13880b3026708aca14882f05aa145c12c40b386da0f7c0ee815f26c200dc2ab840c80c71bac24182b3210d016e02d87ab04e200fc0e882330606002c1318313111204d426e802306da018c12980b304ee08bc29d880b003a1dc442e814310021acc05c914524de503412c918d04ae04cc32c8697015608ac4d28f3e826703643558edd08fa0582059c5eb00b5018e1b686190d1211c414a85bb150e1b9c01b83d725ce0a2a02dc13304a6008c138803f03a208cc181800b04c60c4c444813509ba00740a1860f0e12085c3ae801104ee08bc29d9739102e016c36780b30d2e018a02dc52b00b62acc556835b06ba272497489fb09de0e3a059c1d1001608cc01f8263004609c41818313111204d426e82170eba04cc00e801104ee14ec405814300c6008c10481c102be515c1d8830d02124caa008c2530286183c1818709042e00fc1898263046609e40df80b30d2e180c11582590dfe152c7a58dbb0af2215c00841bf8d9e503437a83550692208c15e88491172201440185ff0eee164a059c27904a6050c3078709042e098c11980b3045609642a585f91e961bfc6dd85791ba60c2c00840b382be118401b80b30bfe349c80d415f86da129408e81ef28be1d4c0eb86aa8167515c01b83b10bfe1d6445c874f116607cc14b85e5016641da0a1c5530b2205060d480cd0e5217ba099c271007e))))) (q (q (q (ReplayFast.packedGroup 6 0x95c17482a319b62a9455a8d37100900a643284cd15ae246a003c83700aa001c01a804500520c0c02d803f0466098c189823704a61b7c5a58ab3109237ac3cc92be80ab00d4022805b000e0104031849b03e20f843e887690a4609cc05b90ef225e341402a850120b6234c45183a90829033e119822b13ce08da031c7d10ed221a49dc92bf049e00dc2ab85e9291a1d3c3ab88b3035620fa020c3e103ee0f6ca8f80410132126c08e841509c608d41a581ad06fa11e2020c7d10ed221a401b87c9257e17fc139855711665c6441f80f1046900d6031805b008a001c3e887690082033c1b680d7094a00d414585a3077643bc2988042806b02644e187d10ed20ed46e0826d0dde1be40f683c103b600d206bc06300b6001c3b480450082033c31587d1168a58e41b689c3005221a401b87c923324afc2ff82730aae2cc4877827f00ee12dc0ba80f91016035c087825d084e10b4181803f04a60e9c069d0010bb1033e02d8007008a018c3e88b4513861da406783b51b8210fc37c884910ce21a437795bd03da234c40580350cae392c1ab870501b2088c0698ac112be151435884f281a727241c5823280831f445a287690d2e0104332912f0a3e5c6436380f503de517a031c06300b6001c067c7d1012f1da45a2920d11a60fac877406387c2001a022c05b000e1f440228063019e1c9404b80d302162a9c145837502231294450410b81a6016c0038063019e129454240d380b6001c0148063019e025c11981bf09b9025e39280970fa21a440f7811f0e36518482a81531ca206bc3a940cf80b61f44398876910d200dc5b786bf11064b9c2b0805b0fa21da406788310a6a43ba067c05b0fa222dc1f78eda80c71f443b486190d122d6c03187250d02073409291e10fa21da408d875280c71f4439886bf24aa1f4439886bf10d21a245ad86190ed20324067849f1c7a1a0439e8b30808b016c0038029008a018c0698237045600fc11989e709ba1a540cd40d38fa21cc4324820a80c701143e887310ed200dc5b786bf1c9e4b9c1f790ee808b1ad434486190fa21da40f887250ea61a04a06811b03b25c7a003c02900b6034c01f82330606085c0038263062600743b5881d008a094c384860f00c608dc3698b4b0dbe02c64248aad100227ec2ba852480c7098c01f82330606094c3078709103a1dac18983fb04b2152c03180b104561fd43018dd3148237ac2428de714522b04a1492890c7621248ff40b1894a02641b6876b007e0c4c34b81ef023a517c07f86ab03ae02e41b9884900ee0d542fe86cf0822164a031c25304b2152c30787090ed620748c083fb045e515c01b940d076220042e181090aea16342f280b102ae1fd46e98857148228a431d40458ed620748c0803f24960b9c11b86df15663dec02281c30d22499c073822a808b4604a2b80370762200420c8b630b1a41c2003c217060608cc138803f01a60fec014805b000e094c384860f00c608dc36982590a963bc42bb8a41148a14545148ce70a4a15d4361801d008a1dac40e81b528ae2002031c029000e094c30783030e12085c069805b111209642a5811104561fd45208a45145236c450b8ce700c606d434a849504ee012c905816f003a1444596836d0ed620743d38513041e0c9a031c2590606085c12981110fea291450b822b0a96018c13b920b003a14441b684910ed620740aa87a70ad60c9a003c217060608cc01f80d30052016c4448259021608dc3698d690456039c9338a33147228f468a89fb1b62285c4be801d0ed620748c08173249606d40f88695092a08a43aa8277000e012c09e810f03be05740b88187060a517403b870d0aea56d40b793070a7e143c0bd410b80b6034c0c9801d0d12186440e9457045e0ec424f9391021603e2117c76b28ae1aca0b7c41b0096096c93e87b680c70944031834d288e08bc37c81f50b3e05ba117c251107e01dc12385b082df0d343ef8251006e05bc2ff90332e0d08a6300914b01725bfa105c72503e21a4408f93d90ea6077c30081a50bf5064e39281f10d120a343a98d89227105ce3b5945702aa20741c0880082ab515c01b8351068a0b2441f845c81a700a4069803f04660c0c10b84dd00062afc0aa82630276120c11b803104a61a240e1415589ba00fc11980031482085c18180d3005209640b981f10e4a064c0df869127b2047c17887530c020d340aa85fa8387026439285bb0252141a0c9c6190d1216ea0b7c83f0fbe0ed43b5888681a700a402d803f04e208cc181821709ba0d64001843913e22afc069847304c604ec24191c30a1228fc11b803112f62754a6e84c305b6007412980d90446064c19189db0d1a207424f82f50dae0ab470e40d380b600a41198259007e000c52082170606034c11b86c104a606fc17887df02dd06fe11b803f13ce08aa069c0290466096401f80031482085c18180d302e71fd412940d380b600a4069801d0df220fca06876b28ae045c2ff9677006d034e34486190c9e4c7c33085330b26034c00e416f8386007208dc6f91a0d045630c86e30dc9034e01b876b103a5a12014c05b01a61da43e88029045e0a1c2df8209052a06fa014c303046600fc02d80d30fa21da426e8359000610e44f88abf049a06d401486cf0b2216ac11b883f022a094c51d916f01d2046c1318395090648ac14791c28237) (ReplayFast.packedGroup 6 0xf3c11b89d313b2181c04386030c622acc556871314f6355c04487b7060e150a08bc0070542045a092c007061e0466250801c81931c8c34485bb29b502e602a8276803f0074250801e813f26c4328401f813e002c00f80c90172094c08c80a7846e0c0c003803f04c20074384860f0ed208cc1b680a7109221440338a410551046609280c90016027c08c801c82ab094c383822a8233124408c8097079a4cbc3e08109058a11ea0a9c10920b902e6064801f0016027c1198153026a08dc05c801c8253204c2fa866281730c0c1b684910172029c997870502520a44a6941538606001c04f800b003e032411988490d7202e601f80b3046e1b4c3048769016e08ac073947d0c72202c7bd80b915664eeca66412581922bbc04f40c9803e002c04f8007060608cc01f82ab09ba000c55f803d04a62cf4944401f803a002c04f80c902d2047ca23801f0f520d3c1a882050d31007e08f9447105238c435681f502f206cc3b3801e81930324005809f000e0aac8cc840504da035ca74932e8193002c04f8007011a00f4155409f800e0c0c1308233042e212c0928237013e094c0a984dd01921c2405340c98466001c1308303024a08dc04f815309ba0c3c00e80c9023f16740aa4011823e1ab400881558ed6209c2b887a90f590326a238011057a009a00fce992532007c0648d310109054e129821704e200fc1ac800308722afc03192cb0eea0bac55989c906420e243b1876501c2005a04fc1250606001c130821710960c3c1198153013e09dc0aa825907f608dc181803f096635a4053822b0e1a1c3c073804b24ce28cc51c8d571b62150c8ef89d682ab0074046c5ad0ed6010403a85fd105215cc2c783510119029e01f86d3060615141aa8abf085a28a4a66815d0609027e0a98125000e098410b830f04660a8400e82370456039c13c8303109609c401f84b3023e010430486d304b218e45198a39147a3dec6ab8d15152625f455985450a861a9c04f808724f21c14387847d132626f43a2842d1fc607a405383071716159c3db40418aca16b435680410e5d054e09282370606001c1308217109608cc01f82ab09ba000c55f85450a860a841ec870508fa08ac024813101ce2e2c08586cf0da600740a1c57307d904960928253003a04f4181800704c2085c4258259008e01942a9870509220bba07ad4ff158229ec425854b059a0cac3db405784a604f4003830f0606098410b884b04b2015c02385530b22019438285e102f247ec32b801d0a66047c03b4065a50a2b042a24057842e094c181801d0d2e152c4258065023e53fc166940d1582043c2088a7b290603d43db823d00ad04f6181800704c2085c4258233007e0aac26e82790006096453c8abf0a9634bc03192cb0eea0e92092c007061e04d408d411f90520d1a08dc6190d12001c187830304c2085c4258233007e0aac26e8003157e15142a182a107b21c1423e8e9b009215542988b390ca9046624887150799045e6b482aa82170d6421c867881ff0b3c118940d071a133c3c740f989161aea078c69703ee0f6c17081230d061c72076c3db03ee37241be82e10246511c139859d2e3215bc38f40d78faa1da41368405087e431456d8289228a01ac9f885bf062d030e3ea8769000e2bbc1369199080a10fca7490c5159613f499780370e7e190c2ca40b7807a0bc2053c2d90666226a046c4530b923f8c25740878c4219ec04f8692810b06a4394803680cb0fc40fb87b9105238c435684550ecd018e389848b07b9016e786801c8083159438c40358da6131c55689fb0a71004633e96fe800f001c00880350022001c1f08277008201562f182328083001c00883e1078601040fb80232a3e1a5c3f5905502b6021407f8869006e01dc2ff834b022e1d640329146806b046442e801c802320dc00383c30466004411583c9078e09dc131834d006a080c12887df068620fc34781f50c9203b427440358466001c008822b078e098c1e48277006a085c1818259003a074400383c3069a10541298233007e515c02a800309ba124402d882108b901562a58023148229e43fa8dfd0aa6164412b87290119004601a8253042e0c0c119800700aa0a4c13b801100c6007411b82590fbe021c52086c10412050a043c271007e2224001816104121372031c01d0fbe20743b5866503421e8c08480f5048e522a008c01d042e00d41298007046601541498277004609642a581d10eba00fc131830300c6004426e40638eba1a5c24183590006022c7d78a790e0a1c4c3888591084a086c937857303f60a0202ac03504a6001c1e1806300aa4154053821704b20c0c00e82370c0e152c00383c300aa18a40fb951f04ee08cc40e80b714822afc917866b0d821c1408780c3046a13747fc80870a862124400858f006e19240ef40b784e200fc444800302c2030c26e40a783ee547c34b87eb010a056c01b80ff0bfe4f4441f93b080c707dc02a80070786008c34b905503820074042815b07c603fc80d405b892227a202ac34d0f06029c0fb864901da17fc3ef80230d2e4f443ac8065117100d60038233018208cc00383c3005a08ac1e48277006a080c00e4035842e074400383c3005a08cc11583c904ee00fc00e8007078600b401180db09ba000c53c804f0069011621e86d92d6900d61a6841528ae112429f8b631bfa)) (q (ReplayFast.packedGroup 6 0x34a455980110f561b8414c8277101a002c181805d04e2007c129860f003a182c3b8886f26d245140a885db1012166433b82ad075e13741ac93ff02c616e200fc00b0606003e04e80108017002c483800f000e0004130803f0626098c11982710022006c13b801d05560cc40208237003e2afc5618ac71b2e2a4c4a186050a521b7c04381b70996202c367842103c20d3c44d85bf1a79007e0008263007e0c4c00789070016006c00e80070556010411b826104ee0cc4119807f04a609c437b87750dd6016439987451462021c5598ab5155a2ae44bb8a9313f6250c91584cb08fa015c38486d3003e062c182405786da0004131800704c20cc4008876904e200fc02b884910e24cbc196853d113605fc34685f7040e1ba202bd3e1070a420c35680558ade0212020c36d00221da4000826b012e234c83087bd021205241628e590f36123402b8806803700443b48253000e09840008263046609c401f87d51b82212400d84dd008208dc303808d148237ac6cb8ac1010e0152020c0110ed21f546e08849003613741b6826d087e3edc1e0810f04a613c4135401b8002098c119803f000613d2007c00704c200fc00082630466002c02082770662027c26e800f13e248ac23e801a813f001c130800104c608cc01f800320ad01060088769000e00044838263046600fc1368285233210fc3ea8a850ac60104997847d15ae137402781d5000627c49158323039e0a943448673048e033c35685e0803f001c000803f062649e455689fb15662724369860904c2098c11986f10e8a26144ca801f0a72242c0f3802b15bd007e01f8001062608cc0c6816b06ba19e200dc00100360042007c36d1b2e007c007400b920e002a031c36d00c502361b6919904da10fc7db853f1ee1018e253801d10de02b202bc6770b2501068cc843f1f6e2a12008c181002100f636b86d90d1a24c404f403b8eba19a42da8aac802300f41298011046e00ec181800704c2085c425800104c608cc138803f0176015c5598ab5155a3dec5498d570dd62bfc2a1877509761ccc29e868d0dba486201ec2330002030401d401184660004131803b078e08ac14982770606001c130821710960c3c01f801104a604f401e8abf1b2e14a400e86cf0a4e054a01dc303000e085c1878001046600ec11b813b09ba01041298303000e098410b884b007e00041898263046609c402b8ab3155a272453d8d571e561bac57f87750e820f1419083890eca03843cf4057807e00041318217000e098418180bb04a6212c0028313046609c4054867b010e1a8402a8ac1139229ec79583c506421d942a840558dd62bfc3ba874480830db411b803f00020c4c131800f15662ab455c8f7b139229ec6ab89430376001c00082611096151413186eb0cb600fc189823304e202ec02086d30c121a9c3a2874100aa1a4c89d80e9118e0f14276863c80ab1d0420088130252188c1c884408083196c22f84bf0456113c4638e7c801f08dc01f800104c608cc29486df003a1b3c2d685650286003a01dc303000e098410b884b061e0044129813d007a00ec55f403d800e00042a292890e0a154c2c883ed0bc2292484c874e807718b40008263046600fc6cb8de70c0a14a4405801d0d9e1dac01d877b0332154c3d48085044606a4b648635131100ee01f800704c2000413182331b2e181440985291bce02ec425831304e220e435087090c1e53fc5608deb14f63cac1e283892392065a008c303000e098410b884b061e0004131801f157e28fc008401f846600fc0018011826a1372007c76b0b5a010419284af27c2090483e4001801e00ec007801f060600441298001007a015413b9199080a035c424825f0d4500f6000801104a6001c00781f701860aac07880a701d900060088253000e0c0c007801f04c208cc01f802303a2203401e822b00aa09dc57784dd04b2000cb3985f314822afc55992cb003a0514384860f0bb2490c3058000807b008c003801f001e0f0c09681f7007a0aac170837d02463724a2382732e3214b42bf81090ee642ba01ec03f000e09840e8880d0022094c181800f003e08cc259827915de0f3c26e825913a2000c2f98abf2596018c3994011801e007c00880b7007a02e2008c303003e003c1e18233007e008c344861908e216ec32486e7006e233c1b680fb04ea13742ac83bf000619fc55f86ca801f04640928217003e001c1308233007e0c0c07a822b00aa09dc007825300ae08dc3038259008e023426e801100390236301884b06b2000c3378a4114f22afc3b1876520224b2c000400f803e03d402a82770456085c00382610606212c09283c3046609c401f8259022e12441b68111037a283c06d8123026201242e187210aaa043c11b8257171613ac33f80e7011a1b4c00e926728fa04a40af8a33147a20540ae81851a2a27eca2e925903121ecc3b2800e811b1554390808d0e3e162c43e960a822f049410b800704c20c0c425801f01ea015413b825904560f0c119803f09ba046c0018439046e284c5478abf01ce150c965847d091601243b6862504c20c0c42585450cb612fc2a68549082615a4405801d0a220bb207ac0070606049410b826103ee096408b825302ae0aac07a82e1288e047c00e4157842e096408b82530a96001c130812d0606212c00f823304e200fc259827900ae) (q (ReplayFast.packedGroup 6 0x15bc0a0417b8b5a14620bac1a910d208e20b9c001019a0b1474c8779260620843ee411780020d9408b417180023f9c5ac86fd29e102be07a858f02de1dbc33880af0e5505be438858f157905b630c83b682d711c40b24169813621c42d04167800207dc5694045887628dc02286d70d250576000836505f616cc2c783b928de057209dc00106ca1f6413694ad1bee0bec9ba81d91ea200949f94117a1ca0c6c9a182fb1f6209cc5c581211b36045a041c001295a37dc0ab82fb0e4d00b60008365005a003c04181650132219c2ad87210d6a3aa45c5813a82cb00041b2839e81071f641a6808282c700045ac8fe705761bf406b416180020c6c39b8691038612c2004cce70011002e000813f06ca04e434485bb26f2002c1ce8477069253e4132826909810256a2b901b1171017e0008365012a1bd418a813f001e0d3420a81d30e86017c8ca8735006d017e095806b27e2589c02f83e882bf000407180ad06ca0d141a5815f0d5a01dc1b880ed09b600dc2c095c307d1038e000813703ee547c0af87550b3a1ab4a3a834b01c5057e2d9867482bb0c5c1f681a520ed056e000978b08d501f6000836500fa118c0e5415780020f4c1368df7050a12ac0278311024d054e438858f157a1caa07ec1a307d102de00080b7020605442b78e31004209cc1b480fd07ea069c12787f30eb21d4c2ef8eca82a300041b2810300c609542b7932f09f2008415f85bf23e61f0a00fcd97003d051e3b48056828b0ff4000414380060b0205bc0010aca16b432280b707d9024600082bf0f421e9c59091bb281a195c3278091164a0e641cd85870e9a0832099c0010aa646ec59281330cad03a634f81f100020f44a3980010fa21da43d094751cda14bc459886701d221a209ec7d101e216948ba814681d700041e883650b4615bc6bf916d00d617842df80ea827756a409ac00107a20d941de8d7f0d0e126c8b5413180021864b3286890c9e063c37a8596824b1dc401ec7ed000100ae36c86d70d1a00ac01e41238002186442e87710d1211c49bc85bb20361b142ac9647031d033e000921f06ca024c1b7809510e201d42c18805233e0b1c7f380ce80fb00043b883d10b4601f47238d7f0dce049c438888282372cdc00041198c36000208bc0010e6e4d0c1398df101e65732088c553020503d600083d106ca03d4385819c82171594081c1f9000102f600083d1017a3b9a07fc0010ade08ec96b40f580020f441b2870b0c9211ac20e916d0dce01ac13980370ade010c0ed82f2800f154c00340f180021da488d40ed83e216fc1b840eba5f64db2074c04308d5039e0b286d508623f92070c2bb0001036e00086910e4604046a591e30ff63a6c24f84fd0dea0dacb4a85370272174c112903481af000434b810116b25a1c32c86470a0214da067c00107a615b2063c00107aa0d947f38b590202090c37e930b0212195c29897188103000415d82492f2a1e9c32580808187120474b40c1800220743b587cf10020dac469856f2bde0afa031c56500c502e6000836507a2420459480878a661dac41380b880e71674039876b010e15c40578e312d9d02be04c85b3015e0fa205cc00127021e9c124822480e30004039807103ea11940c1405380020d941e88137210220fc59485330dea2c8415f86570b821cec048857f0f4e19241cd84e309c207c402940b78ae60daa020c0010a6614c43ce8040815b00041e8807303ea16ac5ff869b0c91029e000813707a20d942a990810b2220fc5948533057e17042c28656813f00040438b28812f0a84178408d800212d41b283d1005a554c26c8b8b1aa9022e2b98176810f01d43b58e310ae2504a03fc00107ca092407581031c621ce2031c76b00af2514000404186d60244aec402f8002154c2c884250ae615c43dd940e80570d843a540238b5201a200fc6dd087a14aa00dc22715ce1bb4017401180020f440084015800204dc1e88415101605b410a401183fe06e2007c0010c321a249bc85bb001e192424c87210cc2536c27f86f5047e55b2007c001026e0f4430c868926f210745ff8075036213fc18e924a80170004122823b281a20d2003c00106ca484483080912b89000e1bb8001800e000400887ab007e08cc131831304c2002c1e18293078e09dc115828504a6000c14f9043060611f4543801b00460744063880d0a82087c55687091aae16442a187290d71000e26e8001000e0044119800b00060174149827704c60f1c1158285007e098468181d1101a008c1ac85411566272453783130d2e03fc5568d2904a6183c3d5829904e216e4305801d0eb61d7c4379369228a176c4048599055a24c49ff4003846600fc0018abf0002002c14982770022098c1e3822b050a094c3d58299000e0c0c00d8483011628fc01180310e0a212435c83870849002e0058303003e003c0318010801f007c005830300ba001c130803f00020c4c131823304e2004426e8359000627c454782cb001e08dc30492790da612745598aad021600544e48d2901ce059c1158d0304ee0cc487184cb03ce26444c9873300561a4c2e885d710261432007c4dd00160c0c007801d003e004401f80010626098c00382610466000c4f882cb151e002c18187ab10de11fc8cc880b04ee0cc43118a35036e172c42d401f8002098c0038261046600fc0e88541155a) (ReplayFast.packedGroup 6 0x7441818701090610cc3ae8335004e202c0dc86cf072a00249d64027807e5b04775400f807e09c4131822b07960744181870109ba120c219875d0d1218640078027072a4eb46d9828310aa1c143878ab31572079474d874514de29ec4a1833b0a7e130c3c4827b0f69009e138803f07961c04b9c848308661d7436786d90dae193c34686a10a2203145608abf158a2b1c53789dd12863544061822712e2185c172802a803f00fc001827709ba001c13181d1060605841298163046e2214005c03f04e2094c30382170eba0c0c25182630e0213740058395275a36cc42a871315662ad4556805906421d245108361114a005c2be851d09f5002e01f8271042e1d7418184a304a61c04b9c86dd0d26009c38987110e890026141885503c612fa001c03f042e0744003800b0006002411b826309ba061c07f801f04a6009c3828335049e00cc36796aa80671784af88752804f00fc1388253042e1d7418191c3275e4eb45608819102e1b746f583210d1a48bc1b0835f0de5007e0c380030016085c0e88007001203fc00e83030cb6013c143801f004e1b3c35683951046065c1a4884910aa215c15187cf097e09a402481b50961009e2d6817b037217842b981772035007e01f821703a2001c005800904c6137400e8303275e4eb440581dc801300fc11b830304c61374219875d0c3a1b4c304927906c20d7c1ca93ad1566215442b870f1ef649ec00b4003801608dc181800704c6137410b823904a600fc303812d04f207443ae82590a96128c30180270e2600241af821b0006007c53c400983a21d742e780090d91000e13881d10eba000c6c0821a804f2a5c8e1400b84e200fc003826309ba0c0c2418433042e07443ae80270016094c3848faf00624ebc9d6835f15822afc40c8deb13ba00ac92182588017001c005402f83ca0a0a005c1870015009e003826309ba007418182170037003c129862d03a2096400d8705005d006e01f8271090610cc8e193af275a2b0455f85a9103220e46f589dd03223a0c4648408801f1644344884e800f001c00d800f034206c4248814d004e533427084e31d8e041c12f401b8142007200ac033046d001e01f8007042e0744181800f046e1b4c0768015000e003c26e803f04e2085c0e88277046e1824369875d1112025c12c8335045603746a192631cf60d8451c8817142e006a00ac007001e005410b40ed84a61c24071ccd704b1005601f82370c121b4c00a40dd846e1aa412c4015807e0d3411b81d1002a00ce73d8258801f001c181800f04a6183c38480d1042e0744129875d035e06c409b81bd04b207047a5884900660072068c34d031606bc09b8415037a025604a801c800f001c00e80118362038c09b80ad03fe406c00880ed02be025202fc0cd0039001e00e81b104aa017c00340cb8196209c0eb828b0a16071465d40cb80b6129c3b581a90f7e032c76a8bfd0782249c06e80d0810f021c0d484a70521021e0eb81a5010d0a467f18274851f08a492a419f828a1da43e8885d033e262c1f787c6828f051c2b7826784e6081a0bcc1d70352334c21181792e3909762a9811f0b22075c12e424b903a07f20b6c6190d1208bc0b641fd8ed6018c7ab8b8b0832008414981fd260d05be40e81a30ed6015c20c815a810b1dc40d181a904960a4404289af0d5a05bc1a840a1834606840c580a084bb1ca419c8084849706842b782c51d323f8c2e38b4d06a106363b881a9031a099c88c420b852a38f20fac187027e58e20d3c1b1005905060d484a71fc6042414740cd819a050435681a7057a3ea20c7c1a9242241840c741b784ba01dc15e8852814306dc1a6841703ea406c05041a389260b0c125401380264cbc80a417d8352060400e84a70776082c493884317fa5c644c4817d03460612120c1a70481000619b80008197032c0004105820a000214ac31f0001060e0c1800085270afc00042918fae00020ffc1ff00010a3e3ff8000851b1f6c000428b9d3a0002143c311000104fe09f8000850b1af4000428186360002012c0250001063e0c7800084eb2d7c00040dd81ba0002135c4d100010996564800082fb05f4000425f85be000212ec32f0001096e20e8000826f04dc000414d829a000212ac2f7000109468dd8000849b2ca4000424b972a0002124c2d30001000e0018a80848f2dac0004245892e000209cc139000101be037800084870be4000424196b2000211fc46b000108f623480008477119c000423988ae0002119cb61000103de07b800081e703cc00042318e6e0002117d379000108a68658000842b0fcc0004093812600020f5c1eb0001083e00184d6841b5e54000420ba1e60002103d1510001081632f800084072c1c00041fbae2a00020fcd71b000107deb43800083db527c00041e9aada00020f3cdf700010786a3a800083bf52b400041dbaaa600020ebd3030001075692b800083a74c5400041cf94d200020e6ca07000106fe0018362837b420400041bb994a00020dbc933000106ce6bf800083630f440004101820200020d7c365000106b61ce800083570e8c00041a986ce00020d3c4590001069622d800083431144000419b849600020ccc2430001065e122800083270924000418d847600020c5c3e50001061e1e9800083030f54000417f87ce00020b9c0010b22154cb43414182e6)))) (q (q (ReplayFast.packedGroup 6 0x14fc1d54009803a00040048006801b000c00080070fa20032005c00b0002001c3e88003035e06c409b822900e220fc074400d835e0a3a003c03f000608dc00386d3001a0cd49318f7b1566131a006c03f001e098c0018237000e1b4c00087ab111200740a19123060609dc12c8335002a00440064015807e09c40e88003102e08dc00386d3111208ac1e5804b24c6146c51c833b142e01b2008c1810462013408b400f807e003c0018237000e1b4c2638ab31ef600fc0018237000e1b4c19a9262801f00fc0018001066a050c1818237000e1b4c3d58889001600361298ebb015628ca005c1a70001001e00e803f001a08ac0058263001e001c13b83cb04a6000c0e88237019a137412c83350866012c24780111016406c77580270df60624559875f14de3dec4b188f680230b5c000400780ba00043ec826d000e061c144804f054e1ab40ba400f8aca00740818000801b117c005801d000200940c081af00ba217489180cd02ba41545ec80a3023a07bc0f58235077a406c13987cf01e5002e0018001036202b4016813702be105404a4009819a04f2001c00100061da43e88b4500ad000e41b800d00120c0c00180010016094c007802100223f24087812b09e20264424855d1d510046000827308fa12946e9853f29a9003e000800902121cb2005c001001a00240d481230015003602f800880171864098820b11a61bd49944009807e09c418184dd0016098c2418433001209dc001822b03a200043d5888904b20034129801d022202ac3fc87091ba62ab44f78113275a151cb9286d712e1003600081230039002e0048003000206c400587e70212040c00e400b800206c411e824680130344003c001030e020c09d4003803a000c000885d0019000e12a8162800320dc10b83030002000c00482370016001c129801d007e09c413186091112099413b82590d82152c809860314822914243848504fa00e2003c01d000e092c000400b803a001c0d08009035200040d1800b001e515c43081f12296407420b875702fe093a007c1a3103a1dac0d081a910021acc14688bf06a2135426985ff0b06060a005c00102de001a004c01d000e00040018303042e096400482530e12152c005884900c9002e129876b0d665034135847d1ba5002600380b30001001e01f827100060004181821709ba001c11b86090da600241318395090600746d993ad10aa215c1328ab315721c3c384874504ee3dec201894304a6058411582590796012c073808f04dd002600e803f00060c0c00482530e12000400382370da6182410b876b103a0964360854b148215dc51485110a4a0944149857528250026000808d000f13740008303042e003c0038263090628fc5608abf14f6365c4ee801d0016094c34480090386515a007c4dd00060c0c10b8259000e098c241800f0296094a007c01d000e2124004c001103a05b40cd848901f644cc3b581150c9a488c0d5400780a60002001c01d00020824138803f000e094c000877d0606085c44484dd0006098c2198483001208dc0078849147e29949df8ac1157e1b6c36e8a7b1b2e277403491ed118e1b32007c009003a030400040098606137400182630906001c1298001042e002451f8ac1157e29ec6cb89dd001700fc13884330efa222412c8d2f118e36cc77591ed081206440114009807e09c42a9830309ba000c13184830866001c1298001042e212400e876b103a0994401880104ee0ab42b882590266152c28881730b2208ac9058a131422277447f84370815000e00e80030021001e00e80630001000e0538001807e000c0e8800104a60c0c0048709046e1b4c0718216800700040048003000e085c00e8253060607443ae800b25122b0453d86cc8017074418182631092002c006c00d04825032006c697020207dc32c8109058a3b12005c03f001e5c94129860f10aa215c00584c70a56111c006400b807e09c436c86d70d26002a007c253156637ac3fa8258801708ac129860f0015003601f82710456094c19d800b8dfe1d12000c00307f6001c131821703a20c0c32d8001045600240058277001e08dc138803f0eba1824369801b09460f2c3809739003e0054349868d0d421d146ed8a1d018a1c3c5608abf0b7228a41828195017e06fc006857a803f09c401f97390eba121c49d87450e822acc55c869308023dec53d85b9088e0794072895b1ea602fc10c81be80371a9c42a8ac1157e29ec514810d0f61003e0018689003a18640c7400b8012000c0038217001e0074101800a801f09e40078262802b00fc223802e801f00fc11b86d30c1207443ae8259066a005406e92631a86206440b8f7b04022acc054820e80171a2430c940d045e193c80d80770b5e4c1c0db40018006001c11c8691035206041408121046201bc0009055249605643428fb7035a07cc1d0801c8013017c001c03f04e2001c131821703a21d7418184dd0906000c13b97390e02007c115800904a6002c3848031275e4eb45608ac7102e1b6453d81c90d265cf43a2400b8012000c13b800704c6137400e81d10606085c005801b046d002601f8271003e08ac0e88303042e001c131800304ee5ce426e848308661d740078237094600243699279072a4eb455c88550e1e250c4b84009807e085c003826309ba00740018277003e003c32d822b0796) (ReplayFast.packedGroup 6 0x3f2004c003000a001c82a82590606002c11b800904a6181c0308017001e212443884f1021e08fa007c03f000a002412980170e1208dc36981b1035e1374006801b03f6003c149888f1d51003e0028001036200340d781fb000e003c324819d047e096c8b681d5006e066ca4781f100862e1426f858703c1003e006809b001e09340f481e1233e0924402858d01ed006e0028003007e09c43698607001a1dc431787c701f214fc17590012011005e00281b1035e003407a81fb0179002600281b1035e003404b816503b6026c43887210ab62e2c09a915b00121e740ea400b800a00040d881af001a001c3b88167001605ac3f381fb00820242007c00500ea05a2006c00d002e129c0074017800a003400781a910de1dc417e400f80020014006886f000e1dc40e587c9013a01eca36400d800600fc000800f000e072c12c800d03a2005411b86090da6162200ac005168a58e2007c005001a0214131800f150e0014438858f1a020052007c005000600fc0038277066207440bc859d001e21249978637085a1a62007c00502f216740d487711352420c1618054801b09c401f800306060744406800704ee1374006823704b20cd400d86090da64f9c0078ab3155a231c3af876100a20ecc5378f7b1a521c34387921322b218f43998089002e02d406f868d137204a4168890b081d006e0008003007e09c4006823703a2096400381cb066a1374181880d04ee006c12986410be60ecc36786db0dba00841318433275e084437d4021800200143b881af036202bc324819d01d5006e0858004801b00fc001800509ba0c0c0e8800704ee003400d8263090619a42198aad0ea2355c1e58031002308ac00882528037000c01f800d000e415412c84dd0606074440682770036094c2f983b3000600fc13881d1101a094c26e83030362059c1158021006237ec55f81131b2e01143a24021800600fc13884dd06060744406847d10ea06cc022810f01a5006e08d8004801b04440024007800a001c437919903a2003411b8003000a053c003400d824a0012003c005028a0c0c0068021000a00fc00381df04da07d400d847d046e10d41168252804300fc00681d1004208dc30486d3000600fc11b858904b1008600281af03ce077c136818703b2103409f932f00420bec25881572b7a05c49fa4021800a000403e80ce801b0014006818d002a006e0028a8703bd0056002877102a5003600281e703be0764997800d02ae0462006c001000a1dc40578092800f000c01f80051016203410a81d0800b0014006805d000e007402d817d002a008400d80ca802b0004002800d000e00743b58086800f007401f800100061374006805d000e098c00a823709522acc6f584031ef61b4c304821704b200140d78cdd0ed6006c12985ed0a963aac931866b01b21444087820d261609dc112818106621e949aa822a803700040068005020a2e2c1128228802b0074000803f000e098c26e821704b200140d7876b04ea4d4401e819904a609dc06382250a9608ac3d187a51016144490593ab1425003600e8003001a006c11b830304b2001410b876b0042008c1298607008e18c400a856f0e0a38c42d5842e80472e2c02b402180020664114829b02910036001803f04e20c0c10b800704c6096400d80bb046e212c00284dd072a10cc2418a3f277e1b6c36e8ac1157e00343468deb14f627741298ef10a961c443898fbd0f6e1ccc180840680370c0c00d84dd003a000c12c8005042e02cc129804704b9006e01f8003042e0c0c4258005035e001c1318433090628fc00e8ac712860384115801f04ee061c0e6801a803f000c3138262803700043b581af030e020412281f8802b047c3d48a8702f1003601f801d1016018c0fe86d307290016000803f0006001c131821703a20c3c406875d000a017412c800f001a09dc198801504a6007400d822b0796012c0978223003e13740a0842d06520e9c2d387511566213410e8deb02a9007e01f8003042e1d74003826307960cc4406804b025e089c30786690866009ca55803b15720ca428b884d06c2072400b401b80ba05f406b86f504090056000803f0006001c10b81d10eba0c3c02e800f001a09dc40682630e46295406d84dd045610cca5583cb1e261d42007c03f0006074411b83350da618ca006c001007e000c187800d030e084c12c805d042e07443ae880d035e001c1318139027e013c11d835304ae0324129860f0a9637fc6fe810f14f20eec6cb84a71dd61372006c4ad03d9001e00e84a1000d0026093815b171612f2003c01d0002000c0d8800704b20c3c181821700120894005800d008e094a006c001000600fc13882171096096411b86d30252182411281cf04ee1dac5bc8b8b1e1a13ac26e862f0d4e150c07c887505d6287c5598ab5155a15ec53d8a9313f65174939832d1261002e0d881af037a08ca004c03f036206bc03f820d051607e411b80d9085a144430486d326c649e2003c01d0002000c1878007044a090c12c8303042e06c403181cf04a615bc35680b9046e181c3188705085e17841f6808b013d001e000830f032606ec03981e880070984000c001000e1da43e88029007e002c131800700021f440788769000608dc181800d04a6181c00486d30e124eb426e82290c5e140c944847d1092067c13f92bf297a)) (q (ReplayFast.packedGroup 4 0x3c129860f06061c24005826307f61dc412c8061002e111422380010b32004c34986a5036a01e44c280ef157d000600280010006096400a8009001a0f340038277050a006c11591ad0031007e002803f046e0c0c007825300221c243b889a7134a1a2c033401b8a0214d200bc005007e004411b86d3001e094c30783030e121dc493c80b1169500560028001001206a40068771002a09d414d82068023001400481470019003e0028009035200341339254801700140058009034200340a383cd0362074c24894cd1b923f8c06a8185023a01aa005c005001206842264009800a005c005800d001221bc02e8771035e015c00785ed07264da490087c7014a0eb40fd400f800a00fc004800f001a002c4379507035e137400882630866001c13b877101c209d4115812b1f9211f400f84b913e1005e002800b001a002443787710c3e206c4019145035e46343de91752bde0942008c4a10011003e00281430011002e002809d001300fc002830309ba001c13b800904c6120c219800b001e08dc2548aad1572355c4a18031003e0042007c03f000a1374004830304c6120c219800b000e09dc006877101c208ac00f89ef1aae00c41238252801700fc00281af060600343b88111020605442b7880b1c620664139821f0b56088438280b70fee) (q (ReplayFast.packedGroup 1 0x14aaf803f001e094c008860f06061c24004800d002a08dc000880b104e08b401a81d708fa071a000c003007e00141388015003e004411b86d30012) (ReplayFast.packedGroup 0 0x3a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471401 : (runProg 6 (evenMask 217) (s2471401,get4 s2471401 0) p2471401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1438 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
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
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h44 h52 h53 h58 h59 h64 h91 h100 h112 h122 h123 h125 h128 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z2747 u125 125),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z800 1),Z3625,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1436,Z4084,Z1436,Z1436⟩,(R u112 Z2051 112)⟩,⟨⟨(R u7 Z294 7),Z2855,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z962,Z3792,Z962,Z962⟩,⟨Z1537,(R Z4160 u53 53),Z1537,Z1537⟩,(R Z2219 u123 123)⟩,⟨⟨Z463,(R (R (R Z3207 u122 122) u125 125) u128 128),Z463,Z463⟩,⟨(R u7 Z1122 7),Z3927,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u65 Z1675 65),Z2374⟩,⟨⟨Z625,Z3443,Z625,Z625⟩,⟨Z1277,Z3997,Z1277,Z1277⟩,Z1880,Z2548⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2782,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z840,Z3670,Z840,Z840⟩,⟨Z1471,Z4101,Z1471,Z1471⟩,(R u121 Z2102 121)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2888,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z995,Z3840,Z995,Z995⟩,Z1570,Z2280⟩,⟨⟨(R u91 Z510 91),(R (R Z3261 u125 125) u128 128),(R u91 Z510 91),(R u91 Z510 91)⟩,⟨Z1158,Z3943,Z1158,Z1158⟩,Z1705,(R u112 Z2413 112)⟩,⟨⟨(R u70 Z664 70),Z3503,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1319 u122 122),Z4015,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u6 Z1920 6),(R Z2588 u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2802,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z878,Z3718,Z878,Z878⟩,⟨Z1493,Z4119,Z1493,Z1493⟩,Z2145⟩,⟨⟨(R u1 Z386 1),(R u57 Z2924 57),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1043,Z3883,Z1043,Z1043⟩,Z1608,Z2317⟩,⟨⟨(R Z553 u44 44),Z3337,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1194,Z3961,Z1194,Z1194⟩,Z1747,(R u112 Z2466 112)⟩,⟨⟨(R u7 Z701 7),Z3550,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R (R u91 Z1374 91) u123 123),Z4034,(R (R u91 Z1374 91) u123 123),(R (R u91 Z1374 91) u123 123)⟩,Z1952,Z2627⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2835,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z924 u27 27),Z3763,(R Z924 u27 27),(R Z924 u27 27)⟩,⟨Z1517,(R Z4137 u60 60),Z1517,Z1517⟩,Z2185⟩,⟨⟨Z431,(R u57 Z3106 57),Z431,Z431⟩,⟨(R u70 Z1086 70),Z3907,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1635 u128 128),(R Z2353 u48 48)⟩,⟨⟨Z586,Z3408,Z586,Z586⟩,⟨(R u57 Z1235 57),Z3979,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1796 u100 100),(R u57 Z2497 57)⟩,⟨⟨Z739,Z3595,Z739,Z739⟩,⟨(R u91 Z1410 91),Z4052,(R u91 Z1410 91),(R u91 Z1410 91)⟩,(R u71 Z1994 71),Z2688⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z2752 u125 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z808 1),Z3635,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1451,Z4088,Z1451,Z1451⟩,(R u57 Z2070 57)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z2859,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z974 u52 52),Z3824,(R Z974 u52 52),(R Z974 u52 52)⟩,⟨Z1549,Z4164,Z1549,Z1549⟩,(R u112 Z2250 112)⟩,⟨⟨Z471,Z3227,Z471,Z471⟩,⟨(R u7 Z1129 7),Z3931,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u65 Z1682 65),Z2394⟩,⟨⟨Z633,Z3458,Z633,Z633⟩,⟨(R Z1292 u58 58),Z4003,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1886,(R (R Z2563 u52 52) u58 58)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2786,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z854,Z3684,Z854,Z854⟩,⟨(R Z1479 u125 125),(R Z4106 u100 100),(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R u121 Z2109 121)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2895,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1002,Z3866,Z1002,Z1002⟩,Z1575,Z2297⟩,⟨⟨(R u91 Z519 91),Z3319,(R u91 Z519 91),(R u91 Z519 91)⟩,⟨Z1172,Z3947,Z1172,Z1172⟩,Z1716,(R u112 Z2418 112)⟩,⟨⟨(R u70 Z673 70),Z3510,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u91 Z1350 91),(R Z4020 u100 100),(R u91 Z1350 91),(R u91 Z1350 91)⟩,(R u6 Z1925 6),(R Z2593 u122 122)⟩⟩,⟨⟨⟨Z141,Z2806,Z141,Z141⟩,⟨Z886,Z3724,Z886,Z886⟩,⟨Z1499,Z4123,Z1499,Z1499⟩,Z2156⟩,⟨⟨(R u65 Z402 65),(R u57 Z2928 57),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R Z1053 u69 69),Z3895,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1612 u64 64),(R Z2326 u125 125)⟩,⟨⟨Z559,Z3372,Z559,Z559⟩,⟨Z1202,Z3967,Z1202,Z1202⟩,Z1752,(R u112 Z2474 112)⟩,⟨⟨Z709,Z3566,Z709,Z709⟩,⟨Z1389,Z4038,Z1389,Z1389⟩,(R u7 Z1967 7),(R Z2642 u123 123)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2839,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u91 Z929 91),Z3773,(R u91 Z929 91),(R u91 Z929 91)⟩,⟨Z1522,(R Z4148 u53 53),Z1522,Z1522⟩,(R (R Z2193 u44 44) u59 59)⟩,⟨⟨Z440,(R u57 Z3118 57),Z440,Z440⟩,⟨(R u70 Z1095 70),Z3913,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1639 u128 128),(R u112 Z2359 112)⟩,⟨⟨Z599,Z3415,Z599,Z599⟩,⟨(R u121 Z1251 121),Z3983,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R (R Z1820 u44 44) u52 52),(R u121 Z2516 121)⟩,⟨⟨(R Z763 u48 48),Z3610,(R Z763 u48 48),(R Z763 u48 48)⟩,⟨Z1414,Z4057,Z1414,Z1414⟩,(R u71 Z2002 71),(R Z2697 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2766,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z824 65),Z3652,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1456,Z4092,Z1456,Z1456⟩,(R u57 Z2078 57)⟩,⟨⟨(R u71 Z308 71),Z2875,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z978,Z3828,Z978,Z978⟩,(R u91 Z1561 91),(R u112 Z2256 112)⟩,⟨⟨Z478,(R (R Z3234 u59 59) u64 64),Z478,Z478⟩,⟨(R u71 Z1144 71),Z3935,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1693,Z2399⟩,⟨⟨(R u6 Z642 6),Z3469,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1296,Z4007,Z1296,Z1296⟩,Z1895,Z2568⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2791,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z863,Z3696,Z863,Z863⟩,⟨Z1484,(R (R Z4110 u60 60) u100 100),Z1484,Z1484⟩,Z2124⟩,⟨⟨Z368,Z2904,Z368,Z368⟩,⟨(R Z1025 u5 5),Z3875,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1584,Z2303⟩,⟨⟨Z529,Z3323,Z529,Z529⟩,⟨Z1181,Z3953,Z1181,Z1181⟩,Z1727,Z2422⟩,⟨⟨(R u70 Z679 70),Z3517,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R u91 Z1356 91),Z4025,(R u91 Z1356 91),(R u91 Z1356 91)⟩,(R u70 Z1940 70),(R (R Z2615 u52 52) u59 59)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z2814,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z895,Z3739,Z895,Z895⟩,⟨Z1508,Z4128,Z1508,Z1508⟩,Z2165⟩,⟨⟨(R u65 Z409 65),(R u121 Z2944 121),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u6 Z1063 6),Z3899,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1616,Z2334⟩,⟨⟨Z574,Z3378,Z574,Z574⟩,⟨Z1212,Z3971,Z1212,Z1212⟩,Z1763,(R u112 Z2483 112)⟩,⟨⟨(R u71 Z721 71),Z3581,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R u91 Z1402 91),(R Z4043 u53 53),(R u91 Z1402 91),(R u91 Z1402 91)⟩,(R u7 Z1974 7),Z2674⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2844,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z937,Z3780,Z937,Z937⟩,⟨Z1528,Z4152,Z1528,Z1528⟩,Z2197⟩,⟨⟨Z448,(R (R Z3179 u58 58) u64 64),Z448,Z448⟩,⟨(R u70 Z1102 70),Z3917,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u1 Z1650 1),Z2363⟩,⟨⟨Z609,Z3427,Z609,Z609⟩,⟨(R u121 (R u91 Z1258 91) 121),Z3989,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,(R (R Z1824 u44 44) u52 52),(R u121 Z2525 121)⟩,⟨⟨(R u112 Z775 112),Z3615,(R u112 Z775 112),(R u112 Z775 112)⟩,⟨Z1418,Z4061,Z1418,Z1418⟩,Z2011,Z2729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2771,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z832 65),Z3658,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1462,(R Z4097 u53 53),Z1462,Z1462⟩,(R u121 Z2093 121)⟩,⟨⟨(R u71 Z312 71),(R Z2883 u64 64),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z986,Z3833,Z986,Z986⟩,(R u91 Z1565 91),Z2265⟩,⟨⟨(R u91 Z503 91),Z3257,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R u71 Z1152 71),Z3939,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1698,(R u112 Z2409 112)⟩,⟨⟨(R u6 Z651 6),Z3491,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1309,Z4011,Z1309,Z1309⟩,Z1905,Z2579⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2796,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z872,Z3712,Z872,Z872⟩,⟨Z1488,Z4114,Z1488,Z1488⟩,(R (R Z2140 u44 44) u58 58)⟩,⟨⟨(R u1 Z377 1),(R Z2909 u128 128),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1035,Z3879,Z1035,Z1035⟩,Z1590,Z2309⟩,⟨⟨Z548,Z3328,Z548,Z548⟩,⟨Z1189,Z3957,Z1189,Z1189⟩,(R Z1743 u100 100),Z2434⟩,⟨⟨(R u7 Z694 7),Z3524,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R (R u91 Z1370 91) u123 123),(R Z4029 u60 60),(R (R u91 Z1370 91) u123 123),(R (R u91 Z1370 91) u123 123)⟩,(R u70 Z1947 70),(R Z2620 u59 59)⟩⟩,⟨⟨⟨(R u6 Z258 6),(R Z2829 u53 53),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z902,Z3749,Z902,Z902⟩,⟨Z1512,Z4133,Z1512,Z1512⟩,(R Z2169 u122 122)⟩,⟨⟨Z421,(R (R (R Z3100 u122 122) u123 123) u128 128),Z421,Z421⟩,⟨(R u6 Z1073 6),Z3903,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1625,Z2339⟩,⟨⟨Z578,Z3385,Z578,Z578⟩,⟨(R u57 Z1223 57),Z3975,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1786,(R (R u112 Z2487 112) u128 128)⟩,⟨⟨(R u71 Z729 71),Z3586,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R u91 Z1406 91),Z4047,(R u91 Z1406 91),(R u91 Z1406 91)⟩,Z1979,Z2680⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2849,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z951,Z3786,Z951,Z951⟩,⟨Z1532,Z4156,Z1532,Z1532⟩,Z2209⟩,⟨⟨Z454,(R (R Z3184 u58 58) u64 64),Z454,Z454⟩,⟨(R u7 Z1113 7),Z3921,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u1 Z1659 1),(R u112 Z2368 112)⟩,⟨⟨Z616,Z3436,Z616,Z616⟩,⟨Z1271,Z3993,Z1271,Z1271⟩,Z1863,(R u121 Z2532 121)⟩,⟨⟨Z786,Z3619,Z786,Z786⟩,⟨Z1427,Z4079,Z1427,Z1427⟩,(R Z2035 u48 48),Z2738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z2748 u125 125),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z802 1),Z3627,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1438,(R Z4085 u53 53),Z1438,Z1438⟩,(R Z2060 u100 100)⟩,⟨⟨(R u7 Z295 7),Z2856,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z963,Z3816,Z963,Z963⟩,⟨Z1538,(R Z4161 u53 53),Z1538,Z1538⟩,(R Z2220 u123 123)⟩,⟨⟨Z466,(R (R Z3209 u122 122) u125 125),Z466,Z466⟩,⟨(R u7 Z1124 7),Z3928,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u65 Z1676 65),Z2380⟩,⟨⟨(R Z627 u69 69),Z3445,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1283,Z3998,Z1283,Z1283⟩,Z1881,Z2551⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2783,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z845,Z3677,Z845,Z845⟩,⟨(R Z1476 u125 125),(R Z4102 u100 100),(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R u121 Z2104 121)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2889,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z998,Z3841,Z998,Z998⟩,(R u91 Z1571 91),Z2283⟩,⟨⟨(R u91 Z512 91),(R (R Z3263 u123 123) u125 125),(R u91 Z512 91),(R u91 Z512 91)⟩,⟨Z1163,Z3944,Z1163,Z1163⟩,Z1707,(R u112 Z2414 112)⟩,⟨⟨(R u70 Z667 70),Z3505,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1320 u122 122),Z4016,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u6 Z1921 6),(R Z2589 u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2803,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z880,Z3719,Z880,Z880⟩,⟨Z1494,(R Z4120 u60 60),Z1494,Z1494⟩,Z2147⟩,⟨⟨Z391,(R u57 Z2925 57),Z391,Z391⟩,⟨Z1045,Z3884,Z1045,Z1045⟩,(R Z1609 u64 64),Z2320⟩,⟨⟨Z554,Z3339,Z554,Z554⟩,⟨Z1196,Z3962,Z1196,Z1196⟩,Z1748,(R u112 Z2468 112)⟩,⟨⟨(R u7 Z703 7),Z3557,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1375,Z4035,Z1375,Z1375⟩,Z1958,Z2630⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2836,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z925,Z3765,Z925,Z925⟩,⟨Z1518,Z4138,Z1518,Z1518⟩,Z2188⟩,⟨⟨Z433,(R u57 Z3111 57),Z433,Z433⟩,⟨(R u70 Z1089 70),Z3908,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1636 u128 128),(R u112 Z2356 112)⟩,⟨⟨Z587,Z3410,Z587,Z587⟩,⟨(R Z1237 u27 27),Z3980,(R Z1237 u27 27),(R Z1237 u27 27)⟩,(R Z1797 u100 100),(R u57 Z2502 57)⟩,⟨⟨Z745,Z3596,Z745,Z745⟩,⟨(R u91 Z1411 91),Z4053,(R u91 Z1411 91),(R u91 Z1411 91)⟩,(R u71 Z1997 71),Z2691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2753,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z809 1),Z3641,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1452,Z4089,Z1452,Z1452⟩,(R u57 Z2072 57)⟩,⟨⟨(R u71 Z301 71),Z2862,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z975 u52 52),Z3825,(R Z975 u52 52),(R Z975 u52 52)⟩,⟨Z1550,(R Z4165 u60 60),Z1550,Z1550⟩,Z2252⟩,⟨⟨Z472,Z3231,Z472,Z472⟩,⟨(R u7 Z1130 7),Z3932,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u65 Z1684 65),Z2395⟩,⟨⟨(R u6 Z635 6),Z3462,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1293 u58 58),Z4004,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1889,(R (R Z2565 u52 52) u58 58)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2787,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z856,Z3689,Z856,Z856⟩,⟨(R Z1480 u125 125),(R Z4107 u100 100),(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2112⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2897,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1003,Z3868,Z1003,Z1003⟩,Z1576,Z2299⟩,⟨⟨Z522,Z3320,Z522,Z522⟩,⟨Z1174,Z3948,Z1174,Z1174⟩,Z1718,Z2419⟩,⟨⟨(R u70 Z674 70),Z3512,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u91 Z1351 91),Z4021,(R u91 Z1351 91),(R u91 Z1351 91)⟩,Z1926,Z2594⟩⟩,⟨⟨⟨Z161,Z2811,Z161,Z161⟩,⟨Z889,Z3733,Z889,Z889⟩,⟨Z1500,Z4125,Z1500,Z1500⟩,Z2158⟩,⟨⟨(R u65 Z403 65),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R Z1054 u69 69),Z3896,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1613 u64 64),(R Z2327 u125 125)⟩,⟨⟨Z565,Z3373,Z565,Z565⟩,⟨Z1204,Z3968,Z1204,Z1204⟩,Z1754,(R u112 Z2476 112)⟩,⟨⟨(R u71 Z714 71),Z3568,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1392,Z4039,Z1392,Z1392⟩,(R u7 Z1968 7),(R Z2644 u123 123)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2840,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z931,Z3775,Z931,Z931⟩,⟨Z1523,Z4149,Z1523,Z1523⟩,(R (R Z2194 u44 44) u59 59)⟩,⟨⟨Z442,(R u57 Z3124 57),Z442,Z442⟩,⟨(R u70 Z1097 70),Z3914,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1640,Z2360⟩,⟨⟨(R Z601 u5 5),Z3417,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u121 Z1252 121),Z3984,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R Z1821 u44 44),(R u121 Z2519 121)⟩,⟨⟨Z766,Z3611,Z766,Z766⟩,⟨Z1415,(R Z4058 u53 53),Z1415,Z1415⟩,(R u71 Z2003 71),(R Z2698 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2767,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z826 65),Z3653,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1457,Z4093,Z1457,Z1457⟩,(R u57 Z2080 57)⟩,⟨⟨(R u71 Z309 71),(R (R Z2880 u52 52) u64 64),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z979,Z3829,Z979,Z979⟩,Z1562,Z2259⟩,⟨⟨Z481,(R Z3235 u64 64),Z481,Z481⟩,⟨(R u71 Z1146 71),Z3936,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1694,Z2401⟩,⟨⟨(R u6 Z644 6),Z3470,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1297,Z4008,Z1297,Z1297⟩,(R Z1900 u69 69),Z2570⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2792,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z866,Z3707,Z866,Z866⟩,⟨Z1485,(R Z4111 u100 100),Z1485,Z1485⟩,Z2126⟩,⟨⟨(R u1 Z370 1),(R Z2906 u128 128),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3876,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1587,Z2304⟩,⟨⟨Z530,Z3324,Z530,Z530⟩,⟨Z1184,Z3954,Z1184,Z1184⟩,Z1736,Z2424⟩,⟨⟨Z682,Z3519,Z682,Z682⟩,⟨(R u91 Z1359 91),Z4026,(R u91 Z1359 91),(R u91 Z1359 91)⟩,(R u70 Z1941 70),(R (R Z2616 u52 52) u59 59)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2815,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z896,Z3742,Z896,Z896⟩,⟨Z1509,(R Z4129 u60 60),Z1509,Z1509⟩,(R Z2166 u122 122)⟩,⟨⟨(R u65 Z411 65),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1067 6),Z3900,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1618,Z2335⟩,⟨⟨Z575,Z3380,Z575,Z575⟩,⟨Z1213,Z3972,Z1213,Z1213⟩,Z1768,(R (R u112 Z2484 112) u128 128)⟩,⟨⟨(R u71 Z723 71),Z3582,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R u91 Z1403 91),Z4044,(R u91 Z1403 91),(R u91 Z1403 91)⟩,(R u7 Z1976 7),Z2675⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2845,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u91 Z939 91),Z3782,(R u91 Z939 91),(R u91 Z939 91)⟩,⟨Z1529,(R Z4153 u53 53),Z1529,Z1529⟩,Z2198⟩,⟨⟨Z450,(R (R Z3180 u58 58) u64 64),Z450,Z450⟩,⟨(R u70 Z1103 70),Z3918,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u1 Z1653 1),Z2365⟩,⟨⟨Z610,Z3432,Z610,Z610⟩,⟨(R u121 Z1260 121),Z3990,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R (R Z1825 u44 44) u52 52),(R u121 Z2528 121)⟩,⟨⟨(R u112 Z778 112),Z3616,(R u112 Z778 112),(R u112 Z778 112)⟩,⟨Z1419,Z4062,Z1419,Z1419⟩,Z2017,Z2730⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z2776 u53 53),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z834 65),Z3660,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1465,Z4098,Z1465,Z1465⟩,(R u121 Z2096 121)⟩,⟨⟨(R u71 Z313 71),(R (R Z2884 u52 52) u64 64),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z988,Z3835,Z988,Z988⟩,(R u91 Z1566 91),(R u112 Z2268 112)⟩,⟨⟨Z504,(R (R (R Z3258 u123 123) u125 125) u128 128),Z504,Z504⟩,⟨(R u71 Z1153 71),Z3940,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1699,(R u112 Z2410 112)⟩,⟨⟨(R u6 Z653 6),Z3495,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1312,Z4012,Z1312,Z1312⟩,(R u6 Z1912 6),Z2580⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2797,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z873,Z3713,Z873,Z873⟩,⟨Z1490,Z4116,Z1490,Z1490⟩,(R (R Z2141 u44 44) u58 58)⟩,⟨⟨(R u1 Z379 1),(R Z2910 u128 128),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1037,Z3880,Z1037,Z1037⟩,Z1592,Z2311⟩,⟨⟨(R Z550 u44 44),Z3331,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1190,Z3958,Z1190,Z1190⟩,Z1744,(R u112 Z2462 112)⟩,⟨⟨(R u7 Z695 7),Z3545,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R (R u91 Z1371 91) u123 123),Z4030,(R (R u91 Z1371 91) u123 123),(R (R u91 Z1371 91) u123 123)⟩,(R u70 Z1949 70),Z2623⟩⟩,⟨⟨⟨(R u6 Z259 6),(R Z2832 u53 53),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z905,Z3752,Z905,Z905⟩,⟨Z1513,Z4134,Z1513,Z1513⟩,Z2170⟩,⟨⟨Z424,(R (R (R Z3101 u122 122) u123 123) u128 128),Z424,Z424⟩,⟨(R u6 Z1074 6),Z3904,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1627,Z2346⟩,⟨⟨Z579,Z3386,Z579,Z579⟩,⟨(R u57 Z1225 57),Z3976,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1789,Z2488⟩,⟨⟨(R u71 Z730 71),Z3589,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R u91 Z1407 91),Z4049,(R u91 Z1407 91),(R u91 Z1407 91)⟩,(R u71 Z1988 71),Z2682⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2850,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z952,Z3787,Z952,Z952⟩,⟨Z1533,Z4157,Z1533,Z1533⟩,Z2211⟩,⟨⟨Z457,Z3204,Z457,Z457⟩,⟨(R u7 Z1116 7),Z3922,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1661,(R u112 Z2369 112)⟩,⟨⟨Z618,Z3437,Z618,Z618⟩,⟨Z1272,Z3994,Z1272,Z1272⟩,(R (R Z1875 u5 5) u53 53),Z2537⟩,⟨⟨Z792,Z3620,Z792,Z792⟩,⟨Z1428,Z4080,Z1428,Z1428⟩,(R u112 Z2039 112),Z2739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z2750 u125 125),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z804 1),Z3629,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1445,Z4086,Z1445,Z1445⟩,Z2064⟩,⟨⟨(R u7 Z296 7),Z2857,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z972,Z3817,Z972,Z972⟩,⟨Z1543,(R Z4162 u60 60),Z1543,Z1543⟩,(R Z2221 u123 123)⟩,⟨⟨Z468,(R (R Z3210 u122 122) u128 128),Z468,Z468⟩,⟨(R u7 Z1126 7),(R Z3929 u53 53),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u65 Z1679 65),Z2382⟩,⟨⟨(R Z628 u69 69),Z3446,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1290,Z4001,Z1290,Z1290⟩,Z1883,Z2560⟩⟩,⟨⟨⟨Z35,Z2784,Z35,Z35⟩,⟨Z847,Z3680,Z847,Z847⟩,⟨(R Z1477 u125 125),(R Z4103 u100 100),(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R u121 Z2106 121)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2891,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1000,Z3854,Z1000,Z1000⟩,(R u91 Z1572 91),Z2285⟩,⟨⟨Z513,Z3317,Z513,Z513⟩,⟨Z1168,Z3945,Z1168,Z1168⟩,Z1710,(R u112 Z2415 112)⟩,⟨⟨(R u70 Z668 70),Z3508,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1321 u122 122),Z4018,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1923 6),(R Z2591 u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2804,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z882,Z3721,Z882,Z882⟩,⟨Z1496,Z4121,Z1496,Z1496⟩,Z2148⟩,⟨⟨(R u65 Z396 65),(R u57 Z2926 57),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1048,Z3885,Z1048,Z1048⟩,(R Z1610 u64 64),(R Z2323 u125 125)⟩,⟨⟨Z556,Z3341,Z556,Z556⟩,⟨Z1198,Z3965,Z1198,Z1198⟩,Z1749,(R u112 Z2470 112)⟩,⟨⟨(R u7 Z704 7),Z3563,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1386,(R Z4036 u100 100),Z1386,Z1386⟩,(R u7 Z1962 7),Z2639⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2837,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u91 Z926 91),Z3767,(R u91 Z926 91),(R u91 Z926 91)⟩,⟨Z1519,Z4139,Z1519,Z1519⟩,(R (R Z2191 u44 44) u59 59)⟩,⟨⟨Z434,(R u57 Z3112 57),Z434,Z434⟩,⟨(R u70 Z1091 70),Z3911,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1637 u128 128),(R u112 Z2357 112)⟩,⟨⟨Z590,Z3412,Z590,Z590⟩,⟨(R u121 (R u91 Z1246 91) 121),Z3981,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,Z1800,(R u57 Z2503 57)⟩,⟨⟨Z751,Z3598,Z751,Z751⟩,⟨Z1412,Z4054,Z1412,Z1412⟩,(R u71 Z1999 71),(R Z2694 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2764,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z811 1),Z3644,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1453,(R Z4090 u100 100),Z1453,Z1453⟩,(R u57 Z2074 57)⟩,⟨⟨(R u71 Z302 71),Z2863,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z976 u52 52),Z3826,(R Z976 u52 52),(R Z976 u52 52)⟩,⟨(R Z1555 u27 27),(R Z4166 u60 60),(R Z1555 u27 27),(R Z1555 u27 27)⟩,Z2253⟩,⟨⟨Z473,(R (R Z3232 u59 59) u64 64),Z473,Z473⟩,⟨(R u71 Z1139 71),(R Z3933 u60 60),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u65 Z1685 65),Z2396⟩,⟨⟨(R u6 Z638 6),Z3463,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1294 u58 58),(R Z4005 u53 53),(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1890,(R Z2566 u58 58)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2788,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z858,Z3690,Z858,Z858⟩,⟨Z1481,(R (R Z4108 u53 53) u100 100),Z1481,Z1481⟩,Z2117⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2898,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1004,Z3873,Z1004,Z1004⟩,(R u91 Z1578 91),Z2301⟩,⟨⟨Z527,Z3321,Z527,Z527⟩,⟨Z1176,Z3951,Z1176,Z1176⟩,Z1724,Z2420⟩,⟨⟨(R u70 Z676 70),Z3514,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u91 Z1353 91),Z4022,(R u91 Z1353 91),(R u91 Z1353 91)⟩,(R u70 Z1935 70),Z2606⟩⟩,⟨⟨⟨Z162,Z2812,Z162,Z162⟩,⟨Z892,Z3735,Z892,Z892⟩,⟨Z1502,Z4126,Z1502,Z1502⟩,Z2161⟩,⟨⟨(R u65 Z405 65),(R u121 Z2942 121),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1056 u69 69),Z3897,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1614,(R Z2328 u125 125)⟩,⟨⟨Z568,Z3375,Z568,Z568⟩,⟨Z1207,(R Z3969 u53 53),Z1207,Z1207⟩,Z1758,(R u112 Z2479 112)⟩,⟨⟨(R u71 Z717 71),Z3569,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R (R Z1399 u27 27) u60 60),Z4041,(R (R Z1399 u27 27) u60 60),(R (R Z1399 u27 27) u60 60)⟩,(R u7 Z1971 7),(R Z2645 u123 123)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2841,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u91 Z933 91),Z3776,(R u91 Z933 91),(R u91 Z933 91)⟩,⟨Z1525,(R Z4150 u60 60),Z1525,Z1525⟩,(R (R Z2195 u44 44) u59 59)⟩,⟨⟨Z443,Z3158,Z443,Z443⟩,⟨(R u70 Z1099 70),(R Z3915 u100 100),(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u1 Z1644 1),Z2361⟩,⟨⟨(R Z602 u5 5),Z3422,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u121 (R u91 Z1255 91) 121),Z3987,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,(R Z1822 u52 52),(R u121 Z2522 121)⟩,⟨⟨(R u112 Z769 112),Z3613,(R u112 Z769 112),(R u112 Z769 112)⟩,⟨Z1416,Z4059,Z1416,Z1416⟩,(R u71 Z2004 71),(R Z2699 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2768,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z828 65),Z3654,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1459,Z4095,Z1459,Z1459⟩,(R u57 Z2081 57)⟩,⟨⟨(R u71 Z310 71),(R (R Z2881 u52 52) u64 64),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z981,Z3830,Z981,Z981⟩,Z1563,(R u112 Z2261 112)⟩,⟨⟨(R Z495 u27 27),(R (R Z3236 u59 59) u64 64),(R Z495 u27 27),(R Z495 u27 27)⟩,⟨(R u71 Z1148 71),Z3937,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1695,(R Z2404 u48 48)⟩,⟨⟨(R u6 Z648 6),Z3472,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1306,(R Z4009 u60 60),Z1306,Z1306⟩,(R Z1901 u69 69),Z2571⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2793,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z868,Z3708,Z868,Z868⟩,⟨Z1486,(R Z4112 u100 100),Z1486,Z1486⟩,Z2135⟩,⟨⟨(R u1 Z373 1),(R Z2907 u128 128),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1032,Z3877,Z1032,Z1032⟩,Z1588,Z2306⟩,⟨⟨Z532,Z3325,Z532,Z532⟩,⟨Z1186,(R Z3955 u100 100),Z1186,Z1186⟩,(R Z1741 u100 100),Z2425⟩,⟨⟨Z686,Z3521,Z686,Z686⟩,⟨(R u91 Z1360 91),(R Z4027 u53 53),(R u91 Z1360 91),(R u91 Z1360 91)⟩,(R u70 Z1944 70),(R (R Z2618 u52 52) u59 59)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2823,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z897,Z3743,Z897,Z897⟩,⟨Z1510,Z4130,Z1510,Z1510⟩,(R Z2167 u122 122)⟩,⟨⟨(R u65 Z412 65),Z3098,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u6 Z1069 6),Z3901,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1621,Z2336⟩,⟨⟨Z576,Z3382,Z576,Z576⟩,⟨Z1214,(R Z3973 u60 60),Z1214,Z1214⟩,Z1783,(R (R u112 Z2485 112) u128 128)⟩,⟨⟨(R u71 Z726 71),Z3583,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R u91 Z1404 91),(R Z4045 u60 60),(R u91 Z1404 91),(R u91 Z1404 91)⟩,(R u7 Z1977 7),Z2677⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2846,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u91 Z942 91),Z3783,(R u91 Z942 91),(R u91 Z942 91)⟩,⟨Z1530,Z4154,Z1530,Z1530⟩,Z2200⟩,⟨⟨Z451,(R (R Z3181 u58 58) u64 64),Z451,Z451⟩,⟨Z1105,Z3919,Z1105,Z1105⟩,(R u1 Z1655 1),(R u112 Z2366 112)⟩,⟨⟨Z612,Z3433,Z612,Z612⟩,⟨(R u121 Z1261 121),(R Z3991 u100 100),(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1852,(R u121 Z2529 121)⟩,⟨⟨(R u112 Z781 112),Z3617,(R u112 Z781 112),(R u112 Z781 112)⟩,⟨Z1420,Z4077,Z1420,Z1420⟩,Z2023,Z2732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2780,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z835 65),Z3661,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1466,(R Z4099 u60 60),Z1466,Z1466⟩,(R u121 Z2098 121)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R Z2885 u52 52) u64 64),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z990,Z3837,Z990,Z990⟩,(R u91 Z1567 91),(R Z2273 u100 100)⟩,⟨⟨(R u91 Z506 91),(R (R (R Z3259 u123 123) u125 125) u128 128),(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R u71 Z1155 71),Z3941,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1701,(R u112 Z2411 112)⟩,⟨⟨Z656,Z3500,Z656,Z656⟩,⟨(R Z1317 u122 122),Z4013,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u6 Z1915 6),Z2583⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2800,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z875,Z3715,Z875,Z875⟩,⟨Z1491,Z4117,Z1491,Z1491⟩,(R Z2142 u58 58)⟩,⟨⟨(R u1 Z383 1),(R Z2911 u128 128),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1039,Z3881,Z1039,Z1039⟩,Z1595,Z2313⟩,⟨⟨(R Z551 u44 44),Z3333,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1191,Z3959,Z1191,Z1191⟩,(R Z1745 u100 100),(R u112 Z2463 112)⟩,⟨⟨(R u7 Z697 7),Z3546,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R (R u91 Z1372 91) u123 123),Z4031,(R (R u91 Z1372 91) u123 123),(R (R u91 Z1372 91) u123 123)⟩,(R u70 Z1950 70),Z2624⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2833,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z911,Z3756,Z911,Z911⟩,⟨Z1514,(R Z4135 u53 53),Z1514,Z1514⟩,Z2181⟩,⟨⟨Z425,(R (R Z3102 u122 122) u123 123),Z425,Z425⟩,⟨(R u6 Z1076 6),Z3905,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1630,Z2348⟩,⟨⟨Z580,Z3388,Z580,Z580⟩,⟨(R u57 Z1226 57),Z3977,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1794 u100 100),(R u57 Z2490 57)⟩,⟨⟨(R u71 Z732 71),Z3591,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R u91 Z1408 91),Z4050,(R u91 Z1408 91),(R u91 Z1408 91)⟩,(R u71 Z1991 71),Z2684⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2853,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z953,Z3789,Z953,Z953⟩,⟨Z1534,(R Z4158 u53 53),Z1534,Z1534⟩,Z2214⟩,⟨⟨Z459,(R (R (R Z3205 u122 122) u125 125) u128 128),Z459,Z459⟩,⟨(R u7 Z1118 7),Z3925,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u65 Z1670 65),(R u112 Z2371 112)⟩,⟨⟨Z619,Z3439,Z619,Z619⟩,⟨Z1274,Z3995,Z1274,Z1274⟩,(R (R Z1876 u5 5) u53 53),Z2541⟩,⟨⟨(R u1 Z795 1),Z3621,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1431,Z4081,Z1431,Z1431⟩,Z2040,Z2742⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z2751 u125 125),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z806 1),Z3633,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1450,(R Z4087 u60 60),Z1450,Z1450⟩,(R u57 Z2067 57)⟩,⟨⟨(R u7 Z297 7),Z2858,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z973 u52 52),Z3823,(R Z973 u52 52),(R Z973 u52 52)⟩,⟨Z1544,Z4163,Z1544,Z1544⟩,(R Z2222 u123 123)⟩,⟨⟨Z469,Z3211,Z469,Z469⟩,⟨(R u7 Z1127 7),(R Z3930 u53 53),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u65 Z1681 65),Z2393⟩,⟨⟨(R Z631 u69 69),Z3451,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R Z1291 u58 58),Z4002,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1884,(R (R Z2562 u52 52) u58 58)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2785,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z849,Z3683,Z849,Z849⟩,⟨(R Z1478 u125 125),(R Z4104 u100 100),(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R u121 Z2107 121)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2892,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1001,Z3861,Z1001,Z1001⟩,(R u91 Z1573 91),Z2289⟩,⟨⟨(R u91 Z516 91),Z3318,(R u91 Z516 91),(R u91 Z516 91)⟩,⟨Z1170,Z3946,Z1170,Z1170⟩,Z1715,(R u112 Z2416 112)⟩,⟨⟨(R u70 Z670 70),Z3509,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u91 Z1349 91),Z4019,(R u91 Z1349 91),(R u91 Z1349 91)⟩,(R u6 Z1924 6),(R Z2592 u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2805,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z884,Z3722,Z884,Z884⟩,⟨Z1497,Z4122,Z1497,Z1497⟩,Z2154⟩,⟨⟨(R u65 Z399 65),(R u57 Z2927 57),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1051 u69 69),Z3886,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1611 u64 64),(R Z2325 u125 125)⟩,⟨⟨Z557,Z3352,Z557,Z557⟩,⟨Z1200,Z3966,Z1200,Z1200⟩,Z1751,(R u112 Z2472 112)⟩,⟨⟨(R u7 Z706 7),Z3564,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1387,Z4037,Z1387,Z1387⟩,(R u7 Z1965 7),(R Z2641 u123 123)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2838,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z928,Z3769,Z928,Z928⟩,⟨Z1520,Z4147,Z1520,Z1520⟩,(R Z2192 u44 44)⟩,⟨⟨Z437,(R u57 Z3117 57),Z437,Z437⟩,⟨(R u70 Z1093 70),Z3912,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1638 u128 128),(R u112 Z2358 112)⟩,⟨⟨Z596,Z3413,Z596,Z596⟩,⟨(R u121 Z1249 121),Z3982,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1806,(R Z2511 u53 53)⟩,⟨⟨(R Z761 u48 48),Z3602,(R Z761 u48 48),(R Z761 u48 48)⟩,⟨Z1413,Z4056,Z1413,Z1413⟩,(R u71 Z2000 71),(R Z2696 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2765,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z821 65),Z3645,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1454,Z4091,Z1454,Z1454⟩,(R u57 Z2076 57)⟩,⟨⟨(R u71 Z303 71),Z2869,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z977 u52 52),Z3827,(R Z977 u52 52),(R Z977 u52 52)⟩,⟨(R Z1560 u27 27),Z4167,(R Z1560 u27 27),(R Z1560 u27 27)⟩,(R u112 Z2255 112)⟩,⟨⟨Z474,(R (R Z3233 u59 59) u64 64),Z474,Z474⟩,⟨(R u71 Z1142 71),(R Z3934 u60 60),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1687,Z2398⟩,⟨⟨(R u6 Z641 6),Z3467,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1295 u58 58),(R Z4006 u53 53),(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1892,(R (R Z2567 u52 52) u58 58)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2790,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z860,Z3691,Z860,Z860⟩,⟨Z1482,(R Z4109 u100 100),Z1482,Z1482⟩,Z2122⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2901,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1015,Z3874,Z1015,Z1015⟩,(R u91 Z1579 91),Z2302⟩,⟨⟨Z528,Z3322,Z528,Z528⟩,⟨Z1178,Z3952,Z1178,Z1178⟩,Z1725,Z2421⟩,⟨⟨(R u70 Z677 70),Z3515,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u91 Z1354 91),Z4023,(R u91 Z1354 91),(R u91 Z1354 91)⟩,(R u70 Z1938 70),Z2607⟩⟩,⟨⟨⟨(R Z189 u100 100),Z2813,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z894,Z3737,Z894,Z894⟩,⟨Z1506,(R Z4127 u53 53),Z1506,Z1506⟩,(R Z2164 u122 122)⟩,⟨⟨(R u65 Z408 65),(R u121 Z2943 121),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1057,Z3898,Z1057,Z1057⟩,Z1615,Z2329⟩,⟨⟨Z569,Z3376,Z569,Z569⟩,⟨Z1210,(R Z3970 u53 53),Z1210,Z1210⟩,Z1760,(R (R u112 Z2482 112) u128 128)⟩,⟨⟨(R u71 Z720 71),Z3570,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R (R Z1400 u27 27) u60 60),Z4042,(R (R Z1400 u27 27) u60 60),(R (R Z1400 u27 27) u60 60)⟩,(R u7 Z1973 7),(R Z2646 u123 123)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2843,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u91 Z935 91),Z3778,(R u91 Z935 91),(R u91 Z935 91)⟩,⟨Z1526,Z4151,Z1526,Z1526⟩,(R Z2196 u59 59)⟩,⟨⟨Z446,Z3178,Z446,Z446⟩,⟨(R u70 Z1100 70),(R Z3916 u100 100),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u1 Z1647 1),Z2362⟩,⟨⟨Z607,Z3424,Z607,Z607⟩,⟨(R u121 (R u91 Z1257 91) 121),Z3988,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,(R (R Z1823 u44 44) u52 52),(R u121 Z2523 121)⟩,⟨⟨(R u112 Z772 112),Z3614,(R u112 Z772 112),(R u112 Z772 112)⟩,⟨Z1417,(R Z4060 u60 60),Z1417,Z1417⟩,Z2005,Z2727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2770,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z830 65),Z3656,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1460,Z4096,Z1460,Z1460⟩,(R u57 Z2083 57)⟩,⟨⟨(R u71 Z311 71),(R Z2882 u52 52),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z984,Z3831,Z984,Z984⟩,Z1564,(R u112 Z2262 112)⟩,⟨⟨(R Z500 u27 27),(R Z3237 u59 59),(R Z500 u27 27),(R Z500 u27 27)⟩,⟨(R u71 Z1150 71),Z3938,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1696,(R Z2406 u48 48)⟩,⟨⟨(R u6 Z650 6),Z3488,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1307,(R Z4010 u60 60),Z1307,Z1307⟩,(R Z1902 u69 69),Z2573⟩⟩,⟨⟨⟨Z88,Z2794,Z88,Z88⟩,⟨Z870,Z3710,Z870,Z870⟩,⟨Z1487,Z4113,Z1487,Z1487⟩,(R (R Z2138 u44 44) u58 58)⟩,⟨⟨(R u1 Z376 1),Z2908,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1034,Z3878,Z1034,Z1034⟩,Z1589,Z2307⟩,⟨⟨Z533,Z3327,Z533,Z533⟩,⟨Z1187,(R Z3956 u100 100),Z1187,Z1187⟩,(R Z1742 u100 100),Z2427⟩,⟨⟨(R u7 Z688 7),Z3522,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R u91 Z1365 91),Z4028,(R u91 Z1365 91),(R u91 Z1365 91)⟩,(R u70 Z1946 70),(R (R Z2619 u52 52) u59 59)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2824,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z898,Z3746,Z898,Z898⟩,⟨Z1511,Z4131,Z1511,Z1511⟩,(R Z2168 u122 122)⟩,⟨⟨Z417,(R (R (R Z3099 u122 122) u123 123) u128 128),Z417,Z417⟩,⟨(R u6 Z1071 6),Z3902,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1624,Z2337⟩,⟨⟨Z577,Z3384,Z577,Z577⟩,⟨Z1216,(R Z3974 u60 60),Z1216,Z1216⟩,Z1784,(R (R u112 Z2486 112) u128 128)⟩,⟨⟨(R u71 Z727 71),Z3585,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R u91 Z1405 91),Z4046,(R u91 Z1405 91),(R u91 Z1405 91)⟩,(R u7 Z1978 7),Z2678⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2847,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z947,Z3784,Z947,Z947⟩,⟨Z1531,(R Z4155 u60 60),Z1531,Z1531⟩,Z2207⟩,⟨⟨Z453,(R Z3183 u58 58),Z453,Z453⟩,⟨Z1110,Z3920,Z1110,Z1110⟩,(R u1 Z1656 1),(R u112 Z2367 112)⟩,⟨⟨Z613,Z3434,Z613,Z613⟩,⟨Z1269,(R Z3992 u100 100),Z1269,Z1269⟩,Z1857,(R u121 Z2531 121)⟩,⟨⟨(R u112 Z784 112),Z3618,(R u112 Z784 112),(R u112 Z784 112)⟩,⟨Z1421,(R Z4078 u100 100),Z1421,Z1421⟩,(R Z2033 u48 48),Z2736⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2781,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z837 65),Z3663,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1468,Z4100,Z1468,Z1468⟩,(R u121 Z2100 121)⟩,⟨⟨Z315,Z2886,Z315,Z315⟩,⟨Z992,Z3839,Z992,Z992⟩,Z1569,Z2276⟩,⟨⟨Z507,(R (R (R Z3260 u123 123) u125 125) u128 128),Z507,Z507⟩,⟨(R u71 Z1156 71),Z3942,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1704,(R u112 Z2412 112)⟩,⟨⟨(R u70 Z661 70),Z3501,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1318 u122 122),Z4014,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u6 Z1918 6),Z2586⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2801,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z876,Z3716,Z876,Z876⟩,⟨Z1492,(R Z4118 u53 53),Z1492,Z1492⟩,(R (R Z2143 u44 44) u58 58)⟩,⟨⟨(R u1 Z385 1),(R u57 Z2923 57),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1041,Z3882,Z1041,Z1041⟩,Z1601,Z2315⟩,⟨⟨(R Z552 u44 44),Z3335,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1193,Z3960,Z1193,Z1193⟩,Z1746,(R u112 Z2465 112)⟩,⟨⟨(R u7 Z700 7),Z3547,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R (R u91 Z1373 91) u123 123),Z4032,(R (R u91 Z1373 91) u123 123),(R (R u91 Z1373 91) u123 123)⟩,(R u70 Z1951 70),Z2626⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2834,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z919 u27 27),Z3757,(R Z919 u27 27),(R Z919 u27 27)⟩,⟨Z1516,Z4136,Z1516,Z1516⟩,Z2183⟩,⟨⟨Z428,(R (R Z3104 u122 122) u128 128),Z428,Z428⟩,⟨(R u6 Z1077 6),Z3906,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1634,(R Z2351 u48 48)⟩,⟨⟨Z583,Z3390,Z583,Z583⟩,⟨(R u57 Z1234 57),Z3978,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1795 u100 100),(R u57 Z2496 57)⟩,⟨⟨Z735,Z3593,Z735,Z735⟩,⟨(R u91 Z1409 91),(R Z4051 u100 100),(R u91 Z1409 91),(R u91 Z1409 91)⟩,(R u71 Z1993 71),Z2686⟩⟩,⟨⟨⟨(R u7 Z293 7),Z2854,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z954,Z3791,Z954,Z954⟩,⟨Z1536,(R (R Z4159 u53 53) u60 60),Z1536,Z1536⟩,(R Z2217 u123 123)⟩,⟨⟨Z460,(R (R (R Z3206 u122 122) u125 125) u128 128),Z460,Z460⟩,⟨(R u7 Z1120 7),Z3926,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u65 Z1673 65),Z2372⟩,⟨⟨Z622,Z3441,Z622,Z622⟩,⟨Z1275,Z3996,Z1275,Z1275⟩,Z1879,Z2547⟩,⟨⟨(R u1 Z798 1),Z3623,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1434,Z4083,Z1434,Z1434⟩,(R u112 Z2045 112),Z2745⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)

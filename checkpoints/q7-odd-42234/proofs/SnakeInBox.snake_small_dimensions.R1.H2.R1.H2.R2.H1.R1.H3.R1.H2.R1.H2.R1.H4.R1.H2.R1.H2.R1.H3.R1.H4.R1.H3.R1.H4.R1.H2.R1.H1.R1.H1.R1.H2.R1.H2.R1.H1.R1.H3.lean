import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2314775 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3162439) (lf 155653) (lf 155653)) (node (lf 101716168335497) (lf 136353669906516) (lf 101716168335497) (lf 101716168335497)) (lf 8486430125394151096454) (lf 130857723322538)) (node (node (lf 1302663) (lf 3441009) (lf 1302663) (lf 1302663)) (lf 3288719405) (lf 7449731143) (lf 7449976913)) (node (node (lf 84122774184073) (lf 15436128358) (lf 84122774184073) (lf 84122774184073)) (lf 1564827) (lf 136903762043081) (lf 140203706269886)) (node (node (lf 4362346521) (lf 16912449553) (lf 4362346521) (lf 4362346521)) (lf 9445602264933595480224) (lf 59930162520101) (lf 3178785))) (node (node (node (lf 1351813) (lf 3391829) (lf 1351813) (lf 1351813)) (node (lf 58826892337187) (lf 126459138850916) (lf 58826892337187) (lf 58826892337187)) (lf 119310502109321) (lf 7315693613)) (node (node (lf 1543675923) (lf 3473785) (lf 1543675923) (lf 1543675923)) (lf 4093943829) (lf 5436448841) (lf 25233924152)) (node (node (lf 7969822190145161560200) (lf 442375) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 16980091037) (lf 12765696388194831515674) (lf 3293443)) (node (node (lf 1351717) (lf 139648178307096) (lf 1351717) (lf 1351717)) (lf 55530236715075) (lf 1062977070777794724) (lf 3375401))) (node (node (node (lf 110512261243017) (lf 3342685) (lf 110512261243017) (lf 110512261243017)) (lf 11879686315) (lf 129206375243971) (lf 1135037413930401964)) (node (node (lf 85772108734596) (lf 3359103) (lf 85772108734596) (lf 85772108734596)) (lf 3825655833) (lf 6107586579) (lf 8389615707)) (node (node (lf 499741) (lf 15704342535) (lf 499741) (lf 499741)) (lf 12953575583) (lf 696349) (lf 3260685)) (node (node (lf 30239321546787) (lf 14362001462) (lf 30239321546787) (lf 30239321546787)) (lf 125907840344261) (lf 127558852591782) (lf 3391797))) (node (node (node (lf 1417349) (lf 3359079) (lf 1417349) (lf 1417349)) (lf 4228243499) (lf 630853) (lf 69826438324271)) (node (node (lf 86871620378758) (lf 11275378728) (lf 86871620378758) (lf 86871620378758)) (lf 66524816023577) (lf 188022327492678) (lf 2089087)) (node (node (lf 12819112095) (lf 13422362641) (lf 12819112095) (lf 12819112095)) (lf 11806208975238511067168) (lf 1144036915530023070) (lf 3277077)) (node (node (lf 22542605918217) (lf 138551351017536) (lf 22542605918217) (lf 22542605918217)) (lf 56630687883331) (lf 1117020816129196200) (lf 3211583)))) (node (node (node (node (lf 548899) (lf 3375433) (lf 548899) (lf 548899)) (node (lf 128104984289445) (lf 125358687682646) (lf 128104984289445) (lf 128104984289445)) (lf 44535120453701) (lf 1941613)) (node (node (lf 1695903) (lf 3539313) (lf 1695903) (lf 1695903)) (lf 3288703017) (lf 16040730831) (lf 202317522370640)) (node (node (lf 101715094462601) (lf 16644087928) (lf 101715094462601) (lf 101715094462601)) (lf 1548349) (lf 119311307448473) (lf 141304224751809)) (node (node (lf 106113677910169) (lf 92369177608216) (lf 106113677910169) (lf 106113677910169)) (lf 4765294659) (lf 1603340847750594596) (lf 3391779))) (node (node (node (lf 188423) (lf 3539285) (lf 188423) (lf 188423)) (node (lf 15772000427) (lf 139653278580836) (lf 15772000427) (lf 15772000427)) (lf 7969930299079227113608) (lf 68726792429613)) (node (node (lf 5570224147) (lf 3187075) (lf 5570224147) (lf 5570224147)) (lf 169328549068820) (lf 114912858317001) (lf 25233924152)) (node (node (lf 1270064574955225115) (lf 13422362631) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 1564735) (lf 14698496154) (lf 3449251)) (node (node (lf 55528357404707) (lf 116559507521576) (lf 55528357404707) (lf 55528357404707)) (lf 55531042054213) (lf 56631493189671) (lf 3506473))) (node (node (node (lf 237585) (lf 3440993) (lf 237585) (lf 237585)) (lf 12685025453) (lf 129207314800843) (lf 8523735147)) (node (node (lf 30238247673875) (lf 3473791) (lf 30238247673875) (lf 30238247673875)) (lf 66524816023607) (lf 46734814781461) (lf 13946306041455445885018)) (node (node (lf 10805813397) (lf 16912449543) (lf 10805813397) (lf 10805813397)) (lf 17114325167) (lf 8389304349) (lf 3211535)) (node (node (lf 56628540153895) (lf 15704342582) (lf 56628540153895) (lf 56628540153895)) (lf 8412634141899923931268) (lf 128108608659657) (lf 3522869))) (node (node (node (lf 1679533) (lf 3506535) (lf 1679533) (lf 1679533)) (lf 11879702699) (lf 13758980293) (lf 140203773485287)) (node (node (lf 1253401) (lf 12885991488) (lf 1253401) (lf 1253401)) (lf 136902151184537) (lf 1540278906820018198) (lf 210015244730430)) (node (node (lf 14966579355) (lf 14362001425) (lf 14966579355) (lf 14966579355)) (lf 141300197744817) (lf 6913040483) (lf 3277079)) (node (node (lf 31339370061833) (lf 119860189937736) (lf 31339370061833) (lf 31339370061833)) (lf 98531217821735768159698950) (lf 67627415085163) (lf 3350935)))) (node (node (node (node (lf 13020217476) (lf 3490121) (lf 13020217476) (lf 13020217476)) (node (lf 128105521160329) (lf 138552827412566) (lf 128105521160329) (lf 128105521160329)) (lf 1477220814650114056) (lf 7315742765)) (node (node (lf 139273) (lf 3473779) (lf 139273) (lf 139273)) (lf 97318524526761) (lf 14966972615) (lf 202317522141232)) (node (node (lf 101715094446217) (lf 17046741118) (lf 101715094446217) (lf 101715094446217)) (lf 68723839311917) (lf 977398781112287384) (lf 141304157634752)) (node (node (lf 864779649745617040) (lf 116558433779736) (lf 864779649745617040) (lf 864779649745617040)) (lf 5033746499) (lf 130307766132933) (lf 3195173))) (node (node (node (lf 1237127) (lf 3473751) (lf 1237127) (lf 1237127)) (node (lf 3288703019) (lf 139653412798566) (lf 3288703019) (lf 3288703019)) (lf 8560262142083443753096) (lf 130307900350637)) (node (node (lf 1946329107) (lf 3342715) (lf 1946329107) (lf 1946329107)) (lf 1396149973103861798) (lf 5839167571) (lf 136904835801273)) (node (node (lf 119857371906203) (lf 14362001415) (lf 119857371906203) (lf 119857371906203)) (lf 69823350956079) (lf 1024091) (lf 3383707)) (node (node (lf 6778331173) (lf 126455112319016) (lf 6778331173) (lf 6778331173)) (lf 97926681115943859833552900) (lf 1612345298024710182) (lf 3244331))) (node (node (node (lf 368669) (lf 3539297) (lf 368669) (lf 368669)) (lf 15906349229) (lf 1053962173398221003) (lf 7449927759)) (node (node (lf 47832447000599) (lf 1089543) (lf 47832447000599) (lf 47832447000599)) (lf 4362543145) (lf 14497259716) (lf 1711436586065690684)) (node (node (lf 1302559) (lf 10200743953) (lf 1302559) (lf 1302559)) (lf 35738356260913) (lf 122610245099679) (lf 3326223)) (node (node (lf 88858040197222780681601030) (lf 109964048269376) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1630279) (lf 128108608430249) (lf 3473719))) (node (node (node (lf 647185) (lf 3441003) (lf 647185) (lf 647185)) (lf 11745452199) (lf 15906480325) (lf 140203773485231)) (node (node (lf 18143619751945) (lf 14228168788) (lf 18143619751945) (lf 18143619751945)) (lf 136352328261784) (lf 122060287959238) (lf 141304358887647)) (node (node (lf 8191210140627843104918) (lf 15301640209) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 141300197728433) (lf 7181492323) (lf 3473689)) (node (node (lf 10920724719606218145800) (lf 136352864600136) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 118211393167559) (lf 109412288176133265261412394) (lf 3473729)))) (node (node (node (node (lf 303109) (lf 3293515) (lf 303109) (lf 303109)) (node (lf 8560118005452542083208) (lf 128657491050586) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 128106595147973) (lf 68726792478797)) (node (node (lf 1187977) (lf 3375481) (lf 1187977) (lf 1187977)) (lf 797232803100295312) (lf 1712209) (lf 811091)) (node (node (lf 7969714099905612644488) (lf 10200743943) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12953559213) (lf 1794139) (lf 3219847)) (node (node (lf 6644080675) (lf 126454038577176) (lf 6644080675) (lf 6644080675)) (lf 13624713411) (lf 129757943210148) (lf 3162407))) (node (node (node (lf 40134926082057) (lf 3440987) (lf 40134926082057) (lf 40134926082057)) (node (lf 7315267629) (lf 138555109113976) (lf 7315267629) (lf 7315267629)) (lf 58829979607107) (lf 139104127590573)) (node (node (lf 5704458261) (lf 3441021) (lf 5704458261) (lf 5704458261)) (lf 1396149973036613654) (lf 6107619411) (lf 136904768684216)) (node (node (lf 4093911069) (lf 15301640199) (lf 4093911069) (lf 4093911069)) (lf 11732417495893667069982) (lf 6107602973) (lf 3326217)) (node (node (lf 94569275629700) (lf 139649252048936) (lf 94569275629700) (lf 94569275629700)) (lf 117111747289283) (lf 128108608413863) (lf 3244337))) (node (node (node (lf 1286289) (lf 3424613) (lf 1286289) (lf 1286289)) (lf 3288719399) (lf 7315497035) (lf 69826438324327)) (node (node (lf 47832447049751) (lf 1187973) (lf 47832447049751) (lf 47832447049751)) (lf 8120639529) (lf 14295793812) (lf 17181941948)) (node (node (lf 4228112407) (lf 442385) (lf 4228112407) (lf 4228112407)) (lf 35738221944865) (lf 140202699579551) (lf 3522835)) (node (node (lf 126455112851590) (lf 125357211287616) (lf 126455112851590) (lf 126455112851590)) (lf 56630151028807) (lf 136904835670185) (lf 3195197))) (node (node (node (lf 9961593105864873607174) (lf 3285391) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040452263) (lf 5436465223) (lf 1144045712696983726)) (node (node (lf 10330428896601853558792) (lf 14630821978) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1548459) (lf 122060220711062) (lf 140754603065566)) (node (node (lf 4362346527) (lf 15704342545) (lf 4362346527) (lf 4362346527)) (lf 141300197630113) (lf 7181459491) (lf 3195163)) (node (node (lf 92919941079177) (lf 119860995244116) (lf 92919941079177) (lf 92919941079177)) (lf 127007486173379) (lf 131407546245291) (lf 3195205))))) (node (node (node (node (node (lf 286725) (lf 3211591) (lf 286725) (lf 286725)) (node (lf 128105521160359) (lf 138552693194836) (lf 128105521160359) (lf 128105521160359)) (lf 8486466157489772093574) (lf 1071986469458493610)) (node (node (lf 1433735) (lf 3457393) (lf 1433735) (lf 1433735)) (lf 3288719401) (lf 14027448523) (lf 7449976881)) (node (node (lf 101715094462613) (lf 15704342533) (lf 101715094462613) (lf 101715094462613)) (lf 12819194011) (lf 119311441666201) (lf 141304359002361)) (node (node (lf 87045020344130017658339344) (lf 16912621692) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 9445602264933327044768) (lf 55531981545509) (lf 3211553))) (node (node (node (lf 1613957) (lf 3424597) (lf 1613957) (lf 1613957)) (node (lf 1342097980676988962) (lf 128658162139236) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 128107668971721) (lf 8389501005)) (node (node (lf 1812111379) (lf 3506553) (lf 1812111379) (lf 1812111379)) (lf 1387141674337337364) (lf 5436448841) (lf 25233924152)) (node (node (lf 1269787) (lf 1105974) (lf 1269787) (lf 1269787)) (lf 139101174472877) (lf 122610245001371) (lf 3326211)) (node (node (lf 2751766563) (lf 11274731560) (lf 2751766563) (lf 2751766563)) (lf 55530505150531) (lf 1892455) (lf 3408169))) (node (node (node (lf 6198790635083801870468) (lf 3318163) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11611234469) (lf 129207314784459) (lf 1135037413527748780)) (node (node (lf 116558434312324) (lf 3383707) (lf 116558434312324) (lf 116558434312324)) (lf 8120639543) (lf 102157552558725185994768402) (lf 8523833451)) (node (node (lf 10805813403) (lf 15704580202) (lf 10805813403) (lf 10805813403)) (lf 17114341567) (lf 1024077) (lf 3293453)) (node (node (lf 56627600613411) (lf 14630469686) (lf 56627600613411) (lf 56627600613411)) (lf 125908377215173) (lf 1071984270166769830) (lf 3424565))) (node (node (node (lf 1679493) (lf 3408231) (lf 1679493) (lf 1679493)) (lf 4228243495) (lf 7315497029) (lf 69826438291535)) (node (node (lf 117657945956486) (lf 442373) (lf 117657945956486) (lf 117657945956486)) (lf 66524279021593) (lf 188022327492630) (lf 69827243663423)) (node (node (lf 14966595743) (lf 13422960712) (lf 14966595743) (lf 14966595743)) (lf 11806208974138999439392) (lf 1144036915261587614) (lf 3162391)) (node (node (lf 26940786663433) (lf 139650862661696) (lf 26940786663433) (lf 26940786663433)) (lf 56630687948871) (lf 1117020815994978472) (lf 3244351)))) (node (node (node (node (lf 9518817198302440767492) (lf 3408201) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 128105521160357) (lf 126458199326806) (lf 128105521160357) (lf 128105521160357)) (lf 44535120437257) (lf 7315742821)) (node (node (lf 1695919) (lf 3359091) (lf 1695919) (lf 1695919)) (lf 4362477613) (lf 13893198023) (lf 202317522370608)) (node (node (lf 119307280507017) (lf 16912449541) (lf 119307280507017) (lf 119307280507017)) (lf 4362575917) (lf 136903762026649) (lf 141304291885304)) (node (node (lf 106113677893785) (lf 10200989720) (lf 106113677893785) (lf 106113677893785)) (lf 5033730115) (lf 1603336999258325028) (lf 3424547))) (node (node (node (lf 319495) (lf 3359063) (lf 319495) (lf 319495)) (node (lf 15772016811) (lf 128658296356966) (lf 15772016811) (lf 15772016811)) (lf 8560226109437932765320) (lf 110016824868412175078228012)) (node (node (lf 10109185061857406386195) (lf 3195259) (lf 10109185061857406386195) (lf 10109185061857406386195)) (lf 169328817504276) (lf 114912791199888) (lf 141303956185305)) (node (node (lf 10671595675) (lf 13422878792) (lf 10671595675) (lf 10671595675)) (lf 35738356211759) (lf 122060489179290) (lf 3482023)) (node (node (lf 6778298403) (lf 117659019165736) (lf 6778298403) (lf 6778298403)) (lf 55531042086981) (lf 61029808136231) (lf 3522857))) (node (node (node (lf 368657) (lf 3473761) (lf 368657) (lf 368657)) (lf 15906250925) (lf 129207314768067) (lf 7449960527)) (node (node (lf 47830433718291) (lf 3506559) (lf 47830433718291) (lf 47830433718291)) (lf 31339772715033) (lf 5704818709) (lf 2072701)) (node (node (lf 12684894365) (lf 16912539772) (lf 12684894365) (lf 12684894365)) (lf 17114325151) (lf 12839492371139302883356) (lf 3244303)) (node (node (lf 56628003266595) (lf 16643981366) (lf 56628003266595) (lf 56628003266595)) (lf 8412670170696942895236) (lf 128108608659625) (lf 3359031))) (node (node (node (lf 918828892453732484) (lf 3539303) (lf 918828892453732484) (lf 918828892453732484)) (lf 11879702695) (lf 15906480331) (lf 131407411994831)) (node (node (lf 18143619768341) (lf 13422362629) (lf 18143619768341) (lf 18143619768341)) (lf 136901614182553) (lf 122610110881991) (lf 1720444884832075838)) (node (node (lf 12819095703) (lf 14362484822) (lf 12819095703) (lf 12819095703)) (lf 141300197744801) (lf 7181475939) (lf 3375385)) (node (node (lf 89462576903014139050622984) (lf 125357748158536) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 113812943986883) (lf 109412288176133265261609034) (lf 3375425)))) (node (node (node (node (lf 1089541) (lf 3539273) (lf 1089541) (lf 1089541)) (node (lf 6789194545579406164104) (lf 139652339056726) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1477224663142154248) (lf 68726792478821)) (node (node (lf 270353) (lf 3506547) (lf 270353) (lf 270353)) (lf 106114751783085) (lf 16040714439) (lf 202317387923504)) (node (node (lf 119307280490633) (lf 1187847) (lf 119307280490633) (lf 119307280490633)) (lf 8389107757) (lf 1117012018962530456) (lf 3162371)) (node (node (lf 864779649611399312) (lf 117657945423896) (lf 864779649611399312) (lf 864779649611399312)) (lf 5570617411) (lf 128108474179749) (lf 3227941))) (node (node (node (lf 1368199) (lf 3490135) (lf 1368199) (lf 1368199)) (node (lf 3020251173) (lf 136355146301546) (lf 3020251173) (lf 3020251173)) (lf 1663051) (lf 139104127639757)) (node (node (lf 46731190509587) (lf 3375485) (lf 46731190509587) (lf 46731190509587)) (lf 1396149973103861782) (lf 6107603027) (lf 140754200363224)) (node (node (lf 1286173) (lf 14362402902) (lf 1286173) (lf 1286173)) (lf 69823350956063) (lf 745501) (lf 3178761)) (node (node (lf 6778363941) (lf 128654135607336) (lf 6778363941) (lf 6778363941)) (lf 112713432342723) (lf 1612349146650951718) (lf 3309867))) (node (node (node (lf 630813) (lf 3342691) (lf 630813) (lf 630813)) (lf 8707709976289488486564) (lf 1679437) (lf 7449927727)) (node (node (lf 30238650327059) (lf 1106053) (lf 30238650327059) (lf 30238650327059)) (lf 4362543129) (lf 118761551593620) (lf 141304224653501)) (node (node (lf 2214846487) (lf 10201735192) (lf 2214846487) (lf 2214846487)) (lf 35738356260897) (lf 140202699612367) (lf 3391763)) (node (node (lf 88859811084653856798556166) (lf 116561118134336) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 47833655337027) (lf 136904835899593) (lf 3506487))) (node (node (node (lf 385055) (lf 3457387) (lf 385055) (lf 385055)) (lf 12819226795) (lf 1062963875027697860) (lf 140203773452495)) (node (node (lf 31337759285257) (lf 14362001413) (lf 31337759285257) (lf 31337759285257)) (lf 136351858360472) (lf 122060287959190) (lf 141304358887615)) (node (node (lf 1318945) (lf 15302008932) (lf 1318945) (lf 1318945)) (lf 141300197728417) (lf 6913024067) (lf 3490073)) (node (node (lf 10920724719606218129416) (lf 138551887888456) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 127007486189767) (lf 109412288167125515646877738) (lf 3522881)))) (node (node (node (node (lf 565253) (lf 3342667) (lf 565253) (lf 565253)) (node (lf 8560118009301034123400) (lf 136354072559706) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 128107668906183) (lf 68726792478765)) (node (node (lf 1319057) (lf 3408249) (lf 1319057) (lf 1319057)) (lf 864788446912544912) (lf 5436465225) (lf 203417839222866)) (node (node (lf 7969822190145161576596) (lf 10201653272) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12953559197) (lf 6107586635) (lf 3227907)) (node (node (lf 2886000675) (lf 128653061865496) (lf 2886000675) (lf 2886000675)) (lf 13624729795) (lf 1062977070777794724) (lf 3211559))) (node (node (node (lf 79790579942186610048679940) (lf 3178845) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 4094009381) (lf 139654620758136) (lf 4094009381) (lf 4094009381)) (lf 12175256455500821782594) (lf 1135037413930598604)) (node (node (lf 5704491029) (lf 3473789) (lf 5704491029) (lf 5704491029)) (lf 1515577) (lf 5839151171) (lf 1153058409375531192)) (node (node (lf 270365) (lf 15301927012) (lf 270365) (lf 270365)) (lf 11732696719620923834398) (lf 8389353549) (lf 3178765)) (node (node (lf 125355601207428) (lf 12885426230) (lf 125355601207428) (lf 125355601207428)) (lf 125907840311491) (lf 130857454854342) (lf 3309873))) (node (node (node (lf 1417361) (lf 3457381) (lf 1417361) (lf 1417361)) (lf 4228259887) (lf 5436448837) (lf 61030076833871)) (node (node (lf 84022336846697872777953286) (lf 10200743941) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 8120639513) (lf 118761551593620) (lf 140754468831420)) (node (node (lf 10551816850933027127318) (lf 1187894) (lf 10551816850933027127318) (lf 10551816850933027127318)) (lf 35737953509409) (lf 1144036915530088654) (lf 3178773)) (node (node (lf 126455515504774) (lf 126456722931776) (lf 126455515504774) (lf 126455515504774)) (lf 56630687899719) (lf 1117020816129425608) (lf 3277117))) (node (node (node (lf 1302673) (lf 3342703) (lf 1302673) (lf 1302673)) (lf 16040583343) (lf 7449747535) (lf 1076488969238724782)) (node (node (lf 10330428900450345598984) (lf 15301640197) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 1548443) (lf 119311441764553) (lf 140754603065534)) (node (node (lf 35736342732825) (lf 15704662122) (lf 35736342732825) (lf 35736342732825)) (lf 7121298999747529801888) (lf 106993846205060452603936802) (lf 3244315)) (node (node (lf 128104447402149) (lf 125358553464916) (lf 128104447402149) (lf 128104447402149)) (lf 127008023044291) (lf 130307900137643) (lf 3227973))))) (node (node (node (node (node (lf 286739) (lf 3227975) (lf 286739) (lf 286739)) (node (lf 128104447402121) (lf 139652204838996) (lf 128104447402121) (lf 128104447402121)) (lf 8486466157489704943750) (lf 129758144315562)) (node (node (lf 1695879) (lf 3482023) (lf 1695879) (lf 1695879)) (lf 4362477615) (lf 14027448519) (lf 7449747505)) (node (node (lf 88520954929289) (lf 15704563818) (lf 88520954929289) (lf 88520954929289)) (lf 1400987) (lf 136903762043033) (lf 141304359002305)) (node (node (lf 88521357631641) (lf 17046683665) (lf 88521357631641) (lf 88521357631641)) (lf 9445602263833815416992) (lf 59930162274341) (lf 3244321))) (node (node (node (lf 1105927) (lf 3473749) (lf 1105927) (lf 1105927)) (node (lf 1342130966160048171) (lf 136354743648356) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 128107668906121) (lf 8389500973)) (node (node (lf 5570207763) (lf 3539321) (lf 5570207763) (lf 5570207763)) (lf 169328817668132) (lf 663629) (lf 25233924152)) (node (node (lf 17044376608787) (lf 12885426183) (lf 17044376608787) (lf 17044376608787)) (lf 139101174472861) (lf 14899962058) (lf 3350935)) (node (node (lf 55528088969251) (lf 105564391079976) (lf 55528088969251) (lf 55528088969251)) (lf 55531042021443) (lf 61029808365639) (lf 3424553))) (node (node (node (lf 7379382255801213173892) (lf 3375457) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 15906218155) (lf 120410416439491) (lf 1957999)) (node (node (lf 116558702747780) (lf 3408255) (lf 116558702747780) (lf 116558702747780)) (lf 35737953558569) (lf 1744981) (lf 8523833435)) (node (node (lf 10537361557) (lf 16643981319) (lf 10537361557) (lf 10537361557)) (lf 140200686117039) (lf 1024029) (lf 3326221)) (node (node (lf 30239724216359) (lf 15301640246) (lf 30239724216359) (lf 30239724216359)) (lf 125908377247941) (lf 130857387475110) (lf 3473717))) (node (node (node (lf 1417373) (lf 3424615) (lf 1417373) (lf 1417373)) (lf 7449468967) (lf 893005) (lf 69826438291503)) (node (node (lf 963857191877664902) (lf 1089590) (lf 963857191877664902) (lf 963857191877664902)) (lf 106115288604825) (lf 1540278906820018198) (lf 210015244730478)) (node (node (lf 10671579287) (lf 14227767313) (lf 10671579287) (lf 10671579287)) (lf 141300197744825) (lf 663585) (lf 3211543)) (node (node (lf 31339370061861) (lf 116561655005256) (lf 31339370061861) (lf 31339370061861)) (lf 98530627489893313900199942) (lf 1925227) (lf 3277119)))) (node (node (node (node (lf 1597573) (lf 3424585) (lf 1597573) (lf 1597573)) (node (lf 128105521225897) (lf 128657222615126) (lf 128105521225897) (lf 128105521225897)) (lf 1477224663142154308) (lf 8389501035)) (node (node (lf 927837191354318982) (lf 3391859) (lf 927837191354318982) (lf 927837191354318982)) (lf 4362477609) (lf 14966972619) (lf 1657385143260282928)) (node (node (lf 119309428007063) (lf 16912523388) (lf 119309428007063) (lf 119309428007063)) (lf 4362575901) (lf 136903761928345) (lf 141304291885248)) (node (node (lf 725166411895472272) (lf 105563317338136) (lf 725166411895472272) (lf 725166411895472272)) (lf 5570601027) (lf 13134568224772871192612) (lf 3522851))) (node (node (node (lf 581639) (lf 3408215) (lf 581639) (lf 581639)) (node (lf 128654538801323) (lf 136354877866086) (lf 128654538801323) (lf 128654538801323)) (lf 8560262138234951729288) (lf 139104127639781)) (node (node (lf 1220629) (lf 3219847) (lf 1220629) (lf 1220629)) (lf 34638441930775) (lf 114912791167120) (lf 141303956185273)) (node (node (lf 14698127515) (lf 14227767303) (lf 14698127515) (lf 14698127515)) (lf 35738356211743) (lf 745557) (lf 3514795)) (node (node (lf 3020234789) (lf 119858042454056) (lf 3020234789) (lf 3020234789)) (lf 97926090784102505085681668) (lf 1612349146651181126) (lf 3162411))) (node (node (node (lf 630801) (lf 3490145) (lf 630801) (lf 630801)) (lf 12684992677) (lf 981897982156300482) (lf 7449960495)) (node (node (lf 30238650343447) (lf 3539327) (lf 30238650343447) (lf 30238650343447)) (lf 66524279136297) (lf 1531270608053633044) (lf 8389615677)) (node (node (lf 12684861589) (lf 17046683655) (lf 12684861589) (lf 12684861589)) (lf 1144019871287591070) (lf 122610245099727) (lf 3260687)) (node (node (lf 56628540137507) (lf 16912449590) (lf 56628540137507) (lf 56628540137507)) (lf 8412670172895966150788) (lf 136904835915977) (lf 3408183))) (node (node (node (lf 253969) (lf 3359083) (lf 253969) (lf 253969)) (lf 12819243183) (lf 14027432133) (lf 131407411994799)) (node (node (lf 18143619768329) (lf 13422862408) (lf 18143619768329) (lf 18143619768329)) (lf 105565532782744) (lf 119311441649815) (lf 210015244632126)) (node (node (lf 14966579351) (lf 14630469649) (lf 14966579351) (lf 14966579351)) (lf 141300197728441) (lf 6778806339) (lf 3408153)) (node (node (lf 10920724719606218145828) (lf 126457259802696) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 118210990497987) (lf 109412288176133265261609002) (lf 3408193)))) (node (node (node (node (lf 73733) (lf 3162443) (lf 73733) (lf 73733)) (node (lf 8560118009301034123428) (lf 125358956118106) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1477224663142137864) (lf 59930565189709)) (node (node (lf 401425) (lf 3539315) (lf 401425) (lf 401425)) (lf 106114751783081) (lf 16040845519) (lf 1007715)) (node (node (lf 119309428007061) (lf 1105937) (lf 119309428007061) (lf 119309428007061)) (lf 8389107741) (lf 1117012018962432152) (lf 3187075)) (node (node (lf 2617548835) (lf 119856968712216) (lf 2617548835) (lf 2617548835)) (lf 6644359235) (lf 130307497435301) (lf 3309861))) (node (node (node (lf 1630343) (lf 3539287) (lf 1630343) (lf 1630343)) (node (lf 3288703013) (lf 138554169589866) (lf 3288703013) (lf 3288703013)) (lf 58829979623499) (lf 139104127639725)) (node (node (lf 5704425491) (lf 3391869) (lf 5704425491) (lf 5704425491)) (lf 1396146674501730326) (lf 5704933443) (lf 140754200363192)) (node (node (lf 1946378261) (lf 14630469639) (lf 1946378261) (lf 1946378261)) (lf 69823216672815) (lf 6107603021) (lf 3211529)) (node (node (lf 88255274378863047984037892) (lf 136350717116456) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 117111478853827) (lf 13208364209366475784230) (lf 3178801))) (node (node (node (lf 630829) (lf 3375461) (lf 630829) (lf 630829)) (lf 1433647) (lf 5167996997) (lf 8523735119)) (node (node (lf 47830836371475) (lf 1187845) (lf 47830836371475) (lf 47830836371475)) (lf 8120705081) (lf 14497259668) (lf 17181941996)) (node (node (lf 4228128799) (lf 11274616849) (lf 4228128799) (lf 4228128799)) (lf 35738356228145) (lf 140202699612319) (lf 3424531)) (node (node (lf 127005338443943) (lf 117660629778496) (lf 127005338443943) (lf 127005338443943)) (lf 56629748359235) (lf 136904835899561) (lf 3522871))) (node (node (node (lf 647199) (lf 3309933) (lf 647199) (lf 647199)) (lf 16040452267) (lf 1695823) (lf 140203773452463)) (node (node (lf 31338296188937) (lf 14362386518) (lf 31338296188937) (lf 31338296188937)) (lf 1564861) (lf 118761685827734) (lf 141304358756543)) (node (node (lf 35736342749209) (lf 15435874321) (lf 35736342749209) (lf 35736342749209)) (lf 141300197695665) (lf 6913024035) (lf 3522841)) (node (node (lf 97318121824421) (lf 139651399532616) (lf 97318121824421) (lf 97318121824421)) (lf 127008023060679) (lf 109412288176132714901618730) (lf 3547567)))) (node (node (node (node (lf 1122437) (lf 3162451) (lf 1122437) (lf 1122437)) (node (lf 8560118009301034107016) (lf 138553095848026) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 119310502125705) (lf 8389501029)) (node (node (lf 1450129) (lf 3424633) (lf 1450129) (lf 1450129)) (lf 4094107685) (lf 5436465225) (lf 2039929)) (node (node (lf 7969822186296669536392) (lf 11274616839) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 16980123837) (lf 6107586587) (lf 3252619)) (node (node (lf 6644097059) (lf 136349643374616) (lf 6644097059) (lf 6644097059)) (lf 111063963566275) (lf 127558718357668) (lf 3227943))) (node (node (node (lf 79791760533807327459983364) (lf 3195229) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7315234853) (lf 139654889193596) (lf 7315234853) (lf 7315234853)) (lf 113813212455107) (lf 1135037413930598572)) (node (node (lf 83418980732527781374738436) (lf 3506557) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 4362543159) (lf 5839151123) (lf 8523849851)) (node (node (lf 4093878293) (lf 15435874311) (lf 4093878293) (lf 4093878293)) (lf 11732696719070564040734) (lf 696397) (lf 3195149)) (node (node (lf 125355869642884) (lf 13422362678) (lf 125355869642884) (lf 125355869642884)) (lf 125908377182403) (lf 130857454854310) (lf 3326257))) (node (node (node (lf 1679505) (lf 3506533) (lf 1679505) (lf 1679505)) (lf 7449485359) (lf 663629) (lf 61030076833839)) (node (node (lf 84023517438318590189256710) (lf 10201636888) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 35737953443865) (lf 1761367) (lf 16980476092)) (node (node (lf 10805829787) (lf 12885426193) (lf 10805829787) (lf 10805829787)) (lf 11806208975238779568176) (lf 1004422578034032798) (lf 3195157)) (node (node (lf 1384489) (lf 128655746220096) (lf 1384489) (lf 1384489)) (lf 47834057990211) (lf 1117020816129425576) (lf 3309885))) (node (node (node (lf 1433745) (lf 3375473) (lf 1433745) (lf 1433745)) (lf 8781505959783715651750) (lf 5302214727) (lf 1144045712696787118)) (node (node (lf 10330428900450345582600) (lf 15301910628) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 12684976283) (lf 136903762043093) (lf 140754602934462)) (node (node (lf 2214830105) (lf 16643981329) (lf 2214830105) (lf 2214830105)) (lf 9445602264933595545776) (lf 1876069) (lf 3277083)) (node (node (lf 101716705222823) (lf 126458065109076) (lf 101716705222823) (lf 101716705222823)) (lf 127008023109831) (lf 131407411765419) (lf 3293509))))) (node (node (node (node (node (lf 548883) (lf 3342663) (lf 548883) (lf 548883)) (node (lf 97318121808009) (lf 119861129461846) (lf 97318121808009) (lf 97318121808009)) (lf 1646665) (lf 130857655943338)) (node (node (lf 1433759) (lf 3506545) (lf 1433759) (lf 1433759)) (lf 35737416605737) (lf 14966989007) (lf 7315529777)) (node (node (lf 119307817394327) (lf 16643981317) (lf 119307817394327) (lf 119307817394327)) (lf 104466222497946) (lf 136903762026697) (lf 141304358969537)) (node (node (lf 106113677910173) (lf 17046839422) (lf 106113677910173) (lf 106113677910173)) (lf 1597507) (lf 1603340847750594628) (lf 3277089))) (node (node (node (lf 73735) (lf 3490133) (lf 73735) (lf 73735)) (node (lf 11745468587) (lf 138553766936676) (lf 11745468587) (lf 11745468587)) (lf 8560262142083443769540) (lf 68726792429645)) (node (node (lf 1812127763) (lf 3162491) (lf 1812127763) (lf 1812127763)) (lf 169328817668116) (lf 663625) (lf 25233924152)) (node (node (lf 1270031589472165906) (lf 12886007872) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 1135012671898615964) (lf 14899962010) (lf 3416479)) (node (node (lf 3020202019) (lf 109962437656616) (lf 3020202019) (lf 3020202019)) (lf 55530505183301) (lf 61029808365607) (lf 3457321))) (node (node (node (lf 7379454313395251101828) (lf 3408225) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11879686309) (lf 129206509461699) (lf 7449960551)) (node (node (lf 1237015) (lf 3441023) (lf 1237015) (lf 1237015)) (lf 35737953558553) (lf 5704933397) (lf 8255266907)) (node (node (lf 12684861595) (lf 16644104312) (lf 12684861595) (lf 12684861595)) (lf 140200686117023) (lf 8389304397) (lf 3162383)) (node (node (lf 56628003282983) (lf 15435874358) (lf 56628003282983) (lf 56628003282983)) (lf 7822338331541218279556) (lf 136904835916005) (lf 3506485))) (node (node (node (lf 1679517) (lf 3457383) (lf 1679517) (lf 1679517)) (lf 7449600047) (lf 14027432139) (lf 110621361574202983892762670)) (node (node (lf 117658348609670) (lf 12885426181) (lf 117658348609670) (lf 117658348609670)) (lf 136902151184553) (lf 188022327394326) (lf 1720444884832075838)) (node (node (lf 12819095707) (lf 14228267092) (lf 12819095707) (lf 12819095707)) (lf 106115691323553) (lf 23622975520) (lf 3227927)) (node (node (lf 26940786647049) (lf 117661166649416) (lf 26940786647049) (lf 26940786647049)) (lf 98531217785703672605851654) (lf 61030211084387) (lf 3309887)))) (node (node (node (node (lf 1597575) (lf 3457353) (lf 1597575) (lf 1597575)) (node (lf 128104984289417) (lf 136353804124246) (lf 128104984289417) (lf 128104984289417)) (lf 12101424440460528091144) (lf 7315742797)) (node (node (lf 1187857) (lf 3424627) (lf 1187857) (lf 1187857)) (lf 91880723694654925561987088) (lf 16040714443) (lf 1657385143260282928)) (node (node (lf 119307817394325) (lf 17046683653) (lf 119307817394325) (lf 119307817394325)) (lf 8389140541) (lf 1117012018962530504) (lf 141304291852480)) (node (node (lf 864779649745649808) (lf 109961363914776) (lf 864779649745649808) (lf 864779649745649808)) (lf 6644342851) (lf 1603340847750348836) (lf 3178789))) (node (node (node (lf 1122439) (lf 3424599) (lf 1122439) (lf 1122439)) (node (lf 1417261) (lf 138553901154406) (lf 1417261) (lf 1417261)) (lf 8560262142083443769480) (lf 130307900350669)) (node (node (lf 1677893651) (lf 3309947) (lf 1677893651) (lf 1677893651)) (lf 34638307581975) (lf 114912656949392) (lf 141303956054201)) (node (node (lf 14698143899) (lf 14228185172) (lf 14698143899) (lf 14698143899)) (lf 69823350956087) (lf 745549) (lf 3547567)) (node (node (lf 55528357437477) (lf 125355600674856) (lf 55528357437477) (lf 55528357437477)) (lf 97926681079912863791333380) (lf 1612349146651181094) (lf 3195179))) (node (node (node (lf 368645) (lf 3514795) (lf 368645) (lf 368645)) (lf 15906218149) (lf 1053955576194228418) (lf 8523735143)) (node (node (lf 47830836387863) (lf 1105925) (lf 47830836387863) (lf 47830836387863)) (lf 66524279136281) (lf 119311307415701) (lf 8389500989)) (node (node (lf 846764701413228692) (lf 17046757502) (lf 846764701413228692) (lf 846764701413228692)) (lf 1581121) (lf 140202699612375) (lf 3293455)) (node (node (lf 56628540203047) (lf 17046683702) (lf 56628540203047) (lf 56628540203047)) (lf 8412670172896167501956) (lf 136904835915945) (lf 3424567))) (node (node (node (lf 385041) (lf 3391851) (lf 385041) (lf 385041)) (lf 16040468655) (lf 15906513101) (lf 140203773485263)) (node (node (lf 31338296188951) (lf 14227767301) (lf 31338296188951) (lf 31338296188951)) (lf 136352328261800) (lf 122609976533143) (lf 1720444884832075838)) (node (node (lf 14966841503) (lf 14630920282) (lf 14966841503) (lf 14966841503)) (lf 106115557105825) (lf 6778806307) (lf 3424537)) (node (node (lf 10920724715757726105608) (lf 128656283091016) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 127007083520195) (lf 109411845445267746617638954) (lf 3440961)))) (node (node (node (node (lf 172037) (lf 3244363) (lf 172037) (lf 172037)) (node (lf 8560081976655523119240) (lf 126458467762266) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 119310502125765) (lf 59930565189677)) (node (node (lf 663569) (lf 3252619) (lf 663569) (lf 663569)) (lf 106114751766697) (lf 8781650092566125297862) (lf 1007699)) (node (node (lf 6789122479188201341064) (lf 1187975) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11658900736126696652828) (lf 1117012018828214424) (lf 3195139)) (node (node (lf 2885984291) (lf 125354526933016) (lf 2885984291) (lf 2885984291)) (lf 13356277955) (lf 129757943210180) (lf 3326245))) (node (node (node (lf 1122313) (lf 3391835) (lf 1122313) (lf 1122313)) (node (lf 4094042157) (lf 139653681234026) (lf 4094042157) (lf 4094042157)) (lf 58829979639883) (lf 139104127590605)) (node (node (lf 1946361877) (lf 3416479) (lf 1946361877) (lf 1946361877)) (lf 11437260579666835849238) (lf 5704933395) (lf 140754200232120)) (node (node (lf 237595) (lf 14630838362) (lf 237595) (lf 237595)) (lf 69823216672799) (lf 8389353557) (lf 3227913)) (node (node (lf 125905692598437) (lf 138549740404776) (lf 125905692598437) (lf 125905692598437)) (lf 125907571876035) (lf 131407277777095) (lf 3211569))) (node (node (node (lf 9887797121271134814212) (lf 3391845) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3288719403) (lf 630859) (lf 8523735087)) (node (node (lf 47832446984211) (lf 1089553) (lf 47832446984211) (lf 47832446984211)) (lf 3825541145) (lf 118761551593620) (lf 140754468831420)) (node (node (lf 4228112411) (lf 11275477032) (lf 4228112411) (lf 4228112411)) (lf 35738356162593) (lf 140202699579599) (lf 3490067)) (node (node (lf 95668787273862) (lf 119859653066816) (lf 95668787273862) (lf 95668787273862)) (lf 47834058006599) (lf 128108474212521) (lf 3178813))) (node (node (node (lf 647215) (lf 3162479) (lf 647215) (lf 647215)) (lf 12819226791) (lf 5436465227) (lf 1144045712696983758)) (node (node (lf 10330428900450345598996) (lf 14630469637) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 12819341483) (lf 999917878962077846) (lf 140203773386943)) (node (node (lf 2214846489) (lf 15436226662) (lf 2214846489) (lf 2214846489)) (lf 141300197695649) (lf 7181459523) (lf 3162395)) (node (node (lf 101716168335525) (lf 117661971955796) (lf 101716168335525) (lf 101716168335525)) (lf 118211393151171) (lf 131407546245323) (lf 3178821)))) (node (node (node (node (lf 1220741) (lf 3375445) (lf 1220741) (lf 1220741)) (node (lf 1400875) (lf 139652607492186) (lf 1400875) (lf 1400875)) (lf 128107668906181) (lf 7315693645)) (node (node (lf 1712273) (lf 3449251) (lf 1712273) (lf 1712273)) (lf 3825508373) (lf 663631) (lf 3080313)) (node (node (lf 7969822190145161576584) (lf 11275395112) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 16980091053) (lf 50033349713947) (lf 3260675)) (node (node (lf 10699552938607316860963) (lf 138548666662936) (lf 10699552938607316860963) (lf 10699552938607316860963)) (lf 1613893) (lf 129757741613220) (lf 3309863))) (node (node (node (lf 79791760605864921497911300) (lf 3277149) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7315365933) (lf 120410282221763) (lf 1067481769849749676)) (node (node (lf 117108525703317) (lf 3539325) (lf 117108525703317) (lf 117108525703317)) (lf 3825655849) (lf 6107586627) (lf 8389615723)) (node (node (lf 237589) (lf 15436144742) (lf 237589) (lf 237589)) (lf 12953575599) (lf 1024085) (lf 3244301)) (node (node (lf 1368103) (lf 14227767350) (lf 1368103) (lf 1368103)) (lf 117111747322053) (lf 1071984270166769830) (lf 3375413))) (node (node (node (lf 1286277) (lf 3539301) (lf 1286277) (lf 1286277)) (lf 3154468903) (lf 7315529805) (lf 69826438324303)) (node (node (lf 118208171548823) (lf 11274616837) (lf 118208171548823) (lf 118208171548823)) (lf 66524816023593) (lf 47834326425623) (lf 140754468831420)) (node (node (lf 10805829783) (lf 12886089792) (lf 10805829783) (lf 10805829783)) (lf 11806208975238779568160) (lf 1144036915530088606) (lf 3227925)) (node (node (lf 26940786663461) (lf 136352327729216) (lf 26940786663461) (lf 26940786663461)) (lf 56630151012419) (lf 1049465172316979368) (lf 3162431))) (node (node (node (lf 1695889) (lf 3408241) (lf 1695889) (lf 1695889)) (lf 1450033) (lf 7449731147) (lf 1144045712428351662)) (node (node (lf 88520954929301) (lf 15435874309) (lf 88520954929301) (lf 88520954929301)) (lf 1564843) (lf 119311441764505) (lf 1153061708313116862)) (node (node (lf 4362346525) (lf 16644186232) (lf 4362346525) (lf 4362346525)) (lf 9445602264933595545760) (lf 59930162520133) (lf 3359007)) (node (node (lf 128104984289447) (lf 128657088397396) (lf 128104984289447) (lf 128104984289447)) (lf 7896134315035445444742) (lf 130857723322570) (lf 3342661))))))
set_option maxRecDepth 524288 in
private def p2314775 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x3be47980c7081e03bc5d18b5511ce2fdc28088eb0576006c00a86b505ae237c5b885d511fe23ec2538bef177610525fbc2bb0d6d2e8e5d184fd11de301c5aa88e697470aec00d801509ea1ae41e88ba311d6129c208856717a620325d1c5d911be0b2c4714b55858e238a207c8f3081e302427e88ef17460ca460688e717ee2d544874ba389fa23bc5d18c0d11cd2f0e4058bc2981b14fc4858c0b863a1b62604c40f11e6301606387a78f4e1cac3e28b1096ab14b45aa88f69747005c00a818101fa1dbc39487ef06be14fc18486d912151e9e35984f507a2006c00a87a7101e10444758b871746238a5dac3970801103e479840f176a13f44778c0511ce301e384853f1215301629f890b0e062fdc4874bb591e6031c5da88e70e12242c60084f509a20e5c4674bb591e6031c5da890f0e06242c6028add180130162a78c038a6223da5dacbf7081d2e5e33186e4881f23cc0638b9711ce1c24383890b121e103c27e8c00881f2ed447584a70036005427a83d1081e2e244044bb5976a300629f88ee976b1ba446387290f9e2ed44714bff894e159a5cbc017002a2ffc4878703121606045cb80fc97ff005c00a818101fa2e243b54bfd830203f25fdcbe317dd2fe65d084f4919f233c009801097ef0cbc47147ab8e5e1eaa5dacbb505611e9644f87a497eb2ce442a4bf391821cc43df82a897e30fd427a4bef803600645944bed8786165a5f5ca490f852fa63278be78ad216b25f2cb8511dd2f8e5dc87a297c3155c5efc6730df12f761fa85ba97b72ce44224bd98032005c00a80fd05462f5e5e2876c97ab09dc0464bd38e5221225e8ca8d11812f3e1e885ac979b2f143f64bcb8ace2f2623d86e4978f1f5c18b4b87803200542ec8b86978b22dc3e04bc3803600545e0c4a708292e8e2808ba2977f2ce43734bbd81fa2cdc3b64bbb90162ee645b8856976f29a43d04bb595f20fd447f81c911be2bc417386b89767228c5d8c84f0ee52ebe5738844975b0e5c2684bab918e1ca43e782b097530efc2684ba78f96230c3f54ba38d662bc60df8af117452e96394889c8eef22a43bb4ba391fe17640e488de97430fb40084b9f86520ac25cec3090db12e6e2ab808c97330cbc1584b978ede1ca43f78b95861e0d7a5c9c019002a2e4614681f2971f112c2944b8d89c212043724b8b8caa1b925c4c73111821ba25c3c1ef11bd2e1600d801716fd2e0e4508b81955616ba5bfc4b109992df626688ee96f71cac3d34b798d361efc461888a96ef1534224852a96eb18e40354b738e0e2dc62e78b6f85ce1ad25b6c89b16d722dc45a4b6989fa1ae25b3c4fd0d6d2bee00d801715f52d9627e86b296c7006400b82a905622d8653487be96bf215c2d78b5d8e4e218a5adc1ef0d4a2c9659287a696b319142de4b578e5e1f225aac54f0df92d4e191806a96a32cec3514b4f966e226a5a6c72710ae162a5a5c7090d6d2d262668b4790b622144124b238e0e1c245914b4591de13341548b43904e213c3e34b41916e208259fca990f892cf61de84d09677226459cc8c311812cde3938b12966b16b4599cae711312cc655986a4965f227444f8880965b153c27c4b2b87b216b2594c5690b152c9e4078b25910a2282591c90f0d7a242a590c8970f392c7e06888e2963b1c1436a4b1b87ea2be258cc3d115f12c5e1e18430962b2c343d44b138f820aa23bcc0790e921c643bc81269623006400b82a8961f171c3594b0d8e5a2042585c62d0dad2c2628386b2960f20bc44f88c6960b0fd42e04b038e96201644b8804960312e457fc3e309c12bf61e885c095f712cc2664af989f613d257bc5c90b812bd655887c095e712cc4774af187ea2bbe2e685c095db15cc25d869a95d70afc0e482a90b622ba63df8ae791862182572c3a90b152b8e2b4858895c3188c312805695bf1b1c259869a95bb13f427940eb9182231c39887290f7e1fac3e782a706be03ac1594adb84ae088a56cc81511521fda56bc59d0b3211c41e34acb89262b2a56ac67509260232569c56b0c1617b2568c56b0c2617aa567c8b310db230c4364acd891e2b2e13d808c95930044096812f087e1114035822701192b1e235824500d52b1636a846b15870bec2944ac1857a1a5414681c9036216bc55fc1ed157b218446187a0957711ac36a4ab985f6149a55bc227060d2ad61a5834901192ace42b8ab1916e226a557c0d901ae2aa2556c7d1155722144334aa9839a073c527ca4f00152a9e1528aa58342167a551c34b0ab21c02550c2f90db92a7e05682a8953b2a443804a9b9142161c54cc72b10b52a5e06882b2952b07241584a938bf21bc436b4a918aaa154c0464a8f8e2e002a546c731103d2a2e2cf85970baa06e2537c00b036629ba544c32114bd2a1e18f806a950b112c0084a838c02181c128846b00d52a06338866f011929fe3a48a7d80ae29ee38c873c94f3191c2d74a778e2a02d453ac713001529ce225860494e3002c537c0570e2629b6454873a94d72264534c8c30f95299e38186fa94cb20ac3988a6391321a7a530c8610b59297e31a863300d529762248a5b8aa6149252cc61d14af0c3c3684a5587ea13c2529c3eb14a311141ce4a4f80f21c5c4568748949b1c64525c74900f1292639488b8948f222c522c8c31131290e1cc85fe948310bc216846d095528fe16182d51375) (ReplayFast.packedGroup 6 0x1a7c451872d0ee62274394888111321cc43e5858512ee215c0d0856b013a026438c8c61043a17444b18c3f12ce13fc62e89528e3b06041b147198b0a25dc0ee81a11226235404e8099011e06fc0ca82170426174415d8963187e0e9c25389670d261a2427f823504ba254c0e987990e2a1cec02b80b702fa03da092c69f113a1ca444088990e621dfc2c2869d12ee07740d0891311aa027404c808f12d62a3c0df8195042e084c2e889630a2a0e9c1d084a705ca1a4c344895f046a097432581d30f321e6c3ce87150e321c7439d87170e96015c005807902fe035c092832d02b52a3e161896b0342161434f88990e621f2c62f80d112a6035c06c80c7113a1ca444088490fde1f0448988d5011e0ac463182e512be06ac0d9832b18ca319c1ab8b550d12129c24f896300f214243a489670e320e945474c678d161a4c1b1864b08b605fc53fca7f00f13196184830f0dba260a631c329013a026c04c821d022e17440568963094e1a4c153830906a20dec4af4c6185760ad262fc2c30569317616782b494db015c536879898b703442724c59847608d41b14c5781a20ad2059c97b0ad6182c32380b298ab0c7436b4c53881e1032059c8570342161c629897f0d3e226444e87310e52218444085af0d16065411a80b298a7168c20489630752259c27e896b188f0f6c530c4a70d1221f44618a608813027404c807d122e176462340b383ba1f0448988d5013a0264047869f1132227439887290f96218444085af0b5a1a2434581bf0712116c204847904260aec62987190e2e1cf43fc800b00ae0eb40598141054d314e12c8913011e1d243cd87b7100601e40e8828f07ca314619680d90565313e2fa85ed08b210ea626c179065a0d825bfc0b916fd312e03e891703b531260c08566988f076c10b4c458ba216ea621c73b00ad31060d88ae4987f0ea42c34a4d949a1cf261ecb490b0d30ee27084cd07a20e7c2154a758e2a29d261cc3db09c130de167895a986b1a94619c2c312b530c61a18380985f02e41534c2d967e1622615c0b903620b5c154481591522052614c39908d20f325a9c32516a5309e237846d0b2d309637c86fd068e2b2a611c6d50c6e18e403583250db1308616b803901f9307e50984fd140930761f985ba96c72d8c3e04c1b89fe13d2558cab10d49306635288211709303e16a86a2980b2acc34f4c0384f2086a600c6c5182d2f964638bd1974a1a7a5e1c885101d2e1e5c381eb0586238a5c9c3ef00212e1e0f58b7d8032005c5914b5f8c12165a5a7c3fb00212c8e5a786a096270f442e24827837e0ac2410cb4111350d5619786e683d703bc46d890706aa0aec0f588210d6d07ae48381eb06aa2c8c58988e686ab241c07788db06aa006400b882105521f0439386b70f460ba4175882711cd0d5648381eb1646239c34a801b0032005c1aa82a90f821f14393872b0f46216c2c588fb0baa209e5c988de86ab07ac34b890701de236c00d8019002e0d5415487c70e5a209c35c850b16f90d5648381eb1646239c07788db0032005c00a82eb11be0aa43e087270f462e420f5c90703d60d5407788db17ee208600d80150a16143428288ef11d623cc4108b8486ab07ac4838b8706aa239c383890f11c60afc5af88de86ab0b4446f85d50b9e176447d88ff11d62fbc42b88590e4e1ca443f88b914b2242c381890f0c9e129c3488355181d2e1e15d80ef11b62c4c47387091216300435c4b458a0a1ae2589c2bd11c52bc659c88b283d7241c0f580ef11b62bc44798b450036005435b850d162623ac410c8210e4e202c5e04b458032005c17482eb11ce237c15487c10e4e1e8c5c94b138a162f92578c0ef11b6141460247518c121a3a0f5c90715e21d4407788db03d6239c38487071216243c60086b916262e1c4754b138ba6173447d8b4511fd07ae07788db0032005c0f5850b0a1a23bc4758b85162614fc413872712161cb442387030f8e243c15184a717a20d4c2b341eb91c61d4400c801705521efc3e087c30e621c9c39488c10f461fb445c8c17121e1c0c0f5890b0d72237c52c85d511f52d8e45b87a28ea303bc46d8019002e0ba417586ad11c6239c46f82a90f7e1f04398872711821e8c3f681eb121e0cbc5b186e7037e072432285bd11fd07ae00c8015051a07ac15787030ea20d72578c90701de236c06388f30a0a300c5784b138032005c5894b878032005c59b8bc295e3006c00c8017002a13d435c83d115e223ac2088b3710152bc65c38af111c5300e07788db0a0a031c00c801705d2238c47382a90f7e1cc446084f3182e243c381854f1806242a60bc32f0dd1305658384e09827227c4174c11918620aa600c50b18012f4628588ef170a2f443744b5f8baa173c60788fb11fe0abc2b4864f16be2fba5fdcae710a92e1e2e985cd17f62e1a606cc0d11fd303e2ea85cf11f623fc5f7864f10b61b9c39588c897f723fc5fd88fa981b2fbc47d4c0980f20ce4603c74d10f21f923ecc8ad0fb12ef62b88b1f87b616b23a8c30f121503be077890705b6006400b82a90f821c9c44d80ef0d46241a392c0790e4a1d42077cb1f01dd2e8e376836116ab1a142b34b458c9e2fbc3d3cbf50dc9103e43088c3101103be06388f301de103c16088e2881f1a5c00d8019002e103c27e8b44881f1e9c59188e70032005c00a81811779)) (q (ReplayFast.packedGroup 6 0x365616186a09b271c1469d4d918c8e25ea6c7cc67055136363278d889b1706c41544d898d8a35ea6c3c3db1b0b13842d68d83955620c26c0c09f0132245c03f842f08620ed420246a78d4e21826bfcb3b0dc935f65a886e89af72f943724d799ac61fc2640c09d01363202663c645198d35de66886e49aeb04644a94d7387f635c646c8917002135be2e385bc9adb174c58b4d6b89c232dc3544d698c92359e6888ca4962f027c04c8b169acb0f442704d63910a220a6b0c3db1abf129c2064d5d894e356e3448bd11101356609089529aaf17245f64d1b91b2245c68d4d5587b62f9a6a9c60b1a95354632783db1a9f30543724d4d81a20b1c65a832f19860aca644c97b0c1632246a5c56b0b1135262e585969a8f0abc2d94d4585662abc1584d438e9601e26a0cb350d3d34fe5b6869e826b04d40934a45986e254a353ca450d4d34f610f8329060d34ee1a186fc9a730b6c351484d909e213269bc42912c534d61cf8586959f2b3c2f64d33818e0aca698c44b14e60c142954d2f877a165c2db839c9a5b18742c34d2b897232d2694c69709c5349e34a85b099230aec1748c910565349630485989a470be43024d2198222112395c3290e55347e0e482b495632ac445a4a8d813a026c5464d1d90c61c9e393888d0d35346e1de80109a331b9466885b29a2f231c394c7290f9e0ad268ac07b122e040c0704d13917e2d5c1524d118d12343e4608d0d918621f2685c973198a1662684c67f0bfd341e194830906f534162e789569a07191c2b885ac9a03175c1794cff80f6245c0704cfd8c121b5a67dc0ad19dd33e61948cf799e61a2a67ac7cb10c20ac42d7832919e7191437d4cf189821a6a677c39f09ad33b60d88ae28e57219c39587d1056133ae1a186fa99d3077c3454ce78b8e19fa672c6090b0d338e48b88d917412c0e581807897a72f4c34f4ce1813e026466fc3f50b9a14042174cdd8a021ae266dc0b9055133662e985d912e6255c2b48cd7839216ba5aec1c90d3616bc5ae888c99ab0cbc5d58c1699a7227c3e74cd1918e333e44f8864999b0e04665c3290dd1332644d86a2998f19242ff897a998b016c46c81b8998720cc660c84f0fa532fe41688b7111932f60e489569977047c4a94bd397a6227265cc28d03e132de6088898996b034427147318e6220ac2714cb399260a9a658c6fb0dae0bdc3004caf851a1a2a61dc98712f61b0c0598caa904b191437247158afa017402d88250a0e259c38a86ab195d1c56412850d12a625ec61d8cb10e06260c30987149963209428389670afa017402d8caf8a7e260c31f86d4992730443df4c3b904a141c4b3897b130e1b0c64984b1013e026446088c70e621ca440f882f187532b61e8842a995715ac30586490f4f1e9c2c44825904a258a653cbf50b1120964bd80b3104a259c2b5857d00ba016c31f860b0b12215439888c1194e25ec305850b12a6049438a4ca981a2256a653c987194b1b0c6494ca38b12222e42a885b8e62222c34d48258ad620923f9c0b312f615ac05687f312a6328c4b38ca50a0a14344b58963104b12c41d484cd104a1cac42d860b0b1932964bf897b016632862b58ca10d3d328e2b5850b12fe30d4650c89b0e4e215c64fc60b0b1131ce18486dc8e2b25ec2b580b313061afc2c4885710b21c9c394884710fe22e463981410a7e150c4b385070e2a258a64ecc4912bd1c564bd891311aa023c2538c8b0d12097411b864b00ae1cec38a874700f205dc2b34c9b80ae10ec40a873a993330142c44c9795661622523c69b148e1a9264ac18117fd1fce0748c8e8e5f1cbc3f94c8f80b223640604c698cb216b2546c343070502ce4bd856b034202cc3938863191225fc6478c9512be32244bf80b30e4e1f34546897a95bf060407b4a8d8d621abc15d81a10ad6027404c81b112ae0bac10b895b12a606fc15a82b101a20ca4197896b130e13f463489670dfa02e42a7896f09662b7c2668a8d11153256644897f192a0b9c6334c95991225fc059872710c606844bd856b191f323c6334c938c921b92648c0d112a52f061d48bc0991f027404c8213043a06fc2e78a7912ed29265248858991b129c3444c8b894e1a4a644c0b30e4e321e44d869e990b1a94641c2c912b53206194831d070131fe32c85ae98fb19142d74c7b8d7e31ca63cc3a70b0d31de25d8a7498eb0e7c26c4c738c261b42638c1c90b6131be266854118db12d425b8a7098d715ac30a83ab0b0d02ce0598c678362255a632c7cb11861daa092c7030da902ce44681a112f615ac2be891311aa027404c808f00ba016c0598977024a25fc2e78217043a06fc15d86af05ce0bac4ad895f12a606ac0d9863f0c163194634896b01a2319c15a838d096212f43e5896700161cc428387130ed6258c38a817b074e310a634c50109fa258c1d4896698cf1a6c35f86d51305319642b858698c70cbc630c2b10f9e1ca446386e6824b04944bd88570e592a3e32285ba8e5b15ac38cc60b0b0d0496059897b0afa017402d863f024a256a0bdc17b016e03da092c585073e25dc42b869f113a1ca444081250e322a3c4b184a70e5a1a4a62fc8ad0e2d2a3e04f80990ba20fd4215472d846a1a7c44e8729110221242c2856b122623540478c3f074e129c4b3868909fe192c3268953019a01e43a387150e76015c0be8b548e33) (ReplayFast.packedGroup 6 0x397c16186a11136228444e8899116e221444f88c30f82220c46387cb05660ad419b8335037e073471189911cc2280c73b827f1cf71af4327868b0d2218945e480790e9222b473cc73d0f222b840da80b7055139de1be82151ceb0c240d082a49c47175c06f85030082086c14a808d00220fc47114e5f8bae33745008a41140a26fc0638e5f13220b04350889b1142226445b888511861f0444187cb056a06fc735892f11e2193c7348e749cbf175c28180410d72280416186a11136226445b88c30f821f2c15a81bf043608641bc81a1153e0482520c5d7125e259c52086fb0dfa15642ab8ab5052a09e41be838304360c6c082818c948326fc2eb80c7125e23c438387051402280c16186a11136228444c88b7110a230c3e088830f960ad40df8a411cd2397c7358e7586f609fc34586091ce700441db85969cd70c241b88e6a9cbf24bc3228e5e948324bc4b380df0a060104520821b0e0209fc3228a810d1639c630689fe9483155c2778a409cdf0c6c0c64e6d8c9e396a730c31d1cd20dfa72dc6bd0c3a1a2c368827f06120df236dc0410a0624bc4b388f1063a0df41bf8295052e062c046806b07e212a421484710db539663278e59137d2a164fd8e471cb627dc7308a849cd70a940d082149cd3057c0704a85940228144df8991059e1a8444e889f118e193c37286c513f224bc07085511509399e365870a950b24bc47886c30d8a27fc4fc8a850a4939864fd8e5b140a27dc7238a010082140c06f89fb137e39843278e658dca398e463889f113a3652730c64f125e259c47886c30d8a27fc4fc801107da0b0c27886a10a9a395c0468609045629ca72dc9f7125e259c72d86fb0dfa155c2a78ab513f209bc1be831d0a62280a72dc9bf1c8e28042b489f7080e0d3c3828a030c3a396c4c882cf0d42226c45088b7110a215c44188670b12068473086450d1616bc13f8259037e382410a4e61925e397e55180e09cb71c1450189bf0082393c72d4e578ad2226c45088b7110a215c44188670b121a2c2d781a11cad39762a787009cb71c145018e598c3a15a4729858903420b0c35088a1110a220c433868b0b5e395e13f8e55837e084a729c857116e226c6ca4e518e0a392c5014e4f8c8a39363808e4b8a9e392629889f89c8f27dc722c5d919b9390e3278569118e232444f888510b22194441858717d21a2422d83890759050e0ae8143031939061e0806a9c7f2ccc34f4e299c5216b271ec5870d120e7c24c84289c771a2c0d0827f042538e62ea86b49c6f1a24686cd0d10c138d62ec86ba9c670c6c0624e31888e0e72717c6fb0dfa12540b6808c9c5b221432288670b6538ae25c89f89c531a642724e27893210ba712c899118620ac44e889f118e34a43724e23876e10b2710c68b1c3f1b446dfcb6b10fd1cee1e085968c7b26a40ea89fd0d5222844428867110609c413c81bf0c7a2814327873a8c7b26a40ea89fd0d522264461882b0f96227444f884911422214433880f04e209e412a81bf12ca23bc4968dbf0c8e19444ff863d13ee0f6c2d884130d32139462d82b102b200ec70ec0791bba1cca31ec27904ee18f43804dbf90ce220c39dc6890b5e18242b8860113fd18f62538645125e259c2ac8557011a09dc37d827104aa153c4fc896511de24b42b385330a6214bc501870513a605e40c089bf05921aa445088851106203c31e80570e761cf445488ad0e8e1cd403c8481082600ec6df86009c371824349463d85161a4c30486008c7718ec034863c9c2b1914194892f12ce38543768a049c3329cc0084e17858626fa70ac34b1501384e35f8ad29c2324bc4b386d10d821afc4fc89ff0a4e04bc5404e0f851e01e46ee87b49c13274c3828a030c8a27944b2892d1c1226a42e885d713fa27ec2b4861d0b12161c2d686890d160e2423c8235051e38361f28e0b8f6a200645488009c1319140e489fd0b9219a44fd89ff0c3a15ac34581df0b11381e2c4858f0ada0eb2702c5690c9e16ba701cca71949380603380650c7d2aee2928251028e2aec0354dff82d605bc56e4dfd87b61a7c65b84e69bf70cdc3744df98d462bd41524df78ace37d623c84e09be7129c323860d0d1137c63508b330b6137be2b8869a95af2b5c6f6c0230b392f560198bd49bd70d2437d4de9803e008c26b4bd797ae0a9a6f3c4fd09a92ad60468ab50ab21bf26edc1b11bb633b26f2c9470119378e0b584f89bc315a42b58a2a9bbf2f8c0f74ddd91521d1a6edcb3f054937661cc844e9baf286c28389e89bab16b45fd8586997f1a6c65f84e09ba7007c01184d89ba31c0437c83430e2121de45488769b9f06b46e6c30b05491da603c80db0e9a21e43b44dcb860214aa6e4cd8309c1371e073811e9b8b18842c44dc38e061be26e0c6bd0dc936fe3048dbd851a1a4a69bc09f01320f441ed8d369b7715a46964db98b3e165c6dbc5d5198936d644f839f10b2161a6b6c5071ad9208e44f88229b67227c42c4da783420aa248bc8d9122e0e6c008476f913e1dba660cda71191204666088109b631c1c35b4daf85da1ae26d6c89f101936ae27d8a549a670ca46994da98fea1f526d3caab0b59369606384f89b471b0c3734cff8652256c04e809b065e257c18e837b021a33fa6d0cb270819367e1fd80e109f1367633486f89b3719143444d998072255a6cbc2e506f5))) (q (q (ReplayFast.packedGroup 6 0x264462ec0d118b92d564978967031202341f98ca513fe19ac2dd4a9d913622dc42b892f12ce1c145018b550c3a27f42c481d50ad627fc2988669153a27e2655c37b13f639f44df840703ba24bc4b388f10e0e1c247498a051406050c72186bd13fa32ac1bd8143060e004435c83ef084217042dd839d03aa123c2fe867c995727ec478821d034232ac72789fe9cfb26fc36d840712ca23bc4b388f10ba217644fe8a010ad21a7c44d8899116e230c42b88b50f8220ac73e8309063a0c6c18c8a03058601ac30e82a7054a114c2c386d103661a5c09f80570e821cfc43c88970ec21fec1d6800707c2316c05e4e7d937e1b6c2ec8a010d3e228c42787731142221443385d113fa101c4b288ef125a0dec0b98c0316aa395e5028be91c0a0f8c1f08aaf1d112d561bd81730e0a2d545014c03806e01044c880d1059e03ea5aac89b116e215c30e8ae3034215a42c3889d113e2124450888510ce220c4b288ef0426395c0df8b550b621a4c1f084a5075a15143fd88970e7e06cc02b40e59806175c06386db09ba24bc47880e5052a0a5c1b880e701c605940b68e9300220edc74b8701060e08b42fc859681cb26fc60185d7018e1b6c26e892f1cfa280416186a11136226445b88c30f821f2c15a81bf043639ac020837b02be039273ec92f09ba3a52601ce7d052a0a5c1b8892f0db61374071804113f6300c0638e931d1a3a5e5028e8913fa281449788f11d0e19140088e9187de16ea746c92f01ce05b40b28e8d0e020c1c4fe8669045939f64fd8c030db6137473e8e97125e1b6c26e8e910e153a6645b88b50da13a4618e8e9106f53a5e4978e9581c63a4e28686b89d23057c0734e438c9e0d3c4b288ef0e12280c35e861d1b82231c46288c91c86227c45b88850ff6216443288b51106225c5718e050da21a2c3dc81cf04760a3a73ec9fb1806031c36d84dd125e1c1c3828a011406187434f889b113222dc461885710563a442c481a11cfa0872748c69909c53a3e33487009d1b280449787051406039c30e869f02da395c745c6450e01300e7458c0314093a2e2ec85d113fa031c36d8e898c9e3a1e5008e839c4a1a7a601c5d9140217444fe86db09ba24bc3828a030c3a1a7c6018e7d8082038a601c4dd125e395c322870102da039a36dc9bf125e259c4fb86db13fa0fd42e88cdd0b8216ec50081bf03aa19141618ba118062814350889911861f2c720c2b5018e39f25d0c92f12ce1a8444c88c30f960ad406384f9174239dc5024ba18de22e6a520c22d060d1b6e4fb89bf03ba24bc4b288ef125a259c4788a410db615f42eb8cdd14020b0c5d08c03140a1a8444d88a1116e221445a87c11106396c1be837f04fe0a5c327868b0d22182424c8e41132239ec36b8a029cf70b0c35088a1110a219c3278e6f113a227c4638883113622dc3e086bd0dce0cdc19a8e7a9cdf07342ba85ae9c83175c2818041031639042184e5b92ce23c4184831d06360c641528a0300d6068435e83c11d05300e37d86fd1c8e155c0208ab5052a300a5d0c5d719ba28044df82c30d42228444288831cb609fc1b88ba1140a193c34586090dba1c2a5d0c295125e259c4788b9b0de22e8427c4e5b8bae26fc66e8a0105861a8444d88b70f82396c44e889f118e39bc5028cdd125e259c478870b063a0dec0088143076e0fb41ce83070b2e17ec742cca513fd39be4c885d719ba28044df82c30d42226446187cb11422214433889b116e1f0445a834f125e2594496896711e21b843828a031cde0c2418d83191cd60a9403581bf03420f0415a82b1019a3a042d786951d071b44304859a9d0319443298c0780f2301c19d4e6f86f600440a183b707da0c1c2cb839d048a17ec730c46b0c81396e2818041023a047c056837905522fe60d0821c8db727dc497896713f61b6c5fc8e231402391c5028991137e0b3c32786a11136228445b8885116a220c72d8a03063a0df413f8cfd0d15391e37d86fd092a156455a829506fa39bc1c14e238bb2140435d4bf98db629044fb8e4714022fe47118e61140939fe32c86e49cc326fc4c882cf0d4222844428867113622dc42b89fb0ad2193c7028be9037e0f4473f89fb12ce23c410a81a10b12182c30e89ff14060c741bd81431c9f06f411483069c4728044df8991059e1a84450888510ce220c44d88b710ae27ec2b4892f12ce1c14501861d0b1206847118215037e393c2d74e2384fe0a54345864517372a8c5cd870097f328044df8991059e1a84450888510ce27ec4b388f11c4628143278e0517d206fc1e88bf9084a1c2c18e8e611cff0a5473ec4f91cef24bc4b38e771b1202342a889f89cef15346c489f89cc3084c1bd8143060e397e12181bc97f324bc4788bf89cb312540464e23940226fc4c882cf0d4227ec49788f10e0a280c30e8bf9084a388a71ac3ed09e91b6e4fd8a4113ee140c020811f0312398436d8a031c6a28044df89f71cb2397c5024e618a06010408f8a8514020de44df834f12ca23bc7308a051b2a193c2b4840703ba226c4508e57116e221430f862110ae220c4338e0517d206fc0e783d1042606842c5839f07120eb421487fb0932225c34887b9051d39864df87051406397e161861d0d42388e7278e56950b176435c4a41937e27dc0ee892f12ca23bc496896711e2031c542857d0bae29045028cdd1402) (ReplayFast.packedGroup 6 0x25944968207140a1c2c7028be90c9e073c2cd86db8ad22b8c2c3868b0d1206cc1c4828f093e38322cdc6090db9081e4fb85d113fa15a407282bb05ce28044df86a1114222144338883113622dc42b8407069e24bc4b38207173619142d781cf1c11081e4fb85d113fa15a407282bb05ce28044df86a1114222144338883113622dc42b8407069e095472887010c8a38242d740e598060a5c13f89bf153a1f244c882c10bae039436d896711e238e450086a51136228445b8885116a1f04441882f040e2ecc0b9837f063601ac1e08e5b0b3628143048cf6905f1f244c886db153a039471c8a01137e0b0435280d11132230c3e582b51056228444288671106300c13f8e3909ba144c4174c03937e2a743e4899105821b6c06885d701ca0df41c1830902e63a345d98e3914012ece3528bb318051f2647880e5008226fc54e85d70db624bc4b38e3914020b0c352889b113a226445b889f11861f04463882b1a4a0a5414b87c91cae062c0c4806b011a0f04254842b07a20fcc24989fd0df628143278e949caf0dfc20e8e55861238ce05682a69a4b0df473a821c8ff322b43fc4b938c121874576cc5514052a764fd80e5137e1b6c576899101a22e4c13f82951c66280416786a5114222144418d2513fa174472b8a9c9a4b34944df4e3381ca2d525c9c9bf0db62bb44c880d101ca0df41c1830902e60b045aa8a010d4a226c44c88a3116e230c42787c10f961dcc15282b51806068472a4b558bb21ad2576c9fb01ca26fc36d88f115da09fc14a8b9314021f2434f88a1113a221444f8883118e34944fe85d11cae28145aa837f1c66107272bc6fb0c8a19a43458e2f8c1627fa692ca010d3e2264461882b11422214433888312ca23bc49685691cae24bc4b288ef125a259c37d86fd0c8a2a4434885af0b5a27e424f83e109722abc27147c981ca2e4c36d892f12ce031c7178a051d0e1f2432785d113f92e4e2ec8b598a1a1aea576c04113f603944df86db069e2594496837d06122bb450082c30d3e226c4508899116e221446187c110ce1f2c15281a1043a084c2e881bf13fa0ad470282b10ad2036474085ae95db176474944218c8a10822d0c1450189108627383d10b7d10760208116882f05cc1bd40e581ca26fc36d841d052a0de42d089fb0bae105c500869f113622dc3e08aed140a10844c880d10f9110864df8a0105861082576c9bf0db6039420e85a113f60a5420b8a0109ba1a7c451884f0ee62264461882b0f96228444288671106226c45b87c105860de413f834f12ca23bc49686e10e0a280c21089910a26034415a82b304c620bc601817d02ee0cec3f087e7115a210c39e874f15c201e4345847b0d2520be0df85d7125e23c441789fd17261702417c7d50d2238a424c83d1085d1f562d584e68843175c497896711e2010408b80ad0552068410c81db00220edc1f780c5085616ec03384890955105e2eb837904fe101c383870919561ae45028a0313221f5420b8207084216723eac1f51a4a1f5220bc5d712ca23bc4968219034220bc4fe85bd0b82191420b8b5f1d1120be16080d10d7a193c6e088c7113e1f0c3e7882f111e0aa415a82b309ce2bb4057833707c62aa254eca050f933a1c3278e9b13f916864df86db01ca107454e8b5914021a7c44e889f118e22844428867052a09fc497896711e216845028ca513fe1f240df8e0513fa00441f785bb0c8a19ac6c4808d13f23a760978b8e9d37280434f8899118620ac74384e71d33191474bc3d10b751f26500869f113a227c46385a1140a2264461882b0f9227f42de85c10c8a0f4474ac6e51c871a5c2704b5986f209fc20381dd0e0e1c245028a031c8618744fe8cab13221f545ac8e899b8239ae687868a8fab034413f81dd12ca23bc49681bf05820ad43e887d5110a220c2b2869299570104286811e953b107414a827f0db617442ec89fd14021a7c3e4c89d113e231c450888510ce26fc2d08a051d12193c70282af0dd916864508885110624bc4b387051406187434586450e022a44724441d937e1b6c4b388f1153a175c6558309063a0c6c18c8a0300d60f0473585d70e0e1ae4502850d0d7a264406882c11d1a10743e481bf03f20ad42d087cd0c123a623e4c21503420a943e487c10fea22dc41a88cd0f9a139c6e082b50b5619142e14e8d843a086c0d081bf054a39f65b082b4995726fc54e85d70db62594477896711e20dec0b98cab14020b0c34f889b1132228c45b88c3109e1f043e587731806087410d81a1036e06fc15282a9056a04f406880d7132202f40c5875f00d6225c229873f00ae0c4c50186370db932ae2eb840703ba2594477892d0e0e1c2435c8a05140614344c880d105821f5415a81bf043600dc20e80fb0ee6213c4658dc10c8a193c2e1c5c313f91f5606886bd0f961f5446187f5108a1dac466856701f637046fd849f007e195c70e4a9d937e1b6c4fd8e7d153a0c2418e8a03195639ae50082c30d3e226c44c88b711861f043e582a51cd606840df821d056a0104727c0d1132132ae4df89fb0e0e3a4c50289910d7a187406882c10da222e444f87c30f9e0a9415a81a1037e085254ec9fb1cfa26fc36d840706f605cc6558a010d3e228c42787731806087410d81a1153a28140df869f1132230c3e5889d113e231c450888510ce38144fe81d516aa)) (q (ReplayFast.packedGroup 6 0x195c32786550c9227f44ff85cf0b7616f41e881bf03aa33d44c887730e8d33d606882c1056a330c273477392ce23c418d82f915051d1e253892f12ca23bc496896711e2004407483d107f20e6c04685ff02a20624304807906f61d1c13f88a90d261ccc440803b0b87227c4068412840f03944f282070ee633d450282e71816280c71c89fb094e170a67ac77305ce24bc4b38e471767141435b4b4f9c3e1a223b9c20705ce03944f289bf0e0e1c245028a030d7a129c3b985050d5626441608b4f13fa24bc4b388f101ca01144f284a717660c2418d831906e201ac10e81a1037a0a943e288850022220c1dd8b5f0d112ece497896711e2039402289e5094e2ecc13f84210d2133c60df8c5f818e0ad25d9c21b06f607540088e6907f616ec27c81631cb12d3e4f284a7125e259c47885a30ee614143558045169e1a443448df304fe182430e89ff043608744fd81b71516076c008827914852d3e35e84208ee7170c4fd86db8baa1ae22e1c6bd0c3a1a24210c87d118623043724207840e191437d8a050c9e2dc44fe42078c8a24bc4788707140a193c4fe85cf169e16ea072c0e505ce28041728991137e081c0ee834f080e0aec2e18a050db603443528899118620ac3e582b5037e3a0c32789fd0ba2108236dc0e505760b9c50089bf03ba0d3c20382e51322081c2e18a050d42226c45b88b50f821dcc44c88c30f9627dc36d89fd0ba20fd45d98c5f03fa170262fc9670702050c18385bb0b8209d40df8e409743369415a4a9d8d7a1b4242bc56913f51b6e4fb8bb303ba0d3c4df840701ca0aec1738a0105ca264410385c3140a1a8444d88b7116a1f043b9834f1322170c50286a1113a227c46388a1110a219c36d8e108ee70c2418e8a030d7a1b4430e89fb0bae396a36dc34f1322170c50286a1113622dc44e889f118e228444288671cde228c42787731106215c497896511de24b44b388f10db627ec6118a030d7a39ec373827f055e0e040b98011070e2e8236dc9f712ca24b454e86da905f0e244174bb383ba0d3c4df840701ca0aec1738a0105ca264410385c3140a191432789fd0e2f0fd462245c399e6170c06886a51142226445188851186213c43387cb10561dcc15a871705652e8607d80f7007e02bc5cdc735156b317c005482f8d161a24147845b0f760eb43fec8430ff91c5e068892f12ca23bc49689670df61bf465a84e7097612f425c89f9152219d44fe8e6f07c6002c554871302aa22a407d8733007d170e679892f12ca23bc496896713ee1bec37e85590aae153c5408ab513f227fc12a86750d4a1b1c4fe889b114222642b888b7110a230c67a888d1106219c0e68def19e216b425f800b0e361c5c44b88ad0f72200c1f2849f0d121a4411c828e840f26fc07282e714020b944c882bb0d42226446187cb1056081c4fd85d7105e034415a8b9b140a3a1c0df85c29737039415d89bf05ce2804350889911861f2c1728991105e034415a84dd040e27ec415834f0e0a280c2898b9b0d42226446187cb01a20acc15a8263037e27ec2eb88a1110a220c44d88b7116a07745d089fd0b7a1bc43348e7119ed2e86350889911861f2c06882b3056a27ec2eb882b113a227c42488a1110a219c4b288ef125a38a41e883e107c632d425e8aa902aa2ecc7138566973706fc2eb85c2905f03941738a0105ca26444df82bb040e27ec2eb89f7105e07745d089fd173628144fd8a010d42227444f88c7125e23c43858e850c5a39ca708c5af1c1b1a543724d259a4a0a3c45687b69c13226446187cb1142221443382b50b66031c1e884f697370d3c3828b9b14052e862eb83f50b8206fc0ea8ba097371a84450888510ce220c44d88b70f8222d4497896511de24b44b38e6f1736073c72686f119ee189430689ff1502054469288ad0e921edc03c828f093e1a42692c6251cf133de4b288ef1c112e6e35088a1110a219c73786e11132230c3e588ef125a0ad42d782b10b660564064857307a2002c38d889717421f8c12a833a905f08444178a0484231914108420781ca0aec1738a01137e1a8444c88c310561f2c44d88b7116a215c1728991080e081c5cd80d1056a349467b8e871409382634586891c22129418a831314f70a3c02b8a7b0f6d34960df80d10b87191427383d10b56170a67bc96511de1c14501861d196a1a5c34c86d10b0e0c541898543071a300e02b83ad0e7e1fee44b87fa973727dc10380e505760b9c50089bf0d42228444288671106226c45b8857080e0d3c0ee8965125a1f54502882f153a2e6c36d89fd07ea2e840df85c08db738140e786da973727dc417840703ba259449682550db627f41fa8ac983aa170236dc6db17d12a766c489f9125e259c47886090c1627fc70c822b1cee14945648526905f19143278bdd13f91f5615d82e7140226fc350889911861f2c45088851106226c45b88b5069e07744b288ef0e0a280c30e82110c8a1bc4708868b0d120c5418984a500ae1cf445687b7051e1f2612d8259056108467288700840f039415d82e7140226fc3508899118620ac3e588a1110a219c441889b116e215c17289910ba208444fe820701a20ad43e48a050c9e38923e4c4dd0ad21c143ea8a030a2638a430e83d11c79081e2e889fd01ca0aec1738a01137e1a84450888510ce220c44d88b710ae0db4203834f03ba) (q (ReplayFast.packedGroup 6 0x302c501488381ca0d0c502864f137e0ca435e8e630dcd21961b282e710ca2d544f2486586ca0b9c71c89fb01ca2e4c1a18a050c9e129c441889f10ca2fa41ed89f70d1221f446188c1068628144978967067e0d0404683290dce368c36289ff13f211245bb8e151c8d220e4408b930d1120be0df882b85621f3e53586a286cb2b3450080e50f9e0d0c502892f12ce0cfc1a0808d065220bc4f284a70d3e227444c889f1186231c4158e4311060d9454748838d3e227444f88c7114222144418d890d12368c4fc860913fe0dae224866b0bfd0d960728329125e259c19f8341011a0d0c50287cf159a390c1b583650c8a371c2e24e4387a20ff44fb8e430dd1371e0728343140a26fc4978967067e0d040468329040a39444fb850f0dd2371c34b8cb51321394619486e90c9227fc36289f91c9b1534713c4490a4920be50083f30ba22a3c4174acd8f9e03944978967067e0d0404688f10e12280c72685cf125e259c2dd8acd092a14c47134e4d87f20042725c62d0db9391e1818606905f20bc34f48b587e213c242cc2290c091f3e4fe80e50686281432787cf140226fc19482c30d4220be44e889f101b231c37647cf93fa03941b28369137e0d0c502833f06520d3c0ee892f12ca23bc3848a030c9e1af437388c7118a232444f88b7110a21643e7880d10ca22d4441882f13f6175435c8e4713ca129c34486090b2e0e7c20a81db006e086a723ccdd0a1a27dc4c88afd85822a5a417c6bd0c9e38142b4861d15c62fa40e786890b0e1b4411d84a7105d21ce442887295db0fd427c4ab195621b42570c041024129360df8afc90df2d446e0486785ce38e23e5cb3919491f0e18387c18bf614a23cec2a50e93227c3e1473d9136186e45b886e8c332bd435141fd8d7a151432f80790e9222b439e879d0c36186402b40f38c5e17fc234859681e312e44fb40e581e6280407289e515da0b944c889bf1a72226446187cb11422214441889b116e1f0415d80f103ba07f45704211846a0a920fec0f3140203944f28aed05ca264469c889d113e212443380f10c8a193c4fe82111406293410681fd0b79293618e838102e62ffa108c86701e6280457682e5132226fc69c889d113e231c44d88b7116a2594477892d0d7a195432b82111bf629343ce4ddd9bba01e2576c0f3140203944f2869f113a227c42488a1110a220c07884a715da1a4413f8e4695db26fc0798a0101ca279434f88a1110a220c253889d113e231c424886701e22594477892d0cae1954723827f0d26182457682118d7a37ec2a282109c8f0e0c0b985669c530914116486781e6280407289e5140a219c1728991137e34e444c88c30f9622844428883113622dc3e082bb01e233cc0ee8ae09c230f6c7144ae193220d3c4b288ef094e1a24348860904721f2414787b7115a1cf4576874b15c1298624c856690cf03944f280f3140226fc0788e47063a280c16186a11132230c41588a1110a219c4418a6113ee384437d4e4786fe05cc720c4a71c131a7c692c89d113e301e4248566901f08f415247d5882610541c483b08f3b1b4418a83130a86015a31ec26704ca0ac2108ca4d15c103c610880f301ca279431e82e5132226fc1b680f08e9702dc18a82a681e31b845008d391132230c3e5889d113e21244508885101e220c44d88b70f821c2c25380f10b361a22078c4a70576259449686450cae193c32a89fd0ace05dc03c874b112e1e7407885bd0b7606fc1e882b501da104a078c9fd0576077449682030b9617144fd83d1082603b407882b5055206ac0e9421181e6280407289e50c7a0b944c889bf1a722264461882b0f96227444f884905760d3c4b2892d140a129c10889f701a20acc15a82630ace139c0bb83d7180d084607289e5094e18f417280f30a2e1c145018a01132226fc69c88a1110a219c441889b116e1f0415d834f03ba259447787d50422392c34886890e0208e430689ff0cd227f47048e6f039e349271ec13f054d389e29289f88c7b18f450180f3140203944f2869f113a227c42488a1110a220c253831d0ace05cc1bd827f1c3f166c349474380ae210c3a1463d81e618f47334e198972138231ec0f3140203944f2870514061a7c4508899110a230c4418867105629844fb863d1c23129c32286890c1a27fc33489fd1b4b0f6c67bc5ad15231a64270463d937e03cc50080e513ca1a7c44e889f1092226c45b88b5094e077449789670e02159c298817313f22a4414a837b05860c2431e827d045627fc5b7c6bf150318343684a61937e03cc50080e513ca1a7c450888510ce220c44d88b70f82129c0ee892f12ca23bc4b38e4b0e02191434486910c1a1874312862304fe27fc3348a8113fa39bc1618a6106120a940da879510861d0c2a2805694c30dec0c4815f0a2e13ca430c39f08191dce2538d111b811d1e13f821c840f220c442884a81e7081c0798b6e840f0b9c0798c0b1406081c4fb80e513ca17542e789fb13fa0f6c3a38a0517d2218c43088b7118622d443e8e6c8e8f0f6c2b48c0b1406187437d864514c103ce07289e503ba2594477892d0e0e1c245028a03094e1d1c6e088c71192227c44287c3101a220c34486090c3a151436789fb15c217542cc85970e7a06841cf88ad0556105439a82a501e600ea3a3c707140a081c4fb80e513ca26fc17381dd0c8a) (ReplayFast.packedGroup 6 0x1cbc4664edd8ae2361a76dc5710cb21c9c46286e49db31d6c05e4ed789260ffa76ac5c70b753b4e1468c8a9da30ef41ce4ecf8c2229f2766c2830d213b2e05e871f0ec13af62858ebc9d931d7c39f4ec79222261c51b8ebb13c53b1625384129d8717343594ec1812e024c2b3496f92de003c41b4ebf875e002c3ff4ebd85d21ada75dc6d50db20c9452f4eb98ece350a75bc72711893ad60c187230f0d3ace016847d07ce002c4034eb18e36205a757c4b909c53ab616a82d913493aae16c82c313453aa62ab8559001d3a9e2438491085d3a96252849f14fd3a8e34b86bf09c6266c06889c89d4303442734e9f9d3e268c171898a9d3f0b3c16689889d37272430989c49d2b14c450f4e8d82c60632743c491091a0e72740c081010a157273dc035006213d273cc9991be6263a73bc487095939d624884049ce71b0435f8a1898ff15c463f4e718a62286272fce5f1cdb28dc3098a289cd328dc5188e678c8e17aa72fca371cae28a23f9c7f312e5396e6f086130b0d396644788431caf15ac2c34e51810e15826f6c0211bd9391e2538039082516de2ad84950ac2021c0b6867f0b6e13d2721c4950cfe157e04385628ab7157c044855a9c2b021404085629be31a5c2718a8f99860ad24a7c16d01cd011e04c80469297252c4d182c71311252e16e82c51315251e306861d14452426484897f00d5250e2988a14927f265406889c292770a6412582410c0124de298883692670e641dc8922925f16f42e2841b0bc524ae01a80330b89249e2d884df89be0ad2491c5ff1162190a48fc2430b3d246e22584430792134248ac507121b173435c48f9877a234e225839c9187141c45bc5d30d7122c62ff82450c0d22be0c082dd06c5090e12181b8915b2e9c1ae401191ea0042453c8f1114d227e474889e912f239444b4895921a2252449c909112522464888890911f2414447487991da21e2429c8dd10a5213e480884e908723f4421483d91c220f241bc8f9106d023646c808c8fd3235c3f4402f803a00ba012c8d1004922ae0108e5e915309a45474047803a011a021c01d0085011600e8044807b024401e403b812200ea01fc091007d00f6013803c8077009c01d403f804e00fa046c8d30119003e007808c802324cc00848a7925e004244fc9270021225e4918010912b252c0084893928e0042448c94f0021223e4a1801090f324ac008485392360042427c93f0021210e49d8010907b247c0084837926e00423f4c9150021020e0418010810302040084035806a0042019c033002100be0178010804b00940084085810a0042018c0310021015e3f4805680171fa400547bd8fd21ef23cbc7e90f2d1ce63f4873880f3210c03c472190861c8240cc84310311d0643c87408e4721e4391471f90f21c7a38dc8970e351e4e44b87928ecf225c3b3475f912e1d7a39bc8970e6d1b2645686c8906722b441e47af915a1eba3c8c8ad0f211d76456875c8f1b22a43c644c39152130a3efc8a90fbd1eb645487ac8f3322a43cc476391521d8a3acc89f0eb11d5644f87548e9f227c3a7419f916e067a055c8b701551fd645b883682b7230c0ad47538fea1d4a3a6c7f50e991dd63fa87748e8b213c3a2481d909e20ca364c8ab0d911e3645386c88f1722c43644789915e1b2234dc8950d351dfe449869a8eb3223c34d475791221a6a2bdc8530af5130e40e84c2833f1e240cf47558f16067a3a9c78d033d056e3bf815a81571d4c055474f8eaa02aa3a6c75901551d163ab80aa80f31d3c03c47418e9a01e202bc74500ad1cfe39f80568e471d0402b400b8e46002a390c72100151c7e38f800a8e371c6c00540eb858203aa6f7c64f1d0137562b48dd4955f00a45574aa980562aa26cfc00f1b3d309601a8c248e2700643894dd98ad237c20bdc2d302f532c63818cb0977b191c5de4cab85d632aa5bec2c316f9371e16486a295ab00d456a40dd805203720c1c093030502f600b80bc851f025414741b5803206d206dc02901b5074e01581d283a300ac0e843e5805a0f921f4c02d07d10f9e01683e6875f006c1d743ad80360eb21d8c01b076100f600a803c8077005401d403f802a00fa66ec6bd14ad332e35e86e695a31afc5684c298ba633725dac70918a92a3e04e8a8e972700d45da44ad813e12b2202c03508090ffe01a83fe880700d42014401806a10021e5c0230795011e0178046895f027c25744ab813e12aa060c01f0181030e00f80c2818b007c0624299813a0a620c8c09b0321010e01780428327026c0c94045805e011256dc23115b5063604d818c959700d456540e180620382071c03101c5075e01981d681cf00c407343c780460f1a14dc09d0535063e04d818e83b300cc0ec41db8066076a1e6c02307990f2601183c8879f008c1e741bd804206f20ddc021037506e601081b88287026c0a145a1803e16825aac4691bb12b360118c288e2715a42b98575001606d438988a90f1d2a3e120829a94d70604169835e9183010408f48658c92231c6d1436587fa1712072c3651402219407289bf068628144978967067e0d040468a6b05862d4419486e71b461b144ff89f90cd62302535c6450c9227fc46089f90d8a398c66548c18892181c44ec3030a510d96432836516e1223668786e6910b22dc4468dee910711242ff486593fa219450083651106))))) (q (q (q (ReplayFast.packedGroup 6 0x46408b86b10a1a0bac6f688ed107a23f40d883a9054a2cfc2c750bd858e1dd405c80f6a17713f46f450b982c6063a85bc6470b5942d60d98d4aa16718c4317806aa16307242b982b501ae1c6a857c4e51b0616c2856c3db007216c4855c40f082542a60e480d107b600e462d8831106a2dec3ba8da903e203ec1ab82b6a14f0f6c01c8c5b1fc6104a852c3e107c6293a851cda90d35428636c86d5063e0c84238806aa13f0c84035509d825a14a284dc0ad09a910161cb8404a13303444d050978ad233b46ed81c910aa0c3c5738a690b5e0ad415881591bdd42563449093965e1a82848c25f0336088a847c28d0d21423618782d1211706c43ce50898ad619242c39087995e42165dc887e911715ac4458d52a1070acc839832d1bb9420622a83aca0ff222c2c3507d8ade1d62537c1ab14dd18a618986290da141ee2b78726a043193c35e86e50c9e15a435e861d118e23144648db3199e2dac6b18ae30b0e2fbc70290210da240fc345823b08c209640a08a7d0f6e3374147507989fa13c283bcd0d0d1541d60b280e0a0e70acc13182b4a0e312ec1e984e4a0df02bc153506d8bae41ae020842c94f315c453c5069801e00c2833c4f509222e4a832c4931725418e1cf84d096530aa459f8b28a0c3025c048841512c12bd605c8d3915ea0a9a6a7c65507ae353a82fc19903692efe5df88b29ee3005c00a81eb16223dc446d505d8eea20d282dc61d0d1141662b58758985f0b4c617505788320e5c1e450559496414e7b0885aa0a30e6c24583fea09f333c6098da49aa706c46a94b4396861332826c6e5194a193c515504b8e5a41265fa8ca4a08f02b426650459ac61a22821c027005624e4820c1b103dd40fe04b80950d2140f632b86e696eb18dc5ba503b9ea606c44b8503990fe1a2281bc02d0052139281acddd20671ccc01e503194ee310a817c3ab0c3e3c7a816c2d905a2277a815c4a70a86159c2a28fcea0530ec43fd873ea04f0a2434950258a8a150c62150238c4a1b42810ce050c3a33a4571501f85ba06041b0501d8c421a2a80dc575038616ba7e0c62d0b923f043005019873211a41e450179f56136280ac5d307861672809c3db0819404630f8621201f1cdc39f500d9fc61032805c4a508c61a227a5c1a11e9540261e98feca00f0f0c8015005815a1362801c4fb09a1400605080dc9fff15a45184ffd83422a7a7fdc4ff09a93fe612d81f09fef118478f4ff58e920a9a45bc50d116d3fce31186889fe3129c4d34fef8b32167c2e983c697d72fac1534cc18cc60f646608b969fdb12ec2704feb851218943454fe9982613a27f3c0971d493f962738fe3982220227f0cec11f5e159a7efc4b90e4d3f760df8e049fb712c42704fd9894e193c3444fd78b9a2f727eac80307c92436286890c9fa70e541f34a558a0229527e8c5670a5e3f3e0bb8a7e9f9b12142554fcb8a0e3dba7e4cfab0a4d3ec67d885249f8f1d7c05e4fc58b3e3f0e12186049f83090c2cc4fbf8c123d2a7deca330ad628927ddc4a71f7304ec2b34fb78946183c3444fb5837e2c4a7d9cfab0a513ec60b485289f5f060c3a087869f5b11742b34fab828a03027d4c48108193e9e0a284d89f4b00e4785c4131e1610527d1c02d004e3b144944fa18b922f727cfc3d108253e760d182a89f3718b42cf4f998076104a7cbc1bf11422aac2d94f958cae3b327c9c49b07ae104a7c8c5091edd3e3e77d85ae9c9314fc7244f8d8786135a7c5c64f13f93e260ac815501f53e1e3e28f85978610325becb7d11c53b2676480bc9f0729243684f8181423dfe25e84e2979329f45e48a4a9efb19645164f7b8f06292c0c18f798936159a7bbc0ad1bcd3dd627e850b13252f265e485431d6a159a7b9c017002a03bc07c4f718f8e2ec407c4f6f878613427b6c4bd014e138a7b5c1831bed3da605a82aa9ecf12042704f65982a2e5a7b1c3a908213d862b7856d15693d7e25a84b7156930863e38bb10f8a2f0c05c8039075230842b284149ebb23143744f5b8f4607b27acc03d03dd3d5e2868f389eab12c45094bf18a062fc23b3c7251a86201c3b380db016a0f9c1d484cc9ea7024404a81f29ea3097413281ec9e9f0e3c3934f4d9e2e292a75cc2b30c7a3ae406e4f4b873e167a7a4c0b509993d1e1d4858e9e8b14047614f438c9e276a7a0c8fd0c5a19244824f3f8c92288a79ec64913b93cee2b58a0c9e73174c3594f378a0a237279ac8f511ba2ece1748bb29e6714347614f318d161a241418ea49e5f12d42bb8758979b02e45358bcd054d3cb625884e29e5702ec1534f29801e00ca22cc5ed08b217d2793c03908293c9630f84a50d113c8e304839f0b1d3c865dc8f1f8362163a78ec057108321042a54abb8db21b5455d85269e3712345aa4f198aea293a78bc5410a7a29f278ac2a909931a64264858a98db068c0d68c6c9e272cfc1544f11896a12dc53a4f0f8c12322a786c4c10e353c2e1c483e89e13182c783c4a71ad13c1625386490d113c0e4ba893d14fd3c065dc8bc50b1633ec1544eff8aee3bf625f87269df7071c0e18a4e9df313fc2684ef79afe1a8277acdab16362f7424a816d0ac13bce16c86a29de316742cb824f03713bbe40087f69ddb0a344574eeb839231fa774c4a713dd3b9e26682a91dcb0e7c0d0859c9dc718b436a4ee1960e1b9276fc6e914d6) (ReplayFast.packedGroup 6 0x346f48dd3106e23c42a7808d096223d286ec00d1d72226453488d711a2004c24f84a51fce310c84180d91bd200442a788369eff0a1431e868a9bd3003429690da811b003447288931d72226460888d711a2004c2aa85530a9e023447a825509c6138406c8ea5212a12045258dd31e2e23c23a2c00d21ba22522bdc64504f90dde14a827c80c7003444b800d11ca224c161800d0af6035c064801111ba018c45384ff1bd1018e2bd80a100c6003475c889b178a14fc877889480c700342bd80c911ba035c00880a10152031c011806300420ddc75c891111362d04266852d0a7e20dc44a854f09e613e429285030916113c47683a91f3623f22bdc00d0e8a3ae444c8a6918220acc83982b50af643ec43c90f9114e37a427d8f7f11e943e63a28eb9113229a4159800d1d7222846b1889b178a14fc44a86d90daa0c7487c50fb9d72226c5a08dd311e212dc1d48f48a1f3182487c88e88af7003475c889b0046007c01088fd0b3a432c47684a7218a008c01088fd0b3e1824194800d11ca224c003800511ae234425b90950c8a1bec48883370caa193c32486e30e4a15ec39350cb801a17242eb90cb109d43e6194832f12221bec322868b016a0d4415347459ba623c425b800d1d72226460888a306ee244427180110a5a20dc2a78527024602d43a247c3801a2394161889286ef0034472889305860034011801f218a00344728eb9113229a459c889b16822294370870b0e1e0c7425b80b5099a14b441b837711fa392c652890486ef15f403180610dc22394385870f063a1b7431f84b7001a0ea4265887906ee1d34159812306521f0a87bc5fb060d0dde00f801d001a031c06b80c900222374281811906ee04726e6c1b31b9943d619a863d0dcd43ce1158600a1bb003429f90db9ba6229a868c023003e003425890c589b2229a85dcf1110b6160c2664f0f89960aa275cc00d11ca1a8c4494ded84e2076a64bc2c3112d2d0e0d88b29992e1a824a7c16f02d20c1a472c94f001a431444a8f0f0e122ca446e850516861ab486888e511d92d0e02f801f003a048408e80df031d23964a790bb11e2003486288951e1e129c2038b2911ba141438189110e1223a426e88d711a237b435c88fd05760bac41e88e503620a341978b43016a02ec86d82a50616437442a885f177229a4397887f05660d8434881530caa3ae286ec1b111ae2344009902f21ba2b92878c56d0ade29d286dc7c5178a2a647ae869515c92d0e0d88f1321b52ca6787894f217623c45948b430a021aac4768ded075223f25a1c00d168621e4868894f217623c405c800d218a2254787870911d20b4c2e985d90b9a23f441e884f03620a3415487c516f607b40e488e496872ca400690c5112a3c3c4a790bb11e21c2447481810e06244403180210752129c8784b29801a431444a8f0f129e42ec478870911d2060405c82d30e0624440318021165223b42538b4321e323f47f786091e821a24876d0e5110d30860d88c2105512d0e4a790bb11e2003486288951e1e02e438488e903020b4c59488ed094e14f42a087031222235c468801321ca21743e38b43054e06ac0d9830918861b7478888e50c121334197858716821a547ae50e5909a159a594c00d0a0243442e985d90b9a23f441e884f03622ca2787c94f1e1e1acc006850510a61ad485d88f11bda23f428082bb0172431444a88ed21e2436c47082e711d2239487286450db20c2417a8bcd0df60cbc48850e5894e1b5436c860906121a241538b571111436e4768f3583622d0a787c00d1e1e23f42ea883d1e6a23a44a785c7109e431444a802100c642ec7f7862d120a191c2b88609112e41de14681c920ee16ba79ac00d218a302c44a4f0f801a253c26e8f0f1e6a436c87288ed129e42ec47884dd1e1e3cd405c83a9001a431444a90f1168606c447085cf109e15a42c38f378c1231525a1c3a915ca0aa434c8b429e1f23a4787894f05760b4c79b86b69e1f4394476894f217623c41d4800d218a225478785cf109e15a48768853017243c48748586a1e3217c5ab90ef973a0a9a876c50521d70bac35b4f0f91d24394476894f217623c400690c5112a20f40d8828d21d6217c5dc8b5710fe0a941848f0f0dad43ae1d48f1f21d3182436a50e5801a431444a894f0a02174c2ec85cd0d6e23f441e884f057606c4872885f19da182436b8309054a239418e87c5039223a45bd90e7851a07b2872c2bb129e42ec47884dd0f562d5c15480b91e6a23a4472828d039207b2871c0e101121002870c6010b7a437e13881d6a1bb15b42b78a70a18b253c85d90c49a4f072469350db8582225a659c4b1017232cc65a50d983620a3486bc79d0fde0d7286ac6c519a9057e090811d02be063a869ccb5112d4346011801d00c6433e2168fcd0861433633486faa197072441e50c98e0e227a863c3430e0e1bf2862c53f11e142fe1d583a514e1253e6e988f1001a253c29f8894929f253c85ec7091815253e85e891111ea374c47888e5096223a46a688dd00be007c00e800d057a14b441b90c3129e045c08c86af0daa1b643048309217d253e4a780e702ca149a861c18f02ba42e429350c1891a14a285ec7030db20c2436a860911ea374c47884b100be0034472831d11d20bd437e82bd129e42e485f885301a2060465a90bd106942fe00f801d001a)) (q (ReplayFast.packedGroup 6 0x1b5418e889f1ae2453c38188930d3e226c5e2915109b2003418f82fb064214a4234806aa2a30c2405682d5054d453e0068081010a1c3c2b1914d89fa39ea8a5c32f112d45260068031006a306c57c8853192a21e28a3c61d15c544fe006913ea28b05241c05143858637e28a0c6690b8944fe322864f1256213a89ec3330dd929be1d583a514dd44ee0e38f510b5d44e606784e2835f06bc0d28a70a26f034407b4821904213325a4c0b9169144d633690f2a2671b4434a8588a2630c4c6fc4b4987522d2479a512f861606cc151512d8aa213ca895c40109f129865308428850f0a1c0d781eca24f00e48935129874215b42c5512787aa1042892c17914fd448e1428fe6a2431b14374511f8e121ad288ec4b109c9446e2929119892a17fa88bc66f0aa61c0288ac1550dd1444e146830f1c41443e131910ea22306541524a6d94da0742887c25906b9443625b8726a2172c843dc5109814229c2883c3a9187e1a6426651058d0e0d8a881c6bf1109440614690ff894e1a4275cc0c71d7143f618582a521bb08d41ae474d816a1d3286dc30d1c7943462778428a18b403c01d434d84f60d32811c30f065e0af446388cd0e92334c39782a50562077c187835c98a30af46284f2b861a3caa7a0c3d709c13ae60b981189bd319246d14dd38ada1c6a632c569109d30962e786b8984302e46104beb81f2319415a4b8397d61b425b0c1d70b7924460eb85c4920b197c6ee49018c4e3fda476c313204523a619b80cd056523863518cb709c9237618b87230fb523665b082a691af0e2c21d47c39b520ad23a2c0d909c5023653482b48047216c44c402183920b345c186a0803b191c2b88b5c802709bc14c400d801a225c00687c31d7222645348023056623643a2808d0042227c0638013002213e4470891111ba054c1e890db05622ce44508bc311e2007407688d70c9e24041fa8ec511d923863828c2491bb023400687c31d72226453480230566031c009801109f2228c42688d70c9e24041fa8bff11d9235e3e18eb91132008c468cb390dd9007e3e486908027436c0068021113e1f0c75c889914d2008c15980c70562023459c80d901a223a448888f10026007646e800d113e235c468801f003a05cc7d78117038a0b9447048f18caa1bb2009c08d001a008444f8745063a1f0c75c889914d2008c15988e91222036486888a3109a304459c889b1772235c46880131ba61b7447886091bee1ba448286950b121bb40d9863d1e9923a66c9874491cb0d8409c835c80bf0a1431e8690804323a41a7800d0f863ae444c8a6900460acc06382b1011a2344009805f094e21e401088e51fce0364066801111ba23f628184f291cb008c3e18eb9114a1cbc030c17f061a0d7a010c1bf00c200740108255038a073c14d88e11202174410b405f80461f0c75c88a50e5e22846b1874500be1a4c1ae80638c1231ca02fc05f069e00346f48837218623943e18eb9114621346e988f111ae004c4748f170eca22645348023056206fc15980c71822018c468801f003a008413f87c9051a238410b856702f2060452588dd01ba046426e90d109c2143c1f185d1120123a601187c31d722294397828b06160d72011d0dd001a008c00f90c51e8224443a2808d06521bf438288e90656235c468832d093e292c38086450f863ae44508d6311362f140118013004243f434586090b3e23f43108f16a1fb235c468801305160d447958ea4a1bb3d044888745011a0ca437e870511d21c0432287c31d72228c42688a11ac61a441ab85669e83003419a832f066e227c86e8f40a19706ac1544f418e8a0c743e18eb911322ce444d8bb911ae23446e986dd11e2182448290fd1716292a482c7450dba182400687c31d7222845558d630046008447e8f410b3a392c3448905094e21e486585c918fe213a87ec06311a2004c88150dd801a1d14197889f063a0cdc19a87c31d7222846b1889b1772235c46880130d2a1b8c361888f1ba61b7472588f10c1243fc47e408d8e8a003486e889f063a1f0c75c8899167202344888ca5111e226c5dc806311ae23440098dd311e21b74725860911fa43f419a833722021b9432a8a4b22073d8442d858903563d7a880c00d011a244487e8337066a1f0c75c889916723294447874521ba227c18e8e4b11fa1b743048dd311e222846b1889b1772235c46880130d2a1b8c87fc5890d1206cc24f8f4ca1fb003447288930f863ae444c8b39011a2444652888f0e8a437444f831d1c9623f436e86091ba623c4534889b17720ac437486ed037e1a54322864f187e240443c85bd0ba22d0c41e50dda1ba0234472834f0e1d437600687c31d72226459c808d1222329444788a50e5e29a44508d6311362ee43a2806311ae234400990dd0c1218b447e8dd30db223c4184831d11d2305c1978f7f0d2a0acc15886ed06be16242c3865502a606541d28a4ea1f30b9474650dd8daa1d12046c7c30e8a00340118021011a18242cf88fd0c16223c36a90dd0de20be430050dd8dba1d12046c08d21f2437287dc30b1fcd43e63a282f50db14376046800d1d7222846b187450df61914345868921b64374605889ea1bb3ae444c8a690f920a2c86e50db801a436a046c00d011a436e2a090da811b3ae44508d630e8a1c1447488a50e5e02341458693061623d62b28362811b) (ReplayFast.packedGroup 6 0x20e00680829c2b003470a4081801a0202018c00d006102160068084806700340194e7b801a39ea01ac00d006924ae006892a984700346114b53801a2d4a563c00d158d2a2e0068a8a80d700340354a83801a2a0a52fc00d14bd2a260068a88a2af303c44c8a6918a2304444d8bb90962244c04788d50ba225dc2b48aff1912216c2f2915707c235141958a4b0a5a1b228abc569181e228455584b11132304457f8a6918a22294397889b178a244c04788d50b5a13946ec8653055e43f47a6514f811e235485bc0b9030244bc84bc0fd1e2e1cd401f4cf391362f14877490987360e5c1e88913011e01ec02d805911aa01fc02e83ef07f6258c2ae896b0a520bec182830112b633cc4c186d90dba1c1438186f10c12257c4848607057a1a8c253897b212a228444c88a30c9a192c6b18bc314d22134349840d18a23eec145846114fd33ce67986090c0a3a06306897a99e71b2c04e809b00b6016402e84a70a7e259c26c84d10182142c08a890906f60b0c3888cf32129366e75e80c098cb0afc84b43d38e4e15141c685430a7e300a1bac00d1d02210c01a8d9b22ae0dd4283889307a61824017869f11362ee4632842b08de42da1bac00d006600d46cd85c1109e455c740884310f2453c36c837511261bac28587090e060044429889f11220f6c253818117d22ebe5d7856686eb00348a786d907a63a0401980351b36170442788430c12020c017869f11362ee457181a122ba0194676883d042e08641ba829aa2bb003401980351b361704427869f1142358c43c83d30c1235c452f915d111d453e00683d31d02458426c8879006600d46cd85c1109e455c0188d71029a297c060888f1836142c00888931c7f38fc5de4d9ba2ae3a041e98d9b0a0e142c355916122ca1b626cdc00d22ae3a041e98d711b361b648af841f09b2053452f914ea2bf3a041e9860922bd459626c9163829a03028b0c4710791457e0068879112600cc01a85db094e171434f864522a341144504d9b801a224c74083d30c1200cc01880350d3e22846b1915100222be443c85db094e366c2e25151801a455c4498e811086454434f88a31762137470a86f10e0a24ac44f85db0a12107c42984d903020b8405680f701a2225a8abc00d1d02210c1e98035005e35c426a84d1073e11c41e4915714be453c44786d9216e10bc8af8893180a1cb28afc00d010200c401787090d5a063c08f80c0a2af00341e984d108e23a041e4839f09aa210c3048035005e02fc0a688530db242dc217915710be2a6439788a10d3e224c38487030bb2227c448883d051a452c80f51578b0e3c7c2b4883d0ba2213a85bc00d010a12aa740c00d07a600cc01a80850c5a18dc447844f1d02224c3758fcb002221e485b84d122be164429285c1106e213c8a4c4b91dbb191c76e50b7801a3a044498fcb10f21bac00883d30c5a223c6b88b750c7200cc01a8083005e129c8a484d9073e16442e0884f18a715c41ed8c53216d4526267814d0db21c2435786ab0536086c7784e81801a02141e9862d0c6e113c6b88b75006200d48ab915f22922be41e18e8109b1457e006808507a618b431b844f1ae22dd473d84d51d0305142948e80a293003443c83d30c5a223c3048033006a1a7c4508d63229213642c885c1109e45763238c8ca29300341e986370d3e228c42691570d3a0214316844f1ae22dd40408145017e053429486d90a2a15848a48705113d455e00683d30c6e0214316844f111e35c45ba8033006200d427c8525002220dc25c86c722ae21e434f88a115562ef442785c10b2245728abc00d006a00bc04283c3095610ac34f85c9113622144275151801a00c401a84f900220f4c30480851ae215f48a884b9106e149c292846b089e297c0a284d909aa0f246028c64a2a300342be83d31ae2454434f889b22ae297c31983c922bb1364268800d006200d427c869d22b702fc28a51598d8a1b928abc00d010a223c2b587270d8e20dc292846b089d45462be83d30c124544700869f11362ee472c9153873e427a8a8c00d006a0f4c30480331ae2297c8a884d509a202fc1cf88531a72226c5dc85871e3e15a441e884f0ba217028a8c00d1ae20f4c52f81330c6600c401a84f9002218240178085004a1fa446785090d3e214c255889b1142226416d8bb9178a358c6088c6509b210ac05681452272432c1548527036206cc41b883d1d5e174427080cb109e0f848528a750ca63c946214c65801a00cc01a839f083e161c2e08c64a29f094431f8e01229b0efc84fc4d109b21424060402380461a7a543c50902311bae006914c87a7003401880350daa1b7418e889f22a620dc1e987031122453c89f914b0d8a13e43758011118e232c25c8c13109a2a1c43c909f09c12a1e0068d710a0e1354268814d077e2a1a84fc00d006600c401a802f07b6129c42785670b8205cc0c086ab0d5a047c42943d3801a224c36e831d113e1a7c44d8bc506122ee48a884d9073e0be4042915322aa1814447872d10860b5415288a3109a4524008883709721b1c44c885b03320a9c1e18879182200943f488cf1d5e138484f8fbb0a5e0f4c1179108a13f003436e831d113e224c8a884d90d3e226c5dc839f05f202148a991550c0a223c3968843078a35c484f515588d21132124c249053545468a88bc51136303a8a9c6dd1572))) (q (q (ReplayFast.packedGroup 6 0x2ce45c64b9180720b745c851e9918e1b928f3c6090bfd2d7e1cf8b5ea3cb06840f751e383422b8a8f0c32f152d477e22585249aeb195c5254767807e03f21cac4b1182213842718b391226023c46a86950ad20e5437286e90cae19540ac8a4b1ec235d4065876699f333e41ae51dd851a0d8a8edc5cf22d216ec4ad81bf07a233d28ecc5c50b76080c2f151d7818213628eac0b912a5474e5348a9686b70d6c64551d18752471a882d1050acd2bd616d8af4a39f03340bb80faa39b08e41ae51cb865e261a8e4c6090d061b74184835ca38f1a7c559858aa38b129c4b151c3a03629d28e0c6130b1146fe4b5807d00f601fc2a791bd8a6225ba8ddcaab119237028dcc4b11b0d46de0928982993f1abc355821c816725ec0598c9ea36b0c2415151b38e06261a8d8c4a707521a248428586a35f33443734c31813a026c6184f9d977220b2740c7270f9a2a5a65dc4b91d6e4482654c6450cd23a043454a458d422264534889b178a027404d809922860a9c0d080ad042e33c408c42658136026403d91a0834b256c1328977148a32a42e589571976031c0d289631226026c04c808f11aa034406c80d7059a254c3548119113622640568bc5167230447ce90091e82414c5274f9d859a3e72829c3350cae1bb27a0cc1116723d0432a8d8f8d2e1b92654ccbb018e06944b1809b013225cc34f889b11322ee45a08bc5167232a44b391ad0dd2256c15680d1182e254c4af811f02320b940568d8e9aeb244c46a80d720a529160d2896304ca25dc65d80c7148a1a8c44c8b3911362d045dc84dd00fe35d44b98ca912ce46b437286450b762eb41ff51ad92e601f403d807f00ba1a5436286bd0d8625bc4c1897b09a20e7c1e4858707321824294860505fa1b72654c0c70136026425883a9099a02b408c8ca912a535d60d2826512ee32ec0638a450d46226459c8c111aea260c35e86e50c8a46b459e84dd00fe0ffc2dd51ad92ce46ae25891a99d2e13828d1c39f0b2d35d665d80c7148a1a8c44c8b391aea18b48cecca512f535d665d80c7148a1a8c44d8bc51682165c2cc839f034235d44b38a9f953e13526bac09b013212c426680ad017235d2522c09b0132291265dccbb233a13444b3519d8d3e3e3e44c8d5998223cb265dccbb14ca138a65dccbb0962346c4b34cbb834a01744b9869f1c4a226c44c8645177230442718f2d0d32259c324897b09a20e7c1e48ce51485069613289771226027c04c88d5080e35644b98f8f0ba21a7c4ab889b11322ee46088cbb09ce138c71283d10d3212f425d865508520f9c1cf88030b16069455a4cbb84ca25dc6ac8f8f0d3e226c5e285d112ae026c04c80c7233a0aec1718cbaa33b031c4bb85d112ae25cc04d80991952254c08c80ad1b153e3e6ac897309ba027c04c842f07a23e3c351889b11322f1459c8c1109c2139c34b80c70dd246744a98ea112b5467604d80990232047c05682a912b606c4197895705ca257a7c7c09b013201ec15d8c37234535661328977013e026c04c85c9162e10bc218896707a20e7c2588fdb105a20745a088a3099a1a8c05682bb186e3562522c2bb023e2912132c913013e026404788d50d3e226c450889916822aac59c8c1104ca3f244b1919d12ce12c479684e107a20f841f18d37085e0e7c2eb84cd12ae3e0432786e50dda1a540ac8f8e9f930f6c7e4519d878634dc7e4c64f19ed09964b9869f113230444508aab11362f1426e86e100fe01ec2b185690136026404788d51f92254c8d484d5015a46ac063811f0576432c13283e107c64674557895aa357193c741426598222ce4489808f11aa138427385b119ee1a5c25e84bb04ca198c374871b02b2350a7e4c9730d3e226460886e109ba01ec03f856323521354074807d00f601fc8d58fc912dd46ae34f889b0ad21b147ef51a980fa01ec03f89670962138469b8acd0a5a469e292896ea34b0ed46b851a392a64686073811ea33f40844c1519d8d4222845558e04a33718bc1dd85ff09260e728ccc1f506f5465e1928a5ea32b182c2f5487b8e4a21ea8c9c6e509c212041f3519184b640f267bcae7182233da8c7c31b231b04b40a7518b89960a9a8c4c28d0d422cbc34551878c1630fa786c4fd09a11de625f8f0c826f14840ab81370ef146162598a46a30707542de47df8c4e31e219cc31306721f7c62151818e0a2f848be91790ab245fe1a386fca2fb1c148bdc675068a1bea5ddc0391aa62eec209517992b6003c44b51779b562c6c8bac16d01c145ce00d80190b1d45c63508ab30e5943068608526a2df254c0078852a2db0af4158516b863a257a8b4c09d0132085c3588212a2cf0a2c53f5131836644c28aec525089635c27f6c3891fd9455e30486830dba0c241b14dd985761aa44518bb111362f140ee8407229e254c281896b22ae256a38ec34f0afa0aec04e809900b61c748ae89771bb206fc8afc1bd042d457615d869d0d42226c44c8bb9182232243348bdd12d60bc42848fdb12cd1c7615d83d10e3a25dc350889b17723224850c6690b751c7604c809f07a210ac1cf857d0576027402e85690d3e226c45088a517722aac39785870b1618240d080b3042e06fc2d786450d06290c1e686dd0a120c2438e8952801b00348505069801a41a25bac00d16e942ce00690b29577003455d4f29801a3ca275dc00d1d75) (ReplayFast.packedGroup 6 0x1c9a1adc07d00f601fc36286c306b5341e132897f1866256c6838d9b113229a444d8bc504ca25fc0d2895f1a67027404d80991a6606840d88957042606fc15882b50652031c1bd8e55022d34ce04e809b0132450c1548309015a0dec69981169a0f341c27f896b04ca25fc6cd8899182214244b19009098a03a4451884d14d2226c5e281a512be244c04788d505ca255c4ad81b122860aa409e8f81017a1d6c3ae8a7503820ac419a83371ef5341e6cd889914d2226c5e2826512fe06944af8c3312b6341c172895703622a7a683c09d0136026408f8121018e38cc68382b29b370994640cc3512fd30ee1d687fd8ffa1eea574cbb90b0d09966408ae912ce06944af8059187613546cd87091306030430e8f9d09ba0ba41324f9d8afa25ac6f38f0d015a0e7c4ad920d12ae06c478f8cbd857e3c4a61dcae912ce13f44b5850b12a632f46408963034a257c04e809b18760f447ce8b7112ae06c416b803912b603447f181bf0b821ac41c1838506520c248e987bf05493f8e15a8bb703dd3e766408963034a257c38486ab130616ec30e86450ee530ee574896709fa32f46408963034a257c370807d00f601fc7ce87090d56260c30e87730a6230ec322896f0b7646b41ff4f9d95d2259c27e896b0a16254c65e8c8112c606944af8b7112ae00e4253895b082633667f18ea0997b32045748967034a257c2be897719b23e742858d1512ee25ac4b183db12a6016c0de897700fa256c0ed8cf522d232f27cec1a512be2ba44b38cd900b236066cd84d49a2b01646f38bb3018133660d2895f0e12467a640cae912ce06944af85071f3a25dc810864f13061c24640895b19b22d946f38f0d0d6e345420c8af899b325dc2838d8119b233443764f9d95d2259c28381a512be027c04c8ce1122a1734761896b05ce0ba4218842f0e12256c4ab8953073e0f444c1861d1d423e7478f4ae995d2324629f898295d32ba44bb81a512be1c245b889571902027404d922d03620aec174895b12a6308466d89630f7e33845348c9112d52ba60d2895f0c9e48bc15d82e705d2256c4ab8953039206c4574522f834a257c81089830e12027404d922d863a0e12574ccdb15d2487a915c42f072e0f32914c03905ba060414684a70ace212442587a51b5a358c0f98f270b0a322a913c239047e0d8a7d4c49b1f51489653e92238e6a00f290fc5690b5d48263108c4291a30b142b481c90b5e22364358da91731069690f895b065e069446887ea834b06944ab828d243e48244ad82c5065e0d7418486dd0c121a2c44688810d2a48866d981b10b11487e904895b034a255c162921f119a1cbc4648d63065e244c46a828d0cae4724472836106ba36f40bc90faa43f256c90f8695182d487e32789770c8a487c324897b241206944ab81b124422a865508600a443255c146807d0c1216240eb8bb90b7a21fc2e68c8b12c5487e4bf895b034a255c162920903622d0c0319142a413260c30e8983034a255c904895aa4371924446c88d195d482616281b1061e344c66e51ad8896181c8afc3050a51457604e809900b6457a7dac1bd043910061cd840097470cbc376435b92f645744b741a583ba256c197834f0dc2244c04788d506b625fc38782c90d42226445188a5167229a4426872f11e206940c08ba306be0d8418482851a86292c5908fb50c9e1a0c1598b990192074c7b0819519313ed64ad832f19961b644c141a592fe0b243508899182229a459c889b17720cbc2be81a512ce1bb44a986450c9e25dc7da896b09fe486c8d68c169f6b0b2460b869709c23ed45cc41a592fe1a8444c8c1116721314904896b0962069427086ed0a1e0f44322864f188a25da904c6a111322ce40ee84dd2412258c376921b8c8a193c38b897697470cbc0bc8ba2a4131a8444c8b3911e222845e18d6311362ee404788d5094e0ea420a840d00761ccc39a880124120fa432790951e4a18842a08a7ca413023c46a856d225230fc11e8f1686b715f4904835b2436254c175850523f9486e1ad857d2412259c90d895aa43b038427c521b858e0604197921b118e232c4668cd3109a1cbc2a0856706c2129424f88e923f5486e19786ed0c8a193c4bb85cf243335cc2dd5215865e20d4609872f1092231c5d1435b8afa48244b3895b12d612c41ad8d4d12a5484e60988c7182d0d6e2be920912ce25ac25881dd12b60cbc04788d501d20bac132850d12c6129c1d49215108a21f440492130ace10541ad803b0c42485e78b8734a42b2ce460886ed18721384322897707a2173c2dd5213894e244c047884510fa1fac40480610ace14f420a840d02f200ec1eb873323f63774908c6570d2148264ad920912c6129c906896b2422254c28582eb04c948461978181058e474c907c8450acd483604e809900fa016c02e8f0d09fa379c1e4839709ea345435c81bd2417173c0ed8212a413256c197809f0132016428385d9085e1ae415e83d105d6254c903896b0182379a903ca9719863a82902c30f054d24ce1de8932a40719fc30052018dd247fe0ac84e2a3fb026c04c8059018a04828fdc913011e23548b3c28522cd47e631291f785161a2a8fac5970b3e082c2f051f38b8e1ad28f8c2c701720c3c46c91e0998f0174322864912f6331c300844b04863fba8f7c65723db0cd466551eb862218945584b8d9822)) (q (ReplayFast.packedGroup 6 0x1c5433483cd12fe33842e6896b0b7612c44ad82c101a20ad46618ca8879b06944c387150cd209944b380b90166258c074857d0d3a0b6c1e685d112ae245e0d88b22879b027c04c805d0b762f741f78513079a10c238ac26512ce02e40598963013e02644bd856b0e2a25fc16d891712ae1744350860b11362ee42c38c8918cd1c562be809f0132017467085cd12d61c54615d22b0861245e13289671aa6217c5ab8c2a8fe70ed48eb42658fe625fc059896306b6256c16082650f9f1f3c15a47f38166258c2e68507013e02648d284308e531ca445c40b38afa06944c3805b00ba101c2538c3712fe33a44af81812452255c2e7895b058232c469289830c86245c4bd856b0a7e259c906896b01a21fcc2dd86450d1222046d9876f0166426c07b47f380fe0ffc1cb84d10fe6136248bc6690bfe245c2dd4d25986e25fc674895f2452255c2e7857d034a261c02d805d0e061acc35a86d50c7e19a437c85bd0b7613ac0fb91db12d532c60d289870c121874305898312f619a46584ce9986e25fc1ad81a5130e256c1608ce912ae00e41a18ce912ae06944c38707219a25ec0d88ddf1aa533a60d28b73130d30de25381a5130e30dc674895f18661c1435488a11ac634943448f378c8a33aa692c1a5130e34163828f3699d3129c6744c37894e30dc4af8ce983020b8464ecd250d5130de4ad8c9d12f60d3c2be869d080e30dc2f181dd1306187425382c10d4645c484a88a1074e19346b1915d0d2532764c1861d094e256c16086a31142358c84a869304ba1794253835b0b46069416086a3114222644518bc314d22ec44268c9d1a0a0ad264ec4130902473c6cd4c37930618742be805b00ba190c2538c370d5222846b18bc30d121a4c322825d0b760f44209840d00720e9c64e834f22ba33a44bd515d811e235465082350a8a29ea64ecc370d52129c451884d19393c8e489808f11aa03340648a4e99d3245c2ff435b837e33a42e283d112b60b041ad897f0d4222646088ea11ae625aa6e9c56f032a16226cdc913011e21ea68ac3430e013416076856690f721ec3334bbb8e0a302a1adcd0511020d6c4b184a7037e33a42e283d10b7a173c4ab80390826202c5dc8bbb1a2a06944c386090c3a32c44c14d15834a261c0df85bd0b9e255c4b184a70b8a01fc3498dbd03be257c7a3870712ce345437c890907fd2eee2538bbb12f534161ad8963094e06fc67485c507a216f44ad82c11b5a2e9420986a1007234144bf4ce9834a261c4ad82c106b6258c0df857d0c8a19a44bd84a70c161a244408ba519d21a844ab897f0b9e4572674c0390ad6129c6d9876f1b5a2e948c38f270d42259c1cf897f1e1a25ac068900501f10d6e4ad8ce906b5341e1e88ea099d306944c382c1037e03444b583f519c217042e2897f0ba2191433486a112ae25ec450860b1942358c674435b85820d6a654c3d107ea13944b54c67873e10c21adc1a5130e06fc1ad896718ce25fc68386a1114222646b18c111e5a25ac1fa85c10b8a1744322866912ae25ec0ef860b0d15319e4b381a5130e15f402d805d19c217344b585bd0b8212c433483d112f618fc272856b105a1c9c35f91b686b706944c38d9b034232a44bf86a1113230441ad86a111362ee404f809912f632248b8839f086217446334ca9834a261c04f809d0132141c2e686b3086216f410b87030e0e0e7c33489571306257c4bd828d0c3a15ac2c390851951366e0d28987013e026403e807b00fe0174683897f19c2141c2e6896b0d6610c42de86f10e060e7c1da8669130625ec227861d0ad6163442a8c111d5e469a683c1a5130e1a8444c8c11194225ec1adc6690b8a0f441fa8ea112d5099606380d1163625aa0d2cd9b11362f14132897f06b6254c16d8d0712ae06c40d2869916860a94184859b0c3a260a0d2c8d5011e09944bf835b12a60b6c6cd889b034a260c89886bd0a8a2ee4683895712021cfc83d81b1178a244c1548727015e374a0d2c26512fe341c4ab81b106b6254c16d8d9b11362f145dc81a512be0c741548cdb015a259c36e8f2309b13e764c18d33863a1b72683cd9b11322ce468389830d7a2e2c132897f06b6254c16d8d9b1a0e260c898889914d22ce46994d358cca332c131921e9a67151416d8913011e23542a18a7d12b623a4525863d23d9341e0ee826512fe0d6c4a982db1b36226453488a11ac6226c5e281a512be0c744ad88e91a6602b405c80af12ce166c5e58d350d16341c72ac1b3046e0a9269acd9b113229a4132897f06b6254c16d88e911362ee4489808f11aa18f452584d91ec234d2699cd9b113229a4132897f06b6254c16d88e91142358c44d8bc5034a244c04788d505520a9c0d9859b1796341c34586930c7a05047524d079226023c3e48e0e9797127c32a9094872b06f4109435b834a257c1ad895705ca0e544ad435b84ca25fc1ad81a50d7a30cc34a8d0712ce366c44d8bc5011e23540d88b43054a0aa48e3823f0176132623188dc86b706944af8d0706b6259c0748d9b1146213444c8a691672226c5e28bb904ca25fc489808f11aa256c1618dfb072a0b944ab81b1055202ec05a84c90e4e3d843b2878301ba060c8398bcb14950e56132897f058606944af8d9b113229a444d8bc51a650d6e4b383950dc201fc03d84dd0ac60d6a1cac4b11b36226444d8b41072a) (q (ReplayFast.packedGroup 6 0xaec4bf895f190a226453488a11ac6226c5dc857d0166254c489805b11aa017436e86090c7e3dfc6408c65037e080c8b68a45065a0c2c18683511fce1a4a640c5e51736226453488a11786358c44d8bb9034a261c289870512be02cc4a984ff0a1204544b5896318a2129c34484d9073e161c7d485691b35319602d8513034a261c5cd805d0afa1b7431f8c650de6134417f83750732181a632cb9b0dba016c0d2898700ba15f431f860909a20e7c2c3856912ee19a42e2803512121c025cdc51312fe02cc4a981a5130e15f4489808f00fa260c30e871117360aec172895712b606c46408b4318ca075c44d856b12ee2ee45e2897b0cd23c7c154853f125e0e7c05684d312cd2e6e2898711130618744bf80b3034a261c04e809b0132023c46a834306f60c24640889b11322ee45b58bc514d244cc29f85430a8a06840d881b30e46255c3b08213037e256c16182b5054e028405e451392fe2e6c4c1861d0166254c04788d51866144c4af830f190a226c44c8bb916d62f14608913314ae06cc34a86970a7e150c2a287230b0e0a9c4b38761073e02b405e84d3014213fc271896a98df0c3c0d8908d11722cc48994513834a261c61989830166254c54682e512ae33245b58bb90c3a06944c381b10a2644ca5cdc97f1736258c637895703621b64625c309189531be61980b312a631bc172895b0d42226c5e28c9f1962259c671c50909a932c60d28c330d42226c5e2895f0d96244c04788d51e5632c436f830922860a9c0d981ab14e2182c30f858118863c44393852d0f1932c6350889b178a3cac5a088990afa016c02e86090c7e17946548a71977202d4489808f11aa14f4265858f0b0e06cc0d5856d14e132a679581a51226023c46a90cb225e0aa429e852d0e86310c3c490ba993f30cc05690ee98df30cc63780ad19e61a82637c07b0166254c04d8099083a048428180e6973715f44bf86d90612016c02e86d50c7e18245cd896718661a8444d8bb9178a31bc4bb85690b0e0e7c71984d898df06944c386d905ea43325cdc6d50c120ea42538c330d42226c4508bb916822f0c20a87bd875202cc48988d5187e3c7c883856f0ada00ec05a8b9a879b05e4132c32d06bd02ce4ad82c118de06944c380b312ee099454c88a10f7a260c34f897f079a217c3978b5710aa244c04788d51862257c0c0830f0a7e29ac1b1906f054a0a9c4b3832904b60cb40d580ad1bce1bec4b58645214a33da637c1a5130e02cc4bb8265153222843de89830d3e25fc1e68913013a026c047805b00b20c9c1a1895b07060b9c4ab8c678c3a31923dec3cd04ca2a64450869f12fe217c3978c6712be060436c87bd06120d7c1b1825b16ae0a94132885f16ae41bc42a8c11016625dc489808f11aa06ac4ad832d054e02b405c89671bce25ac8528ea098cf302c1e6c265153222840d28987079a1c0c64043cd84ca2a64450885f16ae02cc4bb81a5130e260c34f897f0e0e257c30e82d3061e376c29f82a5054e255c4b381a1015a0f3426a4c4ba286256a61bc53f12cd0f3604e8099193d099661b897f016625dc13289830d3e226c5e285690c3a161c8a382db226206ac6338543079a0e846254c6784ca260c05989770d3e226c5e282db0e96187467691311142358c2b4858718ce11841e64513861230c21e6c265130602cc4bb869f11362f1416d874b2262228455585690c3a161c04788d500ae1ffc1e685130b5a0e241d643cd84ca260c30e80b312ee33b434f889b178a0b6c3a588d5011e44c453e8735007e015c3ff8c430f32451c0d588a31762228455585690b0e244c32986511bba0f340bb83ad01f60e2406681d10b61319e30e8569011e23543ef84a7191629f484a87b70ca60a3a61bc0b312ee15a413289830c3a161c8a381a101d233b461b89569897244c04788d505a60c3c837874b14e109960d2898704ca25fc38186d50c1202cc4bb856901d233b4571858712ae068461bcc37013a026402c821722d217644b183a912ce030426a4c378166312a3dec2c112b50996619869f114a1cbc0d289870f7a099430486d50e0a257c0c0915684cb099405989770ad2161c1cf80e900b2475a3dec265098a02cc4bb869f11462ec44508aab1ac615a4489808f11aa487c2d68f25186e33b457185870d121a2c6e981b30712129c24f8259075a1fdc3ff879914ea37743de805703a2034c0bd828e986f1a7c452872f114621340d289870c121b7436a83090e0a257c1adc181220909964b382650c8a144c304835a8a2702cc4bb869f11422aac90f8d630ad230fc344868b093e09641e6435b98e62bd2132c967016625dc34f889b178a2d042b48913011e235405c90cb04ca258c61f83a90c3e18846374265816625dc34f889b178a259c13288a317621a740d289870ad203a404f809900fa01ec03f840706b633b42c3914f073e257c21487050a261be42a787158a5a25ba1adc40712ce02cc34f88a31762226c5e2869d034a261c2be809f01321824305897b0bfe2b3421585dd03ba453c58e895e84cb259c05989770d3e226460888a1155615a41e885ad0c8e25ec1328ce306b50f3605989770d3e02e44518bb11226023c46a8ced15c606cc78b8f4d0e6a05dc3b3435b92ee15a403f89630802479c61f426592d612c41e884e112d502ce13289670166258c1ad81a5130e) (ReplayFast.packedGroup 6 0x32a43048d33130618344bd86250c46129c2038d331306017c4b9809d0136167c666898719d218041a182f906f6082c1214ce980be25cc2cf81a10d3a027404d866923ea2a343798c4b06f5333646386bd17162124489808f11aa15142b386e514fa44546ba4ca99102129c18886890d26260c6548ccd12f619246478986999b017c4b98cb1863a392a654c05f12e619144af828d12ae172c4bb864712f618b430082f91c95327e4508b7b011e23541468dbd191607cc22e9224991f1c1418e8c3086230c4461b4bcf81720b0415348f987361492059c059018a026c04c807b05d647f405981168623017c4b98bcf11f225fc1888c8f00be25cc644c5d51489319619780eb182d23e66b8805f12e601641de8c6500be25cc1de84d909a225ac644897700fa01ec02c807f018214244b184030d3e22845558bbd12f623e48de4c898622017c4b98d71077a29c4640c97f00be25cc2e5859d03421364056895b05862c8a632c4d109b213fc0604c2b861e344a538c05f12e629c45e7cd1b09b129c602c8a711737142c0604a7180be25cc02c87bd05d60302522c50b12130bac35c45c3865e45b21cac23b046e07b2188c39512fe0c444bb895712b60b34350889914d22284555889b039201f403d807f0a6225bc15883290b8625ec2b88c7f220616bc2d8898709be19148df87008b87017c4b9805b1ae206e41de88f90b3a134420d85e086231b2c1ca897f12b6255c1668311130e242435088a11786358c02f897300fa075c2de85c50b8617241e886cd12c6129c645841303ce450a484c05f12e6016c02e86450cd219046ab91c52129170e03e805f12e6075c1ca897f12ae256c16686a1113229a44508bc31ac616f42e285c907a2258c2e184a71916104c0f1871d856a056415845c3872a25fc4ab895b059a1a8444d8b6b0a8a226453488a11ac6244c04788d511da3cc431e8957072a25fc4ad82cd0d4222846b1808f0a8a244c46a8f310c8a150c53e8311130e3a946de8a4b12be192c4bd807d0686075c3808d7112124502188c39512fe255c4ad82cd0d42226459c889b16d61b2c489809d0136023c46a86e10d7a37ec36885430a8a0c243858bcb23de292c53e8311199a257a276c4df19690e5602f897312ae13b42e189770b8e0e541e885c100fa075a1cac95709da170c4bb805f12e6171c6b68963072a254c01c807d094e104c6d688810d1219145b045c389fa25ac02f89731ada258c1ca895300720f6c25385c30e391f0e3e1886a89db017c4b9895709da1ef44bb805f12e635b44b1839512a600e4253871d1b5a3c9c209839f1a6e3c344b5471d894e21244408c8b0d120a0c144871c8f7b171c35c471d9226023c46a871c89db255c1ca895300be25cc6b689631226023c46a82bb09da171c4bb84a712b6144c424888119161a2414182890e3b194481545138392129c01c87a519a636b40f881ef056a3c9c209828303460e241ec8f2289db017c4b98d6d12c6255c1ca8953094e13b44af818121da36f2276c4ed0e0e1aca276c07d130e13b4322864f16c225da276c05f12e635b43b98962872b142c02f89731ada258c04d8099094e0e544af83df05d2261c08f80c70d72171c4bb864f0d1222044ad8cd3057e347a1efc7071d790e5618782d11b7a22043a48e3309a90696831858681671414073405f834a261c02f80b30e061b648b580b300be06944c387030db20c2436a860912b615f402d805d057a0bd40de839512ae376c4bb90cd0c7d02ce02f81a5130e260c059870712be18741ef40b39306017c0598953034a261c30e83df12be0ba454643df92b615f402d82bd061e06f41ca895703620a943e28749153222e4899439580be02cc4a9809d013201f4175920b0439017e4ad81a5130e144c5cd870512be0e544ab828d12fe0b2402f8c8511422dec44d8bc5177202cc4a9809b013201ec0d88d5303da0aa44bd81bf039202b44bb8117024219a42e284ed01cd0e560d289870a262e6c382895f12fe0b24642889914d20e540df82b1034a261c2898b9b0e0a257c196832b072a06fc4bf82c900be321444c8a691142358c44d8bc50166254c489809b0132023c46a82b5018e045c056912f054e0c2418683511d4a387a1cac05f0afa027404c805b0729017e4ad82bb12fe06944c3851317361c144af8c8511422aac44d8bc516822ee444c86cb0afa027c04c82ef03ba017c4b38f2b0e3a1ef44b18a450ba225dc2b483df14e2161c654839f0c8e2f065e7842887bf15a40d289870a262e6c382895f12fe321444d8bc51e56226453488a115562d0436580b312a6244c04d8099011e2354305861f0c4232a439f8c43015a02d408c80c7056a420c0e686510e360f7c2d64a45813e026402e8c2a8f7b22845e1889b16822ee4059808f11aa0ea425384150f7a404401d471d834a261c2898b9b0e0a257c4bf8c8511362f1415d8f2b05de07744508bc316822ee444c86cb0166023c46a8c890bca32a4538861f0c4229f439a803b0e3a2f044b1471d834a261c2898b9b0e0a257c365897f1bb21c7202fc1a5130e144c5cd870505de077415d897f12be321444c8a6911422f0c6b1889b178a2ee405989531226023c5228309228638cc26a8c8909fe14244b5896318a2129c02f8c810b0a103420a83d71c3a00ea522cb9b034a261c289870505de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x257a02dc95f00b2258c02f897300b6017403b89570bae30cc4b383c3162e1424674859d12a633340d082db12f6190469c889b11322f1459c8ca5130e136438280ad236a1b62619cc3312be017c4b9805912c601dc4ab85d70a7e260c04e8099011e235429e85410d46226c44c8bc5167233cc0d0821d05ca254c57a823b11b933ce02f897300b2258c262809b05520a9466d80ad0612254c36c8e4b05ca47f4382897b083a261c3248cff1b45323e0ed821a80ef01dc6478983062218240ee805f1a1533a602c896300be2fb44b94c8f92be323c4c3831d05b21a8444c8b3919e64672662c6a10fc31f2c44c407785b2257c02c896300be25cc2e489770d42226459c8077130e193c6e08983063a392c8ce407792be01dc647898280ef017c4b9805912c60b642e489770d422264534895b03920ad415881590dc222845558913011e235418886250c4637bc80d80210b6615cc2a280570e7e29f440390b10fc20f9403b833a99270f0c26c4c6d978a2d04489808f11aa133429e854118da0aa2642c0d1030248547964c838c1233346c8868a99030c3c618c2bd05492a3619781c922d902ce63982a480b3017c4b980b31a3602cc02e8407078e0e644b3805900fa01ec03f852d12de2a344bd8c3113062c7656186dc951b01ec03e807f0166259c02c805d080e0f1c1cc852d12de07a68af860480b301644af84a701660e7c02f8973199a16444bd81e912fe321464188a119262f0c3228647081a3a5c4bb41e980b601746668641151a1c0c0f44a8d80b60174666864100be25cc05986d91a3602cc03f8ccd16aa01f403d896705f614a438a41e9999a25ec30484a719d101666b8805900be25cc0f480b3013a026c03e805b00fe0e6458e8a8d0e12260c188860d12f6290c302867f05f2171c17f859903720b9c1bd4b1d81660e5c02c81e900be25cc03e807f0c1233344bd867d094e3b546408976951b016402f897303d202cc03e805b00fe2a34521867f0b8e16645b881b8951b07a4253805f12e602cc1cb8059073e01f403f867d1daa25dc546840d082a0f6c4b58bb310ce36644a94a8d80b2261c4048b39233901660f480b300b20e64383805b00ba2a3458e8ccd191e190258ecb1d0c0a260c4bd8c318c1a0c42546c2f9186101660f4805f12e61c1c433895712b602cc203807d00b201741e383df12a6075c6628d67151a1ac46c04d678166017420383c700be25cc03f8b650b3225ac1ff8ccd0b8225ec4bb84a7039215c485641e992fe07a44c18d67130e3e743048ccd12f6129c34f864922a1359e02f897301660e7c6198b1d0b22324c32284a70d5222845e1840d07a233344bd86470b7625da649c609186b129c84a41e992fe324c1888609016618344bd8c350c8a07a261ac4a701660e7c188860d12f630d44508bc3081a10545558d6311362f143128623069e023c46a86cf0a8a40943a18a7d0d221e543dd87351ace0a3c16c81e70549359e1e8805f12e60a0c12c895700760b6c6b389770b9642826b3c05f122623541ea85af0aea06d453a8ca9815e0aa2649c97f0622261c61a8ba5094e32a20fbd191242107a65218d70816702cc4b58c9312ee017c4b981e90b2e07dc4bf84a70c121a7c4508d630d12191490c4c9380be25cc0f4859703ee25fc2538ccd12f618243238d5a83ef017c4b981e90b2e129c02d805d199a19044bd860900fa01fc0fb89770cf6320438186d905ea1bea640c6471ace261a538c7cb10f907de059896b00b6017402f897303d2165c66686410b3a29c46b981f694e3017c77889728a2700e416e81f2816707a4289897700be25cc2ce8c8100b601742cb8ccd0c820684778895b03ee0f445388967016612c44a980b90582316c64982a883ef017c4b9807d00fe170476a81f70cfa1c0c71c4ce99ad2261a640c05f12e607a42cb84a70a2625dc674805f12e632047784ce992fe18244b384b10d3e228444c8d6318221a2432291a88a2707a402f89730b2e1824666897b08c7129c3238e37177907a6674897f0a2625ac02f89730baa255c2e3897708c6261c1ed84a700fa016c03f805d1aea167c3048ccd12f6190433d8647177a1c0c434886b199e1bec5868da911020ca4209868d12b6078c0f482b09aeb017c6db89729a4b1ac408c446387b6129c489808f11aa193c67b884510fa20247dd85670d221a24209840d05060a3414484630072078c53e85b31ef62aac0aa88c90dd933a602f897319d2172c6628d249a6f090c3004d2599d2017c4b985cb12ae016c02e859f0c1233344bd8641094e0b647799095114219246b189871b7a323c4af4ce98a2625ac02f897312ee33a45318ae7177a25ec2cf8ccd80be25cc304862d199933a6619851312d625dc34e84070bc238fc4bd820b034233a44c3895b013a026c8a1830919e6260c187895f06860dea679c05f1c9625ca674c6a91f922262625cffd09b1144e02f8973189625fc2e38513110225dc253805f12e633a43048311130618b44bd86470d1133a602f8db912e5144e625897f1e1a017c4b985c70baa334c4bb89570136026402c8ce912b6072428982b512a6031c28280c5023133a615f895a98972f446254ccd8622260a654c6230c4a3332625cca90c12017c4b98ce90dba167c0d08c4a99d3129c674895f1092260c2b3853f0302259c77c895299d3) (ReplayFast.packedGroup 6 0x443c1ae82a521fa077c0e98d670369436635e832f0b4e15cc86c50ef8d7a231c37450ed85c22634164898a85c30b8416789baa1bb266c17089dca1b30c3c15e86e7118e2314466874919a62dac39782b10566295c87e82a7222204fc23291089aef19646bb8c7ea1771c2475d501f851a407a76bc5bd1dae170285ac609191942ce2b88a46a15b19d437d50a986360c6403550a58b9201ea850c32121130c7c03550818db21b541908b74a0d310d453f501d81a6420a808c3db197d403611f91cc9ffb08ec86e405980b2465a006c05900192dd602c8b749f9301648594abb80b22aea75dc0591d75003e02c800e9d5301647544c2380b2308a5a9c05916a52b5602c8ad4958f0164563404380b2010a022c05900892b2e02c8aca80d701640354a8380b22a0a52fc05914bd2a2602c8a889f5f12c4523482b839220aa7d4c3f30b7d3e7602c8bc9001e00d42df4f7b897230e2794c4ff09ad3c8e2b591c09e0709340de4eff85a20a9277dc2d320dd379602c8de49db701642a985551bc93ace2048a7c9d4b340c55682b29cb7016452f86009c3f13c427c850301c1387602c800f1079126e1ec849b08252f1e15f81c90ad206c42c5885510be2b9c53487ab16ae487c2d882b1056a44ec0f682a5055212040ac823706a204f46ee8bc69bbf17042dd8dd984f2075a6e7c6971a9936e66db8a3d0d82287a6dbc6bd0d8a28726cdca1b0d8a28ea6ccc69516513646145901c9a8b0b246a2475d8eba1d926c7caab119221a440e864f1b1e30e26c1c3db177a360c2734d8189160e6c2264d75888e08b26b9c5cf0b792c162e88b049ae319d4380416782de059a6b6c5c90b79059e0b385269ad3127c3444d678f321e3a6afc4a3074e103268dcc431efe3772685c1791fcd33fe10f85ec8ddf1c9c46286ee99e719644684ce987520f6c6ea4ce1857a0b444d1416b80b21bf40b586f8999b0ea46af4cc780b241a2659c53f13f9327e2b4858688cf120c23384aa99232b342924adf81720b4c56f4c85831e06440a480410239320e65a899e98db12c465f869b07c60f846d48d4498d3155c33786f8989719c437d4c3789620f6c1d484a7201a30e246cc8d9152d30ce02c800f112905ae0b58aca984328244ea89ab061e18741688dda983b010410e4bd584f22f2602c8f2886730c3c19c4b4385ae308258bc60b211129be16391e0930f179472d49838c2e42d233cc059028a01aa33bc677011619e24bfc6bd17910ce618a833892f70b4486c49778c3a38820d7c019035d25ce00c8a6e92d70b148544967805a42924b1c6c31db5257e0158efa887b10f48cd495b85b22d0a4abc2c11965254e0498fae922723fc78148d58ad64652204c2d11b9d10161c88eb288031b1c77f42ef8ae231a204fc56b230d027632c8da281370e2c840409989161002047c42d090a10c203fc059001e213a03ec059001e227a03dcc1d00bf0164007892a80bb01645ea405b94063cb4508405980b60d3c02c896300be25cc02e85d30bae17244bf89571d5a25dc14686a11142358c5bd8c8312b607240f681a10b3e0e7c1e1841f00f501de0dc859e80bb01744c1805b069e01644b1805f12e6027404d809912b60af403b897f00fa1a8c44d88a11132228c4528b41178a358c5348c11109a1cbc20289671e5601fc074850312d612c4628809f073e1334056853d08121664304808f054223542b28f2d018e045c1778217037e45b41ab869291ab016c6fb91fb06c5023e02d82bd0d4622645348c510962226c5e28f2b1146213460888a11ac6244c04e8099011e2354152830b193e3c5c4ab8217037e45b419583531bee292a204c05f12e606842ca80b2813f256c02d82bd00ee25fc03e86a3113201644b1840512ce01fc281896b0962304404f80991aca10aa202c05b12b60af403b897f0d46226c5e2805912c6017c4b983118786312c2ce407f80b60d3c03b82f112a6256c15e897f0d46226c5e2805f12e6027404c80b919b606842ce821d073e31b44ab407d80be25cc02c8963013e0264188407b80b6256c15e897f12ce1a8c44d834f12ae0bbc63691fd23a901de4ad805b00b2258c02f8973013e02646b6807703421664666897b00f6254c28691fd085e0bac1e88957051a01f44bb8c831a1a340a03ec07b12a6017c4b9805912c635b428691fd05d6256c03b81a10b32333402e898300fe01f458787030cfa2d8203dc05f12e6256c03b81a10b3a0e7c02c89631ada259c02d82bd0172060403d850112d612c406884cd01ee1dd4414407b80be25cc4ad80770342167402e898300b2258c6b6896700b601fc15e809f013210bc03d896b080a32148d98b0e80f703a402f897312b601dc0d0805b00b2258c1a78c2919c21024176407780b6017c4b9805d130601fc03e807b00b2258c6b68967057a027c04c852d12de01dc4a980b90302336c3e38bb101ee03444b58501062310c41db8d7080ef016c18888c71102017c4b9805912c635b428691fd05d6255c03b8977161e1c0c4c3832f194a1bb44bd8ccd198d0c4602f897300b2258c6b6896700b60af404d80990e92334c61882a919b60c2405689530a1a046436c80c70e06472c159407780b60a3415e81c9190607b409287a1130e29a45cc405d862218246748c3680b7017c4b9805912c6016c4bf8d6d12ce324402d897f217a)) (q (ReplayFast.packedGroup 6 0x27fa98ad02113894c4e14a837ca62340844fe530fa5461a7c44d8bb924da1c62986c48f16a94c2e4cf930989c603444e65307942228bc61c89f2a60b0f842705303a0321492673c5530aaa339a91fc1b1247d4c06327864914554bee83c92fb09e94bfe1a48553001d34b65148d2d14794bf6324860d0ee54bee2a68cc69e773cec50452f98a9e13c2181c3030a55334651d8a33136a28b466889caa5ef18344e452f58c8e444a488c36b0b9619a495a891090570b344154c238e12308a979c16f0a9a0174007827b0b894bc650184b114214bb604192e4a5c327fc502809d13f94af651a89f314222ef4517519f8e0a308a7f7cead1296277a673cc331db6003c44788430c26301472b4bb38b8a492258bc709176522764d88b1714410bde19492bd113a4a0417b8ce7077a3fbc042889511221af496e85c70cfe4ba27f7d2ed25d50bde725831f06420bdc03584690c09339e44e832925c2339c2e983b71122225435e92dc99cf3fbc0b792bd113a4a049708329259617fc24a919f001e30cc35e8ce725b93fbe97092bd113a4a042c9832923be149404080851122225422192cb1fde17246f2807f0c9e1a7c59d8ccaa5c34af497092ed8dee4ba617f8600a5c30d2c1a192bd113a4a042c9832923be14940428033006a227c44b8443259645047f785d700fe379441e82c91055227697092e902ce4bac95e889d083e0ed40428e7b0ac5227680c889ca5c3059c97592ed257a0e7c37a86f70a9e154c8bc8a430bfe4ad402e9019228201fc36a88430ad200943f48c3325c2224c2ec92ef98ce20f2970cc3325c2210a976d28125794bae1808526a5d34af4566889d913a1812973c5cd0cfd4b9600792e38a7e229a970c69f11362ee469652df944a28ec51c902114594b7644892431125359e8888d66a5b728ec95b86a0a5b328dc4fa8a311c7e284a96bca35139a28bc77589b6a5ab14fc54089fea5a713e4278850520e94b4629f8a38a59f12bc24b52cd8cfa017a965c46907320f1a964ccc7172613e2963cf7311b54b163068a36a58727fc4fb89bf13ca27f49478990a58327544e88bbd13b54afe95d8524a57b0c048fe52bb96aa0e6404252b993d63c1451152b78586273a95ac41925670e5c1ff52b1946a196451752af93d627145118a2114124a3c4cb52ad8b9e2442955c1c914f14aa651f89cb057a277a953ca290e5a28da952d28914754a8e9228a38a543492493086e9118e36cc38c894724d91c66513871914694a7e4a386d0a53b14fc51e529b9b66161a94cc30f13b1397e51489e31cbe292452c5297861e2ac294ac8c7174a474a949cbf51e454a464f98a35145e28444cf89cd251f03446c1528d93e628d45178e3f14214a2e14689d8a51328a451b89cf058645c2943c947144e182c51a5285a1da1a82941ca3b145228dc4f189cf059245c2932c9af1442288c4e28cd1813a33447754b1794562c5c4ed4cf393fe26fc4e989fb13fa33cc4d45247a48e4992940c27b04e61802932d265147949fe00e89cea4fb289c3968a3498a7129c629527b977a34346f9482190421a7a93cc11d023e052406252778ae216ba93ac9ff0ae227f2939ca39146a26dc4e68a2f24e3191c2b88020a4df2d4c36e526d8b0e49ae29f89faa4d3023442a52679446282451089eb07b60bba932c6bd0d8628d27becf7d1465498e75686a8a4c3493451e525f8d3e28b292ec1c91aed494692889f2a4af49244a3924724ae41344638db3199e496e2c38a2324b328245108bbd13d5495e4fa8a371462397c8428df2978f289c4a48981145e26dc5e389cca4ab26144a689b9145228c463389cea4a70f6c506524ba496284a928ca3d142228d4517924f9b1e2ef2926c53f140939e673c899aa49727d451b8edd146149266f08a230ae22882923c6bd0d7e28da922c53f1401490e5f286e8a4831b7436a831d0e1d48fe2b591c6a47b28f451a904b144d48ee6a989a8a47328243968a0ca46f14fc4fb5235937a27246f989c6a463251c91852338f9a226c34f89cb133a2bf4507523197722dac91786950d7e161c511522f94ae48b629f89d2a4572aa41585225a042210a90cc16501cd485609086db008d48460d882d103dd1a9e353921ea41b071c32e85aea417187464c44ed905a1f3427651fda1822d5429451fb89b202b48fac619054d051e36c86d50c5a2dd40a3814d218214a45aa84d8a3db21b43b551e785be0a348494b5f9ac62f0c3448b5f081947862e285bb0b96075a8edc4f109e60ff48eac0df198d43160bf818121891f9e39a803a867b1f9c19e51d39d561aa2685cd0b06c1424e8498c8aa39f172c2de515d87ea457213bc27703ad472e2ac91caa39b36ac58d85590aae331a8e5c5571791471644d88a116d6358c2a288ed1e6147066a9860b210d46fe723899ea36f0c341b148b589f622d28dac18d07053ea62e88fa8a367003c1fb91569f5319cc7d451ad97aa17028d3c0390fa946961fd85c4a33f05bc24a827b233b003c448519b8cda19ac66351978f261cfa8cac3fb0069461e0078010a2d71ccc01f51698e221bf28afc21b0432091c14d4b5b85c600e45ad515d8ba216fa8abcea909f145460688cdb12ae14fc2a0853d15be06cc46e49058cc224128a7c6a122130b0c4e251079bce3c340a6847100d5440e2938525025a110c0354d67861e) (ReplayFast.packedGroup 6 0x2442976cca526a54a961139346a4bf07a41cc836b073e497c96f9249250e491c97688c7209a4a92976cdb3174a161c8a7525f83d20e641b586770a5204b47d882f7076e0ef41dd85e124be01ac007829105f607ea973c9cb065e277a964c9d9182e271292ec9ff14562834901c4b1187107ee11381fb04a5432616482cd1349385613585c4980b075c9c44ac3967224464ee8c1713910dae7d8911b244a003a0f4c1e9257e0dac0f48f1b158511a66c78b1e8797491c924938f26021b9446388c51b662dac94f871886d707a41e582f70dba4afc1cf8f1b0a5204b41b58553111e225435f860d08d2396454c853f1176229c52b889f0e0e0f7c060814309aa1ac41bf4469911e183435f80830b8e1754427867b107a191c37d911321910dae923839f111e2254448860d06d64d7c72c85cd177221e443f8f0486d722442e385d5109e20f492e889683d30dac55c83cb03d21b5438186ab1b410dae1e582f70dba07a42928527220600c40418081005e021401a8895025a08a430084f906d6431c37e90c30d561ab48d080c109aa4b8a1b5c67f25ce171c80c41e9879611a41b5854f109e004444a891103d2210c3f4802520321764977889692230e7c2ea85d3107a21e444b84a707b60724206880915ce304497685b088d30f2c23481e9203217349af44698796171c2e9911b1a124b2c37580810ac50f2e48883cb180a38541cf938508d242849b34e15879630141cf86dd26cd368673d8e14980b301448883cb073e4b242eb938d1b42446c17c808324054e3672593831b43153c0088893109e368443c53839126224444a8c9727054bb634c8c38a59324449768e4b180a0f2c2f083c325914e1629482fd0c094bb660283cb0bc20f0c1e090a125934e142aa92ec980b24441e5839f0a4a149c9c68449025e4b24449808318094b26488938d220608a4293812f0a4a11241e585930c0219149c885d71572094c13f829705224b24449884f112a21e444b92a9113e0044350830f07b6228444c88a51556304439785b31c220abc1ae53919222440c11486010b264e34293812f0a4a11241e58ab904a609bc2f083c326554e3e5148a37130e28f2986c4b112c524464888893192e224c4478843073e45c292fd2470a9a497c9304f2193920cbc4ee49119126325c44783cb109e24444488647169b1b0c77b4911a57e0f2c99f85550a9e04b40088893109e223c71f887907860f04976938700d50f2e986836b12223c845a685d106ea0f2a5a6c39f1126224441e8843227e06c416c86a11dee226c34a8b4ca71b440c9c3c31f0db93c8698689111e42174480c81e8a63b0c143024f2192220e7c449883d1086225416c8f210d410dae1b582f7263a19a420c8e5d07fd244698691351222490498691351222172c9c2c893112222547559383a27e21ba488c2f70cd23974488530da70a0bdc9c1930d270d4e2e65286491cd54e2624884950b894e1e1cf9386a61b0e7c986808306ea339a9c1d385073e2b342948fb10a4a4e0c9c3c843111e412c44853858b9617248fe82fb0dba224c43c892b111e225475586450c1a30d29c1c2fb0dba4bb29c0cd53134549fe93f89b8959f1afc3068acf15014d5e9ab840f257948b6187922ca47f224c421883d247e223a0fdc1fb04f94dfe0d889b6a6fb20f4447889f26f719148e04f218c3a3c8444d530fa61e4da29bcc083010a020496653778c9228f260ccc1911dd4dd64ed832f138d4dce35f89db26e30c3c540536fa5461a7c4508bc326a64d5c91b853f13fa38fc4f2536da65a27028eec9dd23ba26ca932c9c513b20cbc9324c7ba4924a1c9b4858715322ee445d887f18f626dc5178a3513c24dae3238cae98f731ec98b530fa61e15ac9a94987930e292463d5369a4d6289a9b3c893010602140408c04a6cb02149b1c5ff244a19fa9b0d3331395157e045855ea4af495c928535f810602140408dbaa6bb28bc51389b713c2273432788d098ff36b4667925305de31fc6678dad20264d740e483db13553426912911b1a114d764f792ab134d4d6e91b8a10a6b314fc5175357945e28446b089f2a4bf4d5c92f869f146627c45008a0f0cb215c48dc535791322ce437293530cb24d566598a2ea6a74c5c51a4b27964e3c9a9a8c60d0d1549c651d8a37146226e493889cea69f4c0477b534d961a221a9a5cbc31e4d3d567aa8a04a69302fc26a511b8892446a9a3c29304a544662249118a68b0b544f1534393a64d0629f89e0a4a728ac4f78ee924a6103299fc5270a52154c5aa533d808a0bc4109533b941632d44cc5339941a32d44cd42398d2208e43445337932226a477689d2a66b276c8ee89b0a66726f44e389c91c7e27026d0c69f094e0f6c6d05013937a27042539012a66307fc1bd532f8de20e02996c9bd1872271a809c9bd2026271a995d2e318654ca64fe89f7187227928a2c14d22894c9e05c8820a5db154c9768894a64b0df41c082e502854a2e94589aea647073c990c0d712cd4c464fd9311140548962ff82750c093ffe16182db131534b65148fff1a5936ee619807f244a4672602cc05186601fc6dd8842950f2a1c08e82e5031d4c7e043867ea63b3a3c1b590cd0aaa1bc48a0860104e2017a987d287261d4c6e33a81d50b894c36380930d0a494c66943839f25461a7c44d8bb924fa49ac72b93178a7e))) (q (q (ReplayFast.packedGroup 6 0x4b7616189bc9ff302bc4af4bbf838e3fe2318c59103d1115e0ec84571f9218c43178591025a182496e8a2d147628e43278bbf2152440c29485fb0892494c4a7833f1bc92efe51d86bd13be4b9c5df8cdca08b129c82252dd825a4e8c85491030a5217ec224844b24a6253c194833f18664b7435e919ca74b0b0c4e653a3a5524e8c51e89e3061e47ec92653a3a5521a8444c8b3927434e7c35e8a2f139a27843278ba2a73f1ba4372864f26e94e6698086e688af115c2eb924724e241344638ccf174a474c5168a33136a4aac4e54457a48e4e6422b924717c94e6651d8a33194a23246b19398a73b0b0c61a52e7a5ce28ea9c1d38313e54e4e1ed8c390b6212c495053838a7e279288cd39314b53bae4f983db1421076692081d8911b07244468eea9cd3321c44941d983b239a488c936308964e0a734c1d903d2321c04280830cfe18041149102990f112c1ce85ff09264d8a540c2790cfd076692381d91476115e51e8a371462191c2b892c5121e26146438b6b0c362a049b888ed1cd217b40a084570e861ecc3dd909114f22aac66788a111021a8434582d904ae0a3a9cdc3ed073907660ec85d7248e413446388c9174a358c34f9399945a27c451c8df314654e5e2938525025a10fc03552959a0628d2123c4330a49076612381e903b204bc9cc4247a602491c94a939a83b34e740f485e10372090c98092470cee091c9cb939b1126294c0ec827d001d4e5e94a81d923a609f44508aab14a6003c70e807f272e45e2529ca5301094e760f4859ea7370ca4668529586524a5437353998b3e4c961219325037144ae0078cc722552a9655282a8a72f3bac4475393888a02129c8c445001d4e3e293907509f14d5e5c68912a64b093418352b9917222ec6d98d6326ce4ae2987c00f025e14aa97dd0ff13e94b0e18789dea58326ac5058a0d1382072493b52a5894e2792950c9a9039226fa941d2770b660f6c4f7526d806a00c427b52678732216292bc5c70b9a0f3a929d0a9060d48f64d489ff13f647044e9523785ee4ab21c0c3810d5a0dea918c27504e217125f2cbe5209948be2a98555215a003a87ccb53070243e41be522d82f2292a55bc31f156d38564e38dfb1225082e84688b883d307a41cc8b1d04161492659d287250531ee92492668b2715342a8800e879713f497d42f7892a19f2105c1e9073214a40968fb106d648f417b839f24da42e41e585530a9e003c105859318f617642e793572462202c65986bf24a532ce9ab923110c64924943922f117236cc2c3925926a531ee2c99287073e38541d985cd00d649249b48c7b044e161c1848bb9037621fc5e38253196609fc345864726a5385694385df008e42b435586ad234248b49188e15105a3a8c91b522d93e6280c4db8a271686267a70ad22f117236cc9b3926a8b270e7c2c983b70b8e17541dd804700d60bec182935704a609bc37d86ab0d5a468429f92c284170e5c1cf83bd076a0ee4943806b05f60c1470a82910b9e07ec12992490de2068410586b70a164d5c957858710aa217c5dc8ae716ae21fc91a8c8118ff4b044ee43cba4da07a41cc8529025a0dac91e82f7073e31fc1e5922d24ae17642e7924724c24a1c950937525064a6e810926aa4af0e7c930924726de4bba916d2470b8e397e2ea926125de231c4628ccf16d64b5c91692d498ff0e647d8839f001e12542a6929b18fe397c2ec92569cbf0e647d8800f092a153494d8c7f073e397a63fc5d518fd4a6e1cb839f077a0ed49c7526d83d20e64294812d1f620dac91e82f7073e49b42a9854f0e0e003c856932525364a942ec80e50a7e4d5a952d3250376177c1d992a4a5371c1c37d8275076a0ee41ef85df2152050c987526d83d20e64294812d1f620dac91e839f248e4e449369325250e4e4c2ec85cf24c249248269283118e4a6c9355393a64a4a1c1cf81bb254a0ecc930939325054e5629f89bea50728d44f98a032506289a9c9d26b26ce215459c8ca5262d49b61cf800f092a153463f85d90baa495e2e7925698ff0e5c9569261248e0e7c82688c71b66333c96b8c7f250e49249364c7f873e0edc63f9354a72307a41cc8529025a3ec41b5923d072e0bdc1cf83bd076a0f2c00784950a9a4e3e9569256a4cf36cc667858724cd397e923936f25de397c51e536fa50e231c4628db316d64d9c5138a2326e227621e5c397073e0ef41da83b900d638542e782910cee07ec18483ca9c2b089c2ef82fb0376094c1378e14a6cf395c78f89b2a65f27bc4d98a0d13fe266c2588b48a64b164c1dd92a5a1524a9403553198dca1964488523d83d20e6491e8524a61f4bb414a932e98af26fc62b8990a5db0a541bd820304f94a0e2b586492361497e0d889a8a09328cc512860b2091422636e83b9211148f60f483990a520bec91e525da4ba27ba91ec6dd03d20e641b58529025a3ec41cb923d0aa6153c007925f26320ed42ed931b0bc5497e1cb839f0b260edc1de83bb00d6089c9b7867505f617141358252a47b07a41cc836b0a52497c1cf92ed261e4bb41dc839f247a4a1c9239283061242a43688e5f26ce22ca941c12d077201ac97683b50bc60e7c943924705ee4c94941938d209328cc51290491cad4e3634f889926cf2ce49775325852e1c2c99252ed877a172c93092a323a6226459c92eca68f0c6495252ef994a) (ReplayFast.packedGroup 6 0x34b4734860914be04cc5e58bc113fa2c0c706899905b61a844508d630d16226459c90d104b61bb2581cd2d00a639a40ec85dd0bb6101c530899905b61a8444d8bc511322ce4534860917962f044fe8a5f0266304449e89750c8a195c86886950d3215b45818a0b09f613547d5814d0292149c86085290db215442fd870f0dd201fc19492ec9607464c89c8b02a1a3266416d8bcb0d42226c5dc8b2919ca161c0d9900309b23eac29390c10ac60544230891297830b6c47f893d12ea271c82988e915ea336c11d8f4c80a707642ee85db080e2984734860903ba14648688bc1098a014c34f4fdd89aa478c26840538a32226c45088a31fba1f845dc8aab1762014c4cd8c9f17d20b6c0be80b7071203f41d6803f0e731ce43ff4bc18d3e077444c8fdd167215045e053ab9f5613528f1cfab23f943460ec85dd0bb6101c6968a611cd218240ee851914be04cc7ee8fff0d413f763278569113622845dc8d6315562fbc5718c9f207e1a2c344900b275a2fa470281ab0366096424f80570e861cfc1c487ff100e1e7c38d83ad07ca074405a880c9cd349046964bc19cfe27fa530c1d90bb6177402093e705ca29845168bc11466359630586c3209a35dc9c588c7037e09fc6d991e304252f065308a2d0c9e15a44be8945120e07642ed8d2d27ce14646b28a0f1c76182452f813303162f042848a01096236141f083e3231e02b44e58c3d101a20b44318f2d155e3812406c3ab09622ee457181b312e61c8c06b80ab0efa3cb40948c1302ae20325e0d3e71a5a298451685691aca38ec52f818b0c6a182450781d90bba176c32782e500822f04090811f0dca02b405f86971402361461e83d122060e7c214848702da158a71dc1e91cd135960ec85dd0bb634b49f382e50082140c86881d90bb64f14530c1d90bba176c69693e71c7629849f78a2a94c324f44ba82e5080e29842118509083e140c34f89fd1416226c44c84b11672304427180c72756182452f8133031610740568821074a3f7434a8b8b0dd21b948c981591ac93f765dc893d12ea16244b980d7138d298617280411fba282c34f889b1132228c5dc8c11109a29840f48ce514be1a640c584e3018e047a530c4d113fa3cb425880c709c2047c1e8817314c13f7617280411fba43463198a5f0316048408f80bf028a43427eec1e92736213a71dc1d90bba4f9c17285db00824f7c304869f1142358c5558fdd1c754f7e6968d3327cd4eae36e93ab16a538ee3278e3b27bd43465bb84ab0a52149c56690d0a7cf07642ed93eb27ce28b451993f10a12140c500930d141d4fc69f393eb1466182c516930103b2176c2ee804117824b9c04e53e7a7d64c049f893e7061207642ed93eb26024fa430482511c0201ac23893df213e00640d993f327de27729f9cc0f05aa228444c88a50d4e42545558b390e5e00ac887809717d239fc23c89ff227a3d329f8c9db14560b54350889916724dd46d153ef8fc21a7a9f6c3311fcd2f0646388c91b66333c6b18bc0a7d734b49f38a8927d31c3c36a8d2ca7cf34b438786d8a7bf15a464c4bc18d1212642b4864f19ca2f028a7ca5f0db935fe16a89da915318d445482911cb61814247867e9acb195c5814d2d9afe4b6c6bf81d9145228f451885690bb6243c4c28407113622645dc8c111a5a451c67281b307a61a5c9238e25142622442258d65073922c645891029c4b4e6c4484d7f83b2389496f914f144e1af4510864f1afd38960ec92df0bb6101c9f3869f113622647128b6b1672304481086bd12ea23fc50586e50dd22e2c2a286290cae150c62189131002056427184e709760f9a712c899167222845558a2f1422193c7028e2527be1bb29f3c1d925be176c34f889b11322ee459c8ca527ce28bc51a856919ca4e6c44a53e791322ce444d8b6b20421af43728b8b0a8a18a432b85431c294f964638ba5229d4f8e854837aa7c3442477b53df855e27329eec2c305654f6e19789cca7b3408450153d7a04228429eac0a501792cfe2c58b3f18614f4e25889be9e2b2ee45e28f150e4d4f464f689ef1cff1b0c73f53cfa1421b729e6caaf13954f2e55789c4a793025c048896907b6104a524c983149218a29e3c03b08294f160f4939b1125198e33183e30b594f0e7f683aca7830cfc1a08de4a737112c9cd53bf807a07ca9dec8d113994eee194837ca773024c04a8360a76f4dd437453b588f216b27a8c4b10e4d332e7a88ccb04b6098c0f653b3818e03da9d8c1c70cca487a9d7c4650b0d189e5dc862708c2327a9d6c02d005616c29d5c44308e54ea688a856699cb0e7c67281e8a74f0eac3138586a73b0e4421d534f81760c34151527189a213642848faa97cb06c47914457935e335c4e241d988ae4d3c5f28a3b146228dc32381d90c1249c495b85d7212a129c4fa534f8c5a076269ecee90d113346952868897cb115c0ec8b75064204b4316860919a2175c9808be5145a27c451986c30ae2129c344887f10fa186c59c85ed1a7a1b9a5f2d30117ca1b0c4f7939d1391334622b81d916ea04b431693010c6e18249a78a330d86334267fc873119133465168a330ae226d44e58cd125560ca4973886324a6186c67f534f9d564c048e988a115564d3c34a86c31366272466b8a2aa74715cc2d6441b89f2106c2794f998e6e3e626a3c3db1a8e384280bd0170a4d)) (q (ReplayFast.packedGroup 6 0x50e46455477801e21e2a3acb9d12ad51ce169898aa8e30bac71c4ecb857a30c415381ab1d9551be32389fe88df11bc255546d856a16a42724c1d852e06dc60e546b878201aaa34cc430e7e29d43c980b5054e0aac16881b4a8cf3c5ca32c62103662b8a1e9c01907a54f7e34c93de83fb19840fe50b18aea42c2543c041150d31be1688c6ea437182c90d518985be462265dc6c51975431604990c49aef1b0c6bb54638c6a2162979c3fb25e509ce33485dd219a2f8437c855904e551862ec850d0d7509ce02e85c500be09cc303928108d63602915c2b301b2035c9154d1ba2e6346a84bc621212d42de16990b6a2a30b048a85439802a50e2798d03f1e612a1e2848a86a1b300ac86c521b8d86486a5e6c2d31799381e8b98e06915b0af44564f6587c63d92446c2d111194dc635f93709b77003c6dd50c5802a431290ac8b724294f0600793c094931afc524520d8ae248323a6c4b70e99504e2d19412a5ff05bc97f510784a2441a6bac34f2869235e0458d7488ab115446b5155873245520e5ca7d1886292c0e58a74983b0b9460e545fa0160ebaa2ec093012a0d8aa2dc62d0b31072e32981cb0b5d51663288a4aa8af28b44be8945144a51563058b76a8a70cc433286ec8cbb19740e792769d270bac7495451944227f4a27ca2b288627b2a26c0d11e59512e99d89c6a89311ac31f54479332262c4cb93c5243d51164ee944313a1509ea138a28a887182c8d84e4f9c9e27da730c5971cc20e7263bc4bd18ed36963278da4a8831c1c35a48d981720b0446c4fc3a5963f0a35dc2eb0d7550fe3048688a87b2dec0f6543b8c8a1a42a1ccdbd05164312a1bc2eb116d2d2616b8b48a86b0af4160898ca86728bc282850d28154f669ec89faa8631d648774ff59fea43baa17c5a1022d50b650489d513564704506542b8d6e045c288542999ee21f4348542793ea26e45a189a0a84b193c4e889d51b1e3552a11c9ff1e5a2832a10c8810d21507e15f82d7131522b6456916c9a3b347458f541d83d21342a0dc7b7051d4a6e930929b19655066293852501324b4aa0bc64f147950563278a28a63f022498f5413a602191c51b541186f61c32a07c9ff13ca49ec4fb50aba15616b26d2cccf182636944fb540d875227d2a05ca11186e27caa04cf0110c5501e40e877ea80b22e454e540393fe196450243aba7ca0eaaa00cd1d18e14ffe06882cb05694ff651686470ae246e45074a61817629829fdc2850ca625da9fcca0d152e266a9fbc18113354fd64ee82c913914fce50488d527e3191c50553eb93f627f432388d4a7d31c1475d53af88c24eba9f3c493091e0e7404253e58112021c33d48838cde220a9efc57512ce1382733c5711ccd4f262248922a78b0f84557481990320a3a9e0c61d10854bb61a2834718654a2614b837aa3c713448ad84d8a2a727f49508c569163112445850f792ea4f244b05049801e210a707ce0f13d539a64f089cd1422338c4cf4d2d9a5a2832707ca2113f6480c5044d2d93ba266c4e48ce3830244da581c2e507050dae225836a8bbb153c37c43ab868e155437f4303801e229a0ecc6f50605014e02981d9145228ec51885dd03ba176c824834f075628dc5818a051cd2380467189a105b645c41cf91d699c71424268839f25112c0e51b86471452182c51d890f130a1a7c4508ca11ac64344345823516050eae824834f00a607645148a310ad228ec4a6890f130a34b436585db0bba077428c85e51cd2182452f81330756281467189a105b634e464c889b114206cc5dc8d6321a2339480184d91f56149c860856302a23f9c84a86930ca2383a671c0bf19c50eae2b4869f113632645dc81b30756327a868caab1ac6194c90f82590d15425e30f8c4321960aa478885850999412602981d9145228c42b48a3b129a261469685db080e17740ee89e30e1e359451b860b0c8e4d14607917116521a9c84a889b11422264451839f035606cc24c84a5093e2f146b18aab14d22ec43458d03050a0f441c49049140a0eb480187f7142607463cc8ddd18a20742824c94d121e261420381dd1e9a42dc4d080410852140c4e78c511425359671d86d494c302d44b943ab96ee0eac25b80570f161c9a029c1d900a628845128a6114464f9473f4bc1846e08d48a14a6180a607646968a251442193c4068e6927ca297c31986ed065204b43e09252901b1c3c71d9240884b2e8c4e2405383b217740ee8a6100a628b4327880d14661b0c212834f178228048248e7f073e231426c861b1f56235461ec4330a5110960ec85dd0bb6101c0298a61133a20342128e01146628b40ee89df187a28048a99048987b0604169860b12fa241c05c8e7f2716231c145876f212d206640c87ba884b014c4068a33145a34b40ec85db0bba07740f493e9069e2f0450086dd09a21b541b684251ac92f0630586c312fa241c6bb8e7f2716231c12c8db313062c0e1478f170f6d20360298a2d14c226746968b0314be434402c880d140204b4294844b06e92036327880c96ef15a45e0480d817204cc304856912fa25144838519025a272c5bb8a0f096230f465a880d10592dde5bb8529278243da868c70f1c772a2436c4bc195c625cc2c34b039c76014e530805313320b6c350889916722c0c6528a2a9607014c530899905b61a8444c8a691672226c5e281d90bb6) (q (ReplayFast.packedGroup 6 0x26c41688975127a23fc39987351bba29f40bc830b2669511e3108681122648b60bc8566a44728c434a939ea36f231c440828d227a1bb43488caf066218847f34eb3851a06c41688db30f4a1d248178d8b03e602e401e8eb30e69421e1c4858aa02728c42a0893d11fe077480984a7210e212444088c70a7a159c0bc913b0cae1954489828b0c42322a89dc6ed06ae1a42843c3a9096236cc4118dad18262dfc2668415201202d401d873321e229d40d58ae4a02727b4a508999228e03444e34d9180820bac286927891b715a467084b104ca016c6ac88db168e421c3278541186e404c4248ec11b21421e8db8407210d2d1e5c28b4717dd404e6d987a517de404c4aa82d12075404e66985690962193c6c283e107c62f5c4d182d1051a404a843c6cb0a32243c4c289b905a20a3480990870bca0b441469013109206c42b484b11ab2150489d86530ca2488c676902f28ca1a0453e922d0acd488e42a885f18221eac27085ab03d944ee2a082d1051a404c44081b10ad212c46ac8ce91e4a1a44310849f14fa310c39a878d0e4e1e8c4168863227607cc7968a4b019e00f2809c1b11b661e943a48d8b28ce07cc05c922291b715a467084b11ab2099446d9013109246dc3278541186e3b044758d90a36f30dc4fa5013896236cc6d68c13199e2fbc87b8aff202627d47968be91c0a0f8455789bca0270f6c66648db8ad233842588d5904ca1a748098849294246dc32785411d8236440f5914711b5502e5dc9466a36f26848a380d1139d451e56f905d1e59421e46388810ad212c46ac9413207e421c652854112063642843c881282640fc79288710ad212c46ac890f146e182ca575013880e07746d98c1317de52848098f2d0c9e12c46098569199e2bfc0ee85ad210e3b04103903ea10f333c5fd9446a02726145fd89a099c309944fb89fd13f633845024e3b82fe46da674d08719d93386327856913a6259447783cd118e334c6678be90cc60f844df8bd7865e0af491543cd974626fa132c05b0e061b543048e3b249209945118a2113f628244ec864708c627ac1e689af195e22046678456879b1c0ca3089c528ea265a132c05b0e061b5471d86090a322f5c13289db13aa27741e689a51aa621545739486879b276c4ee864719d227443819461137651d44c6426597ae492438183cd11e625a44988a0b141a51ec9f889e7285a47042ec94610d6a27044c982bb03022fec3f788810d161a2414582850a821b647f3830904c92fee3b78749216d0f365eb92490e0633843f7884910e222041e68a2b17f626c4168828d173a33e25fdc53d0a822fec4f684a728860ea404f86930c9a192c42a885d051629a4586891318a2404a5fdc70328c2271ca3a8998879b1c0c8a383cd17f6127c2528097096235642b285410db20c24a05864723821a2c6c288df05160f8402b874310361ecc21d85ef212216bc4318bb9050a088c0028b76a81726cc16891dc97f736f4344864713650f362588d590e0614f42a086d906120f3447589ef17f6191c988c2850d15451e381947897f7150429e84b11ab225844f786470d161a24145849f17f50f360ee84070bb2518435a82bb19f20a2c14283cc9ab300b4014802b215d0f36a2e83cd017206045ec8a7d0e6a00fc2b380fd295a1dac0678d58879b262c46d83cd1336191ca56868899c349246d987490e06161c1d484cb0db20c2467082a7057a26f2670d14719c20a9a8a3c5d90d6a0aec1534bd78e0627f4477892d13a627fc3239147247a1fbc440868b0d120a2c14292a528c226fc4c894351c9e1b641848a6b065a3f9c09f8bd702f5451e6678cd30ede27dc4e9896511de27fc5de86471a0629e44f2923d07c60f84a3089bf132250d46288aa9030202bc89b405ba28e4c445088a2f1406278448589491302505c5138a3d096215a42a08d851b220f8c1f08c13199e016c7028aaf29254c46926853f2621451e28c9147142228bc50189e1121625244c08a27096215a4a0594ab146a4a1ca54864710e2220479294af8d161a241458285093e15045fdcd850e86015c1f087b3103610ec2f78223212200142d78bfb16ed52b62a08fe6a9572974a4e94a5186552a666787490ede36cc2038a27145e15a44c0890b146a1c646a98d03073e26dc85b83d10bb2267ca19906aa94f5294a4e9048a28f14fc8a354a5810e15549878080a9470d241a5807ca9431434484c5d912114c3e225930ea28f27f44e989fb228e1afc4ff8a5d293a527e181855523be229aa4ec671293708ac04194998896181a0e8c5690b5a16bc9fd83e303a21fda9fdc569163e16b479283e10759451e187856913ee24b44b288ef14b24fec45c8db3228e06aca4c89be9b2315a42588d8507c62204463853d28a644f46ee8d91188552666678cd318a21d6425d84bd12ce1c6c2d686511a85525e87e8c42a6470af46698c1318a245b4159932309c150c635e832f286152569eb8a08a9274c544e6549181b24c829ecd3d91409523e81089d8a91b087410c826b03b5522e3059076a913231c6098f2ca90f269495589ba9f0b20c41cf8f84a90b28a43168a36a1b343645cc54838d321a5451e8d5113e552066618afc98970d14625547f934232d44e7547da22251a2a3dc647288551e69018c13109220c45e18d6307b630dc25389710a7a1b5420985670c12) (ReplayFast.packedGroup 6 0xf3253bc42514ee21a45d883cd8a7e0f3253bc425096240dc2be8ce114ee0b4c29f818116fe0f344c089cd1bee517c3b580d10fee29a48414a778a7e267a1c7c15700b6334c6098ccf071e257447384b1190a278c7968c3909c20f4453b89a5203626ec15f80d90392035c158833512cd29de4e885d3018e369453b898c9b4b03444dd4c85884a4d0a5ebcb7f01fa14f439c4a7785d601042868cab20da10bc64283c1011212aa3a7d43713e90e3e0ab8da51826016c28c8bd7240615f486c84b1182640dc4118b850a82333c67087a50e9e268c4ac82d1051a406c29e838f007a29dc2664ce187c24e8a01ec733188600f40d681f2871f333c3a4857d071e0ebc3ff840900ad1d3e2588c13206e208c5c28541199e334c2be82bd18a239bc29e874f099a02d47b48ce103922e644c24f69937225547b450d98962304c81b8823170a333c3b780b905a6060456f8b7f01fa14f4065838f24061ce480d8ebe97af055c609920300b6055c6d28bd721b252844de50d98962208c5c28ccf1b5a39bca1b90f713ea3da619793228e9f333c73784b1071e132c1d78ebf0fee035c3a7877702512f5e0ee8ccf18261dbc411857d17ae02e4169818116fe03f429e838f24061ce601f8739075d2f5e4118b851826334c25889a112a213841f183e117ae262a723c3db1c8d369602d842502ae36944c0890b19a63da44db82d1139a33840e4903581ae0ad27b4cc130ede12c41e69437260d369629f8156871f0f841c785ac99c3333c80d8cd3039231442d9916d0656259a47ac2bd21b250c2441c5550ea70d2c37e43cd933e02e41698e6882af016c4fe89d302ae1fbc42488811172231c1e686510c9e281421287531406150c2a2830f19c2220c4d482d1051a23d46de4883a86e220a670c92d12ca23bc4f292a512af322c46dd22d22cd220e496896511de2644169818114d626fc1b1832d22cd0f364e983cd135232bc4df8753174628123a9c4250ea50f361e68a05084a1d4c44189910d1250dc952488383020b4c49688ef084a280c3a9937123f22e5434586890a8a27fc19482851fce527488b81510605055e02d87a50e92334c6d68c13199e055c4fe864f140a10943a98a030ca2194c44189d313520a344fe88db12ae27944fe93290d324e4a4abc0e913520b444968965080e26fc9508c51206a07c246dc9d313520a34168830f125a23bc4c893370fda1fc45b58d630da21d2c349869709c610240678fe6910717544fe864f140a191c4ff949d13a6220c175943713ca4a941ed8413006e076c8af488393220b4c4c889bf1d4216ac62b426586664fb20abc05b13fa09945028cd313a6055c4d482d1137e4a845cc415780b627f43a48265140a36944f281572942274c4c8818105a61b2c3b785191106236c670895712ca23bc78e4ce199c23eb246dd22711b61faa441c9d313221dbc441895782f603444df48838d96274c4b288ef0a3226440c08957110635e61858f1c99c3211446dcb390799220e4e989910302255c16981dd0afa236c145888292af12947d682070d11055e2e98a0513a6280c1878dc1118a2dac66e86090b3206840ab48db8d1635e41b1488392ca23bc39187610e861e546098cd30e9226fc15e8c31054e06d47c081cd017a03a462b4265884a1d4c4e98a03199e09944d491130d2a4a842d7475394061824306888284cb1094501830f0ea61514132488393fe5274441949e8ea7333c609896511de0a2c31291f91c4221f434a869719ee16bc2718aff07c21d3655789be884b1c0c8404265861e150c0ee896511de15f43a18795137e333c3a48c311cde06d20abcc31137d016e1328ce100b628a451089d9282a055c463842482af2824258897111f628846698c1309c20f8c1f08bd71389016e670826500b61b2c46d89db13aa278c473892512ba3d0c4ab89a51d262204463853d0dda44bc3108541036215a42588d8507c20f8c53e874318861f7418b815714964ec40e3826110c621ac3a98bc51ed229d20abc15902ae3cb4418883515561d348e1513b84b61a1c52581550acd44be67686890d16215412d828918223cb42a081591fcd3a4e2b484b11b0a0f841f18db31826333ca32902f28ce150479693b120361cfc52580d50e35255e46d89d513b6338413289e31e8615a42588d8507c20f8ca12895d11ce016c36581dd1d262204463853d0dda52844c680b90a823acc34586210e861f7418b895713753ace12d8a7b0366519411b885f16ae0aaa749c95d11ce304c6678f2d1c0a310655789ba91b73384132805b11b623cc4b489311416284c2b4864f1d26129c8d886090c3e18848098db318823aca809c8c71102212489d85669d670ea425385691b661d246d68ae5199a10540d583d50a823c5c36e8c430e6a0c2453a8efb00753a4e46d826519c23a4c4638a0b1426193c5d189c09d27282c4b488f31b661e943a494651d2626ac16881b1051a40bc0f9934f14fa1cd466d803c9d27279c0ee85d91d2625a44798bfb1325236e670826500b6236c47f893d1462150480989b105a20a34759912f109222048db853d1916195c32a9446a25f06c46d9879d00c63d1a759c9b1051a06c41688a310a8225d449e88ff09623acc3f78849118e14f48db86570caa488ca23858910aa217c60887ab16ae07cc99a803d017244e48978f4ca66b))))) (q (q (q (ReplayFast.packedGroup 6 0x289c4f08a2f121628f44c08e230ad2505c4f983a9094e46c431090131b5a105490b803a9c871414684ce7b186f112c1b5909d14bd1f2e3e5870d186e27f44e98a03140a26fc327830f065e0af435e8c610dce4a840759471132130de29f87cb112a2eae2258b479c8634223e5c76d031b18b49e7404f809e06343e58c0b26b51f2e0c687cb1412284c505804f217a4f5a3e5c18d009e308c9ad43ab8f9622ca0c6cbab009e3a4c61b870706861bf41d586fb0aa619ec1378c0b031a27f44b2892d01ca27ec50189a918ce26fa0c6d359031a0ba49328b470a7e26044e69151133d063638383431b620df41c1831b031a14fc8fc4c0b8e0e302a61bcbab186e42f40274e93809e42ec9a78bab009e42ec61bd2030a7e2eac901804f145e289c4858a3d13022524a0b8c3713e6524c8a8899f05d23a4c9c989b69d273a4c99b91e8a2a312c465a882d106a2f143ba9150a727176490191f90d714d9699c8e7f28fd4a76359915385d214425d5c04f18462eac94e870710ce4d944df89fd13fe26a489782bf255622dc4358da922a54d960278c2326aa013c6118bab253a1c1c1a186fb0c8a14fc2588867146a26dc2b891b913e622dc4cf941f139a03440e48df100394a765d5804f18464d5494e80e513fe28149aed2a11aed4a760278c2317564a7429f84b112c628d25d5c04f18462eac9a7c7070686527444192e5a22e34c69728c329757013c6118d3113fa23bc4b280e5140626a450289bf2542193c15f86bd1b822eac4638337066a334c66782b520364c842d94bab97561ba2698c53f1a614d0e3278dc0916f0ba445b4d31809e308c44a844b1a62390e84e8fc89a63112c6988e430bfd4cde34a84b1057e07246f885af2372361406880d910d62aac1f187ab1192150429e90531bba00f41448c42a44728f49589222a66b278451a89cd136e191c83b4e21944227644d78a2714460a3435f86471c41499629f8a26a45b49945145227a6021bb23cbc6e50d7a1e5a911ca2f13c2289c51e93bd136d1e5e4f087971399480e9ec89fca3f350cc51351c3a6ba28f289ec067227946de4f98463146944f60328640a25f27f4a078a02a20b118c4e850d987b631c27ccc28d271533069558d0d195d2d6695589888f1714fc4e6476d8c5e110c9b1843d26c902762e98b5880b7167c0f48598809f016c027809d084a4d6a2d2d49d03b311641a581d9230d1166a4e9117294a461a04ec04f26b6013c509805b13ee2754505893112d223cc1c785a5065e0af43b68a0d0ae21b0c04e88c7118a23343a48cd31e5e186c886872f1e5645b487e81cf039a1c6c3d8873f044611623b6c62d06d600422d2c04f1381055e36185711981013e02d8157009e169421293548ea352743a7834b03b201fa3a7d49d222e529403f45a593b628c42d293550c8a4c0431685ff08864f3a2d2d3551462271c2a084b117460cbc15e88c71192232c466874919a6304c6b1884d0e5e31448b682b30a7a43f406b85a5050a0f322d2c97511fe1cfc270893d12260f746fb871b079a0d6488843cd86ba0d8418485650ea21b72027c04f079a16946d2864713b916967a189e2879b016c027838f02ae0f3429f89491302242c37084b10a32191c3298651139a1d3c6698c1318a21c943c587590b4a4f7c06b84e48e9f27343f7874f133e0af44a4898112161db44db828d039231345258f17081206b4a1e87c48edb21240ee876d094e0f6c9018567106205e47b4cbc31f32350a3a7c0d1228d0f360ab805b009e0e3c29f9416871f1094322857d0c8e193ca099485079a17fc30092cb04522a2a027c15700b60e3c463804f0e9e4d026d2c77d294607662a9866f08921be40ec86068efb527488b94a500f91d3e21289e3194a27743728695079a46e44e843cd8c5a174c2cb83c1279d013e02d804f084a0f341c781570e9e14fc48589b712920af444087ef195e0a3462686910a8215949138bd71fcd1d3e02d804f02ae14fc21289cc809f0f340ab838f118e220402784a70e9e1a4414689b8809f055c1c788c7009e1df429f87968efb231c3be4d59861e3bb2027c3cd071e055c02d804f118e2e8c4dc8881051a1a4465782bd190b182442487ef0aca1b741849104809f1b2c46388810d3a013c440903f10921fbc2a0898b05a606048a385671f5a00a40f580cf093e459c345806306c5013e81f84b10afa03a44d189cf05a232bc1468e7f227a1b94a29853d0d22150434a849f1ab201e46ee88750c56013c2048b6300792f5e195828506c11df64e78dc113990f3602d81570efa0f3253bc4a714ed1df62ea83db240620c42538b5e8e9f38348dc41298efa04a21e6c05b02ae0e3c4248881118e0f343b6874f286e26f23a7cba30e9d29de8b386908f2f2e8c51e476d884a50dc9c14739a94a51da1e6c1dd09620f3453b80b905a6060439c881f10522b9c608877516ae338481b8f7315be03f4065803f0e6629d42ba85af032a336a39cca7703020b4c05c81dd0afa1ce4418883515561dd46708bd68e730774258857d14ee02e4169818116fe14f46fb876d10d22ec407e8fed0e711db60c082d301720774258857d19c21ce41d780fd0ffe1db43cb8bc5190a40dc4e789592272514c3924c8585a639bc6178cdb061606d253bc9a11746262a1e6c42514ee0f3441a4a77884a29dc41483cd8eea) (ReplayFast.packedGroup 6 0x2fac0ab924724c241344638ccf111a27f49ae89fe968b240c4a0897914fd2d0e47d893912e229fa33fc035006213e20abc04f02ae2fac2c9867f168615442808da11c6a4e6c45b839f240614fc5e34b438a0250c249dc3ed24d91db6453883d10f2210c5a188528cff2fac33f804f2406513c2a685511b7519fe027944f0aa2055c33f82e901c2164ca2a86b109ea02645a3467f809e2faca2785510a9a164c0238157168a19fc194833f186645e48ce8e1d001e01fc35e941f039244fc630467f809e1db4a2785510a9a055c854859328aa19fc5d580828cff19fc007893b1b421aac1be54559de24b2c5a34b458a0a2d1493c8e7b0c6213bc4694beba17a055a2c9c04f02ae42f417380e51c8a51542c9924717d6498482686db0baa231c2828749008a52340d0853f139a267c9afc2c119b5164e02781570aa215341738e45217a03942c98dbb9b7608ac9af844b14e6181c304864526aa14fc51389f30ad246c22c9c04f02ae0b9c72290bd0db61754282876d008a42a4a4681b700d604b42c9833f04560c1a2c9c5510a9a164c9955455809e055c1738e45289f506402753b7876e3bc2546ca2f13c226dc54689cca74327444c689a516862762615c1b1185538d673d80e11c694e0e54e93530c2649aa9acd2d30a552cfe1848b3ea6334c649db5341817203f2970c30f01d522a627884f3013222a296bc1bf18c14a6e217842d08da12aa911c2eb1689397ea1989dc8f974e4c4e9478ba18a159a1c7cbc922bd055e3e5838f24c2055c3c5488d8a7e4b5a3c5c78b13fa274c4ff89a9111a26fa3c5d3410a7e28d451789b7111a27320abc7cb071e013c72f850117d6498428292470e1a38e415d93a1118e23143b78b6b258e055c4e9929b1405055e93093a11192358c0ab89db13c227446f989dc82af49849d088c516d61e2c465884d1d8223246b188c719a64c04923929b0a8250cc197853d26b24e0c4a4899f2726055c0668a769cbf0e3c3e58e5f24064b8429f9222a5c31f2c1c78e5f17d61c348fc4e5f8f960e3c923870d1cbe1aca94dc30f25a9499651a89e1238226da5f5d20324924984932929b2602513a1c7c7cb009e0e3c5f585011982013c2809301288a141454088c7118a232c6d98ccf109a4b82a28c60b28f632bc4d35445a4925142970d30124924f5c97093ad286651144c892a503022f6aa22c6c31d8244342a09454a8674fdc7748566a7af2764511899713d606042538bda9983330450252e1a88a274a5f5c7cb071e49240278beb25c2154407084f507a24f5c9169433288f4c0454088c71192333c6b18be713b6511c51553d7a49207749eb8a31140a278c514890f130a268451b941328f616b44318869178a2ec485b53d783ba2a04463876f0e92333c9eb940393fa2fa44fd53d7a60249249eb9403080e2fa447f897513b642dc4cc54038b5a513a9ebc5ad14414b8627990750a4d33ce8e089b099a327bc4cd922913652fae1c787cb009e2fac4fe89d313f628144ff94030c1626fc679832f05d64b845a288c90bb2358c6684beb8f960e3c9248beb245a4f5ca19ca3113c6273c4dc8a372826522a9ebd301245a50949eb82bd2865511e4d8943d8c1632baa19d22d260250949248a81118a2344361910d119a1cbc19793b91192358c46387491b66182c65785891cae3cac48e897291a328ac46889b2a86313c41f68e7aa84b27244dd91c113454f6692493d913912fae3e5838f009e0bac5a285d9198219dc5f5540f8dba11cc85053d9938a271ca3d89bca69f51144ec4e43938a182c4e44beba602013c1758b450bb2492473d91c30b262a0446288c90c36358c58e86091c022fac69e80c5218610cc36185ed024214a410f820f040a0c0413e4cc1a49228c451489f528f628da5f5d30115022314464861b1ac634f436185ea97b7159c5ed8e7e973b02e45f54a81a44e4dd49138e7f1e410e3e3e5804f071e27f44e98a05114e27fca0189bf065e0af43618da318c223249508d630baa2a045e685010c1233421c7c04f0f962e741c78505018633042a88191269e390c58e534f911e225c41e8891113e22344274cc18a0250621c7cb9d009e1f2c73d857d163a18245ba812d0a520e6c27a80c7269e28c44f189cf137252141c78cc0a77b3434955534fa6024d3c9de93d793b626944ee81c91aed4ef65d193b1865e4e8e4638cd327270af4159534f939226ec7cc89a2a66f358c3e84b1d963a1b748c6c43f21412e7602785d51502141428080c3173a50642a88191179a390e5ba832123192f362cb86dd077642825cec0450baa225c0198891113e020c429832f22be2f343578b9c9503175436d86b31cf60bac0618a810aa2064407084f5072e165c5ba86d323192a0627884f3073622a683a852a8f97013c3e58a8113fa274c4fd9203140a193c72188a9135223444df51c389e202642924a818a7e2a02749c26f04350c9e1288326986f11c41e74a818f96013c54091c3186e14046844c379c86509c61b8897107a227c4278843227e2342540c7cb009e3a4c454870d144e2784517890b147a26044a4899f0ad2505c05c82d3150227cc90bc50123f317643594a81894e46c42a0901310461d2484b48a99aca013c3e58d090d561abc2808045291a22ac0de80650c6a21644548e5b08922a0410d4e9383ba03a41758e430e1a)) (q (ReplayFast.packedGroup 6 0x48a44c85153801e2f24181807d209251dc70e8035094e4504447860b013e42146de50b983aa3bc2748cbcd069242b266ec3811922153c74880e70aa6013c5e686750692020c2dd86fb073616f40ea80470a52337409685a11b5e42e48a94e91870232442a9804f179a32ce33a8e9101053246659804f0b9a171c02783811ae23244007805f06064124a3b86450cd2526e44792f38ad6510a648c04f010a32445284d71869235c28a9c6af022d36be09685a1031e046266ec5111b5d32ce1c0804f163b00cc58e8acb1ae2003a58ec67307f216ea47cd1530d690e0666e80810702112c7d88cdc8703013c58e88f919ba05bc85e8163010e53642e785c70b9a32cc4a78381048208b266ec04f11f22c7497990bb19ba526c698949b0b9e3012275c3fb09d639ea979cb1d217a013c97985c70c7607a458e88f926f2294400794b1232a158aa58c33f24620e749edc523087e494a979c04f19ba23e2966d3db13c134264e093d309c13376a6d8b8f892212542dd4b1d809e3374a678b1d010e04bc0408b8f0cfa3424a6b92ac9a133374a678b1d009e0204a6b894a963b013c47c94db163a35942b186ab1a112c7602788f929b64de49668563232a4bcc9188b1d060e52c48504b1d809e148c58e839d08e2495aa58c43f0a51337602794cf29ba173c2e38cdd293652c474ece9d0101526e336949aa96301f402f919d1866387432286bd2782444a66ec04f29ba17342e385cf2962491ca69929f25324a1c52b89d313c6337497754dda99e23e402794db29b2013c74e8032a9b7158c8ca9358a9b3533c47c804f129653648ca855ea9b3013ca6792cd26f2535e1cd8fb0a9ab09bc13585bca9a722e44598db316724bbc5028a371452027c4fa54d184e209d42de54cf809e23e424884950b76022c95654cd9412271457e8996a6df284c4e78afd134149969328a2699bb4a1c462936f16d60ea466e89d0a99706c44d34c5798ae27daa58ca3d29622732a64c64913dd531679f8a28a963278419794b0a973408c373490d85d224329d0c56b0c924ae2565d35900ba2b2c2de52b98d864ae29c1c64928494ae62f58cff1b4500ce01980350b8149ae27884f90a0a0382659ccb324c129461fc8a509c4f1c245b848f9809e389c47c4e85944e222c4db4cb3996649ac9438309270622cc95c8b3921860ea474250c3994a27ba47cc8f9009e1494293812f21864b349bc90bd272e0e6c4a58ac90b8e06ec31d9346a187149c09788f9217a4e8402748f9809e430c47c542b801e19fa861c527232a4b4a631cd7518c523e647c804f1c4f389c9bc8d4d811602249c885249a4b47045144bcd801e52e247ccd4d009e531447c85cd12960fbc9bc494b8b8216ec13c867c91f3252c47c83fe929735345e694c5250e1c3402794c9272e149c03290c3025e48642d0800f1592011c6ef894b1a4a50aa564c5cf159153269bc804ea98b013c44693a1a3be4e82a5cc035284f46b449553a1925619b469850598c9227fa6a6c04f298e35342e694b89a9b531ca648bcd008e013c55d852729722ae4355812d24321ab406286dd023a18244a5cd4d129641643248a04929727744a5932ea0b31924a134d4da47a4e844a5932f284e1b0ca1694c50962305c6a69059118d532602785cf298e52e26a6ca09145227146a68996a973149429394b926f1531e8818ab90c6a1b729a7c9d913ba15ac9a754c5937e26f44e489c5297715ac8d84c15982a2e8aa5cc39b025e4d662e08bd50b7547c62e794b8979b013c2e38bcd0cfe46542e085bb26b2377c0ea848f089619f25e6c04f0b8e2f3438691f101165304529804f161e1444a3881d6a3e3013c2e38bcd0e1a1ad4a5d8f5705da2f3438694bb1eae013c2e38527025e47c40ea85250b820e6c04154bb809e171c587851128e252ec77854bfa3be4afa5e6c04f0b8e52fc5e654c3891e122c2dd54c18b7a124c2e054bf8a4e149409684492576513a5e6c04f179a171ca5ed4bd0a4e04b45ba92bf0b2d52f63168e4b0b2e0f0485054bba566377a7e1c62d28b63f0c2cb4bcd809e171ca5c93970c722f32a5cc3ff00661702a5bcddb1c3952d61a58349294645e4824807f186638742b4861d20ed51ce6ba94729b97123c6e554a986960d2419494a322f201fc61994a91c39527ea4f9298a6bb4d744cf435586aa527aa59c5710bd952c651e8a2713c226dc90d8a34a95f10fc23954ad9462278c4e789b929530c3c14681c911592a365178a3d13c2273454689b7282e0af43e881c9155616bc34a8c60a93f40844ed549593aa26eca26898ca6e74dcc5154327a27a0c9a529ca53076e0212a49c1c90c9e3182a47ca0913d628844e290d9135d4cbe9978a22a917030c0a74af18d7a1ba45788a9c969328445018a2713e626dc4cf84b1169151e612781bca8cf03444c651f180fa30cc8c38303233a45e48f8916ea6270b9c989545584523f24302544f97d6165c235806aa7a74f4c4e0527fa4fe28daa0cc06908d62a2a9cdd49514154d764cc9021132d4be69ba832f291d3886a4789da9b7744541af4beb8b3a093c2cb4355a6020d525d5c9cf2926271a4b5ca11145e27cc4cf89b712d62732446c081010e0224987415785d61b6a027c04f02ae153c446850125f20fb433f4b47a50e3882446c04f02ae153ca0c459380ce019432141578b26) (q (ReplayFast.packedGroup 6 0x26ca395d2f729b21bcc50689ef1dd250a4853899a8de71afc97a41d982960764379850709a20ed444f46f383b2141c2ee870302961bcca4e8bd9061e2974a53917900fe4f040078cfb006a4a6c2ec82bd296d1bce28392870de6242439c94b50e561df239cd299168d1cae395894112f2319c4d9472b857a1afc39c830f0e551df64e294250c8e2722379c63b0a0e13441da81e90d720aec379884e8e9f31dc8b546f3a50e13441cf86f31086327c42e8bb10e72266c50693f7213644da39ccc9f153222ec9b846f3938a2724187898683b317740a581d923f21df437a86f31162528a0ecc5dd0e06052c0ec850b0e7252745ec8c711aea177438181d902961ce4187850b0bbe1ae4a6b82bb12ee28843a789b1065225ea4bbc30f17b252740a58c21222e18744bb8ddb134d445ea53928b135e445c0e48329115925de1ed897714ba38726bac2eb2342297467dc00f005d31c60c7814909a92f6604494a492ef15a463881b128111ce62859287061e25dc51589c714421afc15e873892ef4bdc15e830f0c76142c4bb82eb283a1ae24bbd28718422d1c6ed89a708c626ca39cc9870e5733ec5c141d992ee07644cc8a0b138e1d3ca3994dc83b35274a718d7503b2263c4f3818101a22e9c19491170e710766a718d75293a076452e94a522dd0766a4e81d903020344395861d294e536c88b472b81a20604253949d061e2f645d385450a860cac1968a5d294a529c0078569004a1fa43958b4f0ca22ee4525946514f9538ea4e8a5d294a45e24bbc14b12ee26644f68181169e2dac9b94b4f894e211c2b349778bba1c0c94392f71aea0c3ca7088eb125225844c789e713de27ac0c080d10d7e191c5d38b830a8625dc5a7832d016e127c8b354e1861e129ca71899b29c22832a71c6bf0c8e2d3aa70c3db08c650cea1994df9a423a8297bc9bd25ee2702a6ec18101a2536e1948ba688b3072401c81f10f421ea45348b0d0562391c1948458a9af26f44e289a3094e187484688811b7952d64d8820b26e550a64cd89c9141a27bc3e189b2a14f1a648534e93871e2f5474952f7a5ee118c4e4533591722dac60984ed1d414c4e80c8528a3f327743069038980f4a1c9249335145d17768fc917f220a17740a58883293a4c4c37e86fb222e1df43a7854f0c8a45bca3b8181230e129c8278c06a6271774a4e888323f245fc882814b06524c4c37c86450cde45e403f916f28ee003c895801101a22bf43e887d31556207470853138a9e154ca51917900fe45bc8c3947703020f6c2538ea1255f34842b351f98bba052c4418d65293a47e437e86fb222e1df43a7854f0c8a45e46198e1d001e116401287e9051a319ca538e3728ee4a461ed84a7285147e62ee8d65029647e437c866f295147e62a994a89b97406430345dd8bba154c37e8dcb0df145fe28590eaa07340e44ee4d0d9a1a44022eec14b22fe19ec37c86fb0bba15540079187111e47e428590eb251e52a28fcd17900fe003c323814b22de45140688d8310f2141c71b86b30bb252d25d3c2b3174e2e528bfcdeb22fe142c8fc928f801a13428fcc50b0d6643ac9478f5723f14a3e2ef92358c6213428bfd14522fe141c71b86b323f318eca0e517f810e191413d8bd504de09d437e854f080601148a286fd0a9e052c948917f010647e431d92af246a07a4268839d0d62148c1098f03060d48d68a292872492011435a8217057606840de8065018213641cf858d10aa217c5738b5718fe0c3c15251f98baa0ef45f58e60a2ff48d40418ed1077a148c26c9165a2c60c1a8a2c6d9001a4592882c50723f140e64ed910513a9052e383917f029645ec8a2800f179240e401a9140a28b154c5ef50398e0e052c8bd8b73181645fc1ef800f22de387401a83cb22f2461c06882cb1256003c619888f0c1a191401985c70b9a18eca3b81e9094e00e4344888109b21dbc05680f89e6f2ee425390389c6f174c58443838c7607a20a5c14b0aa6431a0a5d17f0e0e052c75d8c4b001e01fc61986eb00220e0c41e82e710ce36c482493c10a0e15a4a3b84a71e6e1cae71b8b1e870745e41ef916f001e1bac00880d10596072415a87cd0fa21f4c5dc8aab103a0e0c39594771d1b1f0c1ed869918b51cae2e99049278233b21c1d17907be45bc00786eb0022034438386b30a0e0d0c37d94770c8a38420a5d17f07be1cac1738db109fa141c0a5800f22de01fc8bc918728ee4a3c447414b85ce1c1c1a29313052a1bf41c1814b1d191cae8bf83df0e0e1cac1a280830dfa1bec2a7864504de535c8a28c0b246a0ef47785235a52249249579287246a26c4a6cc9b3134e118c4d55235a9b2536c676908524695366a6c89eca9b7335c4318bb919d9536651591b5894e354c8428688a28b177c31884d909a2451435891b4a9af0ed428384d08e573874007916f00fe19ec8bc888f25561bec0e482cb0e551f0e1ed81c9059603443e18c70a2ff1c1c2aa917ea9a719b48c153c98cd64f22a67c3ff26b10f1e56b8ef1037201a41e354b1a9860e6c9ac5495a92a274a8a9c6090b2e4a1a66ec66d0c0d2d261c08b49025e15542934b4996920e0402787070686302c86390ad0aa634c2648c9e1136e27cc914899e96930e04648854f01ce013c66e85cd0b9e011c2e3855322a60d2485687030d561ab493c8b490a7e274c4d489e513f6) (ReplayFast.packedGroup 6 0xc6476d845928ee017c7558375111e129c3228c330c1a425218cc1fb029607642e5857d1cee131433a8349215a020c1c383bd09b213440568515022a02fc08789870e220a4c03581b908a610fc294859f073a0bec304872b07a20dec483897d13e228cc4e58a39136a09fc25386bf19160afc5c1854511020c4c39f8dad0ff60ec4206429386320a4c1bd472b8c121cac291843f158e494a395d1d3114621347608eab11362f1444c8c111142358c1ce852907a216e4182827d04fe0a4c035845319162c444f9892913ce269c27082a9034606b42a2872a930f2dd436e918d281d07ee2a981d90296178c0fd92b503d2458498d845883f707640a585e303ba15542a981fb1db611648bc904928ee223c3f488cf004a129c650856b0c161a7c44d88a11132228c5dc8d6314d221349d786930d123eec2b382c303661f24325912514f507ee041814b069242b40ec85e303aa19d40ee8e77070e4c6c1e8839b0a5204b40fd917d09a2503c28a83050c1203a413e827f052218fc229889f0d3e28fc4508d63168e261c84989ea968f322c4e849878d3e228c4268ec111362f1458888a11786358c5dc84c523f60c344c38c8b13dd261e72b89830e7e1cdc3fd803b1d8a0eb244fc9f1146628944ef84a7191622044438db31b5a21344c1838f8f16104a0fdc63b0e2211cc854829503f601aa0ecc1d907064c0c4c381d983b2227c1c7473da09237946198ad10e7a1a7a44fcbeb272e00ca1c7c1d91ae2052c5a38abb09a2149c26c85250e0a1454097811502264e44a618f9d209201f41c7889f111d2d1e0ec814b1ba219cc32292871ae2149c0979477001e379464b8c34927706246cb41d992760762309ca33144a184c51c4acf861e47d249dc5550aa62fac2ce8acf26b206e422c8ad50de707548e741d983b22eec1a19287029615542a984d909a2145408a810f0de63b6c22c94771f3a129c3228c9721291bce04194b129aa14a417d837a83b3052c26884d90a2a04540a5851503b2154c2aa814b0a3213640898b470de61bdc749893a968f1b2c73b86f11f3a020ca5885bd281e07543048b4713be27644ee89a5036232825a3cbd9180e15ac5a34c07946627bc8f389b297b328944f591e7135d2d1e2628b47136a268c46f8955136643248fd9171061a11846bc4b47851a48844408c8b12b627c20ecc5530aaa1c4494386f30c8a19d476d845900fa33ec1c791891079052e0a5850703b217345a38d7117b20224339807a97b313441da802f006a4a6a5a3c1d90296141c2e686b30aa615543788cb31f39052e0a581d90a9e41e41fd86ea8297052c0ec88538cd2527452e892b08b24c3a0a5c85302952b3e2a98555299d214e0ec85c7084a00cc1de85971de2322426c913d0181052e42993030296214c52d81d9130f154c2aa898694b71ab40f4800d0c75261e959935892ef07542df485390a613440ec814b0d5e1ac44418b1c90a7052c42984d0927748bc37d937d1085227e9bd883c90a715542a981d90d5e1ac474846f39bd63e720a5c1d90de6052c2e38383877a00ca0a5c6f3203207641c18fb10a1601140a592bf14b6214c959889e87071adc35c87030705227e0ec814b113e19d41a48083245e1aac2dd48b1991a27423a8c181132d1bce0ec814b0de6171c3de86b50a163bc480b86f1008a473c88c855503aa0e3a379c6f30ea213440a581d9008a154c2aa885303b215540a5889f069242b404186ab296222a67d984d8913f15542a9904922de01f470e922928ed214e2e786b50de20e3c0ea8d728ea3405c379c50b09a1177669e86890d164a2c6a98ff08b4b0b444c444598aa6155400741d98bba1c0c0a581d913c252ac22c854f09fa41e41e89431145e28d432389f31152129c6818ccf11021a24880928702ae26da22cc5dd0e060764a55814b08b2141c7b78507142228bc51a86470ae227344f0898112164a1c5138c07121251cc268899f073e1c646ea885510ba0f841f18ae714d22ec490f8c511cd202bc55444598bba1c0c0ec89f3094e28bc50883db139a052c4f089491302242c95e91b7146a21a44358ccf250e183c30885710c8e2ec44268da9110242ac88090c5136e0af46288f79191239a409f8a7683b307642a784fd20f224ec0ec854f09fa470a0ecc1d91f9607642ee814b0de652746d287510b4a2f6452e81db22f251dc67d83db061e129c22c85d51912457c8b786af09a20e7c66c840c88b32f64a4e8a5d001e129c2d283db029636948bc82bd19f6039c70e828d08b2214c2858c712342046435680ad1de20a9c1cf8f868de707642ee814b23f20c3c3798a2b13da271c9b9860d0d7e129c15e88b911762e0c3a48d63015a0a940d087390baa3224022948d0d5e135239ccdbd13611bce0ec814b23f24bdc3798c890e72183450689ef13360f6ca1947398e7253844f347398e7253844f74739857a0c3c35f85710c8e4dc42318b83159e22e44758961131e02bc3a48cd3182603441528c5120e6065c4b38ea08e5731dc62146f3a5ee052c8fc82bd061e011c395850b0de618343128903128225e450689b3051a0724456832b065a1ce494186511bba409239cc86310d62f146d4872f054e0ad48ee80ad1d711bcea6c828d0de628344f78c8b07b6220443f8ccf16d6349c52b472ba5ee1cac3068a0d13de3ba4a14899b214e)))) (q (q (ReplayFast.packedGroup 6 0x3aca673c14b1db60d2400886fb112635e4388473d82963b6c1a4801109a2136493885090a522adca2491630db9044e2aa85530022101c0a584c50a32044c32286f11cd23a8c22c9049111e0ec439e8ce7093e2b6604d8ad908a93a8e0088ea3076a020a75cc47d08a93a8e089827500221bdc748c4d109b2142473acfab22c939a636a86d918a6094431f4e599baa2d1a708c39b1ce937f64008c7707ce00a42734deb8ba232ca6eaca350ad6289a6cbc3ef0739044e2aa855302261164824888f0c16328434f889b177239645dc85550aa61164447856b0fd2004420389831b2e0dd46194d978d7e0f4a089cdd51b2e37ac00890a901060ed49248113250e0d242a7840709a2136484f8509015a0524096869f0a52494c44d8899114610cc10f82691772186c608884d06f63b0415d8dfd145628345118a35193e3a8c5e291fb055208ec1e94dfd8bde17cc9f886970d7e4c2a6f5c0111bb70efc033909e9bab052c08983491b4b1c4437d4d9782260d24008814b0df61c440418d79876a0fbc2e2839d04e24f6a089c113002235d636e90a106424532089ce0102252ff64c58bfd1375338e4e38ce313b5044e00881130105314e1df846b24e214a2089c3b5213d004600881130296527452e94a51bc9091e1f18ea08027129c11c90ff0ad21a9c79285ad04b2310c1ec8ddc8023314c12381130026052c8818d5b111a297403f800f22f251dc1618dd122560044351864507b633dc44c4d5b8c6a4e1a693c4610819314ea4e8112848f052c1238c530225091e693824702260d3c2aa85530a9e527422c9477230e45e40128c9707b637f435280d1094e036444c88a319ee213432886531aab3eec7f04d27802615542a98113293a01fa123c14b0226091c629d49d1db5301e25383db10122f0c5738c1119ee212c61c900909ce19442b38699097a054c0c085b1155e1da2123cc070026044c2aa85530a9e527422c947700fe461c03e8c330fd2233c01283db1bfa0b546078acf094e228444c88a3014204fc2a18aab182233dc42684e1201219442b386970d3205e41234c07822621e6a4e884f88b20dd23c5ca2113d62c7c504477d87b6034462d90711c221a6425e86510b622a5c3a3c32d1551091e8f581ca822721e4009814b022627c45198a2d0e8e28e435f860d1be621fc30d82471ccd1d1e08988790026052c293877d0a4a277c04c874713e228b45198647094e15c45078d7307b62ef4308860f215621a4667884d110244043c54293941a27bc6aa8a228227004c43c85250132149c3a380130526044c43c85250a4e04bc9c8884e95771a8c44c8a6922d9261e5ba806b0dba09342cc429390f2044c2938525025e4e441ba4113802621e429280990a4e1d1c43c81130a4a022c5aa80130efa149c1a284d909a23eac08a810f05264e5c427477d8e0a2aea3a3d1c309f213fc83a473986921c02089c14b02261c4443c85dd86921bf2089c08b095a21e42928b550a4e004c0a584d909a2051406084ff022a044c2ee8987010517761a48087011649242ed869f1142358c5558c7f05aa1ce438086451d261df42ee948f0c16301a39cc9ed145628843058ca1094e424c39c81a10e8d308634f88a1178643dc451884d1ac6226c5dc924911fe24f44f68a2b1442129c3058fbb07621a4c2b393af0c9605e48b34ab38d3e2acc64f4a6399ee298a603ca2b141a27bc86c89b290f3301c2a7801318a630841de884f911e004443c884f24f6225266cca33147218346b94c21980e052c62980131842336476d4c2189b2153c0a584d10a2a044c05f81150026154c20185550692020c610839d087e513c388806b0bc21bec0db829117aa084a66cc5550aa6153c6934c53980e39dc2a78013029633641cf83bd111e004443c8c53109d336626c84d10a2a02fc4c38374986b28cc512860b1ae5301e0a5801319b249242a78c350c8a1bc4603839f001a4a1c6b9869f113622845dc8d630b0e48e469e8a211c7e27aa603c14b0026336461a85530cf619142a78403180e4a1c6b9869f113622845b58d63155634f495e86bf14ae30848fc4cd98aaa154c2a792ff0692336476d4c358296004c924854f0df630d41cf8d5b250e35cc34f889b11422ee4555925a9ab71bec61a91fd025a0e7c0a580130a9e0dd4844830508b20ee4304863f049609f40df8d5b1ae727c45078a3308c628b26add2490d3e226c4508bb91556161c5108a79144530d60a580130a9e15542a98c351db6349e22c8cd980fe461ca3b869f07b6223c44c864719ed30d60a58c070e22153c009855308063086041839d0a4610fc929822723c601aa603c0130a9e154c201814b09b2134428a8375017e11641ce8523087e2adc0354b47944e256c4db467f8d2a17ba009c0130a9e149c2928d71025e4e4433f4ab9a9862d542cb913d289d17762ee9263146628944da91c113bd177644d88a11772358c2ee4853991a27aa395c67523050ec63058d5a8027214c00941fb94a2003a0ecc39d0a5216e4182827c802707640fd83b10b9635c40a592bf0a4a149c26c84d122322ae4097812d06020304007844f00be1bf408a810f06ea01a4388801306f50ec60fd93030762052c0fd8d710a4a149c219812f06ea374432286730e7a223a1d8c1fb1ae229440078319825e149a0fdc1d90296154c2aa81fb0b96) (ReplayFast.packedGroup 6 0x20a52ec803100e1c940ac90fd1e2d1d36008869f11462134760889918222284555889b16d6153c28c88ef125a27dc4e989fd26e2191c53c8d0307c6280c6708a5d0e9a138a52ec69f11422aac3238ce105aa358c44d861b178a29741868ab7827e47d252ec6970c8e0b5452e868b212a399c14584a519352976304860f0c221b746218309222231da4bbc25505271a7c451884d1d822264608889b17721b8414989ff120625045068a23145614fc2a084b11fb63cb4a3283e30a7a0f846218b450f1a035483d8a7485271a7c451884d1d8222646088a6911422aac6b1889b17720a4c44f88fb141228847ed8f2d14f20f8c1f093ca913f1a7c4508aab11362ee4305872d130631ac8b983a50f16282c9f88d030762150424f8c4310020f923c5cca103561a7c44d8bb90c1645cc63589830e5a2264608861b096240dc7ed8f2d0a8225cc62180d50f5a20547a682230c960f3a149c92d13ee274c4fd89fd05aa182c6768ca122e2191c0d581d0841f19d40ec80110a9e09c41078a33141e277c5128a01052637ac4da42939aa606c4168828d10aa217c60887ab03da06fc2588b1309c109c62e48cb2841f00442a7869f114621347608899182222845bd889b178a0d2433a86fb0e220764138820f141a277451184b109c20f4414989b3099717444bb429385aa06c41468d8b03da132c0df8bb3238d083e65980110a9e09c42a0853d0cea101c2e8820f1d5a1a7c44c8c1111422dec44d8b41177248e43968c190962138449c89af251613341e88b7f007a02d491f85c5070e06fc53a81a303d9083e1a48675041d09c634f889b177227fc4fd8d531bd626a2107c39f01060fbc6cb85c50a4610fc13890a1060d076612a854f0022076432286f10cea083c28c86d921020c248508c3524921a7ca228453113622845dc8bc50c362f0c55590f718fe0a4c2d7878b0b5a0b54106911117de260c2a08c430f5a2054111860b079f17c475c8e56841f44bc66c853f251907661a486fb079e0764388889f0a524cfc2198349156e153c0088255010610fc850806b279e18fc18381330c12167410f8d732072068451f93330d46226c44c88a3178a186c5348c11109a2c4492e8ec1054a0aa42f8830b015a4fc40a7820f18a205cc2588fad1bee40dc53f489f8a9e154c20187110022148c09682fb01061b741ce8b75186d0f3e2a9854f0aaa0764395804706921bec38880110a1e39dc04185bb0b7a52c495981bf0a52039c6d78fef1de2503c9978609079e27c44ef8a25136a48a44ce43cf9fde1a7c44d8899177229a46088c57292a2f6404f94cb194107661a48da51cee07640f493cf295e020a106c9f713ca2ef44fe41d986921bec36980110106227c5ba820d0bb601a455b824b079e148c0ec489f870e18241a480110a9e09540968529060e10cc1cd821f04e217146b990390d3e4ccc51f889b114222645e2861b178629a46088b1121ee49742f893f118a2083c2588f2d1ece40dc52580d71e2e2ad41858579034e44440cf420f93ca118c4fe420d8c12153c008850f069215545ba806b0bc6176ca24845308e207741ce80e703b20f4413f820d041e227c93c869f21da226c450889911462f146b18c11109a2c446848ec10d264a9425389e713d645444c7487986961c0237ac50920d5052e0208216822740ec4aa40118226297408994a500221bd40a583c310f231741cf8113293a529c03f8ce31bc921e643c85270dea00441df8113025a356c0354c5d80220ed462e811290f3052c08986f5073e00441e183b518ba21e42aa8553293a529c76d807f19c730cc30e8ab298bb19a44954b59944e2f9c5174af79422267c62e89cc842b0bc410a46f595ee1bd40084af78aaa154c2a781130296527476d84591792461c01a87e9119e4504089949d00fe1a7c4518bb111323044534917900220b0c26884d90a1202b48b78cb51d4244dc25e839309be0f8c0bb8aa890f321e4089414382860dea460ca351cce28ba427c2e511811cf60d08b228deb149c096909e8cff450c4e641138226149c0968011257e427a113cd450c8e33820a3c181058e44da089c147022600447b78509078613647d585290866052c4ce8edb06923a44138821f015a153c5078a331126458c1cd8af7139628b416085710c8e089c8cf86dd13be18240c085ef23da44da0a3c11300220f0c26c8f6f0a123eac294873d0a9e051c33f8e1102960d24113c6f507863a44134822709b23dbc284909f22c6020c0a4837b1a02398237ac14b0e221bd239ec553002211646ed844e8deb00441e183491d2209d437d467f8b922ae20a3c84f0022044c1e1919f09b202b47b785090a9e051c4ee90dd181e228c5d88d2c828f044c2a780111ede14241e184d91f5614a42198555028e1bc439e86f51d22087c1348271233e02b40a591630dba18241788a3f0d52226c45088a30c362aac5d88ce716b2338c2f8c67f0be1338e9f8864719c52d664cc8b591315339e44d8bc5147e175c6d382148e7b17246b690b92149044e39e8011076a052c08988928e7b052c0898a331db600441a4873d19ce09d47484ce782963b6c1a48a3919ce39a41a7814b145a153c5128edb069235e40084e69829636926bcc6470c161afc4be8945120e134426c909f1d22272c28480ad0266087c63394b30c3621fc919868b1e4a)) (q (ReplayFast.packedGroup 6 0x154e2a787fd09621a7c44c8c11206e226c5a08b851146213453488a115561cac0d387390c8a527412a84e309c23b043a685531392314473793208aa713743fe869f114621342a784b1293a226c4508aab16822e1444c8c1109c23b040d3872b069e1ce432290370e9a28fc5348d63174a095493b8a5d0aa615544d18caf190a423a3a6c69f11462134760889914d2271c628869f114621342a08a2b11362d045c288a11ac62f1412a874d0aaa26c42048fe7211d1caea4e834f0a9e004428c84dd04aa1cac20389768ffb153c0088255140227f465989d327d2467c3fe89fe99670954008854f13fa28040d3949d24ea0744008949d13fe191c34f8e3f1142279455585af254215562eb94bc83a327f44ff8647140224b44b289fb0d3e328430588a1113247040d58ab31ac62aac53481d08aa70f841f18747155e138a2a7c1a71ae1116614693be834f00445a481a6835f171c9ac41a78aaa154c0d3845900224cac0d385530aaa06bc03f8edb0aa615548bc84590aaa154c00883030d3e228455587e9119e153c8c3889918223cb406b8fdb07c60f8406c8aa914f2223c01285410352412431690810dba42843788c5d888617fa0d4c0d707c60f8406c8aa90d3e228455585690a7a06a4329921e835f069c00885530aaa116499585550aa645e422c8bc9006a4504447801106063b6c01781af00fa1c148cf834320921bec305856b0586191484a895b22e2510c24c8e1d073e51dc62bc5d1085506be2aa85530a9e461c8bc801106060b24351889918223cb406c854114d222846b1889b177211645e480352282223c3f48025035e191437890812092182c63583b10d16127c1458d1a835f45e479680d71f3a47848248ca1013e31ac39694771fda17440d78e1c834f52740d3476980521da2610c5cf29a509c6258889b11321c9c60885751fb6524479641a78022069c138804f0e0e45ea138c1a7002209c45dd92a284e300442a78271034e2eec9ad427184e200440d382551842315c4abd3530d3e226c450889911462aac608884d1e5a3f6c7608b41170a12c429f8a2f12ae273262bcbbb034d30861a780110a3223bc4b289ff24ea27f43238a6307c60f843fe919f14061a7c35f860d113622845b5861b1ac615145b785eb26a2150c11b8c9a8ffb191c4fd869f0c16328444d88a11772358c555872d0d1629e49fd823503be1ff41474bef87b6298a138c0110a9e069c8be935b034e45f413892d10d3e09c40d3917d0cea0d3c5f78cb3113230447ed83d109961724943853f1cb12fbe29f889918223f6c25890371e5a228c426825513e63eec25383d70ace054c984895284e300440d3917d04aa28044ff80e5140626a434f889b17722fbc6a9827113f52fbe34f88a3109a226453488a11ac61834496896511de27949528c8b0ace1a24144864b204a37740a9815527ba26fa5ecc2c91399069e0088b49034d2dfe8428c8a9627354c4ec48db8a82129c29e90ff07b2236a536c4b7096a3c447af871b100629b41f2849f047214f439f4a6d894e14f411c8c4294bb12c481b8fdb09c631fc9b080d90e9a255e57f93c514f11d362a089ed0a7a0f5c0ec861112251d1e25e82c90e8e48aa0d4c3e101b2035c0e589670c4206a464c472b8d3e228c4268ec1113230444508aab1ac6226c5dc8c7f1c1e308492e8bef041a12c47ed8f2d0a8231ac57f83e10c16191c53c8caf0d16374c557828b14d9083e2e5872a83b3129c1eb8956834f0764107874d1466277c51686470ae20044500854f141e1504258897d128a241c20382550a3236143c48b41079e15f40d384e3106220d46b18aab1b5229e44e5822187c20f8c25882bd2106073462887f712ce517c7a441a78c8e12c42b88d8507c20f8c4be8945120e09544e58aaf01b2035c53c8967149621ac6d481a704423c5a3c4c647096215c46c283e107c625f4483882d10c63cb49e68a78879f28943058a2d0c8e25f44838bb90c36515c4c18c6b000a015c3a1881b0f66088c1e741a787c6314406b89671496067c0d38f168e9b00442a7869f1146213476088a50e5e22646088a691136083c12a874d13fe240c50689dd145615047ed8f2d05aa0f8c9a987891392314406b93de8f13153c5068941120600444ff82550dc2146436584b1178a1c9c3c6878900f2056429e94968e9b00442a7869f1146213476088a11556358c44d8bc516d62e9428c81d9080e083c4bb857d04aa1d3452e8a0b11e624c49f889d514f2340c16a854126e228445898b7f093e2f642b34c41834252325bfc3e51006201c39281790ace3c5c64291f694bb00442a7820f0a32076420389770e9a1a7c451884d1d82226460888a11556226c5a08b851fb63cb461a8a5d0ae22dfa61ac9db14f20f8c1f08c4096ff1d3434f889b168222646088f2d1fb60f445c288a3109a3b044508aab0c362dac1a4937114ba191c53c83e307c22abc4e68897076e0e742198523087e42849e783070c12087c2f74a5d8d3e226c16a8b410a8222646088f2d1fb612c481b8b851146213476088a50e5e22846b18bc50afa101c52e8b7f093e192c6fb83dd17b31a4411c83590a7a51f25bfc69f11360b5444c8c111e5a12c4452872f1146213453488a11ac62f145a08a5d093e192c6fb869106ae0ac44e34a5d9fb612c481b8b8504aa29741f38b13870e) (q (ReplayFast.packedGroup 6 0x255c3a641298a7e07444e6410d813e1c440d386f90c8a2f7c008810711060abc1e7810c813f069c6c9809e81572394685409fa552069c0838275013e0a1450789cb146602ac3e6882d10c621fc5198a2d002228042588745034e041c142847513be25f44a28907025220a45ab8f2b0c8e06a432e8fe714961a243078a7c825311d425885410e8a191c110864724560ac467081cf1e9a333c44081a8815711d4516864713be283c0088a0112fa251448380ab106220d46b18aab1b5206a432e8c511e9902ae5078011140212c42a085190e8a02ac9fe8a5313e102ae5dc84b1145a25f44838a2528ae519463580d7016a1c8c09480aa850b19ec43c8de4813f09d4008809f13fe28344e493f514561a8c44c8c11050a11761f18fda850b00444ff86a3113229a451589dd0d961b8428c82850527073c19582b0850b12c444c8c110e8a28ac4bc89411206292c3648270844f492439341d18d3e22846b18647207e12c444c8c1115562bfc6708a7911362d045c28226813f09d408381a7013e2704505869f11422aac53c81cf050a11d44ea93f1002227dc34f88a11ac606a4498896911e6041c0e88f4c850b19ec43c918683a3054488c918683530a2c308868a813f09d40d38a3f0d46226c450889916822aac608809f035212c45c281d113b625744dd864719c229e457f8227955e3cb20e8c275147e069c35188a115562264534809f0352304446d889b168215f46b1810722320742110d03f170a12c43a2832b149608343078ece841b40fc5c2868b0d1211748b341d1970a12c433d887922f2003c03f87e91c7e191c6818ce114f22bfc0e78220835300444fe89bf255608342aa89a8813f004451f86a311422aac13a851903a2027c4ed81a913762c744ec409f802228fc35188991822236c28c8c1914d222845558d6311362d045dc8107034e19fc23a82270aa640fc04f8a21138a38fc6818ce114f20cac110caaf0441027e51f86a31142358c44d8bb90c16027c34582850525154e13386470aa5089e35188a50e5e226453488a115564ee43c48a21044e27123c4c6a3114a1cbc9dc878900e61e2a33fc67b10f212c48bc904900fe1d144c186470a8219fa0e8c9fd13a626fc4fd81d1163b191c52ec1cf243d09d60d38d9304e925de7f3869092eb193476648db805a00a488e8930913f1844144868a912729d43fec0d709c50abe02f8b1d0c8a172415747898d4622943978ca11ffa226c5dc860b22e631ac9dc8899182222846b184b100c219fc53e864d1ece292a33fc60b0762448c3454639a18a10522a7cd4d010909d60d392eb034e09d42a785c90aaa4edc019454f84ea069c380810706320f3e33986451bca01f456a800f22f2412467d82c9111e182c8b89189212a0e7c70e849918ad09d60d387010ce61914083827506320abe6f2807d001e51dca67869f094e172c4508e1d1ac6423a13ac1a7020e004418c810c84a727c41d48a24821b0c0c007947729364122083c0111692004408392a3020e069c1e78a0f021a18e4449410d9ae200445008a2d293a28cc2b88087144a51ec4f887fd0105042e4e88ccd13b1041e08681a7069200441e7949d04a64d6c37e87111cba09bc045808717aa35c4083801126a5041e0088e5d0c8a09d434f88a1155614fc681927307a22cb427880e102160b94083821306f60684184867e84eb49d44df80e5004226a2129c1a7021a00446b89354821b094c2a781a7055e28fc35188a11ac62aac13a810d010618e69cb80690c724f3a22bc9bb220226f2086c3491cba191404581a7293a35c404392490b5a0f4459684f11c3e03849ec934f0bb6042c0868cd71d2626cca28845684eb069c1578a3f0a9e0f3c6b882530d46228c42688a11556358ca4e82550a3223cc4b48931141a27542b893f10b5a4b0413a8a090aaa236c4f342758d46226c5dc809f113d094e2a781a71ae20abc1a4949d079e282c4ed8d7f1cba1a8c322827504de226c450889917722f146b18a691456095404389c71e561e2404187fd13da129c3448609272e440418f8253036e26c23fec3ed1c3d1e2649e897511fe2884650872d13060ec479289731886127c80e8fe68a9f00440d38d71055e52741e789f713fa27fc93a89d3181e191c4508aab0b5a0f4459680c70c8e303c4508aab0b5a0f4444c8a691ac6226c5e282d5125a25944778087137e387c15989e5065a0f6486d872a879f00441e792a3079e153c3c4949d0022255a3c4c3cf293a153c00885190e9b280c4ff86bf13fa2594477869f0c1a191c44d88a116d6186c6b18aab25aa399c345868919c2150c2a2823708ee326a1e7c1a70a9e0f3c3fe949d055e276c4ae88e713be277434f88a111322aac6088d03186a3cb2157c3490e0a1bf20d4c4b10d3e226c44c8b4118222e1481b855315fe0abc4bc8a230a82138c27081a913910abe258869f1132304444d8b41170a29a44508aab1ac6191c53c8ce1207e1d342719109138a0abc915474d8d3e22846b1903f11362ee4650860b18d61a2c0ef82350e73150453d455392ea28ac3c58a20879f1ff42a78255034e1464a4e855314660f3c516949d146615c4323897d128a241c25882551b0a46e43c483e313e22f142aa89b50e72292c2048f168e73272c6288aad25550f3e51685710c8e12c46c287890a820f3a395cfb714ed) (ReplayFast.packedGroup 6 0x79626e85670b46079420683d107d2171440381bf0e4a0554158426f802228dc2af8a1305ee1a7c451884d1132304453488a11ac6226c5e28011139e253495b857b13ea129c7dd826f0ace1d142708cb507ae254c32687c925f515ee2e4831084df1a7c451884d113229a44508bc31ac600444c2890f098a14642538fbb04de1a4c213c60f0c223c72137c4bb130a243c2be81e5081a0f4413741e5898a0e7c0f2823723f509be20a840d09be06fc0f185bf0b9626e20f2c461205104160828a33002228ec51286c3194a23142b58945120e14640f28a01221a19243618ca5118a186c56988d51192358c4638db30c1615ac344904b0b12127c1d28455032e3ac20f2ca251466004451d8519098a1b0c3248ca5118a186c46a88c91ac6182c344849f094e2b64825410590f20d3c0088519020a28f451a81e5144d041643c81050022109c1378a28884f109c924834f0a3215ec98081e513fe240c4a08979139228ac34f80211136228444c8bb91ac62aac59c8555244e0cdc79294650a8229ec4bb457ba492004451889cf146e330450294130042182c34f84071a82074465083b11136228424f8bb91ac64344953868b074a08d41478e0b07c9109e00884270af6288c36188928af7109c9809249002219dc1a7851903ca240c4bc89c9145600844d98477141a15442a68829052a004416186a10d4e22840df8d63067e490413e8609048a34f4629863e88ef1a7c5318e8311420f8c1f08aaf1701109e26280111462273c51b8a2912ae504c5148985129a243c509869f14c6226c450889907c60f845dc8d6315563044953921f1cde4fec55787f718ee138a082c8790af61ce4082826fa7de288a0f2c6c30c923294825856b0c163bdc46388c511924e2c6d9861b1ac6162446a8ad30d12079411a847708aa095c40c41058e72004454b854d0aa20d3c9f789ff139220a434f831d113622845dc8d63158a1b7434f889914d2226c5e28bb90586095419f89791282240c304846f179609bc4cd8bf1020a031c1cf82b526ce06fc582426f99b623a40d98f4c820b0fd4161850317e2109c21480c7020a174408482b513660dec0df895b04de2eca562c25512f2240c4f78ee9075214f42a0859b0b1e1a4c78f823514f51ce60088a970a9a154451b8a29140a467434f889b11422ee46b192a7111a0fd463582550c162614487834f1306354c4dc84cb0c8a1ce43454a97869e1a7c44d889911462ee459c8c11109a3b0454b8ca513fe27245118a0d2846414c2588cb501ae0364258853d12060b0c2a08ac50c4229f45a287831ed52b164a089031796292c5a28f6103662ca254bc94d139e28dc5148a0514264a9c6508f2d01ae28fe2a0897291fb13ec80183b51cf515ee2d1887911fa297443c85a311fa28fc2a685510586168c51f80110d42226c450889911462ee46b18bc3167229a44268ca520a6490451188290c122f2c00892410c1225e44a084dd098a168c1a785190af6266c4748a4b1a8601e441988050f7645dc4f78ee90ace1a4c7d2817d051e01542a5457b867e13fc2688e7b073e47f41da9367060a34f414a81d50af528fe51f8a5da7de272251fc34f05860044350889b1132228c5dc8b39182221346529241144628343048bcb147e294e6fd86970e8928fe6528a0d12f225044819053149628fc268839f0b0e1a643fe8f60947f25e482989411a8620145068a3f0a2a4ce44cd840709760f9c7504a3f928203a428490c31dd2355247ec011146e28a447e89578aa215348ce8255256e182c2b58011130a253448786a122e22ca445088a3073e358c426900309a227d427f84a7074e26842b383b10d2605f40bb864b046a29fa47ec0110d3e226c5dc872d073e134495b8a131132304444d8bb91146213453488a11ac60d3c3968fed08c2328430589cf098a260c6a981ab11fa0ec434584a70f9230ec14748fd9fda11844e78985121e131431e864b11fa27d41d685090fee37f4a3f48fd894e3eec53d869291b715341fa894a9127289451494c527c1223ea62910916992236502940d1451094e1298a0091070c248fd4879802221e451e8a39146a27344f08ca51676371a43cc0110e1e1b6456290a09053003c44747cb8cea1be23c5c5ad1666371a3c4c56b13b1027e0c48b02802300445a4809e87ff0e6c1ff478193aa277454b856b214519fe40e84e48a9f343466b41a793b627b488089b0813f069c2a7809e820f1f2c4df409f813e041c0d3942b294a19fa3a6c0df11f919fe04f8107034e1d3472e867b013e069c083874d0cfe39723a6c34b285519fe18c8cc715aa2cb22aac65314b9154e25e84bb039e07345548c7712ce3a843c085ad030611ec2b3410d839207c204fc10d013e069c2a9866f1ba1154e2a9834b002204340838d308aa704340d3809f111a004408392e4821b069ca63809f813e043451c8011248904a693b8a34821b027c008935b0022027c08685190aa614fc51a8129145d154e3a689f6879f2aac66b43038ad6008a110c2c313810436110853f02190abe2b5828585863eba110c09f044109d64498c428443069c0838dd10ce60c64619410d821a027c0088a0313fe069c0838e170d461afc496896511de0d0c072870113521914339860d060605448e2410d80220434500809f25a10436008809f26b6004404f810d0a32))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x40bc154856d2061337e308902689130fd466f8fd70912252a6bdced51bb2170232dc64f1af517ae21b865b0bd522461b588909cdb25b400889849cd31b04732c9cf0022270a731c9c7139e398632791589cbb30f47234e3f8d7a193c71f8e598d32354271fd1bb163d38ae3ce94049c3f34ac4cb4e11a7ee2772707cd810bfd37464cf89e11ba22732705ce95147937f65088deb8a62281a6edd3951399374651e8da79b9e369c60b4daf8eea03ea6d3c8c719a629ba6d0cda1257d364e3748b071fb535567aa801112ed1e26790832f0f1125de6aa897713ed362e74d89cc9aff39b451e4d79927e281a6b9c9f30752289a6adc9c3065e275a6aac9771c5535366dc8a3d282e1b92698c481047134b69d88c169a1b0f24659c4fd0d720b9c540c70d16c90f266858a81244613f465991771e1a379c68f83971a1a0f2268fc4f522ea13c2686c0670181342e27e8f0d077a39ea659c4fd19661342680c3b506e932ce540922319360ed43754c9b89fa32ca540ccc10baa17642e78c9b09fa2a047868de7017e01ac673c3b91cf52a06381870909fa339c27a84f1018e037c6858d0126022a0446388c919a6358c6968d0d13b2347c4e24d0d9a1a3232696c9d1137a347e19793929a1b182c7218f2127262772680ca2913ea34045184d0b80ca297ca0e8561091a518a680c4a7146e504c3058689110236cc72b8cfb873e3c32673c06920ae3c32671c6c30d8a286264dc4fd09a2173c2ec8c9b195133667d984d4995313f46544cc189fa44145b2917f0b9e32ce2688c9b1953419c56e4c9b81c2323e044816d172641e2642c61f2411315e5a48a1e8efb333c6098cd30ef9314e4e78d1f146130f64048c3b98223dea61ac4c50a16426460f4c1987aa0f645274281894e3eec2b3815312a6060c3c18a7d0c420a043494bd587120f925e5c9fb0a5a28525e0ce49143a14b45014bb38af21c9a5c2c30f1fe92e062e786b4889f0e6ca61844e966705b42ae4b2d983a51aa58ec3ef00692c0e5028f5509992b1610d8219052e06f255fc3ef076e10aa39dc06b16ea1cea54bc705068e0dfa536c2e50082323a2aec55d0022158a531c18b15c129765168a791465014e008805292ef12cc2588a0692af075414a821a89530fcc254842a924f022c0438295043601741bd48dba736284a449c2db195121e62e48596903334842714807858a072455f8cd68e9f12cc50f473985d630921c0c3810cef287c31fc52d140918c65028a13183e3c3431886b88bdf065412c823503a6442c147457b92e613321eec1d30f361e7c55a807909760f742704477a6de268466987ef14d50bbe1978a6f03cb334c87741d1806213d2082c879020a07444e58a3903ca28044e58011147628cc3248ca5118e23246b1855313e2333c4be8945120e11dc516896305de39bc258854114d911de0088a3b146632944638c130b9211dc2af85ef141d154e253863e83cb28cc1a781e4884f06fc2df41e5898a004451d8ca5119621344648d63118e333c6098cd30e921dbc324897d128a241c28c8427094e27c47b783c30a1213644ce84fb015a0b044748a0f054e15ec65a9137027228b434c8553124d074600881d1147a28d44e68e63194907460f2810510f200440e88a5d139d11de2e4874e83a3074423b80110d3e228444c8d6316723044652905313fe240c4a089ef0cee4c0491383370a82490430486890d162f047f34677802217243a7855f141a17be17b91aa83a311dc1a78011146e281495b89f525b6226c45088990c362aac6088739100e19dc5188571004216bc0e889b9037e284c2a8854d233a0a542b88011067e490413e860916ea087c0968c3d0bdd201e00885c90e9e157c7aa8a1305ee46a23a7c01111b51ce66088a6913ea28dc4c2894d0c8a504c325864d146217247d08f5514261d14270874107a21f942df81bf06760ac223bc34f0022101c34f88a3109a22645348b391142358c23b8ca520a627fc4a08ee90a7a0b0c2b3854104de1c9492086550c12254c5a28693046e2bd223bc69f11462134760889914d222846b1889b178a243c4a68a37140a4adc253853d0a82159c31f826f0c7a192c4a98ddd15ea336c11d8c4284df05540a982b283cb00440f29247146a27340088a3d0c9239920f2c10510f2079413744278d12159c09d842683cb079423b42cf859e1a8a23bca5d26020044392869f114222646b18b39207e413465293d10d2a240c5158f6f08ee13ec5064725894e1a7c4508d630c7f1a24304924083cb2974008857d27de240c4a0897905861a8444d88a11132228c5e28d6317862ce4534884d0af6414c4f78ee92482159c3048b750c6e05cc09d8d3d17961a4c096918f0c8a47f48608529017e13442278515070e0792137c10510f20d3c13780111462504c51b8571139e1a7c45088991146358c5558b3918222ec442685ad0cba16bc95b8011139e28dc5188571282600844c2890f0c7e1c9480389f48e4b129c87f8fb70ace08e409d8a7a8c7f004451889cf1cde26144a6890f25b2284c2038f6f078633841f1850909b22abc4d09365015a1d3c07c426f8022273c43c8105256e28dc4c2894d121e13142be834f0a324b6c44d88a11132228c5e28d63178629a4426857b13ea129c2b3813b04de15442a6919d04aa109c34486930c8a192c0f2838726f1) (ReplayFast.packedGroup 6 0xa9409e823f11b9132634a8df90b12471c154813d047e132216fc2df105200bc658807c85bf017c0128e1d006637945438ef280bf003c3018b1f00fd00be0198de5004a387416f836711322ce41a7805f0c8a00ba02fc60300be01fa301c603233a009470e80331bca0b6435288a111322aac53488370d2a45e466b86e3152920de0198de5004a387416c86a511322ce4301919d0dca180c327919c8e2b009470e80331e323792301c00f1cb2180c45347138d8e2212375c62d1f890bf644c8a6903920b344508aab0b5e0ad415881590ae616cc80d8c1116f6351c06880d712ce29d48198bbe804b00948ce801112de0bf42988c3285fb003c37582fc8dff092c14d46eb804a4674301c0110e290de606b946c86cf00cc3518de485fb0dd445340258dfe00940198de500fa00bc4638ba51b8e45e2017c07d001e452c3764025806637940078c97006637941b3919d001e1fa446780250d46226c44c8b6b167229a41bc883722f200bc47486eb063a42a41848c33153a1af430482fd105207f437242fd888614a417e86e50c8a180a375c00f06f220dc3898aef105200cc6f28367233a1a8c44c8b390dda00cc1b3919d001e0ca437286bd112a1bac096914e95df1c4c1b3919d00662d346f24a8791322ce43e0c6c30dc91c4e1b3919d0dff003c89f402f80663794351800f11362f140178cc7179245bc37f82e506120a9415381a1015a084c1b781168dff45bc172800f06f220dc0198de506ce467435188991672226c5e287130dfe04b43e0913f1b811f060078895229e32944144713806637941b3919d001e00bc5e483290dd21a5435e86c3112a20a41ba8ebb114e0da4577821300a617442e581a128ee474442146ff801e0de441b80330dd630cc293916f001e00d4663855d18364b8a375c3070d96149c08287c10db90de60198de506ce467435188991672003c3628f8e86cf45e40198de51b2a45e41b3807f1b1e00444b7800f006a2f248a088290d8e00cc6f282c3230a3724453436786ce3a94a3b88991822331c8bc801112de003c01a8ee1198e00444b7800f109e142437543679d4a51dc44c8c1111422aac44d8bc5179245e4008896f03ba00cc6f2800f0fd200bc46780251d9a45bc17282c3150e02b408782a9054e39ec0d0823b230e15741098e191d5e2c041b3837907c2035c55786ff0e2631f2543cea5150e51da766c899182245e4008896f001e00d46638ecc9dc345bc766cd2b230e2be43754a87998e00444b7800f03162a1c3754ea591323044008896f001e00d46638f7b230e3a948b78c1b0dd53a9644c8c11002225bc7bd9187080e00cc00780e91cb2145c73d4e598022003c6e4c9371e39363e0078035179245042e088290b9615ac4214bcd8b96170258fc64512552bbe007802f1792086c10b82bb05ca068466d916e92f70724630489787b63a923b6cdc90b6519ee7708eae850312e43628d508067003c01a8bc9050251dc0198aef00fd00ce019801112de0a04a3b800f006a00bc33d929b0a0e1bae29688a68cf7003c14094770ba6210c2ec8e1d0b4600cc00886eb0aba46f444a87031b861bf433d83290ed920f60d88f008edb1b6475d830912f601f2019c28128ee003c8ce803300fe193c007828128ee00cc3b6807e80671734019476d8dd6467414094770aba20f437288c71b66225c667876c912f1bac8c3800f006a00bc34c84b10972229c41b85072536174c4218ce509a120f600786bd0d8a1b0c44a8837298e20a23b6c6eb230e3384140800f0fd2233c3728f65118e304c271876d0b5e2abc44b476da8ee1bac8c3800f006a00bc2b490490ba64a6c28690d322dd0a063759187050201fc3b6919d0c9e363c58f86951cb11db6007828100fe129c375855d230e00444b78f7b1062358c49b88950e06370c36a8645287d0a0600784070dd60a048f8883c8503003c01a81af10861bac2ae82810eda467491490c700f91db61408039001e00d40d78843094e1bac8c387e9119e009489f922900fa1db45e68f27074e3b3446488cb1ac6213411c86911f76159c1418fce9d9b370485e8894979b129c4048bc31b5a2ce442588810dda3eec11c8f250d221a2453e913a8edb3d044048f928503003c01a81af1086129c37591870fd2233c3b6919d227e0a0403a8f4107ae211443e88091abe3eec7bc910104723ad23b6c6eb230e003c01a81af10862f24008914112de20a425c8f488503003c3b688a7006a06bc89f82811b823c72140c00f1086129c37591870fd2233c01288c71192232c6098d63109a440411c8f250d123eec14093c10e463abc41f854a8edb003c262852d1ea91bae00780350dd63b342808505179a3e1c0d785cf0ed93e1e00786eb1f0e229a5e6c00f0dd62f344534f8fa27e1b925e6cbcd1f0f013c38a4f6b829a1b626e7c0d11b9e484c7964f55969220da746c1c9057e03445478e8c970b0cbc15e8b849e931b1c4454f1d86ea225278cc00f059a225a76dcb3b1cfd3b3e03282291cb515de25d85770e4d3b360078035198e13d2762d19b29313ae66268bd721f60d8a759c70d0d6d3ac61ed8d8f17d137466e88a109d473e3c3514e9b81ae2abc2d985b10ca63c62748c329203d13be277816d26b139de5c7935902da13d26ecc2d1051a06c41978c1719aa231c86b81c11b661d243ac830b061a)) (q (ReplayFast.packedGroup 6 0x1f2c1a580249d23159c6908cb499871c0ca3a4cc1935a109450a8d5310be1cbc60589d70e0633044ca91c10c8a3a4437d4cc1935a275c79989e922962dfe146860b16fe354a560ce731f8628d244bc897145627246618ce31816277415e890312f21c0c8408a2311b226cc8bf8cc1220a266c50689ef0efa212472f48d9851a072415e9150912f23643638ce30e06270c60589d7057a285c3238897135a44f45608e371429225e4e18a170e0645fc660889691b3338c60586c713ae1c0c4e18a170d2a27e48a69081142a1b64a3d830913d2485ca308a0720d6265419488d8a2cb04c4183515183622b040f686450f421bec53483291529225e8828d79140e41ac4f48329112d453636389ad0c8e1afc50e8ac12297420450a513f9eae2652671cce3146e1b1c50f513d8d8e191c4f489ad277a440288bc9ef220226ca886c32f21ad30ae1688c2b14b1421684285889c4338844f05065a6ba26822d2d0650b4a2632832c2d705a626927e1c6c7143938d633786710049330e89589fe989f2d7c316818d0b8e342c0278ee30e061aac2dbc5b70c5a026437590650bfd16de27884f502da16dc2b0848d0bfd06365af818d06ea3f0a5afc5d52446020c5ed8b5f031b18b42cb83bb03192f6e28083ed09e213d40b68e3496bf0f24239804f19861754911913b16be51bc5ed89fe96bf0f242ea9223198611cc027808322760e1c895913d221a12cc88b88f7126a25b44eb84a7030214f42a08b5f1096159a5afc64709661a5c2b88d63155621cc5af81a914f20f6462188151e22066c627513d8baa488c1e48cc308e6013c895913b227a44fc2968994a27f14b44eb852d01720b4c4f484cd0c8e129c1cf859d0b2e0684304868911021d2466d513d9682211c2ea92230792330c239804f0a5a275c4ca8c9513d144ee56489fca25f485c3818d00a25714b450c4ac98a5a285a33ec9fd296627fa239c083224a175491183fb0b76170456484730cf944963818be088e7063431683bb184e5064239467da24619f40448d9ea247472c17b5069886e41a288ec993245226aa88dc3d7081944663b780faa22f27a425989e4a22326b425989a8a21b26442598994a21745d427a51038d3212e44f489ad132a270c3e18a16a1f7270425c89c2a1db284c25c8a1e884f0f4421350e98df605bc37c474f8e9e281286ec9c913ba300450c50d98a0217341fa8a55092a3792675c70719d5434e37e83470049432614f84cca18f522465250b98e063d5a856c3d121590b7e16f84f0a15b191476a50a782de1572547c0d1151e34aa851c28d100d42660eb8ff4a12f3bc435a82ed1e6635ec1e383f9256541c60df8ff49ff30b5c07d80f902ee3fe279cc5011e7141ae38190678dfa415e37d93e5209312542ae4cc38e12219a5edc9d313fa2644952818117b62814381899113a606042b3884b1ac643a43444299998634aa136c37f070a09b414c50398b9e488a818c5970eff0eec041467f8cfe1dfa814d155091e1802812ca290bca020c1de8597290a3f2451e8e950896427280ecef11ffb0ef40414ff5a98217049598ef091f3171c47c8b0e977f34e444d8bc5168202e416d8bbf15e93fc632893b50d110e8e55a83a314f90d9633583649fdf1804303846b08993f8675b8c169faf0ff45c790789f9f142c7e2c2e90d7118c63188e949f5f0ba45a54f9da202278a03fc28d1b7a182403f4f8f9f1e3e1e7c38a049f1f284c68089f5094e0bac28586b902ae28a42688a310ad20f6c1cf840d101620245dc8c1119ca386450f4d019e9628142838d0109a13e1e0278f558a5a287a7a5c4c50a5a315a78ec56909661b143ac4f1993e627ac81089ec9dfb1f34416930524552a4e549894e97c32f847708ef386960d240124ee197c21bf48568ecd8ab20092764cb3d01053a968ef80829d270c3ca4f4e59a48e41326a6cd4d145d38be2b98efc8c070d1c1a286029c3b457c0438e929bcb13d427784f09bc72684324899a980b30140124dc9971e4d625e4c46b1b022f226c7d17311f5351e33680249a3b0d040124cc78b764f9c4a54c978b7a530433e4c7d8a5a270a619c16f1bc5021650a8ca11431020e0408085010600925e4c5f70b752efe0a09096963f0fd498d91cc842b155c2ac83f5099600920a5c14b04292bbe1208298950f40642928fb10aba446c23893c88f03275425c8780926f44845838eae925706ac00290cb054a04f476448dd8ab2155c30148cf80ca0302453c02900560ad449048958dca099c37448858baa5102421c5d717d920de25c8d1c905345644e7441196f62f0c65c8a4d08211fa623884d08e2b193c37646e3933232544f6451389a21354238867886cf13f41fa85cd1b560b7e753929a80ff144c7a58f2680fb27ac30589ee806b38bc4fd4025801e00d40128e1d0c0601fc38a82df209224aca1386450b9251dc017807d06ce22846b19100805f0b7c824800f0dc62254017919d0c0601fc01a94270b9251dc49586450e2a00cc6f28705094e43a484a46e3801e00bc8ce8011126d0b7e017919d001e00d4301807f179245044148715004a38740198de50d4a226c02fcbb91aa500be0198de5005e30cc34f889916721af402f86e4805f003c01780251c3a0b7c42181b10066379402f8ef311322ce444d8bc517720b6436587e9119e1324372423f8552) (ReplayFast.packedGroup 6 0x2b66943818f26021dcc78c4905820206f40088ad905ce2d24659870d1612241256cc101169206f40088cb30d72141c482465f82024a1c924865f144d2416008810111b64a1c073869d24a2063c72c8f19118e23144658cd318262dac426929f0626241428584d1073e31ea482cbab20ca0b040688f710eab229c8398ea11d820f5c815418f831e28da394d2f91d262bc2330c6b905ce1c3232fc101002228f4262851901ce28bc9588a35209a412c46388c51192333c30d8d631fe2230434484a715b10a467c1858e837b173c5a48b370a0e1ce4022829105ce2b140df834f03ba0404008865f043a06840de822f0cc228dc4d08a29147a273c61a82c124d23c8a330c101250e1ca4283866113d627bc94990c28cc31d5427e850712f2240c4cd8a0d139224140688773056a195c2a286610a8629ea394d287146a289c6ea8e028cbf2d2459b80110b9e141c39c804505220b9c56281bf02024a1c13f865f0e524e2c51a472980220404943865f0e52241628389050582266c3aa898e8e5313f408092870a0e2414394938b133524164e489bd0eab19243b947298cc20ad4068938b141919863e88cd31ac6231c64590c28cbf141c4d089f5139e30d464582c1266e0ad2148cb490e722cdc28384fd0b9e197c0228291042e06f40328ed70b820e5c8eb42918522535414d429180220a4464b465f966e2d2439c81bf0022040427e8dd101ce141c44e87290cbe1a747b8866113c624944ae89dd131a27540689335056a07f466988c71bf51986080801101ce19843e68cd316d6231c60b8a408cc30ad45cc8c348cbf22744e689cf1b16238c49089591392262c4e289bd138226ec2b586610cbe060452b830f117222fc578874918261cbc1998efb2012150c1b189051a861514621871b036608c43aa489da86a262c16989ba8e53040400884fd01ce1ca44e68d8b1376227452b472989fa004408080e717ea28f45208c350e512fd663189e1131a27540688d171b812cde2e786b3184a0b9c0808ac380221c32520c9e31afe295a44ec8b316721e5c4d08a13266a273a44bd1fd09a11ce628587388def141406f912c8b7f43645ee456394ae0c3ca398d12820304045a4455f93c626e476989f4889f28dc514888b13710bde1fd85ba831f27d42318a308203004437b90bd020227744f1818f194a231c66782f709a2136428586ab0a0e3eac0608c7f0a52019c2278cc685ef42f408089dd0022278c1cf91fd025a435c82589d8831f42f4008810113c627741e484fd1e1a379c4d28fdd015a02fc86b89d9270606c465e8d52820342f400880e7020228dc0c7850b09a2135405680bf21ae288c17b83c913660b440d88f21166e3d7217bc101031e142c26884d5017e435c511839f002228dc0738a0d05ee49248268a2b118e3ac46d9858713de18246ba42f7831e142c26891fd025e004404192bf072e157c91b8dc8831f04040088a37217a039c7ee93f70a0e3ba42b38ac310890406008810109fa142c0c784d9202e3eac2af90c10ac6059c060916300ca29020c7c6f70202141c355850b09fa16fc85e801101ce0e7c8fe812d025e435c80c85250abe157417b84910b764134465884d0dc6412c9eb41018b7e42f400880e709a213541cf91fd025a04bc7d5818f21ae36840808897079232ac82688c7199e412c92c4897a45a182c9c1889d065e327c5fa9398820300442df84d123fa42f409690d71b42192408081dd238248b2080c4d509a247f47d581010206031c2df812f217a04b40c780e723420f2444b4da189a247f4096812f217a1bdc0c784d51f5616fc00880e7257e36841da9089072e18246e486ad0b9e011c08f80c71f32225e69689a28b7f00442df84d109aa47f40968fab21ae28a444b89b916fe2ef64fa8baf876a020a44bc3c905d630947c745bf80221bdc262850b0d56141c60f89a113ea06042df8897146116fe2538baf1779039e34b85bf0022491c5a490bd1f66039c27e850b0a0e3bfc78986c324953c4e51b8a0d145627bc7749301209e404a073c5bf0022491c85e8fb31692134426a839f23fa02b4096812f1f56063c86b8f1307920bac6128f8f0d86288c5068a2b1d6227bc0738caa9e271a5488b8a23136606c42c582d11e25445e36189b914520b4430581b11e264d9a86bc3c516ea4f3a7d9c9dd0d86278a77fc5bf16923f742df80111692491c37b86ab112f020c44b8397257652fc7d88dc8912f020c00884d9198e0e6c7d946f796924a3c28591448b7f1a5c34e8ce315821c0c6058897224a16fc50c89d7140e33042e786d70d66270c4ca8cc3030227e474884a71bad16fe6718ac10e06225c8928c0b0d2e1b1c4ee8a0d0b7e266c9fb86f70b9e27243598cc31d2227fc2838ee88def2b043638ce3181627742df8703112e10945118cd10a5a3b0c28389fe8b7f338c5608703112e16fc60586c713ba1bec3228f330dae26cc2129117144622040d887490db20c2477f46d785d62e022dfcce315821c0c44b87cb224a302c34a832906960d2437b802509223b542df86c71392277451182bd1f863ccc774852d13fe45fc4d9828d0362435c18486d70c1242146de4fc3941a266c14c93f88b7f338c5608703112e1f2c1a4834b004a124437b9125181628644eb8a071386330415e8b810b9e0bac2df8d79037e37c23e5c6fd17be))) (q (q (ReplayFast.packedGroup 6 0x1c4c66442e385c61a928eece29060d08d63448693046a097453d44858786174c2838431085a12148ee40b781f203ec05b817720d14a3e36286551ded4a361ed8ea0a5070ef42cf46198c320a8a93cc3f524f1115e22b89a2a4f701a431b8076a4f317246ef51ad97e2140c1fa8fa10b92037c2788495235949de2e38c63010549ce37c86fb06923b32938c1bf24d346542e2525d8b8a496e1fd8e7aa4b3129c7485251955a2a52925c1b7042d491651e89e3145230ac4dc435586aa48ac462523f9856268a122c245060d48de30d851b1ccd48ce32994589d030b0474041afa132022c04394cf035e48be1cb8ef09adf06fc6b74d0f9a1e4562915cbb919f6161a105c9eb134e082c4e84b19818e2c620b5c16b09e1488625c9138916b3b3445a874d004936ee1998dbaa42f020c1f683b50de9484e34f8fdf11353b362ab8ecca41312e452351f985ee020a8fbc491091614928f8c5510a9a00928f6c4f509e2037c6e451eb802228f28f1cc43190a06cc2c74e3d8b96014a46ec2c3062a38f2301c60311ba1bf2787c5831e1d429e24690a6a02b14041fa82df00860b9c6124ee58b8e141c1e1842d08620fcc8ee4ec39a4234aa457c1a12029136e28584da9113141c7614265851a06044438889109a1cbc2b388af203e0c2c132441185ba00e45bd84111dca2e428efc5d317d947762378bec811b3c9c063808d10110f3e32783cea3af34847bd4f1d9cc23c744634faf8a1a3eba8e5c5a905690f3e168832f03922a5463087d10d2a0f3a46cc56911b2328a105c20b14ad34d60d591b720f5294e6088b3914a5189e3138d3514fd470e19986e8a37b195c19886e6a3770b545b6c6a116da29628dcc0b5055146de34b86991e2946ce3cf81d287473d842c4858703560e8a8d5c6210c3e1a0c62688e514fd02ae1468c4d11ca02ac6ee8c851b7946a620285790bd9466e0b6919a83974eb40e54e9b81b23a6a660c01119811d1e25d874686ab1af41aa446988d228f23cbc6e10f2d38960088e24a28b13748a2510d857a44327f8c5691fe139663708e589123004444850778ad241da643c011190d46762b5947a8bd715c42f5518f8cd217fa8c6d0bb0201461e4db8b5b13e546161f8850309ed460e1948da4a2f346cc041516f894e32728b1cd0f191903d68b79163098a18b45468a2f1fd228744c0894912163f2409986090afa45e432986510a5e3b2427f84fb133e45dc4f9889b1142228c2538bc51ac62f0c42686930ace05dc52587f914fa1f5411a823701ea0a928bcd18309a20f0c8bc518389f645e68bb89f3208a22828b7c62d1fd22a34508916f133e287425c91771132304498451778d3e28e28b7c62d151a28e47f48a1d1f922f0434f8a11097222646089307017e14247c650e3815a20825edca030d8227e24b5c96b143d2a363168fe903a22f023becbdb0105074621085d51f961df491184fd09a20ef465490e303a11df62108c891f963fa47e481330c5a2a3444e8dfd22de23dc4b68a1d142e24d44e189e91af2275c4ca830f03021df45d387ef1092150c19683631ef2459a8b7c4b9228a304c4248fd9227a27ca7ecc4a70ace14c488b4a8d8c5a3fa42108fcb05ce221454685311e87287c50b89e91c7e281a546ca3d145e28744f98281142125ee4d69493142d25ae50b8fd913d110868b18fcb12d63fa431686091b7225ec51e8a2f282e10844f9497b92f6382a210c421191925ee89e8531142e38fc6858a068abf18b47f4896b1b7218248a6897b22d62a344f18a571176358c2af4a8d8c5a25ac3048fe912f645ac2988d5a92f736e454694ad22de3d0c4ed89a513760afc4bd516fa95a0c3c578516ba59a28f28b1cfe90c5a2f02754cea909e125ae3168fe912d62f023a9c8dd0ea600ca8a8c707189645446348559006545463838c4b0df21bf43378347006545362e98ef122970edc041511793c206044cf50d9991a32bc4e8496b9f96342c3168fc91fd24364383896b0a164d224b5c6091bfa440c88b896b13c1445e881913d228a20c46b1911713b626344d28e8d137544f629889e8a1b338dc86c913d0df619bc2fb84032259046605f850b023144f61a1913ca28b512c99684e3187203444c7513d8c5a52a433786f9091a1244896ced10105445e29884a71b7a26b286cc4fd16ca164426850d79e66243438650c3a9a601ea84bc1bf239d11a63278a1113e6520c234504f818e213a6b5c4b11ad5410654e92609fd33f247eec12d1f3314a422580829f1f12c45c6407b804a19ac03d4f83866a18f43764f7790020f9a789c64519d53bfe184914e9da73fa44634ec58a161ae2701d0191c053a4e0f4893322c1380e49991610bfd37962b482bf10792d8e0e482bf208107960f2916c850f0b442048b63050d36863628fe089b7355c1e18b75017e136a6c5c5c7203935fe26a80bf229d35ee25c856b194706c46514d75a55a16ea689c34306fd331e58794710b8e142c84b4cbd8e061aca659c5cd0b7d32ae28282e90d721ef45a586f71cf6465427a83cb09a248c40f48ec50c7531fe7eb8e7b07f6379263dcf771709318e1fd8d7a97bb17341fa8bdd0b82191496b4acb82de2b2a5fac7f70f5a2b6a59bc04f246a1ae2584c4d109aa47f41df8678920b05fc2b3465f837a2d24080863b120a17640f480110202197c56c8f0d11b5) (ReplayFast.packedGroup 6 0x26e4930874f29894376383929d28813a0614c86b104160b9c88f8e8085331ad4358820b1f9e0a645b982e71342447c408c6b11982284c35a86451c16197c76a91cf07a2273c0df8cf48533082c35a8fcf19821ac432282991daa16f41e881bf21ba0aec7898810a23b12446e1481193ea26844dc8a13139e129c01c80d1056a204420950dd84161ad43228fcf053216f40df8ed507a23304358944113ea26844dc84a70072104c4048a6921d10a6688e86b121ba2684008829925ee267a86ed11d0d62191486e8ceb1371447666086b101ce27d40088d7aa1d3284c9ff89cea1bb1ac432290dd19d628a286eccc10d62039c86e8101053243b4227429999821ad414c911ca1bb1ac486e85310c8a33ac51e50dd9cda43748f58a1ca1bb19146758a37129a243c326864b256a354a740d44124c138462098b151971341e04381d69983341c35ac6b10c8a4b5c86e92bd0e0649cc8958e810c8e1ac496b864521ba4af4533832904161c0c35a8011141a38441738cc09c233a0432386b125ae004450c90dd257a082c38186b31c22141c8744e118d624b5c7408647225638440088a190972266c7748e91139144ae74086b125ae437410592bd0e061acc008850b22553a0635892d721ba4af410587030d66004450b8e810a1643a629692ac9d03266435892d70022285c32290dd257a299c194870324e6271c7408a0aa1bb1ac496a4fc3a6e239c2683c20b0c8a47e24bcc70905d91ac6370820b0d6225e468390591d8a142c35982e90e19341e26286490d624d4a66ad1c3160e44e24bcc6490d6228d432a865701ce25e4423884516d62ce42a288ed0a862d146fd89c892f3192435893530dc2378c66a8f3d0c921ac451a93010416191468389b300860b5c7e1863b250e53140d88e2b062625e44f78e7116c3141c0dd8b09268e2d824bcc64912f2240c4a086550cae40aa7e1c64913661ac451a89791206250432a8657260219140738ed51dca0f44a648ee90072104c4058b6b11da40aa683c6e11bc6335479e86490d6228d44bc89031282195432b93010416191407382e71a1a245450694c9205639c4476865f11723b544e48c131a0d3cfe14486251915335637086b1069e1c343248a35041614fc82c8b65141a369c4e446b18c921b841058101217a3cf43588cd51bc61b8486e89c91e4223346d3872f141a407c68689b299ab0404980820b0d6242f479e86550cae192432280e71d8a1ce415d89b313923f0c79f8d6f19a91ac682c81010a5a1e02105c6b1041643a485e8f3ca1d31ac432486b10caa195c98085cf1366082c08086e10b8e53147e1c2d103620a344bc890312820d3c86e89c91e422324466910d1ac61cbc18580aa9f3f13f458b88d9a4b6347a3c0c64914311ac610581010c8a1ac43818a6706521e0497588d9142e282c4e384b91f3e1f3457e8999259a28ac073908122fe334444589b09f3f1e0446c820b0d621c0c9758a0b0202285c25c80e72102089a46cc6b104161e0446c8c0b25b12366358864504161c0c975878114ce0ca408086471432272415e8fc311b22a544d9917f2599236610586450d62299c38190e91b864bac2ae81010652191c4e482bd141a286425c89791206250432984750fa6334c40e87ef187227bc2ec8f9f136646ac46c52eb84161914358870324e54b664ee864713b54ab6a3789fc8f03082c32286b10e0649cc3c04e81a90234aa6bdc9e913de269c4f589e700fa35ea3c0c20b0d62191438190e91b861574045849125590a663228a67065204046608781142a265c4e28299299933064d98a1913920afc7e147818c8a299c194810101ce15ac3c089ad1312268c25c8e808f031914533832901ce507c6758cc116fe26343c089baa23b04044f38a0d140e282429689f725b2447460589d4a5b328244d583df16fe2752966c20b020244ec895c647225651ba95dc52d13f93e7e2e685d319a328843238a228e9f04043a78a370ad6182c0738ca28d6328dc96b85c7298a15ac30585cd0b9e26e41058101143e039c2968a050d6243b465146b193ea129c4dc84fd1aa62dfc42e89e3161a2c5c4d08d1f00723e7a105d2d90b8e082c95d86490416004451b86550cae4b642e394c5146a173c4d992cd13de25e448189410c7607a494380e71dd24c5c26886b10d56142c6f18cd11e7a4bac54e830925ea212c4228d631672322c374827f27754bd62b3902b02e608bc13652eb917622f46b1884d19160a24815420ba5d6082c32292f519d64dda7e8cfbb1fa14bee4db8a2725f336cc6a952f58c8a082c67592f4a5ef14c44ca853f07be27e297ac6491d29082e10592eb9ce228d2105d2d90b8e4a1c2e792cd01ce082c4db92e38a6226b2105d2e525c6082c2988b7f14294b964eb853113c14b8e5138b7f13e54b6698092bd25ab4b5c00892d4a5af504c51852d5a57e191c73852d193da191c4f752cd8b9a4af498092cd146e004473852cd8b9a4af498086471462004495fc531142d4af6517864714694ad6253885d1772213443f92b4a5770044a098a310b9a27d451b864d0c96197c4dc8101147a2614487894d0c7607a44e78b4909b213440568c350a16129c4d08039059603e43b8876f1ac6212495accdf20554ac6a0b8a2e98c7171c63152a38b8e165a94fcdc7139d4a66361864911a94a4e5328c389993)) (q (ReplayFast.packedGroup 6 0x1c2429689e913ae174c16889c31ab631844bd81bf0b822f741e88d93140d04261fa8489129604245c79184813b02dc08080e70a5a07744f489c3013a3ccc15f82e91ab625ea05bc119020202da08cca37147a183408c88bb1ac6082c14c8c8d13e90a6608c88b3146e039c14c89b90bb24984686818f1452197c2b590ed10b50a6651b8119117236cc6a98a2924c2063e71b844f116e1c3205bcf55016d046635a8a05016e046414c844f13ea15f44d08a37147a18344c2890f0416039c47685451c16150c02b87ff115e26e42ea8d0d1426063c55c8383115122be2538039191a4d343ea444f9c6e230c38682e70086121214cca370d6a02dc51e860d140a2614487820b01ce28a42988a1f0a8a150c32f89b9053227d428384d1073e395c42a8bb910da21fc5688ad31fd64d44344874300ae127c3d9881b0876002456d42998c1a46d208cca370d6a02dc51e860d041604644dc829913ea32344408db3089e354c514444f81ce082c35a80b7147a28dc30681191372113c174911313c5113e35a8a050a1602dc51e87bd166e3a5214cc6b5016e281414c8e370ba63f3c38642998d6a281428580b7147a039c31d8531143e134452081e91f89046635a80b7147a281417581191186197c74a4119946e1ce451885710c1a27d40c78df3142621fc9158c89145102de5028a370416040405b8a310ae2046414c844f13710a6651b8a310ae204041058299142643b44578d8713e922be51b820b1f5e15c44f1828d18a628a44e788af100d0a665188571162e278c14c8987128628a4629c60b19d1250e2e983c316d20444794429993c628c44a189f4823328dc05b8a310ae20404502820b1342113c4dc829918a627d408c8c5698a7281405b8a310416040451b8571089e26e414c80430232261e2428d2513c50a661058101146e15c42278a1f09720a62227cd01079227d450990ed1b0d04664d082d70e1228c45028a13183e273c955886310d637946d48a2918a638dc78680c7195102de0808a1f140a2614487894d146e082c07381190b9e17342e389b913ea28a4253860b089e1c2475e89a10072261c438888115a623543468439086e0a0c14482d71aa606c442e885f17622c343d580b7082607bc06383d10336033c5098c1f09e9033e06780cb149d261e97c89b8889f04642e689f50b8e28a42e789b9146e2dfc4f14119820228dc105844f130e43b46868118930f278c4c38d011a1a1ce44fa8a131342129c0c08e91139d315e4f18f9d16c33844443498796c204665b484fd1372278c17691c1196628a40238c6309a23f5c01883c515ba15840b18119130d2d864e789b913c6287c8e08a2916c2245426d82ec96c3284c4f189b9058a0a344c2890f129a27d47fa8f9d037e2204299852f0f4a304c0f69009034606b413a444f8202039c3848fcf16e222245b289a11372284c876947f089e20d46d48ff5037e43a24a1c54f139d0f1e63183c68e9f0e7c95146b5898a1d3c7aa429981ce49fa105ccc10d6a1ac410586450532284c4a190dd1421250e66082990d62284c408c0111bd50a6614c86b50d6220443658b611b862d8435886b5053220444a182e7122a315a5c1c53113852d86322829910222d8415d80110d6236fc00880e71c9239c4283860d061e426c5c14b618d6a0a640088811122a39224a1c81112861b2c14c86b50d62082c3228dfd0022278c5a48fcb0c762d826fec81112861ac43228dbf8a62287c67589d692872044358894313720044971494390223b0c4088dfd00220a6435a86451b7e250a761c0e718553a1604580870aba35c26fec811069e1b2c14c86b50d62370e386888918af14c462b48118d62204400881011479204614c8cc10d62082c40890ed1aaa12e42838cbd14392046322820b0d6a330440890dd05321ac46804dbf963a3b52641cdc31596299a408c299102221867e58bc0902328d414c80e71baa27347428727294220b464142998c8a082c35a8cc1102243740088dfd22560a64322820b0d6a330440890dd0022039c76192e51b7e28d44f98a1d094e44e476a83d109c220c47ec8bc310c2454a89cce850a5a1ce45014fd99062358c6de89b70e722f026dfc6450d6a0a6440880110416330486e92e51d8614c46df8bc09d8744ac14c864504161ad4660881121ba00448d5913d2272275c4dd898d1d863f6289cd12b05322044660864504161ad486e9139235727cc4e6899f222e496289cc2990c8a082c35a8cc110224374008913d1f86004445e884d1fb22dac4ca8181169d44ae14c864504161ad4660881121ba00443588d551bfa12e44eb89e9143a28642538dbf132a06049b890e5117936fe50c860d13d2129c39c89ad1b7a36fc7e150dd9b86299c0b78b8f0ab93e166eb8995192a275a708c2dd007206042538bb1161a03f479380ad18e9308e2dd85bd07a206fc70848118d6227d440889b91846330450984a70532278c51b86b5041619144e790dd1342142c359870d16fe040451490ed1daa0f447788f8509c14376162828d19821ac450984a7030200e40688e8101f604043b88a3d1ac64b14645481198461ac44fa8cc1094e0a644f186b50e7226840c089cf1d0204044084e81942643b47484c238d6219dc3a7c10124c10a6666086b104160a6486e874f184649823a7ce810d62082c660829921ba) (q (ReplayFast.packedGroup 6 0x6fc27788a9a48e28dc9538f230ad60f4a277c8a9146239346d585d109dd22a62be85a300a62b123a7c531143e2c6c0299216821f452c2cb405b821e28f4367810f14521824705805b034228ec8a189ce821f4984514874f1c16134408789f50a122b445f68fe9111a11ac45443859f621574292426d8d3e2cbc349410f945249843a78e0b09a2136451e85430a8a14fc38586b1069e28ec4c2890f094e1a7c44d88a116d6358c5e18c8b191a0974322838500d2234c92386d1061208dc53d873f03ba1fec3ea803913420454087826c91a73fa462e4385947628f451484d10d3e22846b18c8b094e13642a185450a7e0e147f488ae870b09fc51d869f11422f0c44d8b6b145228f44c2890f111a491c71e86d113720c2411b873f0ff61f5401c89a1022a043c1c2488d8b2e2fac320474f9ffa4982358c9e30e9e22344fa88d30d6228a454d83c324c12a6e51e8a3b253e226c5b582d5061e47ec82046b18e9e22344698a3b15360e7c4f1929f114a1cbc451884d17622264608889b178a27d451e8985121e2534930853f0a8a150c9a2830f0d622db46e686970e7e2b3c39b875f0ff602b401f83ad09a6001c27d80bd142606045358df706c63e248b34a9b947a28ec4f1934516da1a8434a8a9a91a722343a789f511a64982568c5c900a5234e51e861d145218246ab8bed00a6382a446c88d145228ec3a7869f11362dac51e89e30a62287c9a2830f26e237e451b81a11fd2016a446ca3b0e9e1a7c44c8c111142358c44d8bc5080e28f44f1857d0c3a322c469839f111a0e841d38ad10d2a1a5c905828b130a243c4a682d5061e2b3c0d58545015a310c2698a7520de02844d084ff09c6284a568ca3b0e9e1a7c44d8b6b147a29644f148d38c3a1a7c44d8b6b1772161c34a8a568f870f9c77783ac8763127c32583b08e9f1c3c51d90811452359436a86d9146e0c248508471268a1a848b8889b178a462c8fd8a04871715ac3a1873f0f661c6c1c588d50be6193411146b18c3a31ba22cc1b105b211646e2823721e200f222cc7430e7e1f7439b8459062d157e2218633270904e609c813d01f90f360a6806a84cb12cc4db8a35003a2732084cb49178202762e9818d169242f42448265079a042404e89b12222258c4d9409d81ce101c04e855e821330a42e981088abf30a415d89d3137e0cbc1e78bdd13f90f361768c2884cb06342e98b4909121ac407390bd0abe09942968a07143235e486342658b4a25dc4e989ff11de24b44d489f7132227e4652828d0302335429988cb119a0994426872f0ace3bb41e6830b27d9157e5a4818d0ba6122435880e7217a101c97788c9119a358c397855f13a626fc4d4832f057e0a341e6455f8a5a02744d64489a8b618b41218597205218120c6c55f031a174c05b87c30b32165c1db83c10e9e090c5a484888f8706342af80b70e9e18b47f48e4914791d3e2e9818f0c5a2fb22afc7c313c606343a785071452157c51889b9051a2b6c4e747c3816e1f0c85d8a3c8f87157c92a474f9f0e157e0c684218b9a2c746ef418d870202dc4dc842113420b5c4fa80390abe063451e90bb0c5a278c3a7818110261dd43d5872f01fa2e441508eec831b157c4dc842113420b5c4fa8039031a234c304874f10261eac3e185c71fea16640df91e48e9f10844d089f5031a284c4dc84a71c8e1d3c79348d38d96157c4dc89f5084226840c68a1311a62c342538e0b1c8e3c9c7f4874f8e9e28c2469c6cb0abe27d44438e0b191a3fa43228d3700b5157e4fa89b90842268451481b10abe28f401c8985121e25342538e0b0f8a2c3420a8413073e0f443e3c8d301051f1630e81b105ae217444387c72252162478f8f3f0e9615bc1d3873f055202bc38d455fa176278c5c88e110f51123e7fe85968843273c1c089b9057e142c0c689f514262614487894d016e129c21089e3051a123c51881c907b62b6c5148ad10abe28f43e294ad0b3e0cac1cf8c0708192b4651485e5290a1f147fe8f9a8f8b26e44f1828d0342090c0f686010f4a19144408f9c891f108405b89cf0702142c4a5857d091e19de041863189aa134405f85b794be4222210c0b70702142c0c690bb147a108492a8e0b150e1342210c381016e273c4dc82bf031a0ba44fa850b14261ef4518842103920f6c04183bd09ae167c05681a104860aa43008e2d0f8906364e780470cee3d2c5028505137218c451e8b17016e278c14685e515a228c456d8a29290a0634a0e85b695b7072415f81b11bca3d6a568c0b7162e14146b28e7b07f641e460d8ddf02da1ab46388c05024244d44c3c0bf14bd18c633b8f4b140a18c44c389e319563a524c3c6310cee14144c38c631cf5261e1a786cb091e273a318d2550cee3d2c50284dd0c623c346f38103195116de0c685c70c5a16da33bc98715a22b6c8c6867695b7261c9304ad1930e26e44d089e313ea02dc9308c4f245228a24c3c4fd130e13f478683971cf5290627e8987a21641e24bdcde510c51f0e3e18a30929728a42e39024915f0dac04147c3939e284c45786990f8522de17691f2915f284c4e783db0392316c41a8da921d11ad68a5859c891f278c51e89b9145249140d8861d0d2a30b464044898c021814247844c889f28744eb89ad0c3a444a14cc6450d62383c2dd41199a1e1a4204ec1dd020202dc10580e7013a) (ReplayFast.packedGroup 6 0x1a4c7df90608b7f29cc0258071009a01bc024806d02262d1404a8097164e254410586670b8e2b6c4b485bf15a23d4c0d0859d0b320e7c3049061269a1a3256dc09515b61c1c3848985130218347444adb812a0244049809715b61a344ac888101a24462597d14d12e12c9e08982e9121a082c539804b00e20134037804900da044c5a281dd012a024433387bd0b8e2b44282907103e12c961da84d095b7182430686d513012b4604a80970f4a5082333c07100de01b4026804900962d0c81d8be31aa512865a4896c8377025404b8acf0d42068445085991ac6386a089c11313020254038806f00da01340248097009606ec5a1861d0d2606ec44087a514e640ea0ddc1bb0226260425085991fd214c44b641bb83ba06ec0ee82430cce128477846678b2a199c30086050cd64552567c6a1164a3d4a089c1dd0942044c4b885b78c5a516c24482430ccd044e2db897d2176257416885b712fa42ec4ae857d03ba025404b811316f61e943f8888128ba018c3494acba31a2594543c52d12d916de2be81dd129616da250c4a114e70afc4ac494b859a2562250c4a103ba044c3d4884d1d8116de35088a116f6044a288c3fb0b8a13c48cd84f4894317244b085c712fa0b644be80950122025c35288a11ac62dec5e18f53082a06841cf8e1b0b3d11de9178dde8703464414742a19c3228420fac0b700b5063605b92b7147502de0c681f5016e0e0415087390b9e30944a586b3134234344e782e70afa278c38681811a0227d42538e8109a2406466c42a1870202dc0c682a1145217540e8c1d1091d0a861508a31070202dc0fa818d03ba15f42b484a11a0242ec4fa847709a24064294812d0b6e020a23bca1307b6129c4f1894d130a287c87684771ef636140bc81811062194c3288f68894328f430e8a310ad20a84509838103ea13441cf858710ba2c346b08bbc854328c41c080b703ea063468683c90baa176451e8a2913ea18742b482a109a23a4c67286451e6d0a860c683810792382a0fac3810a1626840fa89e303020a8428389f509fa063405b84a709421abc4e78e811aca28f45398a8715951286150818d016e30841c0850713ea142c4d081f513c60b4c0c085cf008a131460f915f139e06fc06882b50fa621345ff41f5894209fc150818d05ce173c88f8a3d0702141c4fa850b008a26842628c1f03ea28a4562861d191606fc44089cf19a6034416082b483eb12841508381016e063417385cf223e141c27e8511254616641de81f51dad14467f48e0a89430a841c080b7031a0b9c2e7911f0a0e142c02289a1098a307c27e821d0436273c0d081bf01a20b0415a87cd178a0aa470580ad09b20e0c54342a18702142c1504477943e3dec6908bfe854328c44d089cf098a13f42838c35183e27d454d88450fd61dac404851107b6273c4d082c1121e25344c28acf13c606040a3817b18b23de4150847706560cb45258a7d0942349a567c3db016e129c85d840d073e382c565c4d91f563e62288c9cf1f0e13142838c1f13ea137451889a10582101c1ed851115361efc40482a9015a129c63a840c953730449464a73a49a17542be9025016d29867fe84d885c72c9c1714a4f87b642aa469c5691411130e4a28907149d002605684c523f602941cf83c309aa02f44f480e91a72145445084dd1786130c0049127036922a625387d48e9f08f48cb874e90ef2e3c56546db85ce1b6a3efd41f13460b044c447678d72135415d8e328e9f160482f438d871a3d3a09cc58f0b120e9c15290f1027208dc621474b8a0e2a1226bc083076a030426b466794e6020a1f2c01100a60f940c644efa26a00921f2c5d500a503f61df91fa81f328ec34f889b1772161c07c80fd094e27d4099839f0a82427c50240fd94761a7c451884d1f7103e651d869f11362ee42c3846114761a7c44d8bb90b0e0e7c2c488a31762226460888a11ac6016c36586b1069e2614487894d036206ac0d989b9046a310c39f8499094e127c400873713ea00fc07c8a05074a29844b98f110a5a159439384ef14260f943338a310ba20fd4215804113420b6c07e46679556340c3c644ef89c2138c06a83e721a23d3207cc4a713ea243c4c2873f0ff60e7c26283ad09b202b407c89a10a12134207cc69f11462ec444c8c1111420b6c25389f5121e253407c80fd018e05dc7f38fed21a2284c58d8a3080b74984358805b25b6228c42688a11ac6226c5e28b6b177228f430e8a3b069e2614487894d09de27d42538c8d0a8a199c905895b0fbe08d2333c61d1916097434a85690ad623b42a18c430e4629ec43b90f10f0e06c4333889300ea060c5ff44ef8d62016c96d88a3176222646088a691142226c51e861d16d6151420384c51ac62ee451d8985121e1d2c0d889b909de284c48789850c3a1314203874b03661d3c2c38461080e13144c2890f0e7e1fec9e1474f835606cc4c2890f129a1a642b6854304ea273a3a5cc990b1e44cc2b685450a860c4c60144ef947a18745b584070a62287c5e28bb9147613bc4d082db0e9644c43a787671152163a3b3c1dd147a18742038531143e0d3c4c2890f0ece1a542c388a9873e38923b3c2db22621874368854305421cfc11a87370aca1d9a3a7cbb9147a15f44c288a889df28f42038531143e2ee451d857d130a010417289cf256e44c43a780c7056a))))) (q (q (q (ReplayFast.packedGroup 6 0x21a44a48473123a318c3e78f4516ca2b5c0d08fa3162a07ba3e7c86912921f3c49a892100521c0c384894d124a1b14696486992da1f3e2d9893d0b8e2d24041897d08ed16d62d9893d0b8e2da42da8b49126916d62d9893d0b8e2da4296892c8b6716d449887cf1296168c015802d10d215c42b4894112722a3445385b30c8a2554327894c92ab1bec37c92811d9921a69d6886b0f56229c4aa93ad114e24e44358da910d22c343e7894b0b6a24c44a88e23125216d449887cf1296009c0168b671ec624b2453c86b1b521f3c4a58921114e0aec15f8e3912391f3e4a28921058600ac49080290f9d25a61618961805200ac15a494b92d225144b08981129622624c0c9690d4625124b4c02b130224e44b4894d204238144a4886b0e1236a449285c3124126064c0894d12d30044381896912692606015802d1302252435e864f1a3126064c0891d0056009c0168709124a193c16885b3157a32e24c0c5b512622d7c4a485a312fa24b40278537126925f65af89490baa13f45b486db0576229c49287cd061e2f143b34971802225b6298893492a30aec45345b58b6a24d44a889698a6225224a8c951128a16d449a84b9005600a4016896d12d225042b890ae92db16d449a84b9005200b4381894d1da639824b4c5b5126a12e40158029005a3b8c49c8569215d25462da895092cb1a8c4b0c2c3124116d6008894d12ba20c46098aab118e00ac016864f1c1a16d24aec029005a139a4aac939004e24745b1892092a324d425c8a65206d252e53488a6915701246088f2d01ae2ce47c7889520a916fe29689f68abf1a5436085ad142d128611480830256044e220806a821b181c5e48600812f3c0c10e4095915651e4300406d80da173c334873900de02460088bc080e316741cb8ad680db173c334806f0b7a01b40df85bb07a201c40488a11012733d44e6409180e2173c33485bb07a216f40df806d002214c45038cf5138501c62e7866900de00444ca8531133d01be2dd911d190501b633491f8809b3b348ed403f80920054807803e8097012400a802714fd01260488093012a2604736806d00de012c0388049009a244c760884516724d0a049c10d094225a404980970972157a086c951129602544c085311cda044c4be810d12aa0bac04a8981094225a4036806f009601c4024804d0122244c8108e3f12e2230c4b04095822625f44a5809512da04042df895112b3142c33b45bf894225a4089897d012a25b48c6895d14e639b204ac94b094225a4036806f009601c4024804d0122244c089897d021a255404a89850e0644144b091d71d810256036806f009601c4024804d0122244c04a8097159d157e748895889430244089897d021a255425089810792157a250c10d12aa044c4be8a6f05d6254415d84a112ba0c3c2df87ef0e920a9c61780ad1bce2592537c4a1022625f4086895512960f2427e89811d661b84568494b8122044c2af897c8943044c4be810d12aa0b9c25089851cda1c1c5b38b90894312844c0810d12aa044c4be82e7022625f4036806f009601c4024804d0122244c04a90210c9e25c461489611d82081c87f44a1821a2554089897d07922b2a048c95914de25a40868955022625f4048809309421ce44a88ec101a20b0488c88488943044c4be89650942252c29b8980950f0af45d34a6f929626040868955022625f42e78a8712ba0b9c5b48a6e950f252c4c0810d12aa044c4be85cf150e256415e85bf061e1fbc3a4853f0ece2592543c981022625f427e8a6f8a7e25924a5c11312fa29bc08689550b9e447c4ae894b057a2562539cda712b1252e0868955022625f453785cf223e25744a58093012e159c428872f27720cbc4ac4a6f929604344aa811312fa0254048809305760bac173895112ba256419783610fde1dbc6698a6f12d20f249a08964929704344aa811312fa173c0498097130a39b456889810e061b5c4a88b9112b22d944b484b91d21199e32390948377182c84a41138226024c04b8c9c82270b0c4ac410d822625f4086894b0d4104364508b7b0219044e08981bb0abf25940278a868377199c4c081bb12da39b40808b2712e2392c2af90a0837706ec4a882d714e506ee56d896100da01bc0258071009201340898913037625a461e90f68377142c56d896100da01bc02580710092013408989130cce26040488097162e25740dd906108260e7c1e88f2909ea040c4ac86b7079e1c0c4c24a7395b62584036806f009601c4024804d0226244c048809312a239744b484fd09a229cc6548813018e36ba56dc66713022cbc4c28adb04162ef63818d6495b7199c4c08b2f130a1c0c736806d00de012c0388049009a044c489903f1102333c5de8adb16852ef671b8b918a5a2592597c1dd165e2c9e036806f009601c4024804d0226244c327903f1102333c56dc56919ae2562333c06d00de012c0388049009a044c4898095012e199c44086910c9e2b462988e6c959f193c08c4a73a0c64182333c7a5021916fe187945c8377204c3d5810d92b201b4037804b00e2012402681131226025404882bf0219044e0dd897d0226082c2df895d009601c4026806f009201b45a281dd238225c42e38477010516fe2df897d037729cc0258071009a01bc024806d02262d1404a80970cce06ec3508acf0b9222840d08d631786) (ReplayFast.packedGroup 6 0x279a637c9c51376262c4d19229137931b650a8e1f1389319e488808296ab0e1c04145dd8aba1774012494392861212578c9d903023a42488c3fb1da1233e125924a912f0f0c77846138b9649ea23ec88110922ffc1e68c8a887f02fc0a743cd82f229fa06ac93501aa25021dfc3bf20050c662b886c30c9e1b9446388c5199e186c2d6847d1ccd0916105824482cf06b41899142820b3a7409781670d960404082852682cf3a7409788970632059c2858fb11d3a020c0448b5509b2233c1e641679d3a00440b3811502a210fc9238797128e184a3cbd16b13c228f43748b3b181d184e21f92a9248e2d44309929713c5184e95492470f2e24443518ab111360c3c5b588e703f910fe51d8a390c264b9c9618af0822b04bc08a8526848328cc16189c8822b3a741a08083025e058c7d891fd087e136426883cd2152494c0328241018204541bd46158c2a08fa122c6491465059e04181671fd20daa0b3c3bd18ce059c0978245079a149a122cbeb1c7a09121e6c087045a3ec426c894f087e0f32633c12f010e319c2938fb11ffa1364040843f089601ac116814d129d319e7fe812f02ce2fac2ea8245a64a167c128824498c7194c9884c5d9ffe37e262dd0810da640c48504c578a42314e3bc85330e7d310e75589b5057e272a61ece6f12ce2f9a61ac89914d20b3417e897d0c7a24e2617c71b1271301e05b939f118e304c4bb8c2109c6031c3ac8c07265214b4616ca17187227a2603c0b71b2204243ef8569180d30862df8a06923324644f3485790ae27f2469c8d314152a565348a94983f43bc66988f4983325044964c09926a24b2603c97711fe285c4fe89db13621b1457547df944227641e789ae8cff440c1ed867f1d1a50042b8899a8cff0f6c4c489b301a215c433f469b8fbe1a6c4c7899713120f6c2b494008d37034460385690d361c9c6d4882d056a4a340e489a6980f26bc74689ea980726c481089ae9157282c50b899901a219ea261d1af243d009e01388aa80930124261474f80921d3a09cc049004e04e25fdc0491d690e2e024802707151166024802708b1033e0138049019d08d6024823497c701248f14bdd804e01247e84bbf804e012491947c5804e01243e24bb78092009c83443a38092009c1d140ab8092009c0554ba7804e012460446278092009c3134b9d804e01245df4b9180923fe25bbc049190924ae024892a96c7012477e4b2f804e012460c42fd804e012417e44c98092132243dc049004e21ea593c0271d712c5602480271d352bbe0138049217d0f76013804907b915ee02480270af508fe024823e95d701240138dd880270124013801284e30124138474780921d1a56dc049281509d6013804904e90766024802703b128fe0138049147d0836013820c8e57009c024872a95af009c0248c0695a30124a1c476980921da2567c02718ed2b2e0249322957b009c024946894ef009c0248a76956b009c76541cb8092072a557c0271d7d29ee0248a7a807b012401e4aa980922fea47ac04911e929fe013804922cd29f6024802716ed0f4e02483d294eb01249ef4a73809242da537c02700923512525c02721e12616013804923892606024802718d925fe02480271a3504de0138049026d1de601387788673012419c4973804e01244b9497d804e42c24b8c049004e420a4b3c04912cd25b6013804918cd25a60138049205525960138f5e92c3009c788495f80923c5a4aec0271ec1254e0138f3092a3009c0248f4c929b009c024897e9297009c4a94949804e3f9a390c0270e41002e013800a8e3f009c38f4945804e2ad238dc0270e3525060138a74927b009c0248a4a9273009c0248d42926b01240138ddc8e83009c024874080f3009c02480788e470124391474380921d0a02bc04900ad1cfe024873e9263012453e492d8092310a494c04912bd249601380491bdd07f6024802703f924860248aae923b0124554491993a2369c4c747cf938a1ea62b486c51d6e398235dc1b115d503e65188a290ad203e22dac5b52462075a2dac607091a341c2b045b38ba2430a163c3651a8d09a61348aee805b329450c402b8d7a39a2013c02b113229a4490802712d22512015c02712ca2512014c5d107ea140c8f64027804e24c401489250b6624f416389290b9a00b4015892d1fb620d46d485b512a2447a2dac92d0a7e2522015c027126216cc49e82c712521734015802d1f9e246467a89208053009c498802b0052248415e82b50fa620744ae42c7804e24c42038029005a3f947d140278f9e249435d89191282247416e85b3127a0b1c7a289290b6a24e4015802724221e8c3d48bb9126a384449649418f9e1aec48c85b3127a0b1c01580270052173c5b28921113a2e7449647cf8b6624f41638b71123a1f3c490493581723cd23e7c5b50d76246416b90430f4229a44b046bb8b6624f416385b5127200ac01380290a0a248435d891d057e1f3a35dc5cf0d751f3e0d88fe2858f16cc49e802b004e00a43e78709124a0b1c81c8921123a0b1465c8bb705690b1e3e785b3127a32cc3848925004e00a448c81811f46204c3ba80fb058e24823e7c5b3127a1f3c4928869125225242da89390c3a3e8c6d688810a7e323449686451982229e7018f0c90d3173448690148f9f25241a789710e1916d62da82bb0b6624f42e3802b004e)) (q (ReplayFast.packedGroup 6 0x323444088871b661dbc669884d13064ebc0bd80fb18a241cc7bc804a842f00dc0748247142e270c2e78217140e285414c89d705ce1c1c384808d122a02dc50e80450c3a2b143b981bf0c8a3a5c67a4299938600dc50a80e911ee369c05b870300da28740738a19128e3f0c2a185450ac615ac45c81b303561d64567892c848f085c5038037142a0a6405b87030e0e28744eb85430a8a0c3c1698181140e03a447b89c31af22a1c195832d048e1fbc4408363051629fc4a4865120b5091e6d9876f1826519407d824700950a6601b8a151d62023417389c31b4e275a10bc3c909fa3c346f38a1d073e02b410b8a17006e285430e9021193e02dc42f870716ae275c1699204842f30944e182bb05ce275c5c29205016e1d2403688b91f8504266058a1c811b1a744f48dd7150900de046803713ae1c240848bc0830f0cd481e4109811a04243558ec88213023401b89d70e121c1c0c78a1d021213f47a180b70d5e3f3c0228995203a255c0c389c31af2286464b82c1194a06fc68b4187811a00dc4eb87090e0e063c50e810909fa3d0c80e86af1f9e01144ab855b140e265404189c301c60ef416085971f922f246e283d107f2481c01283290256061c0b84109806e275c36d901c80ff2fac2cb843100fe309c320407f8b2e10c4216862f1f9900de0468109016e1c0c5e0808d021202dc01b80e703a2407403f86ab042d07462ea806d03a101fe4ca808d021202dc3818a1d135a010c6ac84850fde1fc44f487a51b5a358c253807e842f00dc0468109016e1c0c34a8a1d061e0d3c64489ad051a0b4480e85c70ba61ab450b89e9008e270c2a781c90c8a22b419482170e02058c6384217a42a047c05680c71cfa481201bc037132a023408480b70e0634dc5e040379386023408480b70e06287447b80e9030214fc4fc8299140e35e4543832b065a00dc4768a570a8a150c4a486091262477c49e89e90ace0f5ca6f4037821202dc0c082bd011a1c0c50e830f117222fc3b7874919a61cbc07d8c31056a35641b18037034206fc4d6827f0baa085a14cc109016e02343818a1d0a7e342c4fc410982120a62177c2c5138504261a78109143a19143278a170b8e16f40df89c31ab6079214cc299135a042450e86e11b720d3c4e18d5b29710a6614c810917810a666448109143a26544e182ef18f6281a084c10916be26b414c83cf142d0a660848b5f24ed04261e38a170b8e0424322820b01e618b414c4109878e285c503810908221ce44bb834f1386356c15e8ba3182a231c1e88cd3104e2f32208c9951b4e270a084c3c7142e171c37089ad0b6e039c37288c91ac644044f48109090a136c02143c7878e26b41e7c3cf13850f1e4e1864f0b46281c6d38ba3132a231ca1b8c89182625dc616408d8d3a02344eb838f016e270c19785dd078e285c2088ddd0cfe193c5af86e71af24e8a208c38f016e02344eb8a1d1b720f1c50b89c30bba2654197864f25c21b9a1e3c5dd132a270c1c780b7011a275c1e38da7140d0f1e2e385dd132a02344eb838f016e270c1978f3913d20f1c23985b7135a286420888c91bd10f1e2e383c68bbb023437e85dd142d1bf6a38808d071e02dc4e1867f93ae0f3c4d645dd8cfe2c3a1c7c38f0bb919fe2828cc6871f1f2c1c7820b1386177458785c710ee286404689d70d3a23dc37d8ee12092281c6638151127e26548a389f91bae3e14424884b0ede304c6b1817b1d420f5c39545dd93860e3c50c8a170ae202344eb820b0bba419c194867f135a0b1454a854f0fd627a480f913e8cff270c2ee8a07071e286404689d70d3a1754a3886b3132a35e48a38d831bae27e22eec38f041628642b8808d13ae3ce44f4854f135a17545af83c796ca23e450e438f878e2a3450b838f12aa31a43388752878f171c3b68d9c871f0e3c37c86fd0cde0d2c2ee438f951a285c503808d13ae3b8c50e83c70c8a19fc4f483db094e4a4467b828d051621144048543071d19fe71b88f8878f1bec85385fe811b270c33f83c7011a219e69d85c710ee171c433917b1dc242623b6c877219919fe1e389e9011a219c4d68a17039219fc8a88a071d1a0f6c4ca83df12ee3c4c3b6467f904a2b0450b8a1d078e27a443388f91d7a19fc64d8a0691f314fc4fc48258d3a37ba1e3ce371eae3ce44fc8995140e270ca3a8bc0811b1a7447c8ebd13861a744338def143a26b44ca82d7078e285c0e488251e8627a447c8f0d1952129c1cf808c878f1a741e348f99bde2f021e3ca1b1bde0f1c412ce3717810f1e6dc8867016e171c8f982bb05d226544e183c716ca281c6bc8ff5037e33d415a83d119a63b544638824878f219c2e383c711f137ce30591b49bdf42f450d4deba55e30e26eeca1b1aca039a6ecc2c3138537161ce80829b87022c043855c9b7f1c1436c4daf8e0a0d0c8664d93815a0a8a442c2e7110936467d28d47900a24e26a2c0570ffd323e6478ca89a87379c78680ad276632a269bc50b1d9121d640a892c8c571d0c43a862a9a4f49449554d258a0e3dd44ea89e71a433234103c2071929346e1038c8c9a33182c4ec4d0f929e15824a1cc9b079212144a180429a0f05fc0bc872a9a03458c73f4af1894e2bc266acef1077a075c0458087299d33068ca84f4993b4d2452f4c85941227544d5921b1419320e04581d7298131de4c989d5192a) (ReplayFast.packedGroup 6 0x1c848d9409f868e027a06ac69f11422acc8688461075a03543fb42d3a1b232344d34281894e32349a6841480a74fa485d8281063a04e40298d9b13e228b432786e50aa62322029c31d0d3e22846b1813927d242ec9208e4b0c12014c4b541399fba453a029cebb050242ec2ed8053008a136c09c832305a60db6099914e85a70d3c169432386460dc41b68fb489b71b1432d899885a71b1434f889b1772363c09c81dd0cb60b6c947869f11322ce44508d6313da129c646912104da195c720852f14f605dc11a823722862e9a09cc2db0d3e226c5dc8d8f11462ec45e28d8d13da28844d884a7036200e4136889302710a069f490bb0bba182431680f880a74fa485d864100a628ec4fa8a3114261a7c4508899178630446b08f7b073e287c26c80bf14be2242029c64101d242ec16986fd0c9e0a044f889eb1b12136c02989e8850342ec3958a0f144a0a0426d805314351cae3278bef1962282237ed3e921762884316924085a742ec1a786fd11fe28b44f68a0b094e1a7c720889902762ce46088f4105a6195c4a581531a524452169c69f1142358c74182391e4a0b4a37ed0bb069e193c37e89f113ce23ac34f865b1d06228444c869715562ce46088aff1c0a338437689210e4b098c0ac8ba68dfb193c9f490bb1d621c9450745539ac6154a33fc3c523f5190627f8c9d0bbb4fa485d92408b0b0fdc71843d5817e0f522b1cdab07ea15446e444db8c5a165c1e2847396a6392a227ca2922e228da216c0ad08230b6448b43d585ca298a1e7cb2501050bbe3a187ba85a3284440888da848f04142d9415d82ba059408f409b8356026c005c00b0ffd085e36386471cce52cc3458bf5013506967538b330aba058c08f4125a1821572084c20b238102360d28a1d02fa1c0c36c808d135a04244eb828d02fa069450e8703006e285418481250c1206c4168879d0fde220467c412582fa06940928a1c821305f408481a5842e05f40d2808d135a00dc50a8ceb0cd2285c4b689c2834b091c3f7808d135a275c01b8a150c3a091c4408dbd051a15940d286cd05de0d8a123c9d7006e2854046908d1359069604689ad006e069450a4217841628640738037142a05f4365808d135a354c2278df310aa2a6438389e910da22ec7098b6f1c92087c1a183090a0e3af49d5830682fb02dc0be82171b71069661589d682fb02dc01b8a15034a28748108a17011a108404689ad006e28540d880b7034a287430e817d13f223dc4f484a7048e270c15f8e2b06260f3c4ca87c500722c344268f27073e3c3450387731f26195c4b443cf816e00dc50a8a1d13d218740be89f90a160f1e3b9864505bf380c26842d382a62fea14cc6551279091e97e8a18834b20944e1808d016e26b44eb82c5065e06945c487ea834b275c04689ad016e00dc50a921b14320a340be89f9203e0d744ca83090a1635fa0bec0b702fa00dc50a8217011a270c4d688f7104a275c6ad81a515d5085e01b808d138626b450a88f70d2a20944eb8d5b03620afc146910d06120c2c36e86090b12215442f8bb9167229a4397887f11e23dfc05541a5938602344d682bf006e28540d891b71eb905f62628bc082f70c344a4408d82f602dc0be89e92942265410b85cf034a275c04689f91386373c50385011c8a0fd427a82df09e205b41008561092a45720bdc17b02fa27a4a508995011a0a644fc417d82f6085c04689f9006e2854123870300da05f450c820b2975091e05b81a51ab6275c10b85cf048e488c4ca8181011a27e42538037142a159c42488451b5a2ce46668e990dd9091e05b808d13f200dc50a83a9034a14f410b85cf03ba281c25389d71386356c15e8247108a1fac3df880917fe43f431c4247967230443768e991fb5085e50b817b011a27e410b89e92942265412382998dc244bc5038cc31385091e4f494a1132a06944eb808d13f2077401b8a1511ee091c42e885f17622d5c5394247816e02344fc89e9294226540d289d7006e28540ee88f70c9e14f42a08aa928ca231c809892d093e1c54a2983331269085e0d289d702f602344fc8541053200dc50a8a170ad223dc25382170e0602dc758864f140e46c4911860916ee265436e9013061236cc3a48dad199e2b946668e05032a0f54123429982f600dc50a8a170ad206944eb808d13f2077447b85d913d20ea425385410a7a085c38180b70c9e46c4304862116ee1b74809873f061236cc3a48dad199e1cdc5728ccd082a38140ca83d50076091e77d8940842f05ec01b8a15011a27e48ce8d651431069685e817b978202360bd89950e72285c175808d006e28540d280b71d62408450383c9143906960bd8995006e285439c8a170ad20bac046917f0e06287430e81a5188e323450388811b6a3c320d2c17b132a00dc8bf8703143a1c1c4eb82eb011a1ce450b94a10a16077447b86450416194c32881a5114e281c25383db0ace2b5c209817900761cdc49c41a5806e285430e8569109236cc0d2417d806e2854304861d0daa28720bdc037142a085c88289e902f6285c2b480e903ba23dc4e184a71936281c54d824710aa21f43df876b10124ebc6b0839f200a0b0489b82a902fa161411a42478302129c4e18a9b241d05ee10b910513d203a42e78b8116e22d9415d89d71386281c6bc8da7016e01b401b8a15143215ac0c0820b0c16))) (q (q (ReplayFast.packedGroup 6 0x358c4248bdd0c42409a1b8ca11006e05f425c8db903ba02ac4cf8a3d01f6289c48582cb01a234ac49b882d066e2f1449e937f0e4e0aa41b3c0af12b90b7e055899f006e28f44e680d105be05f46dc867a85bf02ac4cf89cd01a20b2c07d8a2703ba00dc51e84c512160b7c46388c91b66334c6098d6309ce138c79284df0d3212f425d81c5038223a44a28941127a1fdc9bf83d7075a162a16fc9cd01f6289c0ee80ab133e00dc51e8287194a1b9451a86950d2e041465a8083105a4dfc5dc858b0b120e7c304913503f50a1e07d8037147a0a1c78c850705be44142ec866085bf00dc51e80fb050e3c642838a27145e4ac44db89cd05bb15a44bd8cd6850f00dc2038a2f08d2326c055c9cd01f6289c0558739145e15a401b92b122fe52844f981dd12161c34253834f050e05f46dc8d4d118e232466787591ac61554737877921fe08e4162c7b9051d0a1e0558a45294227cc39c80fb006e28bc2348a270ad24ac4285865f0dee0a1c5f383d10796246c9128609191a22046e28db319c90a1e517856910c6333c5dc888119ca32343048c87010502ae4db850b01f6289c01b8a3d139a02ac5178265839225ec70242079296159a055c9cd136e0afc07d8a2726fe142c1328037147a273405582070b9a27cc253834f136e0afc28580e90d3a1f34405884710fe23147ca8287195636e43728645048a39ec92e83fb0b6a13c2143ca111f76159c13784d112960e7c88d40ab939a26dc15f80fb144e4dfc01b8a3d0a16242c4f0916b051a443418582650f461fb443f88c521ce071447880aa84cb2f1454f42078a161acc7e780370e1903ee07d8207006e374407d8207006e0b14517870d198d03ee10380fb006e09944e685c7006e0a1c6dc817d147a081c5088bc11f9e267c69582c101a220d433d8da90c8a35bc15a42d7909221146098b391c3242b48ac428796920b1451782871f9e03ec02282d705ce255c08ac11506e10b5e5a4828720390b1610380fb006e11a2143c20701f600dc2e3826588d228ba103cd0b012503ee7e5809396922f0202fcdd1006f004401b8861006e0044103809301f6017c01b8011011a1acc35c870705761df488b89e1133e27344858a11097234ac2998e91106a1a143978b268127024c02f8265006d03ee049805f006e03ec4cf82658a1a5284359870704c903ee01b80e90efa27345138093145e15a4008808d142234ac068882d106220d45dc8d6315561dd47928cd70a662f044db80e9144e024c5178037080e4414383889d222e519401f80fa84af218c43f8be71cde3fc44a28fd483a315a4393875720fe218c43f8873022339bc10b4093806e024c02f94a103a2044404841d1802219a42de85bb07e60fbc86f8fee822300dc12b870702220742049c257006e024c04883f520f247341b386f10996010a049c99f14220a1c3348092850f00dc0088bc10a0e023450884b9133e039c4e68d2b1ede20b46ea87268127017c2de85bb037e0f440494257806e00444448bc080bf00dc2e685d30bb228bc51389b7139a095c51a92ab00be218a12bc0370bb2095c2e685d304cb26dc4e689e1058a0a3451781c9144e15a4485937f100e439c14386510f461e845bd8bc717722f145738a690fe233b461882a90b620ad4626861f061a0e2405081ca84af00dc2ec89b70b9a28bc4e681c90022023438391511422095c6d88bf705d22a3c4cf4257802200dc103c507178107461059264806f004401b826503a2168c103870704ae2f045b38b6505ce177a12bc207006e099451381d10ad227cc008808d142212e47898d86840f07444f98037094e0044046911704ae284425c820684af004401b8bc103a2168c64d42079bd628420e8c011145e0744560866919d6095a0e8ca2f012227cc01b8265133e129c0e889e104ae082c94382070d11095e517803704ca289c0368c9083a3267c008808d0e0e095c51a866903a220c416b425796e6289c25385e50416095c16e8ad284af289c5b989b704ae235416ed2fb10e1095e16e88310c1600440468533133e242c28d8d5310ba2ee4586887f1e4e1a341cf828904ae3c345db8a110e8a273216eca991aa50b5e8bd86f91d9a27346958a1083a301b44db8039144e129c5bd8bc308260f448a081bf136e4dfc16b81ee806f004401b89e107be2f0201bc011178207445178011011a0b7451a820b0ae200dc5088eeb0972361201bc1d1145e0b7451a8571041627cc25382df006e26dc2a789cc85bf28d42b8820b250e1a244408db319f61c6216ec1d105ba34dc7868e03191e38d216ec50b13e607445178011011a28447bd88311786418c6b041d193e6024439c81d10a1626dc5138b7f146a19a416f4265806e26dc008899f04ca278488b82dd03a22f0216ec2dd13e6129c008808d145e39745e08a111a863c343b8839f269509964f9899f006e26dc2538011011a134c5178e5d1422454451a82651e1a0e7c4e68f27081e4aaa132c0e7002202341328a0289a71c1c43341d18b8e074401b8cd51fe907462e384fd18fd00de0088bc1110a17540e8806d157200da0e8c011011a342c50884b9260e28bc41681d10e2628d2088c3c31186121428380430222134a01bc011006e29146338a11097246aa2eec3f923c101fe1e1850700fd154e53f836289b702d405d8c1886e30e0c0fd80828647) (ReplayFast.packedGroup 6 0x26ec0be898b009e268c09c89bc80ff013c0be85a51376010c4d1898b0d9614fc4df81150b8e01fc4de8039094e308c322813996c2115a08ac53f137e1b2c4e2876b0ec21c34444404f809e173c09c89bd0a1a1d2c28381150b66022458e929b0402170208ac115139a04e44de850d220a1c0c4e7804f02fa262c0fd89c11c4e08544e186c521f6141c7b789c50b46238c4e4820b25de19ec46388c50196304c83e861b1c32101446a4215848e040209cc1fb02fa262c4e084a7009e04544e68e27137606042b388451672173c10a83c70e06273c16b8ca5011a272462d8138878f04544e69081042b04544e689c5042a35940be898b094e013c08a89cd1c4e26ec0c085671096358c1058e431919085602781fb02fa262c4e084a7022a273471389bb0302159c4228b391092304c42388e30e06273c7a08ca5201227240418215138643ec89086c51d5e41ec19880ce842b04e4369836a822b07ec02785cf022a271430e8215137a1dac5b989cf0a621dcc04686450b760ffc1e342158a7e26fc365874b220a0b9c35941158a7e26fc08a8fcb1379045629f89bf009e05f40fd89c10b9e101c0228761139e085417389570a62045404643e58706294404143c7a3ee0e1210ac4a70056262c47189bb113a060418785671dbe211442885430a8a0ccc7a0872f0aa507ee0fd89cf0022270c10a838f8a62273210ac04f03f6273c0368215041626f44e483c916be26fc97989c483f71b8402785cf1a1a1432027c04f138e0f1c173838f0e9627044de83e5139a463487d81fa87cb14c471f83df87be02321e3c04f02fa12241e391050a0e17541f289cc8bab3f2c4e38703139e17544e190fb0f9d1756283817d0202336426a84491f56149c082855c878f05f44c58489138226ec0c089c7137a129c6f583c70ace1a5c0088845139e2ce49cf4489809e0f2402784fd139a05f41f2c7610cc10f7e00889ce871f0b9c02784fd071e2da20fdc04f0792270417387091d761d2c0fd43c7938243ec6f5438f8baa0b9c6d88b4b175505f6286850b071e122435683e513762d2c1ef817d0baa30945d5417d878e12240be85c7138a0f944dd890d137a268c4e4820b1be50f1e1c783e513761224356850d0a162d2c4e6817d0b8e271430e890d137a0f7c1e389ce82fb0e3c24486ad0a1a0f944dd83df0a162d2c5d589cd166e14c40be43e5869e0e3c24486ad0a1a142c1f285d50e9630944e289bd138e1dac4e687030792273c75889c087cb0d3c1c784890d5a143428583e511861ef44e387710e06273c327845710fa2ce4731923501191dc61a789cd0d671d8438643e59346271435983e513991226286850b09121ae2359c9a3138a04244ac850c871f143475e917f1376268c1c789bd1eae271408483e51aca27321f2c02b1855042608489c8871f143475e850b22fe268c4dd86b3071e27341f285c7138a2dfc6b289c887cb101c84085de871f143428586b30ee2271c3be838f1c7e342c4e0438f939e0f94298838e8efb1dc4203850d0a161acc8bf85de8ee300ac286850b22fe268c75e89bb0d66171c61589c4850f14b4143404f937e013c63e450d8ee226fa244c2eb13460ba44dd8489139a00ac615901d138912263be84890d3a0ba44dd82eb1346142c65e89cf138a1efc3dc850d0c8a193c87089c68fa7437c300450d8a161a7417489bb05d6268c65e89cf138a1efc3dc89c303620aec36e83090a1a20a23dfc9c9048a47023dcc50b19391226175914d1386142c65e89cf0d8a0ba4175869d0912091422b887d1672362c98c477d8a16040464e88ae8ee32d2463e476b8afa1b2c3b5876117551dae4de861d137600ac3b5898b0302295c3b6cb6b169d1dae29f89bf00561ce491f476180222e0a167ca39139a0b3c4cf4753940212cc38943af935a00444dc4001800e00041d7472b95e61de238cc8a50e5e2264534832d04de0d7a37fc35d02aa0d8a00ac015003207ca1cac625072a1b4237ec2c911362f1415388a50e5e226453490fd27ba29ac39f80a11f8d1be606689708acb15941b18141164d1bde3388ecc8de3004450b84250d1b14c45174661816e1af42e9830f0a7e19841e7853f0ba60c3c05b86bd0cc214c426a84d102fa3eac7fe93128cc3264463289be8bb312e480845d38d96174c4f1801125c9174e365853f13a6276c3708e21031e274471f89d509fa13443658e210a7e3ff44e945b1960e38622c5d09b170914363ce88c689db1c6c40b43ffa9860ffa26fc0a10565134e04a85ff0dfe0872265ca09135630ac4ea44698e3e1d8208dc17302350ebe6a283ae881f31b450442159e8a14041fa84f10de208521f9c70717c10dc66b182d2826b0fbc04040a3814604d216fc0e302e10a1e5a4808c832705240c941fb939226f476e89c6835f171c0d741c5903e1efc77340fb9f02292a055c895127900de01b8b49006e2f0202fc657038a318201bc0ab006e13f4143925b148100de01b8a3d14220a1c055899f098a03ec51381fb136e173c02f82e70e9627cc02289cd01a22b1416081bf19ea37c427682b507ae2ee43e98cd3103a21344638d2b09c63eec6fd88950d324ebc2a588331279017e055805e83f700dc5088287147a1a7416f8645048a0dc40828083089624cc303822b03f50dc601b8a3d14220b7c32a865706e227321e5c8311826)) (q (ReplayFast.packedGroup 6 0x235c041450d90ea10ea272c33f1a3912264e18d7905690976253861d20b6322c12e828e890b02346ec8a1a88bf162414e86d088b702343518a1a88af035c4b3442183562ca21efc32d12790f1e38890cc832f187435f8f231cae15ac3268461125a1eb440a84550be6065c11143619ba6074a19ec30f0ad2023450d833d1bb22ca219ec08d143615a429f8313062a23dc14e86a1113622846b190d1067a1a4c645845b0e7e1fec5aa83ac867b2ee44ad93af14f50b86345900b14f50b5e30e80ad053e1a8444d8bb919de327a140c2810d222f9c23c893c85132ffc4f442818d221a2c11e845f1261098638f8786848f29ec3484215913230447b38df5212908065188011142d07ee50a8011145107e606c8ea282fb029c2e48a0502fa07ec6aa81f883f717247d083f50b8209e48f8938e83f3273c4d08a1301a202e405b8a3b1ffe07145348c1103f105f60be8a1e83f30ad452684e482fb18fc053c0830b920f0c053859d07de05f40fc8bcc83df5344116417d878617245f68abf1b2e120c23740a78b92225a021c02b1396010c053850909f6262c06588991a71032e00890fb1382270c1c7898b0056272c00889c318223abc06592211c3221b420389c90d8e1b84471817d0e0a26ec17092850302228c45285330a5e21343978df714fe0d841b183090dba18240e5864d04c252cc8d485f0839701e419e417d8022270c4e486c710b627242b58571138a271c6ab8b751ed6324a09ccf67021b193449e40a7937a010c4e4802b1396029c4c58515021a26ec170818122dd043601589cb0022270c29889cd2302271c323869f1142358c6828c8c814f010c4e484ff01d2004487d89c1137a270c086889b1142226445187f51ac630444268eaf1c320f441eb852f0d8e00ac4e588e3094e3eec5ff81530272029c1818521138a10cc896413981b61da43b2864d022b08e4498410d80561a7c4e540438056272c021850909fe1d844e693e91376013c40e88a3181d013e4de80111386013c424852f11021d844e693e9137643ec4e088e31c324db43348fbb03b21824550404f80562f444e540439316043408a89c70086268c27d80111382262c4e1802b1396238c09c889b1142226445188a517722aac608884d0e5e3abc70c9221160214cc06583e1071e4fa44dd82e103023eb402789c502fa1b74184855282fb15a4471860915c631640e5404f809e210a09cc02b1a72272a08ac98b0086268c00889c30056272c3348115163e17444e085bb07a2386440e88a31a7104564c5810d8022270c01589cb137a129c34f88a3109a14c44e693e9189226ea084cffd154d010e02189c50022270c02780111386010c4e28109137a00ac4e581dd094e043427f898b1d3e00e435488a117863c9c209839f07a2165c2cf85e1034219a42e281bf16b5043601589cb03ba299400890fb1382270c70c936d07a219a43e985c4821300ac4e581dd11c614241e184fb13163a7c4e086a9114222644518b7b182221349108eaf1c3214cc065804f1aae167c4e381a116020f8449481ed03de0a0c14480ed00ff25242b3404f8c5a0e3a021c1dd0022270c01589cb11c601ec9f489bb1d5a1a8444d88a11132228c4528bc51ac63044426872f0086142427d898b13823bb40c0901f244214cc18485670dba182465782671b9a2522021c02b1396077403d93e91d5a26ec35088991822228c2be8011138626f42f18043138e3dec4e08e1109fe262a021c0110cd224bc86f810c805700ac4e6807f0ec2273a015c07f139e1c0c286802b0a0e1adc027817d18160bb2015c07f139e1c0c00889c30086143401589c7009e268c0be898b137a177c72e8b65138101fe03f89cd217a00ac03f89cd0dc204244e18e63119a1cbc4648d63138e193c02789a302fa262c4dd8caf00c63bb2084c02b138e01fc4e6864f00862714286804f134605f48c689bb0212141c26882ed19d21ae430481e8821301fc4e68043027101fe021802b262a271a021c50d0056271c02189cd00fe273c7e589bd021238fc4e04109805614340be8fcb193501fe021807b8ec22732021c50d0056271c0be804f0086268c4c58485137a01ec00889c31cba250c4e0407b8056271c4e7864f009e268c286817d131626f401c84a700fe01ec64d8699149e270203fc9bd094e05f44c5804f134600e401589c7139e193c34a80e72156313c1ed89c080f705f44de89cf0a1a00ac4e38c9b1aa22702015c04f02fa00ac4e6850d00fe045403d810880ff00ac03f4139809e05f44de8c6f0e123aec4e48e431e0d01fe4e6804f02fa01ec0848c6e80f724544bc8888805700ac29f89bf0a620414046402b80f600ac4df853f139a463463e402b809e108403d89bd0212013c4d1817d005627144c5803911c6129c3e28b0d1e4e104c1cf83d100fe14c43e3808c8057013c93b89bd00f6129c0be898b0b8e0424015804f1346507c01c88e31fea06fc778839f077a1054a67880b10262f0c23a8b6b0f56212c47681f1050625a2084c04f134626f40be898b007227343848ebb1392082c6f989c50b8e3bc41cf83c505022d4c67e407f93924bf429883de80f701fc4dd804f02fa31bc2e6810900f6022c58e93588213013c4d18109138901fe03f89cd009e171c2db8101022a31f44df41158b8e013c03f89cd0b6e082c0be80431dca) (q (ReplayFast.packedGroup 6 0x22845dc8d63013e2854017913103ba151416385b3124627a422982ef04b90b1e50e808d14361214351889b17721afc1cf8dc4813f124400491e1142d00be0048a17135a00b450e8a1517ca075c8a08a18805b002450b82c7005e281c04f802d01163942016c2d90012285c163802f140e027c50f808d14361a7c18e88991672392c01642d9942a002450b82c7005e281c04f808d14360cf44d682d90d42226c5dc8d5314320d042b083fd092a16d49c443418012285c19e808d058e00bc503831d0682058c0b6894f0106075c13483fb0b820bcc5f885e2867b002450b82c7005e281c04f8a1f011a286c19e86450f02270c16186a11146213418e8311068e058c20bc71501050d1e0048a17011a15848ca85b31b924e244f491d903fe105c5ff433d811a286c0048a17058e00bc503809f143e0d1c50c89c305861a84450833d1ac61b3219ec02f140e002450b82c7013e023450d8a1f068e28644e182c3063a0c440b1894f01060cf438ac3fb0b8a0bdc10193308d9b15842d98495091a27a485a85fe868f023450d8dd91699027e8be8ecc805f0b1c0048a17011a286c26e855b0e0a270c16186a3114222646b18a69005e0ca437d90cd0c8a412450c83470d9a2854042860b0d1626b40468a1b0012270c161834f04fe17bc04f84888d9b0b1c26e919f0ab50d1e16384dd0ab61c140048a17005e0ca48668a19011a286c4e182c30d46226c5dc8346805f0b1c26e855b068600bc0468a1b0012285c16384dd0ab6270c16186a311362ee438290cd14320d1e6a9919f142900be16384dd0ab6270c0468a1b05861a8c44c8a6927ba35e438289ad05ca00bc37d904903120c7454b402f8012285c26e855b1386023450d82c30d46226453482b1037e4f7406c8afd1146213444d8bb9069e23dc1a3802f0aba473c2488fa9142a45044f48a190e5a260c7dd8bff08c22fea163c9c3011a286c1618009142e1a8c44c8b3906ca287c5348f83114621341638a0714a6304444d8bc517720c74365834f11ee329450c86cd098a392c50a86dd229e182409987151292159c84a8655127a252c1d184bd19691c5602a81b30a960aa42c480fb10751b360468a1b0012285c16186a311322ce41b28a1f194a28645348f83114621341638a0714a6304418e86cb069e23dc4fc89770a7a51342a086030d9a392c50a46cd85861a8c44d8bc51772226401381b30991180e4a4855397f6159a163c009142e0d9450f808d1436121435188991672270c163802c84d309a41bd43658e0a45f45ef90d2858f0c740048a17011a286c1618311232a0b0c27c80c70d46226453482b5037e17141638165060e0cf62fc924086230ca4272882f06c90a062eb873a8013002450e808d14361a7c44c8b39050228645dd8ca5143d0a062a989f9011a286c34f8899167222845558d6311362ee40048a1d06220c741a788f7067a287c327865b0e2a1a542d7854104c6392c50a94651e4a1d0c3ee831713860cdc66b914314f60a02188c009143a168c0468a1b0d3e226459c8311143239fc50f87050be70d0c82b8d3a8623023450d869f11322ce40048a1d0622117438a8a1e88bb0c7438283431a761bec54990488623023450d855313f2281c34f8899182211744508aab1136002450e831d069e23dc2f989250622287c3828b0b142a487c56d826312790c46503855313f2023450d869f11422aac1a78899182217cc4928ce108ba23dc3708f2d06221a542d7826312422e9a2a9c553155622842d245538c061a540048a1d1776287c327808d14360d3c47b85af0b5a0f442a98a0707c2198c34f8e831132248459c87250e29154e2a98009143a168c029864109f613c48ba8af88c07002450e8bbb0621154e0048a1d1776338c18843cf875215a434f84a723a22acc45081b103662f0c20a8b9d12be1f9a19ec70518d2312c3014311943e023432d8a1a85af37ec4e142118a120f3a004c6cb1782023450d84850d42226c5b5876903ba08442a28bc511ee0b5c476831123ea1b4415285430c3a1d3c39f892d142a291c3af879300110c462a286530d9e023450d84850d42226c5b588ed03ba22846b18bc5069e23dc19e8543142a29ec64589e90bae0c4216bc6cd05ad0cf6242808d14361a8444d8bb906790b5e0468a1b090a1a8444d876903ba15142628899182222846b18bc517720d3c47b91f5054a02b42a98543046a129c4f48c93142a519464f82d70e7e13ec3fd93c3140d154e0468a1b090a1a8444d8bc50c1218742a942118ed207740468a1b090a1a8444c8a691142358c44d8bc5069e1dac3be82110a8a1dc2108c31304211df62528ff28ee3121447b8a7b04b2096c15889c28ed71a2c87f86090c3a27a44218a148ed326b44e1808d14361214350889914d22284555889b178a0d3c47b81c912da059c15882b5142a05644928e6f00421a542b988dd130a1824311873f0e36020c05083bd15490cf619e8c9e8ec32b3c3c7471f9562151411d82748da7125498f85608d7f285450c89471cad1ae6351889b178a44c40d8892d1126292c90546b38c8a49a2330c49d0ca21a220bac175019a03da2f9c1591e591756608900907b633dc2738651162909ee0468a1b1b6e35f20f2c30f1ace0792017c49504f605bc01745b7897a1c9a2d2c48508b5154e0848a14894308ac11484a1004a) (ReplayFast.packedGroup 6 0x184c07940fd8c12285407e8a190cd2463c89a80830736478207eca150c1203f400489d7011a286c16a88f70c22183c22d889b11422f143938d630bce07f44fc8197010507f6003800505aa3cac6398abc832f00244eb80a7077a27a42cb91010b9626b207ec00913ae023450d82d5014a12dc04189f90e7a4a0a054c00913ae023450d82d511ee03f40cb86a10c8e1844305860f114222646b18aab14d2340c8598393138619749558e6f039602a4052939323ea0cb4186835112921a420e5c2d512821e3c49681b5061a37e20cbc00913ae023450d82d511ee1a8485986470cce065c44d88a1094a127c00380a50c36358c8fa8e6703520c3428641978ae21a84323866711362284252849f0c362aac73385ed1a0629e41c8843b033613b207ec00913ae023450d82d5143e23dc07e86a11136228444c88a5178a358c534872f18c6065c1948349069601844b789c308ea4e4c8b690fd018e07340e581fd0e4e1d1c8bc8a0683fb15cc2d389410d12129449641cb8d42226405480d310b625242d39094832f287c00489d7011a286c0178a1d143203f416a86a111362ee447b8197039607f4185830d18e618b43198635142a15a42c3839f0e4e0e3413884bd096e020c50389f90b0a2a8c4b784d9045619e418342718ad216240d585871282118449641fd8396023450d800913ae0b54350889b177247d41b681fd13f202d453e8a150c5a09c20fec00913ae023450d82d51c9647ec50a839f193d072e00489d7011a286c16a86a11142358c6318aab11ee191471a86890d16020c0a884a5093e29fc1c3893d061a47d44e180b11cde25120cbca1f0012275c0468a1b005e287450c80fd05aa1a844508d6318c622943978aab11362f145dc88f70612428422981970c8a38d46578c8d0d121a2c0a8849f051629fc49e80610f221fe40e58df91cde06d479585690b0e0e341d6419786420be454140fd805e065c4f481fd011a286c00489d705aa1a8450e859b0012275c0468a1b143a4284229889b178a0b5447b82a504f603f44fc427b847a226c5e288991e5624b43158569035609ea138c6010012275c0468a1b04560b54350889914d223dc38089c31d9a0a4c1388a0684f7258442d4197832e07f618486090dba28720cbc1fd08ca065a0fec08d143600244eb82d5156d065e0468a1b0012275c47b81fd05aa1a8c452872f1142358c44d8bc5094e0f3c0cb862a83fb023450d800913ae0b5435188a50e5e22846b1889b178a23dc253809f032f4034145823d04721bfc61886530ca2072a04fc0571081021633489c323061bf2017ce490012275c187808d14360b542d2889b16d62f1452b860902122db450a402d96d64dc2004c08d1436002450b802d143a121401786a3113622845dc8b6b1ac6027c50c8e73032e287c1a187010c8a18344768c8d1c9227a40538a15010a1afc2b583d2832f02340168a1d14361214351809f1ce623dc50c889916720b5c0cb409f8012285c01780ab013d05be0d88cca813f00b40468a1b090a1a8c6dc8a1f11322ce416b808d005a287450d8db9090a1a8c44d8b6b11da151447b81fd013d02ae1a18e8e813f00b40468a1b090a1a8c44c8b39143e36e45c580aa805f02340168a1d090a002450b834f143623dc04f808702a200bc13d8a1f0ab2270c50386a31132228c608884d02de26b40b382c70cd247840eb83d11ada3a844f48fbb17fe150c5fd42c7805a28740468a1b1386121404f86a302de26b40b3815111ee2864739860d0a8615144c289310c9a192c49e416f8012285c0168a1d011a286c242809f0d46226c5b5802f02de05a404385cb058e28645b78e4906120c1c1c18e290b2d0b1e0048a17005e172c13d808d1436121404f8a1f0ab21a8c44c8a69140e058c0b780870cd247848e783d1037e35ac24489f905ca0e0c079859d2152466213dc02d1b6e027c0a88a1d11ee169444d889916d62ce42a288ed112a2e2c12ec93d03fb150c4984197913622645b58b3903fa1b92017c02d142a169444c8b39005e287c6dc8196805f28540168a1d011a169444d8bb904ba06c40ee88991822027c0438a1b0ab2281c017920b07a22a4212ec02d143a02342d2889b113230444508d631772285404f848514360d3c47b89c304f6287c2ac8a07226218742a2825d0d2a1a5c6cc8587035611847f6827484bb187429f85430e7e1d0c49687fb0f76020c12e83871c0e06ac567871e84f700b42d28899167228546db81978dca195413d409f805a027c50f8db90ac211d40cb8a1504f702340168a1d090a286c47b85a504f63bdc44d889904ce2dac59c86290a86151449882d71279065e04f8561092a002450b8475011600b46dc8a1f011a28742428a1b11ee42949c48b8f13d2116c0df85cb1c82226c450827b1dee26b409d81550a862dac5bd8267072a302204fc009142e027c046802d143a121450d834f11ee3b344e18675032e15f43798fa1135a27a435488a11132228c0b38bc314d221342a184a717fe14fc2a2826f0e7e2fec3fd91a6832f28540048a17013e3b341a28255011a00b450e848514360d3c47b86a10c3a226c4508bb90c36358c2a2813114321afc5f28a4905c2192c0cb4131845644d466e8593026211ac929409f811a00b450e84850012285c50d834f11ee156c6e190490aba1a8c248848d1136)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23450d808500021b243c68a190166285416a85a511362ee45e28dcd1146213434a88f7026a0a2648293af125904d62d288a50e5e023450d800913ae0b5447b849f094e12944f4892d0b6601840a8832b127902ce3708085000202cc2f2878d010a28743168135135a021450e862d0b4a226c5e2800913ae023450d82d511ee1b7418490a1054a0a9c22981a1027e516c49685d7047a0a2c84989e884e331344e14135810a28742d288a50e5e226c5e2800913ae023450d82d511ee102414686dd061242841b1845302fe24b2059ca19026a285c05989ad0b4a228455592ab138502ce0ee8a19026a285c1388085143a16944508aab1ac6226c5e2808d143600244eb82d511ee191c53c81a9051227e416380b30c1e129433340b38a8215f416a873f0f2606d405942c7839a270a144c271010a287400489d7011a286c16a827b8dba0c2433f90a084e3021450e85a511422aac6b1889b0c36023450d800913ae0b5447b860916ea04cc681864704b6199c53c81a9094a24b43d6881521224e742f84135810a287413d8b75026600244eb808d143618dc85086091432270c13889ad0b96169444c8a691142358c16a88f7026a1f241458289037e075415a916d02b20ca44a486890c8a38a418380830256177401242898b8216f456a864502a2252484a427b943200244eb808d1436021450e89c304e226b42e585a511362f1416a827a826b286400489d7011a286c0428a1d138609c44d685cb0b4a226c5e282d5026a182413dc599034202ca09aca19138609c44d685cb0b4a22846b1868b191619144f486f30b7604d485242718b4a229439788a11ac6226c5e2808d143600244eb82d5000223dc204828d189a09c42f4864d1b7a38ec4a442718012275c146808d14361694452872f1142358c16a88f70aca423a050c4a70ccd021600086cb1b7239cc242808d143600244eb88f7061e1a8c29f85450a86021405086cb1782000400489d7061e12140468a1b0d46226c5e282a7015a228c426889918221a5c50b8aff04e2281c23d856703023fec4ca4271942e02843658bc1000200244eb830f090a023450d86a311362f1415380ad113230444508aab0d2e2bfc2af8a0707b227a427d84d484b719446b440a1811a286c242800913ae1a8c452872f061e09c40508363172a096c49a87191385028647b85430a8a09ec39f875f04e214fc00489d7061e12140468a1b0d46226c5e282a7114a1cbc44c8a6902f2060449a80bd221e028415a89c284f71b2c5e0800913ae0c3c242808d14361a8c44d8bc5054e02b48988a61142909c62a185450a7e1b2c5e0800913ae0c3c242808d14361a8c44d8bc5054e02b4452872f113230446fc88f70eb624b462c8181132a02f47fd8f81140d05d649a8ed881fb16dc4b34001800200246ad80010b4a2e2444c40a989f63e32025c031183500be34c85831041001623083ac8003287c0468a1b0012275c47b82d5005e28740548a170002001435089f9113203f442d81750096108207ec08d143600244eb82d50d42226c5e28dcd114621345d8889914d222846b18a1f142e270c2b58a190106012c7bf80fd076a0e5c4f49141212606fc144822d86ae45b207eca191386023450d800913ae0b5407e4175811a286c00489d711ee00144fc8699009605d400489d7011a286c50c857d05aa1a8444d8bb90d32161c1cf8bc51b9a186c47b800513f2136426891fb06120c3436e8e01018213fc2848a0713d212f41d3838a82eb023450d800913ae0b54350889b1772161c1cf88a11ac6270c44c8a691efe2f146e688a3109a2ec407ec8f709b247ec0568309061a453c05f8995030205d403f404b8c12182c50c86691541001616a86a311362f147958dcd009634d4002896116ed012e16a86a311362f147958bb91b9a34d40028699096e2bbc2c340059a6a2f14393853d0ada3c3c26d88208003287c0548a17005e287407e804b142a2dd40468a1b0012275c16a845b1142358c00080a713d2020c8f38c8d077a2cf44d6864509b2172c17b915a800328545ba81330c5a28640468a1b0012275c16a845b11362f144e189f9000a30c40d0853d00020a2c2049093135a27a42e586b4800b27e400489d7061614f4000c9f9011a286c00489d705aa285422d889914d2226c5e28b41138623dc496873f01061e4c1c3800112822ecc4bb83fb000a26b45e681fda63606fc62f9156800b00244eb808d143607748f3927913d1000616a8005016a46e425b84cd036a479c000404b811a286c00489d705aa02a450b8a15143e00bc50e845b11362f1447b93cf08a608b44fc8271061607f40254271811a286c00489d705aa116c44d8bc5138630c415381a1016a166402585cb081226b2116c3c5032f220c36e40fd8152285c50a8a1f005e287430480fd04e22864308860f009700244eb808d143609c450c82d508b6228c42688a116f6358c44d8bc5045a065c041827b04aa3a143798fa1234a26b44f481bf17fe440465c817902fe192c025427ba3c217741cb8025154e0d2c184894f0e01065e50c808d143600244eb82d508b6228c5d888a11ac6226c5e288f70c8a19cc33a802501020e1c0cb89f91e561cfc38d8bb312ee0fec76684f9018e037c56f8994845b09ec9c3822c84f73a146b884eb246109c6334918f226a47842458d8122aa) (ReplayFast.packedGroup 6 0x1c243818b49021606441fd8d74832302dc00086c500564e7c46388c91b66334c6b1812311de274c4fd89fd057a0a4ca32864f12921a22091c0010d8a12cc3ac913b0ad22f2a085c387016e000407f802b1aea0f441f785bf06be3864197883113a62f0c08540ff92ee000405b86c50056301c9cf889d118e1dbc6698c1322764b1c610829b09c63d94490405d80da2d240008703016e1b1401587090c5a297c5448fef1a1e181c219839b00ba0c1c091812b25a600944bb82550a4220e43fa8c130eb2231437286e92592305c32a833711ce274c4ea893d1e5a035c4ae405d9692000405b86c500560c0402e808702c230cc0a780c31aea301a02ec001016e1b14015805d0b8a49ac6038191291501b60418229060a01b430283991f4e08a4182806d0c0a0e641a0406d845201b426c84d1028a2e6a036c3b9076a0ef40c98a5f01fe01b41e7810520923a92125c0110a6202ca0c9c06d0bee182411480ff0c8a00ac032909d032604ac000850b1c6a02dc32186c521761b944648d63191a2462114c06d05ea020c11485f9060e0944544824b07720ef4321424b89b213440a68b9a8453020c125822909b2040e1dc810300d508a6041824b0182142c16f822900d60ee426842df8c0a0e64268424b8496053445786dd079d0a6e5cc82b528ce2752125c08304960e6426c424b8c0a0dc400082f90dba0ea207fc0ff010613f414d40ff810603fc125806b1bce0b7c03683b9088237142c292250a5203041fd802501be2b7437b86d285bf020c220931c849703fc27e84d10207499c04140ff89fa01b417a87e90bf2441c0418307032601ac52f824b09fa13446f383971f5613d4278810301fe1bdca0886b683270194289406d869a08a4041806d09fa064c3f4806b053713441cb8a41017e3fea0c9ca4309a101b61a6830505f2020c17a8371045608a41ca806d0bfe290c54584410736111c04a806b00661344283850b01c61b740c9855b02e2052426c4193800200dc360804500561bec35786ab053608742dd84cb09721a6c95f406d869a0c1404182f506e208ac1f5803308420e5c0368a6714be156c26c83f902920b7a036c08308420e5c1a6822b07d600cc1ca830505ea0dc411484d909a2141c285840301c603040c9817100ce156c37d806d0c861aac23b4421869a17ec0418ed1073a0ed47018083069a17ec7688229073a0ee403583b5073e08ac1f580330c120e5418282f506e200040158a671aca02dc2ad86c507f2038c02281710292135435786ab09a6377c3ef939f118e36cc6098587193e1a6499d43f98a1618c21f5c3eb01060fe41cb84d887f30d342fd808305ea0dc4768839d076a0ee41fc86cb1c050fe601b8a670ab64b3a1f5c34d0bf60e5404182f506e200041158229015a10845338d650c5a297c319829b0ab602dc04a80bf07d60e7424b83b5095d0fae362802b07a20fac1cb83f9008a13446f6939f0d5e231c1098c131c3210e2210c34d0bf618241ca808305ea00ac01b89331d0e371438083f9016e2a343944395869a0c1404182f506e208ac85d8ceb0ab60e5428580e30842133c0608067029205c401284470bfe37141fc8a8d124510e65058a091356234c35d442189b2020c85d8932872b42ec49984d0871712e4a0384e286e308ac0828025060a43021a6c34d05ea020c303839909a2142c73a434d89aa13642838ffd1b950bd61808f990716020c17f82f51bfe0d34303839b088e41e41ca856085eb020c17a838b1f320004194837108722ef405b86c50dd2231c6698749070e00ac8a78e4b084110e60b08c710a160642210c133029e10fc056889d299a2c44159852f054e432c154823b0e7e1c6c06b80c913250f3e00083a98a6200da1cac34b069200ca1c5d0bb06e300dc7cc836d8a6200021a6ce3506990d8e24b8024864f38a4193830686bf16c489043519ba6085a1a3c17906660d7a151c01700320a8a1a0c4d11736136219ec88103b103f685e8d650daa1b64304910701fa00aa177c371119103f6105869d010a1b1437288c91ac603f444482ef1a7a214c362856b2742146c37742ef865e22c207ec69d010a082c36286e5118e333c462924905de0cbc19a833726ea276447389d517d239bc07e42efa4921a7404282ef19763212177c5190d3a021410586c50dca23246b1910522fe34f44558d011231023653f82bd06c62f5c1858c08810b02dc51d4009887210d460c4001801202340008085143a02cc4068ce284e30b546e641358d2e1a5461f83a923a208f499381b112be1cd425393c6816702cc50a85a5114a1cbc451884d1142358c44d861b178a2ee40468a1b0012275c16a80010d2a23dc6e6813522e2182c2c481ab05b20cf41a0892d07620bbc49a81790ace1a141384341811a286c00489d705aa11848b8433d8b4a226c5e2808d143600244eb82d521b50bbe3d68815044611542f842d98c9a4c4209ac0b3142a023450d86e1010a169444d8bc50012275c16a800111ee1e3409a90db16ed04d609a8a1711ee023450d800913ae000416a80850b4a226c5e280b3142a1b843c686c91b9a228c42688a11ac6434412d893d02f20b5e7d690db125904d647b808d143600244eb80010d2a0b5404285a511362f140598a150dc21e34163813513590b1e0d8895b08220a9409e8b76826b270c370800913ae)) (q (ReplayFast.packedGroup 6 0x11c4fd802d13fa00cc4ff88ef1692000426e80e70056082c01a8157080e074425f84c104ae2ee430d8c9f15c6026c9f54157805627ec01689fd006627fc4778b4900024924073820b254a00d4344888110fe36cc66787590c361004a32921f1cde130433e87210f664242091c963016d019629f8064808f011c685809d969200042988065a17a00da023c09d00ca342c023409d9a162d2404e40659a162d24032809d96be2f02032cc2905da342c5a48bc10a0a055c6858b1700ca011e016803304162d2400080470055019685c809c808f14b44fe92751352274c2a789e4805b0194304802d02463ff4951402d805a01943048033128e1b7401b402d80ca18240918033035e251c01b90a10daa06e4355802d19ce3c32016c02d03721734023803300ca06bc4a380370c121b5435686ab00561c0c05b80e704162ed437288c70e9236cc190830901fa057c0c880ad057a0a9a0dcc03300ca06bc4a380370c12048c36a802b0e0602dc073820b005a2ed437288cd0e5e231c3a48db3061206e407e8ec503220aec197835d25160a340dec60b136506e627e8766835f0194304802d0b8e166412681b880cb00b40918d8b00c9064e068838a80cb00b4091803301ce082c0c98065020200040d7870318162224a1681bd0972220460984e10db21b5400683d1063e51246e241bd991a35ea0d7c1930066019408080e7041602dc37288c7000200b401590bd285a12e43ac878905de02dc019820b0246039c01589150b9a0aec63081bf163a1702032c123006606bc28383cf00222c2486b806509ad06be01b824b005a064c01b80330c76082c07380b70dca23246b182d306da00b40918105033a06bc092c4d9202e3eac09241afa03207a46418384833b142ca0e8fce8327064c000819d0246041427e8cab01c233020cec19300020044019810102461c345b38b6514b63c320c9c193224a0ea20c9c3a9196602dc019820b005a039c0c982ef0dc9064e7cf81228323269458989dc82c32754695898c80df262469589aa805b173c0918033005a389c1738b6900de2ae41e783e5070901be01680331c4e00dc0de836c805b01bc01681610246173c540416180de092c01b402d806600b40de8160805b01bc01b81230b9e064444487390066039c0158ab9033a02dc9778193118a283401689d4833b048c0198e850f960e0c43b8b8f0aba4a8c0b483268327011444e86e125de231c6698c13053606fc8e78bcd192e3b5c69783d11b86233c70c9397000106460378ac302c30f3c037c1230e7222742e7803301ce00ac1e4820b00de1c0c05b86e5118e334c14d81bf01fa029c8e78bcd298201149598e1d0d5e134207ec02b113a1c0c05b80330416040407386e5118e334c14d88cd0e5e231430d8c130e92000420780fd097234ac3ac856b133503f65888a0d13aa264c5699299065e43f403088e904be2eda037c0330416048c1e48739113a420444480fd0f9601bc5068a0913ce31dc3058d1a80df048c39c869d00563dc437083c90b9e00cc080800103ba168c07384b902c20344695838b106a1dd46d4806f01060acc83982b520920e1c0ce815103a61e6c59089450fc602bc0a3833a82c3082c07389971336263c2b5860b208a1d5a07ed0810066040407e800082470a1c5a480010066039c01588ef13fe048c4e980dd006e082c15e8161016e0cbc60090d5118e231446488cd037e1d2430d8d630e5e43f40308191032627ec01a856b27422b4c6d0843503361cac39f419396be2f344bb89f707a230520c8c20b13a626a491e914d220227920b0c03301ba00dc1058123224a1c0c0b0923d198e22da0b0c02b01ba00dc89289f70e062d2401989ff0002039c84086d713f6393c2b5838a8247048c1f980b710d24a94019820b1692000407385310dca00dc4648bb51ac650fa091c0e502462d244bb89a9006627fc073888b229a27ea091cb4912ee03944d4803313fe039c0d7888b13f5042e4b689fa81bb2d241b64093845644d45e48cdc80db274c15e810700c2137c53580bd0eba0372019c03300da024a019c10b09ba00cc5da806d1692000401580ff0dba3594184832121421c0c22980b70d8a0cbc09186e70c8a0be472d412381fe233439788c719a61d2419785330a5a23bc08382bd21fa03ac153834712621d94800410b80662ed40368b49000200ac36e8d6506121c0c05b86c501fe0cbc60b88cd0e5e042c15e835d051a14b44d4410b83ba00042df802b12ee02dc36280ff182e231c6098cd309c6035c06c869d03d62334397874918620af46d085c30186066488783dc81ff14b44e940c38b46000405b80ff0d8a38bc462939e806700cc6b2405da1be09dc183403394be04cc316860900da2d24000802b0e061c2405b86c5010600cc02e808b021606442c283f7066e30dc6ba939f0a02231c27a8cd3018e048c083403381060e1c0368b4900021c0c05b86c50e1218b454486450bee17e40c98d0f0066030c98f926b07a21b944638ccf0246500a061c3fb14aa30dc1ce403380da2d24381870901060e1c0c985f90bee191400080b70d8a2a2452f86330c5a03fc372866d118e00cc609812b060e05840a780c304520f4470c85be84530e7461b92572942377a0c9c089092a124c335926b01fd017652f81330c5a1824036805d045600cc0a880830323) (ReplayFast.packedGroup 6 0xb2455d400f810600ac008805b0a323e6405980b7089604bc34a86bd1d4a0dac30480c3113622845dc8aab0b0e0e7c1ce8e8707a2003c5f4822b19ba28ba061c02b22ed02de51386bd03f502ce097812d08963fa4a2a922500d610f4012409d80564e9451c409b8056268451e8085256e026c51486b1063a02747fe8f28813b02fc5ba86dc813715f44d08a3d09fe02147fd84d1015a02fc1cf91f51dfe113a048c1df0bdd01968428c8c808f004405940378ea2276201ac17f079900ce2978c56805b0afc15a88e920e60704617402b808e00d4032802d0066039c1058091016e41344638ccf2582026c01b8035012200cc073802d016e41344628b6b0a8a03744648d63118e00ac47685430a62000404e818f14c202b40618e7905d2142c59b40c39826334c3a4876f01d203441608f731d42451415a82a90e7e0e4c25e81950e35027604d80370066039c0168035012202dc82688c516d623b406e88c719a61d24032802b249218ec6018759033a0afc25e84bb20ca2c44068873f056a070438d409ba17a00d6032802b006a011c016803313ba276c2e989a5006e0afca438d2715560ca4464906b194a02da032c03501362d2400080ff01360194072409b808e00cc04d850b013a0f3c082865f1ffa049204ec09b0a0e00d4023802d0066040400090bd13aa27744ed914913a1026e0158035005a011c01980e7013600dc0808001013a27544ee89db0ae2030c17581931319030e0198101000200d4023809d13aa12e401689db13ba1adc3818122813b0b9c5a5409b806a011c01680330d96174c17386db1b621d2c56c88da8123011c01680330e0e17ca01ac0c301362d24000804712ee02442be802d0066039c01589ff13fa082c01a809d03a1030e04d8286813b101c04d8b49000202442be852d02ad026e04e80910afa00cc061820b069e011c070810b01fa279c646809b10f903f60238507220a242407e409b8056011c070810b057a02442be88f30066283404d80c30cbe0274000820b005a37841a780e70d3a2ce4573886d14d2216c372921f0bd64fcc25f84c10a3e0214692891d0e0643ac137832d02b603344c9410b808e0384048857d005a0b42070c0910afa00cc061865f00020ea4048857d0066030c32f800109720274105809b098a00b46f0834f01ce00ac62380e1021652840e889ee8217011c07e9105131d0386019802d1bc2082c623857d0cbe00042628047005603a469580fd105a20c48828bb90c36358c55589ef0222327a04ec0910afa00cc94380c30cbe0004105809b005a378402380e70d3a182c5068837013a27bc04287032209030e019820b013600b40488de10afa0d3c02380e70056030c9438101000250b425c8b5d0379030e019820b01361314019802d0122378402380e7005641dc4d589b3188e038401b902101860eba070c033005a02446f0809b008e00ac83b89ab188e26cc26280e702020004061c4b903a1026e048802d006628ac1058cf3008e00b4505809b040212e434e8085012200cc515860b01861a7404d8085002200b4882870301c1030e008802d008e00cc1058a0b13da4afc646803711021c0c609917f2289026e0168047012200cc515860b0416282c073802b065e41346d3921b119226644d88d63294232344f64091805a1a7404d80850122030a070d2bf006d024634e809b010a0044059809107520044059834f008e00b4019802b20d61c0c19490811446282425c82bd1a4e26bc882917f13d62bc44cb40918d3a026c0428047005a00cc073802b0186024429f803720d60ca4070924911f6282415e898081c314fc212803681231a7404d808513f6109404840c38de2288204dc34f005a011c01980e700561b84197809b006e040437488c7182603844bb8c2109c6301c0618ac91c9d0386023802d0066039c04d802b065e00dc37488cd0e5e231c6678cd302020004105869d22da4e4c0f582bd01c2282c5048a0d258207342b880611912264c53580c906120c2c004859b25710386015834f0066039c19786e91192358c4638cd315fa0384019820b005a28844cc8fcb1912069a070c09b006e02760198101000212e4073802b065e1ba44638cd30d3a45b49c981cd03d62b2a04dc02b065e0d3c04d88c7119a1d24669872f013a0af4187902322da2c4464090fd03ca03ac0e688f5036a162c3b08f74813b14fc0158047005a2d2447789fd12ee23d204dc02d0066039c98c404782be13f404e803304160644016802b0216011c4ed82dd1349011e08580330416064404e80e1006e0404000802d02be039c0158047016e234460094471a5a182c58c82ee808f042c023803304160644070803702020004016815f09fa492426e80e7005632f42ef8407013633cc515409b857a131416e88df1366182c0e884bf0982095c5dc861b1e02161c04d88d48217011c019820b03220274070803702020004016815f2492039c01588fb13b2288c4d78a21245a4a2c15e81c92556153c381880710c621ac5b3801d034610043d582ed098225040f880e9206503861258033008e251c0af809d032200b4924802b016e0d54916409d81c213f404e40e1a17a0644023802d005600dc29f80e113fa042c4d440e1808e00cc31d83a900020674082808301c22eb427a4191808e00cc32f800102be0f241d4415f850e))) (q (q (ReplayFast.packedGroup 6 0xac52e41e98056094a0edc02b22d1074601592e6838300ac96141bd80564b6a0dcc02b25bd06be0159240834f00ac8ec419d805640b20cac02b0a1d064e01589b4832300ac483418f8056277a0c2c02b0e1d05960158a3282c700ac178415f80560bca0adc02b1395055e015870a829700ac51c414580561c42098c02b13e104ae0158514824b00ac50741238056145a085c02b14010416015899c820700ac2f040dd805628b205bc02b0bb502ce0158a24813b00ac2f14093a386225449a402187fe16ea009d21313a900462b6856f04e9003e0078ac10022491a007c02b0042003c00086c1139a020c6dc80930cd238d40098a2701ea28e43378697058602741cf9155077a0eec42c8bdb00d64c9c095899f0d4a061444d8b41099a02b40a7409d8056008400780010d8228e44e682c3010636e404986690026289c07a8a2f0166167c015800f00021b045088db9012619a451786451472242c04e89b705fa042a04ec1a1013902ce71a834b0ce2191434a86a111422aac2d683d1073a455c2fe8165060d0276015800f00021b0451c82c30d4a00ac00780010d82284451c82c31b72024c3348e350026289c07a8a2f02a219144858695113622845e28aab055216b404e8eeb016a210c50140218056003c00086c1139a0c246dc80930ce219a40ed8013144e28bc51c86450d2a02cc05b80dd215209240109143136e06842eb814a81bb020c00780931b7200043608669145e191434b869508820e741e883ed1b0a284205bc02b001e000436080b30106024c6dc8669145e28e43228695016e42a4220839d0d3e0f4459a40b78056003c00086c1061236e40498671010619a40ed89cd145e28e471a86450d2a2784124802122861e2c4db81a107a23bac99e80df22ad02ce041800f00021b040098a27077a2f0204ec6950b5e16b473781cf12cd004e00980930bee182408186950216371444d839f15d1004e0418013001e36e404981030ce20e1c8ab802b001e00043608db9012619a45178a390c8a042c4e688990586304406e80b30d4d004e04e800f1b72024c0818e350696000436080c702ca020c18385fd02160e7444c80131822037204ec103013a04140078db9012619c404182f9070e181422090a90246455c05b41238056003c6dc80931c6a0d2c0b69168820b003c00086c11399027600780010d820272081c57d001e00043608db9012619a432283d116b22aac450810a81c3155461e40b78056003c00086c1142236e40498669145e28e4322890b0d2e1a543528d850d4e22641f189210e61004e015800f00021b0451c89cd05860e7c6dc80930cd228bc71a81510ce2191448586970dee455c27880df133e0b3c99388a11406358c55584fb020627cc09980128127042c070800f1b72024c041860104563b342ff848d0aba058c1a5839b00021b0405b8a2f0b76450417c81d7040607fc1bd8104816f00ac0708093001e36e4041860104563b3434b80010d8228e450888991822138c70c8a6911422aac44d85ff091a15740a8821f070e02dc513890b0d2a2bfc4e680d71242487c161863d12ce06ac0cf410b8056003c00086c122ed039e30084a10bfd038600780e10e0236e2070c09325d102de049860105fe003c6dc8701016e003c0498601045617fc6dc848d1d9a15741a58104816f003c0498601045636e40708ecd016d03860078d151b7102de015800f00021b045088a391b72024c30085ff139a0b0c1a1848d0aba45543518899182234ac4cf82f90b3e165c12182091275024e0078db900021b0405b80f501c202ac1a1862f1f92039c115809324a616440a284d91781039e01589cd14723b348f08a1107a2386440e88a31b290386015800f1b72039c0704101a32a4782070c02b001e00043608a111b7202dc07a8a3913c22f64742802b00021b0451c86a1113230448f083d11c3102de015800f00021b0451c8a270c122734080812301c2009408582c30056003c00086c114721a84015869511362ee42c3800f00021b0451c85891146213444c8c1114d222840a88a1112161a5c05b8e191d5e3fb4230821501ae28fc0d581b30f863eec13a40b79556358c1a78db721a23fc43a087e506760ac405b82b281c3003c00086c10c1227340708593010e08ac5419164824700ac070800f00021b045138a391b721a549398aa3004a08ac388834f02622d1c51782c3052a1a8413e8899037e29a435382b50562056449241018c12003c00086c1139a03846dc808b02023b3438041018056182400780010d82273451c8a270d2a04047298586820300ac304800f00021b044e68a39144e1a540808e530b110406304810b00560d3c00780010d8228440458089139a28e4513890b1b721a5c34f88a11132228c6b18aab1822213470c87451d5e11841e88101145e02ac2dd8c0503ba17444f984a71f7608d2080ca11139a242c2aa81008217003c00086c10c1227340708db9020b00ac6d241018356115a07ec02b078d0386015800f00021b0451c8a271b7236dc2f2869506520d241a58343004a278423a82c91b8e2ca402d88a1113206546b18a691efe0acc07e8a1101b2038403c887b0f3e46240e940fd805636e4073c71124e503860158a391b8e2264534890b16aa29ba06eceaf142102de00086c114223fb4059c90b0d2e284457f892080b7) (ReplayFast.packedGroup 6 0xa6a03dc04700f60e3a0f1c957072501ee101815b1ffe01ec0c580470402010420382bb03c6097c12d89bf0a124fa41048e4306ca0d140d282810ba2271a1a2c705116a0efc14a834521f10d96023815b06ca0a0e4e382818d3e3284559889b114206ac30d8d63042d096e296804683c7062c15e828080f7011c0ca807b008e080410182bb0a12467c9f4884f04be0824063856b0d8e078c1c5822083c722d41df8295068a2d4c1bd41958a5a094a0b4c5b3138d0476096800082373ffc101811b0312080404484ad0082119c08e816903c6094a08ec2531ffe137408e921907ed047612982bb08b6045a08dc46704a63ffc15d84dd04b604742438283032a09dc29682490b42046c7204283823a121c129849908ce096c1008fff00822f4c12982bb0a5a159c0b9942f04910476129846704b608047ff82030576137425584ad004a15740348041052a0a0c7da8423023a116e2d083f78a5a0922141c4ad095611b423782010bae165a12dc4dd2432078e2968000838712e43629159112a48048c98f671a8d033e053822903863aac06786a311322ce40e38e5903e9071e30481ae819f08a40e180a71d561a8c4508d631556071c51b8a0d1456266c4d9930119c2096c80d868b1d060a0c06741c79d561a8c44c8b39038e28c4361904c838f3aac0e3865925ad071e35088a317624b1c4508aab1ac615c476d89b91426268412d901b0b5e3384345920d019e078c5c841c3814e08a40c881650642037408281250326021432383191cfe35dc9c588c70386071c0f1876f199e33840678b908453029c1e185d7200e3e4411484d1192602b42ce81a107ee116c0b28105024a11dc8cf80850d862fcc8264477831e109402384b9008632d482e814688b70fdc64983c30bae16740d080ad16450fde7c88fff1f220414160815a8453029c7c88c931f560fdc0fa85d70786210c446846b045214c400043f7808e003c803847708f611f422d84b9141a0fdc3509237113511f6053868c88b711ec23b90071f22011c007845b199228344cd86a101a2226452388e114d2472a23dc0a7200e3e44023816501ba041409284b902b60344389882d1d5d11de7c88fff020a0b0422dc0431edd115e4a08402886b0fec1ce42cb89ca0dfa0f8c039059607c214dc29b01050fce16081048643059430483f3016610d4042845701ba15c41f5814b0c8e11dc8cf818f064204c40ad83c301ba210c2cf81930342428a190c4570c120fcc0598435010a0fac0a5847702ca03742b880470d8e116c7fe8ef90dba136419080c088ef10d4226808488b71764092445787d6052c1f980b30c12115c2e585970dba1dfc8504457886a02141f5814b07e602cc304844d08a31b7485083c524f51136023852d0215112e37081ae88930cec1a544478a7e052a222d30d0249110e0c980dd02b6072401581650d8608046304435886a0fac0a5443da32a377a21ac4350c1234ca21dc0dd02ca064c21cd2ab02b510d61f5814b07e602cc3708425830a4202210c131014e0372207c309061e1b740a544038c22183c496409396722e34049433b86760c7c01243ff8a122ea20bfc17f02f230221f9c57d07e50fe668c89dc87ef28343068a1087e7059430580b287db28343058a0885d30ba44cf43eb8c1a05921f3ca11029635ac50143e5a1be45021ecce1909720f644828dbd211e2ddc7b38f7687b3386424f84a507ce200c1eac53312610f3e3638302879b031c57643c9894e241423e864b19190e662978398821b1844307817f1a0e24c408643c79486020a1ddc6a9114621345ff8179094e2414023852f114a1cbc44c8c111142358c3708e1907ae0ebe0ec8a7710f6099c8e443a991ca0ea201ac4a717fe00d44828179075d0ee63298651177e24d43fc8005193e18843408288875f24d41d4cb7719150e8e2cb859f0bae090a1cdc4b925250e562538691072a0f6401a43998a6629fa1cac4a70472423c209840d201643145ff4035894e159c2978034810302042d94393895200921c4c0d712890e1661d889886e3036461a40118d320042169c67305a50db637991e086d714642b0435f8a3211421aec51908990d5628c855a800314a4000434d8a4a00021a5c52700010d2622280008683148c000412d825a0002097c12f00010cee2a88000864f1124000431f8a9a0002182c44b00010c062218000807b1b2c0078a58802b005401e42ff8c8e340217cc32f183d000e001892a85eb0b0c87a405f866a017a179d17307450bc632491c085df22745fe42ed81b2115a175c5631de90ba68c3814a85cf003c46042df95ee052a16ecb4702950b4e04585dc802f005c26d40ef87121f0a067c0ef019d0b3e2eb8b2c85931b1433d401b80362aba15fc50907a9006600c874e84f309e489142bd8bae307214dc5c9157d0a1e5be819084430884092427da7ea059213bd2dd0261097e88480b284a7385c085425186062772126c69f1c82226c44c88a30a8a150c5b58b39109a23b444a91151299045625381830f061e1439b803b093610544a584610ca60452124c52b0001090698080dd02ca02cc73f86c319fe2b4a11ad0ff026108a6007814b0cb628ba015c02b1ef9087e01582ce841700ac3a9420980560902101c02b255108060158c4283ff00ac35840498056012207cc02b01f107ee0158fbc83d7)) (q (ReplayFast.packedGroup 6 0x327c2c49299035613b422a42c18e4e231465242ad84060804018801b04be098c0c6809514be0afc129852d04ed0a6e36186c502ca09dc52f409583721744014809502490a5629f8bb916d61c9c31486d10a86151425d8057053a1ffc1d6858c812b052c810800f080e06443048095052a2ee45b586290da214fc2a1854500ae0a743ff8e06852b1a6441688c5171637ec374905312720ab44028fd309d1025631d814b001e010430482bb0a7e042c284829510fe23143728645012a087413f82970d26190c24c847108610a565dc8b6b08bd09de0968083060a00020abc1d524b905362538d5d0d3e09b432b889b0a8a150c5b58a7b046e1b4200dc0310586006a090c04108de0a6a062c50300820e3c0908025018a0534493401b84ee063401882c1020a006c304820104060aec1c98157059606240c580251f920a5410483ab0296003c368830909ca0df2165c39304ee055c0a5800f0036182410182bb06fe23145b586d106120b2a1bfc39304ee055c0c6801b04060aec272837f06363f2465282088727006c1c984e504050e4e13b818d0c5a08241018031058204145ba818b048a0c9430482bb06f609fc73587c0871f037c281884e84ef080c13b83448037080c00d827706df00c416183458496052a13bcb75064a36fa00dc57d0c1200c410082030576063413182c1020a09dc09885d71f22094c223862d16ea0824122818b0d860b3c0928ca50962431c46388c51766031c06b853d10463cbc20e801b208d0b3e020808b00520fc428180dd14da2b842178ea704fe168424c84830d1e0924105887e84ef098c13b8fc90c5a052c2988327023909de13184a700620b040c8818d0c1208040ee8203069e0aec10482450d8604540a5854504ee1b0c65288c51192150c5b58d6311da29ec3474277894e064403983350dce2314465854316d621344768552822b1b0c25381050c122dd40c5811522c61b9a103c1250e8a081a08ac6370c12045413f8a710d1d098e161803084430c9c1a6411586524f8a03dc4e506f500c603d803104ee056c16d8203069e045434f8899167208840c68de90412098c4e6829f8c5a06ba131c6bd02350886023838f00f6467c10141e3825a0d2a08ac07b03c600c413b815b05b6238c10081dd04060d3c34f84a7114222644518d6317862ce44268bff027605540c18115233e1e144e3818d0e6e172c652803b0412105431691a283c700c413b815b05b6080c1a7800f139a046e0ad88e30a620934732407b82b6046c0c6807b006209dc12f82db11c6080c15d869f11322ce40b481e3001e1ba20b4c32902d1078e0ad803104ee1a7c44c8b390236063403d825f1ffe37a4104815b0d3e226459c9121114621344508bc311362ee44718bff248605cc09a89bf012e453a0b4c69f114621344508d63094e0d3c5ff8173027605541bd827f04da1a44310861f0cae180a08dc07b0406092c6df89cc812f04b421f407b8612056c12f807b063a080a03dc00f139a187469f86d08063056c7ff820104060aec020803100f6271c2e8811b068a0dbc04b411b82b63ffc100807b138e17440188203057a029c6ed808f864a1cea03dc03102b63ffc03d8203011e097c7c882530a7e0c744e6408f8b4615f418e8baa8063056c7ff807b031a08040208203006205cc0c4818b023600a428189c70c9e023c12f856902d20e7c6a083d103c610a20b4c07b02b63ffc100811b0052080c01881890316271c0c6864f011e2eac12f822102d226fa110c15b1ffe080408d8029138e080c0188189031601ec0c6864f011e097c2b488e3238e2acc2a0829f03562ddc4b0882083c7126470441698c82390c559408f9ffe140c100804104060aec2eb82cf20da023c1e88025052a086c7cb869e8237080c0ad8fff0062062c0c4820100820aec0b482bd0bae0b3c03581e3023505a60ad8fff0442080c018818902e601ec0c68201069e097c34f88a11132228c5558b39109a32942b38209093e05a40ad864f1c0a098c741403182b601ec0c68203069e0d144e3864f0726097c2b4803104421a7c74188a111322aac59c8e050cc6098e39286ec8063098c0ad8fff0402010415d8503024200c480180c480630aec0ad8fff0402010428181210406213c03d834507262eac131818d006201ac9448329018a19041048bd110c900c61d9803087270d14131815b1ffe080402082030576175c16789270236140c427808f23a9046e10085d702b601ec0c689c70c9e3ffc02082211f22196c9e9811b0d2a32b46c2434582b63ffc10080290442080c34f889918220d141e88d0909ce1424827434582b63ffc10080290ba2010415d83450a124684044929a868b056c7ff820100521a7c44c8c110442174402082bb04a64f4c08d83931e59098e0ad8fff0402010410182bb057e094c1a2869f1132304413185d1005208849e98d0902363cb41e883938856031c1cf90e30839098e03d815b1ffe080c10082bf031a097c34f88a3109a226459c88a11556358c44d8bb90266010416d88e3069e0aec4e38e630c9e51945f48e051e4a0f441c982211d061bb40ac82630c050e4e28181210b420004566846708510d161a289c702b63ffc1018201057e094c03d818d0d3e226459c8e7f0a7e082472589cc86cb0c9c2ff434582b63ffc1018201057e010401482210236) (q (ReplayFast.packedGroup 6 0x15c40d786370166327c67685891c0a4e2c0f48193034206fc13f804105ca084a131c047194a02120e7c0dd0bca0c845dd808505fe098a033c067039e059418e914e839f073c131c3ff0261097e1608084839f073c0d280b2839f467c31b81ae834b3c2404fcbbb0109006e0d2831d2242069437084c50dba182437486ed1bd2027c34a86970036101c11792270b46029c4788e01298a097c272831f039d097e36e80910682020c129c3b51b2d02460008ac7060d006e04f91210dba0694262801b012208be8a7811d060a0dd2048c6e90d2a37a43768609069e489ca6489031dd2168c478869f1c8209b444d88a1113205cc09d827f17722f0c534837b0576272432b826f05660ac414c894b01da02443fc84150b1211843ea409fa2420d3436e846b0c120d2c37086cb098a1ba43768de90d2a1a5c0968b75229e01aca629301045e168c478809f080e36ac0e7ca0d0d3e226c44c8bb91822161c270846101dd027e48194c90d3e390444d813b17724ebc04f401b865244840d2815d069e1b8437486ed1bd21a540d7831d09ca182400d831f091a04743518b75229e228444c94c52992240c77489c9141a2aac53485d5193209b404882b0834b1b84006c1850db20c24101800d23f50576272833f02ba04ac26a8fab06961234000415d86760d341a48082822302147d0864502ca1b0c8f491ad020a1d240d0935f02b502c673b84f0812b0cd433281cf098501660d985888063098c0188111010900c613180950296003c01884070322016410086e101620c84122815d04be06e40fd8029024a370414a88c482bb098c058809502960804018822904a5031616780c48163098c04a814b0dc200c402c8201016200a428181b91ede094a058c263012a052c3708059040200c402080b104060aec1a285091f2206e42e88957034a14c40ca834b02ba00921a2c263012a052c129c53f04a50256101809501621c140d74095840602c462a4031812a00c405881ae8413150429e83170e461f6a04ac0950061063611586710c01039e76686f721e500c61b7818d04c6052c007803101620164101834f0402082407381248597191412282b98bfe0ab6182808281cf052c00781910a8a14fc2a1853102160ab449888ed11662ce465286e502ca191432780dd226a039c22442ad8262129c0a5800f055623246b182ad0c8a0914327829901ba054489a836500490ab627f905b1d9202ca14cc65705310aae0c38dfb05321b9214dc1871bf61b9432a894a841304c40c880e903ba151425382090ace211c4228b6b16723d0452988ed030e0972104c4a7041222cc43e880911da150c498873f0a7e2fec39a87b70ff601cc01d828f0faa1874645420996723d0452981871295065633583648163006c02c4087873e3be202cc0311ffe0fca00dc0b109ba06540c6801b00b2098c09880e904be182410081dd04060a6c34c8087094e0824320825303d212d48d885870c9e195442e8b0d199a10541f4803b10021cca104c26300b204c40ca818d0c120824122829d94e23232043c0b1032a006c131808704010a6e05881950036098c100829b010f052c043853f09fe042a14dc26300b204c410182010062006c0ca818d0162129c074860903ba0a6c156829d101621fc4628c8d1bf6195412289350c821ccc0f493c6853b080c1318195031a0a6c058801b00b204c412f86090e4e07ec320825303d20a72043c14b0c7606e404382ab004a07542888e7a8557022c1fe82ab09e1021e04380df09e60aae298833a853b2ee45a090c91e8d093e06c80d7009102c61018263032a06341a7820103ba00c400d825f00b20494058829b0262064430482ad05860a7419b8dfb01b2231c4648db30e92334c6098d630572374c165864f03a61e6c3cc824f0f6a1a4c1478091046e16241558f8112b90b2e304824f0d110b0e24e86551a222e2a156c29b0c12195c8b18186853b080c1318195031a0d3c10081dd0062006c12f8059024a02c414d819101d2182449a893d0eb61ed41278291053a12c425d84bd128a06ac2c4885510be2ee459c8b5710fe1a4c1c0823700a24f54155429d8eae1d6454c8d63118e162434981b307010a46074893d024a06441a7869903f6257452f80d70266252c12bc1251032159a127c26300b2129c09840b182620644304800f0296093c59c8c111bf62e2c0c3893d01620a740d58a9d1172095c3ac84bb097a012212bc6990ffa2572058c00f171624d43da893d029604c40c8860901620a442c78313062a2ee41c0893110fe128c34940b18296003c09880e90c120e9c1d080b100a218a44a5876c816324d40c8892d062a2a7445c8db30e921624155856f032224d402480b11259093e42a88b310fa18a4368829d062a163c1d389310ee6322c3db8657051d06561318111808e044404acbbb0405016604a804700b2006c31d8203032a36fc1ff8b5280b30aec1018095049e1c1452f80590316344a127c263068a0252088c531029502560c6840704c6006c12f86090062080410182bb012a0a6c1568209048a38040fd82c1049e12cc25c81252096329401488c7118a232406e8ccf0c36358c088424f8082182412b810b0a120ffc268806b073e0a5c1278e57043a084c42a85d1037e2b9c70280dc84af101c0c884b1096e12d4092802901ba0c6412b8bb90c36) (ReplayFast.packedGroup 6 0xbba0b0c4b902c1045e006812704061a8c44d8bc501b22c4402386c70d2a004444c8c111d5e12e427088a3109a29a44508aab1772101c26289dd14560f840708116824f003402380d90d8e1a5410186a31132304425c84e107a20044534889b178a01fc51189dd04e214cc4e48a23008e12e45dc8c512672142441e89b30ba2010437a929b073e11d42c3827d0c3e2d1206cc00d0406011c351889918223abc44d8bb901b2303409389d91442226460884b914d2226c4e2829318a2035c53a8726824f003406c82030d46226c00888991822049c02384b90e4e15a40b0c9c72676054e284838e824f003402384b904061a8c113889a822f2724721828281b3080c35188991822003402384b909c20f440088eaf14d2226c20385a300fe2e1c06c89d9144614cc25c87f5138a314406b811397661004202871b0a421dec09340d9808e12e412886a311362f1413880471146213429984b920f622646088eaf170e168c4508d63080e008c181856d13920f6404182751366114c1b7407f9d0a19a48a08c4503ad004600680470dc213140088191031e04c40598125094e12e40a980dd1d0a00c403f86950d8e020c0ad83870226159c12b8e911092212c42880d701b236cc3a48c131ac61cbc09b84e117ae0f5c024887b0472000a089c0470d8e05943348ecf02b6020c092817303020414318811320a20e5c2ff898709b1044e3349141034e16ec0df81d7040a37c40638117099e02fc089839c82a712e42538f7b07b615a46f5882d1b0a14bc5dc86530ca251940bf407f808e049425c80b30322056c03f8849109621446698c130eb241f46b1872f18a23abc270900901ae0f5c4ae89410092098c3e483a880ff168c02384b9094e02cc0c886e1098a14bc7dd856702f2060403f85e501060e1c0b083d702a61f446698d630fde0eba0b0c4b9094e386465f88311ac62f0c20684130afe2b446454153808e12e41e883d7228206fc8b682b504c60d4c06b895d16f22ad203fcfbb03220c840fd8759067a32fa008c00d008e1b2c10186a1113622644518bb9178a30444268011162201fc4ec89d513a21324757900917fe3eec0d5806080ff080c00686a111362f140088b11008e1b1c03f89eb14120e6c1dd407f84060034350889b178a004458880470d8e1a54451884d113229a44508bc31ac62ee4138807f13ce31dc506852f094e2ffc0748533051205e439f893110021cdc0b0815314162efc1ca4153810627041c3815282c31034209839f007610b426c41538b460f441f49141090206fc116869080ff1a8444d8bc504e2228c4268899182229a44508aab1772011c2628e191d5e14cc1e880a313de01fc4f683e1137a038662880d70772038203fc0472282020c4de81bf070e34ac62880d722da2ad4195835300fd04de30f8c788023080c00686a11146213444c8c111136011c00889d913aa274425c8eaf20122ffc7dd907b00c3054c4ea88e702c226ec07480d704c2060a008c203001a004447d89eb01462822008c00d04061a8444d8bb90022303403040a3808e1a84451884d0a6622646088eaf1c3222846b1839b0219018635088a3109a226453488a11556226c5e2804700c2279c4e08a0b0a5e2ffc13882ff052605fa030c0470972008c1818569077627b2008c00d04061a8444d88a3109a22846b187f5178a011c262828700c200444f38c77138214bc2538bff04e203a4196832b000614cc1a98357006a24b439f91f50d2211fc3bb877901461482008c2870b461a84451884d113230444508d6311362f1402384b90a6604dc1388727009e14bc0084061850e1a84452872f1146213444c8c1114d222846b18047098a01840ec89e7138214bc5ff820b06120d6436e8609212507662d180471c320f4409b9141037e45b40274137808e3abc70c84b9050e043418189ee821b011c2978bff07760f5c0ec8153021900ae1828252801b07fc1d0800d026e0dac0c7816503f60d341bf88c7119a1d24669872f02ca1b0c190818f032200c40e8815b00c234b42e18fe121fa031c2608b1b01ba00ac0e6800925710dfe3618c1702b50d3627d834d06fd04de1b5800d024a063c1a681051b4e056a003c007072204da1bfd00306fe13521b5c3a106d50d361ff90a106990dae10186a311322ce49c686c31e42006a045c08b06d50e860c28d64800304ac7d5800109a10e4e096800109b2134405f812a801b06140ff8d65001a04c40598f0902c90b567d982d523e90d8e2fc822b06c50e3e1ff8c9d279d0dfe7d5800086eb2cf41ba40c19c0203021bec6a91132304494789f514260f5c70c416193761a8c65b816086f72cc42c7436f84a61744a61835e86cb266c0a38a0c8003000478d834a869b061436c434993a227741fc89db0c8e3572044c43506be02242468d9e806f27ac01b8bfe868b28344e08341865e37a2010d18f0cd200820b5c16b09e50c7e98d809c85ff15a43288b2a859f1b1477b42bb9a920ace1e2926e852b1b840e3427d8642288c12d861f0c42240c39f875f069e1a7c452872f113229a44e4827d06562f5c0c0829509be02f214ac2d5250e182463991f484c70cac1ef420b85aa229439780610df907a60c781650642037408281310c8e34820e7c6c301ba179498081cf0dca231410580dd0bca0c84023808504c6231c6678db3039e))))) (q (q (q (ReplayFast.packedGroup 6 0x2772009c0430026276c10189d10d46226c5e2800d094e199c304804a8027080c02189d1001a02fc02189dd008a011c101800d0026020c13d82d3122218dc1af40138086011402386c704061a8c451884d113230444ea90091d5e3eec5ff80130af20182010c6690c02463c01090510b960f92021c203001a02fc00680450086080c80386a3114222644518aab1762304411480a70786011c7b784d90a1202b4065806f06ca4aac50581471331010e0068203017e0034101804501b2010c13d404b80961b72021c0470086182447589ed13de303c96886c70ae2199c44d88a1094a186c6b18aab035202dc53c404396ea04cc30486a3114222644518d631822213407b80a11ffa47ec351889b178a136405684d11df2010c154823b11462ec4963884d113229a44508d63008e043414984a70cc20422086c6a3114621344508d6311fe28ac2538c8d05b2424c325828b021314bc03240a19416028450640f7808e3dec7578e1911fe043206cc203001a09ec043c045010e003206ac103203902fe316827a816f18245ba85ed026642443d6892c810f2dd431b804701060ef41698b3d09b20d7c05f8435025501fe05780c901ed012e1848108808b1094006403f8ad20e5432984a7026e0bfc0324037897e130465083b122e2182c0d582d912821fdc01a8004802301142b483e305da0e2c7578df1105a20c441a8c130b562ee45e28d631b522124792946512e205fc16b400d802223f40068011007e021c01b84ff193a3be40258b93072e155c936404b89fe012c27886f7148501960bf8566808b15545568292806f0034008803f010e02dc01b8131094e063c022810502c6060403f815b016603740328609192a21243d280d50326072414681f081ab523478186dc80cb03742b48ced0b1231040c9403f806e04c400680b3031e0644023832102ca07ec363803f01ba191c64680650062056c440887f1ac606cc0d5875719a6186c3bc82930bda1ec4111403f806e0034059818f026205945bf819303f60c84008803f09fe013433a8156807f063c0988b7f0326129c022810502c606046908645154600fc03fd0e510b900fe0c084a70b1206842b3884b1ac6322c13f8213043a07542dc8ecd243900de00888fd007e00da03ec1ab042d00de00682030d42226c5dc807f181a228c42688a11786358c008804713b227ac510839519a2036401b403f801a080c350889b177201fc60688a3109a22845558011008e00fc4e889db069215a417f946501b204dc4c689bb0aaa14cc498893d02ee2ffa01fc07f04060044006804701aa0364262803f00f9036627f8676807f1a8444d8bb9181a228c42688a115562f0c6b18ba5249204dc06c803f1455035600682030d42226c5dc807f181a229439788a3109a226453488a115562f1402380d5137a263c4f682710aaa038206ac6a111362ee460688a3109a22845558bc31ac6011c06a89c701b30e5417f86530069035635088a3109a22845558d6301aa0bfc2aa803481ab1a84451884d0dc501f64f7807d050227b203fc203001a1a84451884d113229a44508bc311362f14008804700fe27144ec89eb094e00dc27f8bff0a5e135426880ad073e0aa48fa841504760d4c86281e122d901fe006801104061a8444c8a69008e0a1c03f89d11376129c06a866901060fec17b91a503fa027206ac6a1113229a444d8bb913ba0fe465083cf1aa6260c0dd826d03561de431e82c480ff0044006807f010f19a40418aa307f60bdc8d2809d03aa3b3475484ff1b3d01fe00682030022011c262807f01aa27bc043917081ab1a8444d8bc504e2228c42688a11786129c5ff852f1ff63be4056839f082218e203fc2870d42226c023807f13de45c465080d5079d01fe35088a3109a01fc2b58e5e80ff0a1c35088a3109a22846b1889b17722e9409b8e5f007f182c1e44011806200fc00681250166063c0088407008e131403f80dd01b2049c0ad84b9105a13841f08b011d5e1f342b48191080e13145b182931a560bb4131810503561fe42848c9d000a2cfc36e4127898a00340088407007e049403f80d9016603740ad8bb928ca063c2b48047097206440938e191b0a20d432986511b52314449e852f07a9049e5dc9465031e064402383e3024e054c0824127897232d4068852f0a6620d44968da912e1036605980dd0ad2011c25c832102ca1b1c389875720fe218c43f8a9910e60d440f5407f816601fc0b281fb008e1b1c09284b902b60e2c65f888b01a20f440c981050ba22ebc37a403f8022101c0068047098a080c351889b1142226445188a5178a2aac534884d0e5e00fc4ea8a0904e2036403f8a0b138223cc14980e102a6264a070c18101c2159c5f386850ac9045e0d591c681c30604299856705ae252423c86f881b3283436380d880ff2c7403f40d9941223cc5dc8f3b141a48e43938ca101ab100400284c10356002a01fc00d0022080c35188991822011c06c86c7007e288c4e28d2b02a6265a01fc117001a049c10186a311362f1406c8b111132304402384b909c2004475788a115562ee43658161007e13244dd81ab0aaa0bb201fc2030d462264608800d008e12e427083e11602226c5e28b110d2a3abc451884d176229a44508aab1772101c262853304e20384021883d1e0206ac06a861f16ee00fc4a08f81071e) (ReplayFast.packedGroup 6 0x6410186a3113622846b18aab178a2c4403989ff00eb0c24725407393fa1c4c2008647255613040d48e6f0a5e072a00cc013008e14b400c40658d46226453488a11ac6226c5a08215008a083201bc4650c560c2c407403389661a8c44d8bb30d46226c2008b4115f614e42598899182229a44508d63006625040328403042900ce25980b523ea14d41858274803300340098003008e26fc01b803313fe14cc00c40338006004c006862d0cd2463c7d092cb1a92024a00cc9bf13a6080c35188a3109a011c00c808305a60fec019815102f24d645ff85c913c900ce34c80470d8e23bc35188a3109a226453488a11ac6226c30d87f500e6127c21b864b0a3a159c0d486910bea00cc1ab819b056101ce47780470d462294397889914d222846b1852f073202342b2826d0d22184431e817e803326fc10186a31136100436389d311de2294397889914d2168c5d9801900e60cb4626810705620a340698322803323bc351889b0d8e1c9c451884d1142358c5e280750a5e127c3258567212a423c348801906b20a9203ac6a311361b1c39386a3114a1cbc4508d630732159413685e70d21019638d89411272100c7bf405b830201fc5eb871b1272127c2b34037802600344e988ef04061a8c44c8c1114d2226c3fa80030b46011c3708d5513ee14cc0518c511d5e13844f280d707a217242dd866913fe1b1c08940118022004a017c1cd044a067a001c01300060046006844c8007004c00680370406011c143802f0a5a274c4df89fb10ae27f429986a31146213444d8bb91142358c5e18aab178a036401f889914d20a4c452872f275e24b407088010006004402d8075189a0194342868701421e2a02dc931114621344508d6312922efc348856706ae0d6410540118d46226460880111c3100be023852d00b5005e00b802f0551016e33482030d46228c4268899182222845bd8d63050e274c4df89fb016e27dc551808700b60ca47478ecd01060bdc1fd831e80b719a4938805a816f19a40238e1907a245042dd81bf016e016c2e8832b13ca0f5c01a40878b66021c05f40378026011c29682030026011c00688ef13fe274c4fd80db0d4622844518d63109a00da06dc9ff13f61b1c2b58a4681b306cc1858c3081432f5464f40938c5a18042ff824325963e6a009c3a10025021e0df80b680270614840801302ca028406e81ff0d860914190800d0216063c05992f30632024c26e8087118e23144648db3199e186c6b18e571a0629e4a5981a917aa200c3d790908127059406e85711cfe024c46240a1802607fc05080d9048a021c4638cd31192358c190818f195e32340c98131160a00a47d081d102b606fc13c889d079a0ada06cc0871192358c4638c1303fe004c0b2824506420034085818f024a12c42a0819103520b6434489490e8a056a050c1ff00260594122800d0216063c0c881fb01664bcc0988087118e23144648d63287a064c049802915520412049c6c302163d440924087802605940ff82450141004e212801280c31b1482640138d3e004c0ff8899167201847d9904c80c3080c0ff80132602226c5dc8c0d11322ce408087e1144628aca328bc5174a3cac91383330662252480940438c362ee439684552531004e0c29081035e0184006860903fe021c02182030d46226459c801303fe024c3f089dc8127228c5d88899167222845e1889b178a2ee40ee91730fc2024c09a8a7313de00a44cd4093978a09c48de91c317162542030c185210204040c281ff001a049c36f820306124284351845311322ce408682030d46226459c810903fe226c5e282a3114a1cbc6088a691682168c06c83ed068e12c4796854101ee04bc049827116ee018416a8763016a036a049c6c30c2e024c496412f854630c42e18f8301ae06c40d583dc824f0404006860901b104366528a22821307fc79e8fb30dc903660ff803101b21a8c44d88a111322ee45e28d63167229a40098345096214f42a08271194a08544e48a5312fd04060ff800d008503de05c8efb0af6186206cc9d31f6627744ec89d5055e26ea065c2851c5e15d41bc871a817f0fd42e240b79352497c87340a183a2368a043c087031e059405982f10325021e9318ead0086226c44c8bb9178a2ce465289dd144626cc9b3827112b606c481783a50ade005c154406196723e3c8de91c31689010e02189fe808b18f443d40278962009a012c025025e0d2a010c0210dba0bec1a5404384063312010c1e316e9004e4ec8a2314520d044e2400d801a004c0c7804500420f0c021862d1f360e8c42181a10c02064c3228e35033a05440ad884303260a3405380dd032207240f687a30f421e945e28a6911020a94204829302f61a42021c0a701ba0c840b2822903264dac4408ccf08710086009800d008a063c021862d0042018404183bd0b0a12b4a078e4b08824282030c0dd0262011c09284b9187220b44188bc51786103c6b0839f0b3e06840188d9309b100860c6866902020082021c01302ca0c84098800d0086037423181e9024a012e27f8ec88087003404384510b960e0c6a44013801a080c021801307861a84025862d1f36210c1d181a1134a180432289bb11362f1405389db11ce0bf415489d5015a02a2025c2030086003400980a713b61a844508aab13ba08a4a434013808600341018013017e)) (q (ReplayFast.packedGroup 6 0x226459c889b178a006c65280d313fd018604183fb24f2048c68f401b8146004c00080111d3e1a8c44c8b390d8a1b9432280931f8214b47c5400180223a7c00980b50036033c3518b3b003602d40088e9f0d4604ac44c8c1100c2000426a40618d8a1b943248de3139234ac506401b816a004474f801300364c04048405d96a2018200dc0b50022057c74f80130006029c35188a11132358c59c801b02ba000c18e8083035e017430491a5194a191469e401b80223a7c35188991672057c001801b059e0ca4322831d00ba49a205ac013002b32c400140118022036c0088015002608a409583750025004600a8031002601cc35188991672304405a80a30d8a004432d944a816b172c05180030d8a1b9432280f308e501ce316800310860aec0294015802a036c00a8073260200c40098091a00e1a8c45088991ac62ce465282951a7901ce00a8031000601cc351889b11322f1459c80d880e7004c2e5801500621a8c44c8b3900360ca403981b703de000c15d8b750b2a0c9426c8fab060d01ce1c1859c802b004c00a803100e601d60d080310d46226c5e2801300ea0a92039c01300e618b47cd945b0bae048c96593630bfe191424a8493059e02d427b40738006401c02940158b96516c0d0807518b9004e0398013111e288a009c073002603a4048803123a6226c5e28b1111322ce4001831d00de1b7465286091392256c34a8b8b00290246039801300621a8404887e113910246350889b1772226459c8003178a2c4404880e5069e1b2c0788695099206cc104918b038e161a078c6a111362f14588889916722e2c0c38dfb01e1024600182e5063a03a400d8ca502d208444f7407380e6271407f89af059a004c07b80910a5a27ea07fc073138a004c01880a300060244070c52d01c9024636280030c82282477b86a30cb6195c32a889911462ce46088a53109a0242039c031002601cc07b86a11132304459c8003069e1b149479121112a2e9c0ac8eaf1382190429689be80e7004c03980e101ef09dc07b40f1926a24f43eb80f081ef297c0d740f1978a34d44b28541004600644ae40e18d42226c5e28b111146213444c8c11167203a4362928f059e14b40c38dfb0c9e024400a89a88123000c18e80e9069e190436e8a5f0266020c108894b070e2ffc0e189e6802b1a8444c8b39030e22845bd8d6311362ee4001834f0d9637ec0d88411126a450c09e87d7062e08dc5bb805503e61a4c78f840b002901ce01886a111362f1444c80a30026000c29680e5162201ca012c33b004901ce6088b3900060b9418e80e900fe006c32086c502d21b7432d8a5f057e020c4f38387038501be3508899167232944d9401380e6474c44d8bb900de004c4e293811391004e03991d311362ee4037889916722f14001809101a6004a048c07323a6226c5dc806f11322ce45e28e9f021a006c1948003063a2c4407086dd194a1824700809113663c7c7d58c7481c30cdc19a86c5251e0b3c65282ab126a378c4d9841106ce0b1a037c06f0145021e1048bce80bb075c135814300b901be039806f1d3e4a3c34f889916721b1444a86e911462ec4963889b178a14b44fd89bf1352264492f82ab066e224c49a895d058d01be03f800300e6474c44c8c111672226c5dc84c5063a3a7c1a786c5251e1ba444a86dd0c120384043840700de262c4e09221174d01be36282ab00de1fe407189971a562822071c1b11e3e118470340e1800601cc47e80c9813a10f40294073819201cc06dc0310d46226459c889b178a000c06cc0e501a70a1c0188003069e1b2c652899b15ea336c11d8208819301cc00180e5016f14b405140258442009205ad0750491028e001831d04ee453a050c5d105d501ce03980a1035e38043f980828143000c18e822f00621a8c44c8c11167201cc36288fd0dca1914046864f141612e4a25408d81060fbc622407380e6000c029808d063a00c435188a3109a22645348b3911362ee4143834f035e453c304807f0d8a4a3c050898b137a006c720889502ee2e9a050d28f0d8a020c1fd8187062237ec49e92431dee19148d28715034e06fc0b98149056a13641cf80a3014203240b4898e81472ffc4f540a192ba161a046c0310d46226459c80878256000c18e807f0d8a1b9489083550c8a0ca476786dd0a26134426a914f0fd245841839019029212bc1cb80e302e20d8a03fc003063a08ba039c073025606bc06084d480e700c435188a3109a226459c88a11ac6000c18e81af0c1232947748d3d0036159c3229301065205cc20b4013802627ea036d0591b11016e2668be3016a292a00cc003069e1b2c05a91b9054e08ec18b401393fe039491d4011896603c2006c0d71d5d000e008800d0026011c07f8013008e14b400c800d13fa004c10186a311362f1458888a50e5e228c4268bb11132304453488a115562f0c6b180030afa011c4df829300e627fc316807f23ea0a9438c81a128b602340cc8f9b0ae6016c4c88087031a01b2043c533010d01b64df804713ee01b476683290e02191471a839501be279420c841f09e90236001800d0026011c2be801904061a8c44d88a11ac62aac451884d178a2c444df89fd00e627fc03f82a50342516c3168bc3154e023432283c6811b16bc1ca92a10bae2792043cb011a563e040ba407f8006003400980470afa) (q (ReplayFast.packedGroup 6 0x16e5dc8b410e4e14f42a0805a80e30004036c0b70215014e001806d11fa014a036c001000619040ad8031020a01cc0598085014204c405184a70d8a01ec02ccbb90002021436280710d321304000808500060c740d7914f0c1204cc036805905e501ee0018847118a159c37286e902e61914194831d082d01c600080850d8a2f143938001010a0644001834f0d960c740d7914f0c1204cc03687d912ba018c8378055062d01b615588c71192334c6b188e905323232031c95d126202bc0d982a8808b11746348c4b1d9a434a010cdaf0005000600080199776000a008c0730451000600c8001121e273c0188045146e0044038802113721a8444d88a1178a2aac9558a3100c6281403685c900f602b4087808780060c745ba818b025a053a03dc003069e1b2c154808923e901b60008019008a00440388021146e26e44e780310d42228455592ab1462018c5028003063a243c4fa86dd0d4222846b184a719be25d444c8a6911362f14001831d0c122dd46ae826d031604b4325814f015a0aa40ef871d12a1018e053806c804300440008045146e00c44e78019121e000c1a781dd05ca021c50286a31142358c555802114624b5c32e8a79037e01ec4fa85d70082086410d81a104fe450c031868a80f7129c87f8fb70472150453d40218006004403880190b9601ec15e873b011e1b74090811d091a008203dc00113ea129c03880190006004417281af00060c743048b7504da062c08e802104fe123403d4087802201c40228019045201b2038c01101d200040228a37139e00c400c890f00060d3c36586c70c7e01c44dc86a10136226c45088991146284c2008d631556304442684b91d5e035c3a292ab176628c44a280a7027227d444f8fb717fe3eec5fd40718002011451b89cf00620064487822913ea1a7c44d88a11132228c5558a69109a01c451892d70e2619746818e6f17fe13041378b2e80e3000402280190452273c51b801101d200c44fa869f1146213444c8c1100060d3c365809b0576284c1be860909722ffc7dd8d5d0e8a19344a540118002011451b89cf0032243c001834f0d96268469c889b11422f146b18aab002201c44dc815f255628c40be89f5094e0b8c66f839f0122021c502409180060c740ae86dd09b22dd47d5814904d20c1a038c001134234e44508aab11362f145a08045139e00642be890f03ba02445028bcf26be068411d807114624b5c737853d036a1e542a0874280e3268450280b902fa172c09180710b3a02c41cf8b02812300440008045146e00c400c822913ea129c0488a31038e199a048c0190452000c15d8b7501220e4a008c001134234e444c8c1111422aac0228a37139e0064695852d1426281404989b9255628c404183bd0021024e0008d39113614b450289cf008a28dc20088a1155600c400c890f045227d42538533012628c496b87130cce39bc26084568127000402280191a7214b450289cf113230446958a130b96123c048c019000208a44fa86091aba19148ca836c808b0a7c00cc0011452243c4e78031037a226c44c8bb914d2011451b844f0c16352c0488019145228dc1cf8bb91aa6182c5e2890f00060d3c26891fb0a1227d41d38141002502460008a29008a28dc0de889b1772182c6a58031089e243c0488019940a15045dc8c6b13062f1439189730fb60062048c001008a00c4227839f032e030426c405d8a5e314c1e74045800228a402e80a3000218fc00080451372104401881bd11362f140d882a5027a03a444c8c111772243c001834f0d9613143208a13099212e47c0802320f602f42b68468808b000431f800305ca03a42f28001037a228c4268899182229a44508d63139e00c41a78ec70c82284c75780c7008a0afc2848041023e0dcc8a74045942612e43a2890f13ea0df42538f7b1f762ffc297804504722fea02ec0a30002268451481bd11323044534889b178a00c44e78d2b0a5a284c502805d137201d427d88d91bca28c203ac0c9000501760008a1303ba01d4050805d01f101d6514852f121e000c1a789f50a66004c30486dd032e4064691405d8c12006e69980028027129c6ae826d0c7a395453d400180622d44001831d00ba01d405a803100360004009834f0d9606bc5ba8ca5031604b448189b313fe053c35080ad113647d45e282a9011306b4104407580360004001801300ea01042eb82e5016a00c418e9081035e2dd4351818b025a226c493814f178a02b415481a1043a0da48ee407580060174072831d00621a8c44c8b39050e02d400d800100260d3c36581af0c122dd4652818b025a3ba40a7826d015a47d411b820880bb00040098f910036004c02e800100db06bc7648b7509fe0e4a02ec00300e6392c5a983c506021baa00dc06d00360174009807501121b1432d92ba811318b42e48fc110f2516c33583c1076e090c1ae860480eb024c3228d8880bb0174036c01b0a5a01b202ec0130c5a017401880130c5a006c36286a311322ce437286450bfe4b2c03a8f9a80bb175c087401b8062022400080e90026000c1a7801b014e017200dc6c500360b3a044c0890d8a004c001862d23a6226459c86e50c8a180412182b31f350226018801300e608a4362800101d2000c1a78ef70037195c32a94c91c82490c0aa813b1295004693d8088800300040088e9f0d46) (ReplayFast.packedGroup 6 0x36ac58d816d01163012003c003224212e40038e1880c7402400184b922b2448483d91ff112a3abc14c8389174d01860ca84ee80b70cbc0f24059800228444e6899f05be109c7504053a996381a024c0030d46226c5b586d1028218a444c8c1116722f145dc892d201201242c480fb05510126001886f0dd2099c0d58acf0e3e480419c400580061a8c44d8b6b0da205043148bc517722c4400289ab036224046a28e06800b000c351889b16d61b440a086291132304459c8bb9000a0dec2c381ab0d3215b42a186e910de480413a8267067100160a084610e7e1fec7f680048053000400186a311322ce4372864526fe26dc608889b178a2ee42d1800f098a00a416e80e30d3215b43fb8801232500a6000890b069e182415c86151469001e00381c2801f0004007814b004f14fc0854023800636ea008c31303661e72007c001001e0044501824b240500460009369004600c40084023801e00c429680470089003e01880010006008c50189fb2376274c47786a10a8614c42a2889b114222640238b6b16f62ce45348a050c522e2c49880e5137e003c6fd893c8047008c0009368804700c400880310a5a011c00180010186226c69a889916722f1448581f51716008c4e68dfb030e24f44b2853d0a82016c3938d7300c6009a011c001018622640118028802b000c00a40458002000c350889916724ac43728a3c8053004401040278002101c485899f0d4200a444d88a1136e4dfc5dc8bc516f60a948178411237202ec22c40178032226a008c6a311362f14898801716220042011c001000628f459c8dfb1216009c508401180061a8c44d8d350021005e2b7856d0a8e005a010c0011399006e25d84bd0035007618a8ab68037015c49687ff12820eb408b401980061c9a00acb970c4d0046001869f11362dac3148bb90a924e9c49689610045003e00182f502de268a001c00f00030064001801500060004042801d0022064c0ad832102ca3294005c8c71192333c6b192ab1e0a1082001c001010a0074262815b0022064c0188003069e02cc0108053024a01fc36284b900be011400d86090ada15bc09281910092101c2b6856f0d8a002c15587f912ba00344168bb901c5002e4638db31826003400580e28093049425c86c5032204c42538d4f049e3abc49b825718260f2c19b894b10923eea022c07f0d8a000c18e859b1945007600c8001021602dc000816506420214022810b02b600c400e84451e0e037409885c900cd0076000815b010a05943618011032600c402c80dd0092007202cc001008a02140b28011064201848d68f070261012608584b5096e056c008819302ca1b0c02f832101ba10ec22181c90632023c431886b066e012449c8bc50f56068c39b935f1eb10116000810b000601640238705096601140238001016600440c98f4902c90166000810b004214b407b40218002004404281650d8607ec1908193016606c412287a68023000c000809f004201b400081250022042c258805902ca056c4b180dd0b9600c4033c001024a042c25886e1194a431c59c80d1038a14b408280ad010e06ba02cc07100230084036800100060d3c039801106420594122815b0062016409284b90d8604c465284a70592353c46388c9119603446698c131ac621343478fbb0f92081a02cc02100da0004092807302ca0044098924f01ba000c15d839316e901062b4946505c2161a010c0010006027c000802101ba01040b2832102b602cc036812503220774001834f0d8635dc04a938b04820734118828f0f6a2b3c4b14041800201b4001804108ba0212020c06d000202cc01080dd024a010403f84b90f510106000802101ba02cc03d810a80430004001809f000202cc02c8021064205940fd80750ba2101c0ad8003048a1b0c65288c7118a36cc6698c130c364a642f6808105ca01040338509057e433c035839f052e2fe42c6408180da168c0928191020a034465a8ea1097a1014018819b056901d6000806d024a042c03a825b010901d608584b10dc21b0c12f402180b21744000815b00060084042807100ea01040338509219e0ed4040407580da049408280d100fe01b409282c90c8a023202cc0010166000c0988059034a059202cc00102b6000c010808500b201c40338b53006201fc00080e90262129c036812500060d3c25c86c51a9e01d40448727105a211c7dd82068113000403681250262129c03a84b90d8a353c00180b30ade15b4127893704ae055414886dc80eb1b1419a8657023209646304059804200040ad813100da049408280d1016600c40518eaf00b220b2036c003177601b4000808500a609140b28321000601d4044808f0262175c04882e5039e0af4035818b0189024600080850d860374085815b020a0644001834f0d96329446388c50e92186c9af8bcf296608cc104408f800209140b2832105390226000810b0b96022408886b48113172c00080030262022407482e5000202140b282450006045422540898246496c0584075800201b40428053048a05941908011053a04c2036c00101660214029816500da042c0fd86c300620b0425b86c3194a412c4628a3f1e2901b60008053010a059447e80b31e1204c2029c29f00020214029806d0002056c05981930006190403a84fb11b2099406e407b9e3a028a029c05300e1)))) (q (q (ReplayFast.packedGroup 6 0xa6a064c0030555031600182c28187000c08d400180020f9a060c003049902fe000821e817b000c5d9405f8006017a05dc003071902e60018380816f000c90440b580024ac2058c001257902ae00191bc8147000c71740a18006225204fc0030cb5027600092f08137000c2bb409580024a52049c0010251024600082e6811f000c142408d80020b7a045c00103b5022600194b2810f000455c408180024bb203fc00307a501f600081b880f700048df407980062e2a03ac00311d901ce001862880df000c52b406d80061d62035c0031bf5019e0018c1680c70004485406180061b9202ec0030dcd01560008a3480a700040a5405180022782027c00102890126000899e808700045014041800228ba01fc001147900d600089f2805f00045084015800226da009c013005e0054023402f802600145108a29282a006e0018ef6802b000401a40138002001400980470d1a00040018013008e001400784c50ad21a8444d88a111462ee46b18bc315562134606801528ca010400d814513c200fc4f9802f09f605ac37b927280370054002801b002500be7ef82d0803700bc00d404180021a8444d8bb91142358c30d8569250e4af493e8a351652357403e402f8a66011a00dc34f0d42226c5dc8c0d11422aac6b1801b000230346b18569250e4af4868895b0081006e0008003069e2ee4a328569008e17944e685550e4e130400d84a50c3e256c179941b0d25006e2b4873f0e861de43d981ab005d005612580138002000c002800f098a07d4350889b11322ee45b58b39181a004c51785430c52151430e8531171632945158043004a0b4444a8049002a1a6400d40438006095470a40138002000c0fa80050026505c77b4013800600040fa86a111322ce44508aab11362ee46068b6b0c52151400940158006304459c920126ad004e00a8dfb175500160008005008e004c01ac531144d004e00280470a620004350889b178a2c4444c8a6911422f0c0028047001e010c0ee8051006a013c1398b1f028a27cc4e6834f00a60f446af85330025014e8a0931b037e3b345d0404f800219a40ee86a11146213444c8c1114d2226c5e28047142238641e88c45005227cc027834f0a5e3eec009403580021a8444c8c111136182401a8273028a44d476680aa806b00040018609231e10cc0238a11006a12e42c0872680a30004350889b1772011c9438dd5146a16244c181ab00b9010e00086a111362ee45e28b111132304453488a117860014023800f098a26dc9bf8d53146a19a402182dd1e3e1a641cf8411015a01444e68053013a3ca40364053963633c405f40518002226460885a31422386410a846107a203bc2dd84070139010e0008bb9136e354c51a866926fe011c304918f0c0210cc01a90df0b7a02fc04e40358002000c3fa8bb9142212e470c907b0a4214cc7b68b771496421c4a0402b80020f4444c8c110542011a014c001228206fc07e8b9f139900160028007800207d2002c00f000e00a400281dd0086014400188fb0d42226c450889916d6358c59c88ed0a8a2e2c01a89eb094e014c0158a571916150c53d4053800607da028c003001e00a400281dd23761874350889b114222645dc8b6b1ac62ce46088d8f11da1b4418a80510a86053449882ab13790146001861d0da20c5447691bb03ba131420380a10a861d0c39f8931125a1eec3fd83811c0e1a2c0d582990dd20aac0ac89c1159e138a021c043298a21ba021c00100064a1c3508543113622642a28bb916d62ce46c788ed1716015c498881b00860aac4e44005800600a4003800f0d42226c450889911462dac6b18b39109a23b402a8005135e15145c5803513d6129c7ca854300a22d0a015c6090c462d0c0a88060800b000c02a80290d42226c5b588ed1772001c00784c5237618742a191730da20c5439f87fb000a014c0a686b90499001600784c5080e00ac033800480ab000400180290d42226c5b588ed1772001c00784c5250e363c2a285430e7e015c3fd881b00aa1f84511405580061a8444c8b391716226c5b5854511da228c42688a116f62ee403780430362332c7038b4500a3129c9d440298002000c00780070b46242c51386a11136228444c88a51772358c59c8a690e5e018c5c5802903ba00d44f984a700a227848de91c300f224d43cf89cd22d62e641d486e70d060d82028c00100060774350889916722e2c53488a11ac6226c5e2890b069e27340c38dfb00f21eec03586930702014402a801280d7000c1a786090c420ae41c0943a8053000451386a111322ce4003889b1772228c42688a11ac6003c26289b7005227cc2538f9500d501c600080031f2a242c1a789cd1bf6450c154893d027a24c411f902680db00044f989b705d229348df406b8002000c5c5890b1f762ffc88a8741126a20fc5bb8ff70a9500a600080070d42226459c8063001e00ac0148a1100cf13ec73d4029800600040038a27080e00a43cb40638002329451a40358056020a003c53100060004007890b144e1a84167928f1136228444c88a30c8a195c5e287f51ac62f0c59c8a691822213403181dd000e27cc72080350a6614bc88a893516ee004c4e640078002168c2038717000e2842031c00100061fd448585a3136e019c4f984a71c8200d429991151296018c6c840678002168c20380071422) (ReplayFast.packedGroup 6 0x2ca00fc001001e006c0538131094e02140c88053069e007c092815b0072370446388c51196334c6098b6b109a151403a85670a8609bc5fd80d10ea900e6000800f0036007c04280a70b96191412280f3215200b6016812b1d9100b60008085048a014c29882cb1f92062c04b401f80a614c42e580b3010e319a00dc001010a064402980dd0c9e006c0c9801f024a370446388c51192334c6678b6b1ac6406c2a280750efa24b439f8acf00da25f40ad401f8002014c013801b001e401c06a401b8002021406e800f00a6006c0928e3f026214fc0858f91019e210c7e48531063604b408e834b064e17ec4a7855c80370004029802700020374007900703ba0214327834f02b6018409884a70322014c46388c51192334c5b58d63003e151403a82350efa29ea002c09b0af225140e990348003006c1a7807f006200840028001008e00b401786a30972228444c88a31ac629a4608884d0a5a386469587450086029c01a84a717fe3eec1eb801f129500b60008047003600c4002857d00fe0084031802d009202fc45088991146358c5e18a69109a14b402180a7013200d42538533003e012c00a807b007214bc45487f70ffe24d469880568097011c29680430132083c7668043014e00d400f80470a6614bc0258bfe803f18f400f404b83ba010c053803500c60d3c025847501023a3c02a864b0472091a025c57d127224f43fd8931115208e40768645212e0ad2016c001008e01fc010801b00620014016803b8a5a010a016d1ad006a011c031834f09fe013412a820f002a1a7c451884d113229a444d8bc501d214bc5ff853304de3fec30180ad035a0aa2000c01b0062001403f802100c60d3c003803b005e1a8c44c88a3167229a46088a53109a01e48298061127219144028001006a2ffc8048fbb01a603a40688cb500b212f42e5802d0029000601785a3080e029c02180011fa6023a01dc00700fe008400d8031000a168c1a784dd0076012405f88a11132358c5e18b3914d201e4829806b127224d440287b5009600d42538fa51e16005402f8645239e06fc15a80ed1c81012e05f88991672001c018808d000900ee26e8007003600c4002807f0042168c07480a1006a1a7c25388a111322f0c59c807920a601ac49c8737100a3c2c01d8899167201ac03c9053127a22846b1889b178a012c021807900c6257c29e81ad00e102868d6800480ff092c018801b069e01fc35188a317624b1c44c8b3911362dac0028007016a029c03a8079017202bc451884d11322ce44de80a112d102d644c8b3911362dac05a8006817303044c7407f8036001c1a780e90d46226c5e28b1111322ce45b580050172029c03f40b991322ce444d8b6b016b02bc9ca40b381060c14488407f80fe02be8f7806b013f01d42a2807904b902367d0864500c101fe06189bc8033072444d889905fa0064534865106e20ad2039c3850d49017e11c80b90d210116498805f00e5006e00d80450082012434f82db114222640098aab14d2008403f801503924aac04682b500aa031c07a809f007e011c2968043031a4074766841b020501fe02280210082006c34f88a3109a226460888a11556358c44d8bc500920b6c00980af008e14b469580a3008600bc0598343016a08e4253807e816b02c474580f501cd02ce01780470a66011c0ee857d0082018c04c80b31cde14bc039c7430e7e1e5403940b3808e01040318bbf0a5e24c2057c041013e001a04cc17717fe01fe803803480e706d4449871a80bf073473782b5019a2efa022c24b000e006c7ff807e803702bc00d80630082005475586a1113622645348c110042072441582b502b20114023805f005e12e45808c350031017e00d8021015e3aac02086a1008a004c00a88a115564aac02a80f500bd01167558044803702bc125801a80bf06341a18ecd0e0238d40c480df0e9a020c0b8915701324c7200dc0070402006c4e389b10d42017c00e889902ce2ce4035807900e5006e100864f003502be01880130116011c05780410d42226460880e1008e012c0178f911ef600d2057c24b011700c4003808b016a006a045c007006201fe351889b16d6151444c8b3900ea01e404f89c723de01ac039c543122500f6023802f00aa010425c8571002d00ce009800f004b011c2988052802331a49398ef30dee022a007c0130166003c0c7808500a600f44598b3900ce056a007c013004a02cc00780530c3a04941a78085032200cc45c88bb116622f46d98749182600446b18b39109a028403c815b019201ac03981b12116162415483150d3225744a480af040d01ce03c806b126a1ed430e80b90d2615144a4403380a6408430e834f0322131403985430a8a24b449880570f321ffc01988c7118a23246d98cd31826358c0ad807f03623c7c02f85891c0e02ec34c856f018a093c271407f8f6e01fc34587c9051d01fe32b829906c20cdc158403380a601cc0c885430a8a24c4064815a804b004c02980b30c3a01f404281910066064c0d88e2b06260c54012816503f609146a98ca7177221fc0ad806b12a500960298531004a08ac1568cdc806702cc03e8053010a00cc0b281fb048a3294524861d118e23144648ca71b66358c72b8c8d00fd00ce0298033004b14c4012403383aa19b419f822b06ed000e00180328197000c06540d38006)) (q (ReplayFast.packedGroup 5 0x1c007803f008e00ec002c007000201440318203002600242d180a7006a1a8444d88a11132358c59c8a6918220084005802f18a2004401f8047097202dc00a8055013602f4006830b061a09d43078fb7094608547bf81391b7a24e45908004801b001c005802f0002080c3508899167229a4008803f008e12e444d8021002a015405e809b00a2314460888a11ac6018c8a191f5002e08547bf893d001a251200bc4b90c1e08f409f8274802b001c0058001040600243508899167229a4008803f005600a2008c0210002019c028400b8002080c00980070012003c01f80470022020c169800a801f002400380210002080c350889914d22ce4028832f0b8601740df86b2800f092c0038015061e000410186a1113622644528b6b178a2ce43978b110046003a00ac5310002080c350889b16d6226459c88e7008e278c05789ba80130024012801a80130004101801b008e0074004801f00c601040218021181e12cc44d889914d230441498015005e2c040fc80cb1271005600d801f008e002402184b3003a303c00880168013007400082030026006c023801f00c601040108c0f001200bc01e84b900e603d400c803510860052004c01f003a006c0208c0f11422aac01080471136028c30d8063004e0c2c18680110162015400b8e6f098200244a084030121009e0008203003e008400e8041181e2264534829311422aac031801323ea1c6405680a9006a009c0588095002e39bc0528b2e804f004400d401f8496006a00ec0010036011c028801d0a6e274a00ec00100a2276c4dd82030d42226c30d801b11422aac5b5807511ce0074023853b125a1eb401389dd0022007a013c6470c1a022432e8e6f0445007e00d800100a2080c4ed86a111362dac03a889914d222845558bc51376007402380a30a76239c009857d13aa12e4039801913a201147c8898c802300040278010802f228455580410162025404985a9002d006e00080070116014c0c8818f0382037403e864f0406056c0e882f9170a017405684c701d6042c0828ffb0c9e014c00081c1031e049471f8dc10262231446588cd1f222dac426872f020a0d6c037400f8156027a000c0310001002e1de8911010e0d7c2e5806908d601da000c001004a000402980270036003c2be8001010a064402984c5014e04c4253801f0326002c6e08773118e232431186250e9236b46b185450d221cfc36787fb054a079c454400b8002007c029800f0036029c098808500164bf40b28645005a0c6c8548a831f920f1448f400b8002003c00d801f032600e4042815b00a614c405983eb02ca002c03040398002021402982450a62) (q (ReplayFast.packedGroup 2 0x40c7819100a600242d1815b03a200cc5c290ef0afa1d2402d87ed0fd62dac59c806f00ea02ac478806b0c4604fc6044003800e000410186a311322ce4028802100ce00041018007000a010c028800b005e1a8c44d8bc500423cac44c8a6918a2027403180130afa00242d1803f008e000c01b80648017) (ReplayFast.packedGroup 0 0xc40018001004a0212000c6e10006))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z541 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  intro h26 h44 h46 h47 h48 h52 h56 h58 h59 h64 h89 h93
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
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
  have u110 := (R u46 Z2329 46)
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
  have good : Claims4 f s2314775 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3642,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z985,Z4120,Z985,Z985⟩,Z1795,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u71 Z308 71),Z3828,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u56 Z1167 56),(R u7 Z1977 7),(R u56 Z2862 56)⟩,⟨⟨Z555,Z3928,Z555,Z555⟩,(R u93 (R u89 Z1466 89) 93),Z2257,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u48 Z758 48),Z4011,(R u48 Z758 48),(R u48 Z758 48)⟩,Z1637,Z2548,Z3469⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3708,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1011,Z4147,Z1011,Z1011⟩,Z1840,(R u56 Z2766 56)⟩,⟨⟨(R u1 Z370 1),Z3862,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u26 Z1286 26),(R u48 Z2022 48),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z579,(R Z3949 u91 91),Z579,Z579⟩,(R u93 Z1517 93),(R Z2302 u47 47),Z3325⟩,⟨⟨Z845,Z4031,Z845,Z845⟩,Z1696,(R Z2593 u122 122),Z3508⟩⟩,⟨⟨⟨Z187,Z3749,Z187,Z187⟩,(R u70 Z1086 70),Z1884,(R Z2803 u120 120)⟩,⟨⟨(R (R Z468 u73 73) u90 90),Z3880,(R (R Z468 u73 73) u90 90),(R (R Z468 u73 73) u90 90)⟩,(R u26 Z1378 26),(R u57 Z2083 57),(R u57 Z3111 57)⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z3969,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,(R u93 Z1563 93),(R u48 (R u46 Z2342 46) 48),Z3376⟩,⟨⟨Z900,(R Z4067 u91 91),Z900,Z900⟩,Z1731,(R (R Z2644 u113 113) u123 123),Z3564⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3784,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u7 Z1124 7),(R u46 (R u6 Z1923 6) 46),Z2821⟩,⟨⟨(R (R Z521 u73 73) u91 91),Z3906,(R (R Z521 u73 73) u91 91),(R (R Z521 u73 73) u91 91)⟩,Z1394,(R (R (R Z2191 u44 44) u47 47) u59 59),Z3211⟩,⟨⟨(R u71 Z720 71),Z3991,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1612 u64 64),(R Z2432 u112 112),Z3417⟩,⟨⟨Z954,Z4100,Z954,Z954⟩,Z1760,(R Z2698 u120 120),Z3608⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3652,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z990,Z4125,Z990,Z990⟩,Z1800,Z2753⟩,⟨⟨(R u71 Z312 71),Z3832,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u56 Z1176 56),(R u71 Z1994 71),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨Z561,Z3934,Z561,Z561⟩,Z1481,Z2264,Z3303⟩,⟨⟨Z771,Z4015,Z771,Z771⟩,(R u1 Z1644 1),(R (R Z2563 u52 52) u58 58),Z3479⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3715,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u93 Z1039 93),Z4152,(R u93 Z1039 93),(R u93 Z1039 93)⟩,Z1847,Z2771⟩,⟨⟨(R u1 Z383 1),Z3866,(R u1 Z383 1),(R u1 Z383 1)⟩,(R (R u26 (R Z1293 u25 25) 26) u58 58),Z2038,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R (R Z604 u5 5) u29 29),Z3955,(R (R Z604 u5 5) u29 29),(R (R Z604 u5 5) u29 29)⟩,Z1534,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3333⟩,⟨⟨Z852,Z4037,Z852,Z852⟩,Z1707,Z2610,Z3514⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3760,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1097 70),Z1892,(R u56 Z2808 56)⟩,⟨⟨Z477,Z3884,Z477,Z477⟩,Z1382,Z2126,(R Z3129 u29 29)⟩,⟨⟨(R u70 Z670 70),Z3975,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u93 Z1575 93),(R u46 Z2348 46),Z3384⟩,⟨⟨Z907,(R Z4072 u91 91),Z907,Z907⟩,Z1742,Z2676,Z3570⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3791,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1139 71),(R u70 Z1938 70),Z2843⟩,⟨⟨Z527,Z3914,Z527,Z527⟩,Z1420,(R (R Z2196 u47 47) u59 59),(R (R (R Z3234 u47 47) u59 59) u64 64)⟩,⟨⟨(R u71 Z727 71),Z3995,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1622,(R u57 Z2490 57),Z3427⟩,⟨⟨Z968,Z4104,Z968,Z968⟩,Z1772,Z2702,Z3613⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z3658,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨Z997,Z4130,Z997,Z997⟩,(R (R Z1823 u44 44) u52 52),(R u56 Z2757 56)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3839,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1190,(R u71 Z2002 71),(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨Z567,Z3938,Z567,Z567⟩,Z1496,(R Z2271 u112 112),(R (R Z3316 u112 112) u120 120)⟩,⟨⟨(R Z790 u112 112),Z4021,(R Z790 u112 112),(R Z790 u112 112)⟩,(R u1 Z1653 1),Z2579,Z3489⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3721,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u6 Z1060 6),Z4157,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1851,Z2786⟩,⟨⟨(R u26 Z427 26),Z3872,(R u26 Z427 26),(R u26 Z427 26)⟩,(R (R Z1344 u25 25) u59 59),(R u57 Z2067 57),Z3098⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z3959,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,Z1543,(R u48 (R u46 Z2332 46) 48),Z3341⟩,⟨⟨(R u26 Z860 26),Z4042,(R u26 Z860 26),(R u26 Z860 26)⟩,Z1718,(R (R Z2618 u52 52) u59 59),Z3521⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3764,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1103 70),(R Z1902 u69 69),(R u56 Z2812 56)⟩,⟨⟨Z484,Z3897,Z484,Z484⟩,(R u26 Z1386 26),(R (R (R Z2164 u105 105) u110 110) u122 122),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z686,Z3979,Z686,Z686⟩,Z1589,Z2421,Z3390⟩,⟨⟨Z919,Z4090,Z919,Z919⟩,Z1746,Z2683,Z3577⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3805,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1148 71),(R u70 Z1950 70),Z2847⟩,⟨⟨Z538,Z3918,Z538,Z538⟩,(R (R Z1424 u90 90) u91 91),(R (R Z2217 u105 105) u123 123),Z3245⟩,⟨⟨Z735,Z4001,Z735,Z735⟩,Z1628,(R u57 Z2499 57),Z3436⟩,⟨⟨(R Z976 u52 52),Z4110,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1777,Z2724,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3668,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1001,Z4135,Z1001,Z1001⟩,Z1828,Z2761⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3858,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1212 u120 120),Z2011,(R u57 Z2926 57)⟩,⟨⟨Z575,Z3943,Z575,Z575⟩,(R u93 Z1509 93),Z2276,Z3320⟩,⟨⟨(R u1 Z802 1),Z4026,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u65 Z1673 65),(R (R Z2589 u113 113) u122 122),Z3498⟩⟩,⟨⟨⟨Z161,Z3737,Z161,Z161⟩,⟨(R u6 Z1073 6),Z4165,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1869,Z2797⟩,⟨⟨(R u26 Z437 26),Z3876,(R u26 Z437 26),(R u26 Z437 26)⟩,(R (R Z1348 u25 25) u59 59),(R u57 Z2076 57),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u6 Z647 6),Z3965,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1555 u29 29),(R u46 Z2336 46),Z3359⟩,⟨⟨(R (R Z892 u81 81) u90 90),Z4047,(R (R Z892 u81 81) u90 90),(R (R Z892 u81 81) u90 90)⟩,Z1724,Z2630,Z3547⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3778,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1116 7),(R u6 Z1915 6),Z2817⟩,⟨⟨Z493,Z3902,Z493,Z493⟩,(R u26 Z1390 26),(R (R (R Z2168 u105 105) u110 110) u122 122),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨⟨(R u7 Z703 7),(R Z3985 u91 91),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1601,Z2427,Z3410⟩,⟨⟨(R (R Z948 u81 81) u91 91),Z4095,(R (R Z948 u81 81) u91 91),(R (R Z948 u81 81) u91 91)⟩,Z1752,Z2693,Z3599⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3823,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1155 71),(R u7 Z1965 7),(R Z2854 u120 120)⟩,⟨⟨(R Z551 u44 44),Z3922,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u93 (R u89 Z1459 89) 93),(R (R Z2222 u105 105) u123 123),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u48 Z749 48),Z4005,(R u48 Z749 48),(R u48 Z749 48)⟩,Z1633,(R u57 Z2506 57),Z3443⟩,⟨⟨Z980,Z4114,Z980,Z980⟩,Z1784,Z2730,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3644,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z986,Z4121,Z986,Z986⟩,Z1797,(R Z2750 u125 125)⟩,⟨⟨(R u71 Z309 71),Z3829,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u56 Z1170 56),(R u71 Z1988 71),(R u56 Z2863 56)⟩,⟨⟨Z556,Z3929,Z556,Z556⟩,(R u93 Z1468 93),Z2258,Z3291⟩,⟨⟨Z760,Z4012,Z760,Z760⟩,Z1638,Z2551,Z3470⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3710,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R (R Z1025 u5 5) u29 29),Z4148,(R (R Z1025 u5 5) u29 29),(R (R Z1025 u5 5) u29 29)⟩,Z1842,(R u56 Z2767 56)⟩,⟨⟨(R u1 Z373 1),Z3863,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u26 (R Z1290 u25 25) 26),(R u56 Z2023 56),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z580,(R Z3950 u91 91),Z580,Z580⟩,Z1522,Z2317,Z3327⟩,⟨⟨(R u26 Z847 26),(R Z4033 u91 91),(R u26 Z847 26),(R u26 Z847 26)⟩,Z1699,Z2594,Z3509⟩⟩,⟨⟨⟨Z188,Z3756,Z188,Z188⟩,(R u70 Z1089 70),Z1886,(R Z2805 u120 120)⟩,⟨⟨(R (R Z471 u73 73) u90 90),Z3881,(R (R Z471 u73 73) u90 90),(R (R Z471 u73 73) u90 90)⟩,(R u26 Z1379 26),Z2086,(R u57 Z3116 57)⟩,⟨⟨(R u70 Z661 70),Z3970,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u93 Z1564 93),(R u48 (R u46 Z2343 46) 48),Z3378⟩,⟨⟨Z902,(R Z4068 u91 91),Z902,Z902⟩,Z1733,(R Z2645 u123 123),Z3566⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3786,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u7 Z1127 7),(R u6 Z1924 6),Z2823⟩,⟨⟨(R (R Z524 u73 73) u91 91),(R Z3909 u91 91),(R (R Z524 u73 73) u91 91),(R (R Z524 u73 73) u91 91)⟩,Z1395,(R (R (R Z2193 u44 44) u47 47) u59 59),Z3226⟩,⟨⟨(R u71 Z721 71),Z3992,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1613 u64 64),(R Z2433 u112 112),Z3422⟩,⟨⟨Z957,Z4101,Z957,Z957⟩,Z1763,(R Z2699 u120 120),Z3609⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3653,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z992,Z4126,Z992,Z992⟩,Z1812,(R u56 Z2754 56)⟩,⟨⟨(R u71 Z313 71),Z3833,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u56 Z1178 56),(R u71 Z1997 71),(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨Z562,Z3935,Z562,Z562⟩,(R u26 Z1492 26),Z2265,(R (R Z3311 u112 112) u120 120)⟩,⟨⟨Z777,(R Z4017 u91 91),Z777,Z777⟩,(R u1 Z1647 1),(R (R Z2565 u52 52) u58 58),Z3481⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3716,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u93 Z1045 93),Z4153,(R u93 Z1045 93),(R u93 Z1045 93)⟩,Z1848,Z2778⟩,⟨⟨(R Z391 u25 25),Z3867,(R Z391 u25 25),(R Z391 u25 25)⟩,(R (R u26 (R Z1294 u25 25) 26) u58 58),(R (R Z2061 u112 112) u120 120),Z3095⟩,⟨⟨(R u93 Z609 93),Z3956,(R u93 Z609 93),(R u93 Z609 93)⟩,Z1539,(R (R Z2328 u105 105) u125 125),Z3335⟩,⟨⟨(R u26 Z854 26),Z4038,(R u26 Z854 26),(R u26 Z854 26)⟩,Z1710,Z2613,Z3515⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3761,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1099 70),Z1895,(R u56 Z2809 56)⟩,⟨⟨Z478,Z3885,Z478,Z478⟩,Z1383,(R u46 Z2135 46),Z3158⟩,⟨⟨(R u70 Z673 70),Z3976,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u93 Z1576 93),(R u46 Z2354 46),Z3385⟩,⟨⟨Z911,(R Z4074 u91 91),Z911,Z911⟩,Z1743,Z2677,Z3572⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3792,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1142 71),(R u70 Z1941 70),Z2844⟩,⟨⟨Z528,Z3915,Z528,Z528⟩,Z1421,Z2201,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u71 Z729 71),Z3996,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1623,(R u57 Z2493 57),Z3432⟩,⟨⟨Z972,Z4106,Z972,Z972⟩,Z1773,Z2721,Z3614⟩⟩⟩,⟨⟨⟨⟨Z35,Z3660,Z35,Z35⟩,⟨Z998,Z4131,Z998,Z998⟩,(R (R Z1824 u44 44) u52 52),Z2758⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3840,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1191,(R u71 Z2003 71),(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨Z568,Z3940,Z568,Z568⟩,(R u26 Z1499 26),(R Z2272 u112 112),Z3317⟩,⟨⟨(R Z791 u112 112),Z4022,(R Z791 u112 112),(R Z791 u112 112)⟩,(R u1 Z1655 1),Z2583,Z3491⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3722,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u6 Z1063 6),Z4159,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1852,Z2787⟩,⟨⟨Z428,Z3873,Z428,Z428⟩,(R (R Z1345 u25 25) u59 59),(R u57 Z2070 57),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z633,Z3960,Z633,Z633⟩,Z1544,(R u48 (R u46 Z2333 46) 48),Z3351⟩,⟨⟨(R u26 Z863 26),Z4043,(R u26 Z863 26),(R u26 Z863 26)⟩,Z1720,(R (R Z2619 u52 52) u59 59),Z3524⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3774,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1105,Z1905,(R u56 Z2813 56)⟩,⟨⟨Z486,Z3898,Z486,Z486⟩,(R u26 Z1387 26),(R (R Z2165 u105 105) u110 110),Z3199⟩,⟨⟨(R u7 Z691 7),Z3980,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1590,Z2422,Z3403⟩,⟨⟨Z921,Z4091,Z921,Z921⟩,Z1748,Z2687,Z3578⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3806,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1150 71),(R Z1952 u110 110),Z2849⟩,⟨⟨Z541,Z3919,Z541,Z541⟩,(R (R Z1425 u90 90) u91 91),(R (R Z2219 u105 105) u123 123),Z3246⟩,⟨⟨Z739,Z4002,Z739,Z739⟩,Z1629,(R u57 Z2502 57),Z3437⟩,⟨⟨(R Z977 u52 52),Z4111,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1778,Z2725,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3670,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1002,Z4137,Z1002,Z1002⟩,Z1833,Z2762⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3859,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1213 u120 120),(R u48 Z2016 48),(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59)⟩,⟨⟨Z576,Z3944,Z576,Z576⟩,(R u93 Z1510 93),(R u46 Z2281 46),Z3321⟩,⟨⟨(R u1 Z804 1),Z4027,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u65 Z1679 65),(R Z2590 u113 113),Z3500⟩⟩,⟨⟨⟨Z162,Z3742,Z162,Z162⟩,⟨(R u6 Z1074 6),Z4166,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1874 u5 5),(R Z2800 u120 120)⟩,⟨⟨(R u26 Z440 26),Z3877,(R u26 Z440 26),(R u26 Z440 26)⟩,Z1375,(R u57 Z2078 57),(R Z3103 u123 123)⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z3966,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,(R Z1558 u29 29),(R u46 Z2337 46),Z3372⟩,⟨⟨(R (R Z895 u81 81) u90 90),(R Z4064 u91 91),(R (R Z895 u81 81) u90 90),(R (R Z895 u81 81) u90 90)⟩,Z1725,(R (R Z2641 u113 113) u123 123),Z3550⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3780,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u7 Z1118 7),(R u6 Z1918 6),Z2818⟩,⟨⟨Z495,Z3903,Z495,Z495⟩,(R u26 Z1391 26),(R (R Z2169 u110 110) u122 122),(R (R Z3208 u110 110) u125 125)⟩,⟨⟨(R Z709 u47 47),(R Z3986 u91 91),(R Z709 u47 47),(R Z709 u47 47)⟩,Z1604,(R Z2429 u112 112),Z3412⟩,⟨⟨(R (R Z950 u81 81) u91 91),Z4096,(R (R Z950 u81 81) u91 91),(R (R Z950 u81 81) u91 91)⟩,Z1754,(R Z2694 u120 120),Z3602⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3825,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1156 71),(R u7 Z1968 7),(R Z2855 u120 120)⟩,⟨⟨(R Z552 u44 44),Z3925,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u93 (R u89 Z1460 89) 93),Z2251,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z751,Z4006,Z751,Z751⟩,Z1634,Z2511,Z3445⟩,⟨⟨Z981,Z4116,Z981,Z981⟩,Z1786,Z2736,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3645,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z987,Z4122,Z987,Z987⟩,Z1798,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u71 Z310 71),Z3830,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u56 Z1172 56),(R u71 Z1991 71),(R u56 Z2869 56)⟩,⟨⟨Z558,Z3930,Z558,Z558⟩,(R u93 (R u89 Z1471 89) 93),Z2259,Z3294⟩,⟨⟨Z766,Z4013,Z766,Z766⟩,Z1639,Z2560,Z3471⟩⟩,⟨⟨⟨Z88,Z3712,Z88,Z88⟩,⟨(R (R Z1028 u5 5) u29 29),Z4150,(R (R Z1028 u5 5) u29 29),(R (R Z1028 u5 5) u29 29)⟩,Z1845,(R u56 Z2768 56)⟩,⟨⟨(R u1 Z377 1),Z3864,(R u1 Z377 1),(R u1 Z377 1)⟩,(R (R u26 (R Z1291 u25 25) 26) u58 58),(R u56 (R u48 Z2025 48) 56),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z581,Z3953,Z581,Z581⟩,Z1523,(R (R (R Z2323 u105 105) u110 110) u125 125),Z3328⟩,⟨⟨Z849,Z4035,Z849,Z849⟩,Z1701,Z2606,Z3510⟩⟩,⟨⟨⟨Z189,Z3758,Z189,Z189⟩,(R u70 Z1093 70),Z1889,Z2806⟩,⟨⟨(R (R Z472 u73 73) u90 90),Z3882,(R (R Z472 u73 73) u90 90),(R (R Z472 u73 73) u90 90)⟩,Z1380,Z2117,(R u57 Z3117 57)⟩,⟨⟨(R u70 Z664 70),Z3973,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1569,(R u48 (R u46 Z2345 46) 48),Z3380⟩,⟨⟨Z903,(R Z4070 u91 91),Z903,Z903⟩,Z1736,(R (R Z2646 u113 113) u123 123),Z3568⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3787,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1129 7),(R u46 (R u6 Z1925 6) 46),Z2824⟩,⟨⟨(R Z525 u91 91),(R Z3910 u91 91),(R Z525 u91 91),(R Z525 u91 91)⟩,Z1418,(R (R Z2194 u44 44) u59 59),(R (R (R Z3232 u47 47) u59 59) u64 64)⟩,⟨⟨(R u71 Z723 71),Z3993,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1620,(R u48 (R u46 Z2450 46) 48),Z3424⟩,⟨⟨Z962,Z4102,Z962,Z962⟩,Z1768,Z2700,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3654,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z995,Z4127,Z995,Z995⟩,(R (R Z1820 u44 44) u52 52),(R u56 Z2755 56)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3835,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u56 Z1181 56),(R u71 Z1999 71),(R u56 (R Z2882 u52 52) 56)⟩,⟨⟨Z563,Z3936,Z563,Z563⟩,(R u26 Z1493 26),Z2269,(R (R Z3314 u112 112) u120 120)⟩,⟨⟨(R Z787 u112 112),Z4019,(R Z787 u112 112),(R Z787 u112 112)⟩,(R u1 Z1649 1),(R Z2566 u58 58),Z3486⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3718,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1053 u69 69) u81 81),Z4155,(R (R Z1053 u69 69) u81 81),(R (R Z1053 u69 69) u81 81)⟩,Z1849,Z2784⟩,⟨⟨Z421,Z3868,Z421,Z421⟩,Z1328,(R (R Z2062 u112 112) u120 120),Z3096⟩,⟨⟨(R u93 Z616 93),Z3957,(R u93 Z616 93),(R u93 Z616 93)⟩,Z1540,(R u48 (R u46 Z2330 46) 48),Z3337⟩,⟨⟨(R u26 Z856 26),Z4039,(R u26 Z856 26),(R u26 Z856 26)⟩,Z1715,(R (R Z2615 u52 52) u59 59),Z3517⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3762,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1100 70),(R Z1900 u69 69),(R u56 Z2810 56)⟩,⟨⟨Z480,Z3886,Z480,Z480⟩,Z1384,(R (R Z2141 u44 44) u58 58),(R u46 Z3168 46)⟩,⟨⟨(R u70 Z676 70),Z3977,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1585 u91 91),Z2419,Z3386⟩,⟨⟨Z913,(R Z4075 u91 91),Z913,Z913⟩,Z1744,Z2681,Z3574⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3801,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1144 71),(R u70 Z1944 70),Z2845⟩,⟨⟨Z532,Z3916,Z532,Z532⟩,(R (R Z1422 u90 90) u91 91),Z2205,(R (R (R Z3236 u47 47) u59 59) u64 64)⟩,⟨⟨(R u71 Z730 71),Z3997,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1626,(R u57 Z2496 57),Z3433⟩,⟨⟨(R Z973 u52 52),Z4107,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1774,Z2722,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3661,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z999,Z4133,Z999,Z999⟩,(R (R Z1825 u44 44) u52 52),Z2759⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3841,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1194,(R u71 Z2004 71),(R u57 Z2923 57)⟩,⟨⟨Z569,Z3941,Z569,Z569⟩,(R u26 Z1500 26),(R Z2274 u112 112),Z3318⟩,⟨⟨(R u1 Z795 1),Z4023,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u1 Z1656 1),Z2586,Z3495⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3724,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u6 Z1069 6),Z4160,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1860,Z2788⟩,⟨⟨(R u26 Z431 26),Z3874,(R u26 Z431 26),(R u26 Z431 26)⟩,(R (R Z1346 u25 25) u59 59),(R u57 Z2072 57),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u6 Z638 6),Z3961,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1552,(R u46 Z2334 46),Z3352⟩,⟨⟨Z868,Z4045,Z868,Z868⟩,Z1721,(R Z2620 u59 59),Z3545⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3775,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1110,(R u6 Z1912 6),(R u56 Z2814 56)⟩,⟨⟨Z487,Z3900,Z487,Z487⟩,(R u26 Z1388 26),(R (R (R Z2166 u105 105) u110 110) u122 122),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨⟨(R u7 Z694 7),Z3981,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1592,Z2424,Z3405⟩,⟨⟨Z931,Z4092,Z931,Z931⟩,Z1749,Z2688,Z3579⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3816,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1152 71),Z1958,Z2850⟩,⟨⟨Z544,Z3920,Z544,Z544⟩,(R u93 (R u89 Z1455 89) 93),(R (R Z2220 u105 105) u123 123),Z3247⟩,⟨⟨Z745,Z4003,Z745,Z745⟩,Z1631,(R u57 Z2503 57),Z3439⟩,⟨⟨Z978,Z4112,Z978,Z978⟩,Z1780,Z2726,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3697,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1003,Z4138,Z1003,Z1003⟩,Z1834,(R u56 Z2764 56)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3860,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u26 Z1280 26),(R u56 Z2017 56),Z3052⟩,⟨⟨Z577,Z3945,Z577,Z577⟩,(R u93 Z1511 93),(R u46 Z2283 46),Z3322⟩,⟨⟨(R u1 Z808 1),Z4029,(R u1 Z808 1),(R u1 Z808 1)⟩,(R (R Z1687 u105 105) u113 113),(R (R Z2591 u113 113) u122 122),Z3501⟩⟩,⟨⟨⟨Z163,Z3743,Z163,Z163⟩,⟨(R u6 Z1076 6),Z4167,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1879,(R Z2801 u120 120)⟩,⟨⟨Z443,Z3878,Z443,Z443⟩,(R u26 Z1376 26),(R u57 Z2080 57),(R u57 Z3106 57)⟩,⟨⟨(R u6 Z650 6),Z3967,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1560 u29 29),(R u48 (R u46 Z2340 46) 48),Z3373⟩,⟨⟨(R (R Z896 u81 81) u90 90),(R Z4065 u91 91),(R (R Z896 u81 81) u90 90),(R (R Z896 u81 81) u90 90)⟩,Z1727,(R (R Z2642 u113 113) u123 123),Z3551⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3782,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1120 7),(R u46 (R u6 Z1920 6) 46),Z2819⟩,⟨⟨Z496,Z3904,Z496,Z496⟩,Z1392,Z2170,(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨(R u71 Z714 71),Z3989,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1609 u64 64),(R Z2430 u112 112),Z3413⟩,⟨⟨Z951,Z4097,Z951,Z951⟩,Z1757,(R Z2695 u120 120),Z3603⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3826,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1158,(R u7 Z1971 7),(R Z2856 u120 120)⟩,⟨⟨(R Z553 u44 44),Z3926,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u93 Z1462 93),Z2252,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u48 Z752 48),Z4009,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1635,Z2541,Z3446⟩,⟨⟨Z982,Z4117,Z982,Z982⟩,Z1789,Z2742,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3651,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z989,Z4123,Z989,Z989⟩,Z1799,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u71 Z311 71),Z3831,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1174,(R u71 Z1993 71),(R u56 Z2875 56)⟩,⟨⟨Z560,Z3933,Z560,Z560⟩,(R (R u93 Z1478 93) u125 125),Z2263,Z3297⟩,⟨⟨Z768,Z4014,Z768,Z768⟩,Z1640,(R (R Z2562 u52 52) u58 58),Z3472⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3713,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u93 Z1032 93),Z4151,(R u93 Z1032 93),(R u93 Z1032 93)⟩,Z1846,Z2770⟩,⟨⟨(R u1 Z379 1),Z3865,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R u26 (R Z1292 u25 25) 26) u58 58),(R u56 (R u48 Z2028 48) 56),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨(R (R Z601 u5 5) u29 29),Z3954,(R (R Z601 u5 5) u29 29),(R (R Z601 u5 5) u29 29)⟩,(R Z1533 u90 90),(R (R (R Z2325 u105 105) u110 110) u125 125),Z3331⟩,⟨⟨(R u26 Z850 26),Z4036,(R u26 Z850 26),(R u26 Z850 26)⟩,Z1705,Z2607,Z3512⟩⟩,⟨⟨⟨Z190,Z3759,Z190,Z190⟩,(R u70 Z1095 70),Z1890,(R u56 Z2807 56)⟩,⟨⟨Z474,Z3883,Z474,Z474⟩,Z1381,(R u46 Z2124 46),(R u57 Z3122 57)⟩,⟨⟨(R u70 Z667 70),Z3974,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1570,(R u46 Z2346 46),Z3382⟩,⟨⟨Z905,(R Z4071 u91 91),Z905,Z905⟩,Z1741,Z2675,Z3569⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3789,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1130 7),(R u70 Z1935 70),Z2832⟩,⟨⟨(R (R Z526 u73 73) u91 91),Z3913,(R (R Z526 u73 73) u91 91),(R (R Z526 u73 73) u91 91)⟩,Z1419,(R (R (R Z2195 u44 44) u47 47) u59 59),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u71 Z726 71),Z3994,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1621,(R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64),Z3425⟩,⟨⟨Z963,Z4103,Z963,Z963⟩,Z1769,Z2701,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3656,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z996,Z4129,Z996,Z996⟩,(R Z1821 u44 44),(R u56 Z2756 56)⟩,⟨⟨Z315,Z3837,Z315,Z315⟩,Z1184,(R u71 Z2000 71),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z566,Z3937,Z566,Z566⟩,(R u26 Z1494 26),(R Z2270 u112 112),(R (R Z3315 u112 112) u120 120)⟩,⟨⟨(R Z789 u112 112),Z4020,(R Z789 u112 112),(R Z789 u112 112)⟩,(R u1 Z1650 1),(R (R Z2567 u52 52) u58 58),Z3488⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3719,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1057,Z4156,Z1057,Z1057⟩,Z1850,Z2785⟩,⟨⟨(R u26 Z424 26),Z3871,(R u26 Z424 26),(R u26 Z424 26)⟩,Z1339,(R (R Z2063 u112 112) u120 120),Z3097⟩,⟨⟨(R u93 Z622 93),Z3958,(R u93 Z622 93),(R u93 Z622 93)⟩,Z1541,(R u48 (R u46 Z2331 46) 48),Z3339⟩,⟨⟨Z858,Z4041,Z858,Z858⟩,Z1716,(R (R Z2616 u52 52) u59 59),Z3519⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3763,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u70 Z1102 70),(R Z1901 u69 69),(R u56 Z2811 56)⟩,⟨⟨Z481,Z3896,Z481,Z481⟩,Z1385,Z2158,(R u46 Z3178 46)⟩,⟨⟨(R Z682 u110 110),Z3978,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1587,Z2420,Z3388⟩,⟨⟨Z916,(R Z4076 u91 91),Z916,Z916⟩,Z1745,Z2682,Z3575⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3803,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1146 71),(R u70 Z1947 70),Z2846⟩,⟨⟨Z533,Z3917,Z533,Z533⟩,(R (R Z1423 u90 90) u91 91),Z2214,(R (R Z3237 u47 47) u59 59)⟩,⟨⟨(R u71 Z732 71),Z3998,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1627,(R u57 Z2497 57),Z3434⟩,⟨⟨(R Z975 u52 52),Z4108,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1775,Z2723,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3665,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1000,Z4134,Z1000,Z1000⟩,Z1827,Z2760⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3854,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1200,Z2005,(R u57 Z2924 57)⟩,⟨⟨Z574,Z3942,Z574,Z574⟩,(R Z1505 u29 29),(R Z2275 u112 112),Z3319⟩,⟨⟨(R u1 Z798 1),Z4025,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u65 Z1670 65),(R (R Z2588 u113 113) u122 122),Z3496⟩⟩,⟨⟨⟨Z141,Z3735,Z141,Z141⟩,⟨(R u6 Z1071 6),Z4161,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1866,Z2796⟩,⟨⟨(R u26 Z433 26),Z3875,(R u26 Z433 26),(R u26 Z433 26)⟩,(R Z1347 u59 59),(R u57 Z2074 57),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z3962,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,Z1553,(R u46 Z2335 46),Z3353⟩,⟨⟨Z884,Z4046,Z884,Z884⟩,Z1722,Z2626,Z3546⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3776,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1113 7),(R u46 (R u6 Z1914 6) 46),(R u56 Z2815 56)⟩,⟨⟨Z490,Z3901,Z490,Z490⟩,(R u26 Z1389 26),(R (R Z2167 u105 105) u122 122),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u7 Z700 7),Z3982,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1595,Z2425,Z3408⟩,⟨⟨(R (R Z945 u81 81) u91 91),Z4093,(R (R Z945 u81 81) u91 91),(R (R Z945 u81 81) u91 91)⟩,Z1751,Z2689,Z3598⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3818,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1153 71),(R u7 Z1962 7),(R Z2853 u120 120)⟩,⟨⟨(R Z550 u44 44),Z3921,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u93 Z1456 93),(R Z2221 u123 123),Z3257⟩,⟨⟨(R u48 Z746 48),Z4004,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1632,(R u57 Z2505 57),Z3441⟩,⟨⟨Z979,Z4113,Z979,Z979⟩,Z1783,Z2729,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3707,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1004,Z4139,Z1004,Z1004⟩,Z1839,(R u56 Z2765 56)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3861,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u26 Z1283 26),(R u56 (R u48 Z2019 48) 56),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z578,Z3946,Z578,Z578⟩,(R u93 Z1516 93),Z2294,Z3323⟩,⟨⟨(R Z814 u25 25),Z4030,(R Z814 u25 25),(R Z814 u25 25)⟩,Z1693,(R (R Z2592 u113 113) u122 122),Z3505⟩⟩,⟨⟨⟨Z164,Z3746,Z164,Z164⟩,(R u6 Z1077 6),Z1883,(R Z2802 u120 120)⟩,⟨⟨Z460,Z3879,Z460,Z460⟩,(R u26 Z1377 26),(R u57 Z2081 57),(R u57 Z3110 57)⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z3968,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,(R u93 Z1562 93),(R u48 (R u46 Z2341 46) 48),Z3375⟩,⟨⟨Z898,(R Z4066 u91 91),Z898,Z898⟩,Z1730,(R Z2643 u113 113),Z3563⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3783,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u7 Z1122 7),(R u6 Z1921 6),Z2820⟩,⟨⟨Z507,Z3905,Z507,Z507⟩,Z1393,Z2185,(R (R Z3210 u110 110) u122 122)⟩,⟨⟨(R u71 Z717 71),Z3990,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1610 u64 64),(R Z2431 u112 112),Z3415⟩,⟨⟨Z952,Z4099,Z952,Z952⟩,Z1758,(R Z2696 u120 120),Z3606⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3827,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1163,(R u7 Z1974 7),(R Z2857 u120 120)⟩,⟨⟨Z554,Z3927,Z554,Z554⟩,(R u93 (R u89 Z1465 89) 93),Z2253,(R Z3261 u125 125)⟩,⟨⟨(R u48 Z755 48),Z4010,(R u48 Z755 48),(R u48 Z755 48)⟩,Z1636,Z2547,Z3460⟩,⟨⟨Z984,Z4118,Z984,Z984⟩,Z1794,(R (R Z2747 u113 113) u125 125),Z3641⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2314775 ok2314775)

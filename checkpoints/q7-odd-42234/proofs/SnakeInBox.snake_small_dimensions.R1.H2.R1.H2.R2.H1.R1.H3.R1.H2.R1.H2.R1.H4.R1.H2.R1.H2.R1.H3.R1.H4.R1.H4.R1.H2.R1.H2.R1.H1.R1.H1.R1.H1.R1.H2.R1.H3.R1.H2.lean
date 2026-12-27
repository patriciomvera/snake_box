import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3162371) (lf 155653) (lf 155653)) (node (lf 2886000675) (lf 14630838362) (lf 2886000675) (lf 2886000675)) (lf 7121298999747529801888) (lf 68725718556749)) (node (node (lf 385055) (lf 3309867) (lf 385055) (lf 385055)) (node (lf 7315234853) (lf 138548666662936) (lf 7315234853) (lf 7315234853)) (lf 1646665) (lf 123710025212113)) (node (node (lf 47830836387863) (lf 3539287) (lf 47830836387863) (lf 47830836387863)) (node (lf 101167217803412) (lf 16644571256) (lf 101167217803412) (lf 101167217803412)) (lf 100949364644900102929465414) (lf 8121016361)) (node (node (lf 6241361947) (lf 3539327) (lf 6241361947) (lf 6241361947)) (lf 1548349) (lf 1540282755446358086) (lf 141303419363565))) (node (node (node (lf 1597587) (lf 3178761) (lf 1597587) (lf 1597587)) (node (lf 125905692565667) (lf 10201735192) (lf 125905692565667) (lf 125905692565667)) (lf 13624729795) (lf 139103322218701)) (node (node (lf 270353) (lf 3227961) (lf 270353) (lf 270353)) (node (lf 4228243499) (lf 100067638165556) (lf 4228243499) (lf 4228243499)) (lf 972891882211803272) (lf 9445746397716005191840)) (node (node (lf 6715326495144419672198) (lf 3440993) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015642742935) (lf 126458065109076) (lf 105015642742935) (lf 105015642742935)) (lf 62127843418185) (lf 1941613)) (node (node (lf 14832607389) (lf 12482723845) (lf 14832607389) (lf 14832607389)) (lf 139100906021037) (lf 136903762043093) (lf 811059))) (node (node (node (lf 1122439) (lf 3227925) (lf 1122439) (lf 1122439)) (node (lf 100617059360931) (lf 14362484822) (lf 100617059360931) (lf 100617059360931)) (lf 125907840311491) (lf 53332690001951)) (node (node (lf 5570256915) (lf 3227973) (lf 5570256915) (lf 5570256915)) (node (lf 62125695672361) (lf 109963377180726) (lf 62125695672361) (lf 62125695672361)) (lf 5436448843) (lf 7315693637)) (node (node (lf 84122774184073) (lf 3309935) (lf 84122774184073) (lf 84122774184073)) (node (lf 66524279021593) (lf 15705260122) (lf 66524279021593) (lf 66524279021593)) (lf 8265082710607389065360) (lf 132507057823917)) (node (node (lf 14966595743) (lf 15435874309) (lf 14966595743) (lf 14966595743)) (lf 4228341815) (lf 136904298930329) (lf 1925307))) (node (node (node (lf 630829) (lf 3211553) (lf 630829) (lf 630829)) (node (lf 10994520702001000833058) (lf 16912621692) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 98530627489893313900199942) (lf 1008928926708973774)) (node (node (lf 99516071190675) (lf 3457357) (lf 99516071190675) (lf 99516071190675)) (node (lf 33538661834789) (lf 123157785346106) (lf 33538661834789) (lf 33538661834789)) (lf 15906513101) (lf 13208364209366475784230)) (node (node (lf 50031738740763) (lf 3539321) (lf 50031738740763) (lf 50031738740763)) (node (lf 1116998273120764056) (lf 131956831289446) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 1531274456545771540) (lf 132507192090855)) (node (node (lf 106113677910169) (lf 1105960) (lf 106113677910169) (lf 106113677910169)) (lf 864796144030826654) (lf 14967087323) (lf 210014103650366)))) (node (node (node (node (lf 286727) (lf 3227907) (lf 286727) (lf 286727)) (node (lf 11208532131) (lf 15301927012) (lf 11208532131) (lf 11208532131)) (lf 9445602264933327044768) (lf 105181121531399715726917660)) (node (node (lf 1302673) (lf 3391797) (lf 1302673) (lf 1302673)) (node (lf 11611234469) (lf 1572904) (lf 11611234469) (lf 11611234469)) (lf 5436416069) (lf 141302345490649)) (node (node (lf 84022336846697872777953286) (lf 3490139) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638441930775) (lf 119860189937736) (lf 34638441930775) (lf 34638441930775)) (lf 16040730831) (lf 7584129065)) (node (node (lf 4093878293) (lf 139269) (lf 4093878293) (lf 4093878293)) (lf 68723570860077) (lf 12617996332616565440534) (lf 141303419363505))) (node (node (node (lf 73733) (lf 3244301) (lf 73733) (lf 73733)) (node (lf 1026915284114751620) (lf 12080783412) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 46734412128323) (lf 9298167940976811344076)) (node (node (lf 1319057) (lf 3440955) (lf 1319057) (lf 1319057)) (node (lf 7449600047) (lf 116560312827956) (lf 7449600047) (lf 7449600047)) (lf 1486237360290619458) (lf 6913040483)) (node (node (lf 7896026205551422750854) (lf 3228003) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 855785096552431766) (lf 138552693194836) (lf 855785096552431766) (lf 855785096552431766)) (lf 101553901283135817486237712) (lf 68726792429645)) (node (node (lf 2214846487) (lf 13422362629) (lf 2214846487) (lf 2214846487)) (lf 139101174472885) (lf 123709622509721) (lf 25233924152))) (node (node (node (lf 40134926082057) (lf 3227927) (lf 40134926082057) (lf 40134926082057)) (node (lf 819750800901554310) (lf 15033573472) (lf 819750800901554310) (lf 819750800901554310)) (lf 125908377215173) (lf 6376087631)) (node (node (lf 84672462880915) (lf 3211591) (lf 84672462880915) (lf 84672462880915)) (node (lf 132504104607917) (lf 123157516910646) (lf 132504104607917) (lf 132504104607917)) (lf 5436448837) (lf 13134568224772871192612)) (node (node (lf 101715631349909) (lf 3359091) (lf 101715631349909) (lf 101715631349909)) (node (lf 136901614297269) (lf 125359358771296) (lf 136901614297269) (lf 136901614297269)) (lf 6107603027) (lf 139104127590573)) (node (node (lf 12819095703) (lf 16107044869) (lf 12819095703) (lf 12819095703)) (lf 4228309023) (lf 9150593986187843240088) (lf 208915598770268))) (node (node (node (lf 1679505) (lf 3178789) (lf 1679505) (lf 1679505)) (node (lf 129204227498147) (lf 102264782405656) (lf 129204227498147) (lf 129204227498147)) (lf 118210990497987) (lf 1004422578034032798)) (node (node (lf 117110136283283) (lf 3211601) (lf 117110136283283) (lf 117110136283283)) (node (lf 93089501971846011145191444) (lf 131953878499386) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 8707854109071898132676) (lf 130857387475110)) (node (node (lf 87421711769747) (lf 3391869) (lf 87421711769747) (lf 87421711769747)) (node (lf 34638710399003) (lf 16644915320) (lf 34638710399003) (lf 34638710399003)) (lf 121510599237829) (lf 132507192058031)) (node (node (lf 123705863938201) (lf 12214919222) (lf 123705863938201) (lf 123705863938201)) (lf 141300197744829) (lf 53332555817037) (lf 141304224751841)))) (node (node (node (node (lf 9518817198302440767492) (lf 3326211) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1351717) (lf 1917063) (lf 1351717) (lf 1351717)) (lf 5570601027) (lf 139103322218715)) (node (node (lf 1433735) (lf 3522869) (lf 1433735) (lf 1433735)) (node (lf 15906250925) (lf 14630469672) (lf 15906250925) (lf 15906250925)) (lf 119310502125765) (lf 123709890961617)) (node (node (lf 118207768879251) (lf 3293533) (lf 118207768879251) (lf 118207768879251)) (node (lf 11437260579666835947558) (lf 15705112648) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 16040714439) (lf 8121098313)) (node (node (lf 10537361557) (lf 10200743941) (lf 10537361557) (lf 10537361557)) (lf 11658617006051033448476) (lf 122609976533143) (lf 132507057660081))) (node (node (node (lf 1122437) (lf 3162383) (lf 1122437) (lf 1122437)) (node (lf 30239321546787) (lf 12483436602) (lf 30239321546787) (lf 30239321546787)) (lf 55531042086981) (lf 9298154428528259072156)) (node (node (lf 1543675923) (lf 3309885) (lf 1543675923) (lf 1543675923)) (node (lf 16040468655) (lf 125356405981236) (lf 16040468655) (lf 16040468655)) (lf 129206375243971) (lf 13060754226330580041762)) (node (node (lf 18143619768329) (lf 3424613) (lf 18143619768329) (lf 18143619768329)) (node (lf 31339772813337) (lf 126458199326806) (lf 31339772813337) (lf 31339772813337)) (lf 123709085573325) (lf 132507057873125)) (node (node (lf 4228112411) (lf 14362001413) (lf 4228112411) (lf 4228112411)) (lf 139100905971869) (lf 123709622493385) (lf 140754200232120))) (node (node (node (lf 237585) (lf 3424537) (lf 237585) (lf 237585)) (node (lf 2751782949) (lf 15436226662) (lf 2751782949) (lf 2751782949)) (lf 8412670172895966150788) (lf 105784551419033653416149022)) (node (node (lf 46732801122323) (lf 3408201) (lf 46732801122323) (lf 46732801122323)) (node (lf 3959857203) (lf 131953610063926) (lf 3959857203) (lf 3959857203)) (lf 7315497029) (lf 15369535652)) (node (node (lf 6789122479188201341064) (lf 3539315) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106115288703129) (lf 136354475212896) (lf 106115288703129) (lf 106115288703129)) (lf 5839151171) (lf 9298226494919463764140)) (node (node (lf 1318945) (lf 16912449541) (lf 1318945) (lf 1318945)) (lf 106115691405471) (lf 1794139) (lf 16980484285))) (node (node (node (lf 1679533) (lf 3211559) (lf 1679533) (lf 1679533)) (node (lf 1053937981860438178) (lf 117657945423896) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 127008023060679) (lf 53332689952801)) (node (node (lf 117110136348821) (lf 3391829) (lf 117110136348821) (lf 117110136348821)) (node (lf 11363464594523139899412) (lf 14228652116) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 6376005711) (lf 7584145509)) (node (node (lf 120407060603027) (lf 3506557) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638576050203) (lf 138555109113976) (lf 34638576050203) (lf 34638576050203)) (lf 120960776315028) (lf 1076488969238724782)) (node (node (lf 8264866511433774596240) (lf 1572999) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 141300197744817) (lf 51133398294557) (lf 141304224555201)))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 1204359) (lf 1204359)) (node (lf 55528894308389) (lf 16644104312) (lf 55528894308389) (lf 55528894308389)) (lf 6644359235) (lf 121510733455517)) (node (node (lf 1695919) (lf 3506487) (lf 1695919) (lf 1695919)) (node (lf 8707709976289488486564) (lf 1916968) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 7969930299079227113608) (lf 123709890896033)) (node (node (lf 100615985488019) (lf 3318163) (lf 100615985488019) (lf 100615985488019)) (node (lf 11437260579116744491030) (lf 117661971955796) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 53331750412361) (lf 16040960235)) (node (node (lf 12684894365) (lf 12080021509) (lf 12684894365) (lf 12684894365)) (lf 106115557187741) (lf 999917878962077846) (lf 9445818464107209818288))) (node (node (node (lf 73735) (lf 3293455) (lf 73735) (lf 73735)) (node (lf 56628540137507) (lf 13422960712) (lf 56628540137507) (lf 56628540137507)) (lf 97926681115943859833552900) (lf 53332690034767)) (node (node (lf 1812127763) (lf 3350935) (lf 1812127763) (lf 1812127763)) (node (lf 12819226791) (lf 136351522422836) (lf 12819226791) (lf 12819226791)) (lf 981897982156300482) (lf 6778806309)) (node (node (lf 10330428896601853558792) (lf 3309933) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 66524279136281) (lf 138552827412566) (lf 66524279136281) (lf 66524279136281)) (lf 123709085556937) (lf 130307900350669)) (node (node (lf 6375858207) (lf 15033171973) (lf 6375858207) (lf 6375858207)) (lf 9298023808194401632412) (lf 119311307448473) (lf 2072811))) (node (node (node (lf 368645) (lf 3195163) (lf 368645) (lf 368645)) (node (lf 3825606697) (lf 16107315312) (lf 3825606697) (lf 3825606697)) (lf 47834058006599) (lf 123710025162959)) (node (node (lf 46732801187861) (lf 3195211) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691405347) (lf 109963645616186) (lf 3691405347) (lf 3691405347)) (lf 13758980293) (lf 7449927779)) (node (node (lf 7969822190145161576584) (lf 3424633) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 864792845495992472) (lf 131956697071716) (lf 864792845495992472) (lf 864792845495992472)) (lf 1744981) (lf 7584210991)) (node (node (lf 10625756950164884652048) (lf 1187975) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 105015911309471) (lf 12765570287955625000986) (lf 7449862207))) (node (node (node (lf 647185) (lf 3162411) (lf 647185) (lf 647185)) (node (lf 4094009387) (lf 126454038577176) (lf 4094009387) (lf 4094009387)) (lf 127008023109831) (lf 12986944728738600452128)) (node (node (lf 1237015) (lf 3359063) (lf 1237015) (lf 1237015)) (node (lf 101716973625493) (lf 15302393956) (lf 101716973625493) (lf 101716973625493)) (lf 7449731147) (lf 8121098343)) (node (node (lf 1286173) (lf 3408255) (lf 1286173) (lf 1286173)) (lf 11584825526706189451290) (lf 1761367) (lf 7584211025)) (node (node (lf 1335331) (lf 14228185172) (lf 1335331) (lf 1335331)) (lf 141300197728433) (lf 68725987057749) (lf 141303419248833))))) (node (node (node (node (node (lf 286725) (lf 3187075) (lf 286725) (lf 286725)) (node (lf 6644097059) (lf 15033171975) (lf 6644097059) (lf 6644097059)) (lf 9445602264933595545776) (lf 68725718556701)) (node (node (lf 647199) (lf 3178801) (lf 647199) (lf 647199)) (node (lf 7315365933) (lf 12080021544) (lf 7315365933) (lf 7315365933)) (lf 44535120453701) (lf 141302345490653)) (node (node (lf 47832447000599) (lf 3359067) (lf 47832447000599) (lf 47832447000599)) (node (lf 103366241058964) (lf 16913006716) (lf 103366241058964) (lf 103366241058964)) (lf 14027448523) (lf 6912811049)) (node (node (lf 2214830101) (lf 57349) (lf 2214830101) (lf 2214830101)) (lf 33539064504365) (lf 1540282755446358038) (lf 132507192107217))) (node (node (node (lf 1597603) (lf 3227913) (lf 1597603) (lf 1597603)) (node (lf 125906229436579) (lf 327697) (lf 125906229436579) (lf 125906229436579)) (lf 111063963566275) (lf 139103322218653)) (node (node (lf 401425) (lf 3277113) (lf 401425) (lf 401425)) (node (lf 7449468971) (lf 102266661453876) (lf 7449468971) (lf 7449468971)) (lf 50032947060803) (lf 9445746397716005126304)) (node (node (lf 7895918115861830975622) (lf 3490145) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 104465954168998) (lf 15705210964) (lf 104465954168998) (lf 104465954168998)) (lf 62128917192781) (lf 68727060930661)) (node (node (lf 8117414157133615939732) (lf 12483338298) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139100906021021) (lf 119311441764505) (lf 679987))) (node (node (node (lf 1237127) (lf 3277077) (lf 1237127) (lf 1237127)) (node (lf 127005338427555) (lf 14630469649) (lf 127005338427555) (lf 127005338427555)) (lf 125908377182403) (lf 6510338127)) (node (node (lf 10134659219) (lf 3293509) (lf 10134659219) (lf 10134659219)) (node (lf 11215841098488869093392) (lf 116560447045686) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 5167996997) (lf 7315693605)) (node (node (lf 88520954929289) (lf 3342703) (lf 88520954929289) (lf 88520954929289)) (node (lf 11511308765289750265880) (lf 131956025983066) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 8855378520966094717072) (lf 139104396091597)) (node (node (lf 10671579287) (lf 15436128358) (lf 10671579287) (lf 10671579287)) (lf 4228341807) (lf 136903761928345) (lf 1794235))) (node (node (node (lf 9887797121271134814212) (lf 3277089) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1342097980676988962) (lf 10200875032) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 98531217785703672605851654) (lf 1008928926708973726)) (node (node (lf 117108257235091) (lf 3490125) (lf 117108257235091) (lf 117108257235091)) (node (lf 33538661834773) (lf 125356808634426) (lf 33538661834773) (lf 33538661834773)) (lf 14832738501) (lf 131407143297191)) (node (node (lf 50031738707987) (lf 3187075) (lf 50031738707987) (lf 50031738707987)) (node (lf 1531963) (lf 136354877866086) (lf 1531963) (lf 1531963)) (lf 1531270608053633044) (lf 132507192090831)) (node (node (lf 123705863954585) (lf 12080021511) (lf 123705863954585) (lf 123705863954585)) (lf 860289795624386718) (lf 999920078253801626) (lf 210014103650366)))) (node (node (node (node (lf 548871) (lf 3252619) (lf 548871) (lf 548871)) (node (lf 11476967587) (lf 15435874311) (lf 11476967587) (lf 11476967587)) (lf 9445602263833815416992) (lf 105181121517887267174711324)) (node (node (lf 1433745) (lf 3424565) (lf 1433745) (lf 1433745)) (node (lf 15906218155) (lf 13422362664) (lf 15906218155) (lf 15906218155)) (lf 44535120437257) (lf 123710025179297)) (node (node (lf 84023517438318590189256710) (lf 3178845) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 31339772698647) (lf 123158724870216) (lf 31339772698647) (lf 31339772698647)) (lf 13893198023) (lf 8121000009)) (node (node (lf 6241361941) (lf 1187845) (lf 6241361941) (lf 6241361941)) (lf 68723570860061) (lf 122610110881991) (lf 132507191877809))) (node (node (node (lf 172037) (lf 3260685) (lf 172037) (lf 172037)) (node (lf 1026919682161262724) (lf 12214255633) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 55531042021443) (lf 8265136760400524181660)) (node (node (lf 1450129) (lf 3506491) (lf 1450129) (lf 1450129)) (node (lf 11879702699) (lf 117659824472116) (lf 11879702699) (lf 11879702699)) (lf 113813212455107) (lf 6778806339)) (node (node (lf 1253401) (lf 3260771) (lf 1253401) (lf 1253401)) (node (lf 104465886920854) (lf 119861129461846) (lf 104465886920854) (lf 104465886920854)) (lf 101553901350691461298487312) (lf 68726792429613)) (node (node (lf 4228128799) (lf 13422862408) (lf 4228128799) (lf 4228128799)) (lf 139101174472877) (lf 136903762043081) (lf 141303956054201))) (node (node (node (lf 79791760533807327459983364) (lf 3277079) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1035923583015338118) (lf 15301640209) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 125908377247941) (lf 6376087583)) (node (node (lf 1220629) (lf 3227975) (lf 1220629) (lf 1220629)) (node (lf 864788446912544912) (lf 125356540198966) (lf 864788446912544912) (lf 864788446912544912)) (lf 6241787981) (lf 130307497435301)) (node (node (lf 119307817394325) (lf 3391859) (lf 119307817394325) (lf 119307817394325)) (node (lf 106115288719513) (lf 126458870415456) (lf 106115288719513) (lf 106115288719513)) (lf 5704933443) (lf 9298240007368016167116)) (node (node (lf 14966579351) (lf 16107217008) (lf 14966579351) (lf 14966579351)) (lf 11732412989545260630046) (lf 9150562459341049888920) (lf 208915598770236))) (node (node (node (lf 1679493) (lf 3195173) (lf 1679493) (lf 1679493)) (node (lf 129205167055019) (lf 12886147096) (lf 129205167055019) (lf 129205167055019)) (lf 127007083520195) (lf 1843297)) (node (node (lf 99516339658901) (lf 3260753) (lf 99516339658901) (lf 99516339658901)) (node (lf 11363464596172608782372) (lf 136351925076026) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1695823) (lf 15503769766)) (node (node (lf 102815008792731) (lf 3416479) (lf 102815008792731) (lf 102815008792731)) (node (lf 33539064487963) (lf 16913350780) (lf 33539064487963) (lf 33539064487963)) (lf 119311307415701) (lf 131407411994831)) (node (node (lf 123708011454621) (lf 12482723847) (lf 123708011454621) (lf 123708011454621)) (lf 106115691389105) (lf 68725987057755) (lf 141304224751809)))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 1204357) (lf 1204357)) (node (lf 29139809902627) (lf 16107044871) (lf 29139809902627) (lf 29139809902627)) (lf 6644342851) (lf 123709890977949)) (node (node (lf 1695879) (lf 3359031) (lf 1695879) (lf 1695879)) (node (lf 12684992677) (lf 15033172008) (lf 12684992677) (lf 12684992677)) (lf 119311039013063) (lf 141302345474265)) (node (node (lf 100615985504407) (lf 3342685) (lf 100615985504407) (lf 100615985504407)) (node (lf 11437260579666835947542) (lf 131954818023496) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 16040845519) (lf 8121098281)) (node (node (lf 12684861595) (lf 10201636888) (lf 12684861595) (lf 12684861595)) (lf 11658900734477227884572) (lf 122060287959238) (lf 1153054011731837136))) (node (node (node (lf 1220741) (lf 3211535) (lf 1220741) (lf 1220741)) (node (lf 56627600613411) (lf 1572881) (lf 56627600613411) (lf 56627600613411)) (lf 97926090784102505085681668) (lf 9298167940976408625308)) (node (node (lf 1812111379) (lf 3162431) (lf 1812111379) (lf 1812111379)) (node (lf 11745452199) (lf 126455917625396) (lf 11745452199) (lf 11745452199)) (lf 129207314784459) (lf 1876069)) (node (node (lf 31338296188951) (lf 3424615) (lf 31338296188951) (lf 31338296188951)) (node (lf 66524279136309) (lf 15705227350) (lf 66524279136309) (lf 66524279136309)) (lf 132505178595533) (lf 132507057873101)) (node (node (lf 6375596059) (lf 14362386518) (lf 6375596059) (lf 6375596059)) (lf 7084401006900703232156) (lf 136904298930389) (lf 16711876792))) (node (node (node (lf 368657) (lf 3490073) (lf 368657) (lf 368657)) (node (lf 3288670245) (lf 1916945) (lf 3288670245) (lf 3288670245)) (lf 1630279) (lf 123710025195735)) (node (node (lf 29139004497941) (lf 3424585) (lf 29139004497941) (lf 29139004497941)) (node (lf 3557187619) (lf 136351656640566) (lf 3557187619) (lf 3557187619)) (lf 7315628109) (lf 129757741613220)) (node (node (lf 7969714099905612644488) (lf 3252619) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 136902151184565) (lf 138553498501216) (lf 136902151184565) (lf 136902151184565)) (lf 5839151123) (lf 1957999)) (node (node (lf 53328528793625) (lf 16912523388) (lf 53328528793625) (lf 53328528793625)) (lf 106115691372719) (lf 52233044189211) (lf 16980353213))) (node (node (node (lf 918828892453732484) (lf 3227943) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1053944579064430763) (lf 119856968712216) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 118211393151171) (lf 1585320401457348688)) (node (node (lf 6641530511650192507012) (lf 3424597) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11363464596172608667668) (lf 14362869846) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7449747535) (lf 8121016421)) (node (node (lf 102815008776339) (lf 3539325) (lf 102815008776339) (lf 102815008776339)) (lf 32439015923739) (lf 118761551593620) (lf 1974385)) (node (node (lf 8265006124671624773776) (lf 13422362631) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115557171377) (lf 68725718605901) (lf 141303956250849)))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 1335431) (lf 1335431)) (node (lf 55528894341157) (lf 16912449543) (lf 55528894341157) (lf 55528894341157)) (lf 6644392003) (lf 123709890928845)) (node (node (lf 927837191354318982) (lf 3522871) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1433647) (lf 16107044904) (lf 1433647) (lf 1433647)) (lf 936859236700815496) (lf 123709622460577)) (node (node (lf 118208171532435) (lf 3342687) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015777091751) (lf 119860995244116) (lf 105015777091751) (lf 105015777091751)) (lf 62127843434569) (lf 15906726091)) (node (node (lf 14832378013) (lf 12080685108) (lf 14832378013) (lf 14832378013)) (lf 139101174472891) (lf 122060220711062) (lf 1153054011731607728))) (node (node (node (lf 188423) (lf 3326223) (lf 188423) (lf 188423)) (node (lf 56628540203047) (lf 14227767313) (lf 56628540203047) (lf 56628540203047)) (lf 112713432342723) (lf 6510338139)) (node (node (lf 3422740499) (lf 3547567) (lf 3422740499) (lf 3422740499)) (node (lf 16040452263) (lf 138550545711156) (lf 16040452263) (lf 16040452263)) (lf 1053955576194228418) (lf 59930162520133)) (node (node (lf 10330428900450345598984) (lf 3342701) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 31339638497305) (lf 123159932829786) (lf 31339638497305) (lf 31339638497305)) (lf 132505178579145) (lf 130307900350637)) (node (node (lf 10805829787) (lf 15033475168) (lf 10805829787) (lf 10805829787)) (lf 9298010295745849426076) (lf 136903762026649) (lf 2072795))) (node (node (node (lf 630789) (lf 3244315) (lf 630789) (lf 630789)) (node (lf 89462576903014139050622984) (lf 16643981329) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 56630687899719) (lf 123710025162911)) (node (node (lf 83417800140907063963435012) (lf 3244363) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3691405331) (lf 116560715481146) (lf 3691405331) (lf 3691405331)) (lf 15906480331) (lf 7449927751)) (node (node (lf 7969822190145161560200) (lf 3449251) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1116998273120780468) (lf 136354743648356) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 51132995624981) (lf 7449927759)) (node (node (lf 88521357631641) (lf 10200743943) (lf 88521357631641) (lf 88521357631641)) (lf 864796144299327662) (lf 12765570287955624935450) (lf 25636487262))) (node (node (node (lf 253959) (lf 3195179) (lf 253959) (lf 253959)) (node (lf 7315234859) (lf 15704719384) (lf 7315234859) (lf 7315234859)) (lf 7896134315035445444742) (lf 1585320401457250336)) (node (node (lf 30238247673875) (lf 3408215) (lf 30238247673875) (lf 30238247673875)) (node (lf 103915996881045) (lf 15436611686) (lf 103915996881045) (lf 103915996881045)) (lf 6375989319) (lf 7584145481)) (node (node (lf 2214830107) (lf 3441023) (lf 2214830107) (lf 2214830107)) (lf 11584834533905444192282) (lf 52232641470535) (lf 7584210993)) (node (node (lf 2617548835) (lf 14362001415) (lf 2617548835) (lf 2617548835)) (lf 141300197728417) (lf 53332555767837) (lf 1157563659344281824))))) (node (node (node (node (node (lf 548869) (lf 3195139) (lf 548869) (lf 548869)) (node (lf 6644129827) (lf 15033491552) (lf 6644129827) (lf 6644129827)) (lf 9445602264933595545760) (lf 105180088500219139439820828)) (node (node (lf 647215) (lf 3309873) (lf 647215) (lf 647215)) (node (lf 97318390292645) (lf 12214255656) (lf 97318390292645) (lf 97318390292645)) (lf 4899528773) (lf 123710025212065)) (node (node (lf 47832446984211) (lf 3391835) (lf 47832446984211) (lf 47832446984211)) (node (lf 846777897163456660) (lf 116561655005256) (lf 846777897163456660) (lf 846777897163456660)) (lf 14027448519) (lf 8121098341)) (node (node (lf 4093911069) (lf 1105925) (lf 4093911069) (lf 4093911069)) (lf 33539064504349) (lf 1540278906820018198) (lf 132507192107185))) (node (node (node (lf 873787397950718084) (lf 3178765) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229502117) (lf 1187880) (lf 125906229502117) (lf 125906229502117)) (lf 1613893) (lf 139103053717709)) (node (node (lf 663569) (lf 3359035) (lf 663569) (lf 663569)) (node (lf 4228243495) (lf 12886376500) (lf 4228243495) (lf 4228243495)) (lf 50033081278531) (lf 9445746397715736690848)) (node (node (lf 7896026202252887867526) (lf 3514795) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 104465954168982) (lf 131955623329876) (lf 104465954168982) (lf 104465954168982)) (lf 62128917192777) (lf 68727060930637)) (node (node (lf 1302559) (lf 1572869) (lf 1302559) (lf 1302559)) (lf 106115557138605) (lf 123709622509769) (lf 203416228479026))) (node (node (node (lf 1368199) (lf 3162391) (lf 1368199) (lf 1368199)) (node (lf 127005875298467) (lf 14630920282) (lf 127005875298467) (lf 127005875298467)) (lf 117111747322053) (lf 6510338079)) (node (node (lf 10403094675) (lf 3342661) (lf 10403094675) (lf 10403094675)) (node (lf 11216124826914795126800) (lf 117659958689846) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 6241755211) (lf 6778560549)) (node (node (lf 119307817394327) (lf 3457393) (lf 119307817394327) (lf 119307817394327)) (node (lf 106115288719541) (lf 136354072559706) (lf 106115288719541) (lf 106115288719541)) (lf 8855446076609906966672) (lf 139104396091565)) (node (node (lf 12819095707) (lf 1916933) (lf 12819095707) (lf 12819095707)) (lf 4228341791) (lf 9150593986187843240136) (lf 138554170359994))) (node (node (node (lf 1286289) (lf 3326241) (lf 1286289) (lf 1286289)) (node (lf 102816082665643) (lf 98966247473176) (lf 102816082665643) (lf 102816082665643)) (lf 98531217821735768159698950) (lf 1008928926708908190)) (node (node (lf 99516339626131) (lf 3457359) (lf 99516339626131) (lf 99516339626131)) (node (lf 33538930286613) (lf 126456320278586) (lf 33538930286613) (lf 33538930286613)) (lf 15906480325) (lf 15973802182)) (node (node (lf 10404224882845128286226) (lf 3219847) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 34638710399027) (lf 138553901154406) (lf 34638710399027) (lf 34638710399027)) (lf 12544200348022960848916) (lf 132507192090799)) (node (node (lf 123708011454623) (lf 12080701492) (lf 123708011454623) (lf 123708011454623)) (lf 106115691421881) (lf 1810525) (lf 210014103650366)))) (node (node (node (node (lf 286739) (lf 3260675) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 15436144742) (lf 11476983971) (lf 11476983971)) (lf 4765294659) (lf 123709890978005)) (node (node (lf 1695889) (lf 3473717) (lf 1695889) (lf 1695889)) (node (lf 11879686309) (lf 14227767336) (lf 11879686309) (lf 11879686309)) (lf 12101424440460528091144) (lf 141302345490641)) (node (node (lf 84023517546408279781031942) (lf 3195229) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 34638307680279) (lf 125357748158536) (lf 34638307680279) (lf 34638307680279)) (lf 16040714443) (lf 8120999977)) (node (node (lf 6241624093) (lf 1089553) (lf 6241624093) (lf 6241624093)) (lf 68723570810925) (lf 122610110881943) (lf 141303419347153))) (node (node (node (lf 303109) (lf 3293453) (lf 303109) (lf 303109)) (node (lf 1026919682631049348) (lf 12215001142) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 46734412161093) (lf 9298167940976811344028)) (node (node (lf 1712273) (lf 3522875) (lf 1712273) (lf 1712273)) (node (lf 11879702695) (lf 119858847760436) (lf 11879702695) (lf 11879702695)) (lf 120410416455883) (lf 6778806307)) (node (node (lf 18143619768341) (lf 3309923) (lf 18143619768341) (lf 18143619768341)) (node (lf 1515577) (lf 123159664394326) (lf 1515577) (lf 1515577)) (lf 101553901350691461298454544) (lf 13429788193594314358828)) (node (node (lf 6375612447) (lf 14227767301) (lf 6375612447) (lf 6375612447)) (lf 139101174472861) (lf 119311441666201) (lf 17181909208))) (node (node (node (lf 684626317392527492) (lf 3375385) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1035927981531652230) (lf 15302008932) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 7822338331541218279556) (lf 6376054863)) (node (node (lf 29138736029715) (lf 3342663) (lf 29138736029715) (lf 29138736029715)) (node (lf 1080961229026328720) (lf 126456051843126) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 7315529805) (lf 15839568068)) (node (node (lf 119307280490633) (lf 3424627) (lf 119307280490633) (lf 119307280490633)) (node (lf 136902151184567) (lf 15705309280) (lf 136902151184567) (lf 136902151184567)) (lf 5704933395) (lf 9298240007368016167084)) (node (node (lf 14966841503) (lf 16643981317) (lf 14966841503) (lf 14966841503)) (lf 106115691405495) (lf 9150593986187843141784) (lf 208915598639164))) (node (node (node (lf 1417373) (lf 3227941) (lf 1417373) (lf 1417373)) (node (lf 129205167022243) (lf 109961363914776) (lf 129205167022243) (lf 129205167022243)) (lf 118211393167559) (lf 53332690051153)) (node (node (lf 117108525703317) (lf 3342673) (lf 117108525703317) (lf 117108525703317)) (node (lf 11363464596172608782356) (lf 138550948364346) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 5436465227) (lf 130857387475110)) (node (node (lf 120407194837147) (lf 3441021) (lf 120407194837147) (lf 120407194837147)) (node (lf 33539064422427) (lf 136355548954736) (lf 33539064422427) (lf 33539064422427)) (lf 121510330671253) (lf 131407411994799)) (node (node (lf 123708011454617) (lf 12483354682) (lf 123708011454617) (lf 123708011454617)) (lf 106115691389089) (lf 53332555816989) (lf 141304224686305)))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 1335429) (lf 1335429)) (node (lf 55528894275619) (lf 16107233392) (lf 55528894275619) (lf 55528894275619)) (lf 5033746499) (lf 121510733455565)) (node (node (lf 1433759) (lf 3408183) (lf 1433759) (lf 1433759)) (node (lf 15906218149) (lf 15301640232) (lf 15906218149) (lf 15906218149)) (lf 119311039013061) (lf 123709890961569)) (node (node (lf 118208171548823) (lf 3162463) (lf 118208171548823) (lf 118208171548823)) (node (lf 11437233557518980268054) (lf 136352864600136) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 8781650092566125297862) (lf 7583899689)) (node (node (lf 14832345243) (lf 327685) (lf 14832345243) (lf 14832345243)) (lf 106115557187765) (lf 122060287959190) (lf 1153054011731837104))) (node (node (node (lf 1351813) (lf 3244303) (lf 1351813) (lf 1351813)) (node (lf 56628003282983) (lf 1573009) (lf 56628003282983) (lf 56628003282983)) (lf 97926681079912863791333380) (lf 1826911)) (node (node (lf 3422724115) (lf 3211583) (lf 3422724115) (lf 3422724115)) (node (lf 12819226795) (lf 15704948788) (lf 12819226795) (lf 12819226795)) (lf 120410416439491) (lf 7315693667)) (node (node (lf 10330320810210796666888) (lf 3195245) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 31339772715033) (lf 131955757547606) (lf 31339772715033) (lf 31339772715033)) (lf 132505178595529) (lf 132507057873069)) (node (node (lf 4228112407) (lf 14630469637) (lf 4228112407) (lf 4228112407)) (lf 9298023808194401697964) (lf 123709622493337) (lf 140754200232120))) (node (node (node (lf 630801) (lf 3522841) (lf 630801) (lf 630801)) (node (lf 3825541157) (lf 1917073) (lf 3825541157) (lf 3825541157)) (lf 43435608825923) (lf 123710025195727)) (node (node (lf 46731190542357) (lf 3457353) (lf 46731190542357) (lf 46731190542357)) (node (lf 3557187603) (lf 138550679928886) (lf 3557187603) (lf 3557187603)) (lf 100344827939109294114947140) (lf 129757741613220)) (node (node (lf 7969822190145161576596) (lf 3375481) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 136901614280857) (lf 126459138850916) (lf 136901614280857) (lf 136901614280857)) (lf 6107586627) (lf 7584211047)) (node (node (lf 53328528777241) (lf 139271) (lf 53328528777241) (lf 53328528777241)) (lf 106115691372703) (lf 51133398278171) (lf 141304224653533))) (node (node (node (lf 253969) (lf 3408169) (lf 253969) (lf 253969)) (node (lf 1417261) (lf 123155503644696) (lf 1417261) (lf 1417261)) (lf 127007486173379) (lf 12986944728738600452128)) (node (node (lf 7822122132367603810436) (lf 3490133) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 103916265447589) (lf 14631305306) (lf 103916265447589) (lf 103916265447589)) (lf 5302214727) (lf 6913040457)) (node (node (lf 120407194820755) (lf 3359103) (lf 120407194820755) (lf 120407194820755)) (lf 11584834534455804051498) (lf 120960574849172) (lf 7584211053)) (node (node (lf 8265006124671624741008) (lf 13422878792) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 106115557171361) (lf 68725718605853) (lf 141303956250817)))) (node (node (node (node (lf 1597575) (lf 3547567) (lf 1597575) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 16912539772) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 13356277955) (lf 139103322218709)) (node (node (lf 1187857) (lf 3178809) (lf 1187857) (lf 1187857)) (node (lf 7449485359) (lf 16643981352) (lf 7449485359) (lf 7449485359)) (lf 972888033719779464) (lf 9445746397716005191888)) (node (node (lf 118209782145171) (lf 3375457) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015777091735) (lf 123159530176596) (lf 105015777091735) (lf 105015777091735)) (lf 62128917192783) (lf 15906726059)) (node (node (lf 12684861589) (lf 12214255621) (lf 12684861589) (lf 12684861589)) (lf 103916399665325) (lf 123709622509781) (lf 1153054011597390000))) (node (node (node (lf 319495) (lf 3178773) (lf 319495) (lf 319495)) (node (lf 88859811084653856798556166) (lf 14228267092) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 117111478853827) (lf 53332690001999)) (node (node (lf 5570224147) (lf 3178821) (lf 5570224147) (lf 5570224147)) (node (lf 16040583343) (lf 102266795671606) (lf 16040583343) (lf 16040583343)) (lf 1053962173398212802) (lf 59930162520101)) (node (node (lf 10330428900450345582600) (lf 3162479) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 66524279119913) (lf 125358956118106) (lf 66524279119913) (lf 66524279119913)) (lf 132506252353741) (lf 139104396091621)) (node (node (lf 10805829783) (lf 15301640197) (lf 10805829783) (lf 10805829783)) (lf 9298023808193998979228) (lf 136904298930377) (lf 2072763))) (node (node (node (lf 368669) (lf 3277083) (lf 368669) (lf 368669)) (node (lf 32438613270563) (lf 16644186232) (lf 32438613270563) (lf 32438613270563)) (lf 56630687883331) (lf 122610245099727)) (node (node (lf 83418980732527781374738436) (lf 3260747) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3959840803) (lf 117660227125306) (lf 3959840803) (lf 3959840803)) (lf 14027432133) (lf 7449927719)) (node (node (lf 1269787) (lf 3473785) (lf 1269787) (lf 1269787)) (node (lf 1116994424628740248) (lf 138553766936676) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 51132995510293) (lf 7449927727)) (node (node (lf 106113677910173) (lf 10201653272) (lf 106113677910173) (lf 106113677910173)) (lf 864796144299327646) (lf 12765561280206010400794) (lf 25636487230))) (node (node (node (lf 385031) (lf 3244331) (lf 385031) (lf 385031)) (node (lf 3288703013) (lf 131951596797976) (lf 3288703013) (lf 3288703013)) (lf 8486430125394151096454) (lf 1585320401323032608)) (node (node (lf 47830433718291) (lf 3424599) (lf 47830433718291) (lf 47830433718291)) (node (lf 103366442524836) (lf 1917120) (lf 103366442524836) (lf 103366442524836)) (lf 7449731143) (lf 7584145449)) (node (node (lf 1946378261) (lf 3473791) (lf 1946378261) (lf 1946378261)) (lf 12819341499) (lf 52232641470487) (lf 7584194641)) (node (node (lf 2885984291) (lf 14362402902) (lf 2885984291) (lf 2885984291)) (lf 106115288670369) (lf 68725987057741) (lf 1157563659344150720))))) (node (node (node (node (node (lf 155655) (lf 3219847) (lf 155655) (lf 155655)) (node (lf 87650737709102135901454371) (lf 15301640199) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 9445602264933595480224) (lf 105181121531399715726983196)) (node (node (lf 9961593105864873607174) (lf 3375413) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 11879686315) (lf 12482723880) (lf 11879686315) (lf 11879686315)) (lf 40136939708425) (lf 123710025179345)) (node (node (lf 47832447049751) (lf 3440987) (lf 47832447049751) (lf 47832447049751)) (node (lf 1499191) (lf 117661166649416) (lf 1499191) (lf 1499191)) (lf 14966989007) (lf 7584129097)) (node (node (lf 6241394717) (lf 1089543) (lf 6241394717) (lf 6241394717)) (lf 68723570860085) (lf 1540282755446259734) (lf 141303419363537))) (node (node (node (lf 1089541) (lf 3195149) (lf 1089541) (lf 1089541)) (node (lf 810742502000967812) (lf 12080021521) (lf 810742502000967812) (lf 810742502000967812)) (lf 42336097181763) (lf 139103053717661)) (node (node (lf 1187977) (lf 3391803) (lf 1187977) (lf 1187977)) (node (lf 7449468967) (lf 109963242962996) (lf 7449468967) (lf 7449468967)) (lf 1486230763086635074) (lf 9445746396616225063072)) (node (node (lf 7896026205551489900678) (lf 3195235) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101167352037526) (lf 136353669906516) (lf 101167352037526) (lf 101167352037526)) (lf 101553310987325458780586000) (lf 68727060930605)) (node (node (lf 2214846491) (lf 1572997) (lf 2214846491) (lf 2214846491)) (lf 106115557138589) (lf 136904298930391) (lf 2039929))) (node (node (node (lf 1630343) (lf 3211543) (lf 1630343) (lf 1630343)) (node (lf 127005875364007) (lf 15033171985) (lf 127005875364007) (lf 127005875364007)) (lf 125907840344261) (lf 6376087639)) (node (node (lf 10403111059) (lf 3162439) (lf 10403111059) (lf 10403111059)) (node (lf 132504104607919) (lf 119858981978166) (lf 132504104607919) (lf 132504104607919)) (lf 7315497035) (lf 59930162274341)) (node (node (lf 88520954912905) (lf 3482023) (lf 88520954912905) (lf 88520954912905)) (node (lf 101717107974297) (lf 138553095848026) (lf 101717107974297) (lf 101717107974297)) (lf 5839167571) (lf 139104127590605)) (node (node (lf 14966579355) (lf 1917061) (lf 14966579355) (lf 14966579355)) (lf 4228309039) (lf 8265118743802991411352) (lf 2072701))) (node (node (node (lf 1417361) (lf 3359011) (lf 1417361) (lf 1417361)) (node (lf 102815948431523) (lf 100065759117336) (lf 102815948431523) (lf 102815948431523)) (lf 113812943986883) (lf 1008928926440472734)) (node (node (lf 117108525670547) (lf 3178833) (lf 117108525670547) (lf 117108525670547)) (node (lf 33538661720085) (lf 15704997946) (lf 33538661720085) (lf 33538661720085)) (lf 15906611405) (lf 15973802150)) (node (node (lf 10404368998033204142098) (lf 3375485) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 34638710399019) (lf 16108044400) (lf 34638710399019) (lf 34638710399019)) (lf 1531274456545656852) (lf 132507192058063)) (node (node (lf 106113677893785) (lf 12214255623) (lf 106113677893785) (lf 106113677893785)) (lf 106115691421873) (lf 53332555817045) (lf 141304224751857)))) (node (node (node (node (lf 548883) (lf 3285391) (lf 548883) (lf 548883)) (node (lf 93469629776035) (lf 1916935) (lf 93469629776035) (lf 93469629776035)) (lf 5033730115) (lf 123709890977997)) (node (node (lf 1302663) (lf 3506485) (lf 1302663) (lf 1302663)) (node (lf 12685025453) (lf 14362001448) (lf 12685025453) (lf 12685025453)) (lf 114912455614661) (lf 123710025113761)) (node (node (lf 100615582834835) (lf 3277149) (lf 100615582834835) (lf 100615582834835)) (node (lf 34638307581975) (lf 126457259802696) (lf 34638307581975) (lf 34638307581975)) (lf 14966972615) (lf 6778593321)) (node (node (lf 10805813403) (lf 1187973) (lf 10805813403) (lf 10805813403)) (lf 68723570810909) (lf 119311441649815) (lf 141303419347121))) (node (node (node (lf 565253) (lf 3326221) (lf 565253) (lf 565253)) (node (lf 1368103) (lf 12482723857) (lf 1368103) (lf 1368103)) (lf 55531042054213) (lf 9298167940976811278492)) (node (node (lf 1204243) (lf 3277117) (lf 1204243) (lf 1204243)) (node (lf 12819243183) (lf 123157382692916) (lf 12819243183) (lf 12819243183)) (lf 120410282221763) (lf 6913024035)) (node (node (lf 31337759301653) (lf 3391845) (lf 31337759301653) (lf 31337759301653)) (node (lf 31339772813353) (lf 125358687682646) (lf 31339772813353) (lf 31339772813353)) (lf 114912858317001) (lf 13429734148748914294828)) (node (node (lf 2080595991) (lf 14228168788) (lf 2080595991) (lf 2080595991)) (lf 139100905971885) (lf 136903762043033) (lf 17181909176))) (node (node (node (lf 900799099506311300) (lf 3408153) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 22542605918217) (lf 15435874321) (lf 22542605918217) (lf 22542605918217)) (lf 8412634141899923931268) (lf 6376054815)) (node (node (lf 46730922074131) (lf 3375433) (lf 46730922074131) (lf 46730922074131)) (node (lf 3691421747) (lf 15704965174) (lf 3691421747) (lf 3691421747)) (lf 6241755205) (lf 15839568036)) (node (node (lf 101715631349897) (lf 3506547) (lf 101715631349897) (lf 101715631349897)) (node (lf 136901614297241) (lf 131956428636256) (lf 136901614297241) (lf 136901614297241)) (lf 6107619411) (lf 9298240007368015970476)) (node (node (lf 8191210140627843104918) (lf 16644087928) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115691405487) (lf 9150593986187708924056) (lf 17249050861))) (node (node (node (lf 1679517) (lf 3309861) (lf 1679517) (lf 1679517)) (node (lf 837765199746654370) (lf 116558433779736) (lf 837765199746654370) (lf 837765199746654370)) (lf 127007486189767) (lf 53332690051105)) (node (node (lf 117110136316053) (lf 3375445) (lf 117110136316053) (lf 117110136316053)) (node (lf 11363446580124630417428) (lf 13423345736) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 5436465223) (lf 130857387475110)) (node (node (lf 102814874558611) (lf 3473789) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638576115739) (lf 138554572243056) (lf 34638576115739) (lf 34638576115739)) (lf 120960776315076) (lf 1080995317913600174)) (node (node (lf 7084274890716363292816) (lf 1572871) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 141300197744825) (lf 68725718605909) (lf 141304224686273)))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (node (lf 29140078370853) (lf 16643981319) (lf 29140078370853) (lf 29140078370853)) (lf 5570617411) (lf 139103053766869)) (node (node (lf 1695903) (lf 3424567) (lf 1695903) (lf 1695903)) (node (lf 15906349229) (lf 15435874344) (lf 15906349229) (lf 15906349229)) (lf 972891882211819716) (lf 141302345474257)) (node (node (lf 118209782161559) (lf 3277151) (lf 118209782161559) (lf 118209782161559)) (node (lf 11437260579666835849238) (lf 138551887888456) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 1712209) (lf 8120770601)) (node (node (lf 10805813397) (lf 1089576) (lf 10805813397) (lf 10805813397)) (lf 106115557187757) (lf 118761685827734) (lf 1085498367919390896))) (node (node (node (lf 1613957) (lf 3260687) (lf 1613957) (lf 1613957)) (node (lf 56628540153895) (lf 13422362641) (lf 56628540153895) (lf 56628540153895)) (lf 97926681115941660810297348) (lf 53332690034775)) (node (node (lf 5570207763) (lf 3277119) (lf 5570207763) (lf 5570207763)) (node (lf 16040452267) (lf 131953475846196) (lf 16040452267) (lf 16040452267)) (lf 129206509461699) (lf 6778806341)) (node (node (lf 10330428900450345598996) (lf 3244397) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 66524279136297) (lf 136353804124246) (lf 66524279136297) (lf 66524279136297)) (lf 132506252353743) (lf 139104127639781)) (node (node (lf 6375596055) (lf 14630821978) (lf 6375596055) (lf 6375596055)) (lf 9298023808194401697948) (lf 136903762026697) (lf 140754200232120))) (node (node (node (lf 237573) (lf 3162395) (lf 237573) (lf 237573)) (node (lf 2751766537) (lf 16107044881) (lf 2751766537) (lf 2751766537)) (lf 47833655337027) (lf 123710025195679)) (node (node (lf 46732801155093) (lf 3162443) (lf 46732801155093) (lf 46732801155093)) (node (lf 3959873587) (lf 12886425658) (lf 3959873587) (lf 3959873587)) (lf 14027432139) (lf 1892455)) (node (node (lf 7969822186296669536392) (lf 3408249) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 136902151184537) (lf 15705342052) (lf 136902151184537) (lf 136902151184537)) (lf 6107586579) (lf 7584211023)) (node (node (lf 10625473221738958618640) (lf 1187847) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 105015911309487) (lf 12765570287955625001034) (lf 1153060608667254972))) (node (node (node (lf 385041) (lf 3457321) (lf 385041) (lf 385041)) (node (lf 3020251173) (lf 125354526933016) (lf 3020251173) (lf 3020251173)) (lf 127008023044291) (lf 1585320401457348640)) (node (node (lf 7822230220957683957892) (lf 3539285) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 103916265447573) (lf 15033958496) (lf 103916265447573) (lf 103916265447573)) (lf 6375989323) (lf 6913040425)) (node (node (lf 981871590655615122) (lf 3383707) (lf 981871590655615122) (lf 981871590655615122)) (lf 11584834534455804051482) (lf 990910679573102740) (lf 62129856946257)) (node (node (lf 8265006124671490523280) (lf 14227767303) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 106115557105825) (lf 53332555767885) (lf 141303956119745)))) (node (node (node (node (lf 1335443) (lf 3383707) (lf 1335443) (lf 1335443)) (node (lf 99517413499043) (lf 10200743953) (lf 99517413499043) (lf 99517413499043)) (lf 13624713411) (lf 123709890928797)) (node (node (lf 139273) (lf 3211577) (lf 139273) (lf 139273)) (node (lf 3154468903) (lf 16912449576) (lf 3154468903) (lf 3154468903)) (lf 972891882211819656) (lf 8302034753247350751392)) (node (node (lf 118209782210711) (lf 3408225) (lf 118209782210711) (lf 118209782210711)) (node (lf 101717107859607) (lf 125358553464916) (lf 101717107859607) (lf 101717107859607)) (lf 53331750395977) (lf 1071986469458493610)) (node (node (lf 14832345237) (lf 12214902838) (lf 14832345237) (lf 14832345237)) (lf 103916399665309) (lf 119311441764553) (lf 811091))) (node (node (node (lf 581639) (lf 3195157) (lf 581639) (lf 581639)) (node (lf 88859811120685952352403462) (lf 14362001425) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 125907571876035) (lf 6510338135)) (node (node (lf 3422773267) (lf 3195205) (lf 3422773267) (lf 3422773267)) (node (lf 1450033) (lf 12886392886) (lf 1450033) (lf 1450033)) (lf 1679437) (lf 55531981545509)) (node (node (lf 88520954929301) (lf 3285391) (lf 88520954929301) (lf 88520954929301)) (node (lf 66524279119897) (lf 126458467762266) (lf 66524279119897) (lf 66524279119897)) (lf 132506252353737) (lf 132507057823949)) (node (node (lf 12819112095) (lf 15301910628) (lf 12819112095) (lf 12819112095)) (lf 1564735) (lf 123709622395033) (lf 1925339))) (node (node (node (lf 630813) (lf 3178785) (lf 630813) (lf 630813)) (node (lf 32438747488291) (lf 16912449553) (lf 32438747488291) (lf 32438747488291)) (lf 56630687948871) (lf 122610245099679)) (node (node (lf 86321931657363) (lf 3342667) (lf 86321931657363) (lf 86321931657363)) (node (lf 1482805) (lf 119859250413626) (lf 1482805) (lf 1482805)) (lf 14832771277) (lf 61029808365639)) (node (node (lf 50031738724379) (lf 3506553) (lf 50031738724379) (lf 50031738724379)) (node (lf 1116998273120780440) (lf 15705358438) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 1531274456545771588) (lf 13503521126143398363182)) (node (node (lf 123705863954589) (lf 327687) (lf 123705863954589) (lf 123705863954589)) (lf 864796144299262110) (lf 12765570287405265141786) (lf 25636356158))) (node (node (node (lf 647175) (lf 3260715) (lf 647175) (lf 647175)) (node (lf 7315267629) (lf 136349643374616) (lf 7315267629) (lf 7315267629)) (lf 8486466157489704943750) (lf 123710025212121)) (node (node (lf 30238650343447) (lf 3490135) (lf 30238650343447) (lf 30238650343447)) (node (lf 103366442524820) (lf 16107700336) (lf 103366442524820) (lf 103366442524820)) (lf 7449862223) (lf 8121016393)) (node (node (lf 4093878299) (lf 3506559) (lf 4093878299) (lf 4093878299)) (lf 855787295844155546) (lf 47834326425623) (lf 13577312605488510795824)) (node (node (lf 6644080675) (lf 14630469639) (lf 6644080675) (lf 6644080675)) (lf 141300197695665) (lf 68725987057693) (lf 1157563658807279808))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x31a640f89750fbd319e4d2899d005a00ac3f88c6513320b4460b4c6587520d142024c638dca2702630c88f103623d462e89ad18bf16cc3d64c5d805e00ac6104c5385a2314a62dc3490f5d3166225807298a71ef44d04c218a8e158a5bdc34906491dee40c88768e931d2403940038ef60efc4d880f918422694001899d050b0d341924003934a0efc001813303a206bc0ae812b1316261402c8057131200b40158029004e00044c1830d18a627041e083c713420594142885710b22664401880705de217c44188331112076404388150cd613ac43a8995009a096c16287730e2a2dec4d44c578bf2159a62ac7f50fb61d5c4e44c53934a0efc0e8815d00ae2624016802b0002260c1e083c71342059442b88591006201c42f883303b2021c3ad8643050a26641778887103e25d43ed428586a60e54200837f05fa1f0414282ab18a3082c1384c2790b225944234c218ef626c461389c1139a0efc0e8815d01f2262c4c289951842207c389871712ea27244d484710dca1d4c3b487670136073c31a87da989f11dc2cd4c27984e2732626c7cd12ae312e4b58968989317ac623c81512d21f32620c25b132930d62d38c258fee1eb23bdc9b1184a27340018133035e03e402b8001130630d44ce810d108a211c4248803100e202c42f888310b220d40b2816700b2015c4c4802d005600a44ca8c41138226940ec863b188e266416882ef110e222440f881512ea21d43f2825b0ef60a741624c47931626144c4802d0052260c5e28c29048e0f5404d84eb08f2021c2cb85a1135a2f2c47788f1103e20544ba88750fca0a7412d4c41932a04ac02c8989005a00ac01486d7188226e431d89a5188e266416882ef110e222440f881512ea21d43f2825b0eaa1d741624c47869a26140138bc518520ae4125801f04120bf418083a707d203d4622c5a10f613106016802b0b4e310c4cc82d105de221c40f897518821eb2621c3490f652f2e017802b179531063f987dd0eaa272261fc5a10f5930d661a8999132a26941a987b30f5e16ac3fa89a90e2a272261ec5a10f6530ee1a987ae987316ac3d64c378eea1f2261ac02d00560b3c177831118672e244434c318ace30be2f385f9136a1eec4e84c25936203e46124c2d8c761f7a615c6350b2930a61a28324984f1c044ca4c25932a308440f89750e021c5c4e089a908e2308e37287530fb930864c58985005e00ac47787130e021c5c4e489c1135211c45e486e5135a1da43b385630a92026c4da865f0b3522464c489830f52255440f89750fbe1f7427f8890983f224c40f8c1d92aa1ea2448c75d010d207640e88908007000c4ca4c1b8b4e2f0a60ccc1311e1305e1778c159112304e40a8c1192ae1ea2607c3ab00e530364c58985004e169429f87f90f361a94353879d0cb2196c39f8741013601cc15e81a1080d302e5f987a897eb2fd43d44c09903623d2603c7eb0f6130162b18c0385de300647a8bff924a223a5fec96b11e12fee229859a97eb1f745f9c95517d725dc4ba4bd390fe059a1b9c5eb0f99000e07c8003020626745e989cd045e0dcc1934bd3845e1c4c38089c917e62702439c95310e5000e001822f026606bc07c8057131200044c189b117a627345fa899d021a2f1442388491332201c4058859106a05941688be5110e207c4528beb010e0a941ba838713a226945fcc7eb17ef0d343d74beb933a08bc5e98beb13992fd6117823713822f044d4871513922fce37387611389098613087ae97a71c045e989c097e32f944cc4bef86ea2fb640f88a497d713ac4d28be9931626141a6832907aa0f4c04d4be78b0213f43ed4be585a22f8e016802b05dd2f861a687b086e70d344d2437193520db62388bc885d31124250426186a60bbc4cc4003845e04cc0d780f9005a00ac14f826106e20dcc1b68003046e267436e8701139a2f144cc82e917bf221c5ecc81f12ea1f7211fc5b70f59000e0d7829f04c20db41b9837100b2000c4c18bd9047d2f762c087e517b723f44ad897a97b327041178133005a00ac08189b117a627345e089a90e2a272437387530fba25d440f888705d226644d28bd786a62f563fa87ae97a71c5c5e089a897a320d4465c95311952f360438bcd10652f3e22486d290e30d145e3423f847e21c45e6c80710f6098a5e5c5490ac52f262cf8596975f2ebc4444bc78752102a43fc85d101e21fc1314bc586920c9a5e1c7f30f592f0623886ea96f711c42d58b7a84c3016402b800300020594130885d177f24fc43f4bbd85a20e1c1754bbb8e4a1c9c0314bb98b4216525dbc6d10d9e13943a08072976b1b4436784e508992ec62888bb097670af43b3809a97630af404d4baf92d6255a11cc107020a08e25d6ca7501ae2aba5d5c0cb0ac12ea60818312974f10bc2af4ba5846e0c425d1ca751743040c06b85830ac22e7e5cc88f8973b205444482ec973703442b04b99903e23ba5cbc2270da52e5640f88f90b012e4e2d68596972320cc5c7c063100e209a400c80100212e3600880631002258c4124b8b92aa2e264bb8892970f0f043ee4b8588e2164a11dc42f161508e611c823b17070044043880512ca20ca5c0c833010d2dfe3e48b7d902e25b25bdc49f093a13742a24b79822e165a5bacb75157d2dde59086f916492dd619b8a8896e72dcc5aa86f916b12dce379870516c1) (q (ReplayFast.packedGroup 6 0x221c40f88a506ee23461df832484c326c4130813319520d942d385a10b5626e44d689a9134a00bc01587eb0fea27444e485f91935233e478896b123d0d9619687b284c326c407c836517d2169c2d089b9135a233c1df89a511a223d440d888f04c226741a68ca516f62fc44d048d1805e00ac61842618f5e09841a982cf1331233e2d389b90b4226b42d589a9005e00ac01488cf185e159c47788f1103e20544ba88d10fbe18d43388bfb0919233e017802b0052233a5f4c3650f59233e09e884f102a23c46184817883a11f21b2c9b101f200bc015802906ca169c2d085ab137226b44d489a50fd61fd44e888cf13910d961b289b101f200bc01589a50fee1fac4dc89d1102e26b42fc856711ea206c44787b3005a00ac1a68353133a266418682ee902f1fd44e487eb13a21fdc4dc898b130a00bc0148bb90b2e18d4229850f18d226a4292848d11a6205c49086730bca17ac2b789b5083a197c23e809b18fa26741238be898fb0f043e189a098d3165c2388c7d13810d964d880f9005e00ac01489a50fee1fac3fa89b913a227241b285a10b5626b44d488cf8bf214942b388f1102a234448f848d196619ca1b2c02f005600a41b289a90a4a233c4d685f90ace23c440a88d1123e123433984530c6a1662467c525005e00a45dc85970c6a114c2468c69119d0d96017802d00560d944d685f90ace23d440d888f0f660d341a9899d13322f2616782ee86cb2ee45e4863508e227043aa87df12f6205c44b893318ee0d944ce4cb38c6a2fea62ac73f00e530364c589850b2a2f24287865b013611c44e0802718aa272429f82c70de61e744de873f0e8230340f5807299631cc43cb4c7d8dfa265263bc34d0f650d965e4845318ee31f2185c75b0fb5000e001830b06ca2732657c4490d9932b63a18745032e01ca655c73f0f39328e0f58c898e863222185c30b0206267407c8ca3077e0a144d24b7d96fa222a643c5f9190e3172653cb7d11e5328e07c80030616040c4ce8ca3194e32a619687ae994f328c19689a50fee1fac3fa89b913a2272431f87df12ea207c48e867b0cee14942fc89a918da26b2651c029005604f4426881f12ea328c62d899905e6213c40a8889005a26941a68ca513420dac1774ca5879a0c92651c9a50fee26e4650c63f0fbd0c2e001830b06cb0d94642c3411329216624689a8900f11c43724365805600a4642430b80ae06bc000898306160c1c0868847100e21640b2800301f227341b283bf06d22dec4cc82f306762652405c7db0fc32fac48e42f3805a00ac014813d05e619d6639884e86cb273402b81af0002260c1858307021a211c403885902ce0594424880b106a23644d88003005e00ac1b2832d0fc21ec42d385a1137226b42f385490ace23bc478881f102a240c48f805b000a18ec2eb8675193f13b42534c9d8572026a64dc5670a4a23cc33e8c99902e24823f0c989130626943fb87eb0fea26e44e889c90c7617ac33b891d103e25d43f08c8f8eae1d640434c8791ea1f3440d897097332e644ba4365805e00ac014813d109e214440a8817111223c44908be51332321c1b285a70b4226e44d685e70acd321e4d287f70fd626e44e8863b0bd619da1b2c3490f610c2e4d88003035e00ac014899d134a0c2c184830d06ca323c6434c9790a6206c4af87a8992b190c649c67b192313cc3ed4c8f934a00ac014813d109e20544448260991b0d4c3d84365805600a41b28c87990a2732639c96b111131565e484710df227021b2c057131200ac014800113061fdc4dc83c70782059442c88071066021c3218c5512ea207c426813c8617000c0d7802b005231cc185813d109a214c40f881b12ea257c1b24261805a00ac1304365990e0d92645c6530b29321e6438c35137124be4b5892e99131d140394c8780ae262400089830fbe1f74321863b054e318263bcbc908e231da639c00301f231ca642c7a9027a320e4af8c81924a214a639cc73066a2652639c02f005600a409e884d109e214c40f88151036224c4ba88f112be31ca63fc4710b3131f618887a10dc131ee222856e98f3205c4ac485792c6215a63bc9c1046e265263ac7df09fe1f72639c7df06221ea431a87a3139a158c5dc89ac98c3021c0b3883318a7259442c43658f522732001c1af01f204cc0018103134a26740e88c6113720d941df863f18a627341a687df12ea207c47787af18df0d343fa89c918ba26b44ca8715135231b62db87b298a718fc63848b5888612ac2114365934a26741b2828513990d964ce89a513720d943d48955103e25d402b800118a6059442c8807116a18fc3ef87db05520f2a629cc6d13a10d961b28c651332314c633c02d0056305a1b2c057131200b4015800113061fbc3d489c912aa255c31f881f102a25d444487df0fb60aa43ab8087106630a4403899910b20bbc179836502c931864d2899d03a2015c4c480010cd6076442f880310ae05940b38c670c8e31cc4e687f718de27440168c6118b62ef44cc4c6f8fee00b40158c6f13320b4463082ee98e70efc638c7a917e61f7a637c7f1131626141e983d50136009c1d4834508160bf4193828d041208a4166824b0e7a14dc5d9879298cf26944ce802d0056319c4e6834d0fee2dec2028999070231841794c6798ce27444d2899d18db00b46148999182a2ef2635c7570fb5) (ReplayFast.packedGroup 6 0x348e60c85609a43045c1a581589a3f02ac054808b011221c41f1840690e302ac05488709a3b344403480650c66194c3184d1b88b614942c088f9103e24743394d1988a62e5268bc8ff124a226268ac8fb12d6252a689c54708b610bc2c08b9f0abd344604680890bc219a264ccc9912b1343e1c087cc9a1b0bbc447881b903623d467e452b8a5633f2685c4f112a9342608185829a0f23bc081881f11f2160a680cd0105d934162a3855e9a0730cc1894d0189e2221a67fc34d145933f62a3856099f709143774cf9848a1baa67bcbc5145933d631f87da99e70b5c1894cf186920bf21cdc3bf0782101c1cd8a3099df0d142054ced865a1ea2675c5e50ae933a62a8880099cf152c2a68b8c99cb1f9c3d74ce38276224e44989771099121e2c28487027120164b2880497232e440434ce18206161266fc0d305d9308606b8c2099bb20940314b7f96fe256266dc54719b3035c2b0480386822892400c8031001335e22d858099ab035c1764941810e1d7c41c891912812e4e08b8b9299a7035c10c833b05dd33464b188d6876f107c26c8450876b0edc03683b4999f082418f8300999b1aa45b1876116d132ae29e8caa981f0eb46074ccb89c213743664cc98ed2090c3734cc783d6188c3504cc58e2a1bf458a847116c5315e23c8c569987138c2264cc188ee32fc372859b0ed21d9c08f809a997f008c23b86e50dd61da41244cbd9692169c5974cbb99762c2c2d38b06997716ac2de8b2c996f138c2284c97992e32dc65cca8b0e122c3265bc7150e0e2a5265ac7690f35325e64b8b58996700d401b89ab0e1e1b444df4c9b8676012409e4c9796261c3c54d4c8798fa2c3c3878a9698fb1bd437b8a8a930b18ec5a248eb837a0724203485386e2265463e80f9134a0dc44ca8853067a266419b899d1316261461483d307aa23ac04d4be98b7e1a925d9c3a905fd23ae4c589850e261c044e489c11766222623786e490a70dc44758999134a00044c887a9000a255c4ce88150696222442948eb86e2265463e8995190e26c41b888eb17d226b2643c371132a31f40008c871321324632c869c91d70dc400089910b7203bc4754c8781f216b464389c1191f11c42cb4c87932a1c041b8485381f200b401582ef17ca214a642c79d05621e4a63ec717135131be10482fc91ab251c46a4c698cb211b42cc4c6388de315e3b386e498830efc3ef4c318e421b3260bc6370ced3036224857697e30f046504be98f5231744c4cbfd12ad1bb611786ec922b08bc37348eb8e1a26f445bc4490ae522461aa87b090ef1f2441dcbeb12cd0dc64e68371000220ec4c84853859e2684652899c907720ec3d74371939a21dc5f48853000226444d287eb0fea0dc243bc9cd000226444d885af0f66214e000899110770d5c4d2481997b61602407c95b11f919c61aa87ae8a572e7c2c044f192ee23e21b8c9d1139218fc1b887b288cb2e643ed43718b76170c4d689a918ba17e429288f3193219ca15fc355000716bc3d9400180062734642800080af021c1e58837127e22da000c0010206267400189cd020203e44d2802b0052009c3d4895712be205440d888911e2214c62e813d135a015c4cc8be513420f3419589950e021c3438b89c1137a26a412284490da21b3414a822680af1ea44ae881910ee255440f8975134a015c4c4802d0052260c6148345077e0c9c3ef87dd194208bc32681d910be200c4188087053a3102000c0f9000627344d88001067e304c017802d0056222447882ef0f46158c4d682bf13290016016802b059e305a000c003139a321400189cd000a26744d280f9133226c461483bf00ae262401580290002260c3d4895512ae25744af881f102a206440d897511e2235442987df027a06dc338810d03b20c3e422896310bd0afe380871706e1016e2788c90800b266441d80290056000c4e68339136203e407f89a5192e04f40e8805b00ae2624017800513061ea44aa895712ba207c40a881912ea23c443b88d5057e1f743ef84ff0ce226e40ec885f10c6200c4078831118e24544758bf111221194328852b179612344d689a90b3a303215fc02d00520efc18783c113420e5420382bf188120ee41d89b086e30dc44e04c2f805e00ac62b4859872a0bf241dc0290056000c4e683390f52257c40d8853027a257440c88d512aa207c4ba89a501fe03e402b8989005e260c41d89b903b21fe442f89c9100620c45f887dd0fb60f1c0438c2b09f613c42d2885897e326244c18c8e907700a40158003139a0ce43d4895f1036214c09e895d103223544ab881511e2255440f897501f219c43ed8753132a1c04631870113821c5c23889a88ce300bc01580290c6a19c43378567135a16542cd859f08a62162409c91b04c3021c409883a800703e41308103133a000c0998bf119512fee1c3837697e30cb4016802b06ca2fc44cc89a50fee1fac3fa8ca5137227444e489a10c7e0b441c38c8705e226b444485b7102a26a448f85250cf52fc61b28b7b077e26943fb87eb0fea26e44e889c90c7e32844ba881f123a19ec33b85250bf226a42db89ac914b151c602400384c2040c4ce80f9000622945fb89a4914b22945f4c9b90fee2692452c99d17d21eac4d287eb194a27444d088a5133230a41df8ca112ea207c4778c6e97d3267463b89a4914b00b41688387177a))) (q (ReplayFast.packedGroup 6 0x7d605481f4809b010402641f7815207da0f8c0a903e12ec60238bb08243010c09041238086048a093c043024d04960218124849b01141264249808a0922094c0430251113601b844c845b00d411641f3815207ca125c0450495114601b8450889f00dc2274229806a08a2115c0350455089e01a82269a2b136468a43b7806e0eda706c6a30d3a07b42e54e0b8f2a14243ce4e0986622ea24b4c9690f51381e1e387dc9c0b302c67a488b92b6222a4acc95b12b21ea2701c63f1bc138063988b229bff10fc211496992d2255a6fec54f163137ee29e86a29bf3033409b4df78e661cd403948319062021a145c28b04e137d62ff8df3871e1f326f8c2a9054e0c426f7c3c91bdb19143ef4deb81a60e3c1764de983160bb2416c063123220b26f3c6471bcb153c2c04de38bd62c6a6f0c2cf02060cc418a8d170b0d377e62588fa9bbb16bc3d84ddb8bfa1f226ecc6a9163d201640280109187246446148c192a623026ebc0cb05d922fe4b288be91fb256c47e85829bab170c3da4dd383a210026e8c7531b9f114c3724dcd8bd61f226e5c10314dd372641d87ca9b8f007c063837f0f8209c24b4c96b12d21f2a6e2c5c30f65370e26d874e9b8310fc3664dbf896e108a6dec54f163536ee3e08b229b731fe46dbc53f0f3536d60398c55888e1b323a6c74118a91d2e3a580710e99231e4b188c69b670b5c1e083769b632e1c55f4daf848a0caa6d6c46f0dd50f760e481cd17710f6e1ee809507b536ae3d48d0b0b0d35c64b689210bfe35c43e64da98792193c3ef4da788f6141428887969b4b0dfc3e082b704e11896313862500e5368e310862300e518f631e867b09de16021d9c06f00e20eca6d0c1cd07bd367e18082fd033a03d26cec3d502260c925dacbb51b3700dc3684d9989c215024a5c94b0f49365e24186729b2b10bc5844c9d808a32726c9c033006e15ca6c8cadb15b22b7c6c7c549174d363633a82ec9b170b441678abc9b1316842b84d879432026a6c2c1c90b35360e3548b5e9063258c4184d15883e12ea49ec7a51a2a1602412c0630ebe20944b1893c9b03021c0848837127e212a6bfc2d105d5206e06b881b12e135f63988a54996302b40558761196135ee2db8bc69af31c8c21787c9194e157a479c95b11e524c64ad893090a3256c4284d778fea1eb26bac7f51919234e4ad88d29ae7167c5c24d71830a19da44dc8bb113535be21785669ad7209c6b3c7bf14a9353e10c82ee99ff2fcc3ed48279a52209a1cdc0ab01520efc1cd8cff08110e6e05580a90735209e41385e1015a02a403280690c5e1a946b58d4f149a209c03280690c5e178405680a90d4a359c3828a589acb1f246b2896c9ac702b405587211ac61e5a6b6cd6714b1353e2f080ad104e02a403280691a5218bc3528d4f1ad729746b4c7f71469353e4138d2900d201942f080ad015218bc3528d4f1acf1fe451a4d4f904e34a403480650c62353c52c4d6592b623f42c04d4f8e222f1c51c4d398a9e335a5ffc0ad014e1be469c849e978f02b405382e8928b251c4a24bbb82b6288240fc81f0b0125d639e80ad01561f9c3ce482780ca01a46b28827148216744ba48f591ea2ffc17648279aca0194034882714ba16cc4bacd290c6123e63aa845b11e320643ed48719a2e0c4a41ac0ab01520d4c5e34239862608e41884833906a021a413ca450c8e3594522854f0d26275c04e898b0bca21c43d4895712b225544b5895b12ee23c44b4890512f623e42eb85d90fb61f7c2c08583055213f40da8415010e20cc4b2882711b2353c51e861d14c225d43e487cd14b205fc5dd4d4f8abe353626184a690e335943498a450bca353c30e8a3d10e228842df8a39065a153c05580a91ace256c4bd8d4c9acf23cc47e855f090a1602438c339067e28d451688711451353e1968d650d2617946a78a6091af258c46b84a69acb01940348d290c5d34ee69d8d638ec229526b0c415094d357e3a987989abb0cfc3d44d5b924219f2491c9251245350622186cc9a3b153c6844d118e421b3a609c3870f99207e278891c902b304c4b445e19a22178440a8a2d1a82298468e86350bca30fc52e897514b2207c2cf87111471207e4ba8a590e0a207c5264d578eaa1f6a4bac0ad0156355a40fcd5b103e25d43ef83c11a91356e05680ab014e259c3e487210f3a296438882e9147135661ab8a348bc3023404485e0902b350453086350bca02340448815065a28d42f080ab0152102420583bf07021f7c6a5c83b0f99205640a8d4b0f5229726abc79d0f361c843a98d558f92354e41d87da902b354c52c8d4114c218d42f280ad01560234044895512ae207c40a897512d21f6c3e487530e4217843cc4d539a9629746a8c7131449353e05580a91a9e25d440f89670f9a0e042058a349a9f02ac0548d4d8fbe0efc2048a349a97347404680890b42352c3d885e18d0617826a5c34d146935266a48a308bc317843324d498f8229526a3cc4b123d35163d9834d0ffd350e05480a7022e0d3c0ac4d419a3a023404486170c3a199269fc15d0bb134f62d788909a7702b405587e70f3534e62388a5097a32f440434d37815a029c69ac4710b56127a699c5ab0f6534c606b82ee9a5f14943394d2d862234ae4bd889792b6225a499c95b1265347652a87b91a3934a63dc8a549a4f0f043f24d2581ae) (q (ReplayFast.packedGroup 6 0x27344e78a5d16a22a7450b8a5b16b62d145758b71166e2ae42f3854905a22c04725897b12f225fc47988e31206248c2b08e4f8d561ab42ec8677016605f406b880102c2393642f81d69c970b442a485e704321f7c3ed83c5078638c419d8e491242247c479880f11c6240c2b085810d561ab42ec80b309fa2e0a724c5490bce19cc33b805b1056218c0eb817b030617642b088f3120d38c63ef8e491242247c44589031c6235fa724c7df07860f1416886730cee016c0e88b81080a23641c08c0f1afe12fc44388bb11c2175c35584a68d6f1adc723ca870e1a2b8a71ecc5317011ade71b8e3d1c862a4c54f8a95151a2a0c5478a9105a2153c2f38e470d6e25ea723c5e7132e28943ed87530e0a2a6c72389210d6f23cc47186b70abd391e33986770a2e07443c98405075a3222722c5e712ae257c5fe8903120a248c2b085d90bae1aac3568673016613b45c14e43867a1c345584e3d8f52255c4aa895f17fa31cc48184f117d6248c3ef87db078a0f0c71f82d117ca38f45498a95151a288c4ef8a8f1522153c2c085e70bae160c48284fd0abe158420780b11c831ab45c14e3f95522abc4f18a27155a2aac2f385490b02158433b85d90b0613f40c180b3025a2e0441f80da9c7b1ea44aa8beb0fbe0f0c1e287db12be248c278895712060b443868b1f140e292c5a48b2f167a153c2c085e7120a175c27e8673083613045c088d9094d38ee2a78582992b19dc64a85f7172138de71b8e3995120cf45524e378f52255c4aa8c7312062fac3ef8af115122a9457b8af915e62bd42a382d104320bac2f38e309c6738cc4bd8c790f5238d671a8337067a2a8271aca8306662a12719ca010fbe2b0c5628ac9150a2a845658ac70a8e0cf416882190bce1ea44ab8c7312060bac718c3690bb138be7168b3b0c8e2cb2716c63b0c7e2caa715c2d7062138a65a885eb1689389e283850f093d38964e68b51142e296c5b68a7f0cee19cc0ea81d31c47148c28e8b909c4303c41d382fe9c3f040c2c34e1d9c3a2a141a08a669c3b0ce419b8a629c370adc15d820e9c332b4c5008aea9c2f011c02185969b3729a45008a66943b28245734a19969a17ac5a04a15941a2b5a508c3c1157d28365008abe9413280456749e993d22d9a502c0351b3528061e087de93fb02543334663806a00cc18046618cc6025c33049f99a2e0c524fac7090e262d6a4f8c0a7009d27b66368c9693d31c8c5ab49e5953a2bac55c89b716b527865398103158d272e59585eb1659258e4b189cb0f9127762b9819f0add276608e832493971f2c1c38aaf0bd62ab24dbc3870e4625dc5be87ca931f011c02286ee8aff15fc18a4965841625924bbc219177925ae18082ff052608a24b1c9630f912596144822692c72b842f58ade804b272c012495b9366258a4a9c9af12b525464d38952929f267c4a8494d93a6253a4a5c9bb129925264e7894a928f271c4a4493f9356251a49ac99b127d24b64c989349257270c4964929937e24aa493c997125124664d18926917326dc48c409b931e22e2020c0310081013e018804e809b00c4026404b813e00e4025401d803a026a00dc01b0135006600c809a804b2854012496393fa00924adc9f90049254e4f8802492a327a4012494f943a00924a6ca050049252e50c802492932844012494793ea009249fc9e5004924d64ee8024925b2834012492b94120092494c9e10049249e4f680249233280401248b993b20092048c0910049023e0478024808f011c0124045808a0092020c0410049024e04980248087010c01240639172018a008c8b90021219645c8864810f2464043491192322442433c93f10cd20ae49f882a902324fc408480d927e203246ec93f11b920e64a988389013254c40448a192a62282436c95310d921264a988489083254c420482392a6208a358c9650d6124964b28934921b259448648d992ca236243dc96510f521ae4b2886a907f259441f48b392c622ca43cc96310f121164b1884491c7256c471490592d6252a481c96b1209229e4b588a691c325dc470420792ee081a45dc977120522b645d88ac90ab22ec42a482f924a20ba484c925121123fe49288fe8a03251c28044d5928e13523d2c9510f4923964a787a491c725343d248e192921e92358c9270d61219e49586b0907324a43584837925a1ac2280c8e50a01135647084d4905f238c26a420790ce081a043c839010d20ae41b808680c720bc03148299052018a408c82b00c500464088010901b203400848099012004270ac6f91c271c0454d4e1188921b42660c01d198132fe00e8cbe9c1f1ea45a84da7808e369a68fc3a91a3d36761a58d9c998b1c4c6624cc78fe2331a002c3330009042e01d810a858b028c16241d78142075a0ecc0a103b1037601580dc8587028c161421d805a0872086c03b0219042601d8108847b00f411e4461807e1182231c03f08c510d60178434886700bc2194439805e10e221bc02f086d149e0528526809700a40254529814a14a2296c0a50a59036e01580da906b1fac41a4d99815a36626a1c5af1a85205e0238816998700dc6614cb7806e32da23fc04708fd11ee023847a88fb011c23e404f8082013a2a0c0ad0a81151605685448a8702b42a140f3806603ca07ac03301e903de01980f6859b02ac16642cb81560b2a0f7c0a903dd) (ReplayFast.packedGroup 6 0x1ec41a6834f14d50a162a787a71cae0a141df8e651576286c52f89d1153e0b4410c8ca1160625ec445880f11c6160c35586ad1c6e17b42f48e511cea2a02732ce79077e153c1688e651cda086435686ab077e153c3d38363194225ec4bf8e371116203c49185ed0bd216042c184f5007e0dc47288e7f07b629ac741c5bb1d030d3c3d84e7f9cea39ca142c2851cfb39e455d4e7b81f20c9273cc7b915690a161428e77953e39b63dc8a98850b0b442a787a71cda0a14650897b11c638de35686ab0d52153c4bd8979101e240c2c085830bb2175c1b881631c6d0a16168854f050a399648289790fbd0a162f485ed0432153c35586ad050a286c52f89d1194225ec5818e751116203c54085831ca30cec07e8e511afd0a162a78ca112f6203c2c180f91c8a0a1473a8e731a12399273ac5bb0d6d39ce3dc8a7a9cc706d427a803f07861f6c27e882b1062210c4318e730bb219dc0af8e629ce70b442f685e919ba0e0c1788d7f01620cec06e4e6d9cda0f04738cb031cdf2fdc56a4e6d9c8a2fdc735c3c11ccb1ee45674e6386d2075c19d8d7e9c8b1ee457e4bd1807e0f0c3ed84fd17a2118a27ac0a5014219ea187c30f077e13d2522ca45003a006400d88b89c87248c2c08d91890619ca46dc4350022231246bc43511ae22f2241c41909de15842af80d10906132473144f59c5e364427a87df12f625e4479880f18f239147328e6b1cda153c2c0858311b62a347218b2691b7240c5e585e70ac2175c2af80b1082a130c21788da9cdb2cdc7218a8e9cd72d6c7218a9491b700fc46d4e6985a22412732ca91168a390e72187a89c8b2a4c5a88e431c1d36467178ae115b626844f58ae315462b7c56e85e70fbe39ac2a4897b17fa240c4078d911a0a33f42ec85d7090210ac06c80d11cd113d67308e2f09ea2cbc5478b2b15562cb43ef82190a9239144bc46b786ae1ec227ace410a8e13d44de8a0716922ac42f382d10fbe25ec4bc897f11e6203c47189031246157c67e85810832175c33984c30906034473244f58a8e13d4557899913c61f7c2f3897b12f223cc40789030abe33f42c085830bae10bc218842b0162236a27ac7df05a2151c4bd897911e6203c47189031796160472b85e70bae13d4723430f8d6e38bc1878ae115b626844f58a2f15c62a8c56f8add0bce15247358bfd120636442af8cfd0bb2175c240842b01b2034473488ff09e225fc48e87df0fb619dc0d584f9055238f671e81649cd316042c18e69035e24140b282d31012216a735cadb15c22b7c2a485e7145e27ac47d891f12f216042c186730cee1f7c3ed84ef03520aa4130882b119a23b442e8e6d0bb2241c4798d910abe39ac24084310eaa14a2736c1a9017205ec0b24e6b95b62b7c2a48ae10bce36442af84810856118a733c34f0f5d0c3e717830f15522abc558899913c6289c5568aab0bce15247338bfd1206157c2ec85d7085e10c4215816102c6236c2c088ff12fe1f7c3ed83c306de13e45c089050d5a201246dc4f51cd2241416e88da9cd31aa43568e4a9ccf2aa4555854911f625e42c18a0101f22a841428aa4861f0c3c730cb291cbb1ee45914e378e1e392a187c2d11c5e0c3c4de8a0714962d245978b3d0bce153c71b8bfd120624142af8cfd0bb2175c20980d701a205842618e610b023974732c4f51cc710d445e88c710021abc2314e6191fe13c44bf891d0fbe397e1e18e489cbb16042c184f5090619cc48e8beb0fbe280472dc3c31b01396642488329c6f25e45008acb17ee2be2187c2d11c5e39042a4830f1526288c4ca89df0bce39645fe89050abe1afc71b4e59951e152447d89790b06280407c8a85050a2a22718ca01120a25e2187ce2f0f4e38c41878e5796a6393e3dc8b4c861f152416885e71c9e23ec48f85810b0619cc33b84ef06e206a472b832f06760c3c2ec890711e6391c471430f8352057c0b181d7061e042272bc0a509de00fc10c85491cae1aac3568e4711de23dc45d881d0bb2175c6bf815f02c613047284e478d5a1aac354803f0abe33f421780d11c8d395e05282190a920b4447188e50f4a241c604881d0bb2175c67e8d7f02be130406b83831cab075c729c81110c5393e2f3854905a22ff448189051796157c67e85d90bae1aa435586ad085e10c406c80d701a20584725858109e22474339867709da23760eb84a711ba218a725c03f09ea391e2318011119938c610c854913662ce45208a3f13f62cb42f38af31c8a247c4bc8a010fbe2b141e283c3069a392419d8e309c8b27ec51f89b11c6f32a471b4e41968e38fe3dc8b409c6f0b445fe8c73120a0bbc6bf86ab0d5a0364068838310023374719c5f70862157a46dc4a71012236a35bce2f0d6e2c9c4e68b51153a285c5ad8b4515d62dc459b8ab90bce15241688e3312f625e44bf88f311c6240c4918e4f19f938ce5758b0105a2179c10c8a5b142e29744e789cd1c32392c196834b14fe343606b8d0c8d6f391c7178e371c661adc196834b0f52255c4aa895f17fa31cc48184f117d6248c3ef87db078a0f0c71f82d117ca39045498a95151a288c4ef8a8f1522153c7224e418fb631cc5fe8e53163e28ec4fb8b1b163229bc10c854f0b020bbc48284fd019a1aac7204e539ca6035c177821916922cbc59e85e719f9394e4ed8a1f14ea39245394e5187062e3235bc6b7164e)))) (q (q (ReplayFast.packedGroup 6 0x397c7394edf8bf617dc5c74ed9867a3a6e1688e9a9ce739dc19e8e610f52255c4aa895f17d6248c72087df07860f1427a890317fa15242f38ee31c92175c2af85610cee002c03f84c301b223726eece7316522d1c5b8863b1db21f7c5008ee315aa2c0c540834d1bb93b662f3854912f623cc66c8ee5150139ce76c8edf1ce53b962d787ac99cf084c10b8ce69ce738fc3ef83bf06c639cc5938e1916023b8c75d8a7e9ce71f7c72e8e731dc7179c2a482d10676035c66c88ef11ee22ec40e85d906d20bb2770c33b1807035c6018cd89db33b647434c9f88361ab4402801110c2237c0eb86790982327a76fc63b1c7d3b6676c8e3e9dbb152c2a688009db716bc35b4ed992f623cc72e85490bce3364739c7ad0b5e39ca76bc7b9141d3b566978a7c974f15242f38ba69da725ec4bf88f318f2248c2b0855f0f5235743398677019612241968e3514c6074454585ad1da3045c0aa4ec781ae298a742c55710110a1614280af1cee3b1c3868e849d8f3a1437b870f1da23a7461f8ec69da330fc5b84ec79d8e2d8a767ca4f14162e42766c71716190a161428e569d97168c762c1170b290a161428e5f8c76390211ac1d70cf908ce11a823317050a1672f80af050a2a7c5b88ec51d931c045b24ec58e2e1c4c58b8b6f1ae60db462b8ec49d7f1f6c3a988071cf31c5c58b42859cf20a1474387010df21bfc54d8a8b0e7a32ba75ec51f0ce50a16142897b18f23af475f8ec79ae60db440385131d8b072c3324ebf9d0e27c43d48d5d065a38d419e8a8b14c61c442d18117153616540ac8c571d7d3af65b18e8b152d0a163ed8e870ea60a1440386e508f2270c75e8e8f0e223a72761c6d10d9a3b0614a82269d7b1cf43c949c399961502142c7db0ea6270c5288afb050a1cf43c98795059218946658ebc9d7f07043324ebd981e1f5a75dc34b1d73045c1924e9b8706085c1754e5f987e02ba4bac5570aaa05845c142859d361f6a057ce2f050a1acc4ba80af16522d1c5a98abb1436297c4e88b39153e151c2f382d11c861f7c50083c507862b545818bf716e20cf43d4895712be2ff4491856101ae3922721c54712f625fc479880f1c86238a68cca011ce102be0578e2f1a322c6459b8a8f147e27ec5958aab165a15242f3833d0f52255c4aa895f17fa240c5f589230ac217643ef80d702c2397a68cc7b9156a38bc05787b916822d3416886b31b22346454c870116d136462a7897b12fe23cc4078c7911c6248c2c0803f1d721ea419e8a8d132a364275cc03f164e27346c84d198a9e346275bc8cf0abd2e565ca89549ccb248c3394d198fb61d4c54c8b6916be0cf43d486e51a3225526c8c5e71b2102be0578e6490171d544058d2e815f1ee40578ab49d6b28045508bf7154902be3dc8b41015e2d32758ca011c9f2b245fb8af69b37109410886d0815f1ee471780af15323aac5678bf715f902be2a78e2f06c63ad424087ad0b8602bc47d88ff17fa25fc5008eb117ee366c7568ac2815f1acc727854f05a21e9c2c0858308a60dc437286eb0ea60aec3ed897b11e6238c20c80af04922fdc758ca6b1d5a2bc2057c2bb007e281401181f9041202bc36788050e6e1cf4464876f09d6118a727c54f13823ac472788189d6b0d8c75a88ff12fe1eb43d785c706ae0d3c50a4eb58a9e1e9c35985810b06114c1b88e4f0dca1bac3d687af0576171c1a78eb38492008c1048bb49c9f00fc1688b210bce393c758ca01159a2fdc57d4eaf97b61f6a756c0d70bce1582727c97b12fe23cc47189231b2125d61428e2f1c9e25d45a38b390a9e3ab456a8a0112f6203c68487ad0b762a02756cbf716053aae50083c1065e08dc754cd2b1c553a9e1e08ba49d4b38dc56249759c5e39944ba8e3e9d47059c06e884110b53a861e0831292eb25d47364e9f8a2211ea735cd0915a102be057810501fa01141228a6692eb39ac747873d12ea1b34502844b0f5a15a43eb87b9181e2bf2735c54f1cd625ec407858108a61c5474f8aef15fa112439b86cc9d3f3a742db8d7b08921edc24e835700993a763dc8b109cd71f7c73587af0f5a0d342db871515dd3a6e74687551d1f1ee45b34e8d8f722d7a727c559050a1acc7178e4f168e2d4c55d8b7116722a7c2a782d1067a1ea44ab895518e6240c4828beb1d29393e73c8e651cda38bc7478e8d1c9d3a6639e86cc9d1b25ec63c8e8c9d2f03b42bb4e898886108a727ce89120631cc3598e871c7e15647278e95867a2f943ef83c3078a1f6c3cf87a912aa257c27889230b02160c27a803f08321b7c27e8e631066084c41c4e8f85a23a3c548854f127a241422989790fb61b6c3a986e5152d3a3e1688e89120a153c71f4e8992ae3a32142c2851d0b2d74187c7b916ad0a161b1830f0ab238bc1428e85168e2d4c55d8b7113a22ce454f854f1d1608647444e859cca39e47178e851d1e38fa749c3c51d230f0c5c84e8f85a2153c48289790fb61d4c7478a9d0de624f46e78a969d1f0b442a788e112aa3a367438e8b867a1ea2742ce4f1c5e38fc7428e6c9d13255c4aa895f18e6240c2788beb124616042c18e630fbd3a16743833d0f522fcc7424e878f722da2742c2190f3e15643dc87df16d2271419e87a912ae25544af8c73120613c449185811cc6160a142ce2f050a39fe59c8e658f722cca728c12d0ced0a161428e409c6f) (q (ReplayFast.packedGroup 6 0x21a451189df10562e0442e816701b20bc42b081fd0a9521a64798b9b0fbe190c32286350fba0a8c650888b0ba20b44434832f067621fc50f89db1e8d21fe43f8abf158a16bc7524f4f81b20bc243fcb9b0ba221fc7a68a3f1e8f20ac5c0885d1e8d3d362d78ec490ff27bc76d89fa90d31f7c32287dd0546222c2e88d7f1d363d24109887e9043190c32285f9182625b463c888b11e6174416883871c9e288c4ef8a9d10622e043d4886918a62e6c71a81671042017406c86b305e23d2e0fe821c9c9f17447274f4985a23bfc17680d102cd393e2fc8c1312da222c47982d1070e30bc727833d142e296c5c08c5317363d1e0b380d91e8b0bc42b08f3b8426152a5cdc54d1735393e2fc8c1312da23cc61789711246259c5f58c7911160b441c387a91afe3bfc74d82ed142e296c10980d11e65122e05783c11e76122c7274f438c9a160a5f3c64d17cd206632688190615122e1e183c1078a17441c385f9182625b44b3897111e62144445880f17da2fac4918f451e8604d65448a85069a277c4ca8a230f4e0b447868831170220cc44e8c5310920d0c06b8cd905e2159c67e854d0a962a3c08681fd06f2059c69981d5151619f424581349e872a241e089df132a288c1e183c505a235fc77f82ed01a2035c5318beb1e86085410d8f329e8b3d1419d8f471422399c5354f479e8a0cec2fc8c1312da23cc1e08387185e3d1c5fb8a669e8f259c5f5897112463c344b6880f111623cc1e082d11e86086438782f101a23d1c31f85470b0613d401d8e5a9e8f3b6c75285c3160d3d0e7a1863f0a8e160c339858111c200ec2414f458bf2304c4b8892312ce2fac4b6880f111623cc1e183c505a20e1c5f18d7f1dfe3a6c176821301a2035c7a24f039c6e3a947818a109c6f38dc5334ea59db63a927a2cf471e8a28cc4f78f329e8f18fc2a3858309ea00ec7994f459e8a3b6c4fd8a3f1e653d1650f89db1e653d0e5fb8edb15893cee1e183c1078a0efc3e383631e762a4c51189df153a2a1454485f9182625b44b3897118f22fac49187a91aba0cb45318f390c7e3ae45474f3b87860f142e88f3b1372291c5a88f41867a1ea479fc33d05a20e1c4ab8c4b18e6229c60987cb1db235fc77f82ed09a6084c0688cdd10ae21e40b38f3d84c60de279dc3c307820f141df87c706c617e4609896712e22fac4918f35065a0cf419d8a1714b62c045698a7f1e6e3ce633b87db0ce607442798405081220c4147885f077605e40eb4f37877e18fc75c8b369e6b17e460989711246259c5f5896d18f2222c47983c3078a0b441c38d7f1dfe3a6c5f182ed042603443d48a1714b63cce2148f0d8c863c32214c83108522e02798ce230ce53cbe55b87551565033e4188b811dbe033c2a58d22819f0354067842999ba10a44024f2d84f60de2795c6ad0d562012794c63f1e013c9e76f8cd90a97152c2a688049e4b02e40864f1d8dca11dc5da4ea9846e3aa43ee4f0f841a09ba72dc3c51cb530ae44a897906261f7c07c8c2a992b1ea44ab8c731d363bfc4af892312aa2fac10982e71e3a0f141e187d90539323e2e187ac904716bc7404821952a0cfc53186350c7e2a3c08b85950b5a1c2c545475d8b5a323a28fc24508f23be2153c42f0ac50a7678781d71929012e16887a912ae31cc17780d701a23a6c77f8be312be248c4aa8beb12ba1dec45387dd0fbe1914321829d0eba20c45c0882110be220c66e8c531dbe075c0b3867d06f6147c291820100960b1412d429d853a0a8c153825b06f6059c38b885b1046012a791c31315a53c7e1518b909e3724142b18413106d1d763d4895717fa3c6a173c7a912aa2fac3ef86430c8a1f744ab8c731dfe229c5fe8213005a0b4478f88a717fa085c1098219005a0b442fb8edf19ce20b45c089050eba0a8c41b841306ea0b9c2b14f1f9e2e3c7c2a5855f1e43104c4824f1f901a202442e883302ce0a8c1bd4f13842a1ea44ab8c731dfe229c1688f171e3e0b9c7894f1f8f52255c5fe8d230ace3b742188cdc9e3b1ea44ab8c731dfe25545f58bfd0fb61f74322864307863c6e41888331702337476f84291e2e202278cc7a912ae31cc74d8eff12be248c5fe89a513de28cc16887dd1b620f0c41888331702217c66e8edf08523c5c404821305de035c53581d7022e19f42ca851f0b5a2bba78bc54d01a2348a214c54b0852157a78ac2d1142e296c78a888717122fb41898e5901720dda78ac2d11dfe0bb40688a1714b6396478a88949cb30c4c6f88e5902153c564538f1386ee3ba41ba4f11884a1b4a787c85f10c220c476f8f0d80b619ca6a1ca2d1442350c5204f0b96663b6c53d4f098eaa2bea783c357069a299a782c0d71add094e129877e9e072bcc53585af1c6d3c062a385829dff0b441c280d905d902be0578efd8f763bba77dc1c1080d3be600e801900893bde176817d06ed3b0636886cd04123b0277acc5310f6098c1bc80b302cd3bce39886ce9de31cec3694eef8f7e2daa776c1d70cf13bae5b7875516c9182e4e88a5f0cee19ec26580631226182a774c2a318c13a8e0598ea29dcf37741bb40af815e39f25c9c47117253a462a487a912ae25545fe890317d6157c2ec85d70fbe1f6c0b084c309f23a42739c7610dc902be0578e569cbf16bc3d8835715ed37764568980850b2d2c3aa8b4e815f0a140578e771bba) (ReplayFast.packedGroup 6 0xdda7cec2d1070e0a8c3ac83750e5e22a4445897697df0b445f74f9b947626b42e88b27067a1ea47ccc2d1070e255c4aa8c4b18e6229c5f58c131bea0ddc3ef85fd0c8a3d82098c1311f293af62fe8ebc9f2f07f413b82628c7b211c4308b8103ae18f27cac7bf15313e4e27e8f8b8b0e160405e81089bf318d431f8ecb151d32a64ef899514460f0c1e282d1070e32a43d4895712aa257c6258c73114e2fac6408c131bea1f2c6bf82ed0bfa0a040668df9171e204466e882d0fb62e0442e887912721d5c0b3872f06f208541314ca993be265451183870f52255c4aa895f189631cc5f58923182637d43e58d7f0bfa0a047c74131891602bc0988ca91f153e4605885530b053e3e5c78c93170118f633d863d09de154c08485869f1b0b243ce4f8b815e122c7c081309f07032c2b84f81867a3d8a7b7c21705e13d7631a863f1d962cda098c13118cd0b164f789e713e60d346364131878204c45198bf7145504c61e085d102620b1478189ef17ee279a781c38705a2222c1768deb1afe084c74d8be307860f14781896712e22fb45f589231eae0f0c1e282d1070e17f47c14f03870e0b444458deb12ee3a6c6bf8be307860f1460987cb0bfa3d8466e882d106224e43218f0306f222b44c087db0eae1cba781c88b17c637ac2fe8cdd10f222161098262858b222c1c382d105da0f042e882c512e2248c7ad88850bfe060c33b86350c7e3e247818f0b8b4216ec5384885858a25c4491896717d62fb44458e9b05a22f8c1e183c5110a324e3218f0d00b617f472a867a910b0e1c4458d7f04260b441768e9b1f010b161c3888b1afe084c16882ed1d362f8c1e183c5182637d42fe8f6119ba2e3c408887910c2210c0eb80dd000e20c4321826306f222ac45689231302324a098c5d1115224844b6897b182617947be888d110e223c3bd84f119023c2c098803f007600e44fb81390276032c3378d890b0e27ea098c001182617f41c387cb1bea17446fc8130800300ac0148001027104c63ed84f1070e1f2c60985fd1bea0f042e886d900b613f43ab867b1e4a04c4100c7bf159d04c61e183c5077e0e1c100821704fe30fc7ae858701f204c412d822f065508061688cdd105a20a442b888512720b143978219187e3d742c3858101fa04c42a8816704b6202410083789ebb2fdc5794f258f7e2c8a36cc3c3078a20ac5c0885d0db137e61e183c1078a0b44321863f0cde20ac5c082f310ba212c5c7827b06f2059c7928df89e173c2c7adc9ef13ee39d44ed4f0b8ba23df4443896d182617f41c387cb1bea25ec45483c3078a3d747858f5b0fb63dbc36c89911cea269236ccc130bfa0e1c3e58df5078a0b445c7827b0e560de40b380c1001a003c47086d90d613dbe2e889ad15e229bc7b78edb16313c2e31f87bf1e162bf27c4cac314de3d3458c4f7d92da0b445f18f5e98cf319c4b68c791efa1ea452d4f7d98ce25b444589711246259c5f58bed18f2203c4698f7c9f0f0f0c1e282d1070e190c7c04f7d870e0b4417683c10f522b4c5808f7d0bfe37ac0c18a7f0cee3e161a58f369efb1ea41c38d7f04260b441768e9b0ba23e142f285fd1ef93e1650b83c3078a0b441c38f839e1a3e0677a8b8098cf304c6fa85e50bfa3dec633888b11a6203c63c8f7c9eff15c45934f7d9ef60b445f18e9b1022210c1c382ed01962e3c4bb83c3078a1ea45938a1716b62e0432185710aea10942248b150a323df406680491ee611542464f7d964e037453f80b70162168c2c18b369ef70b441c38a5b14761c3452587a912ae31cc17680cb0aea11247b2c717146d319e1688c671eca00ac014800117c63dde4478c8102713d5e7b08f569ecb17447b28f5f9152304c2fe8df507860f1416883871afe3a6c7b082131eaf20b47ab837898cf304c2fe8df518ce3d7c53f89db13223da61e183c51ed1319e168863f1ef23ddc63389cc9ef300fc01d8dab142d3dde60985fd070e1f2c6fa85d11edd3dd6224856e9ee735fc74d8f7184262e327b7c63f11520f0c1e282d11eba3d6c5c78e9b04f6221c1bc84f102ce3db62a980b90b053d7e60985fd1bea0f0c1e28f5f166e26c44fd8f698f52255c6398e9b171e2e043218f5a9ebf0f041df8f691ebe27bc7b5cebb13cd3da64d28ebb13393d9e221856e9ec30b4474d82ed102202cc42e81669ebf304c2f283c105a20e1c7b083c5078637d460985fd1ebe3d6c5c78e9b1ecb20744b087a91ec71efc5b44f6195a62b0c3d485a312ae31cc6ebcdd70ae13d6e4bd892110c23d6c5c04f5f87860f1431a86431d962e045938b8f1db3305476c4f5d92f6248442e88571056217c3218f5b80b6075c33d4869835619da245c0af091621a47a34e5f9cbe29d27acc2d1070e0a8c1ba88a9115a222c4b98d7f12ee1f2c1088d1116913d5e44082629eab0b444b689671116238c5f6837706ea0814131805d042e059c06882f09ea70b441c38f5118ea25ec4bc888b1896229c77f8e9b18260ddc3008f4910ae33727a8c2d1070e20ac418885d1ea2304c3e586010c0633745f7ce9b04f62fbc4434f5185a225b44b3888b17da3d241bb4f478f7e2d32434c2d1070e17e4609896717da2fac1bb83750fba1f7c1518869104121fe7a68af290d317e4609896717d61f7c32186450fba0e1c1688bed06ea0a8c1bb896d111623cc2e88c2f1736))) (q (q (ReplayFast.packedGroup 6 0x201c5a54f0387822b2457b8bf71c1f2cec1b18b510e1a2d247078f03103a25cc4b187210e2e32bc5854f03870e2d443868b491676383c6bf82110e2e38445854ee5914e1b0a707cb1d0bde304c4b68c791c1d275609880af1e063bdc7df89b513fe290c7cc87a9168a2754443881d17d625cc7ce87de93ab3efc52189ff136a3bdc4ea82d1070e0d8c6bf8e9b04263b945398f9f0fbe25e462588a712c6304c1bb837509a63eba772cfbf1eb6259c5f58ca11dca2caa7adcfbf1f613c0e1e08fc31e0620744b98c130bd62b1c5fb8af49e0727547e183c3078a0b441c38be31afe3a6c17682131e0617ac31d8c1312da259c4b8880f11762fac4918f5b1f42033431d84f50cee3f14096803f0b0e30fc4fd4f5b982625c4491896717d615647ad8fc989ea3c3433b8e4d9062060c7264f03878227fc5218ac71efa3a0c7818a729f870f0c1e083c5077e0b441c387c706c630542f58c1312da259c4b8888b18f222ec5f5892317c635fc74d82ed04261ea450b8a5b1f863f1e7d080cd1f8b18ec786867317022e3c40284c10aaa175a7e1cb0115a6296c50b863b14fe3f061a58f38982b2d1440a8a43136a30544ac8f5e93ab0b441c389d51f7e26d44ff8a43163617e4609896717da2fac1ba87dd0fbe31d415186451ea13efe2f5863b1f47304c799c83b0fbd26162fc8c1312da259c63c8beb0f5226143ef49d587823ef47d182d1070e17e4609896d12ce25c444588bb17d6248c5f18d7f1dfe3a6c176821301a23ccc31d85490fb6175c47184f908363efc008c4a711be018c4ea80109f7f13043394f3381a217e460989711246259c5f5896d11e60f0c1e289ff14863cca7decf3516362c9c7ddc5eb1f692e0e27c841b170506be0d780b902cd3ed640a8c129eb3146422c848c988b06c47b046c381660de4245c2a104c504c624585d1015e04c45498b1d0d86318419e833b16a2311457b4c61948e26e450182d1070e3eac4b6896711162fb45f582ed06ee1f743ef8c7502fa02cc7ac81b318c13eae168838718261f2c2698bef10ce06040c583771e3f0bb444588a88d872c7457b86c3067a0cec5a88c459cea29d2361caf707822b241e286c317ee2d42433c6051022243a361c815070e1c3452389b905a2304c3e58959115219740c58c1505d9197626982d1070e18144858913121e215c0318e9b04f6221c1bc8167001a003c060870110ce2382098c48b0ba20b440578387026219745468a23132a3c7c1968c450fbe25ec4bc888b1896229c6098df50f960ddc1ba85fd04f620a4420886d0d862a747d58a6306622a245fb8a849f5716ec3d846c3867e1b0a7d4c01b124d1b0e13d8fa701ba0bc40fe86c29f4f003405982f10d871b0c10e4c45865a18fc5478df9188a2a726fcce35067e37e45314f1f932a288c16883871dee3c7c3ef897b12f2222c62588a71afe0bb4609837706ea09dc0fe80b30bfa20b4408888110ba3ed40b34f1f9dee277c51182d1070e19143218f1f12da259c4458bed17d60bb41bb83750fba02cc7744f1f8c7e2a3c32186451dee277c4ca8a23070e304c3e585fd17a61ea461f8a9c97a70b444ab895518e6229c5f58d7f06ea1f741408f1e8cbb0b441c38fa717a60cb4197833d06763ecc3ef897b12f225fc445880f114e248c1bb8375189617441688387182637d43e585fd04f619747ad87b11b0f16ec78584f513223eaa32ec5d115a6273450b8a5b160229fc41488111082217432e8fa9166d197652e8ecb1d72197c32e83d31b0d3ede00d89489f6718fc7ae8f0b0f613d765698f5d14fd2f4e7d385d105a20e1c77b8f7b17a63ec677b82d1070e304c3e585fd17de36343ef897b12f225fc44588a712462f8c6bf837706ea084c27a8faf905a3eea6c6cc130bca1e9c16883870c7e36346818faf145628fc2d08d891856032c5ce4d0386e22f8c681899c9f5f19141c387cb17de304c2fe8ef705a23e7440880070076279c42e831302ce225445383769b1b304c337863f0c6a179416883871f623ebc04f8a3f1d9636245dc8a1f019603e46c6813a9f5f304c337863f0c8a18d41c387cb17de17f477b82d11f3a2044003803b007227ec42e8ecb02ce276c1bb813b10a222a277bc2d1070e3bda7bdc5d105a20e1c7d98bd30ba20b441c38c130f9617942fe8bef1ef63ebc7db4fbb9ec222047da4faf9f5e27347dcc00513393ece2e882d1070e3ecc5e9c96d12ce222c5f68beb1afe3a6c176837706ea1f743ef821301660a8c3228bd29f671744168838718261f2c2f285fd17de3dec7d98fb78fbe25ec4bc888b114e2f8c6bf837706ea33741098f6110f23ed604082629f67304c1c386350c7e19bc7d78fb185e626c476589909f5f3e647ce8fad8f52285a7d3cf9b1f4e0cbc7d1cfa315853eae66e88111052215c4218fa99eda03740b382f1035e084c2c38583082e20227d3c2d1070e3e8c5618fa51def37d44b6896711162fb477b4fa5947626b42e882d1070e3e943ef897b12f2222c44b8c4b114e0c4c6098377035e17f47b04fa593ee28ec4d685d105a218fc7ce8f9f1632312c53785af18553e8e5fb8af09f4337d45be8dea9f3f190c32282d1070e3e744b6896711162fb45f582ed06ee0dd43ee80cd1dd13e76321864505a20e1c60987cb0bfa2fbc5c7882d170224e47ce87dd12f625e444588a71ec2) (ReplayFast.packedGroup 6 0x1f747898a99152a1cdc36942c38c8619141e187d91f8620c47118b8f11061344161877e9f9f3f3c64a4cdf85a20e1466f4fcf8676035c7e88fcf1fa7174419d80d71fa23d8c173c0d70676190c32282d11aba033c4ab807d18e60b9c1774fd1814a028404f867d027a21444904fcf8786190c3228f85019f035c19d82d11aba3b644ab895f17fa31cc6408be505de084c067803b007204e202cc0591f29326631f8a8f077e3aec5444059815e01647928fcf14b6326427a4fcf9ec63ce63ef83c3078a0cf476c8db51d16255c4af8c7312462f9414e86770ce6286c4f781d70fde21845098523171d016602c8c958f762ca202cc0af00b21f7464a8d5b814a028452d867d19333264745405980b23ce405280a11ab53f067628a7e9f6709541784c95992a31e4745863f166e29fc31a81170b362dc458087ef198a2db264acc951b6a3e163dd8b70992b174464a8a7f1322276c0254c959242325278cc00904c5325631f85d1192a2cdc4d889fb0095325632186450c6a174408b85950b5a04cc5b88a1716022c543f78b6d0eb214944188f1882670cf4745895718e62f94025871713e5012e19e8c950095016679c813300b13ce663c8e8b16023e1453f41338c7e36d453f8133166d36d619e87a9175e3bfa099c3bf1d720cb41a58db480b3248431f813300b2018479c8b3713f60cf47b44f398c6a3b6450b8b0114fe045c2ca834b0b5a3ce276cc33d1db13ce649083c30c861914418885f03ae19f479c833d16e22c542928b6d0fde2c0279cc06100b23da479b4133878618fc321864502662ce44d889fb15e61fbc4188f3916693d6e7118234826704cc017802b139a159c19e8c0117c904ce1e186430c8a04cc1968db50696276c09888311e73388c78cc85f046936d63ec86430c8a18d478c8b0082670efc0998eb913b504ce1e183bf0c861914418885f03ae19f47118eb902632a0453587ef14f902be057813115062abc0998aa91e722ab42f58f5b1b6a25ec4bc897f112e248c7d94f5b82662aa4541836315723f044bc8c4b1eb53f0655c8aaf155a18ec2f587c706c628043ef8aa1078a0f0c7e7896d12e231e44918fa3154a1f7c1df8a2713c62abc7e08a649f9f2ae41b18f5b9eb6258a7e6c26306f53f2e1c487cb04f60dd27e1c3c507862e027d9cc4b0f9a0e045528fb31f8630fc555867703a23f2c5fb8aa105ae0cd45d44fcb877e0f04202834d15413f0e5528e7514c9394e33b867303ae13347294fb38c6a18fc55585a117721ec407c832d154a0d345508ea185ae3a827d1c3410f513d6e3908eb09e7304c446e4f038fbe0f0c1e287cd0f9219cc7868389099a2e4275ac3c118553ac63868717156232bc5534133944e26645578a8306c617e446e8aad0c7615240998ab91b6a25ec4bc897f1896240c49189630f9a17642eb8283098e0e2c1b5806311c6237c20d84a709da19ca6dacaad155e18ec75a41338a9218ec2fc8a2713c626647588db512f625e44bf88f31896240c49187cd0bb2175c1c5816106d604cc4714eb18a9218ec2fc83410f52348c4ab80d518963a441c487cc9b6b18ec3ef8aa507860f145008aa1144e278c5328e490696247c6258db49cbf135c2a04db5877e29942fc87cd0f920e0439084050806079c514899b0e1a1c4c38b8ab1156e2a9c1648db49c7728a400c801d003624d26f1c4fd1cb527567158aa091bb1efc55a48238946175a099c41b0ce613b446e413182620d8c05787c713aa0cb44118a931446277c54885eb0c763efc60983bf078a0f041e1896d12ce25c45428a8911e6203c5f589231bc62a3472f8a9d1d06298c3d885a10cee2a3c0998e3a9cbf2a245498a910c76277c511832d067e3ce26f1c63b065a152466c8f389047275409880af065e0cf419d8de31cbe2cec5648b5114ea3a0c4118b1d0fbe17bc7584e5f9f7e2b1c5a28a731cbe208c6888fa29d6320ec6094de393aa0cec19e832f026202bc6f18b3b15922d4453a8e8310462c742f78c1312ce2fac7584de393aa0cb43d78de29cbf2b1c7418a729bc72754196832f067a0cec05781311bc63ecc1e183c5077e0d8c3e38e29142e296c5808c1312ce25c45f589231e71378e1e183c5077e0d8c3e38b831a22304c4b6896712e222ec5f589231bc618ec3ed8e5f147627dc79c8af09cbf18ec47983c505a2152447185d70bb213e420d815f11bb157c33b8673099223726f1c9ff14862b1c57a8a731e72208e4118e2e9a2317e46f14b8387860f141688b27168a38a450b8a5b0a9218ec609896d12ce25c447188bb17d6248c2eb85d90fb613e420d815f04c220ac46f8863094e075c260867893ab04c416880af070e27545498a23132a277c54885eb0c763efc60983c507820f0c4b6896712e22a14544888b101e31e445d8beb124635fc17687db0f522a741a68b83151a3a0c3d88a630b4219dc547812d1c752e0e2a480d111c6175c0ff8b8293ab04c416880af070e275459d8f031a22221c40e8bed17d625cc1bb87df0ba6304a688cf031eb6397c58e83871afe25dc1088b491a22259c5f587df187e38ba688c3631a22258a72fcb3b05a20e1c2f78c1312da259c4458beb05da1f7c06b8e5f1c5d3d6e59d8b511f86259c5f587dd0fbe1c0438b87531eb638ba7e1c38705a2304c3d48f9d92ae25544538beb06ee174c3ef4f5b9616)) (q (ReplayFast.packedGroup 6 0x3bbc5a387170dbe2ce475f8ec8992b071c06440cf819e39b25f2ceb90cc1033e38980ce8983388c77641319ed6276a067c0af00b237a406784c10fbe0efc5008131193238643dd86611dd23ae41a58a33134a17a619e87df07860f14745895712be31e463989231c923da42f486771e1a13ae0eb882b10c5130619e87df0786357476c895712be31cc481892317ca337c27a87131c321eec77484eb1f862e3c2f486730982175c2ed836912ea084c6bf44eb8cc213ac185866503961c5c64a836d16c21fbc57d4f15848e1bba76fc0f902713a5607e88050aa22414731c4190b01033e19e8de90fbe01642ac82d1015e1eec76f8713019e3ba43d4854f12ae25544af890518e6240c27889231d2a2f942c085830432398a76fc0af0e263ba476f871719293b7e50087df193204ac1df855909021b7c76f859f1b26164c2ca846d08d2047c08e8e171d1e1fbc51a8361003609041914ee995ea1fbc5a146df9aba257c49184f512aa13c44ab890318e61f7c1e287db05a2153c48285811d2a1aac36f8bd09dc3064406280f29dbf2bcc3f78b349c931f7c1e183c505a20e141618fc905d9331638a8cc5162a167c2c94de98c7637a4712ceef168d386650987ef13dd37a631d8d5b8f7638fa6a6c8450219326655f87ef15a1325657787ef1625221610980dd05dd033e1e08131019e1fbc5798ecb14210b0e16882c291072afc535881f9d962bca09ec88506f1033e0988ad11d962cd202cc0591cad02c616882ed06ee0dd406881b31dd1016616880af00b2012c3ef87db078a0f0c0588a9f1446277c5488a9d151a2a242a485e70fde2a6c3ab8fc311b204f419f8d2481631f7c1e183c50fb602c419d80cf165226b451d89f7164e2c6c5788d5d0fde3b644ab895f164a31cc491875719be3f0c5c78e230bd219ca067c7df1dc6220c5a285fb0bee033a058cc990fbe02c42f385fb0bee26d44ff8a43168a0cf47458c791ed102c63ef83c3078a1f6c16880b116e22d1450b8a5b16021fbc5b687571f8608d646c813d8a923924490891f11e6238c481855f0bae104c6a640b19d163ce44af892309e9012e31d86450c8626d44ff8a4315222d1c58d8b45046a3b647458db50096257c1e18fc3124620ac57a8edf10c61fbc0eb8b431c4619f202cc0af0ba2016405887df0fb60f141e1813d153e288c4ca89df153a2a3454485fb0fde2a6c3ab8b8118a63b7c40f833f1aba2ebc64a481f8fb61d5454b8a01150a288c3ef83c3078a277c3ab882b10c62a243a983bf14c6075c1a58eb9151e151c3bc86e50cf6114c40f4c9587060b443d48d7f1e92255c13b88a706f104f609e8c950bf617dc7b180cf81ae0cec3ef83c3078a0b446ae8ed912ae257c5fe8c7312462f9417784f50432084c067882d00fe0c2c6738f1a827b04f464ccb29164e2bc43f782e78e262c92161c3851bd10a760eb8e230cf504f62fd8f630fbe0f0c1e283bf14020cf476c8e8b12ae257c639892317ca13d414e89e71ef2276c4fd8ebb13dd02c605887bb153d04ce1e08c99150902c60588c95067619bc06b8133013e296c09e8c831d1504ce2e882351f0902c664a85d1016204cc52d8a5f14661fbc3898a56826718fc321864502662dc44e68a1715a60f041978b871e2a0e0c5808edf0fde2e043ac8b6c8267190c168833d1db23a2c4ab895518e62e245f28edf05860f044f38fc2816318fc31a8f850162287c51f81170b2a16b47b240b18c7e190c31a85d1067a3b64745895718e62f9476f80b10096276c4fd81170b2a16b409940b19f861eec50d40598ba202bc1b180590162280470c8a85158628ac7128f3881630b4432286430c7e02c4511899513be2a745468a851c6a1ea41e08b871e2e255c4aa8bfd18e62e2472c8e2b1be2035c66c8b8105de07ec2a540b18c8619142e882d101620cec1738a3b13ee2c9c5618d5d1db20f045c3895712aa31cc4538b8919be0c4c7158df101f608c45c08c5310f6059c7e642e78676174406b8fd1046a2b4c1e08fd2846b190c32280cf07860b9a058c63f0c8619141688235147627dc5938ac3067a0f045c387a912ae25546398b891cb20c4c7158df1001a003c05880bd046e2e04177890504321ac211acd5b0c7e190c32285d105a208d45b889cd142e2b4c1e0832f170e3c541c2838316021fbc5b687591062388c42f81d70cfa248447988971736396211ac2d11b6a3a2c4aa8b89046a0b0e025803b007a0c644f3404b867a3a2c4ab8c7317ca012a11ac33d1d16255c6398be512be248c63c86430c8a0f041e18a1115aa279c3f788311ed22b4442f8523046901662e882d1015e016416187df078a0f0c7128a9f144626544ef8a9d151a2a2419f8d5d01ae1fbc4ab895f153631cc4918eff05da19cc1c18e229c4b1f7c1e183c50676220c59489ad147627dc5938af11aba3b643f7895712be2c94639892319be3cc2441c33b0fbe0f0c1e287db05a2035c7e8888316e2273450b8b010fde2db43ab8fc318a638941c182171d363b84443854d0a962fb412e837900ba059a712ca17139a0cec06b8fd10256389449088f311163c9c789c21305dd220e19d80d71fa23574067895f12463c32161c5d105a219143218fcf153e288c4ca89df153a2a3419f8d5d01ae255c4ae8bfd18e625142b38eff05da0bbc212838304222a243f78a9b0586) (ReplayFast.packedGroup 6 0x3cde2b880cb1f660bb2711c0a51c4518f62dd84f50c7a26445c74f3585a2272452b8a7d0b7615c40658ca905e23cc641682191e3724e439746df94023c1c36f89db1dfb16ec3d946df94023c1c36f8c9883070174168818302f604f41784c999e161eca36fca011e0e1fd44f687df0fb61d5c3aa8c99101e1d4c1e183c50f6616ec50f86df14f13bb63df8b569ccb1efc5af4c998fb61d5c3ef83c3078a0e1c490896d1bea1f2c3bb84f509d619ea4f6c7bf16cd08d62e8804b00b20e1c168833b1f4208d44bd897912fe222c62588a712462ef45f18e9b18263ec410985fd078a0f0c27a8f56846b174402580af0fea016450082351932279c4f689fa9933012c02c80af0fea174411a8c990f7e282264cc7db19321d5c19d87df069a1b64428888b0002235464fcc3d147d32665008ad1166a27b61a68c3c846b1f6c50087df046a2b444ce8a2b13ce1d5c46a888b0db108d61a68c6d046a284c4c2c71513e508d619d87df0fb631b411a87570db22144445800111aa1c5451b48d586762ef41098e9b070e0b4417683c3078a3e847e18e231c9e3bd42fe8e6511551b661e183c505a20cec7d08387124225b427a8c130f9620c47be85fd0e4e223c66e8c81000108d619d82d10fbe1f6c6368753070e272452b8b13009208d444588d3101e1c0c5de897705da2d84108821316b2033437286d108a610942c08f590aa204ca11aca5713920e1c454896d1ebe1f2c446888713da1c8446a86d90d9a10947ac40599cee012c0578059130a2ca458189d114360b443fa8b6f1dde2d1c31d85490bce08d44bd897912fe3264471890312462a042f685d70bb234bc1ab816302c22c5c64f8e431a662ce211ac5e70c761fd45b78a5f143608d2774c3571b893b8e2298ed38a8e160264cc97b111623cc4e88a5f14360b4419d80d719be0bbc108821919322d7421286d09d930464192423585a21f7c3ed83c507863b8c3ab82351701075e292867b1d92075a714c5ab170901667148b031dfa38a45a3804b015e01645408eab8b7630561ab87b280b31fd45b7863b182a25ec02c8e578e2a2c5a02cc89706760b4402c83c106263aac07c810316ca0db459c40598fea016260ac7f50c76280402cc0591829393e19d8cdf1d362e3a714c0af130a012a707c1d3172137e625086cd093a13846c8c5050a89339e31d8af499530b441c18f6e982b2dbc38a8c6d162d2e0e2db8f74903f29ac40f8db0930b1fac72248218b422ee42c9811d0fab16846c4856f1dc203cc20e85e300de1efc28584ba80b30d343f58ad48097012c02c8a9d16a21f54196833b065e2b4c4108b27130a2d145c18fbe930b2d442fc8c1312e2248c4b38beb17da25b444588f3070e0b444c287df0fba0ddc1ba8c750c8a0a8c727498594fe296c50b89cd16a20b441e283c31e6e3f2478682f10ac23cec7e1482180b22a7402587d5065e0cec5a883871eba20847148c1312da259c4b8888b17da2fac4c24bd38e621b324c2c9230fbe0f0c1e28a5b142e0b447e48f0d0cee0bc47e188310426085c43d885f03ae05ec79e482180b23d8a3eacb51153a0e1c16887d5182a2c9c4c285f91826259c5f68beb06ee0dd43ee88210fbd1f5652d8a17139a2d4454e838705a21f545a28e290c763efc60983c5078625b44b38971111622ec5f58923177a0bb474d82131f8e3f22099c8051f850166025805915260cf47a38e0e80b302bc02587c70ff61dcc1c382d100b20cf419f8a2313be298c6548a8d0bf2304c4b6896712e2222c5f68beb12462f4c31d8a9102661f741bb837510430a8c4104ca980b20cfc19e89df144602bc02587c70ff61dcc1c38df919ce2a442f58c1312da259c4b8888b17da2fac6544ce7867a3e52654c92317a71f7c1e183c505a23c3433986771f923f0c41882f110d6217c47381d700ba017c0bd852906f21c2c7a540599816012c02c8bd31f762a425e9c9df132a288c2e88ca90fbe31d432287a91dee0e1c4ab8c4b18261f2c2fe8bd280b3012c6338059182a3efc7cd8b1a98cf17e47da4c159f7a3cd463340598096016431d87d5182a1ea44da8a431f311f562ac8c671dee15646338f7a80b315643ef8c671f763052025c0af00962d4c5498b510e262d3c3f78af680971f5405780590096182a64cc5670ac617dc673404b92f631e472b897b18f20b447458a8d0f5238e43f78a9b0e0a1eec0258a911b2215242f38ed3151d1f563ea860a8bdb17b464c4e97971e33745c088010eae129428047d580b225ec63c87d51caf3a2c54f47d580b225ec63c8d5d1dd202bc72b87d515361fbc54447d5932e2894388870515162a542dc84490da21b3414a87d50e8e3a5c0394e579cae0162774ce8b14c53b262928d2f030e19ea75fc3c11751395e4bd8e1998f23a2a02cc0591cad37a60248c9b1b9f04ec066810c9933057c2ec4be58bb213142ef46df906621246e78f8a80b30164305ce8716e117a61688c7312060bc406e800f02c6033e25385de80b337a450080590ab202bc0678a1b14be274454f87fd15aa1b7c540834b17ca3b2c59c85e90c152f965408a0115aa2a7c3ef83bf17ca2a045008ad50fbe0efc2ac85d10c163ae459c460b867a297c50d87df07860f143ed8a010f523b644ab895512be31cc27889231c92182c0eb885f108a3e4c41846df819e2a7c6f480590ab2))))) (q (q (q (ReplayFast.packedGroup 6 0x3efc58d8f89065e3bdc7d2425d8fbe25e46258c130bf23c9468842359f7e0e1c168825d0fbe08d42fc818316fa304a11ac33b046a0b447d08fbf135a27dc7cf425d867608d41688fa1070e25ec4bc888b1896229c1628bbd1d36304c1bb8375042617f47d7405d870e0b441e283c300ba2bc450889a5146627bc2fc8c1312da259c4b888f311162fac491818314d63c347e18f451f9218d431f887e83070cec66a405d87821fd402e86350c7e060c2608f890c7a09744ed89e71e9a27ea31eca1f14563d3451f425d878218d431d863f0cda0b441c38c1312da222c162896717da23cc32183c3078a3f0c4198c530c7a034406c816706f21b6412e854b1012238c209855e8db30b446098387078a036432183c31056218c4b6888b058a25c44918f5a8cdb2b4453e8f4d166918f61628f44898317e47c44183870e0b4419d8235030627dc2fc80d718260a765be82ec846b28ec2fc80d71fa1060e168833b1f4218ec1c38183182625b44b3888b17da2ef41768e9b0db1060e168833b1f421f6432185fd0bf219b44d68963164901761e082351e0e208414e89711246290c14e89711246272c4b38beb0fb625b4407888b07860f140c1805d19523f241e083bf0bf22b0c5928a6f0eae3f0c41f8eb901ba3e4458c4183853a25c449189cb12ce2fac3ed82d1070e25b444582c517da18f40c184c101b23eca260c2d1070e222c16283c3078a324c275867683071f6c16882c507860f1459287571f8620ac43d88630982060c3bc86788c7b17fc31e4821853a25c449189cb12ce2fac4b6888b1d362084521c9f713b6284c2fc8d2f1b8a27ca4e5ca3b0bf2361a441cef51f8520861c382d111160bb41628e490fb60f0c1e28fc90c7b17f42fc8e930eae2c9214ec3c3078a0e1c6098df50f9617f42fc89ad147627dc59287271d2620443ab88630fb625fc491829c846b0f0c1e2838705a20cec7d0823512da259c4b8888b17da22ec5f58923058a2ef41768e9b0fb6084c06b80cd147627dc59287571f863a4c77a85f31f8908d6168833b1f420f0c1c38c130f9617f42fc85eb135a28ec4fb8b250e4e3a4c416875711021f6c4bd89791116229c09ecbbd188a04f2098c059070e1f1c02582d1015e156409887ff0c7a18d431d86450c7e08d441088831dee3ec44b6896711162fb41768ea306ed220e1978882904318ec19d8fb105a20cec7d0863b070e25b444582c5146627bc7cf42359422269c51a8af515e61684765859314d608d419d85e50c32304c4b6888b12ee2ef457c8211176d18f631e88211f7e1f7c4bc8c4b14d616ec1b28fb09043284453587d58b761b7e1a787b28c7b0cec31e8fbf0fbe25e46258fb08c7b0b4419d8fa1070e0f141e189a5146627bc0eb8af50bd618f4609466f8aa216020ebc7bf15f904c60258059015e04c40eb8e2f0b4219bc4e587b28cdf18ec52189ff136a0b4419d8fa11f3e0f0463b8ac683af18fc322863b070e0b440eb866f0dbe0cbc6c68ef712da259c445889717da0bb418983770166042c61381ae8dbf3c1c31f8c988cdf18fc31a83c105e608045dc81170f7e29ea179c7bf16650b16015802d05e1075e322863b0fea0e1c168833b1f42075c1628d8d12da259c4458bed05da2ef474d837706ea0334109816710ba2efc5f587dd0eb2098a162c33b05a23e841c383c10dbe0bcc609896d12ce222c5f682ed177a3a6c109866f0e2a0b12337c63f0c76327c7c342f38fb20f04168833b1f4204ac31f86430c6a0e1c2f285fd0cde19b417987d512c6279c41089fa92c73f0c7498e4f05821c9c44689450efd1f565158821147d1b7e1e082d106763e84095863f0c7618d41c387ab069a364c4f38a2b145a2b142c982350bca185430c8c1300e625b44b3827511162fb41768bbd0db3084c7c342359772362406187d483af0b4419d8fa10c7e18ec50989c914ae2cd47cf85a1078231dc568413180b2012c05782350db2272c09889791896304c2f58efd14e504c6057804b00b208d436c87df14020efc0eb803f007627fc09885eb13f6304c2a7896d101e16220ebc6df0fb61d5c3ef83c3078a012c02c8235015e1b644e5838712c625b44b3897111162fb449181d71b0e3f0c43d8677030613aa6c3c0a5014219e25e8c7df078a28045e88e5b0b11075e4b1897112460f0c1e285eb148631b44158b0910c6075a4b1c363182637d44b185fd0bd61c9c4da8a431d25272e783835707823efc53946df815e012c02c82350db21fd47558a7c8db31fd41c382d106763e8436f86d912f625e4445880f18960bb45f18c13019603342f285fd0bd636244ff8a4313963dcc2a88e6311c51b663ef8a010fb61d5c36c89ff058a17ac46acd2f1a8e304a36cc3c3078a0b4419d8fa10db2214444580011d36388c46a85eb1826351c33948d59486235236cc96d0db217ac60946df85a20cec7d083871426272452b8b430bd63efc60983c5078618f64b6896712e2222c45d8beb12460bb45de8e9b019a084c7e24235809602bc3fa8059070e08d436f897b12f225fc445880f1896229c4918c131bea1f2c2f285fd1e6a1c8c31e89db140e16ec7ba89848c7b0e1c3e58727182617f42f28df50ba21564168863d1f620ddc6c3857101963eca31ec3870f961c9c60985e50bfa37d4168863d1e163cda31ec3c307820f141c382d10c7a) (q (ReplayFast.packedGroup 6 0x282650487889a3301242a380d706760b4447988511116238c2b1813905de337c74d842d082603f47b845438d421a9c283854294131de40578a091a3130162178c049a331fdc68c897b101e1eb42e085b30b4e2a045948b390a8e34247374cd396ae29ec6698b22914b0cec06b842f114928263fb87b9141225ec3dc8c3516661fdc3d685c117ee203c3dc8d5b159e347453d4a0997ee28227adc7f71eb316f43d647798ef239da7abc65b0cb23be27aac4250196158a7a7c3c30eb21f723a4c7470e913d365378f4b83da0d2c2024f4586760cbc53f8d2115a517862f08f449e9300cc01b89af0c3a15da2f0c0a9015a17843534d2183da16a46904f45815202b43524f3d8c3a15c279dc03f0076161279ac7bb16351de67838f350ef13ce603188ec9e6f0b441c28f4e9e6b1c4c7434f1f84323c2e7c182ee9e0f3a3c5b74ef783ca101a771c5a91d893ac619e8b009d473b14579405d86ee01741ba4d4f81ae353a74bc60d1ee92e162d28b8499ab2c043898afe8f133914581477996e21c4c5b740af815e012c3c487790fea2a923bcc04b155e1de431d8cd49cc739447078cdd1ca717f439287c89c1f17fc630c38b0f9919ee2928d2f1d7a19ec2ff8e0e8ef3012c5418aaf18c21e2405787c70ffe2adc38a8778887310e446088289ca30e24724c7270f951de63bc8aa69bd3203c4798f01025a33f24eac4251a091de66f487df12f6225c37e8ab30ef20cb41ab834d13aa2994550822f05ae0c4c375810308e22aaa4eac32d069a27526f4c3c115420d343bccc6d1b8a34cc5548a65155617e43bc8dd38fb625ec4bf8d9391e6203c4918cfd1ca23c023bcc7790eea28a63398d470f911e2663087c700962abc54180af15721ff43fd87891b2618d431f8aab14521c5c5534a2995722a0c3808a29156638d4403875317e9364e3c48ab915061f7c4bd897912fe31e462589230e2e2a9c55c8a2713322abc54187011566364c3c087690ece3ac471d8aa9034a17e43d487cd0f920d041c4838b1ca5364e5418ab90e022acc3d48e350682299437386e5048e11bc6ce8e3a8f132ae455783c115421e2431a863f14522aaa6c6c2810f95361e1c487ca945328a454187170e022a9c5598471198233e42cd811d12691e2655c8a830e2e1e2266ac8dd15591e263c48aa6993f0f0c1e289409933250c3af4789877e2ae45578a8319321d4c3c087890fb63ac44bd897912fe2aa463c8c4b124617e43d487cd0cee0cb41c08dd299330f045508a8315721c04559870d15620efc51389e31332266c55786e70dca0914123846b08de263c71d8119064a0cb43d4895712aa257c63c8c4b17d6248c6b88f030bf22aa42248ec2992704242c14c77846e38aa630c04b1cf9311620f84d9089d309e49186789487115c2c049cb8bca15c243fc425098315242af4235975e3a2a09ac8451002115c7c540598b3e15ba025c0af0096016409a87f515ed04d602c80af009604d45a983871526291c4dc8a0305a21ffc5a7823509822c744e587df18ea1f743ac8a4314ea0d5c43f896717da0ddc0d9866d0ba2000c7174b7d8f7e2cea521c38705a20cec0c18887103a2fb44b98377182606cc2f78f5093972c744bc8c4b10ff304c2f78f471675210610282628983130431a884106760cbc53a8ac91d96146a420c4c10ab20e1c1688c610ba238bc2d085e91826312c6158c77159117a616885e50ba636241bb80cb1e3d13062ac8387148e26e416887df12f625e44458c4b114e304c3e58fcb06ee0dd439087250e4606044338829105a018c5a485d51082220446f88e3040a098c04286cf04222ef419d85e8846b02bc0258059026a1ffc5a78b5315260f04564834d09822c7443f89cb04690b061e283c31062239c30086031d261c9c16087150a4e1dfa4e5c3c1078a0e1c52389b914060b4419d8183111e2074640897318261f2c30086030e4e20a44088e931092218c32681d9165a34cc6f48b0a90ff016402580af026a21fc5a9496385a20e1c0c183c10c02180c7498ca901a2396c780487f85a20e1c5498b1d140626e45238821030608d653a8dc5046904f64168881070e0b4409e4821870e221c40e8beb12e61f6c60987cb0eae180430187271d251b661e183c51105146e7a38e2e8983012c0578059026a1ffc1e08ac9069a13045a7445587860f141c382d10676393c6f58bbd05da3f0c43388290426033428d880908aa3a5a260ca9318da08d638a8b0a826b1fac57b405d98ea1f7410981b305462f3202cc04b015e01641c3805d046a2a342fc8c1312da259c4b888f310a2222c4078bed17d6248c26082d1078a0f041e18a8515121fd454d86d90c6a18ec31f8a8f1e9a298c06b813505d91b663ed8d2f0ea61d54545863d952e201c5478ee30dc908d602e8059046a13067df813084bb312c44a423580ba012c0578a890fea0f04542834d00b208d431f8c3d151d08d654d8a8907822a141a68235182625c44918d2f18da2a2a11ac5eb02633e54548405d80b2012c057813100ba3efc1c382d1046a097431a86450c8618fc26085f9182625b44b38c4b112e2fac3ee86d90cda287c51f863d0b5e0cbc61546d9807600f44ed89fb06323d344f3466d85a2259c5f6837505460ddc4b6888b058a021c4158b81110221747aa854d0a96059c1098f4e898308d412e863f0c6a) (ReplayFast.packedGroup 6 0x3b4444b8f22998b0e1c1688f531ec23b9c7a74ca9870e0b445f68beb06ee3d3c63a81b31ea1128e48487130c6a0f0456984a3067629fc487cec5166e191c484871311573d8c5a242559d26095479b452198a60b4402f84c90aca034477a8167040a0de212cc2590efd128e484871314b6285c4e684a3103a25cc6098e511ec62d143248f7889471c4c58083c115a618d41c382d10cd62ef417682130196128c4b388ab0c8e2cdc6628b2703061482455cbed05a20bb40658e9b16020f0456983c3078a296c50b8b451eca2c9c0c18eff14fe07b47688b370c9a220a251ce9b07822b4c52d8a17139a18d41c382d118261f2c161872510223a4c48786490c9a181459b81831f8108d64ab8c4b18260e1c3e584d318e60cf416188a70e1a0f141e18e930c923cfc32e41618ef20e1c16880af19aa08d44848713139a285c52d88ab0fbe25ec4bc888b101e312c4538c130f9639441ba83770e421c940c08b8f19ba211c42b84a306760cbc53f85a90b6a2cdc593816117a306bc78048ab8e26296c50b89cd11560cec53f85bf0b5216d458a8b37164e258e2a388fd12f625e44078c4b0b0211647be48fd9042151c1e087db0eaa1d5c6548f7d01a225b472d88fc91571c4c4558bcf070e0b44593896303062cdc2d48a7e979f16c44f2c715162924261c38b6d1392295c19e870d1d163b644ab8c4b18e6304c3e582c3105f134c361c82d1e35148653f842783da3b42128c3c3078a0cf476c8e8b1b6a3cfc2f78e90846b1de41c382d1015e08d412884270fbe25ec4bc888b1896304c3e587210e46128c19e833b065e297459b8b5b14fe2b4c7a281ed022e013c7688c8b01962d1417885ef04222f3c59344a386c62ef438982110d9e2792213c3bf0782109c196833d06762cdc5698eb914fd109e1e1838705a222ac5f182ed1d36032c21389791896229c3898c130f96296c2f282c30e4a04f42f78f7e884f22ac3ed89090eae1d543a982d1070e0bb40658bbd04262f8c1e08713142e2cdc5698b631f86201c4f88b151a4229fc06b80cd1c9e2c9c40287250a42109c7b287cb0ae22d144b885e5094620ba128c0af0ef208d41c382d104a20cf419d832f139a285c52d8a7f03da1b0c3ef897b12f2312c4538c130f9639441ba83770e4a06045c78cdd16d2211c22a8161901e153c0b0816311c60424102858908322002361c251067a296c50b89cd0d86221c40e8beb12e61f6c6098e510eae2da47bc84548d870f14128833d067629fc52d8a1714ba2734197832d070e0b443618b2717a225ec4bc880f1896304c72886030c0220444258fb31927151c0688c9297a3151c16887db0eaa1d5c65480cb01a2056c72d804f09023df44b6880f11c6162420c8bd09efb304c7288f7a99533f0c1c382d119520bc410982191ef6304c4b688f311c61594358c4130d613dee30186011d251b0e128833d067629fc52d8a17139a0cb41c382d10ab23e045a28f7b12f2312c4538c131ca217cc2fa8cdd102221e4421825505e2037400686c29ef7153c3ed87550eae3dec065815501f2160c47d8c4b182639447bc4f7b9f860e1c1688ca905e2084c10c8f79182625b44b388e311761ac420d85d69ef317cc2fa8e9284a30e1c16888ab17c60bb474d825112c61f7c4bd8979101e312c453871318260ddc52d8b270c0618042ad85ef19ba160c42b81ae92c73de44b1854f12123dec4bc8c4b0e26304c2f78b269ef71f6c3ab8bbd04263a6c168838705da2f8c7e18713164e3bfc06885ef1d26201460984a31ee7259c45d85d692c70f0c74d82d117c6258c4bc8c4b114e1c4c6098a5b164e180c6f1c6010279258e7bc89090fb61d5c1e183c5177a084c74d82d1070e0bb45f18fc31bc623ec3898b271dfe258c77a8c13115a25ca6f1c2d1070e0bb462588a718260b0c77a48ab870e221c40e8beb12e61f7c3ed8c130f963944389875716d21c944e68a1714b63a4c2fa84558f7e2d12128c38705a219ac17680cb1eca09443ef89791896378a128c2d1070e0bb40658bbd04263a6c5f1855906c609444bc897d18961c4c6098a1714b627945a285e5058617cc2bb8cdd1022112443c8843162a3b9422a80dc84a30f0c5de82131d360b441c382ed0ab226dc3ed87550eae3dcc128854f115624247e18f798e26285a484c71314b522ae41f887b04c6057c1bc88a91156238c48486b10836177a0afc16302be03727b9c7db0eae0f0c1e28bbd04263a6c168838705da2f8c6f580cd04a2153c7b9896711761c4c50b8a5b10663a4c40485f310453dce168838705da032c6f1c9cb182509463898b44846b2db46f18b351ee62c9411a833d070e0b445de82ed0306032c53e81ed1da22b441e08a0112f6225c1288e2a9da30d2c7684de3867a295c509838705a23dcc59285471d16255c4aa8c7309e22fac17681831e023e442c087df1402378c3ed4f738e1a2d647b9881d12e6304c2f287171eea2c4a7b9c33d070e1c345ac82d105da032c38b88b71625327e22c8c9e8ef31de473b4f719812239272bc1ed0d4128262a38a8c8ef31de40578a091cae1e227b7caf31cdf191c57a4e579cde395c5b74f6b8fee1ada72bc7f71cae1eb27b4c70916b93d767ae8b809ecb18342b84e578b7a395a7afcb231622151c153c0d7054d204e40986509ebb3cac4704e6f8f72356c3238c351665))) (q (ReplayFast.packedGroup 6 0x3eac32385d313ee17a44fd42018c9231d441d8faa80c30174252866b00c217042d985bd04020cec38a8a6c84030b441c386750f4e00a4487813d0402223c40e8c8112e63df401d803913b6094e06b813884030f0c1e2838705a2060c77f8bbd05da3a6c4ed821301a23dec7be8ca7085104f6326871519750186252805d04ae19ac09e820112da25bc4a2896717da2fac1e08bd90a020184393872505a20e1c44582c5067618d4129864d04a9094e1e088fd12c63a8c508406185a20e1c44582c511e61f641e183c504b2016c160883111ce01842a482530992157a030c3c50786098448d82d1070e222c16287d905823f0c47986510a8e238c03083c3078a20c447382538e2a149a030c0610a4104f63ec83c307820e1c1688ddd17b21404100896d12de259c445894517da2fac77f8bbd05da3a6c10980d1103e214412987251d26192409e485191e60f0c1e2805b0851207e4458e9b1dfe17bc6f142018782304c2f782010efb2bf43df8af484031fdc49c8be10401095e1b284a50fb20f0c1e083c500ba18d41c382d10cd626dc5ec8501115a1df44b6896711162fac5de82ed01963d9449c86490c8e20c4415885f1096207c6f581d904ae214240fc81f12c723f43fb8ea490a321446e7493995ea1b64563477d878222b42808bd91bba0f0c31a838705a219ac60987cb1ca2179439282a302f217d4161818b030e0604443888f17da32041bc877d0c9a3f0c43d826303f20814470857d0ae215bc09b88fd01c6242457c844312a124263fb8e7491fb29ac3fb8e36915b2bc436c8ac28efb1df46c48bb9018603cc7658f6b14211df61798b2a8547219c3248e9280bb129450989c914ae1df415185c10b6629f4592833b00b90a8e52b89c9142623f4456805d870e0b4402e838705a2304c3e586010c062fbc4168b8f12721cbc4bb888717da2fac1ba83770fba31d40d982a3170123f659288fd06760cbc57f8a7d15a21fdc74148fd94ae284c1c382d10cd623f402ec96d12ce222c5f68beb177a3a6c02e48fd964a295c4e4838718263eac32385e916691df652b89c9142612941c382d10cd60f141e189090b8216cc2d385bd14fa2c9459a8b130306035c3268d19111e20c44b68c8110be304c64d860303b112961c382d1094a17042d985a70b7a1df433a88fd0fbe25ec4bc888b101e312c45382c518261f2c728837506ee1c940c0881110ba258c19d8a6f14e217bc5e8496385a20e1c1628181105a22044148bbd05da084c0598263010201f47b088090bde175458c8a43160923f616883870cea23f419d89db132229bc538896314d923f61e082d1070e19d43d3866b005225d44b6896711162fac5e6818313b623f45384bcd95e22b0c4bec7f717ed19d60508a1f147619d451b497592ea243a014c02b00520dc45f18f77132125d660985ef070e1f2c7288bcd0e4a0f144088bcf10c600ec01c89db13f60764780813b10aa2402487c71516091df61c382d114fa2c9459a8b130306035c2a38887111e13c46048581090a158a252c387121e12943ef897b12f2312c3e587210e460d943be4823984a28ca3bec88b177a084436787ad0fee2be2252c90f06ca0f0c1e083c5070e0b445ec8ddd0a0212944b6896711162fb445d8beb177a0bb474d87db04261d5c5c0887b04c60de40be80b3171e3bd440285f312ea208a280ca330db228aa252c3870f961c946098e51078237745ec83c305a22f347498829105a1d5c44087db12f625e44be888b114e2ef4176813d04263b944048555094a238c20c877d0a0137764ce8cd58db226925ecc9ef0db2279a5e7c38718261f2c7288bcd0e4a0f0c7bd88210eae04f46ee87da979b0b0c4438beb13cb1dd43ed490f870e0b444e48a5712121f7c4bd89791896229c60987cb1f960ddc48788ad865e22b2487c18109a620b449c888b12ee1cba484c3c1115b2b4457f86d98fee2f82251c28f059905863bc8387015e05844848713139a285c52d84a30db2243c456833b14fe16fc2d485b5162a2cdc593864f0c9a260612f89670cda2f6212fc547070e0b4460987cb1ca2180c3008723102220a45c7885d17023d3c4bd8979101e238c453837506ee097c0b381af001e161422d8838921f1c4c36c8a5b142e27341c382d10c8e174c59b896d0b5216744458a7f03062c9a456c7130db2296c50b89cd121e259c65488ac921f1c4c36c8a5b142e27341c382d10cd6304c7d586030c0232a44438183198a29fc32785a9166d1b6648786d9067629fc2df89e4921f191c59b85a513c91b6652d8a17070e0b44487896d12ce222c5f68bbd05da3a6c1098bcf164e060c77f8a7f0b522cdc32686d8921f0f1452d8a17139a0e1c168866b18261f2c7288725115a3df4301864d10222cdc43185a50b52076458a8a7f0ceb035c0c18675193522b65e78b2689472424389863509460cec1978a7f121e2b4a251c4a312121c4c52d8a17139a0e1c1688cd50c92192c2e9896d12ce222c5f68beb177a3a6c1ba8f4f04262f322e9c64b0c920e1c1688c131ca2174c2f985f506ee2e3c4568b8113023d3a66ac9090e26296c50b89cd070e0b445a28cd512da259c4458ca905da2c9c0658f6499ab24243898a5b142e27341c382d10cd6304c3e58fab0e4a180c654888716020bb40c180cb14fe07b466281b30c9e06dc1bb8b371152) (q (ReplayFast.packedGroup 6 0xe1410086b10409097e4ab8c7305a20bbc10c895f190225741c183850ade109410280bd026e0764430890d124a393c12cc60704b108164ab8c7305a20bbc10c895f190225741c18385040a181c10089251c9e096639684d48403211c4308200840b242c489884510ca080608681d9026d03f63ed8383070a0f0c1e2877305a203f41308943025f1c043af40fd92aa13c43ed877309e613e427e87170b0e160407e8551025e04c679a8b28825f255c639895d067a19ac097813105de06ce065857102bf18743068b468263084c10c8809100224dc41488bd0e5a10dc26a412f92ae31cc2f28607121620041098f0a810b0b440578779070e0174511899513be2a6c042812f02be08040d98a9d026217042d385bd0fbe3d3c63a8a63151e2a2c327864701ae021c12f888112da259c4458bed05e23e5c1ba4201870e0b444ab895518f2312c5f58c131ca21f7c3008603171e09f20d9cd5d0a01057e4ef8995144619ac54685b50b66298c54e8d5d04b2255c10087de825f277c511838705a204bc1028a9d02621f7c7a78c751532057c4b6896711162fb41ba83770366021c4408f9706ca2ef2098c9791896304c2f78130840b04bc4ef8a23070e0b4410282a312da259c4458bed17d60dd41bb8f4f18ea06cc5c08c5310d621ec13b8f971c7238d419f82f11e6e298c06580d103da3b440b38647151d0a8e31a89df132a288c1c382d118261f2c72885d30c02180c408882d171e2174437827d111631e43d48e35067e298c7628a8f0c9e19345c08f4f12f2229c1bb8fa702cd09f6454897b06ee3d3c63a81b31701095e06b8d5d175e0bb2102c12f132a288c1c382d10fbe25ec4bc888b101e312c4538c131ca20dd41bb85ef0c02180c5488811105a217443781af04ee38d419f8a631e021482097c9df132a288c1c382d10cd609f454e812f040225e47a78c751532057c4b6896711162fb41ba83770366021c4408f97177a0cb43d887f71511057e4ef89951446174c12b412f951a277c4ca8a23070e0b443ef897b12f2222c4078c4b114e304c3e58e5106ea0ddc2f281810e4a1c8c4338811105a20a42ea8163108621bc4718205043a20245de82f10832032c0af8d89025e161c547427d951a277c4ca8a23070e0b4433582590fbe3d3c63a8635153209f44b6896711162fb41ba8377036620cc43682771c6a0cfc5318ecb151e191c12b42778e0a0bac0fe8277043909f64ef899514460e1c3e585d30e462a441608a9484b30e1c168897b12f2222c62588a718261f2c728837506ee1c943918181102220b4433884310de17544718205043a0bac178833f02bd021654d89df132a288c1c382d107822a1454480850db217042d985a70b7a298c5468a8f1516035c2a382590fb219347be896d12de23cc445894519b6158c1788f7b0e4e09f4244877e84b3151c06b83c3078a0e1c168882105e204f40438f7d12da23cc40788e30ac616040ff842f0826116c41b413d8eae1164478408595362a74042813d0a4e096454689df132a288c1c382d10f52255c6258c731efa0bb432680d7151e16a453142598b62096209ec63507822a1454d813d067e298c7628a8f0c8e04c209ec66b027a205431a83c1150a0f144ef89951446304c7288f7d0c02180c3268b8f151e2184762859503b2298c07c80d71aba320c09b413d870e0b44546813d151a277c4ca8a23070e19ac60987cb1ca21c9439182a3152a17d454882c19d2e0962042ca9d153602141608527867e140653185bf04b10b061c387a912ae25546258beb13ca1f2a042ca9d1536021419f82c10a0225b44b3880f17d609643ed87530eaa18f2280c9df144626544108a6307822a141e2838705a2304c3e58e511efa17bc30086030e461d5c5488b8f105a1f6c423886f12f61404290ca8f0ca63b12280c80f0a8e324c47182f1094b07fc10e42c1953a2a6c5468a9904b20b04214c70515290b064cb8a25058232bc30f861b0e7601ca160cf7504b31c4454542578f7e2a42042ca8907822a144ef899514460e1c1688085151a208417680cb01ae298c1a581ed1da2055454780f904ab151c2c18d0b0f5102161c382d1010a04f64b6888b05d61c141088711152a38445454085870e0b443e587210e462a543ba87db12f6222c175806184221b3a02ec77905a202bc33581610f4e129402e8061010a17042d985a70b7a04f44c8833b005104f616883870cea095419d89db14de29c4536813d0c9e191c4c0425585a20e1c33a890f027a09544b6896711162fb45f5818306ee1f744ed8a710366191c3364255870e0b4460982c10bde180430188870306276c538864f198902161b2808484030e1c1688c4b114e304c3e58e510ba60ddc392818110cd0216411820104aa0e1c168808504ae080412a82c1110e0962160cc130c063944300882d11020e1c2f782d117da2fac65483751e9e3c6212cc2011826180c72889b704aa18044088917070e1f2c39085ef010a0b443358183177a0bb4108855b04b23d84662865106ee00fc01d88a9101e161212cc1b30c9e06dc1bb88a9112e0c4c4b186cf15f10216041807f010a19247a9420184aa208c10042558f4e0b4466a8d0284030e1c168866b0402095412bc96d12ce222c44b8bed17d62ef474d837506ee3d3c10981b304c62204043803b06262f6212ac3871826) (ReplayFast.packedGroup 6 0xcec06b83671ebe2cca1b3cacb161a0d340248edf06490d962ac8cd2861f1fcc3d7820587e632aa09ac3c105a204bc5e185c10b4e16f409a89a7146a29ac5798aef0676035c2a3820515f2086460242058fe61cf43eb86911b461e7414686ce826b16f42d385c10fe60efc1cd8205026a26fc4c989b31356086445241358fe604d418787d6826b1fcc3dc8c8903d610141a68ace825f2f0c2d98e5c81fb0f0404282d1015e03f40978381026a286c52f89d115aa2c0c5b8833d1d16255c4aa8c7309e20bac176821301960d94594825701a22a042df85a903da0d2c4f88b17167205442a380f91e0216143268457026504d609a8e8684ef060c44382770a8e1c3c59b85a5162909de4708ccd0f25097e22586cc826b1fb41c083c1078a0b4419e8e8b1db21c344ab895518e613c45f182eb05da084c12f8db501ae034413b8af9140e26fc5258a4d14ee0eac60785bf0b5207b46d184bf0a7a2c3459786a319ba18d409a425f87020cf41688e8b12ae31cc175821317c625545f584f10e1a09dc58f8a07149616742da87bb165e29dc59e825f02be1f6a13bc381067a0b44745895718e60bac108873d0d9d04be1e083bf05a204bc5b88277067a3a2c4ab8c7306ca2ca406b870d05de2d74030873116d50d962d88e78825f3a1c38683bf025e1a547228611104e1fb420382c91b4608144df412f8e1a04ba187c695080e0b061648da284bf2c7c59e859d0403191c59740fd810a02bc07e860b07820efc1688363067a08041c0825704be298456a8b0315021fe4027c1ed0696102414783bb03420674353815b0a7e013a12fc2d1067a0e0412b870d0782097c3f685e115f226fc53b83ab058207b46d182e98a7a1a9a12fc7d304bd0b0660780310066267c4c981ed0696056a12fc7b915fa1fb42f08a050582303a100c33d07820efc16882010e1a095c13b87ed04be09f657c8acb1e9629da12fc3bf0f722bf43f685e10409080619e83c1078a0efc168866b070a1c3412f8a1b13a22d7413b80d71d16255c4af8bfd18e6320417782130402179413e420181ae3c5c66d8d230a96080213ec3bf078209dc06b82d105de08445818a6113a61b3c086c7f9021a1d3212fc70d04bd04360f5810c84bf1fb42f0830f0f722bf41df82058fda1cf43eb8a0504f904c62a485d881fb0f041df8085015e03f44e78a5d16e22c9c5698b010fda18742b88131181e0eb429e86a707ea07b419280c301e504c63f687d70262322207ec085015e03f473086350e1a081415187170e022c5c12f8b650c8e35cc59c42a38fda18747a485e10d3a14fc29e8c0f04671c5c57742058e1a18d41e083bf040a29845ae823304ed08163f6861d1e923cf42f086a1195a1f5a07ec33d010a02bc07e8a5f14761fb430e870d1496096439e87d681fb0efc04280af01fa1c341028b29147a26bc5788b1f0fda1cf415183ab181e368c160c53d0d4e0fdc65542a38fda1f5c13ecda30592101c34c879c840b0cf41e083bf010a02bc1b1820504b22b5458187f904fa2a040f6834b08120a3c1dd861f01da1a9c3508eb91eca055429b81130cd109f63868b5d14c208ce095823284b31fb430e8f490bc21f444ac857112f606743ed87530f2a1e4c147853d00e5081638683c1077e096413b861d040909de56a8b0315021fe47a542599d1604ac19e870d05a2255c63982ed01963cf45308b5d046701340d98e78840f0b243cc41b38a7e0ba20afc54f0b06160474a84fd1f8503f61df838102be06cc70c80fc840b1fb47a485e10fae1cf4644857101da29da0d9c9d1135a1fb430e87d70e7a1c344de415f930e275c50d89f713de1fb430e87d7191215c4098c197021b101c3c886a681fb3a2c1df83c1070203f40af897b0fb6241c1b48383070a0cf4168895718e604340988fc31d2620fc5f285570aaa0374789880482630cf427c85df0bb6153c2f28f1f026212044f881b3025f1fb43eb873d061d043607e897b021a0f0c1e2812e82bf2ca45378ac315e21fb47a5412f84c2250c3ed8773025d04364ab8c730fb60e0419e83c1078a0b4427e815f021a086417780cb1ab62b545818b39084e2a02086c3c1021a12046ad89f103672b545818b391a422a020afc385067a0b444aa84f112ae31cc7c58581108e212c2a98551107e221440640fd81fa3a2a098c2591d3a3dd4187410d8262057c13b40fd92f61f6c483836706d20e0c1c283c3078a1dcc168895712aa257c63984f1190203f408681b31f863a4c130894317ca1e7c2ab8555100a084c10382330ebd06ce4bd87db120e0da41e083c509f2177c2ed85570aaa17940d980cb0ae239820d9c385067a0b4433582ef04262014100410d8a9e16042ef85d909fa131474940fd8fb60e0c1c283c3078a19ac07e8131040a3f0c7498261105622fc46c890d124a23b442588630c0e07640d98383067a0f041e2877305a219ac086427784be1fb43eb87bb0e7a2cf212fcb4716ba3a5c58b410d92ae31cc177821912be32044ae8c9b026e14b4086800f086e1cb425484d4840b04c40d98773040a04c212ccb5d1eea2c5a102c4f909e61d6c4ab833d07820f14168866b0e2e0964102890484b319ac0af825e840b255c63982d105de0864109895d07060e14102800f106e20e44618911105a24dc21b8258840b255c63982d105de0864109895f1902)))) (q (q (ReplayFast.packedGroup 6 0x2c5459b804901a625b44b3888b11a6203c5f68beb177a3a6c1768cdf0426032c066839b168a18342ba84250266123402d88828267115c22c813281a7012419d8a5b142e27341c383c3078a1dcc1688c130f96134c10b8887111e2fb42788beb1902061c64d813b01a60334162854f0736191c47085810d5e327c3ed42c589a61814433890b04f6215c0d78378830f061c0ec885f10c220c4486864d08b237943024217870e1f2c19d85d282bf0e1c1e183c505a23a2c4ab8c4b18e6304c16285db02be13cc2f785bf0e2e28dc79f415f82be085c2da8364842f085c0afc5bf0b6229ba027c085015e0d8c09787c7021a0ed43fc83c1077e17840af830f0e1a013c569430f82be02140578363025e1f1c08683b50ff217841e083bf1596013e187804f06cd0c3e0af8363025e1f1c08683b508aa0c3a0afc085015e0d8c09787c7021a0ed43fc85e107820efc0af841915a6013c53f441982be02140578363025e1f1c08683b50ff20f041df843713e21c5c560841914d910de19e83630f8e10dc1da44a983da056a20cc34b03da10240ad828f033a0eea0afc085015e0d8c09787c7021a0ed43fc85e1070e0f0c1e282d10cd604ac19d804d0832095c06b8183142e296c443888f103a13c464089731826057c2f285ef0c062c545a28c9b03a20764350885f0c6a194c4188b3708b23b4a20cc085015e0d8c09787c7021a0ed43fc85e106760e1c16884a9164e10644b6888b177a0bb410880cb0a010c2e324830a8a03273c2b8861f176d0e6e5f5854f0c8e0e6c3ed8dd10b01106620c8b268953176c0974419870e1f1c1b18c130f9617943908571033a0eec14986ce82bf0e1c04280af18261f2c2f28721083104360978387010a0b44057810d02be140419d8257030612a45808b5b103a149c3fc827792e614fc3e5872104ed14061e083bf0a5a0f0c1e083c5077e3a2c27985bf0a4113ce4ab8c4b182617bc168838718e60b1450f8f3e895315641c383c1078a0efc168866b02560cec12b80d703062c04443888f103a1fe46048c8112e6304c3e586010e4209f42e58b150af214042548f110ac509f65f58b010ff2296c50b86b3090214fc2d28b370f26151c3a9856311c21f6c20984350c9a22fc7e1415f821a04bc1e083bf010a02bc0af845504fa1c34296427d95f21fe413e4455870e0b4419d8257030620744b98c1316d217bc22a415f821a0f041df8085015e057c279852d96021fe429644f387820efc04280af09e6148638b8aef0ff21482279c33d025e0f0c1e284f30c0e17bc7da4607934a28cc7a044f3867a04bc21bc815015e02143fc85e10a7e0e1c60987cb0bca1c8435381ed009a10620afc10d0ab204bc1c383c1077e021416880af02560cec12b80d703062974580888f103a01343fc8c8112e6304c3e585e50bde1c845a28419162a326c28081d1080e1a9c35082c70a6e14f432b801d089a1b52086c12f010a02bc086815f04fd0d9e53f870d14ed09fe2ab85b10a4d057e0af8b0115e216d42ed8a6a82bf0f041df87f902be10dc29685b50b62085e38b8a6c82bf1acc1c383c505a219ac19d8217164e28ec4fb89ad1d163b6411a895712aa0d9c6258c73114e13c45f585a518261f2c66f8bbd0fb62c6432e821302bd085e19d87f9070e16c42ed8b150092181c446881d0ef625cc3e584f3042e09fc5b4870304b62d8c117860b8ec21b9a279c81d12e6304c1c387cb0e42296c4e686b307820efc3b9870316c61b3c27980d3105d181e19d8bbd0bd30844367873116d1176e19d83871d16255c6258c730f96174e5de872100c104360978085015e043475889a7146a2c04578870d15f208cc2248f750bca187c609874d12da1b5444582111779043604280af0ff20f041df810d061e09f4386852c861f02bc042812f0aae0c3c293c527162a1c3c5ad45278e1a3b32187c30f0a4e17944b68c128aaf2c9c3868b1e8a4f0cec4458c7912ee1ea45ad430f8a7e1fe41c3869d0c6a0c3c443881d17d625cc3ed87cb0ea61c843c9430f8676149a086c085015e1fe41e083bf061e10dc08685210e2e14b65698f4b14fd149e16883871bad14865608f4b14d910de7a68ac2821b14fc3fc85e1036600c4026810d03da1e7435382c90c3e186c039430f815e02143fc85e10256013418789af036632ca187c33b061e20744b084370f522c9a21bc0af010a1fe42f0812b009a04bc187881d12e6304c2f283870f961c8420c8961067610dc1c3881d12e61f2c60987210bca1fe41e083bf0d9e3e0c280c81d12c23a2c279870316c513ce024881d12c2223c640833b1d16326c09c8ad303a203e42038daf09ab0b2411344c58a6e3242254c0490676326c09c818703b202f46a6885e886f1ea458a44278b2e143c40b44198ff2178429f849f0d4e1e743c986cf0a22079416382c90036089a187c0af010a1fe42f0812b009a0cec09783bf177a08441878367021a1b3a1cdc6470b0200fc22d845708b2293c099410d8ff217843a6861f02190d9e59383658e2e2c12187c1b31c021b3a097c3c1010a02bc07e87f3025e39c209ac5b317c104be1e082d1026a0e040978bc30b82169c2de830f14d62bcc57780d70306151c4478c090ac610942178e9915f10c3e3f983bf07360c3c5fb899e861f16f42d385c1181e1ee41878365111e30246408a7b0ab2) (q (ReplayFast.packedGroup 6 0x16ac4d789bb136617e47948b9f19b500ce01888f5134e21cc00b8015002600cc4e786630e5a24d42db85bd0b560b441c389af137626cc2fc8822806700c450289bf10e61ea44ab8c7312ee1d42018c8f5134e21cc50289bf0062005c00a8013129a1d7c49a88a512921ea44ab895518e62fac2788033125a1ef44d182d1124e0584057821901fa034c17785b101ae26ba019c8f5134e12a44dd80150026005c013888d064a03e408b89b311a63ca445c803312a5234e2a788d291eb26ac4d388f5139e2f540098015002e28144df8707004923d64d58a050e1626fa478c15111db03e479448d38c8e160a468c5370f25230e07c88d0917f191c3ef48af8a9e18dc2c1488d911a26ea456c5f91a0922a63df88b890e700540098017065a21cc4e78663126a249c19d8951132628144df80350e1e26aa452c7eb0f5d2116422894c9127281438689be911b005c00a8013077e1f7c31d88b90f7e271a439c873132d22162a38584895316fc25441ab835606b43ef48838696045c652487b8572092a439c32d067a1d42438c1031e0121ae2f787cc90d31f9c3d648658a9217bc2b04027804e269a42fc5f9182521462d18572909721b410e423d90e608f2422c7b9128d116632684590b0120e62158808906f1f7c63a8812905f18dc684448781ae151c1cd82ed110e223c2788c81090d208e06b88f519b520861ac87b0903f152466d86471a0d1ed62d385948eb704e4449831480d708dc22d8de0806b0d5c2e1803500d61cb63fa87b48d8b0a743e540278d8a009a0dbc3c9062606dc3ef46c5802e005400987c1128d185e1c68e4887270f2407f8312861f1ea46858584806f23943d28c09103a158c36282ee806700dc0198616853f0e4c40888ae804f00540098017004e25343dc89c6806b0d5c25440279346267c14f8027133600d439689ce806b267c013899b0eb60f0416b898d130e1ea44ab89551896229c5f58b890fba280463a8313062237c40db8087110200d2058c6010f9100d616b83c11f9600cc00b8015002600d41818381124e0dd41188262804f19ac00b80150026207c1878949070e0f0416b898d130e009c4b487a912ae25546258c73114e2fac6098fcb0fba280463a8f9d0586134c0588866861f207c1c383c105ae005c00a8013184a169c2d985c1136626bc496810301ae0c3a042c2df010912a601980310951207e0198031065a0cc41998993139e1704254429f9346005c00a801313760a7c0258934853f268c4cf83c105ae26344c38033002e00540138013006a1cb4180830312920cb41c087a912ae255462588a717d62e243e68e0f1f960dd46f78c75062217f466e829f10610f9618083e50605203608188711a111dee2a4877a8c831904434477f902222bc1c8477b81ae0942396c033006a1cb23bcc8e112a91d7e019803507520c0a3adc32d06661d46331899a8e5b0d4c18046d5878a37b212bc33f04ad132e26484cb1a091aee0c6818919f91ac62d685948ceb1d5c32187da827b193409e466d8c6e34ba32ec3c71be21f7230bc6170ae9194662586110f9115762ae82ee8c7b1d84403461197fa241435d855e8c0f0bbc36385668c0b169c2edc7f71919174e37286eb0ed209222abc6ab0d5a2002296c54701ae340468445278a8e346a035c037006201ac290c49d1b221282280c43108562e32279c8e112cd12362a38ba088ff179c0e8867688af16742b844558e761ce4039443781de0bfa20cc06f00da1d421d8c3af076201ca1dac5491d590e6e2a380d711ea158a1b3c53f093d0d9620e847e861f0c4c162cb9d11290b063d082ea854b292400d801912950a8e35682d311c509fe1c6872b0f9509f635682d3120909de1a48322836700fc0d942598b42164a0d9cb8f036509461c385ef046b0bb46008560842f0d4442c4213838604820d9c4fb03722e020afc313054a0c52099c0cd05aa0bb2097c7f517ed04362b8857303423162069c7f906760b4429f80d3021a035c097821905de221c447881d17d630244b087df0c6a1a742f28e8b0ac22dc42a48611168904be3fc85e116b62d744df8e8b12aa2fac3ef87dd0c6a1d4c34e8cc71b463224103410d8aae14fc3fc833b05a204bc099810d0ff217845ae89bf0c3a1f5c65186a682670e046bf821916b62d7412c8635054504be443881d17d625843ef8e8b0c6a2dc430e869c821b086417780cb1e7a1c345b840d38a7e1fe42f081b30942109401b844701a62dc459480d71d16255c4aa8bfd17d6159c3ef85e50c6a1a72069c7f90e7a303c3eb82c10f39013e09787c7010a02bc1b1810d076a1fe402780d302662d6c0af83670b7e1c3c58a415f82662d6c1c382d1067609fc4bb881d04ee149a099c66b0e1a3a2c76c89bd140e292c11a825104fd034e1b187c7076a1fe41e083bf02be273c52e8ad301a629fc2df85a90b6a07b41a589f1164e102414782c7077606840ce815101f2044c087813312ce304c2f78b45030e14dc32a8e0c830f006c00e804282672c9c59b8547162a1fe427885830b0a18d4229845b1c1a2d8c3c586e481a7296c4e68387078a0b44335833b01a6035c0c18887111e20745f68c09190225cc60987cb0bde1804301872104fa2c540248c9b0272076442f886110ae2e3c0d78f2c81a70cec52d8a17139a0e1c1e183c505a219ac59385b10b3a) (ReplayFast.packedGroup 6 0x29446858a5d0e26274a685ca251a0e29444df8a4d1af628e438a89d29a0f26fc52687010e0629746bd8a389a0715fc6844d018fea1ada66fc5471af1335607c88ae99a7007c07b4ccd8e461f22663c01f0412245a662c2cf062932ee4438b891c5532ce011847a972f032c4d5c38105fd02760b08a490c7e13c45f589d7013a262c3d182d505a632843ed8bb70b06202415489aa937f2e5c4df4cb186a210da600c7bd0f9e347a5cbcb97180228e2656c2cf1c1132a601080f2972f2e5c51e85b7146a1eb43fa8cac972f058452489d7013a32a45288cb114c22e5c2fc87c912da259c4b888f317d6248c6008a391a6e290431f8ca119ea33f433b8f0d0c820aa46f48e4c996332a45288d3b195b28943848a5899531bdc5124ca39a961f7264fc5f90f91324e31f85470bf23592648c4d3099a19f24dfc9bf14b930063878a24972f1c8c6b18a58904f082411445e1815e05860b08a3d0152209c0568b97147216c434f85e11922297404680891af629343f98a590de2294469b8c00992317846b68161147a2e5c51c85b1104e3dd43828a4c991318d460587da99071f0c5224c778bea17cc5c74b978bc228d43fb8a5d0ff22e5a2f0cd6702c228f42f0859d015a02a441386a301120234334482782c228f4306882698b31f7c521c1b50b05058662c81610b8229742df8a4298b328d42f087f70ff22974628cd5114b130de47788f317d625b461b87da9863180c3e6442d8c0210b42af4c0f8152029c032815b02b2030c07b4c059afa2932401c651086905864018161015a02a46b586a30af202340448c019ace19a25f3c0f916f5273e3ac8e0682c334a45308089011602340b085ef139d0406080864f0b052ede2788beb17cd130e111830282c30224045808d139e17444138d2914c2200c51085790ab202b40548089011a19a434f8a350fee1fe452e85cb14b212040b08fa314490586323854713ae02744c5895712aa2ff4625890317d613c4432855f10d61f242eb87db01aa0ec426182830eae1d643aa8b8f02c1200e520880314ba35a45db4bef92f625e44798c4b136e157a5f0cca710c9200e5108be1149a200c5f74bff8e462eea5f7ca411a5229844eb809d011602244c5808d17de18d43298a450bde15243d48d2312ae25545fe8beb0abe1f6c21582dc97df35ac52080ad01521a7c2d2870b14712f864d98089011602345f089cf1a5229842a485ef0f52255c5fe8be5971a157a5bfcb7f0f512f865f08d7d14b12f865208711147216945ff439b86760e6a5ecc11702a12f4618080c3122d2f3e0e98676979b03840a84bc79e7214a2474c8e90a512eee2f787c8976f169c2f04ba1912a2ea25cfcc4118512e761698f12972f1c4452c4b8d884a1b32521ca39140b1c5c51249e582b605640618128936f109461887c8935f26dc51c89af14a21c2c3888a4d13a729646588a54939f359c52249c78f7229824dbc9b7149a26fe3868a2493770cf451249b7815a02a40538bc7093e128451e8453084a151c4db88fb11fe2ff44af85630f52032c1968803177526de2a380ad0152029c2c085850c6a18fc07c8a490d3e17942af8bfd12ae1ea419681591367200c51049af8af21b5c05680a7011a1bfc4d18a38935706d441949a781de15c24d1c49f06ca12824cfc3cd068a01b44cd8191032e0dfc20087c10556314417e499b868a0bfa2bfc7a30afd265e193887b0649264e0cf8cc3131f008407a497586020bf40ce8974931b0bf44c3c39d073e01ca4c0c30105fa1b3c368819d09ca25d614b807292e718fc3ed858109fa118a4b7c7c90f9a1c941c58cdc92c70d54026496189ce068403945558aaa3a124aec7670cb2145216ec9030bae04c43ef84f9036202cc0be82a9105620cc5c0885d10123cac0b282dd1209177e2ef85d70362060471e49598fae15d43658302916716742c943cb870e0e341e588b319b9146675e86730cee14640c28b90929728b400d8019003a253a4a4c53f0ff21a9a4a2c6e70dca11ac1228046925b0f045c383110ea61bb2337ca210036007400c892c8a47148c2fb84a8881b2cc463b8adc87631034337401380260ec24a1c0131ead061e00981868e93004c3a4445580261152086c0130219147e009851e9273004c77c409180260242047c013011d010e00980428127004c04940458026011249bc0131c2d011e0098046926b004c4c74625802618923a6c0130e9924960098da29237004c6fb49178026367a488c0131911243e0098c0e921b004c5db490b80262e5a039c01300e523f632387da91eb136425c475f851209ba3a8c0130ea10fb61d483ed0ebd23260cb840691271ef41f1488d833607c2439cc0b14011d7e0cb82fe8ea31d4c3aa898f1255198e1148302895318fc33941ad8a7e126a0b0c8c91702118c0808584826f04042c181ad026d04d610a82d305dd03f60818136806316f439640278fee04d200bc1c3024500563c186a28027005c00a801312a2005c00a80130062009c1a68949140a26fc386892681a71fa47ac40358a9e191c66b40338c961f7a018c017002a004c4938a05137e00c438480248063005c00a8013124e23d44d38017002a004c018803511262522018c03111ea269c50289bf004e005c00a8013125a00cc48c8ca501f2034c386894881a7005c00a80130cc61cb449a85b70b7a))) (q (q (ReplayFast.packedGroup 6 0x18fc689854712f625e44bf88f3101e312c4918d0519fa16043e487cd095210c40c4845f0e562f1a514c79b0f2a145c3908a289347268c51ec065009928e62818e5e946b25e45c3431987820b5c18c4a31815e2a8a516c6f1156d289614382ca944337a433b49d78b4e164a4dfc2470dcd26be5f588bb0fbe1f6c2eb82a909f225024c5c0650a7e16f4396869d06ae0134250849f083a32da4c4caa305ae2a824a6c54709e713cc3e4493d95d22b8c3788ae492732b8c10c8a868c6701b4319493595d21c8c571492d8dea1bc4589418780ca00640c3492b9a222c742f78b3a8f4b140c26b854488bb04542ca42398a8e24f43d2845f08ba226c11c42c5858a2ea2478c0650036007400c894c91db07245d848898576022a420c11f0b29022e032808a906b0b5c496477b8a8e391a027c2df009d09462a4825080970b7c025452d859e14b2316c065032201ca314c62900de18b21e5c38f0795094616882508ebf0b443bd452d866214b2275c0a109d5120e4038f1c882b2704767425f8e7e097a1b2c4151c95084e13d884082c30acc78740ad84161d7a055c0c7042502a624e85050941029e032801b00320074495409d80ca006c00c801d12a1026e444809a802f031c00b409b80ca006400e801b126902360328c9c8117006c49c408996523ca459c4069869e3712032c08d011602240328c0f1c75019e2fc88ec80cb28d44df8a4d00ca088c033406580d2019451c89bf149a026c21f8a3080d302ac52e809d144a0d045108337145a0cb405480a7021e2f32033c09d065a26fc526806700d20bf436783a91316120c3a740ab813a0cb40328a391a66290451a883514c2295447784f113ae26fc5268065147235ec51e809d065a34cc520854702c229246e28a211a1228d4516883514c23c042fc80f917de2e7a04ec9bf149a019451c8161149228d40558d7b106a0d4c51e8a611a66290452a854711de2fac27888f10b02027422986e50ea633d204ec9bf149a019451c80ab146a0d4c6998a41106a298452a88ef09e235ec51e88f11e0203e404e87210d9e088c3668547015a029c045808d06ca092c24f85c31442342467b48f180ca28e40558a3506a634cc4eb8a408157297451a8065147226fc5268161015629044d78a31089210fc51e88f10b92151c04d83510f52088c4c48b8c91e3297451e8a41146a058452480a9014e26bc3d485c912aa0d4407084f111e1296660c855e815728d44df8a4d00ca28e452c86cd01563012528c3c11c5502ae51a8a5914a202ac6084a5980ce01a44c5848318021d3a528c9bf149a019451c808b0d9e2894111870104922f0452840ab98962ff4628842502c2292405680ab1aa20d1452c898b0f3a1fbc53085f90f9a2e5c2b34d0781960bfa628c9bf149a1b344c58c5094ab02743908065147226fc52686cd14aa30162248a3c971b26fc52686d11eaa0c0252ac9bf149a0584524809d0bf21c845c68d04940b007c111891693af058431f8a4880cb019451a49c78196159a032c9d7140a02b405580650fea1e72032ca55011a022c0328a5114b21d540b08a490a4a02243df87b9148a29843f0c63b0fb625fc4918d1e80cb28c403484811a5211344df8a4d140a022c033808d0d9e019400f87c10fc209bc3df875309721c7a3f0c7e1138d01964df8a4d1ad6019404d8223180a16846c487b306ae03ca3f0c161149229642928a3100d21204694844d140a35ac0458089011a1efc52286650bd6341c5208cf50fc212a2694c9d702c229244df8a4d1462110c51e8a05084a022c044808d1a521fd43f58a5914c214942fc8a550f7e29142a48eb71a3d34a601189bf149a281403387af0d9e0d4c1134a05940a297268fc63b0bd619ca641cbfd1a09303e16f816100963522602c08d0046082423d86ea97b308243754a31937e293436689d794aa120e4df8a4d0e421cdc24149d5877e03e44e9c63f0b0e2f6c65049bb822e0d1c19349b3803e03ca4c5c9bf1809178648b8bd1003e265a241ca61013b0584524809d14ba274c51e8483148217e405680a70f92324c4d7896d08a6171447989d50935027651a809d0bc22f5c52c48ed97de33d22f0ca250bc21c5451c45e18906290451a809d06a6274c51e8161149217e46e28a210f9218fc4b68d9312e1120e51a809d090629741a98a251a6628e45eb871514b1120e4e98a3d02c229242fc80ad014e120c4b688f318f21ea42f080cb0ace10945028a39094216b44d945e1865a02a40538a2506820cdc5108bd91459027604e8a3513a628f40b08a490bf21f244b8892312da23cc2f0832d011a022c0448e3b13a628f40b08a490bf223b451683311442303c2e185af14722904682863f1b2e324a476c96d101e0cb4046808b011238ec0b08a49060e2894057833b1462350c4768ca48bc3023404580891c7626ec52e409d813a23cc2f0409d813a17864b6848393a628f40b08c9f149102762f08a31011a022c0448e3b101e320c4e98a3d02c229242fc8a411a0a151c4df89d713161f0c71687c919260ec44b38971013a238449184830951320e2f08a31011a022c0448e3b13a628f468f80d710ca320a68fcd1f14ba274c51085af1ab2303a68fc9d3147a05845248d1b8bf22dfa362c3870d89346606b833105d9342e1c387ca9a0f36240618bb893a726fc5268a251a0e) (ReplayFast.packedGroup 6 0x27f249ec989203624f280fc97b142940763df8f56a037021455b8ab31506299455082370eaa0cd41e08d2d170d3ed656b8f811b6225ec44b8fb4a033021455250179a5e2c4280acfdd1641404e7f28b38a0232dbc2fc8b4e9fbb3f745b2500f86060bf41aa80f4a01b1efc573500b8f9a3e267c48ad6a013044c0c350078a1e11f2802cb87159d400e31a8cfea0032ba40428ab6818f031c0214fff9e263f627fecaed15c217e456d4ff983963fe27fdcac90c7e2b127fcc1c30bc506ee32b81bb0bc53f6e7ed87da837706ec3514ff781da375a7facae10c7e2b72784cf0915fd3fce14783ba9fe30dd40d881669fdf2cc46848a789fc33f84599448b86f2122c1bb4fed95ba3f946094be397c626627f5cac119ae2b327f4cb6b16662d344568b229fcf2c8458c8cd7160923260ce88c89fcb2cb42fc8b189fc70b5c5694fe19a1229ea7efc0c300853f762fc8b4a9fb73f643aa8ad114022ba27eccae514022b327ebcb3916522aec6108a809fab05d40474fd395961bc45684fd18de22bfa7e7c1e512913f361c383789f93165c06189369b172bcc67a8af69313362c4c44241864a0c8c0218241030d3f1e1e08ac29f8b061c1924fc18ed20b1c7a04fbd87822b3a7ddc34515f93ede57683c115a93ed67508ace9f67183465b4fb186a60bfa7d7c63f16993eae59c8abb15aa32b45404fa98392061a7d3c0af17993e9630980729f432ca42a38b389f3f304c55a4f9d833e06841814f85812e3e127cdcadd020629a27cccadb010a2aa27cac34706013e4e31f8d549f2307247c5c1c50192023a7c4c38715493e1e6c882fe9c930af47244f8581320f8a4a3c01d0036251a7c1c98706053e065af875516cd3dfe3e68f7d8bf22c8a7bdc4d9083e11327bccaeb010a2ae2206cac5081a2a3a7bbcd9106053dae576808515753d8656e808515553d7e07280c8932300044c84f57956a0214573493992722a8a7aac34512d53d4e00e8019126d3d4620e847a928f00644a34f4d80de01c41dc4299843e0a627a5c58b08f53d264f48b6a9e8b1f7c3ee8f110eaa3c4a7a0c7f90f313cfe0e681c50bc53ce6057893c9e6f1efc7964bfb85a22fea79acb250a8e2cd269bcd3715253cb60578ae69e57151c5994f239b223c7e1a282fc9e3b2b742a38ada9df33be458f4f1b8bf2157a78ccb5d16ca1bdc54f4f17967218fc5a94f0b9e162cba789cb4b0c7e2cc2788cb350c7e2d3a6c1cd8316ad3c3e59b863f16a13c2e31f8b489df317e45a44ef58f922bc42fc8af69dcf1254772c4dd08993b7e1418b909db3070c06381289da318646c44ecf96ca17bc59f4a558ff22952174c7f905d13b2e26e84e30d4d3b161e984089a0723ec44a8d029d6f34142af854916553a9621d849b09ae108a751c0731b22364a74fc4e31b212fa629f8be89d3716c45e34e978236166a428c0ef10a13a5615c82489d230edc24d4e8595261c4c5a74e8386421bba73cc59f178d39c642b816494bb167c52e40f38ae627740794e5f81ae2b5c1288b029cbb11dc0234e5b93e2054a727c8890dd5393637787670ed2006a725c11f07aa0caa71ec47907aa0f4c71e4e49855e1e62723c3d5011a0d141e98187064d38f600d8e109c6f1db43b581869c5b1d9c3b481869c331e6c3c98291059521b643688289c2f1d343cb4e1188ee11e400c804692b7007400c801b12b53826123851f0b35381e3898a969c0301cc225856e922f245c07a806d045137de6258dcc9bdb1b9c123809a9357312c4d587cc9bcb0a341664de38a0a11ea6eec2cb1b4d375e2da8c010ae1373e11183009b6b27c40ac429f891a34c429685f90bf617dc10d829e9b470ab41664d9f869632926c9c0eb05fd31a62df89bb022e3ae46ce8c69011917762f785dc9b230e9c1d280729afb15242f38d229af71fd461c433994d60ce455f4d79848e0c8a6b6c6e71d3e1baa63bc2230da5192e4ab895518962fac7a7864b18ee1d5c32487da98ef0f147288f79106225ba325c95517d63d3c4ab8c4b1ca21f7c63a864b10622e0463b896e9ad728f424c43a387320e5c03943a187460e840394d69879a0c8a4a0c7dd18ea25026b3cd65152a1c045aa4d658de61c3454b4d6396ba25863868a9e80cb01944b0496380ca258a4bac06512e92636032898c930301944c0401380ca004a4a1c06512851d26032874888ab019422a410d80ca043228fc0650a3d006e032801a8033019400c401d80ca0072312c0650c491d36032874c924b0194492491b80ca246a660c065198124460328910921f0194487490d80ca24325d8c065176101ce03280729ab30a0c3bf47798a8e1de43d44d518ece11bc3744d4d8e621c7a6a4c0650c3218540394d4380ca00747db4d3b80ca18943a74d37959208dc5a54d298fe630e2688cc0b117d261e032898699ef06841dc4c9d86a20bfa026c0650936125c2e1804c98a3164c2cd85ad024100563c080149833019400e8fa891db019419386eb11da1b9a607c0c30241301615d82489803019430d861f00e52f36032801b0032007448c4bc780ca11247ba86cd0da22774273829500e52f0631f88f8973f142c21084b8971b0084091478d8d421e3434f495d88f214dc4ae4a618de62aca52ec46d0b2529560f686a4949b0b242054a4980ca1e543c982c90a7a249448787d69483046c04744318bf2)) (q (ReplayFast.packedGroup 6 0xe0c5fb87f7025e11945548aaf14ca3cbc2fc863f1ba511960eb838317ee1fdc097860915ca2b6c5708ffd1e3a2ba4534863f19b21d54232460983ae0e0c5fb87f7025e0e143df8a7b1efa206c6094385870e2c8458e8b250c7e1d543ed897918961efc7bf438383ae17444c48f370cd624f44968aed13a2297c5948b3915762b54540833102063edc75082c5112a0e0c1c28bfd19b63f5c2678608925b24f44c487bf125a2c6456e8ac5155629c41e0838701ae0cc4176888717121032496cae71646262455a8acf070e24f41e08a7b058b035c19882c49123170444846df8b821b7a3dbc2231769149e2fc8af3157e151c5f78bf084370d546e2414f829e2d745b2821b0a4e1edc37a8b168f6f1fdc5ae898b2191149e581814f829e086c293892d16aa2b8c3db8b0d0df62d623dbcb590fee16f43db8353219924b64968e64927b1fdc35bc5c10d6d24b610d85270fee2fdc0a7892d0436149c3fb814f0b7a1edc1a983571279149e57c8afb029e3f42243d0971641053e10d87f30a4e0cb4792814f069a262c1a98357186a26246438ae315962cbc5588a77161a040c1c3848683df2a1c3878ad8829f086c3f9814f0b4e1eb20a7cafb15f2086c2938a4f03de053c37a8aee829f1fcc29f8be90d3a053c250849f083a3eca0f7cc7d0fe614fc352869d033607bc04b89a2949f086c2de8c7c8a4f149c10d494d866229aa293c7f30f5d08e616b8abe843708e410d852715f6149c86d421b8472086c3bdcb491d3e2d2a293c3531e71086e293823916ca2c845aa901516c21c8c666896d11e6203c4b38beb12e2248c5f38ab315ca0b443bd83871116293c50589c10daa3d3c0018a7901ae3c341788b8104360854793477b93822cc47898547129a1604786877a97cf2d845f387b30b561c1c5874be797ce3ffa293c2392136149c5ae90c98de22dba84dc2390f6616ac86445278472425c293909b0bf243145978a771e16374a84dd0950de218fc4e48a570862426a293c2391b8a149a84bd097163d436e57c90b18dee2a2265dd0eb05fe0c047a690b08473075c3fa8bd717aa0cb41a6835721aa08e45a98b4915c22abc5498ac91a6e25dc1e08cba847308e43d685ab21bd08e686d82390bf24372875c0c5032203d2874cea11509439e3d190e597560bfa782caef1e0a29aa871c54715e542de57790b715f1438627384df0f39437e0578c7d15c543764c490db015e3c745518939180629a211ccb391f6e26244e88a1b14be2d7456a8a9f1e2e2aec354832f0471436e0578adaa1b31c0c54a50d781ae29ea86ac0af15c9434e7b8855e97cf2d2c5988f451e520efc5f350d1865e0cec53350478c7e411a864c7bf2191433e2de86d8a19b1bc4865c085156143264968b56a18f1d545b750c58eaa2d62861c35315f943061258276a17f20ec64f50a39fbe25aa808c0192145149e8088b0d16b22c7c5a48ef91e16149c5975011a12a425c378901116263c446894d6b99c2040c19a8d6b12013a062e08e80a17b23fc47250bb8412011285bcaf115e617e485b4a0994122a3a120ce47048142e63fa8afca16f18fc6894fc79f8e2b6a85ac28d0526101a859c32f157125362fc894c97532ccc5d48a7aa1630a4c0c98072a15f2b0c5508cd914cd42b6517877ea1572be43e4872315fd42a685087c8999b2d845aa90151999429e56d904b1c562b0a5e6ce3b070e2f32852c33d12ed428e00d801d125142867be8b6aa13f07ac351505d80da417284ec11100853a7e3788b4e922721444d38e9f1961182603189130c11426e3df902aa133065c0cc82fea12f1bc459250958de22cd2849c0b701b9269e2dc89a69df7073477d4d6b91360c5a345c68b03da35aa848c74507561f5a152c01d0549423e1d183cf080d423600f80f4a1172b841688aae814b0294050867ca113116c70f4c618c0631826c3c72b1b0d421e3e48d0b1ff9421613f8cdca107067c0394299868a0c8a134c269053142064418aa29833006460c48e78a7613a2294c8e70a5141fe6c88404a0fb0d1423684691c8e27641204c3189a21f222fec38f186115ee2fe87290f9113ee30186bb0f99118627d857b082e118283dc7f920f307b45f450778fda1f5a83ac53f0b4a1a72839c7c315cd41c67238324a0df14f4039506d95d22e1c568506b8c06180466e4fc5821e010a4a8c08f12a202441a28fc4a0bb03c482e5069870e0b441ba5067867a0d045325065867604e2831cf810fb9418658285f9161514ce2998798a0bf21dc3ee505d9a9215d282dc3511d45350e00c8d429f4b183c7d250598b52295281bc3cf206d415e2b7857501de173282ac2251f0518ce0388632a0a7081c039505185260ef2827c35312d5413658e85251609412e54682371585412602380430b31411e56c8ae115b6149c57241bb8fe606ea822c34d15f9410e58b9041953e1c3c5ae503f8de22d5a81ecac90bf22b0a7becf7d169940ee5ab8b1120731c3c54c5037858e101a81ac3531e6d40be3df902b12f6203c817503395520864546502fa05e2c42818c87114d540be5918b5f166640b62a38cd68a0f141c28987988a5b2b3c599852d14f540ae7c087daa053010c022832d06660ca44a746ef8a1e144c377502784ce083a812cf811aa5408e5888b6717822d32706c7f91c1940868088b24a0370e5465849fd8132) (ReplayFast.packedGroup 6 0x8947784e639062398a878c9c30f2d43be37f87011515395e2da8e56a1db1be437f8b12a1bf27c40a850dd84421b3a7f9c4051fe6102268ac50d1a2a1b347188fd286730ce43d450d98e161c3454550d788d6125a764cec9011d43562dd90cd86aa1eca681c96d1896203c6818e1ea19311ec46e50c5976a3b0c1138071089942fe3f487aca17b2b645748715150d42de286842111b9245e48b896a9fdf3fbc57846898f5e1a243d950ad8e421b347a441f3a13207ca16dc2db0f5d426e664801a9a97352c3ed50978a1e144c3725095966a3cd42c050918e462be2823c2b1055a1b9a343c6870d1a1eb215bc2b3056e1b9a81ac6910f5940c686b8ab4976323740468bb10dcd011602280470dd540be237804ca04b3d247c9cb4d16662dac8508f929f6b007400d8fb4a0472ac41678acaa03b1bac37282bb0edd237637588890dc91436286850b0dc91dee37385110dd5053e1d1840481ef1d4c651406780ce03dc32987c3029d03de03387a70ef61f0c07b81d717a2237280bc447092d405611b8d2c9fdf2bcc8188abe9faf1d54696477b8f4e3f5c3e180f70ef6075a643cc87161a43645aa4dc99b921f7a7f6c10314d53f860118ec29faf1f0c0a78635205d3f4e79b86cd09b601ca674cce9166134661678d189fa329e453e86f114ed26de4db8afa9e6f1b4414a86cc94a73f4c566406783ae019c5298d7b0f863f42529c1d714a61f0c5eb8f3694a71f0c3df814f0c6a1eec5294fd19a660d4c80090d5015e3f3637e8a86945b2acc5168ab09e4f035c1784b91a04a1f22529cf27205527164e28a0f14a62e427e1c9bd140e292c5c84fb5808e010c2cd49298e1e24a27d9cabb15aa0b3c55d8ad515023dfe1988d309ee31e743c982b105953d8e08f81869e9742843e64f059e0a2be22a2c49f093a13742a24f398de22c7a793c97f12462d347938b2287070e0c5b08a970e2a2c3a793cb6716d617e480b4f038092035c3ad4eff8086011419340678f4e1f0c0334d2d9a5a1f7214ec29d0f993a7e7b88cd89073431467a429f859e151c68488fb18e60a7a16dc3570b8d0b6647988e30abe0b6c16c88389cd70f6408c8b7a8a57151c2954e658e7e3152718c06f00da1d3a6e9c06d044a24326e5c97b101e3f84567498d930e263417f822501d601ca46dc2d311b534ee3e08b668bf71f0457e41d58bf6075433b44f3859e13ca674d095165d2f462de85da93f316f43d949b79fa22be2033c0671ec514b616b8e30847317e45fe8c4b136e22b2033c52d00ce08e23bdcbd711b90bce08189f880cf399451887bb17ae2f4417980671e4a1eec0a786350ef61efc8158f49217d2f465b786fd153d27f624a86cc8a4f1bdc543423995f6403411c852d0d52053c4fe8da1154a1eec7928af90a4e0d2469d82768a4f1aa457c8af70a4e2c0a11ccafb15ae14b4792814f0f7627f46d08aa504722dec13b834917a22bbc37a8ce91a7718241254bd18f66170c5e888e58412092a11cc6351a76086c579823911c934ee5358af30a8e2afc16b90bd1a112fa63fc82c70e621d943ca452d9ec603de5f48d3b201a195432b863503ae1eec792808505be03dc09787bf0a59370e3f9853f190a1e74367801b051a089a472c54711ca23fc8168aee9b331efc58840f78fee07b41ab85c10e5a27c44f2815b02b2043c0c380f7058e0f4c4644c858fe614fc6424d3b80964032296cb6b070e14b2674cb5d216e2d22666c79b18fb36643ca472d86ae170c396493f8032007400d893e98d313842a24be9829e3d8a5f3c0d90bf6158216ec54905b925be728896e858b0b3c162499f8cd6012a2eec5490bb920661cf899e8d1f13d478142dd80560b7214fc331053d146627a851888bf117c40c468b8d1e1a2a120c34504812f064d090ac80bb0b7c02e4951812625425cec34718d129263fc8a488d8b0b443624a4f85a23f32510c4e71a75268e19e8b9c8a3f091c28f49938fde42424c5c50f1e9523d62b68992883f107c47a4065852e0192499c0b30915053e3dd814e925b3cd459a8a7d1e2239aa46acfef1599232e3ce8e0b0a81206e6e58b18829f053c40d85a7186a1eb43d985950fe60cb407c88cb06921efc7da48cb829e206c2d387ad0fe6407240dc81b206a075a44ec6cd1b86108a40dc7bf16be053c0eb87af0fea34cc1c1c3830e061bec54d438396261bf4545414f83ae0e0c0a786e18fee30ea230cb21160a1c0c546414f829e0e0c0eb83530c1211843708b6516522d4c59c8b6f1e2e431c2a387db11f225ec58b880f011203e440d899715a9206e59485471a12371454046e185e6053c23080679e4a1efc7c08b4d0a8e019a2a9c55319d11826111898088cb18fc510446183ae2f5c1c1438589c61b321c1ceef03ae0e0c5fb834d0f661fdc09783070f4e0e145988b1920262b7459a8a3f13f62cb45558fed05a20e1c3aa896d12ce25c402e88f3111624cc5f589231e8a1b543ed8f4f1e1a3f0c4188833113a232c230812b00d20d0c5838eff0a4a13ac33e446193f626c458c85c714e2120406b8cd905e21e7c230854b03f61b821c2c1d707062fdc3fb812f08ca01a41c28ab315522abc55b8aa70a8e2f021c2c1d707062fdc3fb812f08ca01a41c28ae11ffa411c5744385870a40545a58b611e2623545874385870a1efc2a39022870b0e1456d446583ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7ce08d85d308ee046c2e9841d03761b343c086e704920254117874d0e421b443f3845308421fcc5eb81f30f660cb41aa82f505f207d428687c30d3619c4581469b83761fcc8a2467195e2327c55f819312d9143631481a302ba14320f9c1bb0fe6046c28f84210b8e00845eb86cd0e9a1e0407586e70492025409481f28b17449c6de451f88d6174a210c1bb0236374c12f844300e61b344ee80f10f560f6e2ba806505fd06ee08d8bd718b61eb43388cbf0ba6114c20e846b08ea1b343a681bb0b6641744e181f71c321d4c71787db12f6203c57985810b0e153c4f041bb8236316c2e987af083a1b44366874d0e7a0bd45e98475084211ac22987ad197e19c46e98bd70b8e0f6c37387690f0644440dd851f15e906ee30981ba8a3f1d4c2e887c502d636941df8b330c8e153c5ee43db8236316c2e9846b0ce21eb465f85c70f5e107436886cd0e9a1cf417a82f917a6114c1968bd7045e09240fb86910d36068c0ae83db0f8614365798af50c8e153c2c088fb1206176425ccb030bde2bc21edcaf3159e064c4bd8db1142a1f641ed8e2b113223fc25c8fed0b0912e62a38af087b729a456e8a871e3a35aa0c9c897101e05d45348add1e3a33820baca111c55046e08d817518b61eb42e983db0b6e16f42488e9903250f6e6f1847b03ee09243bd4193808a05d462d85d308a61ebc19687ad0ce2046c6e98bd70b8e3994039849108de124c36886cd05ea1c840fb80191c321d4c2c580f90392371c55f8d8b12f6225c750819315c107de8238cb483e70d5410d81f321bd064e56e8adb19262bb20bac7f3023601146e98bd70326025c04a817502d2162c07c81c90232092437386eb0ea61d843c0847b04e21b34657839f09222bc487887b3065a2afc6c5897b112e203c7508f2915b905d60c98095012e1f9c08d80451ba61d3403986cd088e136423d8e730dd6092473581750f89064e08d80451ba62f5c0e281f703261d3403986cd088e3d446d3825d81320b2a0fbc6e70ef61da400c41c58dca1d9c46e4193808a039403787e702361b8c0c9834906aa09240938099056e03240b78171097235343e241938dc6039403787e71ba62f5c3d982ff130e064c67b80c9038a086c04d8127057235e20e2c47b1316026428685e305961f143988da68237011462b81c50236237400c8bb1111211c482382b703ee1c8439e874d0e62039460d8ccd04ba1eac2c782ff0326032212ecc1b01ca147c15f8bd70f660cb41ed80f901560e7c3e28ed1157e2c0c57b8ad715e23a8412e8c9e8f6b36c44bd889706322b5a1cfc39f06fd0f6e064859502e219920fbc7970f2a1fcc4e1411b98ae374c5eb809502360b2c74b83db0b16201c4e18e16838b01145eb86e70dd61d4c3b48e1102362f141ed858b0e9a1b340fb84250389162e0b48f5e87b7196c3da41f78d9a11c462b82bf1ba62f5c4e18f710fce07dc64a87b283ef046c2d087ab0b16113403781f7039e05cc65d41c582360efc1ed83dd039a07143de87c30b2a03242d3912d01961f744bd88f30ace2bc274bc11b0dc609248a48e969e7f1b343b487671ba6107421f8441003a1bac4f880730492310c1a49099228e3cfc660811f229307345bd51478226451a0edc11303b6451e07581509e7f350421f85c682eb04640ba8b7b01923cfc07284e300e545165eb8af6a1e31eb43f98761169932563678c5704460be40228c9511ba00642388769208e43c264ac11b192a16528a1d0c70fb545064b689071402269451985eb0a9e17642eb913f8f921f34263817f1ab144f6564863b158d44ee31d8d2e9b6336c456b44278b42109c5dc5139812e072c40bc81704b103ce2b980f301860084803cbb9200e165a89bc5b3217d44d61128072a2671f9c88e88cb0fae1ebc14683f3059544c6011912f841235b2896c92b168e2d4c2f38b289c07155c3974d818ba2170c2dd8b13164a10bc2f38eb6919b2b7455e8ae11546380c53444bb8a1a12ea231c261119a151c78085811b02003c231512b88d610fc24d512980e61d2462a4c1796522ce45a385e7182d449689391250ac1449e2a48547165514be237852f0935449649585e7168d3a962358ea4a247142428986a4a2430d4c710511da23e1b3404c82b1223a1e4a88fc6cd1c161e7488ec4951385446e2ca81151ca1446650a883b201520be2a7882ea22f0894367511595120d0453540b18e4a02c2889c9150621444600e90c8a21f1d043cb506b884a159a7dacae90e0a2b8a728c0191f6925be728906b12dd442e10682489a0f0d1468348098666442a400c82919ba2024400810502bd44360b3837885130a24138510b859e1de2442c03f007622144fd4801906220040828f42a1f71c443898a8a93eb10a45b690fb16b110a64fa8429153908ee58e823b16913146010846918a1425616b86509d232d2c37c8b4e8f4b1e9474844ef8bf2151c4ab895512be31e45fe84f1124635c467e8ed31e023cec339867709de4252884c40308120e8c6c8829703320eea84ac1a9025a13aa6cbcb131b2e4252826d04d164943b68768b0f0e222d82883cb4b163a2c2c8168b2ca20b2c7467e8b2ca2070b243ca4149880e052420151018a6a1e5a87fc6f31aba29da87ece390f5143ee3868a9a83a7074c71150f9899e132433950f788d6108a87aca3d093543ce15580ac9de3) (q (ReplayFast.packedGroup 6 0x94152893f0a4a019c52287510fc1135600d8f5280d702740358bd71c7501ae26a893f0036007400c806b18320b7c494801b003a431226ac4d500d61f0c522801b003a00644a98e2b1296011c0208e030e5a0a94332866f0bce207c4ad85ab209123c668b8cc480d71fd40358c5f054901ae45c893f0fea39d433780190036007449b895b183238ac4a580470c7e01ac70b80a6917316dc6bb44d59c56252c60c832f059e0b7c3fa801b003a006448c83c109aa24dc73a895b0cde32b40818895113231cc47f88d311721eec4788bcd05da032c64a8fa689ab006c00e80191232011c70b801b003a00644a98e2b12960f0460c832f059e0b7c3fa80a700ce08dc52283110a92225473486a92022251c39887ad218a1b3c6e184d5223d38ae00e801b003202741a68efe926f168449b4e1781161baa701c5bd06cd249e07681e902a509063d4809d003a006c00c8927003a006c00c8e8b066e38ec120894e9b8f1f045b54dbd8ae6138c6c44c7f8b4a31fa6d3c1a10c61137626e84e30d45369608a81112136010a63ec1f7208e1da463e4d8b8b22072c46e4d6b86a609dc614824501850b7616e87da9a9b0e044354cf7862e0d240c94c058f822b7a49dcde50801200e3e08b408e5f11c469a88070a1240722eec6e5180a1baa171ca3d0941036e3ae8807022a38b205acc4b17fa152443587c90abe0a0c0c484d119ba20440318843118a24ec2ee80b501b60b8c7018904816b003c05a88028bbb2ff42a4855f09a210bc39744f7801e02cc2ee813109ee129a317cd890ae6112c3174ce78c8e153c47c4ccf8412431264ac5b31ec9320e5918c3f16652f662fd8a1491132f5c2fd888893b30e046a5488991120c5c1a48bd7065a03d457b8ce713b12f064b38beb1429276657e8abf0ec21b9c50a822f12f6225c0ba8ad6862f03d45eb831715ee222467349ab8c762d1a48bc63b16810c5e5ec8bd7062e2bc234dcb230f822b6a18bc0f517ae2bdc5eb831719ca2c0c16f869b11de2ff44798beb123e25b46b886730f921f342668283122e27bc4d2868f1781245e5eb85fa8d372f5c34d8af317ae046c18b87b319ca2f6458185ab13b2159c48b80cb135625e24eccaf9085e2bba48bc2bf0abe159c2a480cb0fbe0efc6418a1516f609dc4ec8ccf122d320e3e18af48d372f5c08d831717b21a6c10d8afd1ce6114c5778af915e23b4c2178c8311f51a6e07a8bd715ee2f5c08d80f5062e33945ec869b16060b7c51989ef134a29ac57c8abf15e2325433b81d51bd225b44bd87c90f9a1a3c3948d58999b091465ac8ed0645325648e8beb123e312c3e68ca107020efc17e827716f60824061469b860e15e416f8af71fde1a6c57a880f0f86407a5eccbd7023631b457c8bd915111a6e2a78b0314d62afc34d8d08862f2f5c0eb83170692339407a8bd715ea2bdc4b5c5eb1605030e4b580c3122d21a681e8ad48fa31f0c896477d8f862d02331c0231ad90c5e5eb80f50bca064c18b8b030cc62bda3a2c63f15e5198e2f5877c8ba7008c20e85d2862f046c5eb8ce510d21f9c2db8317075e0bdc3e880131ee213742ba43178fce1f5c3a289110e8603c42ba86630046113a0c9c31702362f5c57c8a89032611c45ecc70f15dd28463e08ace91132f5c0eb458b8f7e3d2a11dcb1d0476157a18bc0f517ae2bdc2c583170f86046c3de80f517ae38bc16f8b0314d62be455f8af115e62bd410d8aef085e22b447788f317d645022c5c3170f861ef407a8bd71c5e0b7c095858b16062afc5798af51fde1a6e407897b2281162e07a9144862f2f5c2c583168ce32cb42a38b1c8b17438c578431781ea2f5c5798af70a1a18fc650897b101e160422981939ce62bf207ac11b17ae1fcc4488c1b18b61eb43d785bd0b660cb407a802303261ef43dd87b90a1a2bc45a08b330ba6114c32383b9101e25ec3f287530dce08bc18b43b98c8e3b4a18bc90111360c5c56581f3950a1c3c560419398361fcc62d80f50046174c22987af065a1eb42d985bd1122046c5eb81f50ec21b9c1178249208e1e5439087bf0f822afc1ce850d20862bc40c9831712da226447f8af30b0a2eec4f040f58fe61eb42de8c1b17ae07cc07a8bd90fe6316c5eb8c1b0f5a16f42e981f388f6378c04c81f281eb1fcc62d80f50ba50e762c59127163103d673987f30f5e0cb462d8c1b11222f5c37286eb0ea61d9c444822f041a0ee407a87c3073a14365088ad6873b2b3c18b889712f636c218bce2b1f360c5a07ac11b0fe61eb42d98bd711221ebc00f850d1836316c19685bd0f8a0e7406590eb01ea0e7c1df87dd12f623cc44b8671224e158c2b0869b159e17bc18b8bdd93c22caa4c5c8650ac61a6e58b842f16b919c6561881b062d0e761818f83073a19c2286c50d06060ebc00986718a7a3dc2286c2f701ea067c3eb43b98ea61fcc3d7832d0f5a16cc2de8c5b1836046c5eb878307721ef4488862303be1a8c31a8ae714221f944bd889702ea2b3a1dcc721003e10648078381052e0ee43e190430f9625b44b388f317d61f6c57a864708422cbc58c8b07085e3ada210c5ef1645046e08d82230d9e1cc40facbd715f907ce3b38e18837725ec4078fee8237046c01081bb0fe610840f98c43069207d437286e7128a11dc20e8475048e171c4f886cd2222076c3a641f583761fcc08d87811e7d) (ReplayFast.packedGroup 6 0x3dc3fc8085150e1f0454c428f88022934036828706fe1f0c6ce8d9f021e05da07bca6303da2a0c07b848508121014242828f149b368c1914485879a021454340f794c607b4762848501ee16d460082c90816102403283d5003214dc28386a481ef298c0f6848507562a7c2f28ec5151a36d400c8537149a03e408b8a8f1cda0b242058409070201941df80f7040d39b61d58a9f1f4a2a447368405070221ac8a7c96d101e234a736c3bf127d0eae1d58924949b298c0f68ec51b6a006429b84850bca2a0c54f8a4d080a102c1df83cd05922a1c7d28c131522259c5f588bf0fbe2a3c31a9058949b2a7c53181ed1d8a36d400c8537090a17941c08065149a0efc1f380f71e8129360d08a6303da29342044db59b3a298a526c28f1b6912160f68ec5150639b4242801907aa044c2028409051e29342df89f102a206746dacd9f077529360f689491b69121654f81ed132a288c29b914d0d4e1a8c54585a90b6a18d432a8a8f14122a3454885ef090a241c4b6897b0bb2175c3e687c9117e23e426381b107951216479880f0abe12141dc43ab87562932762c2c71d8945360f685bf0d4d41de30e9076a2970cd480a41d38cee074c33951498752451e3f887d6a0d741ac24d51458c7e2aaa8a1c103066a342468b8ea0815702ac68a8fa50bc544ce3d987af0b4e1ffa65fc42521591ede01285928a8b16ac69a8471100e14242a2476980461eda337c6cf0d9a1eb47ac8491223e1bac14690bb044d0ece3b487e70f5a1cf436787bd0fae0ecc33791328ed31f9c3d787ad0e7a1b345fb876905b6447c65f83f319861f5a88ed11d22830a3416547ed8e7a2f5c3f387ad1ba61fb488f911d05951fb63f689251ee21f5c29e8012a22303940474ee599963dc2524c48f1dc91da639e86cf0fce2fdc5eb8a4918363d643b48ce5928e1dea337c73d0d9e35843f38f59183603d467283590ef609141138293051a1f5c337879ca1e708bc3bd50f186aa438e2e087b2a1bf0efc6b58fc6a18b10742ee50c1880a102c15782cc9fc316dc5e3441f8f261e5429b841f21e61c7a3bdc77b0dd635b47a88fe0a177008c00f90bb0d9d1d963b1876500310b6e16d87ac928b007c67c89450a221dba85fc5bd0ffd0a9604b82a4a13f11e484b825887bf025c04c83de972f248448f88f31896262c5cb886aa0932c4c58686f1161d410e5a18707167900765b08b0f003a2d5281acb131b1e2d6280fc75511f92e8e5578ba3165940761678e9ea02318ec6aa4f7f832a01ca073c0e7011d398e1678f7e913b1914731471ba2862d920fac6cd069218248078997044a310c62d8123011e163c21187cf0e3607d444e4be197c22eea807c349132e02540e490c09f4f368c2044f83a13207c27b9c5eb1ee637327bacac914022b827b2c7f9213d3d7e3df8b9f0e3d3d4e235843d092d386e1218e1b0dcd3d2e23b8f3f8b26196477fc5971b16164a700cc011c013b460de869e9d5f1b3c3668225089601ca74cc0f10c3e15c274bc29504513a2e84b88dc9b0b361459e4e6b8c762c2a734c3d100313976373877b0edd394656385e7159138ee2cd859508e2173a6c2c705168527860e68d8481231fac61d408f811e0242049c4f117d622fc4f085848123024c04880189c5b27ec51f89b116722b7459a864b165538ae40a8dcc9c2f1ccc29e87929b870e8c1e884069ac317045e14d49964e17bc5a24d438ed21d9c00c4c958d461a8429f85ca9287250c2cd4c1f8c8e2d1a60cca8f160e1c3c5974bdb967a1c245484bcd963e1c145924a45850e0b324d3cadd05ae2b124a8c3471d71245648a8950929f16c47ba491596ea1ea448a8aff146627bc4d28afd0f721efc581864b15e924565ba8abf15fa1f0456b8929129e1d8448a81748223315c2c985950222045484d8e5c92b718ec6f7895391f214624a8c5fb15ad253e5ba8c1e8afb2fac5c48a010afa3a824a5cd1711a5251e1048248927f22fc5ed88d2926f35244d3492995f624663808a8891ff00ec01e8cc513cd23e63ed82a90fbd233e1a883a9080922a647e8ac4908b191c5ec47e18b4e42fa337c7e92069177e1a98c0689ab13942b742a581320f82120c34905fd02762d084711ae600967138544803b34bc4678d8e80371c8c6e64019813a009460c801d0036006448c8241077e013c1e08e3b12a2253a120c01d0032006c0128d43048225545f582a486cf43e42af42a58fbe0a944ad8947117e22a2152c6351ca109e619b823714a1061e2d88366814f153c32385df1ac2160204ec7c1128d022e1bd8db304f2098a035cf0d008f13ac33b40418bce15246014025813a00940208c250549011646986471d5d009600e801b0032011426a895b0036007400c8041054a16cc4a985470b7a24fc0358025014e019c522864711f1010600d8019003a01ac0128045014e1d5426a866b0032006c00e806b0fc224fc022895b0c7e011c02087db12f61514479880f0b86022c0c3866f1a12252a0c3c4d512b601ac00d801d0032011c020854712a616dc2a2408b830e022c5e28e3b0cd601ac00d801d0032011c02080690a8a19bc2db895300ce0ed452247e18036006400e806b004a1f8437d80a68fc3006c00e8019008e237226ac01b0032007402388dd09a91d4631a8a0089ab006c00e8019108a007426a85a70036006449b806b0b56))) (q (ReplayFast.packedGroup 6 0x2f828b6cd3313f238bc8968bef0fb545ae07287310f823e628b4c7c1150d452e6c08a7c9dab29b453a81f51da94056065886499cf300c59048778e620e0c80a8ee90f82431c3df87370e621c8467385bd0b5621da673d0c7202a03946734d9b8bde207a673c7370e621c843d687f7015e1f046cd8ae090ef21dc67350c79fc2412e3988382a02b1cc407290150f82143280acf0915f62a945448abf059e0cbc80a4feb81da16ec0a948d591aa3fac2c18cd7020629b27ebca6b15120cd455f420f8446083a230c69f0f561a8a072c7c108aa039489080e508aa1cdc398846092eb1ffc3d7446188c21ffc11f838288c316cc74c41f594ea18ec53940e58e6e1efc39d84550e721cc43908fd712ea1ebc36584611b22416c3fb82ff01ca07d467388771a660e0a673caed16ca2a7c5408fb715aa0b5c863914a88c33f5c3d791330ffe27e42308b6f16722d945a38ce7162d11867eb87af0ffe27e43d985c12266182423081f5132e039407c82ff07021f2c4b6880f15ea234c57944618a1a118482591689faf0cb41a983490a1a2c0c8b4916b1fae412e2f78af49faf412c7eb516b9d9e2c828b4cf0920bd459e5768ad516722a7c8a18a8090ef44b4717839d10ee3f6c5f78fc6855f0abc20548779e8a44b443b51658bf233626cdcf6b1b3602bc55e4d9b815e3e647368ffd1546327c06b896d11e6222c2b38d9b1cc5458e37d8ad882e305c404751618c12444417f4fd795b62c947e38ac316420b5c7eb4b958a8e2e543d4515f8a8e2eda52cc54714b1435e21f90d699df07b42df869e8db700643b5809a85cb3a3c335915b0b7240845b785791e6a2c942408d8116da04ac52b8a131e221fec27787a9065a457c56886db11de259c48e85610f9a19dc06582e50702074455b8cef060a0abe20282af1bc91b6e5f584f1176e33d43ef88f91da63ca40da86db08c5457e6c08b6d066e2a6a277c95509de2fac47c5159a2b22c4a8aec2831ca9456e5898d8116da456638b8a9a830b06140c68676a19b34ec5744f9581de3e52603c3570b76301a808c5eb2021365e6958ba49b0336048ac91609b03456c6cb8f11169e36045fe891f11de23cc8af8b350256284c5928f35219a45745b750cd89e23ca45f58d710bf2328447c8bb70cee06d42754d97a2be1fdc57f4d81a2b22adc878915922be456c59a8b4f22c22c946c08b59219a2dbc3ff8d97115943368ae915e9b0343348ad9159169e45845928ab704362c4c59a842f1b0234145a187bb204143368ac90cd156d458686a8ab6a2b30b7c8ac4d97a2be1fac3fb9021164a456c7888b4f16de2cd4774823911f6247c6cb46418c7e17e445688ef17fa23cc5f5891f12da1f7c47c8ebd0f9a19041e5515f95fe0d5c3d740478c7e23bc5fe88f317d62edc48f8d711b5223e4023515d8fd62bfa8adc2bf22b334ec800515796861f0c8004e8b804611dc2ee4e099c7a0f543758e8b064238228aac3a70801454e0e68bb0a2a3350c374494d929a2afa136c26d100d44762de8bc2911b102c20181bf1119430e23b86e4849b0ae4126502995261c3c5a44fbf950e1c3c5714ee787823efa756ca6b154a0cec5444e6d94ca02145344d479a8e21aa72fcaf119b229aa714caf114d62a9472f8af4929b25345524db592f631964798c0996462d3453d8b41076a2ad2601ca79167e2d2c7568ab2949b191c54842a7854e298a310c621121d223e584854916091fb65488549151918ae038806d0c56264a3f3c7b91b051a46387821900822c2a25bcb3d16121c3c54842eb896e1ee4175903a8ad307bc57144b78fce1ebc3dc90c30fce3d6424ac7b90f7a3cb2242cacf15ce2a648a18a7a8767025c04a87708193032404741198c762d32021c119008508061008b3c85d71f9c3d683b305d61cf4367828d04221b343f387bb0f721ef43f687af065a089c2428023069a0d5c1f989890fae17942b48cc30b560e7453d8b2318062ad21d9c2eb0e7a1b3c14686cd0fce16cc49287d70fda1ebc1f982271ee2008c77342eb8e7a1f9c3dc879d0f2a0ecc04a82bd05761eec36686cf1996109410887bd0fda1ebc3d6832d223e306c2d985c10d220e7477387d700420e0448781230656262455282eb111e3024591856301ae29aa1d9c73d0fce382c3ca879d0f721b343f687ad0ee2125488f85b30d220eca156c2bb055a1e52242d11f223a1b3a136c5ab08e238a42898efe849707b43fc840a821f0c9463281bd1f0503de07b810f015e2a1a087cdb5152203dc5498a83067e298c71c8e35065a0f3475c8a8f0c6e153c08787bd153e17ac12588fb1499092e62589030f9a17641c0815d06fd043e71a8e39079a0cb4541833f14c61214087824b1af2367419180191a860914814826b88ea1b92125c32d1c6a2a0c19f8a631c720f34087826b049609b454c424b9c7238d41e68db5090a03dc541833f14c60cb4125902884d709ac54c424b952e2a4475c8a8f04960ca407c81130cc21bfc00c8a8b0a6a119c02287530a2a12dc54c410f821e0c926dac0f71b690fe63cb83f90f25121607b832d1c6a38e4541833f14c612146dac0af0f862a1a242ca83090a3ae45498a91151e18dc54184851b6a39b454f80af0f7a2a1a736c96d124217ac33b87cd182607441c0828f150d36d64078a4d9cf622ba07bca831c720cb471a833f0666) (q (ReplayFast.packedGroup 6 0xf4c1ea80189a8b391c4a84c5f95fa317c5678a7b15320d045b4812f1e91317e54c833514f5202e3fc8d91080a100c0f586bf859201ca2f9c5350f2515764b6896718f22fac3d487df168a18ec5a84527872a20641a283cd194a0c8c0e1837f0566083414488588387149c0e1801e8a4f031c0e1802088cb2b0c5dd8ac6819f16748bf40a792aa13c44ab89030a9e029c7b6800f019d113e271844e83df17cc3e4415f8356076209bc333059e06da080c6bf0ab9020e0af81ef026e2bb429381010ad224d43e48971124625b40418abd1f7e01a45348adb15c208f42d5846515b904060808137826e1fac56b410195da3efc0418abd00d229a42b481ef15b6149c51789eb02be2b8411e85ab15ba3c7411c863f17de23ec48f8ca111f204047868056847b35143d6415f98be04de0418abd17ee2b5a041cad70106421c61d408383de2b6c4058a691f9a2b747cd83071e3a149c04186d7145e27ac551898901ae0cc466d88ef11ee2e242788855103a33140af8f43027204dc73181fb1066093c11e508790163f347cd8add15ae15a40f78adb0a4e1fac3fb8aed15c23ca447d8c4b047245d23dbc5ab187211c43fb8a3d0f6d3f3656b8c350ad2020c4058cdf21793efe2b490bc99bf28f42a2480b90162a8c15f835504362b743d98ad90b822b8456b856915d214940f78adb0a4e22945768cdf09522b8c6b7c239123d202e4058aed05be15a47e6480b95ae202c571856915d20d5c0f78adb0a4e3ba40018ad919be2b72405c56915d207bc56d852715ae24f4774835715c22b64001852515ba19be11c891f095115a656b8d770cde07bc2b485ab1e3a149c2e18a6915b62b5c5eb8aa319b223dc40e812f10162af2337c1ef0ad216ac78e85270b8629a42de8adb01062b5c5eb8aa319b223cc4b687f505d62bb43378721210d15a60f785690b8216bc56b82db8fea0b6a2b4cad71ade169c56e87f3010603d40f7856915b535be5348ad915ae46344b681ef15b62f5c55180d705d62bb484387211ade23dc40e8fbf17ae2a8c0f78adb025e46243674d6f83de2b6c29385671ade10943668ae2a31b07bc56d8bd71546035c29388f31116159c6b7842515c604bc3689189a31a2af20f7c1ef15ad23362d98bc283df233404181ef184a462451e90bd230f16dc224849d094211bc8c54c258b663092466d1870fea04bc3d68c3f0b6623320f7cae3231e2ba445c81eea31f2b8c3848a86a31346247748ad6a3132b5c73a87f52179461e8c3835315ad461e543808318da0c5c56c871515d145ee1a48323178a07245c65163869209141918bc521e7072409149399c6e1c7a293c9390a4e317e3fb8ad68a4f149c56d8c5f1271233604185bb15ce39cc466860a927345f457085eb12712336229822f11993f363dc8f5698d70824113456997ee2a8c53480d70af22af44c4810315460cc456c8083150e15a45ccc04921e61d6a293d17d0bde24e227bc64d18d5116e66d8b99203d020e0418fcd15c9020e041918700ce2b7c56d89a1145e27ac57482eb22f62bb42f7845b025601a43968a15016a25e222dc45b025e2b5a22dc08308b635ec56b445b957a461c56d8a6900ce2b7c1758aed0bde020c8bd8add091a4622041cad715b2461c56d806715be15242938ae522c62ba4175812f15da2af42f78083186a24f456e8f9b08b6161447d8bfd1a0a109427b40838a4e458c574812f230e019c56f8adb0fea2b840418a6917ae1ebc5518989065a01041088ef315cd46361088e62a2c7458c572518b98d232ba8c3cae5150e461c37e8ae8a3132a8c5eb8ad6a30f2b945438ad70fea1c0c11f8ad8a30b16ec680500d884e15ca49cd00d15bd149e571852715c9202e49c8e6281070d5c5ea8ae515d2461456d806715be179c1ab87550c76202c3ed8ad912f625e46ea88f31896240c3f5808315d946161ab8c6d2179460e0f6834b081146065f58da8a2ff11e42c9517d95ce1ee45764c0f837a303a4ebc5ab147a30e469a84710f6e1a344eb4083934215242f385610f9a06242af87c909a228bc1418cdd19a2215c2eb840f010513de5e98ae6810715242ec85d709ee059404184a6a2f718ec5708d290c8e2b728bcc60301aa348a8bbc245008530c63d48957189618046188a58a2eb24d43e451738c8a06ac33b4bcf8c8a2f3a05acbfd016a21928b8c4551d5d45be21f90f69e7f11c42d28f3e9d93391c764516d97de23f2892c225088e416a79ecf3d0c3a03b47b387491c0243740714ebf8b6a15c47b380e291ab156489247b5860e1ed2218c6f10861147e2bc88d482ef008c28f4175860e05d2074c2d71d7d023e074808e82df05bc047416982d2023a0b9c173011d047608e808e81bf037c04740e381c6023a070c0e1011d0316062808e804300840bb401f803e05da090c01f0241048e00f8122824b007c0924129803e04a28b5c4b915e93ece23685ad0b313036076861f181926ae5958a7117c2035c555471b93561c6a4b5cfb3165119b64b5866ca18f1f047ed504b96862cfc37d8b0881cb431c0724877955a021456f40e58e6e039439888770f823daa43bc0e50e6221dc55b8ab30dfa2a0a43bc8770f7e1cc4390904b00d245ac8b8916d14fa45bc5a15171967e45bc53c516d8f7e1cdc3988721010a45b42a48c04a2db1d54034916d069a29ac57a916f81ae) (ReplayFast.packedGroup 6 0x18444bc88fc830f00145b489e9217227a40028b690e421e4c28b82c501060ccc0c3800516d21ebc3c5c35715f91b8e2dd87ac830f27a40028b69030e1b8c53d477d86b21eba371cb4d0efa00145b480bd159e347c49088f3101e0ed44178c82866700145b482c5010627a405e8acf119a03d459187c3156a2d041678549066629ec19880d710ca23bc47b88e1103a34c435e8b56866700145b48d6113d10b164f4800516d202f456783c106662d341628d6114f50b160028b6913d203d455a8387119a2c8c05e8acf058a306c599433393d200145b4899f030f222455a400595fa00145a687c706661d4c05e8acf128625540c38beb16822e1c83940058f8e02f456780050666250c0f289e90ff21d4c0d285690e42255c4aa8bfd18962fac5c387db0fba2b9c31a83c70dc61a8c3ce85e505921f346008fa516462d0443286490312317a371c1e50ff21e2c29e8dc2866727a43908333169a1fe43c9853f09eb2d5c3858b1086670ccc5a0866b0dc61ea44aa8beb0f8613d2199c7c7017a2b3c4a181878c7617ac4aa895f18f22fac4918d711e1a061a002c0bd13d21c846a188d110a62b9c199801913462ccc0028e47156a2c4429a85f31aa21e5c1ff894710b1268e199801918ae27a2199c9e91a861c844688b4d0f8e0ccc5a082c70f2e145c68f892118f2250e29987a890a702f4567872113d223445a68333168218ec43986e38f8e14ca199c333217913d605e8acf15ce0b5c1e08b4d0dae1ea44aa8b890cba1b8a199c0bd0e4227a446887c315ce0ccc5998d43100d0cce3e38acf1f5e14cc4394005959e0ccc5a685691f5e381400287a912aa257c63c8beb171213c48c089231ae223e447f84f518be13f45ab8e1f0e563e3a0c3c5691bde061a371cc750fbe15a44f487730c8a317c0288a0f128115a63948b5687e317bc29543b78efa020a0e2c6590cb60062084ccfb21860474084418791f2317a05ec9e9017a04bc57e40bd817a391c5b441098dd2091c4a140bd93d22c446318b11038a27a405e846b11ba061c8c68109015e020c1ec90450649042670181091479061e3e3846b0dca1d4c46e83f1166614cc5b4818714f638145a687c713d211ac1f88b330a6614fc2df84971ea610945918a5915fa17947e741878f8e27a423586e516d20fc45998753038a14cc09587a9147a255c4aa8bfd17d633d43ee8b4d077e06b40c384251646308457e8c29156902f64f48b11017a0edc6a18f1500310ede1db8a3d14f61b8c55a88530ad22da43e38533153235744ab8c7316ae25dc573456993d2380c2b4899f1699214e0e283f116661f1c29983d9064a1f0c3728b410ea6211c8228b68908f1ea45f988fc8dc73eec3e389e9231a2da40e28533064a0efc3d4895517d6308a1dbc1c5076e1b8c19243b79e862bf205ecb11076e02f4371c34b15f902f64f48453017a04245b481c515320c947a185518e1a2be2084c7f3069e375205ec1c507e22ccc3e38533153201a45a6812b060e2da43d4895712aa31e46398beb09e23ebc6508b951ae2161c2c083bf007602f442981b5021215441928847068e20fc4028ab501ba268a1dbc45316222a6453d83b70dc62da44f0c70d16ad1b8e1f88b33169a27a48c68ab50dc622e457e46e3933e020c59187c30a8e45945a088ef09e20ee21dbca3d13d21c8429f83b70dc62da464285bd0fe6233400c84a103823b2c22846e38c6a114c0e283f116661f1c29987a912aa2fac27887df0b020efc2a7832b1682091c32b8018876f27a429f8a3d0e420edc5b486e30f261fe457e46e3838a1f1c29987530dc60cac1df8bf4876f14fc2de87f3119a0eda0e2c1c515f90ede2508cb70d3907160e2846b08de114c07c83f116661f1c29989e90e420edc5b489e111a214fc3fc81e503961e4c351879d0ea60b247d28cff808a2d024f0c0f916663ebc6d543b79e861fd41a68f6d22ee0c8a0e2c3f10f8e14cc0e28113147a1b943758753063e03e459989e913c2380c0c381ad16d22c8c1db842514b201142f28ff9168127864f48faf19fe01143d48b4116d231b48c441c5838a27a21f8c9e908e233e41f8811f1f990fc63e3872113d20fc42388b93147a29ec299836d0b36165c59186350b4a16ac5a68b690bf21ea44ab895f15fa2ff44918c290ce62ad428b80d720d50fc62388cf913c2350c374824706360c840468d33128617cc29a87fd07e21e5a8c6c349062d34ae6958bf08cc71f1c4f48acf1666040c2998bd7156a025c8c680230cc611ec11786e5198a1d4c44b897b19e9463604a8acf020609243e186e716821d4c022518980ce33dc8bfc7c322eb02bc041510185923002468c7f91a8623447b65087869a32927e6cd43218604727cdc7f90cb2196c7b6cd4300320b1c3ca4c4d989a1ea26d2c47708f23692723c70b16ad317e5ab872b138914ce7a4832d18be2bf454c8f6d1f362da419b8acf1f9a36746a18533185235e4191801904d709141358fc48a673d247e68c5f15323e6c5b48337159e2bf47b68d9d1a861c8472391010be6421a1f3cd9107ce14ca880cafd15323e6c5b48337159e3db47e68e471e92317c6ce8d430e420fc488090bd9532421e38b8b109f9b3e6c6b38b689f7f16fc4a44c598c9e31627cdcf6d15fa317c1968f490e5a0c5c6434f6d95322bf41968f49156a0cf45ea8b689e87)))) (q (q (ReplayFast.packedGroup 6 0x320e8888fb0982b0e1c14e47e390d61f8c4324bcf8f66046c6bb835896fb16846bb48d783ca370a3c5c7c101051b163fb80ae893b026404a8668890b3ba457e43ed847e0fb477487fe87db28f424e41f18fd60d4c1d48403081606fc1f681f0809b0d34026902f08d63d0c6bc8323064a45dc00c44838ffe1eb221cc4f111a500165b3800508722c8c3c58efc8873120c59984390f661e2c0024483800a16bc60a8afc88731564002848516d6170c2e08b11169a42842928707095235bc5ab4005800a2d3421c86e115f910e621c8b23090a2dac24185ef11ae2d02241cafd000a2d343fb87ad000a2d343fb8a7b156a10e45918f810ea6169c5998f2b19b61b944778bf708a613c46708ace887300145a683b7984a2bf211dc54f166500162428b6b0cd610e455a8005123e312c3ba87c91a160ccc50c40059f021d4c2428b6b14f608ec5918439156a19ac8508b7d1666430c06b8a9906760edc0028cdf0906333c37343b797c21b141db423b953228f411d870916ad08ee54c866b1f02461c11d443994f610e457e83530f6619ac2428b6b0b5616dc5998b2321422df4490891f11e6312c7f48cbf193d2df631f84a90cee1ddc6f4896d193d12162428afc8d23114c6f344858f762d047c087530fd622940488bf7065a0d5c55a8acf153229ec1678b7d164612145998c350f6e2d34348804116ae084424144858a92191c2424b7d8fd62fdc45283570f762d0489b8c3f1c5e2ccc2a784858f7a12124a9c5e7206924e60718152821f043c15783d51f05235e3e18f56911f16cc2ed44ed81061f3457e83811f623e7a244c5ab16ce10e654c823b8e2a2c42007c00f127107d638a8a90801f08ec64285a10b4e16bc2d5800f087207d453e8a6f1a5e248448f88f3189629ec43287cd01960e0412087c11cd910e62d085ab0b5e169c642823b001e2df421c8b250c7613b4479886514b2032c120838110d625c449184890ce513b6490896d12f6254a21cc5a10b5616bc2d38c850476003c5be85250c76347c490891f11e6312c48187cd0f92006c141872508721c543f64439870200bc2ec85d702fe103c2768a3b087113b61da88650196090438a8a82801f2c4c545888f160a29b400784ed1242247c4798c4b076a21943e68aa70fc7032c64144ed89da23cc1da8865154e032c120838110d6259c45d870911ad13b6483896d0036235a007cb7d13e62c4c73589a9146e223c5828a6d0abe23bc5fe88f317d622ec48f896d1ae204c42eb8673179e1f343e480b109da1ddc1418cdd0fc6215c6688e93094e003c0b24b7d96fa32de592871515192df62a4855f11de2ff44798beb123e25b476a89538f9a1f241418bcf0c7634bc50989c912a524e62d58a9116861c5458448d78c76175c68f8d2f21f2103c27688d68bc3149468f423b8b4e2d345be85a7169a2a4c2d78a750b422c7411d8aaf175a1f0419d8251010508ee2d085a7163a15245a7823b169a15e43918cbd0e4a1c9c3908a031372291c64287c70b5e16ac1a48a050f82020c65b89391696265c2f0811d044a1b345f7844106161f7403981791d2524e63e0834913021b3489982251ef6382413b8b7b02c2047c49c4cb786922d3c3a987551696430c3729133023a11e4838423b8b4e168464285af0b562bdc65b8b7d0f9225b44798b1d0a922f842af823b01962eb4212824119f71b341d38454996f169c5a64c858b42169c6428f7c99533d0c6bc8018990b169c2d087bf1255320e1c0824085830e346c682c0855f0ea415782fc821b0c04112810d05fd24ce06e800d1265127622485b709421274282918a944b25ec57981d7108a2bd2313c2b7144a1e5a2b6cec30da21b3410487810dcd0ebe31283af0c4a08941818625044a189c3a4856d0da5242e03887471215317e3e08c0898471d742d68471100e04542c985131c9d308608188d294b32d0c8a583b5156d27a61ac87b2934732a44d98fc8933f0afc4cf87f71285267e76d89438bf6214e80c8082908317d441446c7857a3ea2331cacf0f722b52324d0d114ca0cd455042438ef6192404c80950486432446e841d1d851926759877a8c6f29cc06b8b1a8c232a8c2b4c7c11569159608b8d210eba27c2299c5a70db114468008083219602143848a82886f17bc05a415781c23f140ab436b8cb62102162c5110ee106a61a38436830b0b145ab86f7153102ee31b85eb12ae25544af8c4b09e2248c3e682831206153c2c181850cee029448285d9035202ec66e836b1ce1145e2fa8df2858b00145af41879802395a05ecd8f16ad00164f4800516d20b1457e87f5017a29ec49e86e3231102f63e380bd159e00145b489e915fa2f5c55a82cf0a2e25ec44585331532061c5918d4f16ad061e4f4800516d223345a680bd030e350c5eb87f5117202bc61f86630105145e16280bd159e061c3a9800516d22e1c199c7c301050b1605e8acf13d2061c6a181a50ea600145b4856916822bf45eb87f5156a0b1453d833312da25ec3ed87dd11fa19241e38b3318be30fc2fe8b22866700145b489e90fea02f4567880f0666233461f8b4d105e2cca199c88b11e600145b489e917ae2ad405e8acf06620b3c5918b5701ae17bc2a48d310d8e1592162c7c7017a2b3c0028b6913d22d0457e8bd7156a0b3c3fa81870ea624f43718edb164644b45ab8b33224e) (q (ReplayFast.packedGroup 6 0x19c16f87f70fda214458f8f5b17ee30d412148518fda1e94639893d14de256419d8a8c8fdb1e940c1806718e621ec1c382d1065a0d5c1a68bbd05da256410880d714ee1b447ad89768f4b075c0c1cc4b0f8e060c8b58c128307312c3f687a518e60e1c3fb8183127a21ec196834d177a08444ac88510da23d644bbcbb5004643124acc38705a20bb45de82df12ee3b1c819487b8fee1eba428cc4b10d62c7a0c1cc73127a2c6c1c382d103051e966398c4b070e0b443d28b1b15ea1fb449e818394e6060c54847ed8f8e44b460947a58f4a31cc16f83630fda2bc458f8f99025e2b0c7738b1d127a29bc1988bbd1646084477947ed98960e1c43547a598960e1c3d28b2110d62cfa3d2c2d10d52241437b87ec80c328cc3d28a3b00c2296c639808510a22ef4108807900ee01d402a805100a6288c10c8a4b1de62712428c04b0fea009c5158e750662287a030cc7300aa014403b807900a601d40308fc3214a288a41dc7bf030901866258d0b0e4220ec6398061177920ee19e8a228f4b312c6098c730bf2291c3d28a5b1076035c50f85c11786021241dc38705a20bb4196883b21c6287a41dc33b14451e963d28a22894b1af425247a5989617bc68587a700ee01d402888a718e60e1c168833d009e0bb48348bfb01a2156c0b3890510ba2efc109441188223c823a7c2c70ff207b4125840900ca3922397c07100da18c231cc9bb10f63ae2319cce31989147628e86390ce5160e11883148b03167c42880590ae6277451e808f00e611a4667452b8fae256407887488a4f35e4804832489db0a4c0ce807289c300148124485978242aa232c7bf00090bd624280050f7e0bd410d89d7009a310c2328a24890b0bd410d89d7009a310c0eb845b12f611964078af31cde3fba22dcf6f0fb508061008a77159621c459742f5809a077c4db404d97a201320f8c6f10e463b3c3e4412383e20ea415782fd1f0602546f2404d83be0d4c69982f50f66170c02680671fa20e7422d812304ee32345bd445b9c5e33a45298d09101e25ec863404d86a61ecc2e18d3305ea077c048804d12f625e44798897101e312c22d87530ed6121449684651e163c5c7178ffb0e461f0c3e48083202618fc5498a75066a03a2232c7bf08c912167a18d6a88cb44b41ce897b101e24b423280cb1f620e041ca8d4b22cd1196896839d12f2312c4bd88f30ac244145948b1b00362c7a22dc3530f66170c69980910dca1b9c2298cc7209e1efc065839d1c5e44b42c08561163101361a987b30b860244699845b0ea61b9437384530922124c663804d209e1efc0658e2f225a1f043ef808321be0f042958ac488b732fc3ed42f5800a077c048835305ea3ba461d8a3d08b61f0c04184850c6a3c5c2328979170e3fec8b18d6b1eaa030c7a183e921d62f1423782fd104e1e9431985e2890b00143ed897916d611966258f492151116e0ef8f49000a38bc8968d5516d50bd60338e2f1e9244b45c88b5d16de1bc45b241df9736024c17a848503be0d4c699860908ca0e7422d8bd1225a38bc815897b12f2203c62584e1201e149c4cb8b8d01f23f7c2c184ed16711386717839d1b9640aa22dc09303be0d4c6998465073a18245cd82f5000a3d6c3d9845b225a38bc2ee87db08a612444bd8979215a203c62585810f922ce2232c1df01260d4c3048d3317360bd400280671eb61ecc22d85dd092242b47c9445b86a6260411284650d9a0134270874e83bf024c0ef82f5090a28f4049845b0e5e3d6c41d491791fa2cca41dc0051c5e36d43ed445b8126116c3fb82f5090a245a22dcb9b05ea12140498bf718722dac55a883b13f22b0c5338ac7158a2b342f7845a93f3001453d8b33020633fa41dd14b164a2d0c5688d9b1669077e3e181df01050bd604982f506a6182441d80e50d9e1b341128447087e3644641807290770d4c30487b3107617742358491190a1b3241dc3531302089437087b308ca1b34026849318d21dac372446586a61824223843f1b2201cc888824088c31f048ba42f581261e2c0efc0af0d8a3d62049c09315f905d641d8bba8127334457e8b9b188633c451e8d4f012615143df878b16062bc48968e2f073a2fbc50640939736310c6a78cf11fae1f0404982230d9e386c22a86db1f3a077c69882230d9e1efc39086d10046020c4fc8a4908c21c6431a86e7141a08bc4bd8979112e312c581817508c9024e5cd8c430f8214340418cf1147a16f46d58d4f13f21efc2ee845308d611c4237839d05ea37541818da7044a01cc0b480190eda0adc7af872115e62c0c8b5850d0f92024c4b34dd585f2444422a86ce9b4f3f5c06480f9024e025412486e70ea636c44bd88971d422afa17ac39d07020bd46d386d10d9e292439084550332118431a8dc922cd36ae29c8d8d888e1282621cc5b217e310a6a7c7c119e23f5c041850d15122afc57d8f091d5133c610d8cf09a63177437586e50e3242ea678c48519a31f044294b9b8f7a334248bc005169a31944bd89170fb5236e4bf892312f6203c4798d0518ba148c1d88b9b11b6390a5d1cba316393346668808319c3034c0574cd18f72024457e4ccf89be1262646ccc70185048e1a983d5191a2e340914c8d86a60c9c4cb8cc7041216dc67883e91919048e09190a2997f1efc7174cbd81de043260acc150105321639c84551b22) (ReplayFast.packedGroup 6 0x13c61540778c360ba203ac5b51e79004e1d785750896004c1814061809e304202ac5e509ce357c651405387562522028c07500ee014c03c805100aa018420a809f0e02296a050c3a91e3d027e03a807700a601e4028805500c2105404f86fd14ad027e519807500ee014c03c805100aa018420a81fd144e027c3818a36813f01d403b805300f2014402a8061082a027c050872d1af604bc50f90d1147e28ac08182370c6507f65eb8a32830315245cb413b86922602030c07900ee01d402a805100a601844e240a5a16a089a030ca3300c204ec52d86e1014904ee5198061013e0284389870d0e2e295c5258a370e62399431e86cd0d9e445c6c8807320b628fc21f82232222287c17f83411f460d144af8a2b1902040c09d40a58f72297c030888914ae291c3848715149628dc10d8a3d0a8a28fc7f08a3b0bf235bc052406180c207f45134061845601847798a4a81471f040b04061944e1ee452f860b045e028c43a80610301028e10c80a3013e096c19e833b0e1e28cc52d8a1f0e5a28da115c07900ee01d402a805100a6259413d8fc3045608b41048071052a1c2452b87611ebe1ba20c5c73103162f4a13dca2712ca09ec3668ec104fb1c64373427b8d96062c0fec7c1010a28ba0c5c7610f7e1c7c26c8b9f1ce506063e08a2e82cf047c71b413393fe23f44fd40c186a2092a05bc073180231ea040c74d0e823fda02ec61f1219013e06081831602084c060805d016e00b403088a718960e1c68587cd0502134c099804f20d207f47988c4b1a160e1c3e684d3016e0a0401680611052060c50b82d110da25640408904809f02dc0168c4b1a160e1c3e684d30502018402e80c1026620444518843030604ac63982d10782013c436834305da24142ad90928267060c1098b6d114e31cc1c387c705a20b7c1b181790bfe06041618b5106ee0cb43fc81ed077e3fca060cc7318960e1c16f87cd01820b0c13d80f6818304cc0254081816e312c6858281070e1f342698061005a20b4440881110ba229c168848b0182059c04081b113f104ce16f827b01ee09f202ec213030631cc1c382d105422db45098a7d00ba062c19f82570266312c68583870f9a134c05b8281005a084c03088a718e60b4419f8deb102220b443386c310ba22046ae8215091625540b38beb0da90a8602580b703060a8417882190bd22d6a178c183153a0a866398c4b070e1f3413d82a1058609f2150c2df01ed09f61688061016e00b462583870f9a342c269886d120a0a0441688810cd6229c63982ed0ab6219c0c585d50012122a13dc0b71896342c14083870f9a134c016821300c231cc852833d05861b0a0c5c0b71896342c14083870f9a134c016806112b2210206ec15102aa16fc4f840b798e60b441c382f10056084c0308c4b1a161f34269818b016e1acc3618c7305a20e1c1788c4b0f9a062c6858d7f0306229c13d8fcb06f206c405980dd0bde3c9c0b3885b114209f41e082a084fb31cc1c38d7f043b0b7c13e40dd98e60e1c6bf82df04fa31cc168838705e2229c6258d0b04f60de40598fcb0f9a062c6bf81830782087406e883f113e0a860278342843b060c6398387078635fa066c043003102de63982d1070e0bc462587cd031600ac6bf8183019a156c05b821d094a037210ecc4b070e1f3468584d300c2229c168883d1086215c408827b1f960de41e285d502cd033663982d1070e0bc462587cd0316342c269802b1afe060c0308905043a0cfc0668a1716b6155c842421d85a231cc1c382f11afe060c16f821d16b609f619e80f6843b312c1c387cd0316342c269802b00c2229c168827f04fa2044416885d10862204499848b0bde1e92109c18300c2229c6398c4b070e0b4468587cd0c2e134c1098559043a17d41508d7f05e200ac408882d1086220449984a5867e0f0e19d8a9c854308744538c4b070e1dcc30b87cd1a16134c03085f5005a20b444082a10baa21bc168890500ba129210ec2130ab2312c1c387cd1a16134c30b806118e60b7c10e83c3005a21e419e80af058619ac4334879843a0f0c6258d0b0e460e1c3e68617114e21f210ec1831155084e6258061030628944e68773164e25bc43c88570bfa27b41c387cd1a16229c63982d100ba087410982f0944b27b462587731a161c8c30b83870f9a229c1e1805d10fb08740c08a4f054207f4425887c843b00b46258d0b0e460e1c3e684d30c2e018445382d1102220b4436885d10de2204482821d054203040fe8ff08f4b312c2fe83870f9a342c45382d10ab60344482816703621e921e1cc4b070e1f3468584d30c2e01844538c7305a235fc178833f0056062c408882d10ba210c44089330427156c06889050f4a0f0c1e2821322191e968348bfb0f4a084a4f6cc4b070e060c3b987cd1a16134c30b8061114e31cc16885d110d617d46a489ad13ee204441688291086220402e89591afe0bc419f893292b3312c1c387cd0bea342c2698061114e0b444ac89ec93f33e5c83442a1870e0b441bb8a4f05423e5a4f6c86d1209275e3548b2e92ef1e4c3ca86e70dca14dc29f9047196609224acc5d50aaa07f4527486d850221b4252487ba12e454a0c1c085009623340c1485185be1924542833114c51fb657a812f158d1e9604081668b1727b45a141838306312c3d283870f8e162a3d2c7a50306))) (q (q (ReplayFast.packedGroup 6 0x16fc01e403b80760cdc184c70d0e262b2c01c8ad084a714e4307869e829b03bc65883a51bad04ce2df81ed0ff2252452a840500a63e140e6866880a714fc52a874f038900f60f683510fe2014c157403b9cee094c0a6803d150a004422d83cb11f625e401d8309152100ee5468a950e0a2a6c099803a86130d442328a8f11a60c2445f446588e231bc375403b952a1c1454d845b00761f244b380db00062a344ca8a8f1412316408286350c7e41ec549403b952a2a340c286c10d6a00ec3e18a09150e0b5c86943cb88b62a545468a850256312c1e584650e0a1f2454d81850c7a1f0c5049095150d119654687a70bca17e454981ed0b7e25242148a9a88b72a543798a96883f312c41d87c8879701440018a8d132a2a44382843684a700f41a882ff01c205341298a9708d61772129c6f31529053601e835105fa0bfc111822501c2416c7328a9b0df22a5c665912b029a435a01ec03d047b36441d38c5508aa2a6201ecd91007a2a62099c5e50bf22a4c01fc1ed1f7d00f654a87051ace2a6c3b0853b0e660fe201dca950e0a359c31e8a9a802316e40778cb11b22001e22285728007000c50b8011000e14244f340078022000c50b800713b60d044ef40078266001c01e8ed7143627bc01d803f122616e40778f95035227ec1c082931b2224dc22289ff0aee153c30d85851406312447d41338022000c1298a16802300f4008823d0265004620f8a03079600444aa441f807a001c2d88bc7026704cc4ef44159df61a921e5c0031f59033e32c80ce802313c400843c381ce05a40d1403d807a27ca129c4d313c500f601e89de847b001c73c89fa8267281c001870d142d00f60018717142d001e4ef8003142e1c5c386871313e6281c509803d183a000c50b871314261c5c4f989f7000e282c27888850c7a283a03fc2c9124901f66ce807b9a8637b201ec003142e0d0419e89db13c627bc01cce650013374c82d40038072280c00484f1000600444fd4039807230944f7403980060024278888513ed002600489f3007200ec42689ef007a2f442de8c25127a277c4f186d913ee276c8688252807b280c4f7800913e600f44f18353187631b403e89f6807b000c4fd8a030c7e27bc01f803d13ee3b4c480889b00f622945fc832d11fd01ee02889f711de000c4fd854717ce18fc48e896700f6260c01f8a1b0bf222b4649916509521f3433b84c922b901f600189fb0c7e00fc769880f12f627bc48e87f50fd6284c50d85f9192633d43bb84a8807b000c4fd8a030c7e00244f9803d007e08fc45c85b71d561fac11e89db1bc2279a008c03b007e0f0a004c00900a2000c4fd8011000e282c50988cd14060bac50d807f00fa00ec4c1803f0c7e161c4e988fb101e312c490897b1d7a105467a89db0266281c4448d7113c609fc412413380a2312c1758a1b000627ec0038a0b00fa00f403d8983007e046c4f181831bc2020c1e587cd0f8617ac4ff4011826600444ed89ef06ae2f5449e8a13140614944fb800313f6229450d85f90cdd004624080030256004419687b30f5e107c2e34011890227bc09589f7000627ec00889e306a61b84199c5c70f6500462a380390076035c09c884d09e23cea001c011187227cc0018133940e1c3c4ef40118022277c0018709140d002e77487b68007000c2a2800b14360bac50989df026630e44c2413388b6002e19989ff13ce000c1968007141604cc4f182cf11fe226449184a50f5a002c50989ef0fee0d5c66f8a030bc227ca099c13300050cce4f38003000e282c01e803b06660d4c23287c30f690cce3dd8a1b00060cb44f188ff112a060c199446582361192252c003065a00f401c803b0b4216bc3d589f713b61d6c06b89e3187627ba001c0071416000c4f1811b094a27fc3d9855b8f7e1222001cc3d094a27fc3e189eb0f66169c501800313b627dc06b82d113be1eec19d8a1b0bf23052252c7b30b4e280c00189db187a27dc69989f3007200ec2c488f710aa12942ad89e2894b001c2528a0a8b13001c50583b513c6129608d8a1300131c544ef4007800e27ec00484a5187227cc38189de8ab7277c06b90648a8b0d344f74509866e277a252c4a5001113662cf88b689a70cf44ef44a593be27bc3fa86fd1425116e50d87eb13dd107e3fb89ee82670d4c4f740119426002e3fa89ee800f001c004ca170e02277a003c03f08b627fc2a7803b0c8e1624407897b11f6240c625807f0016002400389830266280c6ab8a1305d6286c2f585d70bb2107c6e687cd0e561ca40bf8010883f116c4ff854f007600fc3238589101e25ec0998a031aae284c1758a1b11f6240c6258983091504ce01f845b13fe153c01d86470b12203c4bd85790266116c50786d70ea61d5450980e5140e1bdc4ef40e58fe603945e98ef30f82107a245c0510bd637343e685d70bb20a0c263817f0d85116e3df8a0e882b16ec68089ee878718fc2c3436988e2201c24b85091dfd0c362ec83690fbd041602884f11e0204145f5915f0fbe23e41868f5c86f32dc459c8b2905862e521bbc17101910d0e56d8aed10d62b7a19fd145155d0bc65a182eb16890b0e60f8b3885432e1c7fd87da852b1c1c560427b9f6e2f7c4b5425ba1221f22116c45b0f8636c2115c6d1083a2ed20fec01b161901460288a22802b1d4c6448014813f1cf4487907680f3) (ReplayFast.packedGroup 6 0x20ca166c051000620c2130c00300a20982155c00300a220aa13ac0511059018e028806284c70144414423d80a22e3a10fc05119b9080e3a28af6828f1d4c4ec414186a602ba09fc74d1d5d04ce86c8ecd152904c62df90f482170c9c87983228173245458040a79802115a045c54f0c8e450a01dcfe315d500964c78fde800f00ec0038f3f0049014e0f685ad00a6252201dc007004a00ec6c881ed0b5a0d446b38609021610fc79b814c8077009400381ed06a214e46b384470b5a359c304849708d2042a012c08b1b2200ec00380a7004a02e473280a7000e16b401d80250116364405c844706d208f4389870116c102e61c080b91d0a36146b1881506e502e606d8d6681170d4417e80b900e2001c2d68351026208a4223803d08d2108c26b849901160bfa098c007004a088c10481311ace16b423885970dde045433241318446001c2d6859308e2359a05cc0b9000e16b42cb8131000e00942d681150cca389c0a08c9c826302e409980068173001c01280a70b5a0d443d3847108d211b405c813103ce01cc2ca813f213a087c182413186a204c205cc3510cca16440f081cd02aa101420080eb0d7e1fea012c351004a02e46c880070b5a051c2c984a501b605346e98d66829b364c0394147800e16b41a881468173009400385ad06a202e42528593028f11c423481319ace1824085c0e1213a055205cc00701b639946b3408b8282165a043c0510006229c16b8b8714020f04750865d036e13fc72c8087017222040454025800e0d44012813108e211a408583511f0e0784003846d00320b1c23881e706a214ec17f83fb0f3a1d346b341318b5a04c429d849f0286165a098c3511b220bfc2d6813f0b2d00960f0800706a200942528130826716b42c941318b5a1654180859318a24274111847116e500962d68351028e04fc3ae86b1004a11a4085c0e10c12359a053c7bb0752001c2d6891306a2029c3f7862b05fe416c3a1853b0fae138c08588cf1c92224c0e6845c821716b40f08147027e12642ca846d0cc9029e05380070b5a0d445d98147027e042c7138fb28217029c1a88bb3027e078400385ad0cca1652053c007075216b41a887bd05fe0bf4053810b012a11746f281cd0801042e2d6866518a2164c07084710446359a053c0991f0a24ea01ec0e105fd00461558a44800f001c0088937074a32c2008c007007a0c2401d83510256120400887bf21421ea44af892312aa255c6258c79014e042c16b813107020e543e68aec82631ea44ab8bfd21ce042e00180510f5225545c48beb12ae312c5fe81b70cba042c5968b531372457c61887cd0f9213ec76f410b80a2000c3d4895517d62e2432e81b712be248c4ab8f0d106220cc5c088bd109204c44d88a8f1672346c099854d0a96042c2c1413397fa157c328841109a210d2098c05100061ea44aa8beb171219740db895f12463c3441888bd12ae2ff43bc84a90a8e3174682863f0826132c0828434814f2fac58c8b1d1652460431f806a80231eec003c03d061200ec00380110ee638bc09580a70fde1ea4439895512be2fac49187df077e1ef44678adf15b611fc57040a780060e74717912d0f52255c4aa895f18f2240c5f589230fbe23e41e480a7168e2ce45948b5302622edc6be8c1702fa13aa053c051000601ac58e8b3b137210da035c00311f235c40354007807a0c2401d8007074a32c41a880a702660a3442c4007807a38bc184803b000e0e743d480a70266255c1ca82cd12060f3c155837f0f7a057489687c10bb22d02099ce2f06a21ea44ab895518962fac09987bd014f1ea4717800300a2257c491895517d621cc3ef87db11f23dd45748adf15ba2b6c1e4875704c2148c46f80a682671e9c3fd88730fbe0efc2018381072a0d0a003c5b901de001c82d403d861200ec0f685bf040600f413a80710a7204cc3fc837519de18d424e82cd029a0d443d4895504c62fac1ca8c4108010dd609987f9007a09d429c84bf040616fc0f6830900760d4416f87a70bca186c27187a912ae098c5fe8c4b06c6125c22983790f9a1f241bd837505cd0dee547871316690dd60288c5d079504ce01e82750a7201c410185bf03da0c2401d8351229a186c09990c10f520e541314133807a09d429c914d09ce080c1a8837502661f1473283f90ec2359a1bac35108b600f413a853903da16fc352914d09ce0e5420283d100320b0e289879284eb16fc6c88cb1040607b4184803b04ea2524397905a84eb0d443d489571896098c4c6827516322cac59a8b3917fe2cba13ac7a912aa255c5fe839d179a36140018c5d17d636a4278864711a6041407c8b5d202a0552131c95517d6255c6258bfd1c5a094c07c81550196098c7e388bf1635098e5c48beb18ba457c1318adf10ca2bb2131c00300a236a416b8a010cba191c161883112de2d0a129c4f117123a844698ade840716fc0f684c904a641ec335830900761ea44aa8beb17121f0c1018da9134e06da101c7a912aa255c232805100062e245f588a70ba20d4416b8ea10cba0f0452880f918ea20dc0aa882b010e15f4075885d11022384039820304ea098c1ba837b02fe06ba264c3510caa195c00c845b094b18d4184803b0f5225545f58a010f861196543871315d10b9e1738a8c88b716fc0f6853f0e9e25221e5c6bb1ab10c261848a84807b)) (q (ReplayFast.packedGroup 6 0x1f0c17a851085bb23ec4078bfd12f634142b0842b05b914a64bc890312f623cc2f8856102fa1762246cb170112410216dc08916ba2a7c3878b17023622e4581405b80b60b34294409d813a35cc3438d348237046c54f427b9a563a8208dcb6f1ed202265818a9f02362d9404485528237046c59c8089162e16bc56a8a9f05b63094370893d16522aec3bd864915020b3c13d42db953e16bc56a8eef0326046c59c808916a612345eb82db230a2aec3bd8649150208bc3374777924224744078beb0eb7379c6e888fc8b5f04bc246427b845e040c781411b8112123460d8b53153e1d6c08d8c57157616bc540833b160604bc6bb87f515aa3a2c2d08c7d059e2ed45948211128e01043738b470ea61f0c13d45af891a16bc6808b028eb7022458b8a9f0e062d92246cb6f01122c5c38a8a9e811302242d58589160502263bb911d01121ddc08d8abb1fc23e84594875b15aa2ce478b8b030e5a2a048b387d109191dde7f081de8eb72c0c1a6812f18da077a044cb39011201a45408b03069a04bc7ad8c6d1dd62d4c78b806716521f6c3ad897b12fe37a44918c16811302247748b028e371d34657408995aa2ce4540810316063d6c5a98f170b1216dc0338b2901121d6c246880f157625ec5eb871a8b133d6c6bb85888eb717945c1912c8a6b0acc88544a3894610121c2c73f0709146e0398d91033e0bfa239c51b0c7e32fc59941f588e636fa0eac46f0a6a127a0c9c1f503262cec5ed81d51685148e3dc8b46896f3d0429b853d11ae00620eaca9103ea2cf4387911d1611064e3358803010602bc0fa8b3d03262d0c4448b3f0dee2a420c9c1f517b5043e3ab8308808f2d043dc81f5008e2f6c5a1404783aa2cac3358e2f0ab20e745a3912d021e2b1c0fa8b3d03262ab42468af514e6011c3968d951159064e2ac810f152207d459e81930a45075657a81f5167a12dc5a186f10e0e075225bc1f51af612da217c7c103090756584800b167d043e0ea810f15ea0d345ea842e8a471bdc59f442f8efe2d1a087c1d5085e0afc335810f15e910be175875a83ab0c1c3358b2b1c5e07545848e3f03ea2cf421785590cd626d45a3912d1a26148c8218b3f19ee2ab20eac1d5069a2bd20eac0690ab21ebc0ea80f903ea2bd4178c7f5194a013428841d594e62cac3358e2f0ab20e740fa8b3d136a3ca447d880f17fa312c490897b1c66075471f8b47225a327c8b28375094a1f320fac80305e22bd43bc83530eee34cc58487f503ea2d0a3bfc00f0f651dde1788af50eee1fd402682f115ea1fdc7178b2b0fd61ddc8968b1b16761fd45a18b47161235bc697477985e22bd43fa88768eef0bc457a87eb0fea1fdc1f68b3b1d561ddc3d585a11656412c3bc8609168245c43e083a701e2020c1208ac717ba17741e0845313a51de61788af50fea1d723bbc2f115ea1fd43d983530eb9024e3f98fe101251d76401887685e32bd43d3875d16860bc45eb87ed155a1de47ac87768ef31e9c3bc475d8eba2cfc37e8a908ef31dfc3bc8b3e8eff2c243818a908eef08fc6478c39163644b43bb8a728ef32d143aec7af18762fdc19683570eba02bc40180828eef2cac717848c8ebb2ab456382cf14e62a447ad8c25186a2c2431b8bdd17311d6e3de88768e9f44bc3674745866a2e92399c06f0896242c397c9b30ae91c7648791468ddf201c6b9836d0ece362a087c2eb06921fac08746c38782020a360c11d132d1afe89c84268a8316ec1aa8cbc894f150425346bb8cca205a358c08f0ae11a3e04c8095219119ee61f8c3d0fd60d62337c10311e220ba325c9110fae1894164888c8a832364184425d9ee2232c12e85408c832c1c3818b308c672c2c5498715169d18ae18f80c88bff01b4887828d1219043607783470b4604322fad1351e4517a603285748bab315c6a189bf0031167e07681a287f713943658f2287cb06341fd437d830a1f2215ac19701da0d7486042739c6a2a748598ad2802711e423b8013011e1754107c2230da1004e23c847700262ec45208f8a802711e41118dcf056a0c0c00983e5012a07240e683dd06fa3d342ca859f0b4609cc107824506bd09ce03682730e3a1b3a2eac08f0ad60ad40e481cd0b290ad600c808d056a083a2cfc073044a0c0c14b8eae8b2342742ca42178446085a035c92100d516261f681de8b0b2aac2a78aac8b073764590457d93ae2cc22bbc70916a913fe483896d12f617642eb8a0109fd00c61a9803105e9155e166821e8aab2a3c5268a8314c62a2c6568d172111154e3818b16820b2a5c3788a948007000c082405180a21b0a2a6c0511ca9152e00188da886f000c02884368a8b000c028883680af000c0288056808f000c023452380a2190205ac00300a202d228cc00312b5074e00181d28a13000c028889c85bb000c02882dc88c7000c02884628a03000c028850089ff014489f44fb8006014440044eb80a225ba14fc051053d138e001855285b3000c16c44d780a21dfa269c0510006204a265c05100062502264c0030aad12a602880030c9510c60288430894b01446ac449d800601444d7447f8006155222ec0030a3106ce02881b288b7000c028867a8827000c76e441180a2000c74943fb80a2219a1e5c00309d50de60018e2286eb000c34743698006014472c434380062012184c00300a22e02182c00300a2) (ReplayFast.packedGroup 6 0x20c2fc87c1017a2c4200dc1830376064c31d854901a201042fc86d700361dcc0c0896d12ce23cc5f5821b1582363c56541818fea1f241be87210ec2182c3c982ad14720924106871e8037060436b863b0a9217e40fe87db11f2080400d895315a223bc10dcdef0939006e2fc87cd0f920a0c3ab801b01622b2c5588def1bea3f0a100c63b0bf225b44b888f31246254c6978cb8830318ec2ac85f905be0d4c67b81d903fa1f7c100818112e2248c6978ac10f821b0a0c0c01b0301080631d85490bf2254c4e48ad111e613fa0c0c5f90f8e1f343e48283161a26f456581810a3107f62fc897b12f225fc4798c4b1246254c69781fc83b300146a9837c837701042ac80670f86020c77681bb22fe33dc3df800520da2e1c14a41bb830617e420f897881a301045778af90e0e060c2ac804101a2011c3e1808300ce2bfc0bdccf7015d034606885f90a9218ec57c8aef1b1e23bc5fe88f31176247c4b685d90cee1f243e681a7050623e44d2845c81a317e44bc8c4b02f603440c9417b8ab21f3403387c31f1233dc85540d18bf225e462587cd0f920a0c4bf8923120625ec47985490c76175c2ec84c702fe02fc6c78aee817f2c344de8d2f00a101060c1855901a2019c0c9863b03b206ec1008041141a2bcc57d89a508622be2020c2010376060c06880410ee6156403381930c76152424085f90106086c4b6896712e22fac45d89230fb61f7c47c8af90bae176457d84f903621aa418488e318a602fc0b2805f02f6016c33c421b8376060c2fc8104840306ec2ac80d100ce07640c180410ee6064c2fc8bd70e5a02bc041821b020a18ec47c85590a9225b44b888f3101e248c67390af1796080478686a91bde0b64182421b8c7615242fc897b12f214a4479880f18962f2c2b082010f9221ac2bd8238837707640c180d100821dcc2ac8067032618ec2a487c70c5217e40dd858917ae1fd40578bd5043625ec4bc852911e6312c75b8bcb0ac21f2443584d10473129411bc0d7086d086e31d85490bf21f6c3a98a2905920ff41f98e6500e6086c3908dcd17c2259c06588bb1a7e068a10dc9fd0f2506ee0ec818301a2156403381930c76086c5ec85590375086e2ac8067032618ec2fc821b047107660c180d10ab2019c0c9863b0f8e17e42d581d90b1208dc15f82398bf6446211bc1d90f8e16ac2c48abf0f8e16ac0ec8589030603442ac8067032618ec2fd8083142a143457d82d712f629ac54488970e8907660c180d1008207646bd8af883b3060c06885ab008207646bb8afa83b3060c06882370b5601040ec8d7521610766354818301a201042ac8067032635ec0ec8aa4846f010439690db15f506be62581058f820df2020c55900ce064c31d87c70bf21e9c0ef82f514a628b4167804102563604082832f0aee1bc43aa82371aaa26f46a587db1a5a1c9c392838f12fe0f1c1e4854d06f2309a020ca53059e18ec2a485f91fa2214406b8cd91d3e00a40208be1053a23bc5fe86bd05020e3c5f5891f035e2d62068c7c701a208e46bd8552847308e43e385590546123417a8460854708e406881830ab217e467b872d015e020c3e182a31ce60df4632896c8547114c2178c93135508e606881830f8e15642fc81df0b1233dc6bd8473015e020c3e1839d17de1f6c3a986e50dce124476040d1830615642fc80d103be33dc151847315e644642a382390f862fbc47d81930fb637441dc42a3987211c440385dd0dd61e0485d40d184da1b5c24081830f8e15642fc847306e2121417a87c315e62be457f8193073a006c391896d1ee62a946498be1054600ac068836486e31b5c2ac85f90f4e33dc5798af92232151c3e1819305ba0ee4457845306e239cc0c2837d1ee62a945f0896d01a20a8c1b2448d8ab21f1c27041d98a9217e4535901d157d074e3288978835f23e40e941838ab206bc0c181df03062d3c5a487091525060e0d781831af62bda0c1c1af03061cb457b418383061564033892b08e62bdc33887f517ae2fdc246418395ee15640c181930ce211cc59681af0e5a2f5c5d6886511de13c40ec41838ab219c42398b2d035e1f0c67b8083155e060c47d8af703b31cb453a8d0903b106be57b81af06ae2f5431943938f7e064a0d7c63315ee06bc5eb8aae835f29d457b8b0b0c6616bc0c987c301060e1c0c1884f112a06bc0ecc12f159106be16f81930f86422c04180d7066234641c98ea1110e2fb46d98a93193605ec0d781d918a621822d7caf70c6629d406b88650b5e23dc097881d1592398c1088ef3169917c604280828b5f40a4585455b85060142246cba3159110461a687b30ab6003a1c5c38b08210b6e7228088854f0a9c545429f8f7a022211dc5a714e1046e04487bd01121f8404487bb03261ee411d80890236020c72282db091a1eec0c9829f0b5e17c45588a77165e2b2c19880e90206252a2f8c7bb03260bac3dc80050bb62ccc3238acf07821f944bd87bb0326191c14f880f0a3d176e61282428b5f022472287e917ed12363dc8b5706a6176c3f482eb055e1a540f5874922910b6e3dc8b110f7240e214fc7e90b821ec41ab82eb11221ef4429411b81a60226581811b05b616bc67b8abb091a2ca40448b5d13a21cb43fa8a8118722ce47d0911d16a63c5c54f829f025e2b5214fd143053d16be0448f188aa7002c3ff8c388857))))) (q (q (q (ReplayFast.packedGroup 6 0x17bc2a48063001e01a400e8047017a25b447982a70e1e29b466d8c190a663c1205ec1930bde02f41be40d1803a011c06840bd98261e2a034c00f00c63a043f9899f0b821b6400e80690a21018e00780630fee1adc05e801d008e325a05ec0bd0c92214454140bd816a064c2f78549008e0074007816512da259c479888b112e02f4068817b19b229da0bdc7a117d615243b981f30d520a9c0db8219093a2f0c7318647047502f62a488e3204607cc16780bc82cb003c05a819317761c8400e85ef06fa018c02387f7190e2f0c3b085a712ed034655880bd954e1c3c54140b5808e00743df903a80c7003c57e80630fe602d40078d6100c700740318afe816b20842d380b50725007602380bd001e169c5e1899f003a034405f89e881a3003c02380bd0b4e2f0c1c140bd803a03440c985ef0a92011c2ac800f048605945e185c102f6191c28f88fb101e312c481897b10d602f43e4417b8ab2011c00e82430c822a3a0b2c559008e00741218382803b003c4be801d154a003c60d897d02c702140a3c5fb01050076007897d0dbe0c1c0688ead154a064c2f78549028e29ac579864719b6007447741478ab21f1c1b18e2881a3011c2ac800f00ce1f0c3df8083017e3e240a386df01a21dec760842515122ad41688a6b07362bca068c00f0ab2019c02380bf0f8603440414147801e011c2ac8067017e1f0c041824301a3306c80c40bf986a25f42ed40478ab2003c2de80471786077a05acaa514d617bc579881f157d011e007911d0f8e156417a80b5154a011c2f840b59eb6003a023c00f1eb6003c023911d00d31f0c0c985ef15e6191c3e081d880c72be43848a88808f003c69487c70ab2003c02387c3032617bc2a485bd0f8206141368a2d1b0626dc36c84f314a5011e69482f480833a0c2cd401b8bf2351c697400f801e006c097800f030615640209189008d01064d2800f0ee6060c2fc85490c7601041b1806317d622ec3ef87db11f21b542eb85d909f2058c1b7830911c2106c24e86af0685018e00d81830bf223bc4b387cd20160e040314041830618ec2a4801b060e17e400e88ef12ce1f341c08041154a018e1a490e48083060c2fc89670f9215643e68283123a23bc31d8549134a003c3b9801b076a397c6fa834f1b8a2bbc21680b50cee25e40d5854c803b2fac45d87df0fb623e42eb85d9036213e402b400f8036060c2ac85f9001e11cc020806300ce0074359814712f602fc4798a5901a201a462f41478306006c00784730082018c2ac8067073a17e481587db1e5e05942ac806712da25c4479892314b234bc3aa8b0f00d2300a00ec55900ce0e740c983070bf228b4674801d03b212040a388f902ca25b44b388f3101e2edc52c83b518b2407c231416590be1e2a0a3c55900ce1f1c2fc897b12f223cc6258a5903e2152a068c97f124634bc583854b154d02fe020917480c70104007801b0ab21f1c03180bf03be1dec18d83210f5e1ffc6529174817f018c1df81830bf2006c00780410a220f3457f825b12ce2fac6508af28167011459940638ab2060c2fc801b001e11cc3e380630ffe1eb473385c703be10ac0c9839d15fe096c4b6896712e223cc5f588bb124623542ec86770a3a2bcc0be81a71bd223e41e5406380361f1c2ac800f00820d341918245048e2fdc03181df1dd210ac178819301f202cc021846b0dca1d4c0228b3513561c8c59740b381361b6c3a98185008a26aa031c01b0ab2060c00780410bf211cc1a68323048a1ecc2e380af0106367c2938fc5028a11d414781470dc90106007801b03061f1c2fc804112f625e44798c4b0f9a0e0412080cb0ac223543df8f2a8083003c2ac87c705ea010400d834908e6018c3ef87db077e1d4c5bd827704d6149a031c349066501063e3855905ea0e0a00ec5f9209207f400e8d131071003e00d800f00361efc2448040801f003c020c7c70822120a00dc5590306018c02387c30106019c0bd818300c6011c3df87c3010617e43e38005003642b47de905e8037060c03180470f86020c0578183016611cc31a85590082006c03180470f7e001403387c71a2a1f0c04187691d1617742268cc308f212fc2f18fd500320a6c80286450c8617e44bc8c4b0f921f347078283138902ce0c18063008e1efc00287c301061f1c2fc8a1d1a9625ec4bc8381070e23cc6258ab50f922bf4856835305fe10944e34063830617e4059897918961f2431d85491206175c26387cd050617640bf897f1246006c35980d1005e103c03188c5017e10d2068c0b312f623cc0c185491e3502ce0c1863b0a92174400d85590bf20344059855f084a05945e98afd17ae2f541ab8c0882cb431c81540b38306010400d80d10a9217e405981058e422f92059c63b11f21f6c3ef85490bf237347b9896712e213e445d89230bb206c41848c53020a28042b080b302fa0592082c6d70c7615245608d2f0939034631d85490bf223bc47988bb12da1f2405e87cc817f34bc24540bd850617640bf85d7098e1f7c3ed88f9061a06c427c80830f82271200dc0410376064c00d80bd15822b2c37a8acc817b060c31d85490bf202f44bd897912fe23cc625890312461f243e685d70bb2131c0bf8283017e363c4d48b0f04ea1aa445888e30a5a0b3c1c840bd830618ec2fc8a01010602f4479896d020902f60c1863b1402) (q (ReplayFast.packedGroup 6 0x2cac5a1915f18b2086a01cc05914e600e411c405983262d14548824103262d140ff87a912ae312c1a2822d05fa0c047918381088a1f2c3e687210bca0164127808f0da61c8459e81850e4612c44738b42849f0d14095810b0e42064c5a28245167e1b4c3798b3c845b064c5a281ff0f52255c625822d13360e046c887cd088a33aa116c193168a07fc1168b3b0f5225545f58345049e082419183bf1e8632843ef8b2b0c6a2972127c2fb025608b41a28e21011e10f412785f5044a39942c082511e86090c6f28da3012a2e34194425188ce22d2127c43d045a04ac114828d1682090c2338dbe84870d147a184011f0606f4838422d868a388454882430bea08b2121c2430c3615bc2228b0903261c5c5a2424383262d142d882418e2e2c2211fc1ed0b6a01dc6c88cb0847727c4690421b9e9e0b3427541ff83262d1454881ff043508e6548822d83262d1410dc70d167907fe0c98b4515222bd41a08a7303fe00e6548819300722d12109c5e509d107fe0c98b45155a0cf454840398e261c5c5a18039161107763ce87930562144c00c81c1039a18d43a98d4b07022bd40c98b4519da10120d9c18909ad065e0c987a9168905fe3d48955176e30c42ab4139859e1ea44aa8b8917d619744ab8c731896241416085fd062a0c4c09c8a7118620c3c0d9825482731ea44af8c8112ae31cc16780d71cc6348c09c824f02fd05de106837e824b350c04d40b9978e16e42db8e9b1cf211243688caf032e1d3439881dd02ee088c1058209024a0d746a88f2d0f8602e484d866102d60dfc0cc81ce82ef07740cb8e79178e16dc2dc84491d8632bc3a680f10aea019417f835f032a4174398873d1e6e08340bb80c90f8a049c1e8839e83bb32bc0cb87310e9a1cf42248f3703fe077476180f120ba15d43e28195041a0e7c18d83d90423350c373420d856e09c20eeccaf032e1d345e385b90b6e11243688223048a33241b086e71aa200647a181dd0f021e1446485e9080d065e5e385b9147a16dc2248f370da232bc11682130e8e1cdc3a486250aea03c407384ed032e08340ff894506c21f3c82383d3080d08365e385b7195e084c3a484491e6e18942ba80f104e61d1c368821104362a943de89890419086e07884ed0f9e0ad2109cbc70b7228f411685b71d36112479b86d1195e084c111821b22e21c643fd80f10aea01940cd819505fe0324373831f1d2a368c203835e845b3a6c2248caf225643dc2818c688437112436882231e6e32bc5108e310aea3f4c87b808e84272f1c2dc84491e6e1b446578c6b1d86084c5108e310e5d084e13e8cae841b032c7bc82ef175e43f205ccdad176206fc37382bd18da11243688caf1d362f1c38c85b90ede097c3a687810f0a08342ba84ed081602e2106c1a1111a02e2100c609011e0f6a0ffccb508923cdc3688caf048a31ac5e385b9147a0f6c078808f1d4a01ca0fec32111d907ce238811f023a10fc85b842283771ea44ab8bfd04461b4436784250e42158c4b480cb0702130a0d8c1cb1da106ae4af892301ea3c3402b406b98f203d403541a78356069c5668acb0dee2a120d5c1b1034e2b345428fe10e062b02079cc3d0b4203cc2b982f90da1069e0dd8ad103562afc0d38ac3001e2b5408d87eb0f762b245638e510a9207cc61c8ac10a4a44f4339892111e630ec85741f3834e2b0c0078ad5157e07cc0488aa083e72b140d38ac3001e046c7fd81ab14ce2b2456a87bb1ca206ec5688cdb17fa247c6978b9b1581069e55f81bb03e631b41a981a7154107ce0dd8ac115a21c5454241f186a630f20ddc2eb15aa003c5618acf1112233423041a7810a069a0d5c1b10b7606ac3d941b19586003c33141ab86ae2afa0d3ca110105060e490896d12f635c433987c90f9a0dd426684a483031344028417f8c0618046398bfd0ac60bbc176810103fe0e34425826282eb16940ba417d83161d84313417b83da0d1c1ca83cd080a1fe4147417588e233e47a5811d0b2d05964ab821309522ab20b1ce8d16c9051e1648dc2820b11242d8853f05c503d64af892312aa2fac8b940e5868a14f429b8f4310150346200878f080902d605a804b028d024e049823e816b02ac46681628157003c5784047818641c200ed03110c9003e00e800f0dc202d402380ab192d02f60ba88be8157007402380d101ea15643e380b50ed217741158225001e43c47eb80bd0b4e02ac0c985490bde2bf43e080830a1a2afc16b8c2b17fa312c0828bba8157169c3df8c8b0ca602aa05ec00f01a2007487880b51fae02f2068c01d001e43c400e834901a21f1c2ac80b5001e03d43d9868922661a4c0b28193073a0394579416586921f0c3df8cbb1a2a178a072c01d069217bc072864717de23ec3ef88c311a503d602380b50705039600e8bfd18961f8a068c00f003a224405a87ad0f5e316c2d3832d017b02f40c987c30f7e020c2868005045a25ec44b8abf05ae2ea205ec0b50a9217bc5f7822d000a1f0428688bf15e502d600e8559001e1fcc07a8067032615242f780b517862f5c2d38c5b17de08b43a980e515f902d6023801d001e03d46434069833e1a9a031c1e302260562024c0190a6e196482c401d808e1f1c00e806300d202d40c9854901a202f45868a77152a012406b833b04a2262c04188f710aa04e407c908715f102f606880b50326) (ReplayFast.packedGroup 6 0x2d605a85a100e6112c14186cc816b04a43de8089005202cc7f085a113ba109c35f812101da27c42b8819b02b60d5c05a4129818a168401487c1016604a47ef8a4109b215cc2b8815d00da18640d0861f0d760264138837f07c230fc1f78c3c82bb04a47ef828100e641540948fdf0f86427405985a1187a19ec1ac8c250c5d04a62d080291772165c2878fe108f903162d080290252031406384d9201904a60c887c30386007c0e38bb8805302cc116829d00521c84094815d01721b34367844b088625940c785a103820dfc0cc90dd0c5a3dfc2b8419982520a74014872102ba08b43678965016602e43668443031e07041bf87bd187e1f0c0b781988383427c1ee8bb0833316840e180c5177218bc3418570831f1d3c3bd868f0491057601487c102b904a601487c1025205760c2829e825300a4390829d045a02e436686cf0896110c2768293044e0e8c1d0874f04fa3622014c7c1054e1ef404487c300520014151801480530bac11682b1017227c4153829d016600a409485a1213e2f3c77f8da5022221ec33281c1038e3fac13a890c825308b4158829d016600a4159856d088600541758089017227c4153877b0d1e08bc29a8249128e1d3c48687810dca11ec04b82a5025205747f5818f03320dfa0aec28b04ed00a600a82eb01120ac4116825f01720a9c14e80b3034e3aac3fa8bd5074630fc717832d0ef608bc29a8ec108861a3c12481f9005229945558aaf1a063732014c0b3034e1e9c1678029057a17ac6e68df72022259c7998895123e25e46f888bb077e0f24786837f060a057423f85d8857b29d4596810311e20a6a158c2b105290ace371877c85631f041538b4d05620bac04482b30f9225c4491896717d61dcc36b80b3034e18ec8088def11f20ad678682388567174415382b105d602243e08a1885631ef43e182b1054e022423987c114320762158c2a70f7a154c64b42a78f820edc116429d8f8208b414e888f15f90a763de8089045a1f042fd912106a62f5400287c3002a0a74151d01116990a763908eaf03090a6e2398d1d16590a563e18014851725b444b80b3129a069c14582cf1549002e61c87f500150a2e18a8fed15e50a0e27384d4850316846de40b38f8602ca13ec1a1077906460c881951b1102d605a8568816700543e08afd045a1f041a68bd5194a001461e80f9016509de6e68af684eb2594828837e849f02240078b22845b1ef40ffc0890357003c6dd419781062baa0c9c327198e265a0c0c23d11d1021e6488dda801b31d416b8087001a0da200ac01515e9059687c8432802b390400a8aad10062b7c0278957032d016647c81aa80730e240c0401596821f0456f8039167e064c5a281ff002a1ea44aa8b89158e09e4548403996821b5c71f8b47002a09d4563401582ca09dc1838e3f168e2d0416f8015032600e402c822d0c6a38bc31e824f0b9e164c1a2847908ee09141238ec91c21093e563824f0532392c5a18f4304ee11e48a8427783262d1459f8701152109d660282d7078207fc0c98b45002a2cec4da88730aba1ea4322864312aa2fac5c4865d0a12132a00ac01515e9098639887610dce062c15987c104a702b436742518b3a380211cc261193107763ca868d0f2d05961278b42824b0d2c2934015824a1d740b281dd04a62d1c12885e503fe064c5a282390029094e3c187850ff21d0c488890f0c4607ac20386a3057a0734289801884a307fc0ee872103262dfc5a2423983ba05940c98b4503d607943a68d4304a507763fc8125155a064c5a2823916122a4419e82770bca1c041288b3f163609f40ee90790c6e348a0eec275168e059411c8b0904ee179429f87f90ea618d43ed8bf303b909f61ce8f9b170909de11c8b090a7e1fe48a68a73152205943a98125155a064c5a28701167e350c0f286a32006357213ac193168a08e45848a910ff209d44c987d7075a1c348948b3c84eb08e4584853f0ff23e3449242418ff237ec38e4239968205940c98b450ec21bfc59f416582ca2d0c11c8b410e620902136c53f0f2509060b28b4315221fe40c98b450f2614fc12041659682148c5a08125136a065c0b28c04832f07fc0cb41bb879e39a2092c1bb158e093c5a180e5068a1fe40c98b4515221c5c380870d16122cfc59e8e6503ee049412dc3d5101506ee0ff8193168a302c0dd4253967a1bcc59f425183262d1438b87010e1a2c2459f80b9167906ee183824f16861fe40c98b4503761d4c3ed87dd170e18d41df8adf072a2a443808251167e1e1477b8d4284a30e541278b430ff239043e38193168a2a4438b87010e1a2c2459f8b3d000e14fc6a18761195e28f40f28e650d9e374c89586a30c62088c0b7817683770c1c1278b430ff239040ff8193168a09441638a910e2e1c043868b09167e2cf4003853f0172201c51e87931cca2c6c3d48b2b17ba0e74895874d0e6236444aa8253037645840b7828b07d60e7a128c24f1686064c5a28db916121c5c548424f83262d143898a90845b064c5a281ff0f5231e43e389b5167644b40c1405983262d14548824103262d140ff80390f52255c625824f00b2343c116424f873a35142d6846d16f108b60c98b4503fe00e458d87a912ae2ff402c8d070ac101660c98b4503fe00e458d87a912aa13c45f5895718961f1c4da85e5225a05ec5ce803f15be))) (q (q (ReplayFast.packedGroup 6 0x3c4478353187a11ca033c00f000a024c3f583a9075e14aa018c10313a5009e0498bd70009003e049800506a6002c24080290106009c059803105d61fd418b80891a7a019c0078473002a44b41ce89ad163a3f9c47d880f1896240c490897b0bda0dd203cc707001500c60598005057e02cc6c080310112003c013800b0902413458e8b190df62c8403c80aa8063024c00283530fd6177c1d48031055d02ce0138093000a0d4c059800f01120bac3f581228167024c0028bd7196e002a055cf250029009e00286e10125001601480f3023600140078f990156009c0058481012602fc00282eb0112003c0058a8d0e1e2c7a055c00505d6022400780ab1551013614d8a74800b00a4041804d000902462518408800b00140058481192d00160498129000901e63bb8d1e800b002c2408027012602fc7558c3f0f5e0cb45fb81a7005226243bd822f00f202440598e2f000902ce0058481004e024c61f87af065a2fdc0d380290ef608bc5288082800b00a40418895112e013c4bd808905d61ee40028d2681232aac19f858514ca0bcc68440798126009c5fb800b090230fc3bd822f034e1ebc196802901061eec3df808914a222540278ab4809b23340574027804e03cc0338c250125009e013866b01e5009e01380f30b4e013403c809117862c92048c0290ee63e6203cc0930fee30fa013c01500f2009c0598091156902ce00a8079004e2d3203cc0930052020c3f587f70fea02245578b4b165a2d3c0278979203d009e0268015001612040498029010601e40488aab15522acc2c2893d0c8e009c53281a70782450c2aa40918236013400a800b0902024c0148083009e23ec048854f0c8e02cc5908e75004e147a059c015009a024401480830236013c47d80350015024601480830236013c44a8093163239d40138a71034e0f04198840c80f30054005802901062abc5a58b2d0f72153c0448473009e23ec66b404d801e046c079400b8052020c005804d00f22c1400780b2809b024c03c800b160a003c04880888063052c17f400b80f2024c014808300163d6c0ef8bd7015d002e03c800b009a00a40418031015d0136049812f009900c68678092801701e400580930052069c05a8b9b0112003c58f80d3223a00c47cc40d380f2003c4d68b190052020c1e082d7012611cc58e8bf112f625e44988897101e312c453804f1c1e3f2c2bd8aa904c6087c7748353062e2304537881b164a161c68483190e46105c3cf84e3086607ec36440b5834e002c0a080b501a61f9c0338e2f073a00a4041852d034d05060058067073a00a404182eb223a0224717800f0b0614b2005c0930052020c2d5800b1aea4474057400b8126002c2d58029010602d42ef8ce0816b0224007848680f302d403c40b3823602ba03cc0b3160e024c0f8802901062a9c02580b3160e168404980290106046c01386051212069c4c48aa714da0f0419880788167024c0148083016602d4585811b004e1fdc484888f0b66069c3d88a6d13122a9c1e0832d009e2e8205ac09300523d6c05a412980521b1404140b3812602cc1a68c6d1d3a05040c88089012602cc1a68bd5162619ac2bc802901060214553813b161a1c8c09488fb12f2328458883bf0f7e2dec66a8014825337dc094413b81260d347108bd502ba17d409d8eaf048e112c6f283db09b6080417d8e8908ea090a0c8ceab0125050604980b3025e0e0a094cd99002902ce31f80930052020c0d380b3180e02241e087df12f2013c09490d5154d04a67748092816702cc3358093005202d6041814118d902ce0d38a8b14da040c19a802904f6020a055c0290096020a049c09301e62bf405a80ab033202cc3df80290a1a020c0d382d71fae04a400a863b15f628546cb8a88816702cc1a48c6c8167066405940ab8156150405ac7b9016902ae0c887b901121f5405541918322022400790d515e10646014850d034e06640c8808301260d5409482eb21aa36047a2806712f625fc00a839d1c5e23cc491852d035615f42f38d2f127e33f433b8aef01f2032c0e885c302a906461aa8199032106ae79c8b208343179c89d419983321f1c16d419983322bcc4448089001e024c3ff8c3f15e106660cc8e45016906660eb90d50252005457e8199034e22240d080b90f722bfc577866d1242203c4178a6a83432bf43dc8015025202242f58199005218fc242419995fa024c1a4918d0f7225d20c8cd33016505766b6917b0ef502ce0598afa8253024c57b40f3805245d2049c11b001e2bc42d98bc3012616cc0148083010a2a9474c917115f9024e64b8093065a31b2049cc6d128600a4041834906aa069c0498af314d603a457e889712f6211404ec7bf0029024e4a18963012602744db40b395de1c0c54440298f822a6401487c116be1ef4044800f0f822c8c2fd80b311721f043818b1081670a9c3e08d3b169a1ef404480b30bd60a52059c2a70f7a02243e080b3005211cc81581ab12fe248c0ec8d2f07da2c42062c20b051102ce3e08afd018a1f0405982eb049d03165be80b381661f040148d3b207e2d7a05ac0ab011102ce3de81ff0166008c22180b50a823b0a05ac0b3088600a47f080f2816700a405981291fc202d486a80c50242025c0e5847d04b103162d09006816b04a405a8221204e099c0628029016609341bf82970d9d) (ReplayFast.packedGroup 6 0x7c2217c1bb080d108e211800a8857108c0e0442986a2079c075815a884f110c0b843cb81c21104366405f800e09da02dcf0d0ce619dc02d805f07950466605811888473a3c3dc87131531107e7a18172883b0ae447289ba88373d0c293400d801a2e1a20bc5e706161ea21fac57912aa2fac4398b87078218d41fa411982322872208d06701ed103e79f8276881b1c4c54343e187822e1c16b87532225015e183864718b222fc47c808500ad06d659a8647164a0f846888b9504aa0aa427e81b504711006554854715550d9e2a48dfc80072aa4555864700050c2e31d854912ae25544af80f517fa240c5f5849d12460d9c2af85d711f20c2c20784a686cf17dc1b343f592ae25545f58b891d42003407c812b03e109ce139899887df31744d843ed8df2381a1f5c75304da2c421f4ca6115610f9e7c08bf487c3211c59a42a38a72111c15143dd8566164a0b3c3dd02ce1db40e2416787ba059c63f43dd88e23c541ee42a3854613a21eec1c517090f5e15f8018820f193c0838254879f2ccc69c8b1087932d243858b0a877b0ef445f86f916610ef645f8b34877323f43ed863b16590ede61688bf16590ed60f685b500ed0ebe01f9101230506e60dc8a428217091408543ad8da623d418143ab872a0dfc00f8294874311c42ee406980e6416c17f809300d10e7684c874c873702740054397a24612da1c9c04f14690e462f7809c871716a41ba43698b5207141b485908707065c1bdc7c100150de614a8196821f1d64087437786ca0a521bac1c522350dc670080ed014d0dbe1cb83991c010da62d48f4a86cb25545f5863b0bd601aa1b0c1e11a850d7e05c832d068229e42dc8cbc86bb1bf437c819086b70a9c4a743219cf6234a011c02322920c8438e41739af23d8c1924015802a05cc17843599a8626fc00c853722821e5a04dcd430dca26fc04d8f5108ea37721abc64720590d56038806d05dd0d4e34b879486471fe43ce8e0b0d320c8a1a7c2af056201ca1a6c7f90d460d261fb879c86473d0c20342058ff207141e982c7069a1c743eb853d040a0d242c6832307ea0ba21a6c6850fa6101a03fc7f90a7e39943ce807f0e390b0e29b82c2840b1fe4102832486930b1c15d8798868f14dc15e86a2868704a4202433f82e6073a19ec53f0f3905b60b6822c8667251c37443319cca374c7514283868e1824141432f8ba61b32194c5dd11ba047c13e43218882242a18fc447087e0c766c891610be9082e36790dd0416426c039816b06fd0c6e6a181ff1c210c6605c825f1a820c6436686cf01720c6c7a891310bb90c6e04c8767128e1b9a18cc3a30d9e0f34347829d018a0dfc0b9816f1a86432403986e50a0a17fa0c1c63b03050c5e84684c2862b14ec6c6431398ea0c22187c3d7048e0664191430d867601e2182c0830387070c0c84277a1f64562082c10504ee1c6a108c08d04210ae64dd82b912a10c060e28ee2804f1e7c013429f8c8e0a7a17ac63f09dd04063d08100851f0f3414741fd863a07f20edc34703b50bce2e8866885e317443e242ef8ba218c200fc5d1003d00862e8802085d7174425e40159faa00520b8c17100290b8e25a801485bb185400a42db8c3200520b6c16d00290b662578014859b197c00a42bf8cae005215ec65500290ace32980148563184c00a42af8c1e0052153c60d00290a962568014854712cc00a40278f42009a02ac4df00a90a7e2a782dc82fb1cc40be429d80461d3a147c34b051d0a6e1c4838a85170fa41f341118b460442144cfb5032d02de2d880b685070d1c31c41318262125a140c7f1075500be0178500824b3d0c092427d868a41c213dc7670be509de2dc8c0c84eb16d449342739f72052a138c37b0155099e39d911684b33a440ae424f9d0a0572126cd63017d09265bb8088845f107452440f781ee0642116c5e3002908061bb801483ff1e5c3c982c701a50016002827283f700144fa41f9800a3c3a01dc005007507c60028e3a83bf001464a41d9800a10a20ebc00520ad07460028e0c838f00147bc41c3800a3ac20e0c0051d0d06ae00285c4834f00141af4199800a0d820c8c005153905760028b50829700144e64141800a2c0209dc0050b9104be002835a825300141ae4123800a2b4a08dc00516d903ce00287fa81a700143fe40bf800a2dc205ac005162902ce00285cc8157001459b4093800a172a044c005164d020e0028ab880f3001453f4067800a2d8a026c00516b500c63e081968053023c358844f0ae5009e35586ad09f5003e29c849a80172da4002c079034e024c0078031002a001401490d5016602ac447808307821f7c4bd880f009a02d403c81a7004e019c3dc80ab0052020c1e087df12fe248c4bd880f011200c400a800b0bd620bc697914a816b01e40d380270126003c03387b9000a223c055802901060f043ef897f1246022401880150166002c59685e1166901e60078005016a43540598093111e002c240813b00f1019e033800b090201e60138c9680cf00c401480670f8900c6002800f0126223c7a387bf0062009c5b340318126003c0058481000a02d486a80b3004e223c018813b192d00c603c800b000a003c01480b521aa02cc04983530106069c1e087bf16ae18242ee84530e2a2a3c0188a62816b002c0138481070502ce049800503e2003a055c093000a)) (q (ReplayFast.packedGroup 6 0x350c47e88eb06da2a3a05dc1030176061438687a912ae013c8b440bb804602ec581424d8046371a05dc00300461c8412681fb0e1a04cc35a81850e52265431e8279151e02ec549405980b230b213cc7f9030214fc7c68c00840b13f411c403783d600da05dc0bb0f5106be2b48a30830316c401f8fcf147a350c0ea8db901af0b1c00c40a189e22fac2a788bf11fa316422c82a9047100be04e81848007000c0fd40278432020a001c0270272009c001802f0111012e441804b032d00be017823480ff18f4005402f804602fc0ae85f9009a002c31e809d01560a7c13c4027804e2c7c017870b1609009e03f80a100fe00bc10e802680ff008c001807f16ba3be45a480d7156101fe001802f0f52255c625877300fe0f242fc837d0616027203fc023040a00be017807f01430874558407f805e087403f402f805e008c59480a1155100be0118003060200bc5ae8ef91692035e63387a915c606bc4ab402f80060c0424083230ee6008c3d4895712aa257c5fe8c4b18e62fac491834904fe17f40178be30de62d2c7ee8d1b0af603d478686070302035c2a6867c805f008c3d48957189617f413f8bfd0f460b4c16a802f0de63f742af434980461bcc5b2433b813e0b0c60843238006008c191863d049a1c340c28d1b15250c8e01187a9049a1c3454982f5151d0c060118abb155e346c3d480231576061417a8aab0c7a0fa2176c7f903da3b14180421980f20cec0c840038432000c11ac067009a1bdc0c840d9871e180c06c8234843308640018b1f0de62c8210cc023000608641768b5d16aa26f43b98323025608743d48957009e10dc197432380462d7453b832321fd0cbe14a8ae28647255c0278ae317fa035c432829485db000c6b2421987d2000e10c800305da064406d80b50e1e013209ac13501690bb601182ed043202ac044804d017e027413c85ef053d0bb610c800a8587013c5734219804608645548b29043a028212bc7a912aa13c45f58c5902fd086609982810206087410c800302561dcc12b82730139095e0958773013a01f487e89a504ad0a06011824c84f31d8404e86910dc9086655a821d043109ce3d4827304af10dc4ab42418566165210cc09f0266000c3d4895718960df42f2803f15f9040e558807f8e1a2a0a001c00300fe040c31e8139816a013409ac70f0321040e005807f804601fc0028103026a2ca4050c0a10f5104d6011810300fe04e409a8b5d14ee408c12b83870f822b8a09ac003027218f4081807f043204d43858a6c8433008c31e82058e162c5a09cc07f0006001404f81850f52255c6258bbb05662e1427a410380062ac455a863d004d04061598b8480ff01fc00140a192ae013c34d407f82ea04ca013c70b154d000e03f800500060134041808900f202ac091800b004e064201bc399085d009e01182cf017e08641c88d0c800701fc0028037000629bc58c8ac302061ea44aa84f111a60272001c023000601fc0028027137a02845ae4027800601fc01b8005020209cc3d4895712aa312c5c484f10bfa09fc013813581ae04d2013ca7114ce30c40838027101104d600287a912ae2ff4432809c8203008c4b0400380fe00dc002899915622aa4555840115421ea408389550006027201bcab51646027c0c2800512d209cc3d4838d071e255c625837d0c02087c01b80a194ee2cbc5658547020604e201bca7b0f52255c6398bfd01ae04d42098563020200da03fc07f02822bf45528e390f52255c3c4804f033204cc3b086e50c1626fc23582450db6010c19283d915ad027e0118b6a80ff008c3fc807f017e0134041808900f202ac06b819100161c3c3b080b518c61b9429f8f4308a611ac30589bf0f26091436d891b008605a40f281cf0c6a0fc415f407f823204cc51e87610ff214fc63186e50c16385c4df879b0f263d0c23582450db61c8448d845102d2010c0f284a1039e0c9433f82bf07e6068c065807517c22c7c3868a8c80eb008c6b14037806e45e416982d5005d008e2158e4500460ea405084330e7a01fc8a489250592089406083ac8047391405084330f72008c03a809f084501d60508433004601d430e873280471ee421187b9001608143dc8023153210cc72280a10e7a01fc13c818f865e330c36640238142391412081ed0866081439e807f0f72008c38e82e90b52063c54c82798f721c045af42418f7a1ee45738205025209e43dc8241153109e6219873d1c8a02843f887bd0c42249414082c903ca1a642018e4907c5090672280a10fe210cc3de82051312001439e807f1ab61ee43eb871d07020d341208ab5164640c45678b5f05da30cc13c424181423914219873d0e3a14f43f887d71f821e740e283f70481081621980a11c8a1cf43f8820503da0d2c6ce8ec5050200641618240840b10cc0508e450e7a0814310892505920c8a102c4330142391439e807f1ab61fc43eb871d0a7a0d34102834904810d3629e8093069a0ba40f283f70a0e0bca21ecabd14d2308456e44338f720464005403781ae00da0e0c1bb00320794202411993c22a62050c7b9001602843de87b91ab62a645678337023102860e0842b092a39141a280a107521fbc219873d044a1f5c21ac3850a3510ce2158e45092a0d142198d67026639141a2807d18c6333402344339c8a0ea43f78cb11c42192a218c8eb1df6) (ReplayFast.packedGroup 6 0x94c04f80610f5226840e28ada820701dc3fc8c570032237484d81f7045e3b0a03bc7f918ae097c03b8d43003217545d886e7058e0ab40408129071901de2ce87f903ca196c3508595180201740e490b4806b041403b89f10205007601a801d06f507160ca8956829f06545784053823e0f64192401d803a17ec01a401d806a0b541618181003a39f455986ff154e071402941479362065458c410383ca1fe40a783b5028e0eb200ec2d50206007401a87a912aa13c43e08b5f1666191c1e740778ff216d40a781ed076a27c41d183ad206e1d04164839700310076081803505aa0b0c00e83d100ee052414b87730f52255c4af8c81132236ec0cacbfd046e21920a4c65b03ca1fe42d4811520b21a840e7853d032a0bba03bc65b03ca1fe42ce80770d4244046e1401d806a0934081803505aa0b0c0c0814905a21f043d4895717fa007459142d18ff207b402482c71956423a0a4c2c30ff2060422281488523102c20383cd025105262ce836f0ff213147b38571003206ec23e82c7029200dc4d1410382c60b0c0c08105006a0b543b98053089e040c0e2c2c303021fe40e287a912ae312c5dd872104da1f041d941c5820a1c04546410393822c8420a8b3080a7014c20b810509021fe459187a912ae25546258beb17761c841f5891680a71fe421181c5147a014c08183a307e643820e2c4230b4a041429f87f9093e36ac23682ef00320b1c01b41038ff241ec0f69037038900d619d81410676065c05f8083009e23ec033810305aa0b0c14880b5006a02fc027889505a2019c22880670b3a0dac0918ea703210a460f287f9032e02fc041804f112a0e1c1688067030204142278089015617bc4118079007e41ec1aa81cb039a0644753812306960374202819f05210cee19d878906762a940308ad70677040c16a82c30676266473e8ab3154610cc554829b155610ac227c1e50ff214fc22c429b8a9217bc61887a91a22117c4ab829b188d10ce5598181020a10aa19dc10305860b5419d806102c710cc0b1433b83ca1fe43b9917d1342113c19d8adb0a7e116456e8415882a1ea222cc65b0b4a1a92227c181020a0cea081c103089d1146228819113e23a9c690812288a3022405f875f00f100d601a80aa889f0b0c0c08141082e002a222cc010592187c3a68d410f3a382c340847d116510ce3808e76885f2acc3808a8288571bfc553429782c61bfc14b433b95ca1bfc56c41038676040c3c4433b8586060420b833a8847169429f87f912921a740f581c50e9a0b1c19e425383161cc45f482528727013c4bc889505a20f041c981b71be21512081c7a912ae040c55244198ff214fc3988417067a079415f82c9069e1a8a1f8c7f9056641d41f882b10e990fc63fc82b320ea0cf4164834e85ab0e6c1f882d4882f1cc410a42c385860e0a200c3f700150f8e4cc843715510b0e1f181810586100220ac3e912ad10061fb8b4c85871dcc1618401082a105c7304415858606041f180b908270a5c38b8e7688030b54161c3e30dae1dcc16182b50f510b0e14a82c2856b17ac4af892312aa2fac31d87db11f203d415a42c383020f8c1fb87a9058628c21fbc18b12ca3bca1f8c09d052a1ea41618ab487d32ff42f78cdb086d0f9656d917d05ea2b7219dc33b15690f8e1c180af06361f045af83bb8e022a6202cc95517d618ec2f5805886372b943808a8685870b0c4ab4181877606040a0831b0302013400187f9032205941e4c70f01690eee0c0823487631e1c34f43af8e4237221d6cc0103da0ed41d1807304ea3b642cf414f879a07b41da834b029d0ea61bf8ee108ad043e47e8da9021d071e1bd81c6870702bc1c1431b8302002c3e08181015e065a011c02306350d560118354802b008c00a42f180460bc2177c02305dd07fe01181fe8723008c25c438f804621a21c6c02322110db60118faa869b008c68a4349804638c2197c02320410c8e0118ffc8617008c7db430180463fa2170c0231ed50b4e011841881e7008c07940d38046034a05fc023017d0aa60118a80852f008c58b429180460eea13fc0230e9509e611c8954842b1fe43b287930f2a14dc06b41d9a20601ca0c6d07b007e0ebc6008f430e6a0b242834181805e359a0b2c5b10a7e060413c8c01052e0a443cd8d4303ca1052017c1d9005d040e0278ad6805f00bc57c802f0e1a2a2205dc29515d100be00180bb005e2d6415480af065d00be05d858b005e000c3778132805f0b4c05d81030dae000c2ac8301005e1c2c3d4895718961f2c3e4818d04fe257c491895509e22fac497870d132a2a3c54981650af6087c46382150d921e7c3558972842b085435c82e109c624120b2c18d099e0f94131863f11820ec40b2430181760b560118e2485a702ec16980bb22ad0b4e00182a9854e060409940a195de0284579423989e22fac2a7864711fa2edc62c88f904710a064aa854f0c8e127205dc00301760a0457c802316b22d7409982a91c562d22154c02316ba1fe40c082790bca300403287c90592259c6dc8beb0ea6350c47e88eb06da2cba140c02316b22d7436b80030e420614099863d050209e457c428180462cbc323854f16ba2d242f587a901ea12744aa40bb800602ec14081fb0e1a04cc16982a915110b4e7158a9285531fe40c082790bca300403287c90592259c6dc8beb0ea6)))) (q (q (ReplayFast.packedGroup 6 0x31cc016802f003a037e05c8276803b25545c48beb12ae312c00e80db810602be56282f51585024605387a912ae013c4aa84f1069602445708b2d194a03e446982948123000c01f80f3014e00bc3d4809112ae013c06d80af0f5204ac1bb40db8006456a048c34b0172012c1e68ca5024a35e46668fc5012210fc0a281430a5e1482057c71115b1029e05780a7000a08748408410818b2adc058c7131505029e3d4800312aa2fac05382768107273c09b8082814f028401f802f000603cc05c880708e21d4c37587dd0fb60aec1df8635014e04a41d0809103e206f409040a788e233e40f9859a814300fc0018c2304ed020e30b8df50cea0c24729823c80ef0b3c0278eb480d72b643e08b10805b00ac0168bc9133901962a480a080c7185c05885fd0479017632783c50fbd00fe1f68003004f384c5b0401d92aa2fac001832f1e2201aa001c01d00060c1400e8e390007007407b800320ce0c340414003803a0014013803f0ff20cb402e81ed00063b140b285b5076a27c40ad806301da350c00c80730a6e0b2410386a700ca092a01fc01d007e38e4182403f870600740138005043a104419680af154604946b48d9f0ece09aa013c01d00ee020c10c8077010600740e1802700ee02ac00e832d000a029c062803f13e2036c03380b50016022404180df11f60d5c04e40df829602fc3b9804f07d20de206dc7f903da3b142da83b500c6056c00c80ed0a6e448c3a69052807f0074002832d014e031403b800b0b7e00fc08281ed082e1064089835502aa399484140c5814e07b403b801d000a0cb400185b5018a27c4005806302b60854076891a818b002c3fc818c814f0e0c03bc077085d024e5fe83ef0329012e4ab804f07ca2b82013c01d004e012c04181c301060074002832d05da0862025c027003a00141968e3905da1042013c0930096009c00e404b8126020c00e800500960502049c01d0822007471c8005110628c403bc21d003900de2f58b1c806b11a46ff401d806e00d403b801d0dae0b543b980a7012602fc0418079011202ac6cd8122814f00dc16a8035003a06041fb800b013e04ac3b982731645024e3d48279014900de01a807705aa00dc04980a50332050487e8d1112aa0efc2788320814b0d9c0558e7f155629c458c80a18bde3492049c037003a00d403b82d50256050436b877321fa255c4aa8beb09e2024c3ad8e7e81270f8c11c8146806f00d403b8181003a0b0c05080930ff2017404083d503ca025c3bd8245014a1b3c486822b006e1e1437240a183020b0c00e8077006a1fe402e808103ca024c1fb83d5012e39946e183a3059201cc0b58177048a082c3c286e681270b0c0c0801d02220b52040cd431bda26fc3728093003211d42878de30d3a1a943c9819b0e9901763fc81ed06963b1402e8097024901766a180190dce1b9429b824508ea1e4c7e2874d01be037201ac0770302007436b82d505861dcc05c8035010204bc05080b913e20172050c141067202844aa405d814e078c02e40a784be350c2da89e503d21d34486807321ba0a342ff83531d7d020601a818100ee00741618081014e03141ec8199199a0c9476184430085031601a8181003a0b0c03b8081014e0c3c3e0825f05aa350c00c86e70dca14dc12284750bfe3b0c1068073013605bc0738721019203e40fe837f0702031405f80ab229e1f2a062d0fd12d2255421c8e7e814f060400e82d507ee0bc2040c0b90b6a02046a086cf053a3f141ac80e303c6396a01ac01d0302097c03b82d505861fe405381e5006a052406283d107460d0a062c18105860b5400e8077014e052401a80db03020b0c16a801d00ee029c01a814902521ea44aa8beb171203140c38753029d061e0f28095012e1fe412f81530c3e061c39089690702102c2028791039a3d920c3c0b91a821b3c23d833280c32af40308aa082a71d340ec414f915223f45c38adc8293079404b87f90172097c3bd83f705e209146e183191d861e147a886e4806b00d4088c25305e1017604a80b913e233942da890d00ba072c13a40a785861fe40c0801d04be01dc16a8417014e04441d183190e9a187c0f59037052200643c890971ec904460c082c305aa040e20b82f081b7064403c81970156022c09140c586160db2053cd430dca029c28782f2814f16d40f687f914aa061c02e8537042242d203bc07702820604161801d05aa01dc05380c501b62a943b987a912ae257c6408991029e1e2206dc65b012a036c2d481e3022a0da42cc822b13e208240a986e719a6067c1d886a0818b315c6a1801911ba426c40390c3208e0604062873f089a3b0a062c1810f2e08bc36640a798ae097c2ce8f4b0206025432d838b0b2a07240de8a4107ee017406282211802029c03982f1033a0ea202ec6cf00ba1e32081c59d1e96315c6a180191762426c1fb82f1020604443a6874101ce029a088c2b7208e1b9c15686cf0f2e089c14986970751040e62b8019208e350c04081dd022101de0c0801d08020b0c16a801d0302040c22780770d661dcc0a489991cfa2a9c55485ef0a921ea46918c4d12ae06245fe8c4b085a156c3e441498302040c32d844f03ca025403b87f918ae07140dd814919820fdc17581cf025207041c08399074614f426e81f70e9a084a0fbcc4d0825073e08f8daf067d07160c080770ee6) (q (ReplayFast.packedGroup 6 0x130c2134077827e000a030c0030ff20d1403781eb0562202c1a38f42801f000c01f8a3d013a03943fc874d0bea0cf413682af088e0b1c00784e90a161dc2028c003068a1824214874d0bea1b342208156809700fc09d8a3d062a000c01f8a3d068a36442fa9161087e128405480910d9900fe0018345066100d600183451c421d342fa844b05ba32bc0eb400d8636359c01f800d21da39e412485ef009600d43d4895712aa03646258beb17122e1c52887c90eea1b745b0403580060d14304803505e1012e0068d67007e0c6c60580c6801b000c01f831b1ace036c73c804b000e28f400685a5084614fc0428dab0942031417786cb033e3dda025cd6701b639e401f831b00ee003600687a8807f15e418d8d6700a243b473c803f010e19ac60e804b00c21be45684087849209643d485f912ae25544af80f517fa312c5f58923185e3c3410d8026807f000c6b38345007e182407987a9014e25545f580a480a3000c18d8d670d661dcc06d83f101be001c73c87a912ae25544af8bfd18962e2464089230176264463080e301f202845a68d1b0bf21f3402884d1010e29ec09685668143000c3988bd31cca1b3c21f80a10446444410040e39d4243a43808acc81bf0fc404940dba1de2c3c38b8a9681b326742548ad080a30e240284035800603641a285a506d628f4360907d087e00d42c9849903ea12c4345868d1e8641fa06cc003173a08ea063c0f3018e0efc06783c11fb618ec56440cf80060d1405385f500e20a6475d8c29023e3e0c7d340c78fba30b414240c58ff2169429f833d04da127c16382c481772c847e390a6810b113c20b407780060d141768193023e040a006c95f190225545c4895718962ff463c857900ee00340008084801b25545f5801d06ca00345644077800602ec591886b070201da05dc003068a013c39080bb140a1b040628991074e007c4cd9015163903160018991003e263c58e8d4d133502ee001834512a2351420e876305160bf2058c2d90459029e001834500da0e9c84c90c0814b000c1a285f5013a418c1df8325023a0b6401a400d92aa2e245f5895707820032050c0031ba601ca049c003068a0a0c3048a3d0d8210fc23480351cca1b3424d82e31b2202463c88242810b007c5648d3714a1007e002801e8107000c1a28e210bea1d342258c771a821b0203bd015133501ae00183510b4632f2032c7a9171603a2031cac500970f0416b8beb1712012c500406195ca2b341e082d717d62e247ec804b8cba31d40254057800a21ac0d98864809706dc269403f800616941b5907d07b9007e2f58182800b0b7c001c01f000a000c019caff0e262a22017c4751f8900b61578739054500160018005038d007e00181c6800b000c002824d05c100160028003003e2adc38980f6803f0874002401d878a00ca002c003018a007401f802f000a000c01680a7017202941b387a912ae25544af8c4b00962fac5c48bb71902015c00f402d852a018200fc4f71322020c09b89cf0612018c06d401d800601ac00e899900ca2ada00ec06b000a000c03b801d0f52255c4aa8c4b18e62fac30b8517005a020c00f8270803b01dc001806b003a07b400280930f52255c6258617010a0a3c1c0886b1b75021600187a912ae312c28b895517d602147b089a10c8e23e4048407780d600740f6803f005e00140018b352002191c0508ad101be01da050c34b194a04941478d6901f20e8c12282551f8a2c9423a88b48123000c7b08f991e3a095a041c713150901de1678003166a272479a87a9164a03644ab89551012041c6258c7317d62e24160865d02fd01ae14a8003013a3d5a030c00320020214206401f91fa043c3ba81ef0479001600e803f003e00142b28410803f007c04880611332019607187a880c3020c00f80a1012200fc00e80611e7e1c445368065160a167403b806a80c3284403040a7800609da00fc0830006007455b8ad1014e007c53e8065164a167403b90cc803f000c0418ad1014e00fc017801d0256400405885a903da02e4067837106de27c40dd837500da099404a837f003e00840638938816309cc59240a780062adc2bc801d0cd60e4c05d40838106029c05840e389521842053c03f003a159404180910126029c03280db8e262a32053c71314c5024e01f802f0006037a048c03f003a000c0808276810700fc0178003156e40044418a7d052a019406f8b24803b000c00e80599e0e1c4c73b404f9b9a1f242f78b1c8097024c592401d835e08740538003007e00bc3d4801d155e2adc55582f5155202e43888aa6803b029c00187a912be32044aa8b8917d6255c6398c4b007e00bc00e89910096013c5a78ac914ea2cb430b82cf139e04dc27b8deb05560c244318063047a057c58e872501fa02e43e480cb0166272a027c7a912be32044c8895517122fac4ab8c4b005e1b5c02780b900b2185c33a80910106257c491895517d63fec56088f908b5016600187a912aa13c45c48beb15a229f47888b35059e197409b8e1f040a1f6a027c95509e22e245f589571896000c06d892c8097029c00187a912ae013c4aa8beb00962d3c5708b2d09ee0a5402bc4f117d6000c2a78056809700fc00180a7005e1ea44ab804f060e0164025827681231c44536404b81720a54025401d814e000c01f812b0122093c00187a912ae) (ReplayFast.packedGroup 6 0x1ea401689571e7e2ff462580a90f9217bc04a405d8006018c39080a1001a02bc04e827f069201940038969070202ec1d0805c81770c5c0014065800609fc1a48721068a0fec66685f5069a45bc3d4895718961f2c1c0899b007a3f7c51e852f04f901763d4895f190226444aa8beb12ae312c050827108ca0174032871309ee086c54640af80c6028400680b9013a09fa031c0a101da036405787a912ae257c5fe8c4b1902264403180950a9217bc5f2837c812b03d456d4063800602bc06c80ed0142003407e80630d9a1b3c223843f044a088c039911102e203241d08127012a251c72e406381421ea44aa8b5701ae02ec33580c500c61c1403240d7801a040406b40cf9c12033a06cc0ed0142003436b80fd013a02bc3d4895f1902264406c81b512aa13c4254843c81b3000c050800d08e203643678223074103664aa8b8917d6255c625800d01fe20d406c40ff95b624d45dd406594fa019456840c581423ed205dc7a912be32044c8895517d60a2406280ba81fb000c1a280f7063e1b3207bc0a103f502be00680a1015d03b605080ed03f503d62548b2481db000c36691250d9d02be05c81fa8143028405740e99ba6000a057cafd014200343b986d70c7a1ea44aa809d04722bca056c34f057e05b2050c003001a028405680071e7e1fe40b2853f0f52255c4aa8c4b17d602bc6e98e65147a01cc89580e90e421f242f28f650c6a03b42f78fc70fbd03b60018dd31cca01cc0f58f3f0ff2059405b83471a8600641638db681d3000c6e98e6500e636448b081eb0ff209b446886cf0ea6088c17c81690346053c1a740af8006003405080ad000e1fe40b287a912ae312c4aa8beb015e3cfc1be85e5147a030c21080b68187350c4688db905a60b1c16480730032139429740b78ff2079415f81de815f3cfc3fc81650ec20274136872112361f240f585e50bde077c56d8751158502b6050800d015a020600187f902ca01f41a281750102399412d40ad8ff20594073818512d20e040018345199a01f406182fd04fa3a5c13d402d805a1ea2050c0a1015a02bc05b40df884a0c0205bc7a912aa2fac1018a14815b0284069800d015a1ea44ab8c4b1dea1c8457e87611ce626fc3ca8793059614ec1438f5e815f0284006863d15f902b605080d3001a2bf400187610c1639cc4df824508d638640478493091e15ca050c003001a028406f80070f5225544af8beb171213c4640899101d202dc05d80c5015a02bc59940ad8ec2062c779873117a614d405686e9091e07fa062c7a9018a02be03280af159103a600180a1001a037c00384710c7a035c4038c571cca1bac46e85dd1b2242ec3c087850861035e3d489551712255c625800d06fa0614191903d1d42035c07f83f481bf037c0258047800601f406f813b068a333451e81d5008d039e0018345199a39cc631807b08d6038e021827c81bf000c1a28ccd08e2031a06bca75193e29ba063c00318ae0ca2050c003001a02e405080070dde1ea44aa895f17d62e242788c81132202dc05d80c500ca003405c80a115961c3454240c58f5225545c48beb12ae312c5968b2f158a269c6c386d50af6383c1e0865d047a0c4a05dca7514ce2fc453840b794d23fd455e8add0fb6342470f875308a61bb42bf40a1800602e403783811b2225a429d8721030a1d841fc406f800601f41a28ccd01723c7c6318229051a090a030c54917c900e600186091b9a0dcc39083811a8200f201ac035009500b64ab8c4b009d00360068afb123200360068162801f000c1a28e2100c217d2006c31b001a003c01680390f52255406c8beb07820ef201cc02d0072003c006831b1ace01bc3d4895717fa02a42548b61166a0a6c592406f80060d1471085f500e202dc13b40618e720182016c09d0636003c0168fbd07cd00b601c800f005a07ac3d4895517d60274001806d068a418c1df91551b460a62016c0031ace0c6c006800f007217d4876802d00de302c8159063078a1ea44ab8bfd189602a4599864d16ce086c591406f86b609da030ceaf000500e6007800d0f5225544af8c7917d6320401c83b9050a0d94000801e807300343d4895517d6003c04e902b1e261be4788400f801a0c6c6b386b30ee6003c03080a106ce01bc3d4895712aa2ff46258b89015202ec2f78c61177621ac01c855e80df018405280da80d3000c037806d03d60e9c03440a987de26b2052c00301ca0d1401f8a3d014a01bc1d39161101610fc7a1846709350296001803f147a03943fc874d0bea09b419e8447058e126c5e982c48143000c6b387a912aa2fac048814f0ea602840f583a701e2187c261857508860f0c08140a18ff2028422581528143000c3a68c770da6089460080730aea14f404784e909620bc2048c0030ff20d140728e210e9a17d4225861b18ee15d4274808f09561b4c7a182fb080a100c0f280d680c31ea44ab895518f22ff45f584f1076e0ee41e087d900c2024401a80da8123012c1b391071fce30bc00f40619592267400f403580060d14710871a801f359c006831b01b6120401a87f9083214fc00787a912aa2fac80283eb15321d3438082b11eca18d47ec400f80c2003a01acd6701b61ea44aa8beb171200d402582a11ffe1c0436e8a51150900d606d803508923ffc5e983ba810f01dc00182a703d60e9c07881a30aea))) (q (q (ReplayFast.packedGroup 6 0x85c07084410e7e1b32003c00703f500460018351072a0f3440c828f08060784008837f07560a5417f802101c100663e08008800f04cc001800700fa359a006c295001300340048032801b000c004800d065a008c00c803900de38740178a05007e012401e805104ee09c438980470c8e17bc61b8cfd1a0a2a64065842519f6266a023c003013a0d348b78059008e3d0c13e8d790199016618e800280a300f401f8009081d0126546834114dd00fe001800d001200e470e8a3d0032008c07980a70bea00f4067813b04ee111c6fc403d8072003400483ed005d00e6001800900be006401e8009001a0cb401c841b007e09dc023c53108de111c098403f801a0cb401c841b0132367400c8009007e011c13b87130db62a62023c03d169e2cd41728277199611bc80b403f972609da01ec0030bea01b482d40398012009e0138e151c0d00be53e83411535008e0048277000600340048019017238541af8a96803307ec004c00d005e2dd4001802f0032003419680231c3a001c01c823f03da011c074860900121d9c6a1803d0a7a1cfc1c286cd03a211040e580e101b900f600181ed101601cc36380eb01b900263fc80090a7a1cfc3c940098012000a01cc003005e003470e800713e2016400c832d004600fc01c81ab085204cc07486090e9a01cc3668ccb0882038401e815b06c20fe201cc003001a0cb409980e90c12021c12f80391b2201cc4b3803d03ce2fac6a080d1077e0eda011c003005e00341968e1d000e27c402c80230ff207b42d480488047000c017800d1c3a001c00c804701d201ac060905b0e7e0bc40114047800600340178e1d000e04ca017c003003200341968047222a014403180e90c1201a44f8802f0a4e08440fe81e303b603743a683cb00e500be00186090ece0f7c372802f064901a600186090a7e16fc03d90d703c6044c070815480a3000c00c800d008e0cb4028911501a6018c074898100d227c402e874d073a1b2c075815b07b606aa034c003065a26040748789222a399465a8c6300f605341238527022606fc1c082fb05960efc0aa8203075e447a031c0470aa22a22028c003008e0064006832d222a3ae415c83df1b42045c6278062808f000c00c800d065a011c3fc80e50192014404180e9010201a4039874d070a1e4c0e8876701da350a041c019001a0cb402380c90106042c51e81330006039c061809707aa09f44058043087611ac0d640518032011c03a80910265012e48d8094808f0064049800d065a02dc023804b01820bc4001805101d203643a6873f073a0e9c28d91611336034487583d510f642dc1164047816e006402381328107020c00c40b7800600341968e21016e097c2fa40b78032019409940938032003419680c8810701f40994019803224a2037c2a9068239da02cc663066e39da00cc003001a016406d8019014a359a02ac2bd07ad01260ac811500920b1c2058409070236441df805505d1006600c800300b2003200cc0191ace00d406d40198006003400c80599c3a001c06d403f95260cdc56440198006003419680191ace020c01f8a050d820bc43988dc101b500fe01f80da8033359c04980da801b006402c8019001a01bc060809e80eb1fe40b2406f803201d2032c003068a01f4377806f021628f46c8807b18c63a94071405d81a63b9412e401980ba006403280c50019006604e801915f9017602e8276815b000c2258d91088603c42b5808f00e6088c13482fd07fe0ff42a140a180060d442da8cbc8033017400c827680832c1438b8a8c8033003402e806501ea030406b82f1000602b43a681eb0ff20e9c074834f0ed2010405089f1017602dc1a38019058e101c1df81df0c6a31c206bc00d00ca03d43b986d70f52255c5fe80d7006e00b404680618e42018206bc0f50f52255c62580df01ae1f2206fc05d01ea003403287a912ae2ff406087210d9a008c06f40f5801a017403280c105e2021a056c6cd1ef602b2057c281163102861598e8b014202b411681710e99010602080ae81af019402e800d12aa2e245f5895718960c8c06b83e1071d035e00190610f960e041a280d701b20e747f280d10e2e0efc6508a928047000c06c86cd1ef61da462b83291d16063c4e18023002a0b3411640d9800603a41a2843500061b347bd876900a2035c06c899b21d608b484b866701db072c13e40d980061b346c88ccb08820fe43b380e31a85035e00183450193315c20f405180060d144f880510836315c0d540ad8d9a03a43fc88d1057e079405684dd00e5031606082f0810f000c12f8d9101d201cc07884c3010e0b6c2ba82ff0ae2110c1a881710166032462b858f06510306074818b02c2182a05dc0030ff20d4406081ed058e0b241a384050032072415f815103a203ac83740af80060d1407281d1057e0af465440a18ff23a2c25d853d09b61a8c0f288d08083000c15987f9068a039435181e51a8601040b9880b054a2572020ce3d0081025600183451c421d843fc823f01ca042c7e082071eaa09bc039808f09621c7a046c2b5163900de2f7803680cb0174099402980060194014861b1b2100a600187610ff216740328c010592081c1348681005211dc2c940658ec216742b78c450e3e14d43054063800625444dd8245011a03847c8405d814200cc00680f70172017403187210142) (ReplayFast.packedGroup 6 0x1400080f3002a050400280010006002c05a815d014e02742f5863b002e02242a481a1003624841c088f31756037200bc0c500250056002800101e605040028013014e037c22a8c54802700140fd400d801600041ae806680170014000811a800b0004009800501d2002c0c580a30c15001600081410002013409a80010016000400680170156001401081230322005403c808b006100563fc80130ec209b439a8e17012100160008003002e00540fc815d004202ac0028123011200342f78549009a1dcc05e8019053e37dc0dc83c710e2247c4bc805a802f00040268013002e3cfc09a401780060004002800d009a0054044815d003e008c05a400580020134009800b0ec21c8400287f904da04d2002c0010006001c010800b009a1ca43958123002a022400685ef0a92004c36b877302ba18ec00c8005016a23cc31e80ab002e08e41b1896700ad008e0278ca7174d008600081410002004c00580e70271007e000807f0025005e00080030a8e17e409181970076074c5f840158002002c009826100020dec0008141000206440cb801500f2005c091801f0156022c1cd401f802e007c3fc801500420bc42ce80c1002601d448d80288043167415982a70482115c60786a0802f007c00a801300c60324035810b012e023c00b804b05e1005e0728013054e005c1e98f4300aa1d9c23a82e30a29005e0098063019201a40668017171a072c058401f80020504000819102ba065c00a8079009a007c091803b001a000c0038335078218ec500897b12f2225c625831119e615ec6c38e0f046203ec10f826308fe1324296401f80020644026801300ca0f2200ac001028200040018015024602640cb80e302ba00bc02c800d0bd618ec50089791896035c3e640158002038c0ae802f00b2004c06780c3012e367401e88270106393407583270156114c4ea40138002002c3e080010282000400580010322019c00f8001002600340108023002a1cc40558647011215240cb80a51cca370406881230076024c03983c101a60244196880d00f1008e000800b0002004c0c8800d0042019c00a8085003d00560008003000e057404485ef17a6109400a84c080430004009819100ce002c3988caf003f1c0c05a40198002000c003804d174e0056479801e8027000411a40118002002a006c0010735001e000814a800702fc000c011000e00640008003222a1ea44ab8bfd18960034004c5ef00c21f22001c0070032004c0128e1d000200241b187a912ae257c5fe8c4b1902264400685ef10d6000c43240018002004c17340018002008400380151c3a1dcc00483630f52255c4af8bfd189632044c8800d0bde152421b88651776157c43580d50101008600980408003006400080e91cca01cc0bc8015001a008479f801306ce001c70e800906c61ea44ab895517fa312c27880a901ee17bc2af802710d5008600380151c3a1dcc009800100321b5c01680370f521c844ab808d0d9a2ff443f40158032000407487730026001c36b8009004a03f414a91150f52255c5fe8c4b0042005401187c90e421b3404d8425034a1304057402380260e42010c0210032004c0128009000e445414a80e9005a1c8402e4021800e00640008013004a445400480fd0f52255c625829501d2399403d8c6300fa01cc1ec816b02ee00cc67c80ed041636bc04f848f09221c840d8804e802700640008007001202e413b825f004201f402380230026069a011c0090002006405c827704be01f4010804700c602da00cc0190231000e3e484c103120202000c163125200046b38009001a008c2f785490032000c1b187a91a46255c077802b01aa2ff462584c10f9a009e04087c880030004494402180be01da000cd67000e002401380db020a39e40108035052a006470e87a912be03bc640800101e1005607485d502ea0f6408f80530cb602ec1958cc1002a18ac02881768027002401f80b9000e097c3e080e900e6004c02f831900921b2c2b985750c3e02ca001c32d000e021c004803f008e3874037898f1fbe000a05bc0b904662a22012c009007e001c031806f01ba021c0128ca4802700fc074825f00e6017c06c806f018e3a2c106801302de02da07ec76102fa2f4c11786e481ef001c58c8a6f18422b0a07ac59d01820942040c4d1010103c663c801e81df001c53d40d78702011a041c0c301ae020c12282288007064c00140ed841e000a075c29900050396072800281c708fc0014005800a13fa070cef10005004e009800281bf17d400140dd9336000a06cc4c30005035e086800281a7458400140d184ce000a067c1a9000503364058002819709f400140c5a2e2000a047c08f0005030e7ca800281833a6400140bb8ed2000a05bc39f0005027e7ce80028133406c00140979eaa000a04acf770005024e6c880028123416c0014087940a000a041c9bb0005020600284a480fb261c001406f9032000a036c609000501ae710800280d330a40014063868a000a02fc0f100050166077800280a30bdc00140498606000a023c2ff000500fe1ca8002807b0e940014039844a000a019c223000500be1a88002800f001c2fd800880472a343808b2080432a4c3808b4a8023006404f400780060024003801102f6017a008c003000e0024079801100bd001e001800706a200244c6839505fe)) (q (ReplayFast.packedGroup 3 0x16000800d000a004c0c880b9014201e404580ab01ea01c401c80e10e76025447a80ac8013000c0058001000e048c0cb815d013a17ac31d8a0112f625e44bf88f31896248c0048d2f01690026000800d0006004c05c80090111001e00081410002002c0068015002e02d40078089003202ac2a3813d013a001c3a9876b008a03e4065400780020064055809d0112065c006800b0006001c2f7854700262fbc372801d08a6086c6ef8de680330034031841f0ed611e4084400f801e004a00bc0010006003400980b9013a059c04485490bde02ac0a0806300da005c3a9916c802f00343728ded08de11ac02180ca802b) (ReplayFast.packedGroup 1 0x443e08001028200040038009013a065c09180050782000c005800103221c5405a40038002000c04485ef0a92004c00680ab17de22fa006cf3f0019)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1084 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h44 h52 h53 h58 h59 h63 h64 h84 h122 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3317,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z804 1),Z3962,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1634,Z2346⟩,⟨⟨(R u7 Z295 7),Z3524,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1076 6),Z4030,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1799,Z2463⟩,⟨⟨Z481,Z3724,Z481,Z481⟩,⟨(R (R Z1319 u89 89) u122 122),(R Z4099 u32 32),(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z1979,(R u52 Z2656 52)⟩,⟨⟨(R u6 Z642 6),Z3886,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1481,(R (R Z2191 u44 44) u59 59),Z2887⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3351,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z878,Z3980,Z878,Z878⟩,(R u65 Z1679 65),Z2369⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3583,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1124 7),Z4048,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1851 u116 116),Z2484⟩,⟨⟨Z521,Z3760,Z521,Z521⟩,⟨Z1365,Z4117,Z1365,Z1365⟩,Z2023,Z2753⟩,⟨⟨(R u70 Z679 70),Z3911,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1516,Z2252,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3415,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z935,Z3996,Z935,Z935⟩,Z1725,Z2389⟩,⟨⟨(R u1 Z386 1),Z3635,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1176,Z4065,Z1176,Z1176⟩,(R u6 Z1909 6),(R u52 Z2553 52)⟩,⟨⟨Z555,Z3824,Z555,Z555⟩,⟨Z1395,(R Z4135 u53 53),Z1395,Z1395⟩,Z2059,Z2792⟩,⟨⟨(R u71 Z721 71),Z3927,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u63 Z1547 63),Z2268,(R u125 (R u121 Z3149 121) 125)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3470,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1025 u5 5),Z4012,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1768,(R Z2429 u127 127)⟩,⟨⟨Z450,Z3675,Z450,Z450⟩,⟨Z1274,Z4082,Z1274,Z1274⟩,(R u70 Z1947 70),(R Z2620 u59 59)⟩,⟨⟨Z596,Z3864,Z596,Z596⟩,⟨(R Z1427 u84 84),Z4154,(R Z1427 u84 84),(R Z1427 u84 84)⟩,(R (R Z2140 u44 44) u58 58),Z2833⟩,⟨⟨Z771,(R Z3946 u84 84),Z771,Z771⟩,(R Z1585 u127 127),(R u125 Z2305 125),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3321,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z821 65),Z3966,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1638,Z2353⟩,⟨⟨(R u71 Z301 71),Z3564,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1089 70),(R (R Z4035 u32 32) u84 84),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u52 Z1811 52),Z2467⟩,⟨⟨Z495,Z3739,Z495,Z495⟩,⟨Z1328,Z4104,Z1328,Z1328⟩,(R u71 Z1994 71),(R u52 Z2660 52)⟩,⟨⟨(R u6 Z650 6),Z3899,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1490,(R Z2196 u59 59),Z2894⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3375,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z894 u84 84),Z3984,(R Z894 u84 84),(R Z894 u84 84)⟩,Z1698,Z2376⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3593,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1130 7),Z4052,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R (R Z1878 u5 5) u53 53),(R u57 Z2490 57)⟩,⟨⟨Z526,Z3769,Z526,Z526⟩,⟨(R Z1373 u123 123),Z4121,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z2034,Z2770⟩,⟨⟨(R u7 Z691 7),Z3915,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1520,Z2256,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z161,Z3425,Z161,Z161⟩,⟨(R Z945 u84 84),Z4000,(R Z945 u84 84),(R Z945 u84 84)⟩,Z1733,(R u63 Z2396 63)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3644,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1204,Z4069,Z1204,Z1204⟩,(R u6 Z1918 6),(R Z2566 u58 58)⟩,⟨⟨Z565,Z3833,Z565,Z565⟩,⟨Z1405,Z4140,Z1405,Z1405⟩,(R u57 Z2070 57),Z2797⟩,⟨⟨(R u71 Z729 71),Z3931,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u63 Z1553 63),Z2272,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3488,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1037,Z4018,Z1037,Z1037⟩,Z1774,(R Z2434 u127 127)⟩,⟨⟨Z457,Z3690,Z457,Z457⟩,⟨Z1290,Z4086,Z1290,Z1290⟩,Z1952,(R (R Z2643 u113 113) u116 116)⟩,⟨⟨Z607,Z3874,Z607,Z607⟩,⟨Z1431,(R Z4159 u53 53),Z1431,Z1431⟩,Z2154,Z2839⟩,⟨⟨Z778,Z3950,Z778,Z778⟩,Z1617,Z2331,Z3302⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3327,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z845,(R Z3970 u53 53),Z845,Z845⟩,(R u1 Z1649 1),Z2358⟩,⟨⟨(R u71 Z309 71),Z3570,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1099 70),(R Z4039 u84 84),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1827,Z2472⟩,⟨⟨Z504,Z3747,Z504,Z504⟩,⟨(R Z1344 u59 59),(R Z4108 u53 53),(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u71 Z2003 71),(R u52 Z2664 52)⟩,⟨⟨(R u70 Z664 70),Z3903,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1502 u32 32),Z2214,Z2901⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3382,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z900,Z3988,Z900,Z900⟩,Z1710,Z2380⟩,⟨⟨(R u1 Z370 1),Z3603,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1146 71),Z4056,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1884,(R Z2511 u53 53)⟩,⟨⟨Z532,Z3778,Z532,Z532⟩,⟨Z1378,Z4126,Z1378,Z1378⟩,Z2039,Z2780⟩,⟨⟨(R u7 Z700 7),Z3919,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1526,Z2260,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3434,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u52 Z955 52),Z4004,(R u52 Z955 52),(R u52 Z955 52)⟩,Z1744,Z2404⟩,⟨⟨Z431,Z3653,Z431,Z431⟩,⟨(R u57 Z1223 57),Z4073,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1924 6),(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨Z574,Z3841,Z574,Z574⟩,⟨Z1413,Z4144,Z1413,Z1413⟩,(R u57 Z2078 57),Z2804⟩,⟨⟨Z739,Z3935,Z739,Z739⟩,Z1563,Z2276,(R u125 Z3193 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3500,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1053 u69 69),Z4022,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1780,Z2444⟩,⟨⟨Z466,Z3708,Z466,Z466⟩,⟨(R Z1294 u58 58),(R Z4091 u32 32),(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u7 Z1967 7),(R u52 Z2648 52)⟩,⟨⟨Z613,Z3878,Z613,Z613⟩,⟨Z1442,Z4165,Z1442,Z1442⟩,(R (R Z2166 u105 105) u122 122),(R Z2858 u127 127)⟩,⟨⟨Z787,(R Z3954 u32 32),Z787,Z787⟩,Z1622,Z2336,Z3306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3335,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z860,Z3974,Z860,Z860⟩,(R u1 Z1656 1),Z2362⟩,⟨⟨(R u71 Z313 71),Z3578,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1105,(R (R Z4043 u53 53) u84 84),Z1105,Z1105⟩,Z1847,Z2476⟩,⟨⟨Z512,Z3756,Z512,Z512⟩,⟨(R Z1348 u59 59),Z4113,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z2016,(R u125 Z2728 125)⟩,⟨⟨(R u70 Z673 70),Z3907,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1510,(R Z2221 u123 123),Z2909⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3388,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z913,Z3992,Z913,Z913⟩,Z1718,Z2384⟩,⟨⟨(R u1 Z379 1),Z3613,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1153 71),Z4060,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1900 u69 69),(R u52 Z2545 52)⟩,⟨⟨(R Z551 u44 44),Z3816,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1385,Z4130,Z1385,Z1385⟩,Z2048,Z2785⟩,⟨⟨(R u7 Z706 7),Z3923,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1531,Z2264,(R u125 (R u121 Z3136 121) 125)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3443,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u52 Z969 52),Z4008,(R u52 Z969 52),(R u52 Z969 52)⟩,Z1751,Z2413⟩,⟨⟨Z440,Z3663,Z440,Z440⟩,⟨(R u57 Z1231 57),Z4078,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u70 Z1938 70),(R u52 Z2595 52)⟩,⟨⟨Z578,Z3860,Z578,Z578⟩,⟨(R Z1422 u84 84),Z4149,(R Z1422 u84 84),(R Z1422 u84 84)⟩,Z2117,(R u63 Z2815 63)⟩,⟨⟨(R Z763 u32 32),Z3942,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1572,(R Z2299 u61 61),(R u63 Z3231 63)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3517,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1065 6),Z4026,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1789,(R Z2459 u64 64)⟩,⟨⟨Z474,Z3716,Z474,Z474⟩,⟨Z1309,(R Z4095 u32 32),Z1309,Z1309⟩,(R u7 Z1974 7),(R u52 Z2652 52)⟩,⟨⟨Z633,Z3882,Z633,Z633⟩,(R Z1453 u61 61),Z2170,(R u52 Z2865 52)⟩,⟨⟨Z792,Z3958,Z792,Z792⟩,Z1628,Z2341,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3318,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z808 1),Z3963,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1635,Z2348⟩,⟨⟨(R u7 Z296 7),Z3545,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1077 6),(R Z4032 u84 84),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1800,Z2464⟩,⟨⟨Z484,Z3733,Z484,Z484⟩,⟨(R (R Z1320 u89 89) u122 122),(R Z4100 u32 32),(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u71 Z1988 71),(R u52 Z2657 52)⟩,⟨⟨(R u6 Z644 6),Z3895,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1486,(R (R Z2193 u44 44) u59 59),Z2888⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3353,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z880,(R Z3981 u84 84),Z880,Z880⟩,(R (R Z1687 u105 105) u113 113),Z2371⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3585,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1126 7),Z4049,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1857,Z2485⟩,⟨⟨Z522,Z3762,Z522,Z522⟩,⟨(R (R Z1370 u89 89) u123 123),(R Z4118 u53 53),(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z2025,Z2764⟩,⟨⟨Z682,Z3912,Z682,Z682⟩,Z1517,Z2253,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3417,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z937,Z3997,Z937,Z937⟩,Z1727,(R u63 Z2390 63)⟩,⟨⟨(R u65 Z396 65),Z3639,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1184 u32 32),Z4066,(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R u6 Z1912 6),(R u52 Z2554 52)⟩,⟨⟨Z558,Z3825,Z558,Z558⟩,⟨(R Z1400 u32 32),Z4136,(R Z1400 u32 32),(R Z1400 u32 32)⟩,Z2060,Z2793⟩,⟨⟨(R u71 Z723 71),Z3928,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u63 Z1549 63),Z2269,(R u125 (R u121 Z3150 121) 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3472,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R (R Z1027 u5 5) u53 53),(R Z4015 u84 84),(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1769,(R Z2431 u127 127)⟩,⟨⟨Z451,Z3677,Z451,Z451⟩,⟨Z1275,Z4083,Z1275,Z1275⟩,(R u70 Z1949 70),Z2639⟩,⟨⟨Z599,Z3866,Z599,Z599⟩,⟨Z1428,Z4155,Z1428,Z1428⟩,(R (R Z2141 u44 44) u58 58),Z2835⟩,⟨⟨Z772,Z3947,Z772,Z772⟩,(R Z1586 u127 127),(R Z2324 u105 105),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3322,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z824 65),Z3967,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1639,Z2354⟩,⟨⟨(R u71 Z302 71),Z3566,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1093 70),(R Z4036 u84 84),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1812,Z2468⟩,⟨⟨Z496,Z3742,Z496,Z496⟩,⟨Z1330,Z4105,Z1330,Z1330⟩,(R u71 Z1997 71),(R u52 Z2661 52)⟩,⟨⟨(R u6 Z651 6),Z3900,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1491,Z2201,Z2895⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3376,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z895 u84 84),Z3985,(R Z895 u84 84),(R Z895 u84 84)⟩,Z1701,Z2377⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3595,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1139 71),Z4053,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1879,(R u57 Z2496 57)⟩,⟨⟨Z527,Z3771,Z527,Z527⟩,⟨(R (R Z1374 u89 89) u123 123),Z4123,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z2035,Z2771⟩,⟨⟨(R u7 Z694 7),Z3916,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1522,Z2257,Z3097⟩⟩,⟨⟨⟨Z163,Z3427,Z163,Z163⟩,⟨(R Z947 u84 84),Z4001,(R Z947 u84 84),(R Z947 u84 84)⟩,Z1736,(R u63 Z2398 63)⟩,⟨⟨Z421,Z3645,Z421,Z421⟩,⟨(R Z1210 u84 84),Z4070,(R Z1210 u84 84),(R Z1210 u84 84)⟩,(R u6 Z1920 6),Z2586⟩,⟨⟨Z566,Z3835,Z566,Z566⟩,⟨Z1407,Z4141,Z1407,Z1407⟩,(R u57 Z2072 57),Z2800⟩,⟨⟨(R u71 Z730 71),Z3932,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1555 u32 32),Z2273,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3489,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1045,(R Z4019 u32 32),Z1045,Z1045⟩,Z1775,Z2435⟩,⟨⟨Z459,Z3692,Z459,Z459⟩,⟨(R Z1291 u58 58),Z4087,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1958,(R (R (R Z2644 u113 113) u116 116) u123 123)⟩,⟨⟨Z609,Z3875,Z609,Z609⟩,⟨Z1434,(R Z4160 u53 53),Z1434,Z1434⟩,Z2158,Z2844⟩,⟨⟨Z781,Z3951,Z781,Z781⟩,Z1618,Z2332,Z3303⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3328,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z847,Z3971,Z847,Z847⟩,(R u1 Z1650 1),Z2359⟩,⟨⟨(R u71 Z310 71),Z3572,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1100 70),(R Z4040 u84 84),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1830,Z2473⟩,⟨⟨Z506,Z3749,Z506,Z506⟩,⟨(R Z1345 u59 59),Z4109,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u71 Z2004 71),(R u52 Z2665 52)⟩,⟨⟨(R u70 Z667 70),Z3904,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1505 u32 32),(R (R Z2217 u105 105) u123 123),(R Z2906 u116 116)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3384,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z902,(R Z3989 u32 32),Z902,Z902⟩,Z1715,Z2381⟩,⟨⟨(R u1 Z373 1),Z3606,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1148 71),Z4057,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1886,Z2541⟩,⟨⟨Z533,Z3787,Z533,Z533⟩,⟨Z1379,(R Z4127 u53 53),Z1379,Z1379⟩,Z2040,Z2782⟩,⟨⟨(R u7 Z701 7),Z3920,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1528,Z2261,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3437,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u52 Z964 52),(R Z4005 u53 53),(R u52 Z964 52),(R u52 Z964 52)⟩,Z1746,Z2409⟩,⟨⟨Z433,Z3654,Z433,Z433⟩,⟨(R u57 Z1225 57),Z4074,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1925 6),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z575,Z3854,Z575,Z575⟩,⟨Z1414,Z4145,Z1414,Z1414⟩,(R u57 Z2080 57),Z2806⟩,⟨⟨Z746,Z3936,Z746,Z746⟩,Z1565,Z2280,(R u125 Z3194 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3501,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1054 u69 69),Z4023,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1783,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z468,Z3710,Z468,Z468⟩,⟨(R Z1295 u58 58),(R Z4092 u32 32),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u7 Z1968 7),(R u52 Z2649 52)⟩,⟨⟨Z618,Z3879,Z618,Z618⟩,Z1445,(R (R Z2167 u105 105) u122 122),Z2859⟩,⟨⟨Z789,Z3955,Z789,Z789⟩,Z1624,Z2337,Z3307⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3337,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z863,Z3975,Z863,Z863⟩,(R u1 Z1659 1),Z2366⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3579,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1110,(R Z4044 u84 84),Z1110,Z1110⟩,(R Z1848 u116 116),Z2479⟩,⟨⟨Z513,Z3757,Z513,Z513⟩,⟨Z1353,Z4114,Z1353,Z1353⟩,Z2017,(R u125 Z2734 125)⟩,⟨⟨(R u70 Z674 70),Z3908,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1511,(R (R Z2222 u105 105) u123 123),(R Z2910 u116 116)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3390,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z916,Z3993,Z916,Z916⟩,Z1720,(R u63 Z2385 63)⟩,⟨⟨(R u1 Z382 1),Z3620,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u71 Z1155 71),Z4061,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1901 u69 69),Z2547⟩,⟨⟨(R Z552 u44 44),Z3817,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1389,Z4132,Z1389,Z1389⟩,Z2049,Z2786⟩,⟨⟨(R u71 Z714 71),Z3924,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1532,Z2265,(R u125 (R u121 Z3137 121) 125)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3445,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z972,Z4009,Z972,Z972⟩,Z1754,Z2415⟩,⟨⟨Z442,Z3665,Z442,Z442⟩,⟨(R u57 Z1232 57),Z4079,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u70 Z1941 70),(R u52 Z2600 52)⟩,⟨⟨Z579,Z3861,Z579,Z579⟩,⟨(R Z1423 u84 84),Z4150,(R Z1423 u84 84),(R Z1423 u84 84)⟩,Z2124,(R u63 Z2823 63)⟩,⟨⟨Z766,Z3943,Z766,Z766⟩,(R Z1582 u127 127),(R Z2300 u61 61),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3519,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u6 Z1067 6),(R Z4027 u53 53),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1794,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z477,Z3718,Z477,Z477⟩,⟨Z1312,(R Z4096 u32 32),Z1312,Z1312⟩,(R u7 Z1976 7),(R u52 Z2653 52)⟩,⟨⟨(R u6 Z635 6),Z3883,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1454 u61 61),Z2181,(R u52 Z2866 52)⟩,⟨⟨(R u1 Z795 1),Z3959,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1629,Z2342,(R Z3311 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3319,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z811 1),Z3964,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1636,Z2351⟩,⟨⟨(R u7 Z297 7),Z3550,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1084,(R Z4033 u84 84),Z1084,Z1084⟩,(R u52 Z1802 52),Z2465⟩,⟨⟨Z490,Z3735,Z490,Z490⟩,⟨(R Z1321 u122 122),Z4102,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z1991 71),(R u52 Z2658 52)⟩,⟨⟨(R u6 Z647 6),Z3896,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1487,(R (R Z2194 u44 44) u59 59),Z2889⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3372,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z889,(R Z3982 u84 84),Z889,Z889⟩,Z1693,Z2372⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3589,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1127 7),(R Z4050 u32 32),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1863,Z2486⟩,⟨⟨Z524,Z3763,Z524,Z524⟩,⟨(R (R Z1371 u89 89) u123 123),Z4119,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z2028,Z2767⟩,⟨⟨Z686,(R Z3913 u32 32),Z686,Z686⟩,Z1518,Z2254,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3422,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z939,Z3998,Z939,Z939⟩,Z1730,(R u63 Z2392 63)⟩,⟨⟨(R u65 Z399 65),Z3641,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1187 u32 32),Z4067,(R Z1187 u32 32),(R Z1187 u32 32)⟩,(R u6 Z1914 6),(R u52 Z2557 52)⟩,⟨⟨Z560,Z3829,Z560,Z560⟩,⟨Z1402,Z4137,Z1402,Z1402⟩,Z2061,Z2794⟩,⟨⟨(R u71 Z726 71),(R Z3929 u53 53),(R u71 Z726 71),(R u71 Z726 71)⟩,(R u63 Z1550 63),Z2270,(R (R u125 Z3155 125) u127 127)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3475,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1032,Z4016,Z1032,Z1032⟩,Z1772,(R Z2432 u127 127)⟩,⟨⟨Z453,Z3684,Z453,Z453⟩,⟨Z1281,Z4084,Z1281,Z1281⟩,(R u70 Z1950 70),(R (R (R Z2641 u113 113) u116 116) u123 123)⟩,⟨⟨(R Z601 u5 5),Z3868,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1429,Z4156,Z1429,Z1429⟩,(R Z2142 u58 58),Z2836⟩,⟨⟨Z775,Z3948,Z775,Z775⟩,Z1614,Z2329,(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3323,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z830 65),Z3968,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u1 Z1644 1),Z2356⟩,⟨⟨(R u71 Z303 71),Z3568,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1095 70),(R Z4037 u84 84),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1821 u44 44),Z2469⟩,⟨⟨Z500,Z3743,Z500,Z500⟩,⟨Z1334,Z4106,Z1334,Z1334⟩,(R u71 Z2000 71),(R u52 Z2662 52)⟩,⟨⟨(R u6 Z653 6),Z3901,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1499,Z2203,Z2899⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3378,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z897 u84 84),Z3986,(R Z897 u84 84),(R Z897 u84 84)⟩,Z1704,Z2378⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3596,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1142 71),Z4054,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1880,(R u57 Z2497 57)⟩,⟨⟨Z528,Z3773,Z528,Z528⟩,⟨Z1375,Z4124,Z1375,Z1375⟩,Z2036,(R Z2775 u53 53)⟩,⟨⟨(R u7 Z695 7),Z3917,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1523,Z2258,(R (R (R Z3099 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3432,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z949 u84 84),Z4002,(R Z949 u84 84),(R Z949 u84 84)⟩,Z1741,(R u63 Z2399 63)⟩,⟨⟨Z424,Z3651,Z424,Z424⟩,⟨(R Z1212 u84 84),Z4071,(R Z1212 u84 84),(R Z1212 u84 84)⟩,(R u6 Z1921 6),(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨Z568,Z3837,Z568,Z568⟩,⟨Z1408,(R Z4142 u53 53),Z1408,Z1408⟩,(R u57 Z2074 57),Z2801⟩,⟨⟨(R u71 Z732 71),Z3933,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1561,Z2274,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3491,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1048,Z4020,Z1048,Z1048⟩,Z1777,Z2437⟩,⟨⟨Z460,Z3696,Z460,Z460⟩,⟨(R Z1292 u58 58),Z4088,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u7 Z1962 7),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨Z610,Z3876,Z610,Z610⟩,⟨Z1436,Z4162,Z1436,Z1436⟩,Z2161,Z2845⟩,⟨⟨Z784,Z3952,Z784,Z784⟩,Z1619,Z2333,Z3304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3331,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z854,Z3972,Z854,Z854⟩,(R u1 Z1653 1),Z2360⟩,⟨⟨(R u71 Z311 71),Z3574,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1102 70),(R Z4041 u84 84),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1836,Z2474⟩,⟨⟨Z507,Z3750,Z507,Z507⟩,⟨(R Z1346 u59 59),Z4110,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z2005,(R u52 Z2666 52)⟩,⟨⟨(R u70 Z668 70),(R Z3905 u84 84),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1508,(R (R Z2219 u105 105) u123 123),(R Z2907 u116 116)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3385,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z905,(R Z3990 u32 32),Z905,Z905⟩,Z1716,Z2382⟩,⟨⟨(R u1 Z376 1),Z3608,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u71 Z1150 71),(R Z4058 u53 53),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1889,(R u52 Z2542 52)⟩,⟨⟨(R Z549 u44 44),Z3811,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨Z1383,Z4128,Z1383,Z1383⟩,Z2043,Z2783⟩,⟨⟨(R u7 Z703 7),Z3921,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1529,Z2262,(R (R Z3103 u116 116) u123 123)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3439,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u52 Z966 52),(R Z4006 u53 53),(R u52 Z966 52),(R u52 Z966 52)⟩,Z1747,Z2410⟩,⟨⟨Z434,Z3656,Z434,Z434⟩,⟨(R u57 Z1226 57),Z4075,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1926,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z576,Z3858,Z576,Z576⟩,⟨Z1417,Z4147,Z1417,Z1417⟩,(R u57 Z2081 57),(R u63 Z2811 63)⟩,⟨⟨Z752,Z3939,Z752,Z752⟩,Z1566,Z2283,Z3198⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3509,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1057,Z4024,Z1057,Z1057⟩,Z1784,(R Z2457 u44 44)⟩,⟨⟨Z469,Z3713,Z469,Z469⟩,⟨Z1306,(R Z4093 u32 32),Z1306,Z1306⟩,(R u7 Z1971 7),(R u52 Z2650 52)⟩,⟨⟨Z619,Z3880,Z619,Z619⟩,(R Z1450 u61 61),(R (R Z2168 u105 105) u122 122),(R u52 Z2860 52)⟩,⟨⟨Z790,Z3956,Z790,Z790⟩,Z1625,Z2339,Z3308⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3339,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z868,Z3976,Z868,Z868⟩,(R u65 Z1670 65),Z2367⟩,⟨⟨Z315,Z3581,Z315,Z315⟩,⟨(R u7 Z1120 7),(R Z4045 u84 84),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1849 u116 116),Z2482⟩,⟨⟨Z516,Z3758,Z516,Z516⟩,⟨Z1354,Z4115,Z1354,Z1354⟩,Z2019,(R u125 Z2735 125)⟩,⟨⟨(R u70 Z676 70),Z3909,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1512,Z2250,(R Z2911 u116 116)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3412,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z921,Z3994,Z921,Z921⟩,Z1721,Z2387⟩,⟨⟨(R u1 Z383 1),Z3632,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u71 Z1156 71),Z4063,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1904 u69 69),Z2548⟩,⟨⟨(R Z553 u44 44),Z3818,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1390,Z4133,Z1390,Z1390⟩,Z2051,Z2790⟩,⟨⟨(R u71 Z717 71),Z3925,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1533,Z2266,(R u125 (R u121 Z3138 121) 125)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3446,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1009,Z4010,Z1009,Z1009⟩,Z1760,Z2419⟩,⟨⟨Z443,Z3666,Z443,Z443⟩,⟨(R u57 Z1234 57),Z4080,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1944 70),(R u52 Z2601 52)⟩,⟨⟨Z580,Z3862,Z580,Z580⟩,⟨(R Z1425 u84 84),Z4151,(R Z1425 u84 84),(R Z1425 u84 84)⟩,Z2135,(R u63 Z2824 63)⟩,⟨⟨Z768,Z3944,Z768,Z768⟩,(R Z1583 u127 127),(R Z2301 u61 61),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3521,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u6 Z1069 6),Z4028,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1795,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z478,Z3719,Z478,Z478⟩,⟨(R (R Z1317 u89 89) u122 122),(R (R Z4097 u32 32) u53 53),(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u7 Z1977 7),(R u52 Z2654 52)⟩,⟨⟨(R u6 Z638 6),Z3884,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u125 Z1458 125),Z2183,(R u52 Z2871 52)⟩,⟨⟨(R u1 Z798 1),Z3960,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1630,Z2343,(R Z3313 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3320,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z814,Z3965,Z814,Z814⟩,Z1637,Z2352⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3563,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1086 70),(R Z4034 u84 84),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1803,Z2466⟩,⟨⟨Z493,Z3737,Z493,Z493⟩,⟨Z1322,Z4103,Z1322,Z1322⟩,(R u71 Z1993 71),(R u52 Z2659 52)⟩,⟨⟨(R u6 Z648 6),Z3897,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1488,(R (R Z2195 u44 44) u59 59),Z2893⟩⟩,⟨⟨⟨Z35,Z3373,Z35,Z35⟩,⟨(R Z892 u84 84),Z3983,(R Z892 u84 84),(R Z892 u84 84)⟩,Z1694,Z2374⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3591,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1129 7),Z4051,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R (R Z1875 u5 5) u53 53),Z2487⟩,⟨⟨Z525,Z3767,Z525,Z525⟩,⟨(R (R Z1372 u89 89) u123 123),Z4120,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,Z2033,Z2768⟩,⟨⟨(R u7 Z688 7),(R Z3914 u32 32),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1519,Z2255,Z3052⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3424,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z942,Z3999,Z942,Z942⟩,Z1731,(R u63 Z2394 63)⟩,⟨⟨(R u65 Z405 65),Z3642,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1198,Z4068,Z1198,Z1198⟩,(R u6 Z1915 6),Z2560⟩,⟨⟨Z564,Z3830,Z564,Z564⟩,⟨Z1404,Z4138,Z1404,Z1404⟩,(R u57 Z2067 57),Z2796⟩,⟨⟨(R u71 Z727 71),(R Z3930 u53 53),(R u71 Z727 71),(R u71 Z727 71)⟩,(R u63 Z1552 63),Z2271,Z3158⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3477,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1035,Z4017,Z1035,Z1035⟩,Z1773,(R Z2433 u127 127)⟩,⟨⟨Z454,Z3689,Z454,Z454⟩,⟨Z1286,(R Z4085 u53 53),Z1286,Z1286⟩,(R u70 Z1951 70),(R (R (R Z2642 u113 113) u116 116) u123 123)⟩,⟨⟨(R Z602 u5 5),Z3873,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1430,(R Z4158 u53 53),Z1430,Z1430⟩,(R (R Z2143 u44 44) u58 58),Z2838⟩,⟨⟨Z777,Z3949,Z777,Z777⟩,Z1615,Z2330,Z3301⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3324,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z840 u89 89) u113 113),(R Z3969 u53 53),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u1 Z1647 1),Z2357⟩,⟨⟨(R u71 Z308 71),Z3569,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1097 70),(R Z4038 u84 84),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1826,Z2470⟩,⟨⟨Z503,Z3746,Z503,Z503⟩,⟨Z1339,Z4107,Z1339,Z1339⟩,(R u71 Z2002 71),(R u52 Z2663 52)⟩,⟨⟨(R u70 Z661 70),Z3902,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1500,Z2205,Z2900⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3380,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z898,Z3987,Z898,Z898⟩,Z1707,Z2379⟩,⟨⟨Z368,Z3602,Z368,Z368⟩,⟨(R u71 Z1144 71),Z4055,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1883,(R u57 Z2503 57)⟩,⟨⟨Z530,Z3776,Z530,Z530⟩,⟨Z1377,Z4125,Z1377,Z1377⟩,Z2038,(R Z2776 u53 53)⟩,⟨⟨(R u7 Z697 7),Z3918,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1525,Z2259,(R (R (R Z3100 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3433,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z954,Z4003,Z954,Z954⟩,Z1742,(R u63 Z2401 63)⟩,⟨⟨Z425,Z3652,Z425,Z425⟩,⟨(R u57 Z1220 57),(R Z4072 u53 53),(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u6 Z1923 6),(R (R (R Z2589 u113 113) u116 116) u122 122)⟩,⟨⟨Z570,Z3840,Z570,Z570⟩,⟨Z1411,Z4143,Z1411,Z1411⟩,(R u57 Z2076 57),Z2803⟩,⟨⟨Z735,Z3934,Z735,Z735⟩,Z1562,Z2275,(R u125 Z3186 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3495,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1051 u69 69),Z4021,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1778,Z2439⟩,⟨⟨Z463,Z3707,Z463,Z463⟩,⟨(R Z1293 u58 58),(R Z4090 u32 32),(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u7 Z1965 7),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z612,Z3877,Z612,Z612⟩,⟨Z1440,Z4163,Z1440,Z1440⟩,(R (R Z2164 u105 105) u122 122),(R Z2856 u127 127)⟩,⟨⟨Z786,(R Z3953 u32 32),Z786,Z786⟩,Z1620,Z2335,Z3305⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3333,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z856,Z3973,Z856,Z856⟩,(R u1 Z1655 1),Z2361⟩,⟨⟨(R u71 Z312 71),Z3575,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1103 70),(R Z4042 u84 84),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1846 u116 116),Z2475⟩,⟨⟨Z510,Z3754,Z510,Z510⟩,⟨(R Z1347 u59 59),Z4111,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z2011,(R u52 Z2667 52)⟩,⟨⟨(R u70 Z670 70),(R Z3906 u84 84),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1509,(R (R Z2220 u105 105) u123 123),(R Z2908 u116 116)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3386,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z907,Z3991,Z907,Z907⟩,Z1717,Z2383⟩,⟨⟨(R u1 Z377 1),Z3610,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u71 Z1152 71),Z4059,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1890,(R u52 Z2544 52)⟩,⟨⟨(R Z550 u44 44),Z3813,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1384,Z4129,Z1384,Z1384⟩,Z2045,Z2784⟩,⟨⟨(R u7 Z704 7),Z3922,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1530,Z2263,(R (R Z3104 u116 116) u122 122)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3441,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u52 Z967 52),Z4007,(R u52 Z967 52),(R u52 Z967 52)⟩,Z1748,Z2412⟩,⟨⟨Z437,Z3661,Z437,Z437⟩,⟨(R u57 Z1229 57),(R Z4077 u32 32),(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u70 Z1935 70),Z2594⟩,⟨⟨Z577,Z3859,Z577,Z577⟩,⟨Z1420,(R Z4148 u53 53),Z1420,Z1420⟩,(R u57 Z2083 57),(R u63 Z2814 63)⟩,⟨⟨(R Z760 u32 32),Z3940,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1571,(R Z2297 u61 61),(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3512,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1063 6),Z4025,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1786,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z472,Z3715,Z472,Z472⟩,⟨Z1307,(R Z4094 u32 32),Z1307,Z1307⟩,(R u7 Z1973 7),(R u52 Z2651 52)⟩,⟨⟨(R Z628 u69 69),Z3881,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1451 u61 61),(R Z2169 u122 122),Z2862⟩,⟨⟨Z791,Z3957,Z791,Z791⟩,Z1627,Z2340,Z3309⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3341,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z876,Z3979,Z876,Z876⟩,(R u65 Z1673 65),Z2368⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3582,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1122 7),(R Z4046 u84 84),(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1850 u116 116),Z2483⟩,⟨⟨Z519,Z3759,Z519,Z519⟩,⟨Z1356,Z4116,Z1356,Z1356⟩,Z2022,(R Z2749 u113 113)⟩,⟨⟨(R u70 Z677 70),Z3910,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1513,Z2251,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3413,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z924,Z3995,Z924,Z924⟩,Z1722,(R u63 Z2388 63)⟩,⟨⟨(R u1 Z385 1),Z3633,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1163,(R Z4064 u32 32),Z1163,Z1163⟩,Z1905,Z2551⟩,⟨⟨Z554,Z3823,Z554,Z554⟩,⟨Z1391,Z4134,Z1391,Z1391⟩,Z2054,Z2791⟩,⟨⟨(R u71 Z720 71),Z3926,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1534,Z2267,(R u125 (R u121 Z3148 121) 125)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3469,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1015,Z4011,Z1015,Z1015⟩,Z1763,Z2421⟩,⟨⟨Z448,Z3670,Z448,Z448⟩,⟨Z1269,Z4081,Z1269,Z1269⟩,(R u70 Z1946 70),Z2606⟩,⟨⟨Z590,Z3863,Z590,Z590⟩,⟨(R Z1426 u84 84),(R Z4153 u53 53),(R Z1426 u84 84),(R Z1426 u84 84)⟩,(R (R Z2138 u44 44) u58 58),(R Z2829 u53 53)⟩,⟨⟨Z769,(R Z3945 u84 84),Z769,Z769⟩,(R Z1584 u127 127),(R Z2302 u61 61),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3522,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u6 Z1073 6),Z4029,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1798,Z2462⟩,⟨⟨Z480,Z3722,Z480,Z480⟩,⟨(R (R Z1318 u89 89) u122 122),(R Z4098 u32 32),(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u7 Z1978 7),(R u52 Z2655 52)⟩,⟨⟨(R u6 Z641 6),Z3885,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1475 u89 89),Z2185,(R Z2883 u64 64)⟩,⟨⟨(R u1 Z802 1),Z3961,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1631,Z2345,(R Z3314 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)

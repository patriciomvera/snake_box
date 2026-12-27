import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2464491 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 17249018089) (lf 286739) (lf 286739)) (node (lf 128104984289445) (lf 119861129461846) (lf 128104984289445) (lf 128104984289445)) (lf 141300197728417) (lf 1135030266031145116)) (node (node (lf 117108525703317) (lf 3260675) (lf 117108525703317) (lf 117108525703317)) (lf 11879702695) (lf 117661570228418) (lf 6778806339)) (node (node (lf 120409073901723) (lf 3227975) (lf 120409073901723) (lf 120409073901723)) (lf 35737953542169) (lf 7449747535) (lf 1080992018976014504)) (node (node (lf 1008911880453079196) (lf 117659824472116) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 106115557187741) (lf 1761367) (lf 7584211051))) (node (node (node (lf 368669) (lf 16980484285) (lf 368669) (lf 368669)) (node (lf 10994520702001000833058) (lf 128657893703776) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 3615931174303144902723) (lf 52232909938719)) (node (node (lf 118208171532435) (lf 3260687) (lf 118208171532435) (lf 118208171532435)) (lf 62126769446957) (lf 128106595131529) (lf 130307766132901)) (node (node (lf 1286299) (lf 3277151) (lf 1286299) (lf 1286299)) (lf 136902151184553) (lf 16040845519) (lf 130857723322538)) (node (node (lf 29139809902627) (lf 1867876) (lf 29139809902627) (lf 29139809902627)) (lf 9298023808194401697948) (lf 136904298930391) (lf 110621361578709332567638062))) (node (node (node (lf 1204243) (lf 17114718399) (lf 1204243) (lf 1204243)) (node (lf 1417261) (lf 139654083887216) (lf 1417261) (lf 1417261)) (lf 11953940565911115702338) (lf 122610245099727)) (node (node (lf 101715631349911) (lf 3293473) (lf 101715631349911) (lf 101715631349911)) (lf 864788446912544936) (lf 129206509478091) (lf 7584161893)) (node (node (lf 6375858207) (lf 102264782405656) (lf 6375858207) (lf 6375858207)) (lf 279256166205636634) (lf 132505178595529) (lf 62129722662957)) (node (node (lf 125906229436579) (lf 138550948364346) (lf 125906229436579) (lf 125906229436579)) (lf 106115691405471) (lf 9150562459341049888920) (lf 62129722499121))) (node (node (node (lf 46731190509587) (lf 141304224555201) (lf 46731190509587) (lf 46731190509587)) (lf 12684992677) (lf 1630279) (lf 53332622835744)) (node (node (lf 7969822190145161576584) (lf 3162419) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 31339638464533) (lf 7315529805) (lf 66528037642313)) (node (node (lf 53330676293661) (lf 109962437656616) (lf 53330676293661) (lf 53330676293661)) (lf 33539064504365) (lf 5839151123) (lf 139104127639757)) (node (node (lf 11275657378) (lf 123158724870216) (lf 11275657378) (lf 11275657378)) (lf 292768064666533936) (lf 16980386011) (lf 132506789224625)))) (node (node (node (node (lf 1335443) (lf 16712016057) (lf 1335443) (lf 1335443)) (node (lf 128105521225897) (lf 131955757547606) (lf 128105521225897) (lf 128105521225897)) (lf 9445602264933595545760) (lf 1826911)) (node (node (lf 954848893111279762) (lf 3211529) (lf 954848893111279762) (lf 954848893111279762)) (lf 12819226795) (lf 468418346611163204) (lf 811043)) (node (node (lf 981886983952629915) (lf 3244363) (lf 981886983952629915) (lf 981886983952629915)) (lf 66524279119897) (lf 6375989319) (lf 61030211084363)) (node (node (lf 2885984291) (lf 128654940913716) (lf 2885984291) (lf 2885984291)) (lf 139100906021045) (lf 51682885648406) (lf 8523751535))) (node (node (node (lf 1417373) (lf 8523726942) (lf 1417373) (lf 1417373)) (node (lf 129204361732267) (lf 139653010145376) (lf 129204361732267) (lf 129204361732267)) (lf 111063963566275) (lf 69825364418591)) (node (node (lf 117658348609682) (lf 3195157) (lf 117658348609682) (lf 117658348609682)) (lf 11216124835161333678124) (lf 8560226109437932765320) (lf 129757943210148)) (node (node (lf 12684861589) (lf 3195245) (lf 12684861589) (lf 12684861589)) (lf 1116998273120764072) (lf 62127843434569) (lf 1941613)) (node (node (lf 29140078370853) (lf 2064508) (lf 29140078370853) (lf 29140078370853)) (lf 1564735) (lf 136904298930389) (lf 140203907735759))) (node (node (node (lf 5570207763) (lf 141304359002361) (lf 5570207763) (lf 5570207763)) (lf 4094042157) (lf 117111747289283) (lf 140202699612319)) (node (node (lf 101715631349909) (lf 3309861) (lf 101715631349909) (lf 101715631349909)) (lf 3959857203) (lf 120410416439491) (lf 8121098345)) (node (node (lf 14966595743) (lf 117657945423896) (lf 14966595743) (lf 14966595743)) (lf 105016045559963) (lf 132506252353741) (lf 68726792429613)) (node (node (lf 125906229502117) (lf 117660629778496) (lf 125906229502117) (lf 125906229502117)) (lf 140200551866543) (lf 52232909905947) (lf 508966138500743216))) (node (node (node (lf 46732801155093) (lf 141303419248833) (lf 46732801155093) (lf 46732801155093)) (lf 1433647) (lf 5839069255) (lf 15101321377)) (node (node (lf 32437673615379) (lf 3162431) (lf 32437673615379) (lf 32437673615379)) (lf 252230719546621972) (lf 1679563) (lf 136905372803301)) (node (node (lf 10625756967207516225564) (lf 123156577386536) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 68723570860061) (lf 1744981) (lf 132507057823917)) (node (node (lf 26940786663461) (lf 136352864600136) (lf 26940786663461) (lf 26940786663461)) (lf 106115691421881) (lf 14698586269) (lf 9445818464107209818288)))) (node (node (node (node (lf 1122313) (lf 1153058409375531192) (lf 1122313) (lf 1122313)) (node (lf 8560081976655523119240) (lf 123159932829786) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1597507) (lf 53332690034719)) (node (node (lf 47830433718291) (lf 3195149) (lf 47830433718291) (lf 47830433718291)) (lf 16040583343) (lf 128106595147973) (lf 59930162520133)) (node (node (lf 1946378261) (lf 3178833) (lf 1946378261) (lf 1946378261)) (lf 66524279021593) (lf 14027448519) (lf 495455339820105802)) (node (node (lf 3422871587) (lf 139650057355316) (lf 3422871587) (lf 3422871587)) (lf 106115557138589) (lf 14564384919) (lf 69826572574767))) (node (node (node (lf 385055) (lf 69826371108926) (lf 385055) (lf 385055)) (node (lf 102816082649251) (lf 138553766936676) (lf 102816082649251) (lf 102816082649251)) (lf 46734412128323) (lf 123710025195735)) (node (node (lf 18143619751945) (lf 3277079) (lf 18143619751945) (lf 18143619751945)) (lf 132503030849709) (lf 1663051) (lf 7449944135)) (node (node (lf 2214846487) (lf 3162479) (lf 2214846487) (lf 2214846487)) (lf 1531963) (lf 62128917192781) (lf 62129722712109)) (node (node (lf 10773132750418941878306) (lf 116560715481146) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 69823350956079) (lf 136903762026649) (lf 1144046262788374734))) (node (node (node (lf 3422773267) (lf 141304358904033) (lf 3422773267) (lf 3422773267)) (lf 7315365933) (lf 125907840344261) (lf 9371954918371161129118)) (node (node (lf 119309428007061) (lf 3309863) (lf 119309428007061) (lf 119309428007061)) (lf 3959840787) (lf 981897982156300482) (lf 8121032745)) (node (node (lf 12819095703) (lf 131951596797976) (lf 12819095703) (lf 12819095703)) (lf 104466222637210) (lf 1080987069898670284) (lf 110016824881924623227781164)) (node (node (lf 1026919682631049378) (lf 128655746220096) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 1144019871287689374) (lf 50033282596890) (lf 132507192074449))) (node (node (node (lf 10182981059645553156114) (lf 9482770504547611443392) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 7449485359) (lf 12027664488512367419458) (lf 15101272273)) (node (node (lf 10404368998033204142098) (lf 3350935) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103915996881045) (lf 15906513101) (lf 136904835899561)) (node (node (lf 123705863954585) (lf 136350717116456) (lf 123705863954585) (lf 123705863954585)) (lf 68723839311917) (lf 46734747664404) (lf 139104127590573)) (node (node (lf 3837174995301750325256) (lf 119860995244116) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 106115691389105) (lf 16980386005) (lf 811059)))) (node (node (node (node (lf 110512261243017) (lf 1024060) (lf 110512261243017) (lf 110512261243017)) (node (lf 1400875) (lf 136354072559706) (lf 1400875) (lf 1400875)) (lf 6644342851) (lf 69825498701903)) (node (node (lf 1252047977422446610) (lf 3326221) (lf 1252047977422446610) (lf 1252047977422446610)) (lf 62125695688745) (lf 119311039013061) (lf 468429893160960036)) (node (node (lf 4093878293) (lf 3162451) (lf 4093878293) (lf 4093878293)) (lf 101716973658265) (lf 14966972619) (lf 495454789460115498)) (node (node (lf 11476967587) (lf 1736788) (lf 11476967587) (lf 11476967587)) (lf 139100905971885) (lf 123709622509781) (lf 69826438324303))) (node (node (node (lf 1433759) (lf 17249067199) (lf 1433759) (lf 1433759)) (node (lf 837765199746654370) (lf 138554169589866) (lf 837765199746654370) (lf 837765199746654370)) (lf 55531042054213) (lf 123710025162959)) (node (node (lf 88520954929301) (lf 3277083) (lf 88520954929301) (lf 88520954929301)) (lf 106114751766697) (lf 12175256455500821782594) (lf 57181181886502)) (node (node (lf 4228112411) (lf 3219847) (lf 4228112411) (lf 4228112411)) (lf 34638576115755) (lf 12396716473473078771788) (lf 68726792478797)) (node (node (lf 99517145063587) (lf 125356808634426) (lf 99517145063587) (lf 99517145063587)) (lf 11732417495893935505438) (lf 136903761928345) (lf 1144045712696787118))) (node (node (node (lf 84672462880915) (lf 141304224751841) (lf 84672462880915) (lf 84672462880915)) (lf 15906218155) (lf 1026932878649893058) (lf 53332689952801)) (node (node (lf 6789122479188201341064) (lf 3309867) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 33538661834789) (lf 5436448843) (lf 62129454227497)) (node (node (lf 1318945) (lf 98967321215016) (lf 1318945) (lf 1318945)) (lf 1548349) (lf 5704933443) (lf 132507057873069)) (node (node (lf 3154452519) (lf 139650862661696) (lf 3154452519) (lf 3154452519)) (lf 1581121) (lf 14698504347) (lf 132507057856689))) (node (node (node (lf 99516339626131) (lf 3195139) (lf 99516339626131) (lf 99516339626131)) (lf 4228243495) (lf 118211393151171) (lf 123709622460577)) (node (node (lf 120407060603027) (lf 3293509) (lf 120407060603027) (lf 120407060603027)) (lf 103366241058964) (lf 1695823) (lf 132506789159081)) (node (node (lf 123708011454621) (lf 102266661453876) (lf 123708011454621) (lf 123708011454621)) (lf 95507501207548606221221916) (lf 14564368533) (lf 9298240007368015970476)) (node (node (lf 101716168335497) (lf 131955623329876) (lf 101716168335497) (lf 101716168335497)) (lf 141300197744801) (lf 16980287693) (lf 2040023))))) (node (node (node (node (node (lf 548883) (lf 17249018073) (lf 548883) (lf 548883)) (node (lf 128105521160357) (lf 123159664394326) (lf 128105521160357) (lf 128105521160357)) (lf 106115288670369) (lf 1135030266031079580)) (node (node (lf 117110136316053) (lf 3326211) (lf 117110136316053) (lf 117110136316053)) (lf 12819243183) (lf 1646665) (lf 6778806307)) (node (node (lf 120409073868947) (lf 3342663) (lf 120409073868947) (lf 120409073868947)) (lf 66524816023605) (lf 5302214727) (lf 1117020815994978472)) (node (node (lf 1008911880453062808) (lf 119858847760436) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 139101174472891) (lf 52232641470535) (lf 69826572574827))) (node (node (node (lf 630813) (lf 140754468831420) (lf 630813) (lf 630813)) (node (lf 10994736874783114616866) (lf 131956428636256) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 13356277955) (lf 69825364451407)) (node (node (lf 86871620378770) (lf 3293455) (lf 86871620378770) (lf 86871620378770)) (lf 62126769446953) (lf 119311039013001) (lf 128108474179749)) (node (node (lf 10805813397) (lf 3318163) (lf 10805813397) (lf 10805813397)) (lf 136902151184537) (lf 8781650092566125297862) (lf 1071986469458493610)) (node (node (lf 55528088969251) (lf 1917034) (lf 55528088969251) (lf 55528088969251)) (lf 9298023808194401632412) (lf 123709622509721) (lf 140203907735787))) (node (node (node (lf 1543675923) (lf 17114587327) (lf 1543675923) (lf 1543675923)) (node (lf 3288703019) (lf 138555109113976) (lf 3288703019) (lf 3288703019)) (lf 112713432342723) (lf 140202699612375)) (node (node (lf 119307817394327) (lf 3178789) (lf 119307817394327) (lf 119307817394327)) (lf 1080961229026328744) (lf 120410282221763) (lf 8121032805)) (node (node (lf 10805829787) (lf 105563317338136) (lf 10805829787) (lf 10805829787)) (lf 270248416591036442) (lf 132506252353743) (lf 68727060930637)) (node (node (lf 99517413531813) (lf 139650460008506) (lf 99517413531813) (lf 99517413531813)) (lf 140200686117051) (lf 9150593986187843141784) (lf 508967238281003088))) (node (node (node (lf 46732801122323) (lf 141303956250849) (lf 46732801122323) (lf 46732801122323)) (lf 15906218149) (lf 47833655337027) (lf 6510215200)) (node (node (lf 7969822190145161560200) (lf 3195187) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 33538661720085) (lf 7315497029) (lf 66528037642281)) (node (node (lf 53330676293657) (lf 116559507521576) (lf 53330676293657) (lf 53330676293657)) (lf 33539064504349) (lf 6107586627) (lf 139104127639725)) (node (node (lf 11678318759) (lf 125357748158536) (lf 11678318759) (lf 11678318759)) (lf 292768064666533920) (lf 15101288605) (lf 9445818464107210014928)))) (node (node (node (node (lf 1597587) (lf 16711884985) (lf 1597587) (lf 1597587)) (node (lf 128105521160329) (lf 136353804124246) (lf 128105521160329) (lf 128105521160329)) (lf 9445602264933595480224) (lf 53332690034775)) (node (node (lf 954862087519248530) (lf 3227913) (lf 954862087519248530) (lf 954862087519248530)) (lf 16040452267) (lf 468414498119122952) (lf 7181459523)) (node (node (lf 981886983818403986) (lf 3260747) (lf 981886983818403986) (lf 981886983818403986)) (lf 35737953443865) (lf 7449731143) (lf 61030211084331)) (node (node (lf 3422855203) (lf 131953475846196) (lf 3422855203) (lf 3422855203)) (lf 139100906021037) (lf 47834259308566) (lf 7584211023))) (node (node (node (lf 1679517) (lf 8523726910) (lf 1679517) (lf 1679517)) (node (lf 102815948431523) (lf 128658162139236) (lf 102815948431523) (lf 102815948431523)) (lf 1613893) (lf 105784551419033653416149022)) (node (node (lf 1253401) (lf 3227925) (lf 1253401) (lf 1253401)) (lf 11216124835161333661736) (lf 8560262138234951729288) (lf 1062977070777794724)) (node (node (lf 1286293) (lf 3244397) (lf 1286293) (lf 1286293)) (lf 1116998273120764056) (lf 62128917192783) (lf 62129722712165)) (node (node (lf 55528357437477) (lf 2080894) (lf 55528357437477) (lf 55528357437477)) (lf 35738356244527) (lf 123709622493337) (lf 140203907735727))) (node (node (node (lf 1812127763) (lf 141304359002353) (lf 1812127763) (lf 1812127763)) (lf 7315267629) (lf 125907840311491) (lf 9371954918371161194702)) (node (node (lf 119307817394325) (lf 3326245) (lf 119307817394325) (lf 119307817394325)) (lf 3557187619) (lf 129206509461699) (lf 7584161865)) (node (node (lf 10671579287) (lf 123155503644696) (lf 10671579287) (lf 10671579287)) (lf 103916399583387) (lf 132506252353737) (lf 110016382146554406048989228)) (node (node (lf 810742502202319010) (lf 119859653066816) (lf 810742502202319010) (lf 810742502202319010)) (lf 140200551866527) (lf 51683154083914) (lf 132507192107241))) (node (node (node (lf 46732801187861) (lf 9482770506747171700960) (lf 46732801187861) (lf 46732801187861)) (lf 3288719403) (lf 5302181955) (lf 123710025179345)) (node (node (lf 50031738740763) (lf 3211583) (lf 50031738740763) (lf 50031738740763)) (lf 270245118056103956) (lf 15906480331) (lf 132506789388489)) (node (node (lf 106113677910173) (lf 125355600674856) (lf 106113677910173) (lf 106113677910173)) (lf 35738221977645) (lf 46734814781461) (lf 139104396091597)) (node (node (lf 2066251531580122365960) (lf 138551887888456) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 106115691421873) (lf 16980336845) (lf 9445818464106941382832)))) (node (node (node (node (lf 40134926082057) (lf 2072701) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560118005452542083208) (lf 125358956118106) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 4765294659) (lf 53332690001999)) (node (node (lf 47830836387863) (lf 3244301) (lf 47830836387863) (lf 47830836387863)) (lf 8781505959783715651750) (lf 119311039013063) (lf 59930162274341)) (node (node (lf 4093878299) (lf 3211601) (lf 4093878299) (lf 4093878299)) (lf 106115288703145) (lf 14966989007) (lf 495455339820105770)) (node (node (lf 6644097059) (lf 1523770) (lf 6644097059) (lf 6644097059)) (lf 139101174472885) (lf 122609976533143) (lf 8523735147))) (node (node (node (lf 647199) (lf 69826371108926) (lf 647199) (lf 647199)) (node (lf 129204361715875) (lf 139653278580836) (lf 129204361715875) (lf 129204361715875)) (lf 55531042021443) (lf 123710025195727)) (node (node (lf 252215324504653832) (lf 3162395) (lf 252215324504653832) (lf 252215324504653832)) (lf 106114751783081) (lf 58829979623499) (lf 7449894983)) (node (node (lf 4228128799) (lf 3285391) (lf 4228128799) (lf 4228128799)) (lf 34638710399019) (lf 62128917192777) (lf 68726792478821)) (node (node (lf 10773348923201055662114) (lf 117660227125306) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 69823350956063) (lf 136904298930377) (lf 1144046262788374702))) (node (node (node (lf 10134659219) (lf 141304358904001) (lf 10134659219) (lf 10134659219)) (lf 11879686315) (lf 125908377215173) (lf 9371954918370892693662)) (node (node (lf 101715631349897) (lf 3162411) (lf 101715631349897) (lf 101715631349897)) (lf 11289668610479358230546) (lf 1053955576194228418) (lf 7047028777)) (node (node (lf 14966579351) (lf 136349643374616) (lf 14966579351) (lf 14966579351)) (lf 855787295844155546) (lf 1080987069898653896) (lf 132507057873125)) (node (node (lf 1368103) (lf 131954281152576) (lf 1368103) (lf 1368103)) (lf 9371810785588751483038) (lf 423388398255423514) (lf 132507192074417))) (node (node (node (lf 86321931657363) (lf 9482761497348356702400) (lf 86321931657363) (lf 86321931657363)) (lf 3154468903) (lf 113812943986883) (lf 17248821465)) (node (node (lf 102815008792731) (lf 3178821) (lf 102815008792731) (lf 102815008792731)) (lf 103366442524836) (lf 1679557) (lf 128108474212521)) (node (node (lf 123708011454623) (lf 138549740404776) (lf 123708011454623) (lf 123708011454623)) (lf 68723839311901) (lf 46734747664404) (lf 9298240007368016167116)) (node (node (lf 3837174995301750308872) (lf 123159530176596) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 106115691389089) (lf 15101239453) (lf 679987)))) (node (node (node (node (lf 11275534473) (lf 8389492796) (lf 11275534473) (lf 11275534473)) (node (lf 58827831877675) (lf 138553095848026) (lf 58827831877675) (lf 58827831877675)) (lf 5033746499) (lf 69825498701855)) (node (node (lf 87421443301523) (lf 3162383) (lf 87421443301523) (lf 87421443301523)) (lf 62126769446959) (lf 128107132035269) (lf 486444291670442020)) (node (node (lf 10805813403) (lf 3277139) (lf 10805813403) (lf 10805813403)) (lf 136901614280873) (lf 16040714443) (lf 130307900137643)) (node (node (lf 11476983971) (lf 1753174) (lf 11476983971) (lf 11476983971)) (lf 139100905971869) (lf 119311441764553) (lf 69826438324271))) (node (node (node (lf 1695903) (lf 141304358887647) (lf 1695903) (lf 1695903)) (node (lf 1053937981860438178) (lf 139653681234026) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 55531042086981) (lf 123710025162911)) (node (node (lf 84122774184073) (lf 3178785) (lf 84122774184073) (lf 84122774184073)) (lf 132503030833321) (lf 12175328513094859710530) (lf 60480119423014)) (node (node (lf 6375596059) (lf 92369177608216) (lf 6375596059) (lf 6375596059)) (lf 34638576115739) (lf 114912858317001) (lf 68726792478765)) (node (node (lf 125905424130211) (lf 128655343566906) (lf 125905424130211) (lf 125905424130211)) (lf 11732696719620923932702) (lf 9150593986187843240136) (lf 1974385))) (node (node (node (lf 1220629) (lf 141304224751809) (lf 1220629) (lf 1220629)) (lf 11879686309) (lf 1026937276696404162) (lf 6510329936)) (node (node (lf 7969714099905612644488) (lf 3178801) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 33538661834773) (lf 5167996997) (lf 66527500738633)) (node (node (lf 53328528793625) (lf 1376296) (lf 53328528793625) (lf 53328528793625)) (lf 35738222026805) (lf 5704933395) (lf 139104127639781)) (node (node (lf 3154436131) (lf 116561655005256) (lf 3154436131) (lf 3154436131)) (lf 35738356260897) (lf 122060489179290) (lf 132507057660081))) (node (node (node (lf 117108525670547) (lf 3219847) (lf 117108525670547) (lf 117108525670547)) (lf 7449468967) (lf 113263121064130) (lf 9445746397715736690848)) (node (node (lf 120409073885339) (lf 3342661) (lf 120409073885339) (lf 120409073885339)) (lf 846777897163456660) (lf 5436465227) (lf 136904835670185)) (node (node (lf 123708011454617) (lf 105565196386356) (lf 123708011454617) (lf 123708011454617)) (lf 95509714816837451367415836) (lf 119311307415701) (lf 9298226494919463764140)) (node (node (lf 128105521160359) (lf 136353669906516) (lf 128105521160359) (lf 128105521160359)) (lf 106115557171377) (lf 16980287645) (lf 2089175))))) (node (node (node (node (node (lf 548899) (lf 17249018041) (lf 548899) (lf 548899)) (node (lf 128104447385737) (lf 125358687682646) (lf 128104447385737) (lf 128104447385737)) (lf 7121298999747529801888) (lf 1135026967093543068)) (node (node (lf 117110136348821) (lf 3350935) (lf 117110136348821) (lf 117110136348821)) (lf 16040468655) (lf 44535120453701) (lf 876643)) (node (node (lf 837756402579759250) (lf 3162443) (lf 837756402579759250) (lf 837756402579759250)) (lf 31339638497305) (lf 6375989323) (lf 1117024664621220008)) (node (node (lf 1335331) (lf 123157382692916) (lf 1335331) (lf 1335331)) (lf 103916399665325) (lf 52232641372183) (lf 62129856929871))) (node (node (node (lf 630829) (lf 2089087) (lf 630829) (lf 630829)) (node (lf 96218878664867) (lf 136354475212896) (lf 96218878664867) (lf 96218878664867)) (lf 13624713411) (lf 69825364451359)) (node (node (lf 117657945956498) (lf 3326223) (lf 117657945956498) (lf 117657945956498)) (lf 11215908654132681343016) (lf 8560262142083443769540) (lf 130307497435301)) (node (node (lf 12684894365) (lf 3342687) (lf 12684894365) (lf 12684894365)) (lf 136901614182553) (lf 1712209) (lf 129758144315562)) (node (node (lf 29140078338083) (lf 1966192) (lf 29140078338083) (lf 29140078338083)) (lf 9298010295745849426076) (lf 119311441666201) (lf 132507192090831))) (node (node (node (lf 1812111379) (lf 140203773386943) (lf 1812111379) (lf 1812111379)) (node (lf 3020251173) (lf 139654620758136) (lf 3020251173) (lf 3020251173)) (lf 117111478853827) (lf 122610245099679)) (node (node (lf 101715094462601) (lf 3195173) (lf 101715094462601) (lf 101715094462601)) (lf 1080969475564880044) (lf 129206375243971) (lf 7047258185)) (node (node (lf 10805829783) (lf 109961363914776) (lf 10805829783) (lf 10805829783)) (lf 279255615845777434) (lf 123709085556937) (lf 68727060930605)) (node (node (lf 125905692598437) (lf 109964048269376) (lf 125905692598437) (lf 125905692598437)) (lf 140200686117039) (lf 9150593986187708924056) (lf 508967238281003056))) (node (node (node (lf 29139004497941) (lf 141303956250817) (lf 29139004497941) (lf 29139004497941)) (lf 15906349229) (lf 4899528771) (lf 15101321425)) (node (node (lf 1269787) (lf 3178813) (lf 1269787) (lf 1269787)) (lf 270246767524986916) (lf 14027432139) (lf 62129453998121)) (node (node (lf 10625612834976808796184) (lf 117659019165736) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 68723570860085) (lf 6107586579) (lf 139104396091621)) (node (node (lf 11678310562) (lf 128656283091016) (lf 11678310562) (lf 11678310562)) (lf 292768064398032928) (lf 14698586317) (lf 9445818464107210014896)))) (node (node (node (node (lf 1597603) (lf 141303956185273) (lf 1597603) (lf 1597603)) (node (lf 6789194545579406164104) (lf 138552827412566) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9445602264933327044768) (lf 53332690034767)) (node (node (lf 954862087519273109) (lf 3326217) (lf 954862087519273109) (lf 954862087519273109)) (lf 12819226791) (lf 468418346611163144) (lf 7181459491)) (node (node (lf 1286173) (lf 3293515) (lf 1286173) (lf 1286173)) (lf 66524816023593) (lf 7449862223) (lf 59930565173323)) (node (node (lf 6644080675) (lf 136351522422836) (lf 6644080675) (lf 6644080675)) (lf 139100906021021) (lf 51682885550102) (lf 7584210991))) (node (node (node (lf 1679533) (lf 8523595838) (lf 1679533) (lf 1679533)) (node (lf 129204227498147) (lf 131956697071716) (lf 129204227498147) (lf 129204227498147)) (lf 46734143692867) (lf 105785658228184424664121374)) (node (node (lf 18143619768341) (lf 3277077) (lf 18143619768341) (lf 18143619768341)) (lf 97318524526761) (lf 8560262142083443769480) (lf 127558718357668)) (node (node (lf 1548445) (lf 3309933) (lf 1548445) (lf 1548445)) (lf 1116994424494424216) (lf 53331750395977) (lf 68727060930667)) (node (node (lf 55528894308389) (lf 105565599039546) (lf 55528894308389) (lf 55528894308389)) (lf 35738356244511) (lf 136903762026697) (lf 140203773485263))) (node (node (node (lf 3422740499) (lf 141304359002337) (lf 3422740499) (lf 3422740499)) (lf 4094009381) (lf 125908377182403) (lf 8265145767599913156766)) (node (node (lf 101715094446217) (lf 3162407) (lf 101715094446217) (lf 101715094446217)) (lf 3557187603) (lf 129207314800843) (lf 7584161833)) (node (node (lf 12819095707) (lf 125354526933016) (lf 12819095707) (lf 12819095707)) (lf 105015911211163) (lf 1008921229322191048) (lf 110016824881924623630434348)) (node (node (lf 1026915284316102818) (lf 123158187999296) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 864796144299262110) (lf 51683154083866) (lf 132507192107185))) (node (node (node (lf 10182836931263069331474) (lf 9482770506747171700928) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 3288719399) (lf 5839052867) (lf 123710025113761)) (node (node (lf 50031738707987) (lf 3277119) (lf 50031738707987) (lf 50031738707987)) (lf 270246767524872212) (lf 14027432133) (lf 132506789388457)) (node (node (lf 123705863954589) (lf 128654135607336) (lf 123705863954589) (lf 123705863954589)) (lf 35738221977629) (lf 5704925252) (lf 139104396091565)) (node (node (lf 3837174995301750325284) (lf 139651399532616) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 106115691421857) (lf 16980336797) (lf 9445818463007429755056)))) (node (node (node (node (lf 145138219417609) (lf 1024108) (lf 145138219417609) (lf 145138219417609)) (node (lf 8560118009301034123400) (lf 128657491050586) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5033730115) (lf 69825498701911)) (node (node (lf 47830836371475) (lf 3260685) (lf 47830836371475) (lf 47830836371475)) (lf 1450033) (lf 128107132035271) (lf 486445941139456068)) (node (node (lf 2214830101) (lf 3244369) (lf 2214830101) (lf 2214830101)) (lf 106115288703129) (lf 16040730831) (lf 495455339819909162)) (node (node (lf 3615787041520735256611) (lf 1572928) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 139101174472877) (lf 14430036119) (lf 7449960527))) (node (node (node (lf 647215) (lf 17249067247) (lf 647215) (lf 647215)) (node (lf 129205167055019) (lf 131957099724906) (lf 129205167055019) (lf 129205167055019)) (lf 46734412161093) (lf 140202833862875)) (node (node (lf 252219172996694024) (lf 3195163) (lf 252219172996694024) (lf 252219172996694024)) (lf 132503030849705) (lf 58829979639883) (lf 60480119652422)) (node (node (lf 6375612447) (lf 3252619) (lf 6375612447) (lf 6375612447)) (lf 34638710399003) (lf 12396644407632502292552) (lf 59930565189709)) (node (node (lf 10773348927599370608674) (lf 119859250413626) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 69823216705583) (lf 123709622395033) (lf 1080995317913600174))) (node (node (node (lf 10403094675) (lf 141304358772929) (lf 10403094675) (lf 10403094675)) (lf 11611234469) (lf 125908377247941) (lf 9371950412022486253726)) (node (node (lf 119309428072601) (lf 3195179) (lf 119309428072601) (lf 119309428072601)) (lf 1482805) (lf 1053962173398221003) (lf 66528037642341)) (node (node (lf 14966841503) (lf 138548666662936) (lf 14966841503) (lf 14966841503)) (lf 103366643761306) (lf 5839167571) (lf 139104396091627)) (node (node (lf 25841275035683) (lf 136352327729216) (lf 25841275035683) (lf 25841275035683)) (lf 1144019871287591070) (lf 14967070923) (lf 141303419347177))) (node (node (node (lf 99516071190675) (lf 3162371) (lf 99516071190675) (lf 99516071190675)) (lf 4228243499) (lf 118210990497987) (lf 17248821457)) (node (node (lf 120407194837147) (lf 3195205) (lf 120407194837147) (lf 120407194837147)) (lf 103366442524820) (lf 15906480325) (lf 136905372803273)) (node (node (lf 106113677893785) (lf 139649252048936) (lf 106113677893785) (lf 106113677893785)) (lf 68723570810925) (lf 5704810516) (lf 9298240007368016167084)) (node (node (lf 97318121824421) (lf 125358553464916) (lf 97318121824421) (lf 97318121824421)) (lf 141300197744825) (lf 16980385997) (lf 6577340466)))) (node (node (node (node (lf 13423018121) (lf 17249050861) (lf 13423018121) (lf 13423018121)) (node (lf 58827831894059) (lf 139652607492186) (lf 58827831894059) (lf 58827831894059)) (lf 5570617411) (lf 52232909938767)) (node (node (lf 118207768879251) (lf 3211535) (lf 118207768879251) (lf 118207768879251)) (lf 35737416605737) (lf 114912455598217) (lf 486445941139210276)) (node (node (lf 10537361557) (lf 3162463) (lf 10537361557) (lf 10537361557)) (lf 136901614280857) (lf 14966972615) (lf 131407411765419)) (node (node (lf 93469629776035) (lf 1785946) (lf 93469629776035) (lf 93469629776035)) (lf 7084401006900703232156) (lf 119311441764505) (lf 8523735119))) (node (node (node (lf 1695919) (lf 141304358887615) (lf 1695919) (lf 1695919)) (node (lf 1053944578930204834) (lf 136355548954736) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 11953868503918762827842) (lf 140202833862863)) (node (node (lf 101715094462613) (lf 3211553) (lf 101715094462613) (lf 101715094462613)) (lf 132504104607917) (lf 12175328519692063703115) (lf 60479716769830)) (node (node (lf 4228112407) (lf 98966247473176) (lf 4228112407) (lf 4228112407)) (lf 32439015923739) (lf 132505178595533) (lf 68727060930661)) (node (node (lf 99517413499043) (lf 131953878499386) (lf 99517413499043) (lf 99517413499043)) (lf 11732696719070832476190) (lf 8265118743802991411352) (lf 62129856946257))) (node (node (node (lf 29138736029715) (lf 141304224686305) (lf 29138736029715) (lf 29138736029715)) (lf 12685025453) (lf 1026937276964839618) (lf 6510329888)) (node (node (lf 7969822190145161576596) (lf 3211569) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 29140480991253) (lf 7315497035) (lf 66527500738601)) (node (node (lf 53330676293663) (lf 102265856147496) (lf 53330676293663) (lf 53330676293663)) (lf 35738222026797) (lf 6107619411) (lf 130307900350669)) (node (node (lf 1324083581899038754) (lf 117661166649416) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 35738356162593) (lf 15101288661) (lf 141303419314385))) (node (node (node (lf 117110136283283) (lf 3227907) (lf 117110136283283) (lf 117110136283283)) (lf 7449600047) (lf 117661167575234) (lf 827491)) (node (node (lf 102815008776339) (lf 3162439) (lf 102815008776339) (lf 102815008776339)) (lf 1515577) (lf 5436465223) (lf 1117024664621449416)) (node (node (lf 864779649745649816) (lf 109963242962996) (lf 864779649745649816) (lf 864779649745649816)) (lf 106115557187765) (lf 14295802005) (lf 9298240007367613317292)) (node (node (lf 128104447402121) (lf 138552693194836) (lf 128104447402121) (lf 128104447402121)) (lf 106115557105825) (lf 1135030266031145164) (lf 17047683286))))) (node (node (node (node (node (lf 141841429446674) (lf 16712016089) (lf 141841429446674) (lf 141841429446674)) (node (lf 101716705222793) (lf 128657222615126) (lf 101716705222793) (lf 101716705222793)) (lf 9445602264933595545776) (lf 1135030265628426396)) (node (node (lf 810733705035423890) (lf 3178761) (lf 810733705035423890) (lf 810733705035423890)) (lf 11745452199) (lf 44535120453641) (lf 811075)) (node (node (lf 981871590655615122) (lf 3195211) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279119913) (lf 7449731147) (lf 1925227)) (node (node (lf 2617548835) (lf 125356405981236) (lf 2617548835) (lf 2617548835)) (lf 103916399665309) (lf 51682885648454) (lf 62129856929839))) (node (node (node (lf 147339658756124) (lf 69826438225983) (lf 147339658756124) (lf 147339658756124)) (node (lf 102816082665643) (lf 138553498501216) (lf 102816082665643) (lf 102816082665643)) (lf 13624729795) (lf 69825364418639)) (node (node (lf 117658348617879) (lf 3178773) (lf 117658348617879) (lf 117658348617879)) (lf 11216124826914795126824) (lf 7969930299079227113608) (lf 129757943210180)) (node (node (lf 1319069) (lf 3178861) (lf 1319069) (lf 1319069)) (lf 864792845361676440) (lf 53331750412361) (lf 130857655943338)) (node (node (lf 55528894275619) (lf 2031736) (lf 55528894275619) (lf 55528894275619)) (lf 9298023808193998979228) (lf 123709622493385) (lf 132507192090799))) (node (node (node (lf 3422724115) (lf 1153061708313116862) (lf 3422724115) (lf 3422724115)) (node (lf 3288703013) (lf 139654889193596) (lf 3288703013) (lf 3288703013)) (lf 125907571876035) (lf 140202699612367)) (node (node (lf 88520954912905) (lf 3227941) (lf 88520954912905) (lf 88520954912905)) (lf 1080969475564880040) (lf 129207314784459) (lf 7047258153)) (node (node (lf 12819112095) (lf 116558433779736) (lf 12819112095) (lf 12819112095)) (lf 105016045559979) (lf 132505178579145) (lf 68726792429645)) (node (node (lf 125906229469349) (lf 116561118134336) (lf 125906229469349) (lf 125906229469349)) (lf 140200686117023) (lf 1794139) (lf 508967238012370992))) (node (node (node (lf 46731190542357) (lf 141303956119745) (lf 46731190542357) (lf 46731190542357)) (lf 8707709976289488486564) (lf 5302198343) (lf 17248821471)) (node (node (lf 50031738724379) (lf 3277117) (lf 50031738724379) (lf 50031738724379)) (lf 270246767524986900) (lf 13758980293) (lf 66527500509225)) (node (node (lf 10625756950164884652056) (lf 119858042454056) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 68723570860077) (lf 102157552558725185994768402) (lf 132507057823949)) (node (node (lf 1384489) (lf 131954818023496) (lf 1384489) (lf 1384489)) (lf 292766964886405152) (lf 16980336853) (lf 8892402629997261095088)))) (node (node (node (node (lf 13020446866) (lf 136904835801273) (lf 13020446866) (lf 13020446866)) (node (lf 8560118009301034123428) (lf 139652339056726) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9445602263833815416992) (lf 69825498701915)) (node (node (lf 1237015) (lf 3178765) (lf 1237015) (lf 1237015)) (lf 16040452263) (lf 468418346611146760) (lf 1876069)) (node (node (lf 2214830107) (lf 3342667) (lf 2214830107) (lf 2214830107)) (lf 66524816023577) (lf 14027448523) (lf 61030076801099)) (node (node (lf 2886000675) (lf 138550545711156) (lf 2886000675) (lf 2886000675)) (lf 106115557138605) (lf 14564384967) (lf 69826572574799))) (node (node (node (lf 13691617436) (lf 69826371108926) (lf 13691617436) (lf 13691617436)) (node (lf 129205167038635) (lf 136354743648356) (lf 129205167038635) (lf 129205167038635)) (lf 55530236715075) (lf 105785658223678075989245982)) (node (node (lf 18143619768329) (lf 3227927) (lf 18143619768329) (lf 18143619768329)) (lf 106114751783085) (lf 8560262142083443753096) (lf 129757741613220)) (node (node (lf 1302559) (lf 3342701) (lf 1302559) (lf 1302559)) (lf 1116998273120665752) (lf 62127843418185) (lf 62129722712141)) (node (node (lf 55528894341157) (lf 109963645616186) (lf 55528894341157) (lf 55528894341157)) (lf 69823350956091) (lf 119311307448473) (lf 140203773485231))) (node (node (node (lf 5570224147) (lf 141304359002305) (lf 5570224147) (lf 5570224147)) (lf 7315234853) (lf 117111747322053) (lf 9371954918371161194654)) (node (node (lf 119307280490633) (lf 3227943) (lf 119307280490633) (lf 119307280490633)) (lf 3959840803) (lf 129207314768067) (lf 8121032777)) (node (node (lf 14966579355) (lf 128653061865496) (lf 14966579355) (lf 14966579355)) (lf 104466222637226) (lf 1080978823360118984) (lf 110016824868412175078228012)) (node (node (lf 1026919682362613922) (lf 125357211287616) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 1144019871287689390) (lf 51683154018330) (lf 141303419363561))) (node (node (node (lf 10182981046451145187346) (lf 9482770506747171569856) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 4228259887) (lf 5839118407) (lf 141302345490593)) (node (node (lf 10404224882845128286226) (lf 3309887) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 101716973625493) (lf 1712333) (lf 136904835899593)) (node (node (lf 106113677910169) (lf 131952670539816) (lf 106113677910169) (lf 106113677910169)) (lf 68723839311925) (lf 5704925204) (lf 139104127590605)) (node (node (lf 3837174991453258285064) (lf 117661971955796) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 141300197744829) (lf 15101239501) (lf 811091)))) (node (node (node (node (lf 145140366901257) (lf 8389492796) (lf 145140366901257) (lf 145140366901257)) (node (lf 8560118009301034107016) (lf 131956025983066) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 5570601027) (lf 53332690001951)) (node (node (lf 1252017190694215698) (lf 3293453) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 35737416622121) (lf 128107668906183) (lf 486445941139456036)) (node (node (lf 4093911069) (lf 3342673) (lf 4093911069) (lf 4093911069)) (lf 136902151184565) (lf 13893198023) (lf 486447590205374506)) (node (node (lf 11208532131) (lf 1638472) (lf 11208532131) (lf 11208532131)) (lf 139101174472861) (lf 999917878962077846) (lf 7449960495))) (node (node (node (lf 148439304618014) (lf 17249067231) (lf 148439304618014) (lf 148439304618014)) (node (lf 129205167022243) (lf 136355146301546) (lf 129205167022243) (lf 129205167022243)) (lf 55530505183301) (lf 123710025195679)) (node (node (lf 252219172996677640) (lf 3244315) (lf 252219172996677640) (lf 252219172996677640)) (lf 132504104607919) (lf 58829979607107) (lf 60480119652390)) (node (node (lf 2080595991) (lf 3187075) (lf 2080595991) (lf 2080595991)) (lf 33539064487963) (lf 12396716465226540220488) (lf 59930565189677)) (node (node (lf 95119098552483) (lf 123157785346106) (lf 95119098552483) (lf 95119098552483)) (lf 69823216705567) (lf 136904298930329) (lf 1144046262788145326))) (node (node (node (lf 10403111059) (lf 141304224751857) (lf 10403111059) (lf 10403111059)) (lf 12684992683) (lf 954875284611965122) (lf 1843297)) (node (node (lf 119309428007049) (lf 3260715) (lf 119309428007049) (lf 119309428007049)) (lf 31339638579237) (lf 1679437) (lf 62129454227529)) (node (node (lf 8191210140627843104918) (lf 139648178307096) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 104466155389082) (lf 6107603027) (lf 132507057873101)) (node (node (lf 2751782947) (lf 138551351017536) (lf 2751782947) (lf 2751782947)) (lf 1144019321196232862) (lf 14967070875) (lf 132507057856721))) (node (node (node (lf 117108257235091) (lf 3187075) (lf 117108257235091) (lf 117108257235091)) (lf 7449468971) (lf 118211393167559) (lf 15101206689)) (node (node (lf 102814874558611) (lf 3227973) (lf 102814874558611) (lf 102814874558611)) (lf 101167217803412) (lf 1941709) (lf 136905372803241)) (node (node (lf 123705863938201) (lf 1474612) (lf 123705863938201) (lf 123705863938201)) (lf 68723570810909) (lf 14564368581) (lf 8855504637150434525356)) (node (node (lf 128104447402149) (lf 128657088397396) (lf 128104447402149) (lf 128104447402149)) (lf 141300197744817) (lf 16980385949) (lf 2089209)))) (node (node (node (node (lf 13423149193) (lf 17249050813) (lf 13423149193) (lf 13423149193)) (node (lf 58827831861283) (lf 125359358771296) (lf 58827831861283) (lf 58827831861283)) (lf 6644359235) (lf 69825364451415)) (node (node (lf 118208171548823) (lf 3244303) (lf 118208171548823) (lf 118208171548823)) (lf 62125695672361) (lf 128107668906181) (lf 130307766132933)) (node (node (lf 12684861595) (lf 3211615) (lf 12684861595) (lf 12684861595)) (lf 106115288604825) (lf 16040714439) (lf 130857723322570)) (node (node (lf 1351717) (lf 1835104) (lf 1351717) (lf 1351717)) (lf 9298023808194401697964) (lf 123709622509769) (lf 8523735087))) (node (node (node (lf 13825851550) (lf 17114718431) (lf 13825851550) (lf 13825851550)) (node (lf 1053944579064422562) (lf 138554572243056) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 11953940561512800755778) (lf 140202833862815)) (node (node (lf 119307280507029) (lf 3277089) (lf 119307280507029) (lf 119307280507029)) (lf 132504104607913) (lf 113813212455107) (lf 1908841)) (node (node (lf 6375596055) (lf 1245208) (lf 6375596055) (lf 6375596055)) (lf 279256166205636650) (lf 123709085573321) (lf 62129722662989)) (node (node (lf 125905692565667) (lf 136351925076026) (lf 125905692565667) (lf 125905692565667)) (lf 106115691405487) (lf 9150593986187843240088) (lf 62129856946225))) (node (node (node (lf 46730922074131) (lf 141304224686273) (lf 46730922074131) (lf 46730922074131)) (lf 15906250925) (lf 1026937276964864197) (lf 53332622835744)) (node (node (lf 7969822186296669536392) (lf 3309873) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 33538930286629) (lf 5436448837) (lf 57731139051561)) (node (node (lf 53328528777241) (lf 105564391079976) (lf 53328528777241) (lf 53328528777241)) (lf 68723839311931) (lf 5839151171) (lf 130307900350637)) (node (node (lf 96218610196643) (lf 119860189937736) (lf 96218610196643) (lf 96218610196643)) (lf 35738221944865) (lf 15101288653) (lf 141303419314353))) (node (node (node (lf 99516339658901) (lf 3252619) (lf 99516339658901) (lf 99516339658901)) (lf 11879702699) (lf 117661570236615) (lf 7181475939)) (node (node (lf 120407194820755) (lf 3211591) (lf 120407194820755) (lf 120407194820755)) (lf 35737953542185) (lf 6376005711) (lf 1117024664621449384)) (node (node (lf 1008894837821505688) (lf 116560312827956) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 106115557187757) (lf 118761551593620) (lf 1957999)) (node (node (lf 97318121808009) (lf 139652204838996) (lf 97318121808009) (lf 97318121808009)) (lf 141300197728433) (lf 1008926177527169180) (lf 2039929))))))
set_option maxRecDepth 524288 in
private def p2464491 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa2c11d4c658bf617e40174c638bea17dc0174c618c1e2f3262fc02b005a0e7262ec5330f021b2c39687c298b71b0c35c4c5985ee0bcc094808898af1a143fa4c5593760d7c4e84c5389e21532628c67d16e1313e0dd86a8989b0ad43d587ea9897155c54e4c498592264a44dc9371135311e21284d2926324dc4984c45806e025c45089331161310e16482e498831dfc5d14c3f85461f2261ec6c10d292f8633e86c717c130ee18f840498730ea44154c3782c6198a61ac67d0fe92c2e3608b0a9867004c0f74c318efe20aa617c55d0c16161a616c60f17b530ae3c48c1e985311a4613c5330911309640088229847182c5ed4c218dd62c4260fc60f10513076215856c98370ebc4154c1987522b4260bc6eb0fd930561ac8822982719fc34b489f913e00da608c4690b15303e2ae860b16ed30363b28ba698171fec2e14c098aba1622603c77f0fd130162ae860b0b112ea600581031751300e39e869498030d9440c483f8baa20fc38f4bff9796102a5fec8150efe1ca43f44bfb8e7a20525fcc7b70e3d2fde04180e297eb1ca440a4bf38f022fc634286b497df1ca44114bc188c22f025f3c05b17cd2fb603e82f897d70f6c32e4be98652020c1974be7885615fa5f2c1ad156d2f8e5ef87e897c306b434c4bdf8efe20a25eec7290d292f6e299865a97b306b41724bd7875220b25eac35b06812f4e230858697a315545bb4bcf80b62e825e6c1630cb92f2e1ac8818979315542c44bc785461f125e2c77f0fcd2f0e2aa856c97831dfc35a4bbf8f0620a25dec46109512eee33f872b0d2d2ee621c8570976f1b6c55c4bb5885615c25d9c61517552ec60ad8660975f15543fa4bad8c1e2eae3c988289753134c2ed4ba79096208a5d2c7930d692e8e30a8828974315542b74b9f8f261ada5cec08305f12e6e21b86949733157c43b4b9785a21fd25cac73310292e4e02d8574972315642ad8a7a971f19fc39a843b0d292e363998816952f19fc39586d50d2921e649c887890f721ec2198a9697170584546ca8d006d29de0138a771199233e29987c290ff00dc44f887f119e07725c4c7190e26137425c4b8780ca0b9a5c2c57905f12e0e18182c906b60b925c0c729156d223e447802696ff1cb440a4b7d8aaa2dee034856e96f31b6c5b84a83859a21de43b8a8296ef11a42c34b7586de20625b9c06905cd2dc621c8694905f0ebc4174905926e24121d0c42509ce11721cfc3a100520e7a5b7c85f16d62db62fc8ad296d7208c5b4c5fb15f90bae17482eb05fa0d642074b0d8a922c32569c39715a52d9e27884ed0d4d2d962fa8add104617dc5694b6389d213425b0c4f7005e17dc3bd4b5f89e6115a5aec4f308b92d6e5a98b598ee22a525abcb5316ab1db454a4b5390462d461ca8a94969f0c1400980b6969b1b143638960969705140a8840a952b17b454a4b4988f210a25a3c7a90a821faa5a2c31f02f603825a1c5b50cf52d061c982f4967f049c57e4b3d857e101a59dc7ed16730a143f14b3784c600ba59ac1df04252cce39486a69663182c32e4b2f84c200ba596c037077223b6450893311d92cae0e986ba9653071c37686a8964f1db41cc8822964b1a143648b2388d21ad2590c1c70dda1d4c3544aff89fe2bfa56bc31315ad247649b891c963f0df417948a5924a221601b888511492c762ae860b0b992c6e08185da9633108c23d4b178f3a20a258ac767005d2c4e30c88309623114c3534b0f8ed61fb2586c7670fd92bf63b58afc96171e24584c67d0d692c1e33e86b8960b0a3401f4b0388c21ad2580c6190cc22bfe280882895fb1db401746bd8f261af2459c93711652bee0aa83d495f320b4286882a95ef00dc078889d116b24e445a4af58c2a20b2579c61515e31e244144aef8b0e142c4144aed8f1e20a2575c2bf08192ba61c4835095cf1ea42a187e895cb1a1435b4ae388aa00ba570c35f10312b7e32084cd0bb52b763b8802e95b70f0c5354ad98c1e20b256bc2bf081d2b5618982f295a70e540174ad18f1220aa567c4670d692b3649a88ce95971d6c4114ac988de161c28686b4920324d44804ac78f2620aa562c55d0c3a2b0e23785869583213c1c98822957f11bc34287950d69235e49988d6957b0b241b282e4957713cc0174ab988721a6255bc67d0d2d2ad61c7802e9567155c3fa426b84d60882558c6ad0d5213d43b4802e955f08dc3934aad8cfe1cac3894aab8cfe1ccc3884aa98e6629a2553c67f0e3113ae2758259005d2a96113835294c7298c0034aa3869a176a550c05b0add2a7e0968350953b10e42b64a9b89ee1c7a54cc83510452a5e43c800694f3001c0d78a78952b17ac0174a9387920d5a548c7210e4e0994275802e951f1ebc3904a8d913a2a2e0138a8990f62242543c7810d6d2a1643b8063150721d40034a81899e1c9253fc06314fb01ac53dc00714f3009c43a8a77926e223a53ac6d50d2d29be537889a94e729bc4694a71920a29be49b891094db09641a747618ec61d840174a6b86fa0d42534c36f102d299e21c89e094cb11cc264842894c700dc43c89391139298644e803694bf109438f4a5d83720bda52dc0830afd2966364898a94ab29545254a578606265252aca4d038e294e4ca8a51861a256a527c6c913f1293617e82f31497265418189769493292451786c11479292636186c91459) (q (ReplayFast.packedGroup 6 0x39c6db4db9947636cc4ec4db7866a05941828c428ba7012c2e94db58cfe1fd26d9c5fb0bf236c63b08daf95a6208a6d1cda30b9936b650f8dab940a182c5094d9b8592366a6d4c967143206b41838d929b4f10fc00388fa9b3f107c2b7856d00c6121426f8d9e9b4b0b243fa4da38b1219f409b87f501de0b2c43e88b69b4304c4025810f01dd366e2ae87f50ada2e842e5841900c6136c6cd8d9f887e23cc34488769b3b0ed41d78d7c9b37161c6ccc4850cb5365e0b28d95910622fa6c9c2c90fea0ba462186810d0601ac031836110ee223c6c2c43b0ad9360e6c289931b0627d44f889ef12fe363e2ae8d909b0725dc1648d830aae363c6c98c35143d364e2ab82c90fea1a243428687174215b42e58ac50cb6018c26f84bb10fa24226c8c2c91869363e61a8a049b0b36246c289b7136a363630589b29b0b36144c28d8b9306182c4c04d85859236126c4c9f31b0f27c430589ee9b0b360c2ab87f50cfa287c3058a049b07284c5008d818aaa30d26bfc8bb02c935f62ab865b0cba2bfc44a88bf02ca043c2e64d7b86b2310a6bcc7f50ade17342e586810d06196c02284fb14c535de6bb830d060625626bbc95f060e25ea6bac95b060e25da6b9c35b125135c66b88d731422187c5014d738c1e18545004d719452283c3058a1c9adf08a43914d6d8a2614742564d6b846e31fa6b4ca25147a254c32e865b02be056c6b3c5310a562a326b2c08507220bd26b1c95b062224fa6b0c9a30e6626826afc311002607ca6aeca330dba25d26adc14902fd35663ba802f08aa1aba6abc28b051e06726aac23719ce1c826a9cce70e3d354601e85190e4e246c11c4d4f82a6029a5cfc685173d35364c98d4b98e620b26a0cd411a9328ec3998a329a8f26946a2cbbf1345350e3c087109a8328ec69e8a329a7f19f439986949a7b19fc34a4d2d9a5a28d43998a2c9a7714843db864f8072194a325c64f0076192a69cc7cf0faa1c7a69bc445094d34d60a980a89a671e045104d318db21b8c5174d2f92b60c2c49f4d2d8e5a1cf45154937934224dc4bb4d2b8c0634a6095857e926b179449a4d278586097c692c2530e41348e21284491a3d348660088150e7a261a68fc71f12361df25b2c72112731abc486c199121924de0d68abc926b17542f4891b005d24ce17b82f504c20732494c2c905fe2f62491c4cf0851246e38f82590e4d24660b1830b07cd243612a81ca921706ac55b48f190c22d92013c8f1004d001e4788006919723c4465488d91e2223201bc923006d241e491890c9183248c460489592662252441c93311052206499888091d324cc485487d926a21f2463c935118d22be49a88ae915724d4455488b926a222a169c93905a5238e49c892891c324e448348d592722352462c939118922a649c88a8914324dc4504899926e2262469c93711d1233649b88d2914724dc46645679236159a450c9190acd0b4e47182d2913323841694037914600da44ac8a1006d009e44c80269127224c0134883912a009a003c883000d2206440800690fb21f40034d1d89ee00ba628c6c518a12d5e42f8b5698b719f462d4b258f022c9235ec6850d7932d61928cb498f31b0463c4ca9864a32a25f2c6c717c932be12a8cae9a37216c65b4c85862e2c7a135c3131909090e121826a988f139c62348758cfa1a1c3448007036621d449b88c29a33058c18083e29a2f04b4303802d074d342e42f8d0a9a2b00640704d138f0620aa688c3a915e9343e26687249a1b14ec2534d0b87062cfc2074d098c2a20c2683c75510453416266871e9a0705d42074d018a42144c3f54cff8fca14543f64cfd899a148a67dc01901c533d667a89f299f31b3c4ed4cf784321c4a67acba313dd227608d8408912333443cc8037113a24e444888150e761ce40134cf38f2627da678c227052533be3ae871f09ce1a9a676c12106a133ae0a7835099d315744f74b3f967e208a673c7570eb200ba672c249048e0b92671c76110453386117834e9137226c01b4cdf84b208ea66ec4f30d5d2fc62348bf099b71e8c66cc757098e1c7a66bc1590cc53356246848f08261102669c61b10590196032837705cd33461bb8818999f32743554897804e248c44b4ccd8aba161a665c7ef0d29332639486ae998f1cb440b4cc58cf21fb2278c7e509e21faa661c149081933060bc840a997f19f44fa48ed91da00da43cc879000d23e649188f8997b0a94544c0271512237247bc93511ed32ee11a834e9973244c47ac93911e932de1c18822996b1bec2dc881099671cac4fb4cb180aa04740454caf83320742656c01901b132ae0cd834e995300642dc80e0994f09541a74ca5974627ca651c4510d55328629b8a6f94de00da64fc237069d32760cf82e49937111c3534c998ff227ba64bc143023605fa64ac1730202055a649c219155932462158525094d323e3e2819f052a0832646c73d102d322e2658428991315744f84c8790d2152c3f54c85838e2c7a641c4510d4d320640c89fc98ff0d5c1a7811f15212c5601b889b110d1dd63b48b148ee71dcc016877498fb0a9463dc0371136236a47ec93711f931e633e87890d6d31de36c8bc698eb20ac639c3af13290f4601580290eed0f3e1e88039079d31c6234858c98df2064636c1170cb931ae314882c98d325a45118a29136e0a8c1d783e098cf) (ReplayFast.packedGroup 6 0x36a45098a1b0efe37142e94da9860e1ffc16481ad0dba36a46ddc2e91b3b1fbc2b586989afb1c246be4cf383aa27c44fe882d105233cc6ce89f499e71dfc6e28cf29b3b0c1c0d686dd18860d6419a88230e5217343f7869697df0ed4415877f0f36371450a4be7834206a45c84b0188c22c2a457c7f9134d1c262ab8b7a8d6715642ad887683ab0b244b9896312ce155c30788290efe07544b58dc518ae25b20eac60f105a0ed41db85571af1017620f86b300ba28a451389691422287c4c281ad05921fe451283070dba35cc62189cd06c60d846d98a210cfe36745f386970c4618942ce859b0e6a252c4f08893111e357c6de826d113501760ea805d131e260c3078709131236cc450cde312f51c263078de312f62efc5b7898a8133159443e405d83aa1acc20f87091ba6228402e8a31142628ac3078db31bc6273a02ecd7300ba183c50d8a151b66272a02ec1ad060e0b2436e82e51ae620b41d483b7076a0cd402e8a1b13ae026418382c905ca0d642ce859b12aa27ac6af82950816056432e409997ce1fbc2e6405d835a0c1c172835905d21b742c08bef0b3a166c6fc8df71b76004c6af805d052a102c0ac8b01016a227c45780989bef27446dcc8230bf61d825f7c2e900b615fc2158bef0d3922864508db91ae61fe46fb4dd38e1207544b9896712da183c6d98dcd9bc6257a384c1d50e122eb44b34dbd8cfe0b243fa8e0d0aca21f40d3821f03291c260ea86b3083e1c2450d8a310c1e36f436e8db89b7b36746dcc7f9148536760d6867f060e1a5c6e98c428e131c246dc87f9145e34c46b98d9c9b731c2445081ad177635cc3fc8d9d9b9a2752450c7f9145d1c2616485690b020c1c384860f142619fc0d686dd0fea1a5c34c82e505d2012439a8737082e0d8c450888e8e131c24368859b060e0b244168bbf075e367433f81ad17cd36765168b6f139d1c2638486dd1abb1b9c4f14709860e0b242b48581105a20a41db83b50f321c2450989df0cfe06b444a87f50d320ba4024842f0acd1c264d08307059219fc0d6869705ca1c2419a85ce83ab1acc20f8a3312ea291c50e899103aa18343088dbd1b3a28cc33f82c912ea06b46ae830717ce1a5c172859d0b361cd439b836312ae27b444780131abe226c13681ee83ab264452381d51b3b1fe45224be78d322f9c17441d5859228cc4ba81ad0ad235741838d7305d20b946dc836306c219fc70686970fea1a6439a85651126223c43e88ab11ee087c32d865d00de10f40ca852702b6075444d46b39b3a1acc7088a29144e25a45088a25130a360c31186251c1e2882708c6b31c22183c4ce4e118d6636745228975148e28744c88d830c1a184451d8e0f8da23052706c68b0ac61fd2704c1650cc5305616486850fea15942b18b370d6e1e5c44f887d043e06840ca4b3783b2075c53146b39b3a107c3598a451452291c50e89911b060b2451d86850fea15942b18c151c122cdc4f64e0b86b60b9a704c99117b629043b286a9033e2e0c4ec8c650cb60af429287ec982b29144ba830705923824229859b0afe016c63282e70ee23052704ca4512ea1c147048b6f13b1382616483070ad20d6c5c18bcd05ce068443b88a700de381e0b0865c8d671acc4d44b3788a6166c59b4e058a5a196a359c82d10521acc1d7879316de360c4e84e0382b2102a700c6ad0d4e098c0e54dff8eca1f8a6fecb670a9937ee15183e09bf3376c4e24df79b9627526fac3611bb306a41724d9d8ff2107a6c1cd8318c9366e2b2856301d6298a6c1c7711046098412b86af0e421c94226851b16c51ace4168829075e1e4c6ec441f9ae2107c6c186b313fa286c513898f141a291c2aa8d9c8d671a3c6b886b31452283c4ff8a1d1b362642359cd710d6627bc5008981140637ce2ab8d9d8ade1734416806901d63672359cd710d6537c62aa8c569bdf149432d46b38d6626144c18bad183e26243bf8dc48d670b246f7855d0d6537be4f88ded8aaa1aca6e2c75b0e3e208c2748dc49bd72f6c4ee4de98aba315a6f2c75b10461a9c2798dc5825a17fa6c1c41f1b8a26a46b88d83141e28744c882c90aba37946f48c57147537a63ad86a9104609846324de78a4e2a326f2c6ef16ee27b26c1cd8312ed378e1d7882c966f1ab43538d290ede2cda6f0c2a305fe0f826efc3231021377645588b69bb736cc4f24dd98f1228d46d989d29baf1ba43544dc5883e35c46e28a1b131e2834523855d05921ace35987f49b8b375c4c88985130626046e28db313122dbc4c58783183d375e6b882c91b0629145078a1d0aba1fd42c38dd71706067c3428a3b0eb611a4357845313d9375e2ae82c90fea1a146dc4d839ae2360c4168829075e27246d98dd58f26281a6c1cd710d66360a6dbc44d0851363e3988a8a8d6720a43f786b30b0d360e16487f50aba20b441483af139636cc2e9c7931429107e6b883311b06363c51889871466284c502855d0592287c4b587f50b0e162441688290a16107c09e83b5075e227c4e78db71b660684515887d0e1e174a6e9c82d10521e6439a87371ba30d8c6e7c3b7076a2a326e6cb6f1479372e6d98a369b1f363c4cd4dc9815a19726c7cd8f1339371e44088ac9b1f363c4bb4dc592f6370e1d78af49b8303b453d4dbf95ea291a6decd731b7136ee6d9894e9b6f04f41da88290a16225445f85cd0cba))) (q (ReplayFast.packedGroup 6 0x2a32732c4e50a99398e1af8e6182c60f8a72fcdfb0cba35fe44d81151afd3976229857e9cb7049c0714e598f1227e209bc137009603c272bc1410c26298272ac67d0d8e1a6204bc58d0b0e013c04b4e53808615842c44e51951637ec5304e4f8a4e1982726c4c70a99392e22986aa9c830ebc1da83b71c8139266218dbd1c8f068453d4e458ac2012c2c44e419b7a2a2c53086191c81390e45c80f09c8322f45308aff02ca198271fc1330cb90176600805c95df189c5774e3d8a16161a71dc627162d38e63fc899a9bf718646fd405d80ba25da71bcd670cb538d657e88229c671e244c54e3193121e0c4c54e2f96b2208a030c89b14c238a42b7856d087610cc447806110f110c644d8a61086238a42b7443180ce017c447843110f131a64708a6090f731a43fa8699059e21ea634c6830d0221e2087c6151791017602e810f144e31a42f389f29bcb1e4c5104c6992d228a471789cd075e0bfc1ad8c99143e0cc4415882d1bca1d946344de58a1a0d6c6f2813507c538be5ad8a1f035a2d5c5a9818d14461ca451086d9182538ae51187831441043e08789a89c5315642ad88789c2f10ac3564e139136227c43e8431111d35ee0cd82389a3322045c1456b9b7a37140d088811c260edc1da88271c39043e087805d0ad626aa46bc35b1a311a6e2aa8a0e8ad735ec2b5869b1aea25c234dc56b1af60c1c4d3456b9af6235c34d856b1c52385a70ece1d02ca19720f5c2c905d201a40318dbd1b8a20ac416861b0c3238ac6fc889b14c2221c45d88db111e22d40b280f10cc60d142968531031e005c15481ea9c5709c413b827b03d60d140f680f10dce22dc711c88b002d37ce3c48a3c8ad737cc2b54d9388721b7c2b687ef157115ae164856b05d1174e138827b03d915ae6c9856b0ba537ce2e381a1035237147098881104e0edc1da8b171bf1220641686190c3620ac6e281a1059222026f2c5c71c45220671088810ab215b420cc4190fe92206440887d1172227c0788e2a9b272d6c517469b85922d6c4b58de505d2364c2b5c7ef0ad61a6c3948b529bcb2d6c4b58df3034e37947094e2b84ee0d1270dc89b111e10ec2ba4e139b8a20a4415861b0c320ed46fcc89b113e223c2188e2110f9235e6bd85c71bf2384c30d861911ae275463a88271c52386c7114e29859206b436e8dbb1b25388e6e282c910460d641a0833f052e38862ad80630add10c62ac84310ad9235e1ad8c431bf2384c30d83af105606a40d0835b075e0b242e38dc505ce018c1a0833f01e209dc45c88d70f26088a709c2c9105a0edc1da83af1b8a197470e81651c2638a270ec8bb113637ee57f865a9bf30b242e3895f075e0d6c415882d0c3618646e282e706820cfc03182969af737e46bd82ff132a37e45a98e17035a1ca42f686c70d2e19fc3b089a29af737e470e8dfb1af6386c3948be49af735ec4114dfb835a37ec7118b529bf706b46a58dfb1c372d642f68afd1c4137ee0d6819f0662208c2f6839d1bf6273c71386a89bf7209c30a882304ba0d640d6877f1c3638ac6fd8e2d8ff22822715c6e90fc938a6411835916e5389e4e786e91c4b1e244e94e238bda2d6c5ab8e218ec228b43c18a2a9c3f27443c189d29c3b387441583a918ea2d4c1648c4305d20d640348e1f080e097c54a4e1f864624fa70ecdf9035a385c63a4e1b8ff2281270cc7f91391385e5ad89a09c2b1f143e182991acd384e39485ed152a1d8457e877113a2274c4e7867f035a1b6434b4df99bf2384630a87f912c9383e11687209bf320a46e68de596ae25bc3c18de49bef0d6c6fac15d07c537ce1b082c9035e09144b5833f16b60ebc4af4de5831a25b26e2c2c906c6260e03582e6821f01744c1810f135136c638984dd0e3136a646a8a609af31d7c3574af78026123a087caf70bce043c4fd4cf38e7e1c3e29887c2867719fc39a8712821f258c183833b0c36186454a810f138e0e545ad882313ea1ca43b181ad0dba1c3a087c2c9075e0d6c0874c99835a310a34ec1ad0d39260e02e898313512fbe3c48a3e9307260c57bc5e713fd260e2f3898312c50a5e13b8af6821f0b9c1a083e11a320f8c022810f052e01bc455889e93070cec30a8c988e1f304c4fb433b867627d45ad841f9bc6271a19dc1ad1ae6271c5ab89f90db22eec4fb818d8bd617b46d8405d80ba06344c8897f130a263c4c1841f130e25fc4c289830aae183c2e685cb105a20a419d877f0fea37143878988883f155c30785cd105a03ac1da833b1af106360c6899e83ab1e24511418d8592017420f818d12ea291c4ff8a1d0aae1fe452283070fea2dec2b7856d1ba601ac031841903aa183430885d314662fbc5c18c4306b22b2c51d868d110221dc45f888f02ca137c3314bef8856067c0d086ad0d5e21dc43e86bf0e521d6c3b2888f113e28ec52084df0f0e1f0a2e9c1ad1b25075620c85cb0cb6136c27d888f120a21dc34684ba831b0b2402e841f03aa22bc2e9860f0c3618644f88a1b1b52284c5f78a61113e226c45d88db19e61fd46e98b7b0ada15bc20c806b00c62a2c43e84df031a198c5c181649ba70c1c6dec2c91be933ce44589f1060e0b243f785590ab621f40d08b8305d2310c035806906c2059454586630a4a14b426c853113be005c50b82a90dd607ac6f28dff031e28543bf87188ba7075467988291be6) (q (ReplayFast.packedGroup 6 0x6b45dd487b90ce09da0c9c19312b50a5e488853484ef17dc76e419384ee21ec14b89a513523a345788193134d1a7639587c28327064c18386e3150a259c2f8869d0f1220ac1db89991ba60c1c32b8dc512422bfc28484890872268234ec2c913c61a744ed4a85860e259c6e98a850f0620ac1db85f1132e2b746cec5e113392b76311830712ce374c32b8add13312a162f886571d9a2a144f289f70c46189456ecdc51241259e1da8ebe8a5f1dbc56e4193860e374c37186570c4e187c6ce81931cde1e0c415852f1ba2179c4b389989ba30c1c5098dd1193139be6ce861f0cae064c7378ed70bc2285276bc61f1dae3b640d68d929db306345094ed7831a27c2737c5e71b6628520c9c61f060e0b244ef89e30bce06b44ed82e900d2064a6cec5e10c3e2a143c1882b0c4e374c37189df0a5e373c73785f113e12a167668b5b142921ee13b829705923a3443d8a85148617dc7688a2f0bc228642f889fb0aae3b746da8a36950b26a418382c90dc63a3476b8ed91dc21a760d6869d05d2367454287f49dc33b5c16485f70bc2284c2ab87f51dba3b7e3428a2a9dbb338c76dc39518c53b667688e8c9daf0c1c3718ed7035a32641ac85f10bee338c5dd89f69daf3b442f889f4950b1a043418a8483270c1c6e989671a26187c3138629060e374c371896710561e440c94ed58bc227c243dca3d147e0c1c1ec84830592374c2f889f91da228b40d686dd05d201a46ce806310f6222446e80171da707cc0f7826d05513b462fb88f09d9f2bc44d24dbd804e245a542c2c91b7a37141748a85111d1a7621d873f0d393b365658ecb872e23c2764c72b0d293b1e0b9840a84ef397c13b8ec598e62b42490c89514c2248431585571516388e21a856c84ef388c1648a3d13a60ebc1ad8dbd17060b9c1a0833f15f220ac0d0813b008a044413b8037112a298443c88d91172088c70680f09cbf2bc4704cde313a52fbe2718af6852f3a345f782971c1221b2711c30705fe2752704cc7310561e247044193913e388c0c94e098592195c51e89d3060e0ebc1ad8e0905ce0d0419f8af910560f8c08a813b04ee397a704c9d306b60b2470885f113f10a5e43089a88327298446a88b51ba60c1c16485551b8a0a5c3fa8ba105920b8c03181ef01e2064c7044ec380d215c24b3c61f0c4e0b246e28e2112cd2fbe41683af10523894414886117dd3b0635a87ef0b0d3afe3c8882a9d7b3acc75dceb7111e3ae63a188149d6f0da440c4eb598de38144474eb386ce3ac63a288169d5f10ac5e14ead84e209ec0f84eab83e207bc12382a89d531cec40b430b8616058c1f24e8d9d1a25da753c7410f893a9634481d70d6d3a8e21284e708b13a8623484889d3f222c4494e9d82c601ba74ac65b026a198a66eccdd1d293a6e29884e30f853a6634687f49d2f1e043e14e958d5e1aa43e786eb14be115a749c5570ad93a466ca8bc89d1f118c6e64e8d80ba26aa745c27904de07c2744c5630d0e1fd272fce5f02cd017602e899e9c331aa435786ef08ad38461828b7280bb300402e4dcd8abe161a0f5c29f0e8a1f1202ec1eb1c32384470c805d03d625cc42d8dcc9c3307ac02e8e1913513a1e2aa85869d072bc451f4e1990b6215c7418af10c2a3864742c3af1bc13a0e4e983af15ea38b2740c81d0e3d37861ad8de09cff14442a84e7d8ea61a9a73cc2570e4107ae60081ea9ceb1abc739c90d0e4939060358ba09be728dc33f8a2e9b2b197432d813102ca14c46ca4d9b875e235a0f5c1eb133d14be297872f0f8535a607385cc83d701746b4882d10520ebc6f981eb13512206009848a83d735a4414882d075e017473981eb1ad201746cd888100ba35a47204e7182ca397e44a88be9c8320b41d78d7c9b370c1c41683af076a374c5c38af10bce390458b8e6d1516196c26c85cb0b9e0cd46cd81a1188522061838dd3110139064e5885f142d38de08e8055010d35f64ca885f134935a60f5860f133a34662f389a883d707ac4cf429785920b9c1a0833f00c604ec14b4967876a0edc7098895124218ac2aa856b8d121fd20f5c05d0ad607ac41683b7076a0ebc68c89671afa258a68cc82d075e0ed41db8e71060a38dc3848d691431220641683b5076e20a43c78895117e0ebc1648d191cbe0d8c17341eb8c1e186c30c8967143627c450c88811ba639bc0f583b5075e22544e588bf10be059450b8d670cc535a641683b5076e2c5c73a4d1982ca22ee6b386608ad7017445d89a712b626646b4856a9177256c45d8d191331382611183449a33171c4d388818c32186c73a83b5110122ee4cc85c7134e39bc45d81eb860e34640f548bb860e186430d83b5075e31cc4d4885f113639044d288bb0a6238226b4c82d075e0ed41db83051ad238de4fe89fb138e374c42f89f9170e38da6b4c305105a0ebc1da83b71cf2290c4ea885f1b7a02ac6b44e7b83420ba273ccdfb1ce939de3ad86ae970f0b241b18b86910301a418282c911020ba273ac069060a0b246e982e9034210c2739c95f10be1e244b74e71905a20a41d78e7113fa271c42f8e589ce320a441683af0ad637ce52189d510be37ca2b5c82d075e0ed41db8e6f1c3907ae183856b03d539be1838dc49cdb0edc1da8a609cd71d244854e63875e398a02ec05d12ed39a66378e67905a0ed41db8819102a196c6fd836709c2) (ReplayFast.packedGroup 6 0x2a3a7fac235069e0a443904ff3820200fa7f8c26f1d7d3cae1a88357025a095c017455f9d82161c2c6879d0fde157c2b08f2a9fdf0c6c18e801a9fdb16f47f5c01b09512dc63958b708ac713dc096802e8133158c04c4ca1859e1fd209cc60f183e15b421d843911e220b46fd865b027209f46504fe98bee318c57e8fe78716208a5cdc7471735149e702865b0cba149c08b8a8c9fcb217c15f87ec9fc720ac57c8f9504e229827f0c027125e1d2a474c4bb11d222e27efc5311f693f763c089889fb7127c5af4fd985422a326e6c4131b993f5e096812106a53f567948ba09fa713d422c4fd18c3e20a27e7c5af01b53f3612e82c49f9708fc1334fc98e7a2ada7e3c12b0bfe15f42bc84a69f8b095411c4fc38246102a7e0c12702fd3efe09081069db313fc76c4fbd82563eee17a82f9063607327dcc12b05e93ede31483b310613ed630a865a94f310ec2198a789f672b2423684bd08413ebe33e8fb11f5e174c7d9458b8b1614242c44faf956e242c7d74fb3966e29840f6824b1515174e0ec85d30d6d09de43082769f6306ac7d7c1a314f53e8e0d382cb05d11b7e03486de9f1b1bdc4084af780262bdc7c6848a8dbf1b7c7d14cd786d606bc17648ed8a4a335a1dec8ed07793eb6049862117913eae3638469087222027d0c0131f413ea61b988189f4f18944164fa5881210143ef886a9f4706b46e887f115713e86232848a9f3f0ecc5464f9d8c3e20b27cdc60b17993e662aa858a9f2f148438f4f95826604d44164f93859a1fd27c7c2791f1d3e460c8818705c929de53b81dc9f1f09b41f04f8d89fa14e27c5c66309fe14da7c4c43916f21fbc2b847c18f820f9a7c3c38905f13e161518f838a661f1a6ecc36b1bb13e061b582e51eff091c1f04f7d86da05841f14f7b8b3a15fa74fce9f00293de628486b49eef0a441ea4a93846a2a4a723c1a91c8d260e1b689829eeb20b457c88a49ee721e476e4f7185160d5a7b7c8650dea20427b6ce2914c13dae3cc889a9ed3217c4114f678e8e20527b2c04501dd3d8e1ba8eb09993332440a4f618b9a0ea4072835091cf220c4734b3d90be2cf27afc61517a10fa617b83e905f13d7620a84b89c7f185c71f4f5b9106239c1bc4f5980d23b8a7abc7fb09013d561be834e9bef0eb46fb4f53876e334a7a8c5570add2c4e3c78b129e9f0f9408b83e09e9b137c5e14f4b9e920f8c08a8ba09e9304645d04f478f8e0f743314f45834e38a2313c62715d93d0e1b288169e8308d43904f3f902a1fd4348856c9e7b05ec2064f3b8dba06b434b4f3982aa053c1a94f378d66230c0d846818d021a0c43b4f35807611ea799c7890f893cc62348bf2828b038c06f814503013cbe3aa871e9cff12ac73f84ae9e5b155454e4f2b8d72024c59b4f299c4206bc0d3806b1e4f10ec2198a7a9e4b05341e64f2382920602790c6151a9934761318d1c9e3f1d241b8881a982706bc6094f1d8ebe1d740174f1b81060bd278cc02b00521dea78bc35905f13c5637a84ae9e2711b42378a629e230e641cd802e9577208c1cc839b15752cbe41186a9025a2cba787c54b09593c3621184809e170a9c1f34f098efe1f92783ce8513fd3c1609083549e070d441ab8257074d3c061a8825706ad3bfe139818f04413bf61a883550512337a77dc1c70d513be615186e30f8d3bde3f882e49deb136c21e4ef3838e3bc63af875d05e60bdc777c129005d29e60d38a789ddb0dd4775c749102d3b9e34182cb0fe93b9633e86c10f121ad43c488290a123b9c4158ee502821b0433e873d0f86226c442891112061a54284841309be11c430a85349dd32a2c76e4ee78f121b0433e873d0f86121434a4ee584f231e2771c36505cd3b8618a8b1e8147052c0514edd8a123b660a08a609daf15fc0968ae29dab1bcc00c84aa950f1a145434ecd8c462c5a64cc307193139be2af8878866b30040c98e8d066a26a47378c7310c60b245ab8277133a3b2e4d18e858aae315a737c5f1133138d63118828982b187c502433583263a3419a8c15134d37460d682e8982b30544d4830706b232641d78dd11db6273a6e8c2c9075e0cc43b285f50bc204b456989cb073a155c12b826118ae27446bc87250e42146c5b1c42516c530564d4885d0bee38d25f1c2bd081523c62ab85cc866b0ebc0c98335148627ec5b789d4866b0ebc0c98e8d060e0cd42e789fd138e17dc57e8be3193223c44fa4be393fa0d641b1836106662f8c4fa885d075e271c4138b5704ee27c44fb86230676373a5f1c85d075e271c1db83a91d9a2d6c4fb89f10c46318c15e840b0cee1fb435f8c14866b0c1c1d783a903263a3419a8c991ba227f44e389f50eca3b2c42e8c63057a102c33b8be29ba33a342e7c5f11351141e15e87e8866b0ccc19a83b7059237442838e6d0b9a1fbc2b2856310f206840cacb370329141e41483350a0e173a716c55d0b99382615481ec9ba3374476a89fc9ba317c42ee8a1a95bb0cfc0c482450445248636a896a832730040c9487b916604da0c9c19312b50c061808b728327064c746887b12422b7451f8e8513ad2b7656e85e11c72187c74289ca95bb178450b861f1c59248649089a8950b12442118458924326944338ed115091b6636c8920914b22943154a85934209dc36c8921134521ee43d8e091d0a265243dc1931d1a26a443d8d469243)))) (q (q (ReplayFast.packedGroup 6 0xd6417a518586be27228c1c01b09590b1610a821304b60b128c0cc59011200a40e64c33862230ca8bfc25b058545f60e48ff70d5d45ee23b859699db13dc42d8ced0816049c536802e99db13dc12f8ced005d3dae3cd8f6aa2f301fc17a4beb8c2a20645f58af48fbf1f7c3ea8266956b0e4455a4e61861e39828bbc38b19c145d649f9173861e26528b2c94f061e27425b5cb6b22ca45c6411916f8bf23c423bbc39305e6208c13184f70eed45b60dd86aca2d7216c6d951698be6339a185c2a30615459e0dc82f2a2cb1dac788516392ce458c8b2878f8f1e38d28b2c3b71d773acc75d516392ce3acc4168af90c4a3aee44d8ebaa2c31ea401f515f846600fa8aec6851b49456e1aa814d020d45661c0837f005d455e1c6838b005d4556425915396d645461c58c6497d30bcc5f482f89fd321747f4501f84a2407a7bfc24d1efd453e083802f029a0e2c115834ea29b1e943d3803ea2971b0c368896aa29309447ad4fbf86aa0d3c0a68fbea28f1b0c0d78ab704a20b928a2c67d0d861a528a1c7550e4545062f485e5005d44fe13081d0a27b3c44411913b84c60be289cc6470c9200fa89bc1c71df61ab427a8ff68a9f19ec277854ea26b099413182faa26701fc18a82f4a26318542aa8ba319a219745bd8dfb105a3e5413e8e70a25f196c703901aa25b1d84390512b87162a52894c121217933ae0aa8ceaa24f17bc892c5f3005d448e392871f051608e2753c2a11d4d4486420871ea23f0a2411c511d8bd617b488dcf1119c5446642d818ca22f1d946418b2e9a3b114c35386ad1a5234727c6c32110ca3e3288ac517084e1342889c00d099608ea888c4c7221f178c01740a1811e028408789808273307c2ab8789027142f60a590bca21b03ec1aa510b845e1c82884c7931311441e37c90a4a20b06c40ee88a31185440e15083e0a20305ec33d50ff894a12a487ec0190b7d3d962e885cb02763d9287dc6f90fd943e610c8266a1ef0ac43f450f5878e43ce1e2803ea1e30af420750ef8142003a876c15100b143ae6f787eaa0c7418c103c207003543a61928cfa9ccb143c73250e78136003a872c173007d438e7468978a1c31f9486fc25305814376336817919ce1fa2028c05101dd436e0ae8d66a1b3147458250d78f262c2286ac4691611434e37a854b0b663dbc191832100363c5425690d188462d72867c4690d8a2c22866c6f50b661292865c4e909a54326305865aa18f26e40d6895c926f24dc4ad50c582a20f32861c5db02420412860c0290c0d42fe4de873d137142f602b8104a1771b5c613c439184d42e636286c113cd30f633e8c3c9fbb3f744c54a7d8ab2069c53e50b7a166176c09090b589de181a859c50f09ca1542858c3a10bb604842798606a15f1204856c4ab095a13b422e50ab85060852854c42b0955429e00c8216a14b006410a50a3851e00fa6cfc7ef1b3d402639e8be4866b0b5419a419383ce064a5b9c30916e53f26412900880bb0b5402e4c138d823f223d9c73718251ec608e802e8c031ec401e87b28bfb17f401586009b4715746d1433583ce0cd2850c6d7119d064e4128192a13f1cf43e24ee385923b8a804c2d5032533763a98cdc80bb209402e44bf897e4022801c67f2005376617f8dd892171b1c4854d518a4235426afc6e71abd2e963428ba49cd71b1c7354b718cfe2dc277ac4151de942763fb89aa9af70a1c6bd4fc583323f12051c0570145426e21584a4a13312ac28884aea12f27f4523810f141942560e586aea127016c17a5091902a1ca4847d0171785423600481c118b12e2e0ae8b8aa117206432e825121133e5429350579fe2415a843c90d069d42163658f30a10718545df4aed8c322bb2840c08320ff0c6417b507d8c16172a56ac1c715a941ee4328dde91cf06640e6437b91ce0dea581cb03094d11ae23586b4a0f316bc2535077846e1c8283ac009011541ce18c85af010633ea838c3e307ce09bc1534ccb999615b2837c00d08b941b634181870d2d41ae39587c497771b545dd50698f3e20ac13c905ea0cf14ac3c787c29dd70d9c7755065862a3c6a47cc8f911bd418e78a8f0d095941862708662849309241534e4f8c32393a82fc67d0d6d4176399867f171a416e34b8359033e0bca82cc741111d415e3c887c6a0ab07941064bf78b562fda829c55d20a3187c5bb4d23889a348a827c82d027a1622826c371102e092c1f34fd985363f62825c74505421f12824c6a70d5e080c38250478b96205425887290e3d411679f843ea0870ea46185041900a0bd27f1cfe307c5249644289250c5940fe1b88eb0a07b024c3148588a0771d1440b82490f8938f62868e3ca073070417c503787621e7c41550358c3e2bc2819c42b166540c60c887f4a05f0d7c40b502d81120be2815c37107c140a627f850d0f85409e33e8b78a04b0a8c1f35023875e2b42810c4691615407e12583e0a03b040c1aa501b9b7a14da5b8c6d716e140660f282109cf70b2c73d501788561a9a80ac0e301c2014c0545013885640465998814a01f0c4400980b2a01b1fc4174500b895a3c3425750098eba112c38f851f0851401e15f87e4a00b0e241a750038e561c42800c12b16be002c0444fff846e1c927fbc2f705e604a47fb4ffd85e63fee1c28387005d3fe617b82f30d521ab409484f51fef09940174a8f846a) (q (ReplayFast.packedGroup 6 0x13cc5428d2d093e165c0a8921fa4760f5a696c4f308be3a8c2f48577258d0fbe1f786091a5a49042f3921ea3a3491440a91d0a59f0f4c437918f8522463a966cab505e90fbe69683ef25760f5a957c4f31d464abc22c52cb90ca141a1f7d2410bba00f49348d2d2282179c215828905220f3c76f86bf1a820ea49548507241a0fbc92c87dea5934b1c2cb8c4702a2494a963c597217a176a696c8431a5a4b160058425255934b692092bb2282179c279842b08b2126c69692bd0d7e0f3496092c39dbe4aa692292a8a583214c3d48506a57f206451389d71cc2255295ec03f257700ec0a68ec9988e176a696d241093645042f3842b05220a2414186bf10721fdc3f48edf0dfe34b40e1826706b23b22955ca2f1486300c51e4ec9a48a205c764524189e610ac1d0925b16ba002c95392ab0bc2176c0aa884324824ae63fc92b78ca6494e01e83d6a483210c0aa8609152a490401f83d30a42494c15e9260a4832a5435f860905060a241d483cf15a6490413352b5978627d2955cb5d07420ea421586bf2556488495852b3a48a2052958c3a116ba4abe00592ada54e176a955c00b254e210c2ed52a9902a3b22953c121029a0412952cffb05f140268048a40a54708bc4208720a54329146f189d4a4bf28bc522925f14854a7e148871ea33726fc51b919b14854a7651d89ed14822c94507529b956a2fb293ec9e512da281c93e894ea50b489c2aa928498bb28ec52389ed14823174514529992ee31247e489bb2446315a94bc82d2517270c9458a46a4ff28dc93f8a42a5274a4c5235295905a26aa949ca3b16fe2902948c5530a4538c67188990a51f139c2128456a51b291c5688a3ea33728f48cd898c8327270452389730326263a945ca3b1482466c4c85289956a0be2943c9b31f922602942c72d140d4a0e4f68bd1141d4a0646b8954a4ff27a45128c5d147949f62348880a4f728ec3968a40a4f327dc4f789db210a27e293bc9c9138a42144e94bd585922f5293ac9ff138628ec5078991059237c2939c35b16e549c656389d0a4df00f41e651e58c1210ac35f8653001e14842898445089200bc400850723c949b6320803ea43f0ea4215921ea18f431c4bc51cd8f2628e2696d1cd24ca47446968f42a4d70c6417a5269893613b42a65267839e099a52bca57134d494e1d49252a4cb26ec4dc89bf152e26f2931c2c9175d498642f87e8a463015491851e9a3d2290a92fcee5147949764e0898f13ae35cc4b9525b893613b422f5259833e1a6222dc4910846116a92bc9cf06de261a92ac1bd04cd494e4169242a4a318241d4921f8d7e487a927ca3d13d228dc8428a0aa49b27ac51c8a0d164a28fa922cd2d248a28c2925c81713720d944c3524984620672923c3c9079600fa922ca390e5628fa921ca45146628ec54b8a40a483067c4168a3323ba28ea91fc82d10561e248fe523d937e26c45b98940a4770a441448720a13f25d45238a331476276452082a30f02427a91ccedf241548de43487e8a41f483c522520b8d32482c5195233a46648d674689c0a4673a344e189b91dca26f2918c11d020948be35f86f11d1a26bc4e189b3243226ea916c98b13022624842897ca4570a8c3c0872d0f8948a606f80e10246022a913c9f90aaa2822912c68513ed488e4d9855513614886304921f905a350290ecedf242d486e5158a0513c648662348ba4a42f1a6469f8989035a25b290ac3f507e21fa2909c699146148464e88b751311483e5638a369a833504523520da41220aa905cedf10561a64904c7931455481e9038a46a2630b0443787e897d72fac8985207948a25d45198d491e7626428f2d1e523f5481618d9166a3f727ac8fd8a3ea3cb479486b520386360bca86bca41146a28b450491f121ad2f86518897317c2263a900c793106147fe5238a0d0c2a289a8f0d1e1140940264ba8a33201226428feca411412185451151fb941a421451c51f9941247de8f88586a3eb28a45ed89eca3e72e7c51a51f188d2279a8f7c1e303393b2651f8a391d9228c276fc67d1dbd47ae8f58a0ea3db0ae438251e9a3d228f28f5cbc313fd47a65bf8a36a3cf282c30a8a24a3cb2bc46a051e394722eec51851e18c2a287a8efc2f305f20c6404451dd8cfe1a628edc9f513ee27e454b89faa3b3282c8ebca0514122a5c50351d5930226344c58989164a25f28e9c997134a268c62e899ea3a3473c52151cda39a26328e7ca3f14722a5c51851cd9316262454b8986a3970e3401751c9805e131c6a951c78e421d5c67391c59ff644328e1c28d07a9015e0a58057015147064349100a37f074c8dec6c320bd46ee0e3831305f5056e0ad865d027e02d28dcc1d9236f1e5c35b4e0983ae38228dac439171e29f655c8e210aea29f42b651b38fd21f8c13f82530dda0b028d8cbc30ada155c50051af888612a48d6c4e5085146ae0178ab522f146a62798ab49687152c5a150338f8640cc24451a7a346020c2798c651e2246960e182faa1b7027c01f4e9f82c2058c74f4dc1a1b60f92073c0e71b81468e0418f7aa3430e84254519f90962daa8cec8b301dd466e1b28cc6a333069c43b40878afe34a40435197856608328cac4cf0e3d464e1b783e2a3232404449518f85061fa28c6c877085a01c28c5c7eb0fc6097c16048c7918e224a8c4c4cf224533de67b834ea30f) (ReplayFast.packedGroup 6 0x13cc18586350bc20f0c1d483ef107219ec0ac89a9245635d497b9193262327445bf89d2a45728dc4b88a3d24562752987c781178d0fbe1e18ffb1ffa0be41978839019219ea185cb5d07860f2c27983a908560fbc1858a95071620e4717430b8652181c185812720290c2e4d4830b244e4a2e5bf89a287df13cc8cd860710722aea1e9c4f307de1a8c1e9923b25164c4498786f11c3217742be83cf07d24c52988c00d1d9235440aa803ea61f4a2c1e9923b261e1774988815507ad4c3e94583d307de48ec5af86eb262e4c3a98cd2b117864a1e9438a0ea62f175438f85210f6d3f6e2bb8fdaa6234a2c1e983ef24761a8c1d4930f08a615f42bb85e7079e494c1eb815107d24c54376847b0b2e4c4498b923f13854c5e60089a8a62b3a344c95313974626ca988d23f13214c3e5af8fdb09220f5c0a892db8b2e1ff2945c3d3108a1fdc94548458baa211438f528b87a610ac3fd928b0bba178496d83c7261b4c244d4530b937e30044c65309a5d24bd4981cae1138d4b6e91d92b722414a2e1e98ec907de48ec94584530afa15dc2f3914125b64c0c7309121099a43d2730c3a9079a4314730814701b6082c06e530387a648ec1d48705003e1e8c38f8721099a094c93487e910a6398419490c501bd4b6e1e98ec9251645042be83ef08a613cc981870525de4b6a981c3ef07a61a8c3d18721255b095c17c528b8ff60f4c1f786a309e62d7c37986eb251648ec27992ad078e4b7c303930182424ae62ed92b7899a00fa956c3a908564bd44d8896313f2271c6f0897ea51720e48cd911d0c0d3b2600584cf25590f4e1f786a309e610ac76481552572113498183d30dd21bc43fc92b70c66178c2f0803f005e0a24141826725162ad41e752b782aa4ada5adc85b16b538464ba89911c22255a97dc9db13e62f6c4fc529d9d1a270a94bcb7b12ad0f4e98183ef25721134223800d1d92055435184f308564a5c94e8a950bc2194c01e83d3047e2d6c56983f704cd4a760aa83a926021c1497d920f253a0f3c1eb923f06262ad414186670cd2103a983c6330cce19948c7803ea60305541e7925307ae194c14882830cca48da94bd30307de3b240aa86a309e64c0494b5305905a4bfe4f68a2917b6290294bcec90c624c0c1f7860907524a5c1f792b9089a13cc76486310c0e1a8c8cd52f59786266a967cae113914ae6764815525fe177498192b926064bfc2ee8ec902aa4b3c95b5297a5ea1bb494b52cfa6064bfc2ee85e70afa0fbc2298ec90c121a8c27983a90c8249a49678705079e4bbc94b52cf82aa0ea437692cf07d24bd2981c8431d914bfe764815507de1a8c2798b5f1c321bac42192ff26032a541e783d716b62b4c1fb828904cd4bfe30483a9252e1ff4962c6312336181a764d2c51d914bf64fb8ac713fd4bee974922f25f3300497bc98b16fe2622945d28b25d24a1c7e492c9978625fa95ec819138227f4521898f12aa0b245b9522f93fa2f0c506521f94722b1c523519b8256487a764c3ef0d463b242ee84530bd215f42bb92bd25ee466c1e7925307d211ec964922ea337179c2ee85770afa17a422984f307521c141e792ef2336494c23d92c925f1494e01d9252a5f348fc94e52f7a57a3b242be83ef0bba1a8c1d486ed25ea0fa41e752f59d1a26ec56389c2a57b3b2495e87fb0bce0fbc22985dd25e14bce5bf89baa5e3474c8fd52ef956a46ea95ec3ef1d924aec2f391410bd2177435192bd24d21f8401e850f0bb60414004823f04ce4bb61ac92e7903226a295ed14125ce0f1496092bca5cf4aec1e68291050620e43f4529f8ff611f2764c3ef0d4613cc1d4842b16be3f6c70c84a10922126c37986eb1d924a7c2f085ed25924b9c5ad8ad307ea0bcc975ce8d25d326c4911856ca5cf21c455d923f24e94a7e27983cf253e04ac30392c907e64a64970cab505e50fce1f983f50cf54a7e1e7929f0bc64b241f49299a53226aa94fc9a909e610ac3038121253e165c0a885db07ae00f462352b1936227fc7e4897ea43f04b417c4ec989e6386490f8a950bc217b496f92b125760f34918803d1d914b7e4278b5aa5634aec1d48181079a00f41448283188e099c2ed83591e22039485e897701b631241a0923c861715b44fc89f312c6251c18589c6a43f1fec95885e325be487a880c85522014b7e95d92310bb6311c01e83cd10aa19ec0bd83f307da0bcc046521f89e61fec95885e3243e00ba94fc81906b24a7a90fd2bb085626a496f83cd10aa19ec1f983ed05f6487c40c52df85120a0c96bcbcb04cd4ac6279842b0c0e4abe095812d1352206494fc2f9243f266c5e1897706ca26c2696c521007d0fbe1f78d2d0baa4a7c0aa921f07ae211449a521f96ba00346a8803e9a5b34b41f792af256215f422292df25c2450490f803b00724b5c3db8e0ea5cb095c3924d0f845a343c01f52e18dea1ff296bc15125ad4b7e1f792af256211142be849b09e62a1496f83c7078a4b84971c7ad007d4b8667e803ea5bf450496dc84125b5398696f89c1144e275c521898f12aa0d6c73052dfa5be26dc4d68941137e25e41b78e60a5bf206496ec36506be25ea96dce0f224248ec2ec90c525a94b664298506a5af053496ac059001d4b4e6bb8d2f13a94b46920867d0d3224dc863524193722b844e74d2d8ff60fbc69681550baa4a7c1eb4d2d87de))) (q (q (ReplayFast.packedGroup 6 0x4ce699989a8a66f4cdc4dc5333a666268299bcd3f13754cce4d18d611a794cc64dc83af139d4c7e4e083af13ad4c463c98c1aa60b26ec1d789d0a57306b44c752b78bce2d72910c2b70fd1483e2ee8b5ca3a30f4c4d44d0f89e611621fbca3113d6290c506846918b50f4e9208819172a3152185c6bf07520f4c18583f71a5a474422386e90fee1fe46879207905647963c48793146947461e983f71a5a0c2c8e885e7088a479492288150ff247ea8f2c3d306160fdc8e891410afa177469692b9001a1bdc3fb920707aa0dfc8f281cf24170c5c17a51e5a3a245041e9830b07ee34b495c842508461fdc2ee920707aa1fe42f385e9001a002c8f2920aa40f200490351d187a60fdc6968425061613cc215845f0dea1afc3fb91d1184a4b0a8eac6330a4530961c58c24a3a30ea454a802f01f648842ed43f786160f4c279834907ee47443518e1922821fdc99251d187ee13cc185834907a62a1422e84592282126c99283c907964c7a1fbc4f306160d241fb86a31c321fdc35f83a90bba1bbc3fc923f1a1f27b45208a0f1e6228ea1fbc4f306160d2421586bf08ba179c96143498dd21bd422c430b87a613cc1d4830b084a108c69692b923a21a8c2238349152a17841c58e2f23da00fc687855323aa21c41fb8267069a176c3049304a3ab483c41e85229a1f0c2c1e98d2d257247443518349152a0e2c8f68b57174e0f521a4c30b23a2113422386a307a634b495c842509e6343c95b85e3005e47541a487fca3db0a241418266869318c42ed834d0692099c14191ed07a947562f1800b07920f0c90785db069a0d2413382c70ff6477c8ea91fb16ea4c42983c72d13a54ade1d4860701f6176c304920f2609343e8e886a307a60c2c69692b9084610942798d0f0bc600bc983920b8bb60d341a482670fc24ada687d1d109e60f4c1858425084634b495c844d1a1e0ea430380fb0bb6182494a4d0f8792343c01f85130a86176c0908606a3a30f4c1858d2d0856482c99885e723a134b621287252476297c1a685db02aa34b2998d25b24160c2c211842507a610ac95c9331152a0e2c99b8601266a4ccc1df803f0c82148a999ca95071617849995337879200fc3238523107a208a99ad1db17864762999c87110454cc690592f188561afc96152ab945e28dc33f92aaa4db27d45e18a04a47349148ec86952569483e1e48647007d482e185842507a6483c8a092510616483c22291410bce108c21283d308561afc95c92390e060aec97887fd22820dfc1df83a91dbe49b42ed834d04ce067c90552f1a41e4504185844508560f4c21284230bba179c95c923910de481c1ea52398d7e0f241e18d0f007e1f8428985db0e063b7c1a6834904ce067c0e19213a4261a644e78b75130d483e185842507a6483c54a923924a308bc3925239a41e0f4c54a925b0616108c212842b25722d5c1c58d0f0d7e0f541d482890506099c0cf9238a41f13cc22f83d306161094211925b1a1e127c21586bf241e42c42ed85e3069a00bc5409250a56f1f7c133918f0fa64966291803ea4a30d241a6925123824cc43fe52518ffa350476f83a925e24834141925904cd483e1e9830b084a108c92d8d0f08560554928923b14be1e9401f4d0f87920f2c01f86470f52148a185c3d309e60ea418585dd0bce450495b8d0f24ce483c229932523a64a32907c30b256e13cc687926707a610ac2f3914107524c94922920f265f20548e752678dda1be422c4f35940e18545104d0f9a1e0c2c79a9266a5770f5495cc1552575499e68786fe9e6b114c3824d0f86164adc8a083d30752343c3518f3506fe0af4133822f25713cd618585e71a1e114c2ee92b71fb621bc90387fd25e23cd41ea5207807a49a48c74d0f8616179c95b91410afa3f6c1e984f3075210ac35f8a85265e0efc1e0837f057a343c99987fc9a1f2f84903822f1a1e499a903cedf240e48749065333a2820dfc952906504aa0d542eb93318146165a997c4f308b2126c54292b70616179c2ee8fdb10de463c3fe92f187aa05440aa8596a57f3fec9528255037a4caa95bc30b0bce17741e984f307920f2c95b8453257e1bb42a987fb08fa4c7c97852bf86164adc229870507a63f6c18583cb256e114c00f85dd078617a40c0857d09e61a8c952832901c6179c8a092bf13aa4cb64c68b7514854afe1e983c903c61a8c1e183a9257e0d64996884324d21f842878aa304cd4cb61e18839108246cc0ce932b86aa4b8e081800ea56f0c2c2ee83d3078617a41e58181079245042f3857d09e610ac35f8a8508b2128424d87fb25c6098412a92b725864c7e67e803ea56f1be495b82f506aa0cbc02b8fcea5c74a949714cfd8c8e1eb467e52b78d7e1be45f0931f045e1e8c95b8722a5c70f2c1e486bf26564b0c11792e30e414cae35f86f917c24c7c994c22f264f1e8c390531fa43a2682185cfdb07a62d745af84910dd60c2c98f5325a47608bc3908725264713343db5321939226045ba8a0ca63f4c6c91d9317263e13345518724a63f48ec3fe8597263b054401f531b87524ae64d592a3905648ae3c989a2a3272054422c9a30e5a26921f7ca95071638ba185cb5d16be1bac379849b09421a8c7ed83d309e61afc3fd830b07de178c951802e87df0f241e182c7108a0fbc54a912b045e099a1f7c3cb0792181c07d92b88617) (ReplayFast.packedGroup 6 0x28e490c89eaa7cf48244144d57807e49246ab82810fd14f968348a8ca493492401f502d86fa3b8481653e38f4647229f0cfff001d4ed638f92f10f6d4e7e35184511ff64a941a783510f6248ce115800e907f3f6c95b883ea41b4cc49064fa59d1a4ebc9d889b912ba1b644bc483f907e48cc7d2464f807a193a919c4f306913e967ed8d0f107e1bec7d293b51fb648cc41f939f0afa45049eac809255e098417a53b59fb6483a9cfcfdb16b94db640b89a89bc326944ad8de113294c668f28c74a5eb4a0c4ff4fdb907e1bc43518fa51fb615f42ee92af26294b164d591e526254abe40482f69fb720fc3778b5e9f4b1fdc41f486d85f20bcc18e8088907f20fc351886d0bce2d7c37986eb1f4a178498a85e10bce13cc2158abb273e21c27d2c86d08561fec2f392f490db4abc279883f0d4621b437586ed16be15f42ee8fa525124c527d2d36d1c7f3a3463ed38d138130a671f852690db4abc7ed84f3107e1a8c185842b0d7e21b45af87050bd215f48a085dd03ce09044358c29258a0f6415c8fa506b220644e08a47147e289c4f5878917b614cc30c861b0f8e259c63e4fa59f4a101c18f817f1ab600ec5a5847b0b2d4b16962938d1382291c51f902313ad4b1617c8257276a1c845e5877f26e121b67ed84f30d4610ac24884530de64c6443693e1258a2ad49ea85970256014c17980bd01114f860c9899318024e9e9d38990a7ab13cc944486d893612447ed84f310da4f8496293d50b2e04ac0298607011202e433d53e1a71a064a9eac49b09223f6c27992c50b2e466c17b8607065e030433d5319a45e4c649748ae125de4e7e944805b0aea2662977c9c717862722957c30b107e4f5495784530ff645042be84f30d461afc97786ed273e4f743bf87a327c22f2c50689eb17e228e29f0c2bd10a6102c203928927b64f7e0b7832ca7bb214c28388470a2649a29edc7ab22c14e7e4d48bcb27b14bbe41f93d5255e114c3fd857d09e61a8c21586bf0e0a30a69ed92ef272a4d9c40c8c29136630044c04c29a73e0d9461453dba5da4e549ecc2f9271b206496e938d12f14f5e59189b2a55f13cc351842b0c0e1fec95753d58ff6177421592f4a7a726a49e8c819102a315439693cf937a2b844e952f5a5ea26629e6cc7513254f2e10c8c310e414f2659b86b8a78f3f2460d897aa78b2eac4d153b3a7664a72988c9b7262227329d9ca4713fe15d49d98818a68f4d1c3c99312a7871f8420653c1935e0ebc4e253bf90521e4c9deca0727772f0c4fb53b9903228e299fc829267e20b29dbc2f707f60be29dad1d313514ece1ac805b05f14eb64cf93ad10514ec64de8fc913154ebe4dd8fc913114eb630a899aa3cf479c522469b8d3627fa9d4c86f27514eae336840aa75346cc3905313a69e306c98989b6a74f3f244bb4fa59f4a082420553a584524e8e15782669f2f13347cb53a1875e26dc30a89b2985326bc61489b6a73f25f46148984a73b0074195820ca73726dc4c2915d14414e663e3824b0f85088e1a1834104ea088a9cbcc0113654e5651f8a27141a30a44f5539388d21aea964d2c913014e4601f80f9271f4d94017538d86de26b2927d24f132e26944d18b2513354e1e3d18846913b265c4cf899b0a664e1a08fc11f11394e2e19480d8a7132ddc4cb53879d42265a9c2c9ef16ee276a9c1ca8714414e064fe8bc914193f0e0948fc2a6ff03e4007537d880e102c18f8c96a47b48f44bc48c7918e06c241fd2b7107d352e6a589aaa6f7014c0075377865e24ca921c6091a8e490a9abc31305ed20fe907883ea68b27d49ab89fca5e31c7c1458724a5a30c2449f483fa5e24b449a2883f26ee00e498b5377a5a24bc49a2883f26ee34ec6828652a6ef4bc49bb9344a6f31e244d253778c8200fc5ae91410baa08a4392537584524dd4007483fa5e220fc9a2537583be06729b9ca3f141a289c5798a46a6e3270463a8a46a6df00e43db5345a5a24d14858857d22824dac0e1936da5da0be29b5c9a926d34d9c6908bfb13714d9e4de8c0113154d963d782290e41492e92291cf0d2a492a978d2d125e14d8e0e182f2a6c326849afcee513494d7677289d2a6b70bd410182f8a6af3b944fc53518a36311a9a2c6ff25a34adc96852d9873a095c89652d1a68a0c2c21592d126a213cc7ed8b5d2282483c5429267057a4b6455a935726b61f3c2058b4b02924b6a9add2d91c1e003c94d935984aa1c829abc4f3156a2d748a082bd241e4d1418593570f9e102c20383151f814d5e2798b5d228215f4390825525114d4e1b28976a2bf457c3905351a5a24d1421584f316ba15f48a0920f08b2499c24d935100724d4c9ab85d90e3a4b649ac800f00b224cc04d832ea6b306f48f75357a6aa003c07f85db02a601629aac22d0e494d4e437934ca6a321bc8a6934d9a4a1fa207ac0f501fe4d34017534f93b227245d189cca5b33a349a752d38012448a968d3450f4613cc5ae914108b2126c96c93450f462d744d48935268a13cc5428459093633f418587a316ba450470792670afa10ac35f88471a721c842ec822904aa095c17c803f001e016404d92d325a14d3e4dc895d218e39529a6ce0f001d4d2e5068b7713d54d266248976a68f281c510930515e94d1695b933ca68735344d5534193d62c8c506533f8f264c1252bca5712ed4cf6215933b8d7e)) (q (ReplayFast.packedGroup 6 0x15c08185d902024944964818101b6003c115819d069e074c1ac927d103228344f5846926731a1435c52c9a7ba4e8c8b04c298bce0c2c21586bf18524b2437e8445107e48ce91992c2a59330a42f3914106161a8c226883f273e355c9fc92e31e01355e99d92509853179c8a085e90aee08f4279842b0d7e30a46ab8a8525921094963925126714cf61139258a59313cc6ab85e722820c2c933c42b0d7e20fc9cf92671e56176492894069aaf17742f39141047a13cc18586a30dda113441f921b0bb6040c080800f0456067499b81e310de00f46ab521b8bb23caa614c5e7259217748a0857d09e610ac35f8c29267a11149a78edf1a824fa41e9881524361ccc34c8a21140e27440cf8ba316ea4a94884534f884a297c928877f26e24c4c9a7881906be270a99ec5e725921774279830b08561afc41f939f24ce48cc90bcedf1a82485c8f0921d281148ce8a0822f267930a62f392c90bba450411e830b08561afc9198425088a176c38193bf1a824fa440a921b0e662884503861518522bd29dfc2bd150234e412b937ca4674504279830b107e45641a8834f020648ca0e7d159045e327c0e79336a593179c18586bf08a6113441f92c9267a4fa49d9cbcb069d4cf68a08725267717647805337857a456413352c9889a4504279822b25c63caa334c6e90dea117a11ec23d0ff219a2955d15906a519a611e87f70cd1490e4d78bdb136d19a6334823d0bae13cc1859243152a17842f3864f2556117c37d93171e024abe7d2880115753e967d2929c96a7216c5a952aba486178432785e70cd208f430486ef262e5112921c669047a1824921864f262e512293ac40b101a1012921d2430cd21754304842b0d7e512c97893f0a48719a411e85d50c12490c69d871f2891490e11e86ef0cd2175430485dd0c664ed4a224669847a1fdc3fc823d0dd213cc37a845f0bba179c8a0857d0dee175c185842b0d7e19a479593d51d1a4cdc91a4669847a1ba427986f508be17748a0857d0dee0d242ea830b14be2a047cb8d390efe1f4c117825704aa194c0a4840b255e19a28faca271bd726dc57089cc8cd34c4c94e423da8aa37ac321823d28a619a42f086090856490c22392751a8e47d293acd47148137ae99e866928aa10ac99a8669047a178499e945528a6182421584471bd6289451e8bdb13d137ae93a8bc3141237ac501527593f227dc4ed8b2513dd43de2eb8f2a8cd3515430493c50cd226aa552c38b154919a611e85e1152a191c324884b24d200fc3d590f6847b4cf4a2a8609085608f433386431a8e4a4a333d22f28422dfc9de423da8aa10ac99d86670cd251543219453289a13cc99e8607025a049c014800d0bae1824185842b0d461bb41a8823d285a4cfc9d951d78266149a334c4f3267a199c303812d024e04aca2a94530bae1824185842b0d7e19a4323864924d200fc91091d7245e49b41a89434a3af002c21586a3088e1bb42dd801f245e475c9c682fb1a6a476e06d832ea3af48bc95292ef16ea4b22334c42b277d199e99e945508561afc31886670cd2476c9558bc323ad19a63188635267a199ca2994550c12111ca22466789e6178c01786650cce512ca2a842b0d7e0ac43f4877f0cd218d430488291a8119a6a2984f328aa18d43188669267a1824185844728ba49d4a0d545d89e6178c01785d706163c0299ec5e728a61134a2a933ca8b70f4c51389d728b32f344aa4c2998523502a2ad4530baa297c7cb92f10efe513401f864928aa1824215882923d5515e69c8822a8ab17549788f97007e19249da94530baa4bc47cb803f0c92179c540914104a6095c117814914be1dfc304830b1a72102ca2a8d4d285e270aa2ac829148d514e2eb84f306163cac41f545184560d5aa27c089126551363208645007d512e3198637007d49de93b89d0a89310ac35f8d4718ba1bbc6a0544786fa0c5ca1e54459a8e4bd2a21c9a128834d7c4d4543f84ba0d3aa1ec34f04fe101aa1dc9e512da26244fb86df129d50e6351844b274745649d1802ea86f0adc205543393ea2ebc5024c29a7d230a440c541ba67e4bd293ac6370c621824a198ab5283649d2a1acd3f18aa4ee2a19c8690c66102ca18c2b7007d07ee159840503f60a4aa17cae113b150b637682b708161f3c0f08292a85725fc0d68962a85345641a75427941a27f42aa934aa84b21ac9be542386fe4e8aa10c9f9178628229d1c2272745507e4f1941d940a2f444fa541b975650664f289f717a2281a9fdc22727f6099aa0bc227069d5056159940aa827486c519541182523c0aa07c2c10fd150360b09070a817077c14953e78f2625b2614cedf243620a434a8d3f04fa1d2450389e51852288290bcedf27ce485ca04d2b90d31501e4d0940597c234fc4d152218f56214c91053bfa77e47aa6abd2691aad500e07d802ea7f31afc1159401069e074c1bf93f923ca2b944d153f9932228ec52393f915c939be53085611cdd5006115819ca7ff1b644ad53fd946a2bcc51053fb83ee0a4a95cd2b912e54fe69fc8a4127ee27629fcc78316ea274a9fbc36f198d4fd69c4899aa04b28d44e8902512d94fce11b8356a73f20fc185939f09e615f48a08ca79ff6329c95253f19a8e35029f7c37d20c94fb63048baaa73f20fc18584f316ba2d7c7fd835102064e7a9f5c2f901a20bca9f4ca47141a) (ReplayFast.packedGroup 6 0xe7e279834901a2117411e90b10bc60e842ed800b08be127c92d8a8508560e7c08292c70076050c33d84111a724ed2208c6bf1dbe48e4434930c873f1ff4279834901a20e8422e823d2162178c01792511dbe117c24f8a85061610ac35f85972552176c051800d0d7e1be40f089a1073e1f3c5a180b9194e5012068c4110fee19cc2f0834901a23f6c11e84110bda10942ed84f30cd22d4c378800b020a00e4163800d00762a5435193b5047e099c788929d2632264a339c4110fee13cc11e834901a23f6c2128447082219a4005830b0bb60484082802f0c0e00ec0a193b527a6219c2a7880f08120974206449b900e20042a744118ce6104454a80d11fb6126c66eca5f1502095c54c449b8ce603447ed8447061608f41a484110ff6493c223842b0d7e4dc4425849a8ce71ff427986a301a23f6c0068425088e104454a800b0bda08f42ed8105007600e466e8143217a03942f0842306924b1c2e28667011619ca66ecb5715a61c149da82b91f9519ce9a486730dda21c4411835913260d0441fcc73135519ce00f938a8ccf3c449f5441181a23f6c212800b069208f4279830b0856176c0908105005e181c01d8039028610443fd86670ce62a0412b8253107e2154205483f88564c32339c7b5108e21549e8922e8ccf03447ed8425047a10443fd85db02420d242798607088e0c2c21586bf26e2214424dc8470efe20fc4cd441181a23f6c212823d0bb6002c0908105007200ec279802f0692111c211800d0d460c2c21584110e0a4ed411f849b245e4ba457092ef05724b5a24dc4f30242181c0828143005e42f42cb85a30ce640049e982b908164a241ac92bc89234e344d4441181a23f6c212823d0bb6002c090810502860d242798607005e111c21186a3061610ac2088cdd14be2a043e887d304ae19ec205930d09e6048430385a320024f644d444118bb60484082803900761ee43fe84f30242181c01790bd0b2e19cc33885a30a0e1fa480089a904ba4f62068c30b0cce2a548bb830b0cce2a5478085d901a21044333849b09222a541c5823d09e60c2c54c834f0a46089c8ea44118cce2a5406885e108220d2411e84f306164a3c22b85530846176c080838b1532484e99e834e8ccf0344208834909e60c2c21587fb0cce484c71f8606a427178c6ab802e81a310443518349047a13cc18580d10dde3864947800b0846176c0908101005e494490b92130716200471752138242180435f86070ff2484c8ac93a3007e148c292867724ea269414a91fb0f8e1f248f2927aa42f3fec436521399e247ea068c4110d460d2411e84f30616034454a85ed0bc20e2c71788712746485c248849b1aae180490991d5888e2ea48ea5217a51e115c2a99251084618042ed85231fe50346279830b01a200bc71fc0fb1e550346208823d06160344248849b1aae180471f9213a676148a71fc30b01a2355c11e84f3175238fa8eac03f020251440074e3f888e003c96489a881a30c2c11e834909e600a4303928f08ae104438292510c023c0408091d50016108c0688e3ea3ab108c01484f322b250e415c803f0a4619d486bc677081538fe4d48cf19032205497b921106de4c1a208c349047a13cc18586e90dda1bac208928f08ae00342118f2b269e07840908101007e00bc3d582b119e110463518349047a13cc375928f08ae002c21185db0242040401780d108220e2c71787dd0f9e4cf43ef40d18d464a947fe808901a202f496d4411869213cc375928f047a115c2ed81210c0e00bc92881010846003437686a3061610ac2e381e11a820e7c3bf87d3135220641ac82670482104410c82271c7e13e401f4e3f903248443428db10e3212e448289990aea0464447439f8bb604041cf87e119e200fa6a0c869057a4564205840702f60cb2601c98116ea272241fd3bb17e22f0c4ed47e18a8647521cfc7e1056249621a4c39f0fee0d221fbc1c305ed0d261cf823d07ee1fe41a485e70bd210ac35f8d41107e002c21284450bb6041401d93b51dbe47ec86b8c03282535061fb83490bce0c2c21586bf246530a612e829287ef0e7c2ee83490bce450411e84f306161bbc2268553107e355c78085d902021fe48fd83f7044e4eca1fbc60108fa49621a4c39f047a13cc37487f90692002c37a86f71d4617742f391410afa17a4185842b0d7e176c1fb8c29020a00ec01c92690f724b2c9a38d409853329c90b43f7873e1ba437a8ea3047a176c27986f7069217742f391410afa0c2c52f8a8125e249443d287d304ae095401f814324ea0be471f439f8bce13cc185842b0d7e49f41cf86fd088a20fc90d92c2873f30a493e87fb0bce17748a0857d0bd208f418592670016003421284450bb61c0c1fb81050072050c9b8823f073e070c9ab91d0873f3b7c38182bb08561afc9cf839f04ce067c909539f8e060aec35f885327ba102c3bf83591dbe20649a053718f46297a1fbc30b047a30a4279927d150a499c212934f2282111438182bb0ff6176c2f38101007e1eac11393fb05260d640e9881907ed4d3e3d488470fba148a933c30b09e649f42f39267228149f661485dd0bce4504185842b0d7e114c22687fb107e49f49ca8f010206003c964c22b2765486e8a0921b24a149f62f3844d08a617741858c290aee1fec41f86a3228215f42f484f308561afc3768f2b003e))))) (q (q (q (ReplayFast.packedGroup 6 0x20e41a74db78dda098441c90868b1f1ea43f4451181a21abc37681f70a2207240e08db71ff60df4277858f256a0f241e582c122c21fa295ac3570bae04049ed88469b6f400407d85d7005e13bc6db83c907862104a074db7869e211c3d5823a8a231bb40fb890d256a14448a08db7025a345c01783c309de0d5c91085d7020245844234db786aa0d3c07d83c90786491c01782c10f5214f629e87e88a231bb448681f704b609840df8c25203a421c1e483cb001e00fc3d484c90fd214446db52b58dda2434887825b04c20d3c957c3c907963f2e573803e83ef03440fb8fcb0d5e48e41f7927f1aaf2a549928d56a4ff1bb43e7890d0e413f2e0fb80d10d5e3f2c933c1c515293f2e0fb80d10d5e3f2c38292670d5e48e40e582611c5e1784438890d0396098480e8a65082249d61e083bf007d3f2e4d580d103ee1abc7e59267837e2a5279ac82d158e3cd27e5c1f701a21abc7e5923983922a527e5c0d10d5e1bb47e584109faf17641aa44118396098484341f783ee10447eb8f970baa4ed27ebc0d1082207dc3578cf124724f8493384c7099a08dc0df8721005e1edc91d8fd6a473040c93e85db264a48ec26384cd005e48e401f526781a244360078cf1899e10a438f851f27692d267ff8237033a1334390828f0f6d07de2089293082249d40fb80d10d5e10448f28c39038e07040e4927d221a176438287fd001e0d2e23a842883ef10448f292751872499c379841103ee4abc887927e83ef499c37984110c02034435f92af1fb606ec10081f706960d5c1a78293020604041ac881916910d2e93e834b0bb613a4795434b81f600bc11d834b001e09fc2618429221e1184a128cf114722fcc51f52afa4ce0344954c1c50d5d2d2651c8a3f13d600fc0078b2509922d24506527d82063c041a885db2282443c096927b89d2181a93ac6091a8d49b610c834ea4cf104493391e51871499e7ed890d25da0d3a532ca65001d3f6e06886ae882310444d5449f921a127c0e544119fb6104493386450ff949a618a91aaa473054491c5233825a0d527edc4110dd603447ed86af039248ca933cf4124b3486c01f5233a46626a291cc12b00b1475e2aa8c109fb710447a0921b0dda0344357890d0e421c943bf882b0752131c486803f0202475c7ed8fd70c0d3d063d38f40a467443c90d881906b23fd401f81010bb60d441aa84c707821c742a693a8a21f177c887522f8b46470290dc4cd0f4a1c7a8ebc101093e4442208c4111355422e8a088190cba09048eb4e8f877e50da208d08b08221bac37686bf0c1220a44168b170f262794503896d1d1e11a4638921b16ed3aa61ba8ea8a1171bac20886090c62422a90fc37510314226416882904fa450440c865d04824222845c8290f2620b4414827d14722794510908b1029104620889aaa43704f43f785612791484e004810300fa44342f2920d83924a92334c1c90d5d1046334841101a21abc8eac1c9228140b678091408553226c46d82a89fb70d4c13091408823104406886bf1fb626ac7e58a6b020603ec2ec902d0382003c214846121832e944d14fdb935619a637680d10cd1309601690c08cd31abc48689a910320d647e5834e882310443fe458f98ce46ca208c6690dd61bb4068801f08221abc61281c1221a163c7ed510d8bb613a47fd900186a20d54144823a8b1f040c09085d902020604800858f217b10a40075001801e10a42ca80db05de03827edc32f135220641ac82f5025600bc04484e9163530963578d17184a24348864fcb87524a8a6a0c507005d3376938882b22122b1c5ba8a38984b1abc4868a8526360d3a542c261074d1a8e0818a6a8cd31a8c33487fc8fbf150c1f946698dda03442ef91590bc600bc35781bf039224346a08355077e040c2ec800f0cd210a2351c0d10dda177c2f18411005d19a623c823e893f09841a944118d5e07244868261069e0ea490f83a924222b1c1cfc99106932dd44ec42ad862e24ca11fc03f0202176a11ed2111471034611f87f7073e08fc11e834909e6034422f845d0df619a41d085db0bc217b400582ad020a00ec9da92ae8617483451942ad847e0e7c6128a94847f0d2406884f308ba0e7c54a842b047e1fec1568cdd26690ab622f845d08561afc9b8884b0df22aec351423f869203441d084f308ba08f41cf85db0bda002c22f849f150a10ac15692c7020a00ec11f93b5266908fe1a480d1074213cc22e823d073e176c00585ed055a041401c85e1150a117c24f92c7152a08fc540825728ad08fe22f86f908ba003421586bf1dbe08fc9758abb1e221f7c0cf869924d90ab61a480d1074213cc11e839f0bb62a5492d8a8506160e2c928810108221bfc3008523007e0ab49fd4411869203441d084f3047a0e7c2ed8101152a0e2c92d8a850616104441146a39dbe266c95a8bc328561a62208c7cf24250e7e1cf87f708220d2427980d108be0e7c334845d0016127c92d83a1047a42c42ed85e3020a00ec0a193b50cf6219c8e84411869213cc068839f0cd20e8411e842b0d7e42c42f1802f24a24b0a1cfc34901a213cc22e800b08be127c92d83a1047a10ac85885db0bc60e7c3fd8411020a050c33d88552619104618584f30692034411e90b1150a0e7c3fd85e3005e0e842ed842b0202494420893348ce7070c8ef4411a69e214401f87ab108d) (q (ReplayFast.packedGroup 6 0x14dc33153f18f7626a47358f670d7e4d5c24193f113e6506e30c861b14c2226c54589110a6e206408b8662a7e339ac9d1c6bf0906267c9ab867d0c2a186430d939f27e2227a963c6190c3629847d48a8a9133013c381934f05a64b1c16a889913514d5e0ec879f20bd1ec61d4931f1ff60d3c64f8351045e07343d882f8913326647b386bf20d239ac32b85c7280e20ac57c877f274650147ca931b11320c344ca489991324c6299ec22f005d4c6698d8994913339ac35f867d09063ea41f18a8b111e0d7c47f93570d661fd444c80470add4b1e35f867d0e0e1eec963898f13fa4cf49a3877f2636275a963c6bf258e4c627c9c67d206239ac0d68cd10d322a2c4478893086623fc9ab86b31f2621f2963d0690cfa4b1ca07c99528132dd44bb54078cfa40c4834882702821ad42849405a746229298cc6bf20d2152c33e848312fe50ac79d8f670d321ca499d877f16ea271c4349318a7f71d5454a822f07162a0480e800f193e486c7a08355029a00fa815c29d20554fe62718814a7e324049ab531ba6364fae3ac910ea7d3009c54593dd922e298429b8f950cc12f7635f842b17ba03429ecca8b0a6e058432f53cb84aa239a9e4cbc9175e155409e804d0b0e00dc78988ef059e0ee29dfc81518de399c8a48818a7773ea47cf42d385a6268a9d9d01f12154ea6186861b0c32209c1d88ea5273e227c48581ab0496094444581f31232005a9d1c62914c24e2c54552c79cd62fd4963539f8c3601829c5cf4910314d5e00281d708e21ae2818c43b0e8e1a5219dc1610cc50cd62828f5c85a70cd40278edf0e06120c35f8793269e0b4c414833b16ae257c2c1c793237a2e9456385090762050401b889f11a224040ee841d20610cee5ca897285a73b7c241879305aa171c8de8829174a2b1c0a0850903ae07643c98edd113e0cec46a89011836107416987f48677050428481d9006e227c4778901077210749ab87f485a70b4c0128221067510762848583083a11c29abc2d106722cdc20d8aa685a7238446a82d2a69f013c4d052a990d22a0e0bd8b42866b013c76f87bb0d7e4aa44098335145626244b68f3b035a1a642f384e313ee10cc541824115292a0e183874d124e24b444b806b1cf62a0c1745347835a0c1c34c84331e76138c2e9933d0f3a4d3c1d99346a69f0c1c44d89270e9a00848a382cd1f5d4d1e80f874d124e24b444d88971f2a0db41f1533d835a0c1c34c84330ba63a9435a86b7105220ac28481411dba2cdc7148f92866b4aa45ab83348e6b2e942848b9f0f662e3c563814104f23ba401b8dc511de0ee219ad2a9009e1afc2f38b9f158e09e43c98829174a14246bb8edf0b8e268419a895912f625fc76e8ea5075e2e3c46a88e11c521fd4169c2d3000612e438887190e6e3bfa19ac279028214243d9833512c6226c01b8b8f111e23440358fa303b90cd63d982790a120cd479d81ad0e694cee41486b510563b74209933591ea10f2963d31b0efe4b1a98dc8690a964c66283910ea58f20a435a8ea5105614240a080608e6b3b7434c873511aa23842098eff09722a9a954c04f24cf26844d1917d972a26a2779c475001d2d66016917c92770c34187893a83ef1e4c4dd404f93561a7c0278b590eb61abc933869f009e2d643ad86af258e07dc779923904ee4c52779cef325514bae2f58f10a55338bc2f0887096b34aa4027869f16b24c62954c04f16b2013c96381f725d61a7c9548a94a5d74794975899283ef013c5ac81f6a58f013c34f8765258e4c6691c86aea58f013c2f0876503ee1bb498a4ef384c22a52027c04f13553bc62678cf10bb6048478e4b6586262d9252dc5af14b52d960e38ef30d5d07ae0e4910e809f2d94963804f0d3e1afc98c86f303d6264a663c6a11de107ae66389a926f220ac414895b134a0ed40f58ea5102a2694394874319e21abc0e481c12246003c2638041005e04344498ee910fa403e34386b4998f26a44c991e51a8e481c4d189a5108a1a146639029201d4c665b2804f0d3e1c144d481c719914c368c989a8a60f04842ed4b6596ca26a4619cc0112ed2d9696389928863264c97c89a8809f26ac4d3869f16ca013c3a986af03924b1c0e086eb0dda1afc3fe895b2246131c267819f13264c1c4cb9123098e00bc267819f135220ac57c879f26fe003c8a08079221e016440c809d06ce24fc4cc899f18663d4c0eb8430a60f00bc4d48c73076a0edc55a8997001e03e403c82f500b20c542c8893f1a5226648878c331032267c0eb83671bf610c229cc885122e14e297bd3cb067d2d96963804f0ea61bb434f899316ca4bae415895b066a25da5b2c77f16c9163618880130126163409a80b48a73122c24684df0a71013e4d592eb258e1bac376869f0d7e013a807c36706d20ccc6d88dce809f269c4c9895b13461e4c5d28b9f158e265c5f8846708ca0edc4cd8b3705a2315c2ad8049009e266480791a3127d1a7e34f80d0a5d74b1c37692f713864bac52352f7932625dc4d18ac7066a256a975cc0113214ba638d8354a5b7481c4d552d786fe29b2964c25904ca0d3a963c1f725871ca495ec815135145865bb8db78aaa2662288c6eb03ee034435785111b6e07240e092ed22c14ad64f584691419458680081030bb21fec41c834f047600f4007847f085136de42988510dda24346db91411a2e) (ReplayFast.packedGroup 6 0x2c6c3035471825603ec2ed84cd001e43b693e90ed007d518691994610c0d48ce07d9232a8df133c90d8f41047d51b601591c89637131c58d800ea8d73ee40175469a38a0d3c26383a918621c8aa33d1c528c3131c39251c5a38a00baa2fc1ab0df21afca2b910f0cfa177c11782bb1502517ca3051bf836e383c0ce877f237d51967a0803ea8c308bc5409460a8bf4564a2f5461a8c209040f389eb13fa275c4c78bb70872517c18181a70ada0d643f986b31996260c5b98887111e518e00a84e1091d51865e5945f84ce517680e81b7001d515e8879455870a0aec11781c304cd51165ab89d4a85b196c54584fd12260b4aa15c90108e1509601f8101205946566b59195001d506e081927d15be0d5c3228235007d4f7658b8829004e2a2c3cf93dca7d33ffc64f84c722b14f261d893ba9763009c5458917176139ae3ce846f0d692ec653085371761398e9ec882c8f6314dc32d41ab8356269a32fc3c1007d0b4e530853702ba197a0e7cfff25c506ae16981ab267606ac2f3804f1cd6398c16981ab0bba3a344dc85e527921ec43bf882b0752073c8a053c9809e39ac7319255930e28c45ba89ce9cc739ac02782d30356177450f8a3101a21c0c2f28e6324aa31bc41683a9289a399c4dc52558bca2ad48f0859b0afe450403e82bd1fae003c898c22d24a93f5e267834a9cc7013c73582d303561774068870314b625ac4a68311143e28c42f289cf1cc626e4a2683a91fad39ae0d585e70d7e013c3dd8703035644c42ee8e6b12e625a42418c6f1ece41a458b93e904824502735c04f0f761c0c0d591310bba39aa9d9c01703e54e8e8ac94489cd7120c35f93571352267c7358f67162e31bc9f451318356179416981ab22624cee3ac9140a2630344027870305a606ac2ee86bf226225cc4b4933b0c2a25942cd861b0c323d9c8348a61006e23bc9d1895d1d6e2a2c6948241005d4e8e1ec83310f621dfc1dc882aa677257c91acf671e3e41a496351318cfa013c38181ab0bba1eec35f935722620f6491a88270d6a26a47358f670a12050401b88ef27b20ee291ad357228209044d48af909063d9c40c899f0c36298444d942515151ec68ac87b0a2631afc9ab804f0e0606ac2ee84830f7644c44eb89cd1cd63d9ca0d513181a2013c38182d3035617743dd86bf226248d41d78992a46b0c349d9933b1d1a48d45ba8978a67715a4383848314b60c349ab933b144e25549d493a2a6773d9c57092c7136d44c635f93570cfa013c38182d3035617742b484831fae0ea441394491ff626a47358f6726764b1c72a81ad13093f5e16981ab10561dfc88591408f6345041178fd70e4506ae0d5804f05a61c0c3d885eb226220b45ab93c8a7e33a344dc53c98752472c998513189061eec35f85e12262258c4b4867d10522c5c3cf9318a263178435f85eb226250b46f189b1105a0ea48e55131890644c4414879f279144c6414879f22614f2658b867d0f7650ac98cc65d0cb63e5444d89110a6e10ec2708694a26320b458b8483076644c49f851cba89245dc8e551319136221c1868a950cba2f3412083dd002e01840d181f28f6306ac02782d30e06120c3dd87b1146244c450f8c6f102a20644148b170cb609443cf84e127d144c62ef913128aa273a898cde3137220b41d48bcb28913e4e176806902cd1ec60d5804f05a61c0c24187bb0d7e1ec44b98f9312d231bc7b3881520d22c5c3a493e89f273e4ca2a895e9f2720a43ce879f1e3e226441647b1a63206ac027870309061eec35f87b113fa27cc7b38c6f1cd64d5c58b93e899b32c5c6e7882c9977456465d47dd8fba129a3d8c1ab10521dfc1698cd90d7e013c381848303564c643d891310cfa20a43cf879d105a4f2416989a9105a0ea47b38e6b1f264efc4c29445287326dc9ecceb71b9d44c633e88290f3e1e7441693c913ae27347b38f93277d1ec698c81ab009e0b4c38184830f761afc9ab87b113fa27cc78f8f67162e20b41d98a61113624449ec47b187b221bc3dd88290f621dfc0168757098e151c89887e904fe1c8a98cc1ab009e0b4c3819439061a4c62a29c2bd221d4c66414877f263135066738d40a88b2ad4a228a6aa68f1e9c15b83bf21ba102a3d8c3d90cfa1c1c41693471cd61ec2a1cc04f05a61c0c0d5943928a6271ca2acbdf2635514e35f93570cfa20a458b882d0efe4c6c4eb945327922722a29c82d07522c5c35f85df090616047c98d4d12f651367fd944986a251161a780fb267950e635f8de326ae177ca1c89fd13623d9c7358829162e20b43bf83a907662984545810d19ce00bc7078f01045e040c540800ea8730f6435f867d0bbe1c1c3dd94391cd61ec49d954398d7e177c3dd934787b24d5c33e8707162e20b444c87b18f624d1c4c748999ece4eea0d5c04f05a61c0c9a788990356256aa1ac82b0f3e298444d8a8b11b60a9c7a741ab83560c345ab8994835706ac4cc542d96ae271a9d4c16320c2198c26f9144a747186c9ab867d0c32298447188f50e9a2a2c8a28ab702c210f420986b50d72209c0f483e483571afc9ab85e109064e8c0108025121606ac1258e5503e610cc9d4942b0c32186c7d7889b0ab6221c00b805f0add4ea6485901f27524fc29d1c5e1274550ae5ab89cca7e30ea41d789b722ee2a5244cc95b11324d3c02793f10e05509648881172843))) (q (q (ReplayFast.packedGroup 6 0x4f744f0441f8e0e11ec02781ab0df21afc2e3841f145e27a452189fb162e1a8c4c684390cfa2ae48188eed19a2069c4478893120a1acc25e87f5059a21f423284208d47290c4fd86a313f619f44df86bf162e40c47758e628d47290c35f86f913d219f458b8439157240c434a824f0e5220a4416877f0f3e0ea49dd91950d46275220fc47b009e06ac37c81e70f761afc20f889913421c1c33e8b1b19b24c644d88c0112fd4c6633e8b1708722edc7b38b79105a1d24a2a93d912f133664d7897d1ece3bac6688cd891331be444c89e3146227d4414882d0efe0ea46b58bd1140a506c00784cf21cb2fd438f48998e0e1be40f387bb0d7e19f444c8b1b93d627f44c78bb7035e24aa44cc67d0df21eec35f8b1b20d22c5c8728999105a2c5c7b3867d08722edc5bc824f113251549df8984a1cb4c644ed4b1b8df21afc2ef9069162e20a44168b1b0efe43944cc546396ea271a872c3a91ece19f421c8bb716f2093c394889928aa25ec15f915910d248dc1a7840b0a8608d4872545599a2069c44786b30fea0b742b84b1b92fa0ea477688992746271220fc70708f6013c0d586f90f76515420f8a3113d627f458d89c10cfa2c5c5db824f105a0ea498f8e6d28c2238c5138e050e99107ea2a847b009e06ac20f82d50df2278c4dc882d1bc60ea49989461143e38149df54618bbe51b220fd45505aa11ec35f9463162e107c7b39069105a51844d894779dd64f62a30c82d1ece19f45bc874911324efca1c441fa8c6515423d81ab0bbe5184017810d162e20a4416879f075251b4a3b841f136151de33e8f6716f21d246e79476a8c3090458b8829105a1e7c1d4946128ee3d9c9ec5477913226b2a30c2bb28c1518e33e945505aa11ec0d586f90d7e26bca3185df1bc620b44e283a928db0afc1898869156a101aa31c9db13c22b8481893bea8c30c4c1c78869080d51560d592d308f620a4416877f075251b4a265319a632278269fc4391a7d11ee23d89a6a80b4b4c8a04a7d887229f25c8c5750ada01ac5c852d38eb2515256fc22f203a518a0e7c1cf0bb511ee02781ab0df2079c35f85c708f63b7c56f920913c648d45154adf88f6013c76f81ab0df2079c35f85c715be28e44f591cd246b2e7c5d28ac704f2142476e84650282227c4708acd1712063c0ee4adf88f62b7a79bc367102d2b7e5ca89a288f7013c23d872915be20545184adf88f61d6439481ab0df2450440a8b1a88f711ec8a08adf009e3cdc4dc8a3128ee3cdc56f847b0356013c5189241062620641ac92d32312003c0dc82fb025651fa79bc47b15be1c1c0d586f903ce1eec35f9141246a27ac4fe867d176e2c6c1278f3705aa24aa79bc9fd13d619f45db8b1b049e10e44e085c7280a289c30c861b0ada390e3f9855b1e6e061c0c4905f104e1e7c1a2833f112a044c721540593fa27ac33e8bb7049e171c32b9404a46b2b7c23d86bf246a443c40c881504a251829f2d21b28f200fa91ac1ab15be11ec8c4923510320d64969d2d3098e00bc101c12b2336080c17a5189801a462291acadf10321afc0d586f905aa11ec8878815246a0da43a3825128fa186430d93e4a8ff06e48ef547d93c227cc0078439111e0614a3dc6b30ad948d63a389af136226dc21c92350aea04648a452ef95c24bbc8df8439138d51e63d3915ea8e321a456b447b81a22b7c02781ab0df20aec23d8a31137251c48f08c2528ee468c00e81c31796490491993a506264152a38c9b928e251de6008986a8e30aec5e5924110d2517c56b447b88f626a25e0c4cf08522f046a9447b95be11ec2ee824103561afca389461903220543a394750c32186ca30836927c951d64db8c0113095186a308978a8e3070c5e58bed057600a406886bf28e2133c2148d5308c251ce3bf8b0888f711ec61254719796518e0079233836e08b4133447b84822b7c38381ab0df2079c3dd86bf246611ec495c9eb13fa263c33e8439176e15b40d3855b0ab221f43598ccb1256221c2ba874d00d2518aa34c015091d11ee15d86090b8e4e3440c886906b211ec2678ec924364bc4872840a88f74e3415d945f05764e34434881906b2195c30486f90d7e102c20783a9040620ac57c93a526920f5c929877f025e2d2c23d92370ce2165c33e90690fea488c4528c010aaa25faa2fc1730cee453491b545d863e05ec2075407899e246a919c5c70d7e06ac0f386f915be090432b82d5280a070c15d8bcb04ce08a490d9232a80b27ac4fe89c10cfa10e45db8bc30ada1fcc79b81870312417c413850d0f3e0d1409d88a4a46700fc0979233273b21a40b98ad6a46748cc99bd303136148ce83488150e8e5014a038af8a37f26bc813cae113892b7e02781ab0df22b7c394875922822fd45188b1b93d6409c4fe4adf8c12013c0d5946f237e28c456f914128aa4cdc4c34adf809e46fc51881ab0c1251bc56f8987273a20641ac8b1b24664074303800f28af131c7ff5337805a4cda9ceca310bbe443ca379337845e2dd440c89cf06b2517499b4adf94621824a37945528ae478440c835928d208dc11a800f0206176c56f90ed098e04ac01751bf83561be4a2f85dd228208bc8df86092282515415d822f005a51bc007810324fa40742ed837f04c21334437854d231e43b403b81e52739518666893e4a8bf517c304946f28c22c6e11b823528e2) (ReplayFast.packedGroup 6 0x324e2f591571045323e54a881d0572101a0cdc287033607925eecaf114792d46649826696072c0ca45804f03561bfc37e8bdd063e006435f8c7903a6323c39589a29607522c02781ab0dfe1bf49a78bdd0bc20064a448b030b5e16945a8878918f2074c33e8ca4991f1e246478ab6a397280c4c2923f0aaa0ea46d291cb136d329618f83d901562a541208763057248cc1068caf1502266c652948d0c2a043c5d0865d022a3652a46c00f1406261480e85551b4a26da581d48b009e06ac37f86fd269e2f742f0831f003252242f58a950ec60ae463c8b0303a642cc2a8820d0a2a32bc391548b83562692895c09d001d2f764d381ab291a522c35f804f0dfe079c37e8483291244ac76f858323ca00649a7948f13a21cac5ee548f83ce00648f286bf0906160c60d85eb17ba455c39589baa91b013c0d586fd0b6a522c35f86ff03ce120c8958edf0b06479400c934f29261cac4e88b03183615148ab89baa91706ac02786ff0dfa4d3ca44912b1dbe522c43888230e521afc0f384830b06479400c8bdd8d7e179c54a8241292252344e389d11776523c5ee548d89061afc5ee85a5291952464c2898917ba16948418980a91f332c2d28fd513915236a438a21140e18547da8fb71c0e20c41d88d66a2574d3c0d59491147a2754a47912b0f125232a4ac5ed0ec13f8e4e9898b1fc60d6c4de5493809e06ac37e85b50dfe00645eec7890d7e1f0c2928b038d7e19f43c48bdd16055246a44934f03561afc2f38a95291e0d641c593cd0f123f8e4e9898b13f226f433e8303075e0b2453e87f5034e38a47f18bc0a91f06ac9a785e110e217b4671548d983626faa44d34f2912013c0d586ff06260e4c9b18a94a91717849a75489a69e17849a781ab10e244748f285eb152a3c444118259240e4f341d490048b0747944e98a350b0620a2a43c583175552160e1802ea907246c8a0534f809e06ac9a78a33148e52065fd8a40a8ff0b7434c547da6c600baa38cee5144546a68d191a920c94d3ea38934ea32f077c8cb5471a8e226a2a3cc82b0fea09e40c8887ea8e306ac9af546d846e0672a30c123024a0bd2a2bc9411286408c4a854559282250c5708954a88b070c887543994123b94506537d87060efc9be8350a86b35ac007542f979a255aa0dc55b00d95016a178a46a7f74f9400753dd911e2e5e3598b9710ed4f663ab9456a78307340cc9466835706ac4d540f1867e0d0c1d680f09a93291c6a48814a77f08bc1aa53bba7ca00fc007823520394e7693a8350a6330a241a850f984ae2a4286ec2b70f4e4372845c2631fed3d163d387209dff0afc2ef946128e24e745828179083e00ba721c1ad060e29f26b7cce70f4e35ba6ddd159077e102a53ecdbb0fe9238e0048088883f0c4c0e1820c835706ac4d34345919a3bfa0d5c41f0d7e013c0d586f9068a3b7c0f385c70bd62a542f085e7048229f44d0881303ce1eec2e38e43175620b458b89e5144227dc4dd88e31cd9390e845931908722edc2b690f90fe628844dd8f450c32186c16a8e4294fb3b7c1988a7d2412278c5158a1f10562b9435a8bab0c3209e42328edd11aa238491aceff171129f691a8bab13ca28844fb8e0508722edc53e8575033e262402d92a4a46b422c91a9319a1f227da91ac439176e15d42b6819f00b61fcc7c38f4521f31e4c91a4f45887215d4510898914fa01a47a2852d111251a2845c9e513c2276c5638ba5173e185430c861b04f222144818471083a3e7e219856c868b107c1a28f9f21164c6487c508b83563e7c1a2841f211643e64df8de328893e7e1a2841f21f23e7a98cc755152a175492850f9952a1754414877f12353e7e1a2841f0356013c7cf93fb1372378c98c4f9f8d7e1be42f3908b0bc22a54120870710261eec414882d162e1e7c5ab93c11f3e378c73689cd138e238e45488e321f13e7e4db89ad1c0a381c7cf4345868a269a7a2c7f51e8a1a621a2c04f083e06ac1a289a0a6332d5c4e74bc186b60c0c1f043458bce0d123a6c9b7059226122b3c9dd0c2a27821a2c5e10eaa034437c86bf068a265c30a8f2d13e50d164cb86090cfa422c2f68bc1068a20ac35a905f028209e4284899908722edc2b681871ed90d1654a82bb0cfa1d5438385c70efe209c286879f1c1e0d1430d8a95048219f440987bb0b8e22544428a61115a24bc87c89b1001e010498c897f05921fd42b3842f08ca1a54244852d0e994c6654a82410bd6079c3dd8f1103862d5c17989c705fa0c64a1a93a9128d43e633e8439176e2de42b685750e9a156c71480230a5a41840d3848f016201b21a2c9b713e6229421c8bb7027615b40cf87f306820d141ac90f8a1832214481841ca1171d54a378a9507160aec56f508988d2430266ccbab140d11ee5d589e4883f107c23d93c491331d2434b824d102d1a8e33e8b17105a2e6ca3b441f883e11ec02781ab0df21a8c4f18a310bba422450f46a39132336423d86a3083e20a4416827d162e26a48a082411ece422ca1c519592ee39a660089929cc730045ba89ac914322844bc4cd9883e11ec35f867d17ba3364414882d0efe0ea46b5800f020640b266cc5e9178122662ee841e8d4711ec0d586f913d61a8c44c8b1b92fa30044d748998df226bc41683a92782518473489e08d4706ac37c89eb083e11ec3dd940512fa17747b38eed19a2)) (q (ReplayFast.packedGroup 6 0x258c6b989c69c874d244dc89b112ba390c4bc433f9606082c66d87031cde191c3248e95067d3f0e5d78998867f2a543b6833e9d2b1eac01f4e6f9606082c3fd870319b6179c35f80f51dbe2a54120876d164e4d24726833f0efe39bc4f18e7996462812737ce61175e281c4c091b513b939864f790d513b5393601d803d0f520f344234cdb99b626a26a0c2c906060d6c6fb87f51f2239ba66dc0f507a524ae3fd8b02841703d4581884b23a103d658187a301ea1f543ec8ce704162c0c7d1892b0c8e336a68bc31f0819336e093812d1d2924ae7d18847078a4c02105c0f50eb2443c58180f51256339c07d87550416336c6a086490c8e345c1a883c9007d35062ed8d1725d1336e99d80f495cf0f24a1a492b81ea1d54105849081eb24ac07a8b0310a6336c3d185dd0bd235045738541126a3e8c8798846925724ac07a820b1807179c248492b81ea39e48a040f596061e8c7e186f901ea214c15f87e919b624ac573cae70c8e1532573c7a3108e448490d8e4c92571e8c429863515ce43d442340f59606461407a433f952a17ac15d854d0fd103d6581923d0ff643047e186f9041603d477f8f73067e18249c692ee867f1e8c3fd86f90b76211c91d833f0256398207ac6bf1f861be41058b030f4648f43fd90c103ce1c1c3dd86350bbe211c89087212476133c07a90c522220904707800f00b2016c601892b1461300e60192411742496291ed0c11f861be41058b03109621447b991bf106e48f2977cbd113f9496697789b0a47b1e8c3fd871f1dfe133c26385d90c0e04ac093923d011e01640ab93faa47b4e348eb89fca37f20e458150c19f861be458187a32182214c15f83c30fd2211c32386351c9a1c7a860cb03218246168c28a94a183082c58187a3218246fc42386470c9251928dfc3c907964962860c8511072345c1a7823522721e8c6b5946f1fc749f40074fc384162c0c38190c1237e2d5c7f1885327c646243d18fa327ca1fec390911f04724dfc4239221056e003c30486350a4a3f0c02c808f2702472e32d9474a37f2c0c3d183c31cf21c7c9f184c707025122860d0c1152a082c24890c1152a082c8608b03221e345c3d1921b0e3e491c2749448a1832c0c860918580521e8c8968257174d430658187031fc730943d188510a964d3273cd3291605082e105933b041639e47f19067805245027f1cb031fc600b49f14fe3805e1e8c87c81c31c1e1c7c17c84cf1f6701f40074e7981a2082c58187a30e0617942ee8a5b228200a473c88531f462ad415e850702fe150474ad0f3081539e6581820b0f4639e4390825517d1082e581820b0e523a5495e4fa3878e19244234eff941a272457089b284172c0c1058e9590964472105c20b16063a5477f87029ee746fc4f54eff867e04b41014e958df2082c5818c250f460cfc095812d0e42239c17c434d839a466a19fcc2527c5082e58187a30c6a21442ef884727d6486c91d8721067e0f0c55a931b1f8a1c0c179820b1dfd0cfe42887a30c6a1fec42385e10e42443c19f822f266e27f207ac0f5069a0f3219fc219075217848878257045e095417c805b0ade1fcc2aa9223067e46145064cf58f1a417c13687c499273ecc43b4b518f1a1ef474a8a609607013c4d545838b0623ca56fc06314f106ae39f8b90809f013c0d589a091eb525464948a3920e237a39ac67d156e29e434a41ab8356269a1b1d263141509ce2fb876083571afc02781ab0dfe1bf4241934f29122c0c1b182728b07228c0ee43638e52171c2f38a950bc21d8c76f91e503ce160c8f2898b130a26244bf8ccb171e400c3e28b0b1a8e2b1c5768f5d1fe2238476e4273835623d40278edf160652249a786fd09061bfc35f85e70bd62a542f091e503ce1cd41b18adf04e627cc4fb89b10e560b2454b8c5715a21f0c83384171cda137c99a4adf96162b7c63c4735a3ca079c8ab8b510b07160c1ec89990e6a09ce5858c791f46253c3958a97155a2eac5638e2120da10cc1398f728e6b254451a83090e6a20a22c1c583161633d47d189c7290e27da7d1c30900d22dec7d18e2915e223fc20e4cf59286521c4a74b51931626245dd8823033e21c415c8b5095bf43044144363931625444fc89bd061201a416487f514fa0b9c2ad836314f215d247ac67d160652249a7804f03561bf424186ff03ce1afc2f385eb152a178412088f51fc62b4c15c923d0f1231e45858cf515be472c414539f92f22dec4a051cb8a1243048e58a03129226cc30d80690612259c6e28e1aa3972df430a894a95bf08bc5408ade9fc719f42f085eb0bce21c46498fe328ae1e2463c8b0b2396430445051cba39627cc4e38d9b1361472e5be91cb1392366c4d94ca5a166154428a871e91eb4d3c54a82410bc217ac2f3867d01a22c0ca44804f03561bf437f86bf0b023f5c6528ad3057248f43c48adf105231e43c48b0b0cfa120c0f38509218223d40d389991326259c9cf899e91eb2c2c284878918f219f42418ab70d321cfc209847111fe240c47a843d1c4221e40ed882b02822212860c509130a25e430d8967218251e256fc2b915bd5236a45800ea47b262c4fc8e212479522e117901ca47b262c4a889f9061201a45bd87f314fa15d40cf8a7904ce2e1c11789bc994b1afc0d59489269e179c2f0887119263f8c3c48b0310464d241ac8c752479) (ReplayFast.packedGroup 6 0x31549c6416b83fa07ec4d4869f16061eb43d780f50e0a00fc5fa86af038e4e3458183c70d3e03d43828233103220541ac872920921abc0dd820122461014263816b005d08ce0e28d7883f726a407a9193160607f40fd86f3125643cc34f91b5102a206439483590e3e1c848c286af098e133c114823300722434920802f001e01e417a8059062a029a8dac0f503fa2c0c34f91b4a1e700ec01e84cd0e3e4c0478e41fb83f603d438281fd0d3e205439486af038e14420fdc1fd0d3e2c0c07a91d7236a43d458181fd0d3e03d487991b503f600e45fa918483f703d458191d703f600fa920d15f2722003a0fdc70505661a7c54d8607024e048409681fb080a176c38d9048a36b21cc4238bf52369475e01e84cd04061c9c38f82390eba00342a9929f19f943ce0fe80f50d3e42fc8794d438d0a350a879cbff228142fe2f491411e3a4d646bc4bff902a1ca435781c90a234be497993668407133448d41fd93522c0c07a81fd04061bfc28890bf222243cc95987af007e05cc88782b917fd43ce1488fcaa17f1eb49594511960603d40fe88470a2244447d190f28a2303d410192b30bbe18b2101c9a903fa03d437f8b030ff61444101884122223f8c40c881518020d6493f8a0513ea261c5d091d700b608049db420381ea144410192b28a2303d49598b0301ea496493d87af007e04bc420877f03fa1bfc92083d903ce1afc40c83590a224d9c69090be8a230c4c2888406a4ff1cf44d250bf937226f44db90bf19ea304c3e287c3049a0a942958c7aa4f72c0c07a925903fa211c87a9110a4b3179495987ad0c5b133468f41fd83fa26a22c5c58b0c5907f658181fd10aa490607a911087472a4412b83a2a397051c0a880e0a223490440a8819217e1cf41af89d283fb07f407a86ff03ce1afc2e3887307b2444476f9245239628fc51889c1147227f43c08cf5239e2e3c38887130f861f1427d8f5d0436228e45182a4a39703d49599111960620d488889a8a31b0c4c966511181ea07f4101c2030dfd3f8e4dc8bfb1379080e40c83591536181c10193689537131c54d41fd83fa26a2288c20105e507f607a92b30bba26a458180f50dfe1bf428888731fc607f283cc2b9080907f63fd883503fa45042f2891b099e2fd440c8359057200e49198721001e3f1494d936883fb450448d84cf090207f45fa80d083fb17942a89141057220641ac911104b200fc0fd82931f8207f483c5111a6ca00fa7f1d0f510e53f2e1e3803e9d8f26f481789d28a2303d428887cfa48a4af2288c0f516061eb4266851109ee347a288c4cd16061eb438f423d8f560f1442340f581ea2c0c11e87cf1d8e191c3248fcb0a221dd407d803f07924bb41a84fcba22200fa763cb0301ea08f476392c30a213b1e3d18753151e51bc390921b046e00fc3eac3cb1fc51f3e42583ee85d71da48a0423d81ea1bac581823d0c8e192431a82eb0eca212c5d38a950bd6097476342eb960608f431a80f50dd6190c32486470c121a7c17587cf284e3f2c3ea90f3007e0adc40c881506b21ca4205840724420c542a6802b02fd3f2e7b991611dfd1f3e4d486350c92191c3e79067228217943ba82bd1d8f15349ed87e88fab20548e5803f0e52149491047cfa71a419c8ea87750d5d0bae5818837047b03d434f8b03047a1d945d38a9504c21aba11ec0f50dd61bb434f8b030d7e0bac3e788470f961eac3e987a90d5e1f544d488470f521e8c3d5877f0ff64634887823d1f960984763423d9336265c92c823ca47b050c01f518da31a31545e591d78816101c18a8c970bb6049c93d518d9336265c8c6823d97e208f23eac9a90d5e47543ea8c55979600fc20593df080d1f568ea938c8f9f2c0c3fd80f50dd61f3c3ea89a9231a31526f8cba11331315691e89a88fab26a407a869f0faa1abc8ea923c8f9f03d434f8b030faa1abc3e788530ff61bac390871f24fe09540cc84cf27c6003c9bf914100f201640478f731dfe475c4cc42eb93522c0c07a82eb1be231527e5d10f0ed20af47e54df19be21a7c92c518da31a4b065708992a4b3443c3b4866898ab0bac58187fb01ea1bac34f8df1115231541ec918d85aa463292ac4e90bb546364cd8815103209444d187390d0a26645e18f4917422ebc449888f1eb60b3c16888ab231a265a62ac69f11521afc3fd86eb1ee63bfc40a8819261237ac1288c5509c62fc43cb8795132a45848dfcfa90c2e2a326f8c7fb0d3e22a49a4899b134637c44cc48a98f461d4c8da42eba37e15a42ee85e9228226a458180f50d3e1dd43fd86ed0cd220641ac88150eea49541209475271a0f6415e83c7078a4d244cd803f2582149428786af2396198c2ed819f0c2e056408b92a7081e010419680ab02ca22f44548a8b00de1ce41758988a4ab1e8c8da523d9606214c9c651b5a47646163908fc50d5d45f61e48a950bae3c02890ca950eda3f9a888cf4119ce03ec5494e438792390a862c4cd260e082a860c4cd2905336e3aa91848417339c90d40f5934e26841058b5713522e5407a420b81ea336c105902d22fa268207ac0f5134540b65938a948417082c07a833f160639be54a876d07162e9a721c5d72059336e07a89a313422c0c425917c867f08f48be92548417336c2f0833f0df22c0c1058cdb0bce1afc07a8edf152a2c9c3fd93491336390c5d789f512fe)))) (q (q (ReplayFast.packedGroup 6 0x153e2b380f902d631cc37a8d0f1fee3b1488c854e905f19f43c4882f1cc2417484f9021087214cc7508c1b1365427e4c08f5f12f906363dd8b5310b60634394922d1de2427c730505da0ba278284fc67d2042428482ed0d5140540864d7926313b93fde3dd89b9130e3f245194ec59d8a26444ba86d914753b163dd90e31d1a4ebc36c895c9c232ebc5044d0f8ace05ac63986f51a1e26f2639c0f90bc2159c6394d0993da1a6c54e4c73a53a3a349844c5da3c22bc2613cc5d141e27b44ff8a2908d2309a62ec7891d8a26cc86a89ae905f1e244e290d51391159e0b580f90326159c4d287770bc21fe42a747778326216c18b87768acf05ac07c819320ba447488c8859134a153e4c9899f0a9e26ac4cd87890c2a20ba2a7c9d9139238946398d088327215c81640f982d61fdc82e816b239a1bc407c81930bba4c520c9c16b239a1bc407c8567032603e40b591cd0de21bbc00f85671fee38442a789ab16fa31747e489929c234d2481089931c224ac2810d3a712f1153e43385b702f60c8c2a7803b202931764bc8c5d132138461b28fc91c213fde94e8e8d16fa4a1c4db86152485364651f8a3113d6291c8108a0c9a1f489c5168d91131531763c493c696fb4ec45204b59851a0792404ca3f0f12291a380c03b26dd1a7e27b877c88f727fc50783f796fa255a185ca3125722ada07cc16b0fee05ac62e830b0bba159c3fc80f907ee0c5c96243f786161a7c62e8b5922810c2e0b587f702d60c2c37d8c5d0ace1afc1fb85dd0ff23b7ca09870123ca11ec59194388e0329044f68a0f1de22c8a1fbc16b06361bec2b383f71a1e0344224877d0afa44d21fbc16b0df61fe418d856720ce1c041fb800f037248142f29141156a3fdc9ba935526460e8a1fbc07d07ee4502380c923099211fa185c16b0fee31740b585670e021afc404877301a2419c2ee8a5b0bca45041858317156a2004179825b080e103c0a3817e8617427ca20830a9de347943c08a3a9013159c380816b1de20344227877d04c620247fb4ef18ace41740b587010b5a177452d857f003617948a0807d10123bc41798ff704ae32946788725094e13342404ef184c606f48864c5d82d61fdc0b587f918b9331ea30840898bb331c0b591cd0dde159c8fd8cc702d64734377869f0ace31744048b59221d317662e8ef116fe4ff45034ef19412489c8fe91f6998f05ac8e685670ff203e60b586f10dde007c34f8809100e3bc45ac8cc70d5e070489184cd098e46140178039001e518403c80f9202a029c02c51858f6e461298dc43913d94b7612d825d05f147364d489a102d61fdc2b3935f13553f0e098865c8d475204519456782d61fdc4d589a902d61ba44d0816b0dea1fe44cb89930ace17744cd86bf0d46267a2b3c16b0ace1ba44d0456782d61bd48e687f92682159c7e189b124462a744d74fc38dee4b7449493491f8524a64b289c9125226022b3c16b0dee159c8e686f50ff24d0435f8997133619f44cc8b230efe4c6c7d5c95b1f5624fa98dc31d2636178c1d1534182d61bd43fc85df0d7e4cd49a4899b1f8719f47e1533790c61bd437b801f064605ec2db80e10cf640540a893c2a66b0c5c55a931b132d4ca60bd85b701c240540a88408a63719f44cc82f3033e2ae2989c197001d4b3657089c71ebe27228e6c16b0dea473482e92cd261326cc4d889af1ebe26da966c6f5132e1bdc33e899f0d7e2e6c75b8eeb1ea6256c33e9357259a119c54652cd8d6a1e7454651cd82d61ba437a89e320ba4784a0e505d8ff205aa69fc163016d159e966816b0dd23b7c37a86bf0ace291c8e687f92681159e96689ab0d7e05ac37a86e91a7e26843fc847b0ace26ec5038a210d471854351456782d61bd469f92cd0ff211ec3c9905d262511ee2b3847aa0bb1e4c35f816b0dd21bdc9668d3f13423b7c3fc93d71d1a0c5c82e530793fe4ba45d15301a602266a90ec439243934fe966816b0dd21bd435f87f90bba4c044ee8a0d140e27bc69f8a04a6033b7c4d5922b1646265a6eacdd5141d4be676f8b22a5e744244c852ef93ca1e4c4f65209a41228ca974c9f70f2627fa966c7f702d54a7e12d826108151ed63da8fa2a25344a42ed527f838a099a465c8cb036105ae0b589a6a4f7489c51a915d131549be4c48b8313a149664b6868512c625949318958a36b146c26941fb9442058c4a7416b82d607ec34f8a950ee219a4581816b03f61a7c54a877125be264c357819f236a2652879cf8f1a8107f63c08a0883f707f407a86ff02d62a541cc81c30bce2c0c3fd90f303f549065d789c8a3af00ec93744c98076002c26481050bb541ae4c38fdd20d6262a8dacb8312ed43ce3f982f91542266285ec99912ee34165bd893e98ab213c0c64bff8cfa261a0fecb0302d6179c9a487fb03f726644d08d81133505ae4d480f502d607f40fd869f17fe443a495c51f0a3642f23dac03b00721ed20fdc9a9160634143d7816b03fa07ec62a869f106a2104824910f0d5e096c0e4892a9a0b05ac0fe869f1a0a41262f18f1c9a0b1abc3908255221d31563d68203221d2d2e3d68d0483f705ac0fe869f0466443a0b5c16b01ea4c320b5c9a903fa05ac37981fb16061ebc3d6869f01ea20d4420803f17ea1abc7e2917f15021c94263892b03820724007802f01fe01e402c812d01362d2c19782f49257) (q (ReplayFast.packedGroup 6 0x1cd256fc0630aaa36148a381a715be009c447890f192539861d8879f106132664ea8a4523ce378a647c56117060d6c16483031932451c0d38b99114e236ca06806e98bb1d4c90d41059802290a062c1050bc21fe4062482f98ba42e4417418d8eb61a9c79086a8818b04140c6909d0fee44640628993107e48fa63ac75b24721aa2639ca0f1476290484289ec97b33b7c3fa4b7d838e480a0c6c7f9020a063442c87f710b60314962466783921aa22b3c9ff191e2902251c95713220c044ec418d820a178408280f90bd617b40c6852f165d063608285eb018a1fdc07c84a3031a0c745be8667102106362b393491f4a32d43fc8c7317b2323c8f28c75269231cc4dc90b90319323e5198a0f145238bc4f64bd9a5d227d485c8e608947041406287f709461ddc3fc92c489471fdc062810501f2128c2b3c5670ff24a622b3ca9516a6097c13185eb15a60c846478567041d128e76f87f70ff2128a46bc72b2141128e9a4899317b220fc5d78ea0818b1fdc08280f910ae47dc87480a18eaa215c4118a9504ae2a042f0922d0ff2097467f84810fca1e9c13092b7014232d42dc81e3102212ac06280cd0e4a06742ec92d48143215c3aa8823152a095c54092b703264d242f0922d0ff2097467f848104c20d642f68b57011a264c41f87250bb23a343f287ed1502128c40584ab03f20674007914d00b2235c911898501422642911d2f708f5128e40884a3042d47de08285e1020a064c42b87f701f247dc91690e90ff23b7c9a4922313622ebc4d9522d8bd617b454a8afd104609749075223996a3a328fbc7f923ed483e3f68cff0a9947de08287f716ae03e44c9883f0326215c74685ed152a2bf415d87e50efe25dc415847a9d433a844c048d793e6271c4bf88d7128d43a62f58765165d04163fc81049b873fe40e3821704260acc0f24105820a370c8d5831721d247dc8fdc5df156947de0f582f2a1d3266c8fb90e921392e662b08b989ff307047fc51f781f204146e191ab062e239c3ba8607239b13cc35351aba32a26a28c4c9a3210a265a8c1c5a10ea63eac90d86a70b66152c78684992305461662b89a2a1d3267c871d379174541ee2dc90e8984b1d4c3538fab20f6309424cc8651f1a0afc24c87eca0f716e483d509f98ae26ea6e1cdc313513eae7d58e72a04716dc8714dc3932626540828dc3281e1fdc81187f701f2218c8948993132a427c4d58d2f1e130ebc1af83e1205e20ac14a87291e1144a62db831d102144364c98995204726ac81189a49ce71d4c35386a9251e39ca871c325102143562ed910f251e1da4353506390c616cc2a588110cf6418c0bb910f15621dd412d87ec9b87370c4eb89c10fee291c8ff8de286030d6c1648300a13f0c6c89b4fab8ea61a9c354928f038a06ec8914f59838e41fa790d28f1bbf4bc47e287249b871fdc6cd8f21136d366e57089949b0326c46e189f297b327cc4e389ff12fe366c4a34105820a26a236fc8630b66204484f90628b43219c2db8dde820b268408289a50fee3b944d54105820a168417e89990dbe434c18b832106461fe49a48bd91372261c7ac894c97b34d245ec897912ba250418289ae97b336044c08bd912c91b7e3fc89a1020a16847d5899b0cfa26642aa86df063a42ee9a487f4a13f218c2a58b4301a63c542568423241d1b7e07c87f70dbe418e431854b0cf6049c887817d007600e4831905d8fda1fac3ac87b89f5704142d08999133616cc2db86df9b024d2418d8fab132d16862d08992860b0c1436f45a18b424172662c2bf042a085c0cb913f03a2103c1318cc48b43268407c810510c620442db85b3003a19e42d08b4d1332266c6c093490bbe4cd233cc2bf042a085c0cb81e5051e0a343f58679081941764d0810501f2266443188110b4216cc57089c91e5a2712813cb75132904163fb8104a043289c50f94711451041608287f926e60414351d3610d453d7e02a811d01110416082886523ea1fe47af4ff78fe62a8417a4f5f820a21947af8f2193663c844e14fb9948e275c98f9280820b04143fc899323ea3d7ea028f211335370e4ff89ef1b86271a640d2cd204d0ab64d589971ebe266a082c105062e0c8419187f91849041607c8105057e05ac810860682d713dc7dc410581f21fe40b58edf020a4d246409301169a50ca082c0f902d6239c30384f709d213bc2ed87e30fda0a143dc803b2462041400482ac82d703e40b582bf06423fdc810c12d024e103a7fbcce70c0e3ee627787ec97b30d945ec4c81902216e4612cc251d1a488c9cf4c259d1a26c20b5d31501f2309418b87f9102242c40b585b90036239c6738607041646242a384810951239e1c88fb882d71fe418b8c25003e16f48d5802b0eae13a4105912325e21c942ed9129001248f4473886d01b20d6402d816b19013b16369896a82d72e8440c8a0c81f303e42f3816a9d4326cc50189c911ae2522717c469217538464bf898718a225f2687c9870e5626222a7c00b236a176a0b5c16b0fee153a5bec5eb152a3c4413188228a9f03e42f080f902d6153c3fc86e90de21bbc35f8d0f16fa4a743c48e8d136626bc4db84690c2a3b02687c801184f4bac717454f81f217840b587f90a9d159e2079253028e2c122a7c56701f205ac35f854f0df61bdc9a48c73134206360c68c2698e727e4516867d1c21) (ReplayFast.packedGroup 6 0x2a4e57381031525460e08093f3007219243ea912f899e08fa573c7af046a2b9c26787268b071b0433e86b70b063f7e360867d16461ad4679846d087939862aa86c10b0e11bc7ef8e611f6e3a9e44d8ea7111d44863ff804f205a215c890502d92ee3fde81389a89fdb20b441483a90efe35aa7e4c9ef13ea4ba44ed86c525f13ee62d986ef10213eae0628635198e1ddc6dfd4431355366ea1c8a0499b34d144ff4cc7933203143198635062e219c31b8609198e283c01f8cd9056e43748fd840e998f03143198cc70c122f444cb4d4b8b6e40525eecbdd1325331e37a88630b66152c4088fef2015326618d86f1226d31d69ae89ce97bb031431a86091a952916189913690131bcc89b46a3838e3fe4140464f8eb648e47ed8c748503085c109828103c9013e02789a68293212c8164105956a0bcc0e49268809f013c0828a450eee1fdc0a480c50c1220244cd87f7018a052430486a3133242443778ecf25fd05263bb89a913321fdc0a486f509470ab44cf4149829203143fb864f07ae194c29085130a3a219418b84a3102234043f182bd17ba13dc9344bdd9fda206427a8359198e00ba0a4c8650eee0c5c062815502924bb4204477796b644643bb4a45818a18244bc8a4513161fdc5788990948b1fdc74686f70945228627e912e820b041406286090fee35344e14105809e031408287f70c124d521b1c7f517963fda082c0c50c121fdc082819311422642082c83f1b3628346df8a26809f4bdc30480a113f626fc08286370c6618d401f8a45009e32641b1867d0d0a28bc51b8bdd10d20adc3a987a70fc936068018b8f0971326605092f7020a18d44df86092541041605089bf25ee360433e8685145e28dc64c8fab0c9e04143ad8b57262d3eae51782d525be4c2c5214c99814236043428a370cfa28bc4df92f7193244e47848e6314853c263ad93651529360696280a1a5ee182416a80a10c6e18cc31a8d811e12270c01f867d0d0a26e44dd8fab26021ba48c14fab937226ec4e182d526024d349984f098c6618dc3048f090cfa1a144cc909d1f723b3c16a8fc90dd23eac4d14fc9940a2f444f14fb990ce16cc7dc8fc925070c8437d88109e131784304863505aa19f43428f092662397c9419308a6634d6499886e91f564c144165331a66220b29acca3314761ba47d54f098c1218d431986371e124d5672f89aa9e1316cc342867d10c61bd440893551e124d5c3948753147240bc4e85357967600fa784c2fd0cfa28c478489cea6ab00fc5198a3b269b1d4c59d4d819b0226c44d982d5266f4d245d7530195e226f2967c32710213ee666186f51a7536064cc82c9175e266a69dc5b30a963e34662c01b2015330e2d0817b064616dc9a786f7003e4052640c321198a3e3259dc8630dea152c59d4c25856a4c02050d2f7266e182416a867d0d0a1fdc050934d1902270c4dc89bb10521e244de86e9184932063fb80a10cfa32043048c011013291c404882899030b5466186f51901330e30482d5283e1ba4640ce8d0947219419082bf1a02194c0aa8cc28143264c3fb864f0d0a19f416a80a11a763a3425192cf140a281c50686f1105f1d6c85c8fc50e41128e3fb82d501423a346c086850cfa182464084a3195220bc378818d27fa28ea417ca33105e28b2251c2d51cbe128a640c609107e32045118af1145132067318dbe81431fdc342867d05aa320499a8edf27e21bdc0504c8185aa3a3437b8fb9195232047d58c01147132065188a331902287a7dcc2d5271a3ee29a6cb5b22323b7a629c7eb18a61f9299bd2f70c124cdc9a687f726aa283c5788a08a6ab1fdc9a69355137a26dc57989c2a6ab498c3fb934d0c1227e457889fea69b4d344c9534f864616e47b7534d96ae26649319397141932a62dc80190df635b43298153029232a246bc78111ad4d063a9923aa66f4bdc30487f726853ee67dc8a2692530d6c494533590ae1ba487453239c421cd2984c9c71bc627fa980c6f70fc94bde06289a6a5d70ae40e290a6a59b114401750d1895a434425743ad875a2f52962c9fb06c626fa587c547161d4ade6c2889115164ac6035856e91231d040d78ab68f371e6c448523f904a48fa8a7c009229d4a6632b805c9043208468d51178dd6445a899c3912265469e18c91a6a50f155c2e84ef18f763bc26c1c5e71b052c9e42e8b2718c53ebe3638fae998b21a466250ed820643b2942c2b326f9453e8a7810a99eb1b0467a5281a66e1682676c3bf287920864108ceca27b00b489e52438d8641a27d0c6d31f41076e34481daa1bb19bc86e50c58c8e4312918c3bf288d48b63639356994f00b465352238ad24a128dcc685237135be0148d6e95cf1ebc573441f8572107a866c54b219939ee1838e7a847b214c11e433589b60cd2889c03d22253d7626d8f5c8ac709942b151f79516223c53081db10ed429e18f90a6a1e73a6c21f40618e820004729861716a201841d5829b0f8e19641f24df5875a37d2235cb83033e0c0c6fb82c90d920d6c173806b00c63c842358a052172281c6d28bf3150e15647c8887911fe298420e852b0cb511ae36491470e6a069c39f8df9111e1e2c2358876a1731d6c35450a186060d6c4fb922517e62a1c23790f2a10b185c7d2c15d0cb9076e3c681db0d6d3c863c68f8f0d6d3a863c58a60992728f45248a2f0e56))) (q (q (ReplayFast.packedGroup 6 0x117c1e083bf007e0ea4316877f105637c222fd10f2916327c22f4d1f92a23b944a646cb8136126c0e785e3221e3c74117932524a21764955449b813617846df809b0bc2126c68f86ca9f07072490b46cba32628345238a3f13d61b2c51c4d1f8136347c1ea90492475347e0e7809b24fa5124a26892b001e4fcc07d8f1d150a3862495c4cf221e158c928445f801e133c2ef845f1a3e248c495847e9be3283c4f690cf14651b2e23486cb174936467ca83e28937026c2f0803b0202176c2ef910f1e564a3c0a3849b1aae36449599325045e158c1aa4d578d5a098c3534d4f9a5a040493e93f3001d34b601c803b225d3446780910e9a13290439e8a329953304c519409b8ff2026a5a9ca310cfa2d4a62ed31906a92f863f687e3050a0b025e7c9fd146227ac21c8be096b7245c29b4b538d8a2ae2561c02711f610fa402c7750d4d13b625684ab09da15423bbc8c303651a8e378831b0d45159e50f8a2313c22dc451044a1a196176a24ccd0f13150fde4d089a30e562692046c12901190e9e13283a68137026c4cd4347883a1af20c9d3cb069d026e4cc819307ee026a0c9c7f70326267c4d5922b1745064e4cc899f0aaa0d1c0c9809b0ffe013c4d084990c2a26446848b7b269e255a24cc865055a1bd44d58ba30efe43ac15e91c9005634449d143478fee064c04d83470eee33641fbc3170ffe013c1be8bcf05e90d1e3fb8193068e0fdc922881526e50fde4cf899901361ffc0278347032615541fb89910ace126419192968933216c5a98a9504be0e0c12c901d04c6101c20783c1077e02a47e0803f0b7232d4408922923de128453243f7900a20821a3c7f70326026c88c8cd926e64d844c890090ace0fdc65490b721a1064e04d87ff009e2d6c24c8c8506fa0c5c0e081c91a5a1ba443292310326400498581030ece1a9c225800e832707240e08c5d25f21d4c0c9800f068e4eea24cc7f7013634b45ad87ff009e126456189a90dd2424224cc6e918ba4be43a98f410d521264739890d266a111c8ac901d007e003c1e093e88933219437482bf093237f43f64d2d8fee026c5ad8d2d133e3e0c9494d2d8fee026c3ff804f039e4564a2489ab075248fa34fc5db01f6181a327c3a90432401204dc09b1335064e2258d2d2899026e3278d570d3e064c04d926695874c1c4f944b989720cd456141fb93a207ec8124d498d9a4c3a34fc7f70136193c6a4869f0ffe013c6ab8389001217b454a81bd10d920161d488048d3f026c327869f1a9340848718d48900b18546f8469f8ffe013c6ab838901361a7c081901d20023bf412a935510451a7e3ff804f1aae0e2404d864f0d3e26646a780fb10da07341318823100a2f3c4994df1a3ca20c26a7d00106aa00b401493cb242d1a7e3ff804f07124d14901409b8ffe013c6ab869f17a61fdc04d4bd3846e33c48e387a5007e04041aa93d91ff5026e3ff804f1aae1a7c678819317a6040c7cb803b0136353c02d8df09f2f040c1ea803f06a2158c90d4347820600ec04d8d4f05e2407467583469a9f040c02c8d4f21d9026e03a809b00b12f4e3ff804f1aae1a7c678800f1b6e2f4a678c7a7046a471a5e9c4cf1aae1a7c3ff804f19e200ec11f860919d63fec2798bd3124533c601f83d5041600aca26469f8fee1a7a5a4ca9315cd1a7e32787ff009e355c67882370d3e2d240ce8f9703c60a341478c7e9f2f158c901469f8ffe013c6ab864f19e23e5c0dc81bd0d3e4f027cbc23700120e24802920506aa03ec3b0886d264a4f02678c7ff009e355c9a690b11f2e0bcc17c831d1ebe0d541a8822f046a0f54678803b001e1edc03c8a9b005d3e5e7fd8385098e33c400781030d3e176c7cb93b4a1631ffc02790b1039a4f2c1318261264a0d3a858c7ff009e0c6c0e18cf1001e1a7ca3383471f2e194c9da8ceb098e3fea1a3c10324fa176c1a384c728d533c634f84cf19e24bc498b90b0a69b0e2488e934d26ab2014179534da68a0734131932522ed4d160e18a948c9f1fdc32753358ece320a962c02b00521de28e6c1c128d9193e3ff804f1aae193c96286e9239a07048cd8ab0a39b4cc48e6930aa66300a40e48ab0a6173fec01780fb200147363b391cca58b193c4d5899f1f0747945d1464f8ffe013c6ab864f1f061ba462e92f90ea63d0435481c1039213cca268ffb005e34b41ea8ceb001e01e487652bb863a44820e7c75d098e4bc49da9317097e073a890cffb1ffa0bd40e4807f005d3e0e4cf90e31355193e6138389258a193c40e85eb0bda2a5491c886d1ffa040c80e880d15d2089c95d86aa9caf1abc06886a89aaf355c4cd4e278d963e0a6abc7ff009e44849858d5713324cc44eb87f70d1e276471390908f7f0dbc3c68a690f7e1ef43a2874307c2196c5458e56a66350243ff804f22424c2c4d48d57a66a4b149988a411aae4792998d2c5266a3bc46abc75b258a355a985d30b133d4c262999308a6171fdc5d189aaa6133f643e3530188da403a97fc7290e5a28845498b4b15cf2b9c01f52f98dd239f297bc0fb06ad4b1642483ee8e1f1d0c3875121934244844ca52a182be19728fdc6c111210f761ee8660a24344844cd50d18df600642dc90d087bb20c41ee87c6a24344844cf433b86762a2a890c99922421fdc4d58e618c2a1e247038e60a24344844d2518385361f12573c3cb2305) (ReplayFast.packedGroup 6 0x512c693803f0f4a3b7c3bf945319fe1ca42b1840705fa33dc59cd43b14551f5e04d88630dd2168400e81931ce61ee4a298b0d19fe4564660877489d7031404d8fe901b61bc43e5801f0fae201ca25927d014a325401f880f1e3213ac2ef9428901f150c965910e900f4a0431b8d4a8faf177c9d146798a8619e23e5c8630dee3204811801c8de3026c43186e90b4200740c986790a92456435190871bad1a8e3b4910e8cf3514c3f5419390c60c8433c8f8c81b7026c06d8b3903260a2c148834f08bf177c7fd419381360314431845f0d462ce406d819305060a2437886bf19e21f2c2a487d71ff647148f6819f1dbe26844cb8ab91f911f2e062809b1fd2036c59c845f0d46218c0c98cf1231e3c641448563203a316443646f189e21f947fd91c5203a00a43f04193813619c47fd8549032519c61a8834f01f6040c9e5886c8b6f08d463f447f846a1c8497b8ce68327218c887822705621fa42b1834e81b71a8c22f80c501363fa4a2580db0ce216dc23f83d524fa177c2f18ffb0326485a23fc7cb01a200ec23f87b917a6177c4918ffb001e522c88745b78136031422f86a30ce2512c06d85b70a92150c01f8ffb02020d542f1910f279608bc5d4886c8b6f3fa443186f10b6e0f5493e8cb10fd2177c2f1910f0fc3098c90b45b790c600ec18281470cf6177c2f1910f0b6e203c5d49217037a513a378cbd30bbe4fac7fd87e928de5234160467181360314a2580db10c619c437887d107aa051c403867a8de319c404d80c508be0f5408087e10de2443c12e825306a91f86062809b1fd2512c06d89ab0ce20ea43eb910f22163372378c09b10c61fa439493eb132e3f2462889a08ce3026c0628fe908be1a8ca2580db0d7e19c46938bcf007e1e944cb8fc9243a2682338c09b018a3fa422f86a30ce232c404d86f10a8600fa378c09b10c61fa49f58f19074e0d3c275ccdf09d6003401f847d0fc119c604d83058202344206dc6a3018a026c43180db060a0f5401d81010ce21ee46968bd3001e177c8878ffb291519c68c585491ff60d548708259221d0c1604d80c510c6036c89486a308be3fa493e8cb1060a349c01f8cff0f4a3c648878089194d0c1627887e51ff651343bd8f1904c621b206dc6a3018a026c7f4886301b64b3c61283d5007604042ed910f0ce2462c82e87b90e3a09741aa417193fa28c44f5898f12e60c144aa40db8d46007c062809b1fd2218c2db8c2507520f5401d817102a2036c2ef85e3221e022c5d4948b19ce09743784c25984a32c665882c0984b3094693803f19fe4b248874d278076353c3dc4c25a31613c42a18ff31e551a8e062809b10c61bdc811801d0d4618cc31b803f056a2ce418d8811042a19ac14787ea9673031404d8fe92059074613181d08d47026c06288630dee408c00e86a3056a2ce418d9445042d2ce606286a3056a00e404d88630dee408c00e8b391eee470c612821118b3098c8874b39818a1a8c04d88630dee408c00e8fe9056a1bdc59c8c2509e23cac07d802f074e505a59cc039007a0a2c8518357069e084407d8a848d47026c06288630dee408c7f486a30636204459c83d524fa511462c4b398076443c33882bb20b91a8e04d80c510c61bdc7f486a307aa00fc2f1910f057633fc12c83a7069d1a8e062809b00761a8c3dc81010dee3fa443185e3221e0aec3f28259074e0d52351c09b018a4fac04d80c50d460ea443186f7221e0aec378c7e50efe20ac84e46a38202218c37b90231fd205b693e80a502ae05b4781445f8136031443186e908be18cc31b86a31a4e00fc3788b391eee0a0c1448b0d0fca1da48e24b399ee203ec7af8775194e00bc2a48b3916193dc61a883571ff609fc58646f18c6e1ba443192cf0cd61bc47bb8df185061faa693c6a30136117c31b8633018a1ba44319129007e1bc47bb82830cca1faa378cfe90de203ec5588a85210d1bc62f18f028d47026c22f86370c66031437488632046007401f82b5161a1bc407d8df1018a026c7f4845f0c6e18cc431803f0d463ddc6938c248d47031404d8fe908be218c3749023003a18dc319803f056a2c3437880fb0d46349e394936c8d47218c7b88c2488bf0314374809b10c6117c351803d07aa178c887877519fe32c6129943e8d47026c062845f0d46349c65885df0bc6443c5d48f82996332c43748fe910c600fc96790d501f61dd45588a85121a0d3c338918e9963007c3748fe910c616dc89490d501f6015c6588ab101b62a14486834f1eee0f5414186770fd5349e04d86e910c6408c00e803f056a2c342f186f1856a1ba43ba802f184a071485182108d474be43a9946f16bd117e374809b02024352062c09b0ffe117c0508bdd12ee03147d542859372270c4de8ee51381031604d87ff01422f744bb831710ce031431b86330c121bc400e908d0d46266414292f51a4e28245df8a069a4f4bd42aa8af123f10a168588d27050a0a0c91d840f02f23c72142c409080e05e4142827f1e3a1c82693c3d70f6e349c20350b1956a0e3c263875d224540961578dba8de31684191817b0b6e4054378801e9a970c8c0bd8d4aa013048c2074f9790ce0c8c9944df186b23172365c22f1e3a1c9222fc45f0c121b2a6dbc85911e91b2e76792f488bf117c24d462d9b6e266a24dc99b2312269222fc49b0136178436585df22b2)) (q (ReplayFast.packedGroup 6 0xd4c07c85e522820fcc2a78853057a26a45fa920e8a9f4e345138a0d13d628e44eb898f13821a14367846917e21ae43cb8caa87e7179c0c08511249906063fb8353228217940c0924f078603d442982bd108e1ea42a692d70fd906062f291410bd21fdc67885770afa0fcc7fd8ca710424a9417a83cb00ae070c0c0801f23b50fce67887f70bce17948a08353198a03d419f82eb089a31fc007810307e6153c2ed850f0fce094c12e901c99e31fdc2f385e52282331407a8cf707920f2c6788d1105d647543554d11848226a429689a3172a273c40c8b95102a0dcc50289e3143e00fc39c908517e213e43cb8a8c99e31fdc07a8cf099ef1fdc07a8cf11ff6329c1a78083044e0954129822b003a40645f44cf19aae0cfa66ecb95139d331e50689eb147214b45f84cc58fee493a661c01f01b131fe0df86a88a5b1b0c36789e286a731fc3fb80f50c6a191c3248c9518fe1fdc07a86350c8e17942a69141048217a42f386430c1244e413487ab05620d4c3f387750a590d4e31a86470f560f241a94c95992a00fa655c7951a8132563d58853056e314a118c03f04623216923834e99030c6489b4c7f8fee3166321924e987745641a84c259462263c79d897297bb03fc2504bd38dc2278a36bc6d7145d2f3e6bb82e69753478c51f452d9ee60f4c5138a0d13ae197432d908502c214b46f34b4d87a649745184a85947e289c5ed89ea94db01f4410493782de30ea36fc6db0dba25821a9d1410bca175c11382b10a9a1b7c1a9492b926e264a410d2a5070a09541aa47d58016040c3ea80a7101f15e402c47d78fae4052403cf0d09d91f863d690c08faf049c0c047cb834e2e623bed1d7079a2c148554779a30224ca399c4cf218513262ed812109911bc627785508dbf158c3f346a3a7960d5233ac99b0c5a161a338ca09244e161a2d0c3b3006d13ae11787590e410fce08183f288bf08ac1aa43f3a4aa2ea2192ce2b145107ae4e88d2f1671073e4fa8a051466478474340a18fee02820b8c6fb064a4292062c8630dee408a050c7f9011b026c3ff80c5011a02845ee897710ce0c5c7dc8faa811b026c06285b3011a073c7b7934f0dea152c18b8d3b0c66434c1f98170839f026c0468867018a16cc94181cf190a0df418b923122fe3ee420782f5279605ec7af8354839f026c04688670bc203142d99283039e0f041df845f007e18cc29f83f3221e204435f81eb0e524c94922445f877e0f0443385b31f72117c319803e88bf0efc1e083f30a7e00fa1d3c8670b664a0c2d08cc4839f023441081cf1b7d0c2e68f895483d7205418541cf8136023406281718b66219c37792830bbe456479584eb069e03ec223890d005e4b5c70c408d813603142d9808d10c61bd42a58171039e18dc0a3867a82e3026c062808d0dea05c437a90630c6618dc3519356839f3ddc6f883d482e31b7c2ef90f6811b02340b883a925b6026c6db83a703d6177c7fd877d0052522c3f0417182e2023404d81cf08be19c20e7c171011a026c06285b30dde17840e786f10e66151422884af0cea006a399cffb14da1de2378c6a90d4e07040e48451261519d604d85df257519be3428712839f073ca26447f9ebe0bd20b8c08d013603142d98c990df60c6c40888591b7d02360b8808d07524b6c04d808d074f41240f5d325221d064e3668bc6811b02340b8cdbf0bc2026a0b6ca3313222f944ba40db902a291a046c09b018a16cc37780db011a006c967816d007a19d4805416d811a036c04d85e1018a1bbc0b881e302da00fc319927d032505c604d85e102e1023606d809b018a1bbc0f58039014e0e9c0818059011a31721d3c039007a0e9c00781df037649221d3c4471aae443a0f5c0c50136036c2f086ef02e205b401f863324fa07ac23f81bb258a0e9c3568cab08a25004017447f989e07aa1d3d2c5074d07ae3378a6482db178431b810102d905c60b881eb007d05c631b8d4e81b7026c2f080c50dde036c23f8171020634420b8c6f104620d3c1ab817101f60e9c35446f19c0219be223800e88ff1bbc2f0830503c600fc319927d032617840e7803f289218cc266892b0ac649f49f041eb899a178c365910e832707ac23f84eb088e11443528193001d13ae84386ac88ff421c35441eb83d61ab435392c5150907ae2238451001e05c43548193a8021de20b8c90d25ee2a1206dc6ef013616cc00c9023064a216406d8039202a19bc93e80a92451036e16281e5037632ac7e68216818b026c3ff80c501b602845ee8cc712ed036e04d80c501b605c4642837d062e0bd40f5847f003a3d7c1aa93cb0dee064a23fc5a11f2e1bdc00f41eb83d632120b8c0db018a026c7f4817107820efc23f87cb179e00fc4cc84eb0f4a4fac40744eb8e66201a23fc09b10c61ba401f94530d4633fa0b8c0c501363fa406d84eb0072330c37887cb02e2266423f877f0f4e1f5c399cb4d1d8a278a23fc0c501b613ac378809b0f9600e46618fe9133205c439986bf08fe201e4d5922b0faf265c76f921d1cf11cce15b886309e21fac33b8dba8de30adc04d88630dd21bc4586828b285113ae062809b1fd2036c43184eb0efe1f5c3e5801f179e201ca258d27007e1e945e986bf0fa6177c8ac840705fa2ce41a782191dbe265c3898edf0e6639e25e9c0c501363fa427580db0fae218c3e5801f100e) (ReplayFast.packedGroup 6 0x205461241b79e460b1c1958b4d05621be40ef81b7041d1f561e494508aa326a44d086c326650b1e2d78d3501ba3f3c00c832881ab44e4043818101aa1bac3ea40d5810e1eac3fb85e922820ac407a82c710a60f143f28563080e102c6ad80d5019215fa163c5e71c864742157c6c31341021e2ee808683f320dc88e419d8dba25ba081c92b1351021e043842b0302114c2f387f70206269416389a10e7a26a2081ca3d145e290c39e8a3d187a28ba043c10303021fdc49a91410bca179c0438a5b033a002c03e857f0b3607e407c8d570e661f842a887ad055d15462a8848116351f860e192ed17d91cce2b1913a83f32a4c3f090ec833b1fec0c0808714b6040c49a85e522821fdc39980f9101e355c2a88a6d0efe07e42528579033907e65248461170906766ab892309522c6c00781c3045a0bdc0fc819c970b1ad4573c67d134129b68a085e9280e003c24081bd045a12945488b848e67179c0818a930e65021e49a9141010e03e46ab85e726d6021e0818935010e098e2f38262901f00ec26690c28e67040c131c7e115cd021e08185e52282060401e803915261ebc2a880f9217e29b4043800b0ff6246c05384810bb2203c2524087820600f401c8a9314da03e411487af03021fdc3998087001e166c8af848104c6097c58d940b03be0f14195820e94db03e40c085af0afe129403b87331ead24d608191390f5e24d2218c6f322d9057e9688976820717743fb89a70302040c22985e708561442081c10302be10c407c87d59aae450228bc1c5041d128628b8427094106fe18f8d148207057c3ea8103242645041c28cf7103606fc01f4a6583821aba422c7f7134d040e3ea81810206111422791410afa4afa163d1451341040e3ea818114b6179c3b991410bca33dc1638845020629b2163c385103608ac0de803f069e099c7fe92a507860b1c103857904124262422c7d522820e1440d8cf70302299401f481b8792505a3eac15f0862060422991410faa15fc40d81bf020601dc2ed90b30a2e129425386f30035206e68c88451a32450467b924710360d641a78227007d1f560af84310302114c2f391410faa06fc67e872916221abc379890d04c232123eac1810b3616bc00487d4837f00f40c0845314ca355c0df822b0de647ba67ec8151a3133de1e581011e0110c62f387ce82bf06040af84532282179c21881c925861aba218c5e7086219243238e43007d3256a08835082bf1fdc0af8a2f146e179c5ca8a4284633fec1184ba98a063d720afc6490c8e057c01f4511a48a4cba0afc5e7248a057c215932e82bf179c13485110fee49148a082410c12060452d8a49102a28e45d48a3f144e25548e78781150e19746018bcd0f8a057c0f48cbc8a231924323803f0bce190c0c087f71c86120c2b48a49248a20544e0898f059214423e5c67f0f963692601c4df0cb52af632d8a268a233b7c3fa8a39147e289c5068abd0ac214c492587f5082e10f44798511175228c48cc898e96371bfc7f54abd947e28c43c0869c913b267c49f8d3f132913261e287af108d06063fb89a70bba0602157ce0f007a1334264800f0e4601f47e292ac8303060415787a30fee03d444e803b0bd245042f28ce70a9a3444390489d83020abc86282af030217a48a08ce7007e4d940c0462f8f4613ac8a045d5839235e2157c7fb19e20abc2ea8c9501f234642a9889d0856475435640ff81fe176a2a9c9a508fb2fec4d0444197f6287a157c7fb18060f6464a85e70baa03e4157882508fa154c3bf803f19e233dc58d8cf1025e1dfc07c85690b8e33f4678947526ce3adc2998eb30f863af439e8743123a2a2c45e84410a661f0c39490330d5211a4233819f130218bc55e866106120592220ca05130e11a4980844099fb1dfc4db89b3137a11a486785330912404c4dc4cf7944e27ac5068a3f08d2433c29990331461154e64a85e7030226a458d8cf1132630044c58981130a14cc2348489085642fc690447d8baa060426684c90bca11f42a98cfc9807300c64ac181228200b464a83c306fe512264ac1810bce0abc64a87ad15cd32563fb81810baa179c43988472182491a157c1810fee1ebc3fd85e7192a0f148a093650ebe1ca452482af102a27aa157c5e7102a0aba64ac7f703021ebc2ea8a930ff6179c1348873132e211c678923b0e52346464a8ec72052264c81789cd13923af430b889a992b349c8178994855f28349ca84690856450485f82af045228c468f8292888312247598f4311261cf447b84408bab33dc3fb86350c92191c2ea80f519292a164278db28bab1924323803f0c1218d40c085e7150a1ebc8a085d5102a08a439487229a4f26dc5ed89bc9a3f074c5834cf78302191c31a8cf70f461fdc07a85e9228217942ea8ce70a9a1c8c688c2530fcd33de31a86090bce33dc4cb8a851bd62f6c9e74cf78c92191c0c08a93007d227644e89a499e31b2436789e6830317743fb8181134d331e429823d19570f0c42387a928490fce5218a3706a72e5451741818ff60fcc2f28cab0bce06041a980f9228217a46788853057a483c394877504c64a6c67b877f102a331a67bc8530fd6314c7d1850f218533c692688150e52199c9224cab87e60d4c0c080f90bce32ac1e98d18998b0aec0e1821687a7450499883d2978b14945e24caba7a249321f9c5e70302)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45f4321932101a207ac02c917d133203d432186090aaa42449a541eba2fa0cfa0c0ce871dfd05fe02c817f0302190c9a4832907a607ac24e8a2f130e273c939894c893b19fc9208baf125226021e9c01f0c8601642dd86490fad06064df89bb137226bc863867f176d05fe4e389b113ea25fc6b9896281a31fdc321805901a2013c51e8a3702fe20dc1f78b7f148505fe02c8643146e013c1e48a2f172a035452140d18c8605fc06883d3140e28240c0849196fe28321e9c3d308d71b244d243d393462694342864305d6155430485891d0e0344347817f05aa09a49278483133e2654703832b132620dc1f783a396fe26a2195c46d0f0215543fa82d1059e21dc78988a711e6024c03690f30ae1060641b8c2681a3190c02c8609149203444f78a03140e28240fe89c9140a476446b8e0717e61a74679872b086614ac3e2847105424642068c9a3134a2684524805902fe0b5406885551dbe171c5c7872b152e10cc0c0830193261fd416882cf000e243c25c8d4283030f245ca80d5135103464f989f7138e27e44fa872b17762a5c3c08a871fbe2f1c3e2906d11f60a844654087810e49dca0f941901a23a1c7038b8f23e21cac3c08a87178e1f1483682a114ed05fe02c8643030228dc51e8a25131a2754027830127ee2924321805902fe013a180c331147a01644fd86090c86282c703855504d2171c2c3800127ee05fe1958a42800328f4517872b0f02324c3d98b8f0002009c44b890f11b208840bf4181934a171c02c86090c863164241818107460f4c1808a03140e26cc4c089c90d0a0c0c1ad915d1802156c2ac8a0d1c0e11ac32d86f30a62392492c43018746016432183d30aaa4e6c3048e8712ee18245e48269092227444dd830306b611bc16483011bea0b9c0318c44892315543428da513250f4e4f989ef138e25fc52790a113610e8e364897700b2182432185c718b2120c0c08269074627dc50389d11c820c0c1958a211472196c84287bf2096359a1d1c0590c86171c3048c59090606044ca93f713520cae41b83ee85d701644cc418184d22924163818124f626f20c0cedf030225fc4c489851fba343c4bd8979130e260483586b719e64c0470382a120da4f720c0cedf030227dc50389d1145626ec9378e4106060d6c1648adf05cd060676f818105d6281493189b885d72eec54b8fd51366272479482c90606382a163c26904c627e45119227141228d44e9898b145a19c47208d850f6650b2131cedf04c625fc4c489851fba343c4bd8987130241ac35b8cf326023b04703846f17920a847ec906d111e025604a887684c7098c4fb8a07145639042aa8e87179222442378d8508da223c54680951dce21da131c18113422a5c3d98b8f0866098c50181fd13922fcc34e8e070a56223c47e847084c72eec0d3872b171e1ecc54b83311d0e2f247948e4114f2223c04a88cd120a386c110878502fd06de2aa8a9708662e3c6998ac91b021a745388534830327cc4f789f50e562f945dd8a970f02069c2c1417f8e2a2ea469e40d5952a175c55240d193de27e479889da819327cc4f08bd11405021e2b389f280b3177404380590f461fdc07a85e92282339c064885301a103268a0808700b21e8c2f48ce71c1e501c06485e701aa05fc00783a30e423f145f6417f80b2032413140d580b2179c248862f010d032604380590bca17a406440d1857a1f92064cce7271d030620580c9080d016604385e703021fdc07a8059018206dc11e8853058e114c222844f01a22ad406a85db22820af45a3817f247a4a9c20542c780b2021c0db8853047a03043fb818101ea296c8a082bd071e2d1c01f83c70816101c0ac81430626176c00d84a109521494331899e85633f0420541b7818245042f28181036e11142be92bf0fee021c2f380f507a626a20dbd1410bd203043fb808701ea06dc3ba82c6836f179c8e881810182296c2f291410fee021c07a85e71ff633dc40d803f0f523fec40d803f0a8206dc952873304b61f9a0dbc579095e006c15d92c30fcd03564299351188e15045a387e3057a1dea068ccc7010d03060c080c108a610ac3fb85e70aa2269a060c7f7010e03d42f380c101aa034442981b70f52450415e803f078e03d44d48815103251d439483590fda23b420541b7810e214c0c08fa322820af45a3803e82ff2f7401f40d1a2821fdc04380f51aae034206ac0c100b2021c06a80d110a632aa06ac7f7010e060407a82eb162103462f3833e8183021c2f38059047a12448a085e725da206a02cc0d100b201f43fb80870c8e192401f87ab01ea45041588733106e1f9202cc0d5010e191c32480d1007e1eac3fb80f50bd245042eb857d056205fc42983c50fca158c205840700b203046ad417f810e179c3238649007e390c8a082b10f5618243fb80f5106e1fac292938d1579034689c818102fe113c2228453036e192432386430c12021c2f387ab001e08c42be85e922820ac40de8733251203443f38f231a6a12747e7945a82ff05fc89c42c783921aaa0bfd067010e06040bf82258eea30820bfc1b720ce19240c08a5b02fe182404385e722820ac4721945b10a60f141c7840a836f44e40c080d5088a114c3fb80870bce190c3d5800f0bd245042eb857d056208943ea81b710a60f14a0a80f51dbe1f9439482c7131a28bc5f28970858f) (q (ReplayFast.packedGroup 6 0x4b7c4ca40d580de021c4d282eb030e01bc0438a490002035462a899481ab268c76f85550b0201640278269133e2b243c08b2517e62a1c9808181056a03542c4418780de021c0008995070607aa0c0cbbb0e562e3c0c387c503d2091c1528cbd11ba390446281b0810f1eac07a81808003021c78489a500b216041758001009e021c4cf868f04d2264c4d180d78aaa1b243428781164a45745f98ac926020ad42c48e070655021e4d2826900b21604175800100de03e40278a49010e1ebc4cf80c90aaa0f6401c803d03f2185c3098993134236147178997019e0ea405682fd061a45d44ad80190ef9033e02c823121660e8426784c709023c440fe84a50b7e033c06b82f483f309a402c858105d601bc4cf855501f2161c703846108de26849c4867d1b0a42145308fd915161d0434a890b0f9210ac4ad852521fd02b60568a608193267c0648613058d03262aa83d90b0e03244c94087934a268c17580011492171c5f9846d1dbe15541fb89a10d2a2e3c180400185d609a42e38a93010e289451b81f9131a099451e8555149228bc00086170c260b4a000c3310aaa161c52492b10001021e1328086856b185c44288fb21e62f0a132c26507dd021e17583c915260f642aa805904d2171c5248edf056a1dfc1459005010e2b240db8555144228d451589890c2e0b4e95b8a60836f3b7c2aa8b23159206dc4d282c78c2e155453089a1256e25da0dbcedf144606dc50f42b5879201bc4238265903e07aa043c58104d2021c24182c68303212c0c0828316aa1f92118ce81108d07f685991a083f30e240f5c81b152906063d5884b108d05fe2aa8d85015b3d2c7ec8a8b06ba0f82037d1390c86266c175806f015a3154304899f07b209a44d480f198de2e847438bc90cb6197427e817e815b016432180ad0c1201bc54980f100b21824321806f1526266477f89950f7609a40f589b7030211bc2348bc3210a196c4428c0316b503c6134899903023bfc237899501e207ae57089a881e326dc4de89c11c0e2f0c842865b1806359c0788eb0819311bc06440d18eb63f6c85c40ad85d62654056864313360164304864304d201bc549804f1326267c23781f901932f249a48a4b12ee0d6c5b982e71bee394c62240ad80b21824321867480df0164050806f078a191c3218059015a013c06891e90f56214c15b80f509e21f948ac92d728064e72056c64300de0f1430480ad140607ac5ab87ab10a60adc07a8a0d0fca1fac3948525019107ae02c8643015a27bc5038a0300de0f6413485c7141207f43648491150e4b7c50291d90e562eec34e84330f8a19bc0f482450a56228c6c040ad80de0f1430480ad16ae1eac42982b701ea1f943f587290a4a07aa092c407081a456455a8265024a0e920f5c9a9133e032640b866106b2380a056c06f07b209a430480c903d602b45118a35147e1a141188a490da225bc2aa8c571742206402d835905b646ec52c42318aaa31bc5d08ac9179205fc32e40ad87b20e8c5108ba117923a1c32e80ad08de04c46bf41eb80de182413480c917923a1c2aa806f01a24b7c76f82690c1203564cf89930fea0b441678fc31e2503461e280d481930f6402c89f313ee27e452780c925be2dfc4fe40c98f0227d43958bbb152e1f145438fdf048e07a447c82a480df1fdc321899b0c86016403786090b8e03240688181179211bc13491f513522f0c32e8819180603c46378ba102ff04c40568e7081e3381c842832881a327cc4fb9225138e26c44fe835f18de40bc39d8739111e03443fa858705a20b3c0d040d191661fcc2b08b99043e03c2064c9a300b2182406887ab0c8603d4037804f109605240bf85550192120c3dd8685056a0b4c0f5823085a726b46d2897a84633a1c237855504d225dc70386851b4a0b4c4dc417f8f7627cc4fb9225138e26c44bf82c90fea05fc4fa81eb9bde37fa0bfc2c906060d6c1738b830d8635cc3d987cb191e236c0bf406f8192034407a917d00de28dc4ea8a4316ea26340f5835280df03448be80c901ea190c0378a07139228345ba898103d62e54502406f80b203448be80c9090603d43dd860900de07ac1188edf04d23a1c4d4846f067e28844e88a2b1c0e1b0c8188f1f28590cfe5ca89cf143e3ea45e18819210a300c194c371151908c64fb89fd172a27d20f5c6490c8e4cd49988231261501be02c860901a21eec8be806f0192120c1348e87179207ac5e1865b0cba300c27e8537026229ba169c6c3171e1ecc0138a8b122e0b4a0f5c555144226144e68a2708da29a462b8cd10e761ce416682cb14f501be4f989f7244a271c4bf89fd06de0c0c40b873b0e7231bc4418897111e22b446f806f0fea161c16682cb034311b443b406f8fe615845cc82e505ce0684037817f82c641c2064c64301a205fc0a480c91dfe171c02c86090c8603440bf81490192013c0f5855516ee3dca0f5c9f313de27dc4e389b113b627f41af86cf18e211a47608c6f102e4e14385873b0fe60d0c43d8eb4819303440bf81490c8609a430480c9140627244ee8a0d103219741b8815d0a4d0326175817f06620164068814905aa190c3dd86090aaa50640648e8726962f0c6378819102a196c6018d990e7622848a4417f8c8601640f5804f02fe153a15ac74d0fe905fe0f580d101ea1eac323884b18a60ad4874817e83d7) (ReplayFast.packedGroup 6 0x501c97140e99d6615540748ebc8447000442881f1134a01640008855109a2d242e3863501f21fec09bc7070cae20944d4899b132a264c316835f0d9240bc7598ebd1d723ea4394873d120a268407487f105a20b3c5648877097a11b4353842b084103a648e88cd11661fd4343868910ee088c09b8e4501d2162a113c4e3178507c64d18227000218d413181f101f20c1411887a90cf10c1611380010c6a098c0f88203102639349e941f18ff6268c4cd822703e2098c18283ab04050f260e28ab08757000431a80f9007e265417587b50d0a00045d79349172a2684998910e860b080c9608227934607c4101826316fe089c01f89a5000203d42a187a90fc61fac12f910e858f257c188894284c7268c0008851046308c44d242398d923a5a113c00107960c120f8c0010c6a07c4101822701f208e4131823d1349098e40993d30f56211c14187e50e52265481789928473268c118cb7f0405089e0f880010c6a0f2442387ab2326080e4d481f98bc200020f8c001109a215442893d3106a07c41e481f9050e0d3c10185631cad080e000910f04c2206a0f8c1f10002214442692b283f30f24000910f1036089c61441f1800221344d4418782de345a0bfc6eb0a9900063fb800081ff466c43640018ff60002067cddd00d901be3b487e680c327f44fc8bfb13e9013e2158574806326f44dc8bfb1381000602c83d3009e0f4c018800100de01843d680c9899a080c393880f001208e2030c99b00b20f4c03080c900de03e41638998819301841e9800104ca3f2c030806f00620f4c13280ad0aa601844d440ad90a64e1a030c06f00620f4c03087ad18aa13348eb823080c3266c018806f07a6016407c80610eb61a9c2158bc3133101860188c55006201bc66d80ad149200041e982eb01f21dfc4ca899f134a264c01f89a101ae433c82f812f0cfa265c0e986b508c203241d58cf503b2256c03082fd04c645d2030c7410aaa361433e930101ae05fc7a591f700c22e82064c06f00621554064899f1342361409789a514c2227c44d8acd030e03fc18680ce81ff01644ad81dd03f2061407f800e819f0a8c63b83e70e82058454540c9983a248a056c3d30062000403780c91d920bac07c8481105e0f4c03780f90aaa00c462a8001079a3c942ed812f0752336c02c8a49132a267c4d289931342035c7178d85132e07e40fe8a5112b6004405682a303b207c2064c03100de315466d83d300b2000411880f9099e12044cc882f149226544cf89a5132626847178997019e07e40648977075637821e9c03100de0f4c42083ef099a2a8c39343ef87a60f2c1f743d380620f4c3d68b4b0ac62a6ca2443d387a601bc0188d4f07df000401f43d3806223d454a835d907245da19fd0a70303065c0f24031933600c40c089a501ea0bac1639266830300c41d189a2806300c40c082c596ae26920c0c99b00b200c496f87bb14920b1402783d913461eec3c08a8713320fdc4d08cf503010b1642783c30706208c96b8a94856b3d3c6e0426380320b1210ec255047500c601889a68293071c18c82f28063268c4cd8031043a0bac34289a502924cda10ec0311cde2692018c0311345035e237835c806301642e38031133626643648555133e1e043429301159226544c987f505a20b3c43e89091b022e2410e80d6806300c44cd41b785421cc43e240318d9206dc1e989950712295402c8999133e155434782d50662204c41287810d0a2fc49808ac907e63d2c15a80311e420cfc13142b59e960ad432e815d07dd0f4e0db89950f763b7c16a8781150e0fdc4d08a7519ea064c3e2906d054244120dbc9950d92292c0db82eb133e1a3c1988001104a0f4c27c878107e625dc7a584f90d0a4c0484282630e5e1cc471091f687e72c949808a8704f20ad45e4813d07790fbe53082630e5e363a131c7c50f863d347ec41b780b21eec5248999132a01642e3878113421eec3958b710f8a0a6c0db826287a700fc08083cb0bd63caa1d0c731053e1f121aec6131d0d0d4e37086e312c10d0e0b18944867f1cbc398837a8657067c194c05b1f0d06761948a3d033a28b2194cd31124225c20f5c1eb147a28b436d89e683d707ac36b89e8860327cc5338a1e80031fdc00042d38ff6266a0fcc3a1216607f487e84a483d71b545e940d5935e2dc44dc40018ff6266c02c85810002035402789fb15260f248f480f507e607e484740d580b201bc00080d5133207ac07c82c7a12226a20f5c06f01aa00040f5823d04cb26a4126d2c1132907ae00085531351035602c8001007a01bc54983c905d6035407a81eb03f21a9c62384f30d3d07e63ba87671c7d07ae1578a931dbe01bc11e87bb0aaa16041348059159207ac51093bd147228ac4e884390876421478f8885151a245c0b0942083d701bc11e81eb19ba275a0f5c55515263b7c564806f047a09a44d4833f1f5207ac30b8819102a0dc439c8a8c83d72e5450f41879e92223c128824d0d2d03560008a9307920bac134818701aa07ac51c8a35102a206407887430e8a3d2430b8613151907ae2aa8331074628fc62b8819174220547a482db0e72452206aca2714464bfc5108d3301aa19bc1ac926c830f0004549806f07920f64439884705160d3c1ac93b90746206451f40d5944e288c97f8816810f2ac40e2802e800301bc043800101aa))) (q (ReplayFast.packedGroup 6 0x361a087c5b9003203e48d7800e818300642a384a90886003a02bc03100320c7c06f8075018206fc0b783ef0696107c02b81590106016c22d8b45093a08fc01881bf00320c7c06f8075168a116c041805701820fbc0b7834b083e12740ac805b20160a046e181c3005e151c087449d813603e485a900a883f3bcc2cb43ef818200c48bd8019063e00c406f808308b62d141f7809b01f2107c15c802f0a7613cc257441f806200645a2831f01be020c04d80f900ea116c10a90a7032e003c0e18473235e00ba1f7c057006206fc0ac8019063e037c03a808300b62d1411f83ef1902043a1f7c31f00320afc2a08215214e12b40cb8473001d08fe37986f9021f043c220865d0a2a27bc4f88585185d030602b8031037e056400c8b450c1203046b686f30df2197422040c1806206fc0b78019063e037c03a8b45013a0d2c7798019063e00c40df816f06962d1422d80c1047d0d2e0dc9197007d08fe00c831f0062037c0b8c075001d030604e800d0ff61fe43288b03050246bca42409d8c9a00043294057813a015a05fc1c3050102760188019063e037c03a808308b6128400781bf02de11cc01f82b308ea02741e28b0502e21ff204ec031037e006418f80df00ea020c22d84a1001e05bc239803f056611d41c980c1109e216c3fe405780320c7c01880df00ea020c22d84a1001e0e4c2a88673005d00c618f8019017e0fbc37986fb01f2015c8d4809d08b600c41c984a1001e11d45a082f30172070c100802f080a110c1a5823f094d061627b85fe806300c40c2834b80ae027c04e83ef0df603e405f845b020e0c7c00c87fb093a0acc146820d083e06e4017800f088613141a5449d807e0f5c23b837d06aa08bc11b802f001e110c6864185806202fc1f786fb00ae1bcc04f809d0df20c7c00c8773093a061421587fb0a22497a24ec0bf08b6015c8d483ef0df603e43798019001a11d411f84a708862ad401781c3083e47b40f2445b863e01fc200c17519f508fe92d842909ca143c26a403180ae027c04e80bf063e0064018818508ea129c8d680bf063e08fc67d817507a508fe18f807f017212720c2c00f0372465c01f8477094e14ec970403180ae027c04e831f003200c405c8175030a00fc1e98443001e06e48cb4185807a0614006844303ca107c017418594ba003a018c05723520fbc379845b08561bec07c86f9017e0c7c00c8cfb00b601fc24e844326f606143fd8cd9097221ac204837d0ae200c43f785570ab2286c50b8b971d79015e05f8057010615fc279918c80af0fbc37d80f90df21bcc05f808f063e006402b901502b205ec05c8b41021f11042938441021e100411f8bfb141908fe7cc84611786324433140f980022c0a02bc3ef0de6015c37c80bf011e0c7c00c803b007205440b7815319f6016c03f849d005a13b423084950902109c07c8c63220233647cc81f481f3266407c823f15d217f207cc0f90a29158628a899889db054424e84ed26f61546221854e89db054424e86f309da153e27784a68a4f27bc60289f08a2b12f42b744ed801a2d7225ec5570aaa2802220ca230882289a25cc54516ba129a250c1b90726477a1f7c0bf063e00641f7803b013e05bc6e190730942003485744a1817e0c7c1f7816f19f601fc04f80190076402c14081c309de00ba1f7c0c3017e0c7c00c808300ea01fc05c84a126f60fbc25584750151128600681b91ff22cd401f80a908ee42b21f7d37b08862ad401782b907dd127655a9079005d124629d84a88803285c5118c051411043e5098a1f180a281205fc0bf063e043c17a43fd90a62b5a087c10f000216942da808f06b20e4c40c8a0d144e301450d410f80320c7c05f846f0b4a16bc2da808f07fa043c17d835907261002237c6f31b8510068108819212d0ff615f86f9021e429a1f9c31f1681043e0e3819f0b4a16bc05f85b5011e0c7c5a0810f0df2030a087c1f519b240842aa8589212e043c65491fc87df0fb40f2821487db00f401c82b3042a2c1420243d3956a469401741f59b36283a061c019063e0bd4061821507fa2d041ff8cb520e633ec2da85a50ffa00042fe40c3863e44dc061831f05ee06e41e9803903c9030e18f82f703ea06e417a918d003205ec0b783ed080232d406180df0b4a079401e828f0ffa000432688468187006406181e5007a0a3c27884ed0b2a120400580a887a70c7c17a838f06fa35ec1c88b41003241ec06c8cfb0b2216d43fe81e5000200f4147864d152208f43e743cd8a2a148433d43ab88a634a2182c3171ac90bae37785ad1a39098e160827f05060d3a118c39310b6208a111c5f51e21080e41d883d02ad07e678e86af0392070489181f189d200ba09bc5e70be226d430789b6817702ec2cb40c98632202202cc9ff263628ca000c7f7134e07c40008635019207c41118059000218d411880f9134a1e8c88780e98eb234943f2405983e2088c02c81f9000218d43fd823101f2171c10181370bbe1324131830510820bac01f83ab13364d2438380010cae20942e3938b26a603a21d5c0010c6a443c0b984c900b22ad420584090572096c129825f276e0c548f78a8126f63d7c0ab4305800218d42e38059046203e40fc87fb026e13247d1803e84c7264c118c1f91691088e0f880010c6a088c064c03d0f5a032426687ad000218d4557910f0bb6) (q (ReplayFast.packedGroup 6 0x2d405b804300e1074e17f81ad0d8e19f45f2869919ae0ba427184330fe6074a417c47b1321022601d808890371e8c82189aa901f1c8428d87248bfb045c73841e98d8222443a081e8829b0d541a7814d07a90ab605085fd055a212442b84fb933e269424b899c89b7136c842865b01de13ec47442ad933e266405085fd00ea203c4cc87f9196a1fdc156480f933a25dc406c709127d202621c91b087a30f4441148078a6630da401c35125ae0484017407b80f6003a400c61b1d751f8611b8354876b1e7c1da882a8faf41940418ab5089e15fa218c4530861129622284a48fab1aa435381c915c51f3e4f0860f13d9197e1e0834e8513447c144865e8403080420747cb8626359455a947c8f7f01648f547b58eae15243f145b1a2b20f0420541818dee16c400e818104291df64308ad308111dee4fa86d513f11de612982c28ee71b444af45858b6a00642c2473f950e1e040c78aac8e47276400089ca8e1b1c342e54715905209f4416470b863e2baa37dc6f3162108fe11f86d78bee14ba351c9ab1fa2266a34fc31710ce204234dd12901064f5489346798eb619c635384f3165d03fe2fb8ce2811300f41ea4075811219e41d486710d02212442d885900ea1fe407f869e81131a04044800b001219c442b884910b6216403a838916fa1a6c00d87f90dae31741a886a30eb6200440183d50d4e00ec4038b5e8daf19c41c4808900aa4102351c389200200a401685fe8d3f35c41a5469b81120e245f681c918c919e6044800907122ba402a8ca71f7503fe4d58f9d133902263388075071220743408fbf0112319412a9354811303fc0cc8255011204ac8204089811200bc17a8fbb09e6203435346718cf219c4340c5e7014119e61c4882309ee1934004867519c600bc77e8055227919d60148fbc8ce30e2441184f70c9a3efc12c8c65005e03fc09581991f7501d61c4831d1e360bcc17a80a100fe01d43298255005e19c4339c4f7104519c61c4831d05ea01fc78d80a100ea194c179819904aa216c4248671007208ec3b0800f005e00ec42b84c517f119c60838c5d07aa0d42329c38922b64012326c38910462b2c29787710242466c0e090008c93268c323cb711341190e3078de28c6b278c39589e48c5f32cc4fa46138e7220522ebcc030ad916ee00985388b2b213411188228b231d6c73a427384e608fa2c5c5d109ba20522c2c54b0df212b22c1c2bf0df2321a1d6c0eb0759159e80b856c8ac316cc37a8f0e8aa300a4117912c8a77217c68341818302085a293c12d0c090fbe1f78e9314351456033856e8a230e4c3b28f6889db13cc17c919b0afa17fa0bed00b007635b433d812702f9139625a87950e21073e2b1812d0d5e13cc21292e5005d03662ab8819102a15b4128811909c6223c4418027115a23ec49784e509da01b416d80d9039e1fd2276c003008e4112272c5570ada138c21c842d0e9603640368047008a1fd4386928681b315b42718e2101b221da25ec003008a4a1c47884b98a0a12ea254c6150c1612864d5849d8002267224bcc2b1355014e49980530ef1124e4f983010ad9124642b838910462bf48cd81210d4511be501855513e5116e34d800106d911061aa834f029a3dda20fc3a9069e0fca1b6c36d097a27ba1f9c83f13250fbe4f5843914610db625e8c88869725245018bcd13910cfe39f905885e3072401742ed88ca119c5314287882611c20f4cab70f8a41b412381e9118d0a0631c917a847f208c1c58c6283a71fd477382ed059a21dc1b6888e839f1a04345874a81b33b9c1658e990e95032e2b191708187118485440c1a5d64b3202bc02f0a5e320a018c0570b4a16bc2dc803101820c7c5a080f900b61582060c03107260d2c02b85a50b5e16e418f801901820ae4159802f07e601d406584a1001e03643fe884f078e1022060c031063e2d0485381b9063e006410a80310726015c06583ed03c900c602b85b90b4a16d4018831f0032030402d846f195a056406186f901f211040e78a0d1662286a0e7c65d1b562674305810f97f6282206cc443007e11cc24840c1863e20240188019063e043c0ac80d900ea015c2d785a5039e11840e9828706960c7c15f86f9220e0304853800d2625074e02b85a50b5e00042b041cf821e056402b85af0b4a16d40e780010502074c15f823e85031be411fc4410a2a27bc61789f083a70bc40fe41cf8b4a16bc2da85b9063e073c0e98287057e441a087c0570b4a16bc2da85b9063e00640878461092e124c237823f057e441c0e981cf10a631340fe41cf839e282c62d8a04839f073c5d089fa839f0a0436181ce85032c1c0e7410f8192015c1a5833f021e00f4140434b80620c7c03f817519590cfe18f88090072015c140c5a50b5e16d42dc828103fa0afc11fc23f00020a1e66c8ba103e907f618f8019067e0852087c0570b4a16bc2da85b9063e00640878075007e11bc1e982b303fa0a0637c80f9047d07f601f821521460a1c0fe85470fce13d425441fd83fa4c3427b8722821f015c2dc810f050203e401f82f18062006418f80d905660fb417890a68503015c2d285af0b6a0a0437986f9047d0a0600c831f0696015c2d285af0b6a03046e1823e81830c7c00c8cc5018200ba087c019063e0d2c02b85a50b5e16d4065846f07a6043c11f86f9018108fe220865d0a2a) (ReplayFast.packedGroup 6 0x26d42ae84830cae090c41d934918ad090e4dd89bd0f0226e439589bf0daa49943e184e509be03dc55687c50a6a29cc1214935964e4d240008de9136903562f889bb136224d4593883b01aa26f249ac979136200044da89bb0d0a3124559492b8f4617dc63190f901fd1436286892a926714cc46787c9205224ae138889a925310fc65c85368067155c2e685cb097a03bc01984ba92470afc2a586f90fda24863aa87650eda2d8248ed3f91785245e7d48613111e4f24484cf6b1055241e7b39243151923e63a0836b035e3bdc53a48f5876631aa476c79111d30ec441541659f2a059246bc61b1f2a197206cc0d91ea123363f787f314f91cfe78e87d48d83166c68e44858f0219ba0f4c4850ad9009601281e88d3b0b545e744e58d821cfa07ec6d50d3903de34284e4811b0004046400f81ee003a045c0fd001d01ce039800e80ef01dc007405580aa003a020c041001d002e005808a8217002c08541078016041a052c00b0149002600481069197155c71148c79436289c3058a0c915b016c7a84481801a1202451cecf0c3e266a404c40f10121022450c789279922461d4840890f72fd443d488d888e3f5a43dc75b13512006578861912ce2002439cff900f20bd2436c55515dd219e2d78d1c8503167c14048578da225ba329c60f1a8d01f60958c650bce01f412a8652905f1fcc2b7480b89ee1024203812704be00ba404c28322fd03c638a80f08fb3020c18a9171226a31923e7cea31a463f4c38f47af832e07823d6d1511b711bde1e184088ceb23cc47d88cd113621dc01382430c2215946b4414581060512338cde5145116f637b83211f1a219415f85ad030200f462944a9933e12a44cd4591881e101c0a38fc0894731943b88fe6851b0a340f1449198ea275a185c30b12ad0c8e3a28f32863b1eb43d7803e855b03cc1ab416d943e28843958a2281372dbc4cc40758136215c5b580751331026e03a809b055a266204dd3490b7a19d461a40758cea19c403a816d01363fa413b82ffa6922f6204dc7f701361bd43fc84a282db026c03a88570fb101d63fb868101361bd403a89c513be05b44a282ff13c21f3c5e642ff81361bdc37a80750ce20bfa0b6c09b0dea01d437b867102da0bfe7f48b27063905b6055809b0dea1a0403a89df13da19c44f189c50dee258433a86bf0f7627843e7816d092225f43fc81ad13ba15b471d8e0708760bfc29b90c885ff0bfc48989171516223414e93b282db27146f189ae80eb1a0419180750b2228740b687f9164e280457a8a108b23312c2de43238d02026c37b86710b2226743fc8d711fd20c9c30f83228fb30c5c1c987d9104519d634086751c711f6e4cd86758aba26722dec671134116463fc867113421644156809b0dee26544bb895b0b7335cc4c9459181361a0437a836d270a026c37a899701361bd4338941f0d022022193c9911466270c4ec8d7312e90c8e50289b3130227246b98964863b278c4be89af12c235cc4e242ad90ae454a131c03b00721ee20b6c9cb075e26d2054c96d12c248644b2409b8fee05b404d876d18ca2a54338875516c202a415f82ad064d02a6338809b0eaa1db45b08a950ff231940b687db15fa04ac09381210ac61ca442b80a905ea3fbc18b880b058200f4805887a81533b7c6b8836d0fea4d241318c5d06a20d541d483f1078208ec4088009015216f42dc886d105d09761e3840a8463270c164899082db026c57e812b0eda319433885630ed61ca4118816d0cea0c7417a859110f6003400d880b08ba3c520b6c85704621fac04d876d18ca2a543fc86710eaa2d843fb8afd0256049c09085630ed61ca412e816d0fee0c8c3dc82910516102c20f8873135509761b68d7110ae09749fa423181361db46328a950ce21ca4118886710f50c8e3fb8323081e02247958327912226aa191c7f90fee35c484e832706460224795889187e621ca193d09d05fa0c9c59c840b0752480243dc999134231444cb486781361db46328a950ff20db4338875516c22bf409581210ac61ca442b854104ba05b433a831d05ea003400d880b090212aa0b6c7f906da1fdc6b8886706a20ea40b688738fee1fe46b8886da45620ca433d0bd269e4d0a12eccb50b2242f2118c7f906da10ac2b689988137215c411809b005a17d42f585f909de1f8c12e909d0fee08c403a83f30efe1fe42f585f51ae220ca12ec8570ff20db4338825d1a3617864d09349186916f666185bc84bb04b45f082ad0739026e3fc87f710ae208c0968671005e3c44569915704ba0fcc9a487e50efe026c2f885e106da42744198c35182a284a04dc8570fca1dfc3fb83f30ff2026c6b888332139026e2f3809a8ce31d9437488570ce10cd6282822111b2241c01b86250669216e0bd8869081d2166375933490930adc1e2840c900713dc2b1880289db318c1ca90f087a31a243fa81910d71034673b80d109d906160c2882287370e6c1e848419302362c30a8001132120fe03f8e5a86870d0c4e2483d8d4e112c01747d987262bf43ec900905e91a86411852f0d42466a41dc223109a1b5a0fcc64d0eb62b2c55d812d03f11b5e36b882280f301e400748378ee2199a038c63d00e11b963728f8485e30bc4179431d863a45e241ac7531bad0b0e204840f05060b0a2c8c31b05e902d627484f30b2101c631f803e8087)))) (q (q (ReplayFast.packedGroup 6 0x2a540de8170818f41944cc83151505030e3e8906513320c5429b89a91682016c06189a516ae031a061c3150a6e26a45a0805b0fa241944cc80c3018f3d444ce40c398521f4418a853713520bcc0cf8b41018e00044d580f92472268458580c31ca903e63ff80f88a6f05bc0ac8443133e1f448328999062a02ac3ff865d095214dc4d28a83133a03e44464a83a1263d42446cb7f13460c545fd89a11ff2223229bc65d0cc613fc29284830ffe1eec06c899d000203d44d5861b102a206483082510a6e2444489889b151609a408c803f0aea11dc84d47d187264bb2221ca8310d2269462289a9062a110c4ce85df156a443c5fd8c491341110e5eb8a8310d231143e889ab0c3e266c6df8c4513522f2c18a82f305ea07240e0817124d2110c23a84e908512f5e5418869134a1f44581caf11355223617a888d02e12a0e62289a90fa226ac18a817b150618245e58bd708110e3e832838f224d2a0e2da817b00620c5433d8a830a8a2ad455747d18b6a31144d4817b00620c5400088550fa231348808545156a41945814c4d90aa0c540bd8071078a2d3a3e8c85502f61f44541425f881e097c1614b0396060b0a624c1c905e52c462a591c11622311e31c863b007d31160bd8031062a21842768ab0985300c44ad47d78b5e1f5a613ce4b038a319254cc3cb069e0d440798c150ec22a6438f4c258d7e1a9c5244c15846e08bc04580f3098a00ba609c0390299301e274871e97f31be48034bed8e7a287a1d5c59b07552f8637c854b189a160c52d82bf0f5200fc2b1825c97a70afc5e94bdd8dda29125e9c31f220d2f3e2cd8bc697930e0c4018822978f1bcc68e4ba9801e00ba5ccc4e922ad2d9e5b3920e87fb214c1c98b3f07f92e1627b8c0710552df63768b0c96d717bc3e54b61a102070c8934b4f9796102241bc069169d117685c9239106e1d6c3538ddf08ba31949474b5b95a614ea5aac25718c52d367f882a48a173a940eb8b070a1611c25a5cf8b0cb92d2618a885a96770c4c58f4b39857200ba424c6a70d5211540e291248ed31da489347d390b6158c67f47d1909201c23d5c67d1409149e3d580710f52149c01f457790a2211c87a8a1b14a9149e35786a910a205cc27980010fa61f4412e867b0aee149a59ac6ed200d2cbe28c8b630d5d2c6e2998cd4883311549074417882e106258bc8611b652c4615b886902f6216c2068563231d2c0e01680290c092bd67b2857295d738842b692b11e4d2ba63688974879345042f483c895c73c445c982f894bb0b6c41748338a56183432d454f8b36468c2bf8d2900363ecc01784750a9d204689592d48f9b18447d2450388e2140c28485ca8f0b155c61a46838d06328207ec52b0f0a03f23dccacb0cf239dc0e786f316bd06ae0d58cca8f6f3c9c2b646559106224c45c887d082a3d9205bc117023202da2d9c00d01a5158639c8a5c8a3b098477741858736061228dc54508a212ba27acfc5007a2d8a22ed0b90eb6377c3538b6308a2111c01e8fc501a50c9e2158e7684a7020c17b417d9fea1eda0bbc6af089a3eca0a7c1730b61034e39087250a361342066c6f510c6152c06980cd005a13d45f040cd81a603342d986f510c605f4894854b00ea1fdc3fc80a10a4e1814014817717c219ec0a787530f9a462c1e687b8829f00a45f0845d1e32053c0068d51007a34040448cb0829f182432a803919d6462c193877f04a5034e86688630a9616cc37a881102fa3c54069867b0a3a182406687f70ff2028484e8655007205540a7918b0efe1ee41298ae30eae3caa129c3f3106503360be85b30dea218c408854b04a615fc0668f1484a7218c37a87f902fa16cc408854b0fee11142278ae90ac2034c2ee91270cf6094c3e6c03d00721952129d18b079a134482e87b90f9a094c3924ae99e1a00f428f918a82fb152c43186f50b66006c3fc817c95c7152c4318b3b19621fb256fc78113c92af64d28bf313452aee2198698956701e496a4ab187262abe40482f2954b233444d8f6b1c692a8e71b8c9485ef0bdc0e48ed705e91c8e30586150e452a6e25d85ca873331941cc8c6503920be463281c90bf614bc2be86ae9527182c6e48c048e831d0453a476f805a1dbc84a4a918f1a3a8253ec291263929de6b0881494e7218c2d4881094e31b1c4ad42078dea152c2d987ed1022081c0be45898aba1884049858894df11dc256414586320512536c3b319a5129623a84a484f71ae413d86b494cf0ecc6c84a63a48637ec531861b11362444a104a6398de406c330404d8c162064128855d0b1231b432e87f50b9a04c4026888f066e467252dc869057e296a52ec73b17562b1c7748ba494b7152c87d45078a0e449a52cc03f14ab150c2c74a4b98d212ea2c7c8530b1d28763f28cff0f71286e15e91268a9b13bc2a6453d956a0fac29e4a1797963c6a508c749120d2806314904e93e30af401749df80e2211a12ec17304b9272e8e0922100e126fe32d865d09c22e2a19dc78b0f7a0cec5a8404980923a724c6cb170f3a3de24afc4390db61fbc34c8b79035a06bc0d386b3110e223c2708575091e01a400a41699f2a05a249ac79d159d233631283b310591c2e33e87f518260b6616c88168ddf05ec434870a827b04f441644e58dde2c42065c0cb1b71090e0d388cd1dcd03563fb89bb01aa1fec4d989350002) (q (ReplayFast.packedGroup 6 0x10f404a88f281772a1458b8b6f0bce13ea03bcdb3150a2c5c2ce881d00ee31942fc85e7103e02ec084929d27623a344d789b7026e2f6a05dc22f24a2154406984cb02f901de6d9859d103a2a1458b80df070631942fc85e7045a08bc05d807722560d3c1fc83f501b902ee2ce844508ea083c7bd8ca50d3e02ec25340df8b3a037c5428b170bce26f44da89c3185626da084c31f0bce2a1458b8db322d617ec63285f9045a207c15c81090afa01dc1078155007e194491d92f120f2445405c859682ab027c49b81550e4e165a107c4791915042615c831f1ef61de40848811089a10943928ddf0dfa066c10740df8bce2c5c41a831f0032206c3b085f9045a329441f8f7b01be1114895483f80ee11d47e34835950a2c5c746481b810210023fcc6eb10cd16ce2fc8c650bce455c8a7845e845b17e463285e7045a16ca3fbc3071ba11f5637c8547095d100618f84008f6b07940cd8f44828b006418c883f02891e9e506810f14091dc62a084ac8297050c0a580e08ceb1e046a1866f19e61f1433a8ef484b7084c12d82148ecf16dc4ef474f95223be20a7d2370a8615240a7803e8e4f109c39342838506314a393c4792769027601e803901391c8e2748d528447088c67146f596ca11543e546e982aa436215ad01f05691b4e44b892d0e9d1b1639589ce8d3f3ce432846818de617ec340469b8de60eac340c52f184d19a687392d48683039c1a045bda3da505a2d6c08324d516a60418f5886af11541ab456b810a19a401744e5838e1bcc72543c99bbe1aba14bc89b052d0e9e3758e4a86db213c5b6882282bb05747ec4095812a226a1b1c7891fe21f121abc7670d5506e60dc8b3a86431e348c1431ba1de4b5218bc73b0e72223a182ca251416479c305800114310bae6ba89a6855b070477042899f52223a12ac85f167e2b5a105c84f07862f22103c56b10f906069e587208247201c4a440f38bf2319456987711045031e016908a818b273439189c881430ea479a408d98720d5a03ac08d135201d44d287f713561fe4340899b206a2672046c7f9011a12a4105899d0fb6048c046899f0ff2031406389a514ee1fdc4d5899b014231046a940a1840e028406389a5018a29dc0c0899304aa08d401f8237045e03cc40c835906a20a244ca836f12ee02147dd42558e4a1c9c673881b055a45320c0c08d018a028406389a514ee1fe42548ae1132a09542de8f8d06420afc3d385ad030109563fb89ab1d1a0c145ef8d5284171fdc4d5808d133e1fe44cd8c410416031405080c7134a29dc3fb89ab011a1fe425487210e3e131c26782eb005e383c12a8257045e264c18b82f91d1a16f46a6431793263ecc61942eb8bd20282105c0c50142031c4d2933b14ed081e05080c7134a031453b82070bd2082a103c0c7134a031453b87a521ca02344ce87f90fb612a4091c4b10b95031606389a501420bac4cb87f913361fdc4d5831b018a17a409140c58142031c4d280c513464be4226887b106a1ba43fb808d07924504746890d18fe09849958992818b02344cf87f913361fdc5d989aa811b031c4d280a1011a1da404680c7134a02848b48a76811b031c4d2886301421fe41b1808d09ca152c062820714ee1f8c3d283a6811b0d8c18b80a10ff2266c3fb89ab132e0db435386a910921154226890d12b61b4c84487f9011a034a1b6c99706c6031c4d28863014229dc2f9836d0f6a03a4017436d93421b143fc899b08d251ca1b1c0c7134a02843fc899b0fee26ac37a85dd132e26743ed9050862f031c4d280a10fee26ac3fc899b062e1bd42ee89970637414c4ce4317818e269405085a90be6048c53b8ce71342218c34d87f9133629cc34f831b040e17bc5388997005e11a4a3980e882471ba4066c7750fa9031e3fb89ab0ff2266c579899f018e02344ce40c78fee26ac3fc9035133502863fb89ab0ff2266c050899d018e40d44d240c78ff21fdc4d580a11336267430f899906da048c4bb8363134238ec600882d0e2a0c5c06340c5818a4d3c0664363814226643fc899b0fee26ac4ce861f1756268c75792f8824722344cb87f90fee26ac050899b133a187c091899515c2264c1b189a110b2326495d80cd127e1ac65e6899e86c7048c4ca87f90fee26ac0508999133a0db44cd83179c76187c7e88bab0e2a2334442890f1d0e19f430f86b108da40c454d4123911a265c3fc87f7135602844cd899d0c3e26641b683170246268433e83628247219437a83170fee26ac42c9331156a00bc416920b02462242446c7f913361fdc4d580a1133a187c8b0408d8bba02323ffc37d0cbd1b7e36f8d5d12d506160008393109e06123e8c5a516211de60b7809f01b91bde83781cc8a6f05c489580dc823f214c000831506fa2b6c1e18537023e05bc083800902e20bd22fec27f0ef114de1be86f6888727e484189ee858b244c5a540f98e2a31bc70e40f5801a448a063ca011659030e01883d90886267c06185af0b4a26643e8899b0952031c4ce8001135603c44d480f90589030e614844300620c541ec87d120ca030c063899d0a6e2d5c3ff899f000226ac07a8999015626a440a88191bf61ca417a805b0aea10ac27186a704a21eec24189a1245a298c7ca85fc8a6f000418a87ff134a03e44358aae81f30c545a082f300fe067c91c89a127962eec4d187611502) (ReplayFast.packedGroup 6 0xb34413869910f2104c584476f99de1bb43b74b698cba4b1c5b2d06110292d5e2cd8e5c96a316bc72e4b3f88ee00fa1efcd931696005c1ef81f296770d3c1178c648b1f1e8c3aa858e96730b3443e479b8f3620a202bc6f300ad2c8e35b86bb0d0e11c24afc6c30cfa2ae40d68439164600541848ec3170e257a591c6c30cfa2ae40d381af16f210e424784e1172106ae21c867d0d862edc0d781a703552c46447872f1c290a969cc82a481e7213c079492784f22cb2472ce710cc51e2e38f8e650fcd0de638a829e822f1e2c5a8402384a22394488892706f2008c08c811716221d2a58bc37d05f20bd418981cc962315d421c8b4a960f1cec79b42558726095229dc3930a7516ce2fd85b295e73bac4834ac38606260e4c1806b105d2abe37986a6954751fc2b84a9f89c22fba432c6f310c92a06016912681a74cf40694a7b857e2df2539c54b0dd61f8a538c6d123721a144c68ac7175605045964a5994261c7a50ac8150e521c7c390881906b20d44509c235045e305401f84c122262ea23bec86115a61df42038179167123be43485430a9200fc55a823d078a0adc9d542a9857e0c4c203424b84960aa2460c747151522ee05b881890f70d9c40c487592ce3aea3e0ceb71dd61c367a985cf8cfa263448345b9806205162d781448b4f1d945d384f322ad15ee08c8f5a849f1f1c3e2824f09c22a2a264c68910f9126e50980011465122e577891d15190e8ea3189fc853f235c6fd8b2c82cb0ee459688ef1c9e23040b240f991ae03e2049c091012616bc2d3859b03df12a44cf89a303de02564d280010fb6266c4d183a3127e02544278bcd132902564d28075134e00044ce8c2f180a120c4d18569053e1fd424589a107ee2eec07e818b152e104c04a448b89460e649a4429f8d0a268a0f7c0010fb60a7c4d4884b03de1fd433f911713410a7e4cf899b0002267425487db015f172c25980ae812700044ce8091134601d44d389970126195c2d58599127e266c3ed815b0f760a7c2c486850f2e38f436784690d721fd40c885bb10fd0a7e04985991336265c04889a300ea269c3678bf0830f1fd4168818682b7024c2cc80910935024e03a80931815037e0ad80de83df467c4259153269102be40a870d0099024604885ab0b5e024e2ce8298812301d40488c0b012207bc4ad859b0002266c4cf893f133a024c5428f9b1329024e4cd89a914e220544d087290df5024603a89a70b4e265c36785cf0b32266c2d3899708d224fc0f78091132a00043ed899d1822024c1e88ac50b722684a048075134e26548b985a7132e07bc4ad8b21134a071c14f8efb0d5e10ac2bd848909164d6c05783590f82205a14fc7291e3a205c0428f168123265c00087db133624fc4ce93890b122b146088609012221542648a85135211a403a89a70d9e256c1e8829f0dea26842dcc67d160e09ec43f429f80ea269c367846907a2215449f8001133a25dc0af8c0113260f0c50a8847134a1dfc7b18b2326021fc443a887d10ee0ba403288b7111e13ec2c541ef80ea269c2dc89a103de1e8c3a987211842265c37387fb133611a414f893f0b86004c428848d0cea1494304857723650a7e3fd899b0b7226840f787531842265c000899d0b56303c4cf41ef8b72268443d8001133a16e44d089a503de265c03a89a70dc6079c14f85ab0b3224fc4cd870508d21a9c2158880853f00044ce85b9134226940f787fb053312a433a41ef80ea269c37181e70b5e114c2d3859b127e358c4cf899b095216246028c2f2542024443d86af033e2b142368b3703da07bc14c829f015e22ea2dcca59150a26542dc85af0b4e166c49f8807933e12a45e645b98b72269452c8a85132a00044ce89970be2267c607899b100e167449f4a598b7226945fd89a88b731fec000899d133629642d38a7116de467c42587ad132a16e44bb4a71933e26a4531c8150e8e19f40264a5980021f6c52c893f0b5612a49fa4a59932e266c3dd8075134e1b74000899d0156170c32b85890cea187433e846904f616ea33ac0010fb64fd207bcd4301ee12dc33a4a1998de196c40a88191cce13848a4493b8fde411a2c7cba717323cba1f5c8b509f50b1e49d82c68007000c56143e1902a20647d4825109c63f82099c3e102660f9a1e3c3c5078e00fc1f585630b1d28561e189df0f5200fc0b989b5a24e17bc15e85b092d7152c2d3922100e2449c33d82bd02e6296249bc4b30b95224618f8d028beb47942fa88911ed117d644891e50efe20941c98ad30706442427785f503ee498433882bf253110d63f792250ada15bc20b84350d1229fa479c2bf28b922468f288250eca2bf45b492090bda17dc338879313ee04e450a488d8d86407c7bf8ab690c72a8c431857e90cb0714725486389e6180c0908a9e90932334766889a907f2624034894e906b187c33e855f245a39ac81e85cb08da292a191c2a1064518e639090df0fd10a3601f85430c7248ba0f1c00b225507860f081e3051a0a3c6b547279b8e01b2388c4bb1ec91a7e7438d9f219119664be8069128919462158b9289f7011408880ee884b19740b180d884370da46e741878fea1c4438982cf096e12cc10d8a7a8117022c1a8417d919a1c5453041559b7a14d209bc4250d4d048e32c83e68213048c4ee40df91360c5a06ec3c7030d02568a28cf51806))) (q (q (ReplayFast.packedGroup 6 0x27cc4f78cbf07de27d209dc13b143e280c361867d10322f0c3fa835f06e60dc4219843b111e2b2445989050976014209dc4251b5a183454e88190ada0dcc1b8843b01b2406c61b40ef80ea00044ce87bb144a290c182842513f501462e585d102760142048c7a3007604741e380ef26e200040488b9081df01d43fd83c7023a00ec05680d30f460604077932d00022674383914b0a320cc483b804104ca289c5188a0d118e4ae432e867d0aba172c2e6869902c2136a132c3d9102a20645ba9257130226145ff83e881df00044ce80d30076047405687fb0ad20f1c3d188250f7609941a689a916ea03ba1a6c07507c22892132c1810002267401d811d015a1fec1e387a304ca00642d7871f0df20d3427387d4869b134488a877084cb0d345ba8981130a303c4be418180022674069803b023a02b43fd83c70f46060413285b90b5a0d6440c834da56a0d32132c001133a1e8c01d811d01a602b41e387fb0f76060421e82d50ad22094077c0ef144e231ca2c40ef8e0e11cc50f8a0312961b0c33e855d10322b8440a837306e226dc3a3888f1592162483b88b3120a24c402080ef04ca12ec2e8447388e628143d589490d860c3c0b18bcd10324ea4308860d06e60dc4449888f0cc622ac44d901b008609ee243827a88e7182c5e68a63129910f603a8a25141611cc03a8a250b72303c4f4418180ea00044ce8569030228945218a2f14160c144b884d91ece3c7c703843d08da30ba21ec89311ee15747d88b77087a395226cc55d1c8a1732132c46d04ca4c020c0d14b000226740c08a271462283446389730cba19f42ae8c2f15923014842865b061a05842e585cd08da012c26c8fae830301d41ec8001133a20641ac81810a4641dc7d993768a470f646f58c150a4506060c08ba88a472f344aa8ae1128114661ec938d138228c44b98d73131d11ce03a83e192a60c145e643c78e52047495e434d944e30bc50640ad815a04763d18755174e04746038ad2823b04742c787a3025a4b6208ec75510961e8c4118c071e2102b64ca83e1069a0cc406987a30f761fec1e1811d015a1824239898f130e205463783c7103111ce6b58001133a11cc2ae8a15141911ce2398a31140a2054637921f0b9613745bb8ac52036196a239c67d1352266c1f7c81507d31d1c02643e18076267a08ec7a309d60f0c6b580d315b62c5c52c811d19cd0d361a68992878f1d1c8a4434d8ff600043ed803b0ff626a425487a3000226742e6893b10320cdc3fa426584f61e8201dc103132a09944d487a300761d9c960426590a224aa01dc851020600ec923892b04c9029e03a9175134d00ee3d1810310a218f472684eb1fd2150c01d87fb01a6449c1e3812b024e0484096867b0fc2029c38f85230e520d345a18473170d0d3603a812d025617041f0926b06990f867fb8e10814f150c31e8851020639347f487a309d6449c1e38121025a0d543f0812b0ff600f401d80d3000226743dd84cb0e364b543f18639014e1be4055899901b20fba1e3c7a300021c8c302410390a2040c1e3916912d50f1e42883e10f4643d41e385430786034c3fd882508b613d42f083e90a7a0e4467344f580ea269a1f4d14b133215bc02d85e113420fa417a819f1702485224fcc351341040e03a83c707c243d42a187a310a20f0c06982770e061f8c3f58ce707e2239c1758102878f01d41f090f50a86214442187fb17c20afc52a8ce70eb205e433d83c7224e23cc2e043e190a21e8c4ef80ad21ba0adc20585630cca4882069c7a300021d4c605871f01a621441f08b35093e02b44ef85190c7e48845b188ef1271127e3d180d310a20f842e187530e3e29cc45488430aee4a3a1f0c0d310a21e8c3a9871f181600048d9854316c60f849a0803f079622a21f0c0d310a21e8c3a98c0b2366150c38f80010a9213443fd8a73108e277c304866b04522e4c412845b27e9034e27a85c3181608d43d187530e3e034c1e5803f0a1e20e48d940d389ea302c3d1875320ee1c7c50980d31cfa1abc376849f06a213a47fd40d389ea170c1f0858f18161e8c3a990770e3e284c3fd8001133a4dc427380d306a201cc1ac92d5011e20645f78a268b87302c3d1875320ee1c7c50980010786214c59a8adb015a127c59743e189ea163c3fd87a30ea61c7c258868f0002267441287070f76170c22d85cb118e362406283e10ad9170e03a8c0b0f461d4c27a90770e3e284c2c787fb000230842af85c310722e441a8886309ce3fea27ac7a30ea61c7c0008c0b09ea1bac3fd899d132e267c607899a89eb1d4c35484f51cf930560628deb15c23632605c753264d300e76f871312da28ac79d898894b329643904bf180e64b525f7cc0514191d9e428876697bf0c3c4ab4bd78ada15bc0338f26975301d42d68be88c6b18d44f3420384060c720aec16102b908762f9873e8333066410e4201840220225cccda904410d161a286bc8687196c32e85330685136e20a84da97271c7c52f84c51a5200ba5c8cd2b09ee301a5c3c0a725a92df618e8f768dcb25944ee86e514112de6766817c96db067c73b47879fea05323a7c787230504ce15186c91e420f9c09981611ace1d3a2d3cc0d0b4e1bb41ac8cce847314cc11c49bf8cb6161c27e89be8abf1d4c3908c210e3e39948d940978abe025a209c6c30cfa0c0c8a3888d035e) (ReplayFast.packedGroup 6 0xb84175807505fa002c03985450efa16d400c817b01c62d140408dbf0de6171410981bb26f5020617580190b6a0bf403a817b133613d40398545168a023c0718461092a096c01780811f3226620a9c2eb00ea0bf427a82e1001601cc2a2877d0a7e00642da8b4502f6054c01f809f03be12040f241df85d6006403a85b5168a13d4039853f05fa05ec170800b0a8a1df40a9803f013e038c02d81e51b7e10c476a89990c5a2ed20a9c0190072077c80a8dbf094244aa039c15f05c2002c175801900ea16d45a2817b05fa11c44d5807302a600e415981df202a103489588612886128623a85c482a700642da8b4502f612840a98c47202912862da801902f6038c33d812b10c207946df843120e911c60af8075101601c488040738b6a00640bd80e304020ae463194430de6146c2568213095e00bc0dd842300e5080610a840d0de62184a21400b8b6a0bf4175801900ea05ec0718b4502a211c400582eb00ea0bf42a2853f007e43d415989ab160a085410686f30a3a510c4308200801716d400c84ad094e04ac2be86f300162d72238c2eb003216d417e807502f62d140a8901508ea11dc2c9912b007e2c1487a82b3232e26ac10a81bb092a510c430867a85c3057c175807510364aa42c286e917a504d633e815f133616941758019090625dc17e91fb1c42128409a86630a4a13fc2988a4300d60b8499180270d321ef4481843308e22c22521c56f0aea155c215849d094e2c044d5413582be0bf40ac813501c6016c2b785590aae12744d58dfb10422c2a250c65d02b2038c02d856f0aae2bc4250476b90be0afc7f2876b15fa2b4c4484a3d8a4a432424e8fb513551b3663682511125176e36686c908e50c1e16a83070bb51a06340930c946f1bcc4334a2f8de6024c68e4a259bd226ca50ac8770e61284e7a88d9c94173fa44c949fb81ca0d524f8c3b1114927a66508b9693ab214442349a78bc600ba4cec5ef22b125ce4348a7a85170adc14587e892e3041c02a468b8bbe178c4f8886919fe1fb493a90d68a1f1a2c287496f8a96305a346c6ed10d20afc0b98b0d0b61143e3468a7e8833308437682bf08321a9a269d1a3089a468c27985c7233604840e08576826f0bd417c81c7065d01be4128953084a4fb4376806f01f61a9c279808680df1bb42e085ed0bd604dc26991b5005e143c15d806e92d73cac35486af02021f642ec86f308464a4401f4953904617ac8ab434d915e0d3249dc2191ea924e613a8b9892631134353490d89ae24346d8492b871224a617a82f31ebe22a2491c59b08a6299469483990a9e00b42e3490d8432455c1a747318e621cbc44748f98c1e2862463c107001205c2454c35518ba066244eca6d15f22982438c0390332197a437c85f057e4a1450e46c794c2238433f8aa71712001420d8ba50d7a1b1c43f486b8c8a190401f486390be210e41185eb15a520e604c88928e2f1c5c25b85ca8e2f1fd447882cf01cd1b164e986c513a11b9e38b8a0886a70d4c4b786e713cd1c5e503872d14191746503872b14090cf63f987f10e2e0cf42e8482188e223fc481887903b622123cac6851f1e46da330c6850f2a2b3a112c5f3044912362ab904689131a9c35786f3121905762998ef90f8e0a6c24484670cc2184444f888b0cc605740b18e9b28d1122629993991df212342448e9b1d3e198a330c5330cc238140ae481b82be1bbc175480b85d621541e282b30fd51ff65e493488fd70bf479e815e815f1574057469f94a213d231cc7c509c21f1a09ec629027a31c2155c60b0d3d00965a682aa80430084012450b8d8e142a0fdc63903f501463f9805081e3185407847dba0ee2962365cb610b7119ce42786728c0700a436545c78b8e180a302c5c70c0917fe2e385fe8217171c08540098b8e0022083c5c7020d13562e384d489a3171c268464b8b8e192a3ecd2e313391f4e9bf899c8bcb17944ce45e98bd226722f6c5ed133917662ec899c81f703ec4ce4101820226722f3c5e71339130e261899c8bd717ac4ce46458c8a267231bc637133918ce319899c8c6318c44ce45e38bc626722efc5df133917762ee899c899b13344ce46418c822672267c4cf1339131e263899c8f4713bc5c2450b800a142a293ced10a4d1e86053889c8ef73d9ca3b421b86ce086a3b8c8690fa50c0e18188f8810f1bb404344df89be24a232fc65f182513b643084ec81831bcc0604767805a20823afc5af10351c8e4298be084bb215412e44a58b361292339c3930ce51c162b1880a8e07218449146ff909e1f6237ec6f325d50f4e18983d28b430ec42d0466b805a4092333c75f0ccd18fe3bd82648c7345941f445e1949e09922edcd7508e517162238ed48b872a544ce45c18bb626722dfd10f1339163e36486b68aef44ac5f8407580ea295a175c07505d5067603a819c8a7b01d49bb452380ea309228cc0751be507ae03a81ea89cf01d45f444db80ea372a197c075065d11ce03a8970887b01d44ea442580ea21c21f7c0750b7d0fa603a8a36865b01d419643e180ea28f21e3c07510d50d7e03a886e869b01d4505430580ea1712132c07513f5060603a8952827701d43fe411d80ea1c12077c0750df9034e03a8a2e815b01d437f409180ea1c0a01dc0751491000638380d30076047405687fb012203bc412845b000226743dd89a90276)) (q (ReplayFast.packedGroup 6 0x1d44cf853317b6267c1ec84a903a203063fd89aa804b002c4cb84f50dc225dc17581e700ea0f644d48025133e14cc6008cd11ec62f6c0a081d1077623ac40a87431515009627a89a90752057c03a82eb05fa05ec01292ed081241e442a89ab177e20a44d1877f0b7e123404dd127133100960a084f502be01d40bd89a9075225dc1ec82fd18023d8c4c9802513560eec42a88eb19a2102454584d722b100964d489771ec630040a082eb03ce01d41ec809b1fe200941dc88d311b5026e41389a912ee30040a084f502be01d40bd83a90016265c37083d905fa1f1c2948b2d04f2026c5e58404813713d403a800b132e1b8417582b90b1e1aec3f7912703d2266202bc4f502be01d40fe805705d6026c43081588137026c0608dbe83fb13d404d89a5018226ac005899713421b6c4bb82eb03ce01d44cf81df03fa26a4416873d1ece3bb4668861b1266223a0fec4f50016265c04d89a512ee267c29980c11356268436d830902be0bac0f380751a262c4c4d1882d0952186c03b89990872123c41580150f222c520efc5330db60f645ed81d18c36186441387c727323fc463d8024818313d404d89a500ae002c4cb89a10db625dc03a82fd093a03044d4884f189626646dc836d13461c1454b8bbb0f660ea41e18437085e0b7c0d382d70682264a0acd45d0572318a060c5530137015c27a89a102be25dc175807505fa0afc04d89ab0002214c06e89a31122101c1e183c5132600fc3d480c113520d945c640c1893a216c57e8b6f24c213bc2ff40b98c1e03e204dc9a109ea002c4cb815f05fa015c03a82eb057e216c4cf897701720564727865d0cc6186c29280c1167a026c4d440c180ea13d40af817505d60afc1d483f901822bf46189260818326a45fe882a8173268427a815f05fa015c03a82eb057e216c4cf8977080a103c1d4885f13522be446b809b9dda01ce668890680af268403a835900ae2694039899f1db64b9a039c07525da0e0c4c9800b132e01d403989ab093a2dbc625899880e713d4005899712ee01d46fd8f53076a226c443895f0135015e02b800b0f7603ba02bc359134201cc4d280570016265c4bb84f500ea2b4c2fc81ab133101ce27a815f00ea0bac976876b09de2b4a02bcc8d1351002e05c84f500e626940af800b133e015c4d580750f1207444d08c1f275a057c175801900ea0bf42d2814b018204a4200414b813e05bc8e5814b0c8a055a0e8c99f090613d4347867d1b7e2b4c1c19349026a17e44cc41bb89522bc209ac7890d921ad43fa8af10ab215542ad85090c36208205cc4f500e626940af800b00ae26ac175801900ea06ec0b7817503a2169436487890182268433e80b9026a10ac35a84610de2129a09ac07300ae13d40af81d1134a01d40dd816f02ea26ac3c480c11b7e077c4d040b980e6015c27a815f05d60744005899f134a01d40dd816f02ea26ac3c480c113421b242d28581003211dc0fe84a70a26165c05c8f7b026907f6039805709ea057c0e889a500ea06ec0b7817513561e240608dbf134210ac0efc1df00ee0fdc8a241df80ea13d40af81bb02ea002c4cf80571356074403989a502de1e2406089a10d92160409ac13513310306364815f0b4a0bac00c807505fa1bcc0608ed52132118401f82b3165608520e8c4f502be002c2548073134a015c58141bb89ea01cc4d2815f0016015c4d58789275a01cc02b81d11b7e06ec27a815f05d6006403a82fd0b4a06fc07181e318ca41e41d481de83c741d40f141df89ea01cc4d280571356057c03a80771a26268a0e8c1bb09ea057c175801900ea0bf437980c107da07442d281bf2132436a0e8c2eb0de613d40af800b133e00644cd84a910ce18b451e8bbd0b0d06ee0dd805709ea057c005899f00e626946df84970bd906ee27a815f00ea0bac03989a500ae26ac00c82fd0de60fb40fe86c90f120a543e385250376266c2d281bf095a027c59f41bb89ea057c005899f00ea0bac3af899900e626944bb805713561e2460f8beb0bda26a2092c4cd0e3d01ce27a815f05d601cc4bb82fd00ea04940cbc7652585049637e80810df22f4c00c82bf042e065c59a87e710be151c4d4802f16b205d420283811cd101ce03a82eb09ea057c17e86f917a6006415f8217032e25dc89f8caf00e502065e986f9057e0a3c0fe407380e62f4c00c82bf0df2085c0cb8b5913520d3c734407397a6006415f86f9042e065c5ac8b3c80af13d40af82eb003201d417e8057057e1be45e9885301ba2d1c10b90a309e22c140cb9007024a1d940e8405789ea057c24e8057135201d40398175134a0bac241897717f6268437e8a2f005e266426b855717f63d8c668856d004e000c47d8c01087e15bc002865480af01d427a815f00e605644d2800b133e0bac241897700ae268401d808113322a144d183f7093a267c27a80f7977645140d381af19ea03da040c49d09ea2cc409a405782ea1bf402b4073893a01cc02d808102a73d444cc40818016127417580750b5e06fc04787fb133612a460440738016267c17582fd19f632b42d2808f180a266a005c2eb003213d403a82fd02f616d4170807301c6002c2a2877d010226ac42a87eb08120ae409491590749020627a80730a7e0b8400582eb003201d42da8b4502f60bf441281530102027c01f82b304010206412815309ea) (ReplayFast.packedGroup 6 0x1f49a48109093a30d42ae899a885f15746da89a2884f04243fd8109108a266c4d081090be2144c255842f133e120c294849d0aba109c24e45298212127403e897722aa15a401d89a307ee03da289c5f100fa042424e842f12ee267c8aa89d3088a4554516849d0aba161c198867d08da1fd41668da289ab281436a8a070ba203da255c109094b10bc33a444582c22cc2217c5f10951042608489aa845308b42f3410980fa17c411485e71a9a183c3a689cd143e26dc4c281090cfa1fd42e48bd4837b06f441644278f5a319440f85cd045e27ea1e2c5f1133d08b63078d4c845326ac10185f10bce07bc3d6882d0752207c59d4203a78a17c42f381ef8c1e267a084c109139906f61d48b3a83070b9c1ad8992821724e4556407da2de01f2084ca29075e26da065c9d1139a2ecc4e440a594820ebc4de407d821201f404185af05f202942f88c65037a15fc22287fb093a267c4cd808f980a023c96a80e516390296252807d87323194289807d0196207411685f10bf6060c2fc8c650bce042402d85791f6607bc8cf8ca5079e042c3fd80a504061c7c2138d3700221e820f7c07d019620741168fb30af215f402d83990bce17c408483c5084a08a4217847503de00443ee84aa83df0fcc4cf8ad913b234fc4ab407d821201f48cf83990be207bc04185af0b722e740cf8edf0afe10ac0ce8699134107be03e87fb00fa17c40f7810880fb01f4252c5f10b5a2e741cc93cb0bce11c42a6899e88e30ea480283f280fb01f41cc851318c903167e888290c1e280a03ec1090be203142f3852908e215f42f385f90b6601f42738fb30df211d4252854109aa10a2294c9ab0a3b4794253cc1f133d1236253931114411006115845f0cbe0022062c5f10bce147406285f10bce147424684008a3b28a44ec895709e22f32246c55d0902187c7b04401940613c41a540c5a67e12049d080c487f312344cd43d785d626aa084c109233e17c43fd85e7132e26944cd8c23133d0f3e54c831d0aa1042663281090ec6032c1cc85f90bf6179c2f88425079e020c1eb854523463a8c6ef8b9c87af45dc11787670cbe022408384d107f10f3e08485f1019610941cc85e7085e0fcc4cf851d15b214a2114c5f10bce192c63285fb019610941148183073210bc05283cf0216055a114d14d1aa644b42658229007d04261eb87fb07320f5c8cf81090be207ac2f38401134a14f64cd8c23132d10065108a1f02da19fc200869682130f5c3fd83d7233e17c42f389a5133e0d0c3058109018911661e5810687af0e642fc85fb18ca179c2f8853d010614fc8d1845907ae267c1f9854d95b226aa1ebd2a507ae1d9a29fc53f0a8b0fcc24089aa8a7f1d9c65380e5075212045148a0f09e238b2289c2f9037a144a29ec5f10bce267c28e93c50a5350bc4ec451d8c1e26aa289c2f9038614f2278c60b0c1e283a277c9e3181e2812253c60f267d12864db8325183512560068efd020e00e466f865e891b187c6a3448195b23e74501447193560fcc56c8671279910de30793c48863303c24e442f8eaa08b4065881f18ca4b4c273807d0a7910060cf8b9c87f345348a1430d93b20c344ba43ed93a62eec4e743d790e2041a1e2c3d7014e0f148d385f109521b2c33a89aa87af029c1e291a70be20bf41eb882507e612a441643d787123c6a1e2c69f14a610f21ddc5f116de28848f283a5983e179a1cbc61114c10d064e786c50d290c261c9906485d72b642f342e19aaa08dc1c08f0485bf177c2df8ab5057a1d64a2f840e85af459c7d942b3898e1c92152c85f24a60f5c2a6918e80af1be437e87f9005e05d402b40dd82de0372147c4c72769096e4078233845e494493a85d92555085e15c837f045e49fa109c0350c5508066688a8a82cb059438f41e381e226020dfc885125e226c40a825100461d2c75b8e7120c1065e38f84eb02cb131c0174101820245343ed408181022fe20acc533054a389a094c829178a196a012c2bf15fa217c01240578b4a006402b80dd01c600fc0f1812907d9037604f80578b4a06fa012c3971121002e03a82eb09ea057c02b8025134a0afc376800b1356214c06e8197024b214c15f900719fe3a52005c2010cae002c10982eb00ae00944d286ed00ea0afc092877f0fce39943c9871f134504960ac82eb004a269403a82fd024a30e410b4125905613d40af807502de002c4cb820102b226a44bb830907b2049401f8269180233440b2861b10510496109800b132e13d41008159135200944d28977061201d41ec86cf183e300466888290282059413c8b9f13461e940924217857e4bb4202421382b24b0a100c4f502b226a41758057004a269403a82bf12ee057c17e899f10b625cc8ac8e6882b30bac02b8025134a1bb403a82bf001613d40af83d905fa35f43b2876b19fe05644cf8edb10b5056632b8dfc804b009410089ab105a015c03a83d912ee13d4184800b132e00940ac899f0f7608044d582131352344c4d18ad90a66057c17584a900ee26642f685eb0cc6085c0178115009e08ca10bc61b162614cc3318ebf1ce1084e589853317b63344415861b0f222392100c00b132e05644cf8bdb03fb1fec254415989ea057c03a817b00ae25dc17e815913563b444d488551802264c1e18b4e82b32b44012c05700ea0094768800b132e13d437082eb03ce))))) (q (q (q (ReplayFast.packedGroup 6 0x155c33f8db505960b343d98699039e3c9a1d7c7b3111d073e2ab92b0834b1ca457e86970d2a043453c40ff93de414c4ed40a5814a06946ce83af164e1d5442e8fe9159603fc62f81cf18c50ebe0528d9d164e01247f4934913421e144cc40ff90ba2d5407f41a5935606941f992a285471dfc53992ee852f1b0c4c341cf84c2203c39281cf09a106967f480a589ea443405283d70e022df40d240a593560ebc05284830cae26944ca91e50d92351c4d1895b157a46e46898ef9054614241d98639052d0ebe4d58995134a079c1f183c50b02195c02489990d92351c4d18abd150e344c28488ed0766229443f8557000a0eba1f1c0a5078a160424183891b3a26ac4ca91e5134a1b24568878f1346107c1d983b10d0a2fcc10c889f0e32106ca15435d8d920d721e2c3c513550f5e2a88c62878b228c6ce43af91da268c4bb889f075b109c62b43a7919a3b34476887e874b0504493424987ca09241f1438d89fa13fc74341558c7205521bdca6111362a2c19f843b18790a6e1d8829b1e423d3c31c837a871715544158a01124d0d769808fb70aaa21b44768a61113e109c3fa86891c4221e20eec19103b906c63e48c3f054206c21a6c7c3152e2bfc21d82968657090c08442b58cfe29d2127c5d1141108b677387b30211062e36a8bbb1b6a062c0844203840627da02ec38918c636743998401092a05c402e41fb922208b2052c0a513560d341f090351b39029605289aa83d7155c76141338aae3672052c995056a0fcc05282b5134a36743c483b10766195c0248999132e20a4311889514c2226c45f81330dc2232c00589771586223c7ec824f06d63e4c1f340a5856a0ec41d783b3134a029432b804903d60cac2c0937903f626c44dc89af08723a4c41488a50cfa24d2195c3af07521e2419581a5137226cc79689ae865701244ed89f5219e27ba194c637007d0ad69bc882a82ab05543e3422d867e08b211cc5571b0908b629a8fd90f9105963b0816483f70ea40d2d17718c5057611b808a814b05740528a3b260a481a052c9ab02ba059c05241838a2a373a0b3c783279902964e980a5240e29020aec183115e195c02481a502ba28ec4e889e513ee07ec5158d9d0aae232c46688ed0266262403a8ac30f1e225444f8fd9151a22fc1b583e702ce3b0c5b9842d084d07ee024815d13ee27946258d9c82bb069402481fb02ba26444ec89ff13da2b0c3708d9d0aae232c77881b711262fcc62b8465084d057667881a50f06195c024899902ba27144148d1311da0ea40a08d9d0d0a263457288490aae1fd4486819110fe244429a8ef882bb36745df86231a2605043c1833102ba2cb413c8ae482bb2efc31185571a2605043c188ed15ca2fcc62b819102ba21fa101c62f13ea25fc33f8a75035e069c08441fb83f604cc0f641fb834a07b4323899683db01244cc41a5809236740d28cf1148227e42ab898b13a6279c4668a3523e6315c5d2903703220b3417641a5809227e46ce8557146a04cc0d241e98c9e19ba0d2c9e703d628b421c8bb9065647720c1c18318e5064e21684b708c610820c1c3f91b3905760f48ef88267318c50981c90651042e0f58697176e18d2084cbbf1a261e0c8148141021501f64cb89a513462dc44cc405d91c63d7c77e404989ea265403e804912ee20942f88075021201740ae8453040604cc3ad8e770df61224291819f0e421dfc18e812f170626dc4de895d0546064c77c81ed0a5607641de82b4826704240ae805d00fa25dc03a813316ae016c9a481828267042403e85f100ea012424e897700ba057410181a5045a1a04229868f04720b241ad8b8305ce016c2bf85af03f638343c086c9150e1a1462b81b71f2215940994239937626cc4ae8a250f021b242228d4905960b349808a14834b1a0451a89bd05920d6c34e805b18ae2d5c0d2422d8d021d344db8a2106b61a7462b805b0aba2d5c5014203981a1d946328261074d057602487fb094a012202ec0490212128c02e83c5021201248aa815d0d02120c24e868f1026319412087fb1336182c2ae8445210a2b1432d82030a6208b44b68a8d0da61e340c9422d8c16196c29886c9185e11b45629085088a1a1426c91f6840728d449b901a834b1574504415d821201240d28049078a455424e815d13ce27946788adf0d0a06dc10187fb13b9080e3058445158a4c04842865b09b214c48fb415d8d9e01241e28c6504824554218849d0ff6080c5048a070e5e0cec0ae42298ff6080e5048239140d0696251805d86ba3192024c0490be2276402e82291399017602485f10212128c21289cd13b201f42f38c1f15b22eb43bf83a913a235ac59d915708aa1dba024c109074a1d94610820307ae04241d287650f7601f42f880750ad2179c02e8a2913da270c94e82310d9e0d6c0f386ed189e0b9c49880411d122e0c1d6819f217228ec62b87950cc2227c01b88ab10fa237c02481a51e15017603e85f1021208b403a874d136e0d6c02e86ed05ca12340cf90b8840726ac03e8109074a179c1e2860f105a20a410181bd1fda0ea43bf838b22ae0e346ac8cef0dda1042213c2cb16710a9e7c082a687af01f44bb43a58be204244d584251b06128c1d283af07ae12821d2c9b7137626f43c183a4821304244d0413390f221dc0998776821304243fd8426809305840244427884e) (q (ReplayFast.packedGroup 6 0x155c54e867f0f76264c3fa81e90d0608e42b682d10e6e10cc4cf87b710f2058416241e9893a155c33f87f505a215b421982cf10fa245419e84b5133e08e40fe816683870e241f28afd2336048445441b1934203b400b849d134a07b42ab81b10d06267c4d186d50aae15b421988330e5636d4168899510fa06da0d8c9a30362264a0dbc74f0f9a227a0d8c017093a26940f68bbb033e22b47c340ed802e213407681a98bee088a076c9a1132a005c24e81ed164e21341cd80a501aa165439486570352155c54e856f134a1a0c2b6823911e21b54219811101da03ac0738877054207ec3e485010f8906a600b849d03da2c9c426839b014a03542ca87290cae0b542ab8a9d0ada08e421989a50daa40a44d186d50d0619fc5dd89e91186244429a81b0814b165424e838918c60964399900506aa0f2c004897080d7183c2ab88d70bae15b42e587151d9a105452540179356265400b80a5009226644cf86430351005e024806b002e06dc0f481c3014a264c74686ed217207ce0e285c2838707e422e86eb1a72131c94785d5038507a62f5801703d201aa0dbc1b709e907a63aa810122ae0d5411781c38bda00ba0dbc9ab002e1c1c05281b703860fcc4ca899f279a29b457c879f14c2264c46a83c512ed070e0e1899483a719f43618dfb04863db43fa41c3802e01ac02480a5036e01d44cf8a6d1332070c1d889771bf6227c53089a113061b0c33e82431c5237e43fa81af1576109a0e1c75510561dfc2f68196836f26540358017036e3534052804900d61eec00b81b713320fcc4cf899315ce185481b889d03a6186430d88851206226c46d87f50bd63c442f6802f134238a40f8895b038629340f441f18a16068c5db41e98482079c0e1824915c610ec5c541d38fe60b4416789a11f3e21e20dbc75502020e241aa85ed0bd64cf200bc01709e905f62ab85cb02fa12dc21388b68353183c5bc88cd116a05f62ab817c82cb27cc9748c1e802f26ac00b80a5086e267a037c6d112c5005e4d1868513562654052899f036e01d49e2861b0c3205940f6806b0eca25dc4c18793206e4f3444f806f1116256c3688ba51d4a37e41b58dd903520a7416681f312320bb400b41b7932a4f14052899f0c320594035868f0f76204c3c98ac7279a0ea42d08471121a24b410c85ed0bd61c4c01782410ea105960b284f481fb03f43d9867f04861acc3fa82cd1e4e15c416e91dc8357156c2ac888f1f6223f43598ab90a1505960b289aa82fb15bc27d88f082cf312c3d84165a78a02940f7804902ce186430d8edf02ca271c4e889cf0f261b0c35a8ae524e209e476e8b2d0d8e0ce410f8e290fe90596024816702ca266403a89a102fa25dc361824e82fb4bcc36181d282cb059c30c861b245620ac4d183b108e2268410c86c681fb2e3c1d7406b82ca26ac414806b02ca02944cf843d1356183c60d89930bd617b48ab80fd014a1094671416580d60f843c489aa80d703f405284251356012403581f9159604b40b2877f02fa27344bd8c1f07c626b41ce929904c21ee20bec0a5084a03f403581650efe26ac4cf8c1f18360f8c4c941658eb62b2c09687210e3e095c0f8406b81fa029421289ab009201ac4e389cd13a6273c7128139031e25ec4148123835631e433e861b0c3220ac09a827905922cb2035c03b014a26ac024817d00ea01ac0b28341133206dc4c388290c3618644c1882b206e048c2988f4682472a347ec939906d6048a0dbc813009202944d5817d00ea01ac01d81650682266467981b70b0209141f3861b0c3233cc60d8bff237a2c2c010829b110a07a4481853304050d0601d89f9145a262c414824f8cfa1ad4121882b206e3b74714841325623614774416593561e240be80a5135638cc0248e590efe03f403a806b007628b409c81d31cbe05944de41d38f3e1e7430d882704863df44468df880d700ec4f98a2303aa287c4c288ed048619f48de8ad1131a20a41ae91fb076622941bd83a700d6074a0bec0fd014a10944d58049031e059c0be8e59183d05f66fd817c82cb15440b2424590620f7470383b3076214ac75341b781fa029421289ab0daa307c0c78075048a1b5467981b71062381c1d983b11d4d091630c852b07b905962f6816482fb063c53686430c1e3d4447883eb02f907a65c58662836f0f9c420418f8bda17ac88d40fd89ea03f405289ab23ca10940b3865307c64f320b3c0a5133d03f676f803b014a26ac8f2804902ce271c4e889d3139e1b141a080fd1a8e2ab480183ed06c6163c198818f048a0cd20b3c9ab23ca306c4d281b702ce26ea0dbc0a51356479401d89a5049e16040db8c1b03d2268c4158bbf14da23b4576888512063d1c2998bf304071074143856c83d326ac8f2804913ee18bc97e81e9040506de8f28c1b0076288450f816d270606dc200424f809202944d589a5007647941eb83f9049e281c7308a2a849f479460d8edf007620a40db908323c2093c2c78401a0da04221fccc1b1442287c237816d036e062a07ec9cd1c3e27444e989cf135a03f45568f5312ce20ac19c821f14c238a46da43e78daa0c0c4768a6d15da090c5308df91c524ac2101c9f90c7e080a1f2c38910450f8e4a985ed0a5d0f5e05289ab009227dc22189f2878b0b241ad8add1705064e33086850aae11a40c98bd12672188459b41ad835a) (ReplayFast.packedGroup 6 0x840f9801700ee03f40518d470c12002c329860123ca079c010800707b201f49a4920703a214c429989970de61aa400383d90e5214bc3e2810d04de339465e407d800e0f8c03e86f3103a170c2f58c4f0572508c0f2896b02170fd428b407d860a20742f586af08ae4a3c211807c814701dc07e81e70042001c1ec869b19e20bac0518bbf01770744299899681470eec003407781fa008403b81c5092e170a03bc02100ee1d6c00b8e7721721bcc182928f276a1c7c3bf85210a3e307c03ec0a30b2d01de05d8006804326944d080fd000e008403b80c30daa01f40858aed132626644cb89671ea610e4299889b199615d43318115067d042e184800681fb005c4cf40778daa01f400b800b133e01dc6a3860f0bce26644bb89a31326371407e4077802e01f400586d5133e01dc4c98977133237144b38f5315da090c6fc8361035e310a03bc021000e005c03b817c80fb269403e89a0821314cc0e8407d80fa00840038109026a030c18a8ee127de2d040cf805b177627944fb8111176d042603e8021000e0c7c08480c31dc24fbc5a0819f1332016c5dd89e5021604463f78bb882131b5403e8331002e002c08485e71332268c09189768213194c36a8a21064a05b44c287b3155a0ad40c4810880fb005c0f68497133d00864d289a1002e01f40888993133e062c4cc81bb15da3d4c4b3889f1202298449f895b033a16043c4867d15a231e40f88cf3004238a40c14111934a063c08880071342268c6898783075224ec556418f934a01f408889a1026b268c9ff89768223005c7678111037a063c3078a231832001c1c18c9f026906f603e8111134226644bb893f12b601a441787f6822304442f3418f800e0e0c0c785ed0bd600bc117917706aa0fd423f4135800e29ac8bb8f5f162d03be2c48b2c80fb269400b807d01de3b3c0c5848303ce267c30c861b007626644c98967113e2b344d087890cfa417c0ee813481df001c0778313002e062c4958b411ebe29ac1d481ed105a183c5688a2282471cac3d9832a81df062c7678999134a005c4cf800707b225dc3c48123134102fe035899e80fb062c05f807d134102fe0e98007037a0c4c0c5801d01de17b42f583d3005e238c05f41d38e0e005c0c581d303f701ac4cc41d393e6155c24941bd802e062c0de81ed1d9e4d24005899f0c36264c4d289a1133225dc4b381d28147028c2e041ef934225dc49f899700d23e220f6c0070bda17ac3b0802f045e096a0dec999037a1c244a8894b185a25120dec985131630b44be418b8266179a0bec4a91d9d04ce00b81ef1d9d04460038383002e31940de860f22ee306451140ed800e0c545584075862a05ec5584017800e3b4400b4063800e0e4c56a4017800e09dc4d589a10be2005c0998998802f005c76f90bb0076269400b833101da018c4d140178be2269432b8d9d002e266476786251326259c03a40ed8daa2624718849917761f14123818a80eb1b544d183f70c921e0c1a640638e5608b202ec277000d01262ab8ce8802f17dc003827710c201741f2400789ea26540038111002e303409683590eca0004076897700ea1274412804903fa195c2ff84d718be0cc43fd845b1332260c3e68e2100c6315c17285a7140e25b4617846d1c8d018e4d184a902f9001e4ca801701da25dc0fd807503fa044424e81ed0d1e155c2b68f5100c61f344c189a510661b2400387f483f703b400b897700ea07f424e88250fe20b2416581ed13063d4416d87cd134a20cc0fd86c91e4107f64cf81ed002e12742ab8111109a1b5c1ac823f01da4d244bb80750fea0b940cf86851346307473b41fb9bf20ef48814111802e044442240078d0e1a2443c8007152223ec74d9309087d06de3fa82cd1e4e2a8a088c0ed002e0124088800112ee12740db89a083f33a2410341b7933226542ab8ee7134a0c0c5754111809203b44bb81b70222266403a89a1132a267c4d184a90d86381c07e41cf8556287a0dbc0ed002e209402481b7039e4d243fd845b093d07a665f87f4839f213413941b7802e1fec76f80ed002e25dc24e88250092116c0db8fe9217506de76f81b19332073c3fa803b13420b341fb8734814b2134593839b0149061e306839682c30cbc49440ed89ea005c3fd8017093a07b42ab80ed02c21d6c41d8187133e15b421583c9096241f44cd4187802e12740f6855701da05843ad883b05aa0cc41c48a8f079e2a64068831d007e07042b7871f09961304020805b096200bc09b810d015601b445388b31ec905860888995030e058400b849d03da155c076883b0d1e15b40d887bb1336182c61790c91b3237341c684de8363155c2b689a3134a264c254899b0d0a315c0d88e071b9a27a4398418782c207b400b849d07123d4402d8f871152039458e899a82c3005c076883b133d03b64d0816101da0b540248999132a005c24e8557133e15b42b7843313261a0c3fd84a913362f347038e530e4d05864d08995002e1fec0f680ed002e0584000849d0aae061c11c856d0ade1f34219805b1f0e067c01d89a50952266c4198e071ca619f43a091f6830f03b44cf41118ff6005a075c67f0fea1a0c11c856f0b9a0b446668717022203ac39b81870f2e3c4a0d8c83305a20cf416784b3096e369c43e86e1036d05864d080170362212c0e189a301da07b44ca8017093a))) (q (q (ReplayFast.packedGroup 6 0x176003801716de25dc00b80a3012a001c42f876500ba4d2403b800b004a02043fd8c0d00920d6456984d709e6427c35386eb0fea49646e982e7244a10d428789e48103029400b80a3012a001c42f876500ba01dc0128080814b005c0518095000e217c3b2805d2692038c03b40a3802e001c5b7801700ee005c00380a50092028c105800105fd028e05189aa814b1fec4d587fb0147267c051870703f5028e012914b014628cc51d899112ea06b44ff40a3800e17d460f4095800e217c0128acb016a2b4a040c081147608c47834081a53207dc60f405d996e001a02cc6d907d1009600380251da2001c03180250eca1bb47f2885f057e02945878dae804b018c0128081164e266c0318007010202fc02e855d00b2028c4d54059800e1c0c5b78103015a016202ec063000e020405f8025093a126c02e8fe913222dbc22d80d08103018c01280950102266a04ac00707fa0252051c20b05fd020603180bf0146020400380d504164d242ae8bd881ab02fc4d54081800e217c0128b6f0a7600043aa89ff132228a4278847b17a202044f640d1947619fc6d289c2817f018c0688fe900c603445938025017e266a068c025000e0f6405180d10662267c4cd861f06f23e72068c0251336018c4128095017f028c4d09349017e10ba04ac007057e217c1c9831315ae0aa40938d0b028e2bf404a82a4817f001c13b800700c62dbc38380bf014701dc0314095800e0afc42f86f9161e0204569859080ef001c42f8076804b001c031885f057e1fec04a80250eca1bb433c8fe50146029404080ec814b001c42f876516cd028e003885f0dda19e43b280a31669025612a8006804b018c0038b6f0ff626ac052800700c6025401280d1000e217c2fa84a71085034604a80630ff6035406880f3146627b462589fe81e7018c052809501a21c1c05fc0bf13310346003802510c502563fd89ab00c61fec05280d101aa03b43b680950b8503b600382bf0df2217c5878ad317f2287413182910561025603180d101aa1be405287fb012a059405280630ff603b414b86c30e122532076c5571dbe001c3fa89a1269221bc0768139130903b616681a481ab001c15f86f910be2c3c5ad40d181a213d44cc800700c6217c421872903dd03464cc89a1101a312c4be40a5800e018c0568b6f014902b6003817b063e13b2052c063000e1c0c6ce89990aae2684509856d08721962051c007057e217c4908a1d1fca0a442a48ad321ad01664c889ff00b207ac4ab409592ee0994384818080ef210c3b685c280eb49d4205406389ea00460038011104a213c00b8077012a3b440d480a50be2318c76f80d50482018c22d80750fea0b4416789a113322f5c49f4095800e004404a80170146061403b884f0ce612742ff812701da018c1f7882508b6006c1c98ac113361a848cd86a51cfe267c30593888147005c03b80070022213c339849d012a17fc09380ed00c60fbc412845b003600a456087290eb6067405680a30fe2466c0cf86f71cfe1a5c063c4ef143d028e1f781e90fea15b43d5842b1cfe4e243058300812b001c0088017150a1bfc031849d133e266c2ae860b012a4e2203bc0070022005c3398ac1062601dc063802e80ef001c00b831311cd005e0088007002e018c079882508b6028c8c2801112ee01dc1838017000e213c565867901a20472071c9f31d0a288203bc011002e001c05180f3104a018c22d80772309028e003884f26920f0c3fe40778016001c0798977109e2b2c10587b906b24d2464e40638ff6004200bc9a500c6004400b805d1dbe25dc24e88250ff6116c0d840178022267c0038977093a20941ec87fb08b6082c9a481e9002e28140e787f4802f1c2400b899a80c717c40088007150a082c9a48edf0ad225dc24e899f0fea157403184830ff61352031c011093a001c5428edf04164d2401d87f50aba0db43948977109e08a42b4800713c603dc6ed404f862a05d403f80e28043013c35640178daa035c8fd867d1b0a3904710856d1d2210cc30b91f6802326ac01080630022005c00380c300ee028c1a989a50a3a267c08e91e5132e233c39486a90392170a051c00700220e4c56a802080ef018c003801101860c541c98021002e1c1c1cc80771892170a03bc0770c1e01ac97d4077950627ca008c9a501fa005c03b8e8d0022001c1ec89a30d92344c4ad91b9053d01de09980630042001c03b80fd03ce004400383d91a8e33c44cb8109240d00464d280210266028c0c58063002e004498a40d1800e0d6456982e508a22db2051c75b000e170c2f5807c8023001c18f801100ef1bf42e1401183da001c3ad8843031a265c4cf8533002201dc2e181c5057248cc9d2905480231afc0088205064e123a03bc00715a60e541ff82b3098e35ec6ef820c80c72694010801700c6062c03b80a30a3a267c0688d4713322bb430d91e51326481c4b3895b1cda226c371893f13463a941d08e290a2a2c42068c0070726193449583f506a23d7c65385c28147001c03b8393002e008405185c303920342051cc2b01f901de07e818b00c601dc6a286190c3647944cc89771c4242f44d1895b0ab21b2459b8ae480ef018c00b8e8d000e00843ad80770b8617ac4c9807d8466133430140778316125c00b894b130a1c244f940638042018c00b817d12ee1b2403b80fd0ca6) (ReplayFast.packedGroup 6 0x34c03d8097873e059203dc0d300f63a340f8899303fe025c06ac985026a059a04bc1f301960354536820b1bf640dc36888951162087c11189e5140e11a430a8096843f114c375821f04472ecc5ba8980843f26245998a6883e706240f941ff933e01ec74680d3132607c40c481f303fe01749e289a3132e184c3428793158e1b3c35a897715ca334475482791dd107ce2af877f105220ac30783a903e508360268814841725b45d9896481a704ec06989aa81bf037c40a40d380f63a340694205944229c44b440d387b2264c0698203934629c44ad40d381a6267c0f8860f0ea62b644148fed07521dfc27587db039635641c0835083ff1bac360407b80f604ea085c77f0abd03560c78bab031901ee03d8976810f4e340c1407b80ba26ac0f8810b0312398c101899f17ea07fc22a844d00f61bb490782bb005e10dc2f4407b8dda1d4c06a8087189e4534007807b0635080e3768e7d133e4f1430782030bd21dd2101c6ab038a081a0ffc6ed08a6166c1d5877510ca392c01787d503fe05aa085c10b12ed07d658386131515042e02e813b040607c473481f5040a26ac22684551cd20afc376810b0eea082c2f4410ba2b20afc3768c4f241e082c3ec835518ba0d440cd810b0475082e039899e840b07c43768204840f17a42f2802e840b40440f841fb8b3a07ea0fac2bf0dda1d4c73e81f5189e24c422a87b522b2021c007857706a200741fa8214840707c409d86ed0d8107f6754888e83f734a440241f7958e2eac1d28b9e83eb1d4c20c41f38bca018c79541f180b213d20f7cc0100b9001e00384d283db001c2e341eb800e18120f4c0070dcd074e0038e8283a3001c14241cf800e31f20e1c007074506f600387a68377001c3e741b7800e0c2a0d8c007251906be003849081b7001c06d41ad800e07d2030c00700c106a60038b52834f001c66c41a5800e40820cec00728a9063e00391fe831b001c51c418b800e0f1a0c4c00706bd061600389d68307001c4c74181800e25520b6c00713f905a60038a3e82cf001c5134165800e291a0aac00713d5053e0038a0c828f001c3034139800e28c2088c0071381034e088806324ea19040694127800e46aa091c7491181040e6028b311b422c72051c70f151a02564498ff104f22404051405980b22682032c00114ed016600389a9012a0164000810280b3001c032805902460e7c5234123800e1b0c33e8123131e26144bd889914da049a091c05d19a2048c09acb751399048e361867d1132173c536899480cb01744bb89ab00b21b0c33e88991802490c4cf8cd10b9e186c032411180c6179461d406580ca20b2087c06306a2317493a886b01a713342e040738c1e034a032c3d9053d016603987fb00ba01cc02c8977093a01942ae810e80cb269439e870a80b301cc000805900ba35843fd800112ee127433e86c3156e0b643fa855d13922aa4503405980e601644bb805d0ff6048c39180011ac219f4361849d18022adc09a87f50aba281c4ee89b300ca04444a441358002358416c4123800235845f2895a80e703cc02e805900e60e7c09185dc82671b0c8348f670cfa22640998f9507663ea4544824882671b0c093cfa90b9d048e361867d20d23d9c44c80fd132901ce4d5810300e6017402c85dd0d8619f444c898d057e21a408a897719a2241c0978625229a20b41d4899322d248dc0a785491975045675b8eeb0d8619f44c68f67120e373c7d340658d862adc0d387b317360b64032411190d20442032cc5700ca20e2088c99d11e5040e53b805c80e701cc4d540f781220402039c05d01ee25dc03980f3800e36fa039c059204e452c33e898d00e64534079809117ea0402039ceed025e01ca080c869229a1f8c3f28543286103f6424828881df03bc7ce40f390d203ca07bc05d01ee358476f8f3b172a25b207bcd61132226244ac9109237a20a460181d903ae45144858817155620ac199833481db449c2f78759057a03b4a2f85b1229903ce8b480ed8a96141a06ac0d50fc503ae00389d713824c7c164835b1836378c5e08a6704e2143446d82a681d31c8407487e504fe0b02071c013016d0356732871e81a720543948128817f233405f40d190d24d1c62340bf9ed623a455240b58752330200bc179002d02b60098a8b112622f44558169008502962ab81f88147389c591409597f62692040c82b1fe209e43e3858f1b3e1aea01ac0351fe2055203bcd970cc5016602c84f480eb2e945cf8ac704f23c4a02cc0591331018e07d8ce7020101664d0897700161b0c02c805d800e26a202cc2430cfa3bb46689031111e1acc0db40259402122a00bc38100e9004678085be800f001c02e8ed109ea017400b8b270021005e003805d10c2009402c801708e602044bb4017800e01645b7801680b3001c02e827700c60044069897700220f84012805908e5018e003805d04ee018c28c807704ca25dc2ab805d1b4a282a031c077004a256c4d089a30dba25dc0d6899880bb01740038b6f00c5017627a805d002201dc003853b014602543fd8393181a209422d89a3134226644c9899b095203aa04ac00700220174288800700ba004429d80770f7602544d540a3800e14ec42f81c2812b267c4d189a11332183c2ab8c1f1b0a235c3cc8f6b1222059a040cb6f0102136a02ec05d09e9020606986d907c1)) (q (ReplayFast.packedGroup 6 0x268a06fc12d024e02bc02b8977000212740f886ed024a053c09880de829f0afc377831f0ee243d2096c1270cae02bc02b8001093a07c43dd8225029e268c0968685012e266c2ae8ac92712188449f899712b6055e2348068825b049c0f880570b561da44e585ef143629540bd885321ea102c096802f253e149c33289d4829f049c0f880af00ae25dc000849d134604c4092c6ed07861a34401812482634d2462b855d272d049e02e87bb03e21a3c02b849d000225dc0578127133e04a63428613041a266a093ca21140e182c2ae881518de487c2e584dd1fc1037e4dd89f7107e3b8a05ac01301bd02be3fd80568117182c057405780ae13d2043c4e306e23f8202bc05712ed01ee07e8a6109c6137445a8af480af015c813805c80d316ec00981d91d5a1aea02bc9ab024e01a402b81f10116060c043898120a601ec4be408783060f64198805703e202d44be8087078204fc0a78128810f060c0f88057016a25f41ec8331010e04c4094c97f127a155c40c8815119614548a4408d81b22662045c13b0116049c0348057011a0f0409f814f02520604384816c825307c434683d906621a3c3dd8cd10252071438389db12c6251c3678819102a0dd454f8fe0829f18ec0b9809f245e055c2a4812103d504fe0b988691369023602e808b024e01a4043808c826321a40bd828d17963a3a046c7bb02522662043c05710d207c42cc899d011a17cc8938775057a04fc0438677246e1dfc41583a9026104fe434817b10b63a3c205803f188e1f7a098c32d080d023643486ed0119022e045805c816b02cc098408b80ae07c4093806900f701ec02b83c103e21a340b986eb10d2206440a83590e52102c53982bd04c6327c04581cb088e1aaa03dc1310dd601ec241886907b20cc405a88150e520a8c7e88a0714e2259205ac86912e6296c15f858322b21dd43bf80b5105504c637588690262053c00d87d1027e45641fd816a829f167c11286eb0a9621a4256851b08ee07ac01f82b7002d04fe43492a902f63a3c62341318b3e08944348973057e160c0f58179079a005a059c17310d2152c31d859f0cf502362cc9127057a17cc3ba807b0fda1f9467f8a1d011a19dc8518291003a103494f82110659023689381fb18fe24c43f68cff2256199458c8596810f0cb4207407d902a20641b483b50ac101d62b0881480d313d4093808700ae07c403a816513220d244ff865700fa28ec0c7868512ea1b440348a0f08b646e4564808d13da2f44492813f182102360e7847a80d31b4403e8a3b13fe195c3dd80d5026a27b44ab8069002639ec8dc8661106e02cc098853914c2227c2328e29075901d64bb81270662021c0f7808d03ee06840c2816d029e063471d8685175e0b2c166903711ea01d478980370da21af446881dc8343518c5ba89c913a2247434287931c762ebc16582cd19a23aa41c5888f03421af20fbc1f700b9070e4e281c313a107de02b812703de02342c083310cae33449e2899506de29a481b8a671eea22944d188270a0a14243428ea9062e0d1438c408d80ae07c4093875300c6178c2df8197045e1dfc04641ef83e2015c093807d031e078e19883d90405073e43492a902f618cc31b85bf0cd600fa0e2c96314e227da03ec7530bbe01f42df41c38d9e1a144c681f6831f25cc37691590bc61dd434541358c6221a40bd922f0a92150c2df915924ea2f8a075c82910560ed41db88a481ab03542f1877481ab21a44b780d3857a16fa04bc6d10d9e2582043c5dd00ad01ee3a9810080d70c5c40a405789ea021c04b808701aa01ec02b808701d63a3402e806b039d021e02b807b03e21a3c3dd83d901a627fc0b28a29132225d494e86d119a2205440c825106b229740438a3b0c26315c8dc831715161acc5f388dd1c11034e069899e8253155c5bd80d881a7017403d80571d1a26641ec81f10d1e1eec40a881906b2034c0948959143229c4304860f02222622094c81906b209443478cd1010e206452e83d91d9604d2069c819102a09446fd88d71d1a25744bc86d114e233447f084e320c215b42ba87ef00d20b8c2e98e7080af13d402b89aa810f1eec3838fe109c2138c32d856d0c12155c088405780ae03543dd807b00ae021c075805d00d707c434787bb102a235c40c8dfb04a201ac4bd8fa9206e245c44d8fe1114e138c830856d0aea058ca0d406b90320d641288dfb11ae0cc45ba8cd114ba03c44e4806b242249c43428793175a034a035c7bb0e0e01ac7f0806309c2138c3f0865b0aea182402d80690b82250c267881081d7070c4bf408783ce021c9c680ea80e71824088405780ae01ec4cc899f03e21bb402e8331057e0f6403988150e52206409483590c1204444bb8135903237ec46b8a5d13461a143c98ac701a7315c0698b2d0ab2241413a8b888223018c2e084cd2739015e1ec807b026a015c088818f12fe078c0c1418f859230040a7818f1bda05b2088c9b1022203c44d94135930a059c60089b680af0f6403d8057026a060c4bc8989102a286458387390c323adc6e78ac6826b0f640f789b1022226ec46b86850f3618640698819158e07dc47e889b14ba1b3c13c83470fe9015e03d897703de07c43a987070dda26c473e86a9189e01ac21581c50aea448c034928f099a131c4a0831f00ad01ee03d84f481a7334430981fc80f7) (ReplayFast.packedGroup 6 0x1f47f0400d8016264c03c800d1d9e26941da878916fe2b447598eb91d7a3adc4d18a8b1b9e3b6427c898d20521f1c34386890e520a5443b93b5099e131c0208ab5226216fa006c00b1326160403c8657025a008c5ee80d512b6265c1da8125127e03ac4d185e3001903ae3c9866101d5003600587750b02003401785d50856115c52f88810efe45342338829025e2292092c12500fa268a03cc99300f2051a0afc11d0d4d051e4cf8801134903d6005818b062a030c8e980f500520e4403f817523760b0a07ac15f001b3c740064079801601e4096802313262f743dd83d9076a265c0c0893f02f2051c3a9800d005203d4357819f12b6267c6af88d71bf6092c40a40f5a51e03d422b41478eea00340a34181801601e4096802313260c540bc81058ea600340824179876a267c75b8178801b002c01684c7224600345af8a6482bf002c55a82f080f304b401189930dd60ed442c815f021a01e44cf81799ea637ec53081f5134501e600586eb17ba1d4c73e86a91bbe10ac223819f03821ebc266804100f21f4c96a90ef12b600fc8a6899f13324d0415b829311ae37ec2b6821914c21fbc3f98559032a38a20afc00b266200ba096c993004604b40af816d02e7458c4d240998016114c04c8b5682db002c2f99127005a07243ba92890afa15aa0b5c00b09ee248a0afc3d902b3267c098c08111f104b62ee8023013604544c983d90d1e04c40ac893f132e04b4400899e825b04b45114159a3a6053e37a800a8263002c08a809b07b21a3c3dd8bdd127e265c4cf812d876a3d4c6fd8a611136231446d895b00263aac0eb887b010206d4769411580160c542ce825281bf1e2481d409b8016114c5ab85e501332fd42b540238276017412689a11356008c04c8ee5132626644d286571ece045440a8d611dca026c092893f02561b0c33e899708722edc4ad81a31f42037c57b412b801621a46b0831305bd049e04088190af63d42092c00b10d20c5416f409b801618c46b088690b3e152c059867b0212100c16f402387b226844d580990cfa1b0c44c809b004504263948d61229a1fa206fcb971221008e04081d1136226dc4dc87bb248620546fd8819172a008c46b889a813301744d580990bba264c06ec1151341026602e8099132626ac8a589a101773bac04dc0df133d02660f3809915c2026a04cc993013202c44d08115135502c600585e50f95028e0408a3311f2287a04dc1d1138626e43dd81328133273c4d689d9139a1b0c3e0408185aa002e00589952812017202cc8ed1329002e00584f480af0dfc6704035897200ca00cc99b01e2266200acaed1d722a32005c05d001625dc0409195024a00543648f63006a3ae466888930032266c2ae9301084e315c35189a300b2015c4cc4059878626741a7822f224d006601a8015232a0f6432b812500b21a3c19880190efe1e044d588550786277c2db89a2803333443648eb91ec62dfc3c48ad10f1e20a40a08a8b111e225c44988eb14c222cc48288c903b609e400c80990b1e06cc3f886870e220ba201ac49d006a26aa04ac22f0b7d00d60929195002a2b44198865707b21b246688f6301461e24414814111d602541dc8279272600d2040c015232a1fec0588331024a195c1ec8081135633447b18eb912b62a2c475801881031fec02c89ab0d920cc434783d916fe1e24568878f105218944d18b2d06c61ca40408217013502c600a9195093a04944d585810662195c1ec8ad10f1220a404a80a39ec63ae41004095828223ac48f821307710066364878915a220a431283b920ae076401a8e8b090e1aea00ac05d133e25dc1ec8015003212740928eb9102a20643a2837706ca220c45c810305a5006609289ab1d1a025200ac99f014625dc24e8125002a30046688f63102a1d0c44188b90206266a00ac125014612744bb81e70032057c02c868f07b21b2475c881510321d14396837706ca20cc545888f112e009c44488dd022e22cc48288c911f603744cc8bcf132e14cc71381591636198c13681db002a1adc0d980b12019028e4bb899f1356079c1ec9195066233440928f6301462b4204ac7891746176c3c48ad11052186c30c8f6319a21c3c04a8b2c81472bb4364878915e21c3c5d1861b02122a2c59688ff04f22c8a00cc05d133e0f6400c80ab014625dc092849d102a20643a283770176049c4cd40bb80321fec051c9ab133e25dc09287891746176c3c48ad11052186c30c8cd11ec6028a00cc05d0032267a02bce21014900668ca8331003225dc24e800b00b21a3c0f380ab00ae0f640928cd1102a487c40c8b7f10661d0c0138883112623ec48788b91116005406e8999017628dc6788b1b13ba049e3058d95180903762ab8f5114ba15b47b28417097502ee34785690b3a2f1c6788b1b132d006602e8977133e26ac09d81e707b2015c00c8cf1024a2b4405d8af08033002c668805901560f6437980190b4a037440c88d706ea049475c8e511b2e09a4331803f0a4a29ba092c9a500af002c02b40df9d6e1c3202bc05d00ae503a057c6eb0b362d5c229812b095e151c0f640718eea328c017405780ae211402e8127015e015c4bb849d025a037c03880491a0a2662038c49d00920494038809718ae0b344cd8999132e064c4ad407182f6214c2a585b52552272c2b1863d00e243d4a1b41258002)))) (q (q (ReplayFast.packedGroup 6 0x2f6c29988151032232c308874506d201da06fc49d0f76036206ec00b0006020c17e9187103101e6005801f093a01e402e89990aae00ec0e3856d0856332203cc00b0076053c5ee919300b900ee06e803b00ba26944d0867d0e7a000c02e82fd00f1037600f800305fa000476f805d13421b0c6b080798016416c40b404b81ba06bc18781b6803f007c4d5804b11422692027c9630622251a00fc00301be358c00580df0096030c00f800300ba26ac4c9812b05fa055c08e8079009e26944cb899b0c4e04f443a404f801605ec3338ff90b46013c29b8f1d107901e6025805d135604ac03c83d902b203d2078c9ab034a06b40d3861501e2074a03cc0df0006358c02580df00060bf403c801f029604ac08a817d1355052e005817b17ed037e0f383d9009604ac0a58cf100ba26ac76789931d6e0ed44d2878901be3ae44158a8b197a3b643e341578096464a020c00b099a178c2ef80410b81052e00586f3148904ae02580f282532acc005411781b2041609889f28097012c126805c81ff002c37588592662269a06ecbdf13b1027e38f872101d2131c266817f2365012e025805c80f31f5c005404b80161eec0018079013e012c06e8d63135602ac061838f01f3036407f40dd8016012c03c886900060bf46b189ab02f6034c06e885a81c318cc194409f801601e4434800305fa012c6b189ab0186168c0bd801f01c2027c14682b7081e03762068ab507521e8a05dc9750622255a025c00b00f2000c17e8bdd017626ac07c810501ba012a082c8690b06296c3bf882b07521c1207ccb6b001502ee0058bdd00f204ac40a407982760f6400181571ac602ac4d5899f0172002c0ab80031ac6030c17e814b13263adc05d868f01560f643dd8f5301f21864082881500f21ce44d14079902a01e440c41058016000c6b182fd020902ee00581570006358c06180971326045c50f80bb1451045e00581570006358c06180910156264c1ec89ab01f2182453b81170efe04a489984c7005e339c15e878a822f268408b882a8297002c00f81150b3a468c899814b0bca3a8c0178a77229a246a0abc00b13262f744d5899f1d6e3d4c4d08dfb15e504a62e081211aa5045e30c877a81cf1bac64d40a58a821e943f340258aaa0092030c3a9252901363e5800a809726bc4d88c4b137101067af83d280331cf44d0400d935600644cf400380ba0934005804d00960104006849d104a000c3fd845b13323d4440c856d102a016c1ac842b0e5246ec0af400380160134347804b0082003424e8825090604a407387fb08b6018475989990ade3ae440c8eb7102a15b402d835911261ca400182f91bbe12c40528337250d01861ec81570e8a2052025c24d009a012c0208061134a002c945814f023a0872030c04b009a0184073c0412325018600584530baa449a026c47d0251012e02e800d093a039c0258061009a1fec0ce8c15179a0d2c4e38a931741039e0258dea809b012c0308041001a127402693cf06861fec60a404b933e012c006849d02521fec29e404b8096010400680e7102a267c241868f07b2127440c825102ae3adc4d28b7f1d7a20cc3a188fd120a2a2c44988f70d92045c0b593010aba182c54d416b9066045c4cc85570ada0a1c807843e81cf01344cf4099979e05ac04c404d8096002c006849d0082205440c872904a213944918993134a1d0c4cd855d0c1630bc58e804d0b96106c34480e6825301044d2404b801a01044cf849d1fc63adc40a881904a21fec0de855d180a182c58e804b0cb60cdc27081f91125018602e804100c2003424e8815133e269440c8eb90ff6266c60a8b1d041a1b347228687099103f6005808316a1018603080fd01560104006849d07b2049408e8129102a1ca40ad8eb90e8a055c0ba89f30aae159a0baceb7132e14cc5ed86630c22365a0adc0d913f1055e4de89b1025b3ae4093412980160104092831500c200340ad825280c30104888812502ae0184005800d008212748888125062a04b406340fd80160104006849d025244440e385a9102a1ca4357842b01fa3a4c98141298252002c40c835915a904a6005804102520c64006849d018e04b4030815682e72fb451140618082003424e8061189626820abc15713c5031e0638157133e303c0de415797f6279a096c00b010616748d1877914ee0c740dd41298016010401880c92221010602e8041049903f674989b08127002c3768c808083002c07e8bdd0082024a092c0c30015024e00580fd17ba003400087bb093a024c094865702ae04944d189970cc224fc4ad812d1335055e005800d0252024c07e8bdd0002127411287fb0092264c49f89a30d0a315c4cd82cf05a22b242c4899912b62e848dc80671136384c18b8f36828f03644a34129801a0004092899f001a127409489a28117253c0458948816b19848dc80b48127002c18a80ab01fa00340a3809304a5051e00687bb011a1272096c58902ad04963fd800c81fb0194006c00d00b903ae5688eb906460ec407e400da58200344ca40d59652002a066ce3b0a710036006805c80fb002c2f9873f1502026408e400d9356003409d4023819a002a006c00d08d6002c006802317ba010203cc367111e3f8410d890880831b444ad400d932600340b9800d025a264c011868f0f76266475b8819102a155c1b3856d09c6) (q (ReplayFast.packedGroup 6 0x3040158007132a267c4d288d7207e23b47d48014800f017400380030052024c07c849c8053001c24e87bb0156023401480fd000e00c414c4081810202b2005c1610015062e532800a830b0b5c0054137826e002a0c1cb2100150606154800a81930324005417f962e002a0bec8ef001505ee0dc800a82f316a400541779eaa002a0bad039001505160a2800a82e3153c005416fa242002a0b5c873001505a63ff800a82cf199c005416585ee002a0afcadb0015055e39f800a82ab3ecc005415182e2002a021c0810085014e029800a829f4734005414ba5a6002a0a4cca70015050683f800a827349ac0054135a54a002a095c4e700150496040914882433fec005411f9ffa002a08bc26b0015045658f800a810b021400540838106002a087ca6b0015042e17c800a80db020403640ff870a002a07ac3870015037e1be800a81bb0bbc00540db8392002a069c1c10015033e0e3800a81430c4c005409f8632002a049c00b10a2020c8938733194e4b74957402980520172018c7fb000d00a6032800780ba001c4d540118312018c7a0809f0f0e21ac38e85c0800f00c40148093012e004400180290f76001c050813b008b002c04191a3224e1154906400780160044014802b0f7606240508007008a042c06240b993ba375450388290cc2229203dc0030662070a008c0110275011625493c48023000c018802b008a0044415877f254613ac2df40118cae160400183a90022268c9e28995132e19840a089f08023018c0084045805600a40498a530312011457c882b0efe01ec938867127ce29b48158917134501ee3a9809e808b26541d883b31f52267c40a8dfb1032226c12883db16ca223a018c0290f7602ac07e803101be00a401880fd0d1e1eec4cc8081005602ac00183310aae205440c8251132a23347d4807b15f2245c7f0858b09c613742b98f65008a033a03dcfa9119a205440c82510aae000c19883b11d9a01ea018c03101fe00a203fc6d112d100c601480fd000600ac07c800b03120324018875300ee018c073809f02e219a48a6403180161bac42c93311ff600bc07d807f20724002014c05d00621eec05580d30052037c8a58815134200ac40c8251132a022646680b8805300ac06980290016000c89385f30bde29dc1c2822f069e053432f8355011235bc08384d0812b018c04a8354805300ac3dd80ab0052036c07a800b006200a4048802b0312000c40c8359173a4f2c1a7814d0882022414140db806200a436f802b0f760374061802b015628cc4ba89d9061a036a06ec00b0006020c00585e90bca29dc01780630ecd00a601489aa81b728a47b389ff01b63c7c40c8fa90246223c444891307be1a4c0d1947a805300c43dd80dd0052028205cc3730b9d00a6055800300521204062827d104e267c4cd8815134202e42ae8f1f137d00a600580832346113c53b8ffb03da4a9401481210fc2073206ec02b018500c602e803101ba002c5b080f98f760286055808c8063002c06e83190f7602ac018881901b20d6478d89fe806300c406e80f900561eec05580d9014103e60058319142d03d606c80a113fd00c601880dc81bf03644ff40318f7602ac06c803081bb0174069c02b1356030e53b800300f201de005806300ed01e6001806317960d5462e835107522bec1ea882b0b8205443bf8078814314b44e389f513b627cc65f8f1f1ece24d45369069120e4b1c7034079899e1c6c094819680ef08dc3f08ffb0eae0aca018c00b005605144cc402b8016000c1be831500624484156814905ea00ac0b88077093a047c56d83c3020e3d540b785fd080901de02e800b062a000c1be82f500b64fbc03b815300160c5400180312242177c005831500060df401882f5055a05c489084c3029200b4179844b085226ac0c582c319da05bc8bf803f080e12fc23c80a080ef002c18a800306fa0bd402d93ef07b202ac3dd812500f201dc0bd88691d1e10241e0828d01f2283c5d089fe80f3002c018800306fa0524092831522420bd4156817108960bcc9f780ab098610a4230813b003e11e4438803f04d204d4001813b003e025c3dd868f07b201e440c89ab0102000c198820511ae37ec5d281be80f30f64001833112c627fc53889f700e7007c09d4031800601cc018807900160c541be849d15b60f0c7aa93cb0bfa0bec202807f02de231a018c00b00064fbc018899901a604e40aa80c318961272061c00b00064fbc4cc803101a605540398139062a0df406e80c31ea2016c17d819f035103760058165006205540b481e702ce077c0d840d38016000c9f7899900e60f640558079093a000c198881502b61d0c3a281268187002c18a837d26c616fa03cc0f300e701740058003023e1eec9f7831506fa02ac092807302f621a45a48e8f08120ea41e0828d01a61efc06c8f9d13dd01ce3dd83d914ee01cc03bc0d9022e27fa039c00b00060df4031801f14d61efc1d480731059007e005837d021d000e0018077003e029a01dc1770015007e001807714a60174005803b0b52071c4cc800b003e127400182fd10320d6445682fa80ef000c03c8d6300ba00ec03c801f093a000c17e80dd1332155c03b885502f6030c2b6881908560d6412f88090d5d030e06e8999003e02ac06f4077801603744cc80c3132e007c24e899301560f644cf80df134a) (ReplayFast.packedGroup 6 0x2afc8dc81630c264134021801308d222ec2c68a8c808746fc6378bb0801b000c00280410036007c00c87bb000e003432b822500f600d40018331206e02a401b8bab0d0a2e7c5d28ac70f2626340eb83b31dba205405c88d511c21cec2368221171100de4f28a07002611a409e80cc806b253c4a4921912890036065803500060cc481b800d1406288433888f51c761a145cf9301102a00dc442873b11b2243c91a4035800e253c4a48bb31295006e00f8019000a001c00189990082011c00d832f005a449c0578043006900b601680db023d010e0038003000a010400d80af0085011e00c80050bba026c4d5804380f6267c003800d127d010606786ed01aa0d5c3ba8085026900d64ab8975147628a44ec89ed1f5202d2019d03700e900ae4a78bad1295007e09d8999000a1d4c0c18019000e000c19781e1029e007c01589aa803f166400f81648057000c0f9899e803f00ec06d9126803326ac1ec80050006045c00c801f0005006600c800301be0f643dd804d004f000c19885571032036440a8e930a2a138c0924019803226ac0018005022e078a00fc331040500664cc8005027605b400183d9003e05644d540158b7e03fc04a400580ba154c0328a77000a03ca006c163209a40dc5b440058e0e00140038015004e0034024802b0032251c4fa896313de3d9c41a402b800e00144ff89751466255c05d8a0f17862e8433e843b0866019c02f8fb10d2e174c7d68ac502462982006c00300c600cc0068005000e0b1c00a8027018627fc4ba8a3312ae28a44ec8a0f23d62e847d4867d01ae42149d48baf0866011c7d7400d8006005401383d901be012c08880e10019009e00a8707004e00ac40a881904a200644e389ff011227d2015c00300c600ac019c5bf01fe4efa015c027000a001c2c080150f76030c4ff89751466255c51489d91e3e19f45e6816327523ea40d58663153a13fc80d40278006037c0028707002a0f6400f802701a221a40258007102a20643948251005602cc2a5859f229a00fc084867b05c20a04201805280570014383801507b2009c3dd8007012200640a38101009e27fc4fa896313b604bc7668013016e241a013c019020a27fa00ac015000a000c40a88190e520d647fa814d279604aa00ac0150275007606f81690782057200ac00500060f64198801f102a2064394801501461d1c092810d003a001c6b1802500060cc440a80a30e8e049401381311355009e4a580e313c100964ba813112d1005609f801501ed00760f6802d09d213cc7ff8170802b21a4076400594ee001424e8707002a00662ab80030662010c40c856d06e60dc47a8881509c6009c441890f11723d9420a8034802b00544cc400594ee005402b8005035a069c9c5855500060cc440a88191a12089c092825111ea2bbc9e480251d7e020a002c019002a015c38381e700061eec00e8041000e000c198802b00923d4440c81471f520dc42b6881500be138c32a8fe1004e220c00283d11e7e243c45c80330a12014202bc0f30b021c1c00c801503ce1eec02b801d0aae206440a825101b2010c7a88e931f52017c2718fe117ae224c54e8f3f0d2210cc0c889010a061ae200ec007128e271c4ff801d13e9014625d805080af000c00c804180ee01e44d5401994ee000c0258007002a00644cc83d90086016407880e10b7e010493a80568087010c40a405980e6000a026c0630222043c3048060803329dc00c881480970efc11a8176803300544cc83d90032010e2ab8003066220642b682510063138c09340198006007c0794015902a00646b080150002269200ac015134900761878132802b358439480150276001c00e80a6802b005409d402b800e000c19889d91286273c4e48ecd20d203ba00acd61002a1ca400e80031ac2052c2b481e7000e26540158a3312ae1d243a3867d10320dcc0918893115600c48938a288063244c0b18bcd00862d2c331827b030d00ae09989a0803b000c0a5800701be028415f817b009a05fc0c28f410892131421481e5041e11d493a801d030234e410a40159ac2079c0038015145a3424058804b0266274a00ac0030296081a003c05d102a00c400a80070092023439687430e8a206403680151331001e00a849d01261d144d580310056001c767899913364e2c314855500b2122a046c0070156056a00ac08f011a005400380fd023a024c39689a302ce449a049c0071349023e04687290062001c001809f02f2033c064816f02821abc02d842b08964a3c0a88fff24f2488c2b8408d800e00644d24083942228b2018c031102901163648856806302ac001802b000e00540188729010601140ad87430e5a206412889990aae01b2041c5a3093a18c42ef85bf024205bc06d85bd026a053405e822b0b2e1abc211815080631fec00380f2805317942f4813501b600ba00ac007015600540148031009220540ad88190e861cb43a2899900db02ac2b78119004e224c48788ab097a01b2018c49d002a04ea014c015005200c4046899f000e03f408e8083102a20643948359126205d4047802b000e205440c8251141227243728eb9067502360038015006202340b98814811b001c0018331037a205458e81031032182c2ae8113117209442e584dd110500c624e813a8053020c00a80070056000c0bc8139028a048406385e4802b))) (q (q (ReplayFast.packedGroup 5 0x25c3b986c1044a01fc00b802909e22f340454017810a008a008c009000a1afc003800302ae03d40428136801b002400286bf0006045c04b86c102750026157800580ba0024008800d093a00140038bcb026e016c0a94009802e000c006801f0022001c24e8005004a04dc0138085019e006c1e5802b0012117c893402b810a00ec0aa81071df9006e00f80110056000c006801b000a001c00b8025004e1a04016849d24ee3ea40678137010a0d3c1a8821903360394019855d271216244d2858b0c3a40fc5458a6104d200d4a00802f08aa062c3948320806b337c01d40339412281c0f48484805b001c4a7895112922c944a24017801a007c008802b003612744ca89a51f5240fc75c899b110622e400b86b10c162dfc510402b800600140208bcb004f000c002800d000e0cbc016849d026e04ac04280d3004e22a422c8054804f12741a783510476015401c8106803f004400280070006007c0128137010a2a040ab8f1d005e036c117802d04ce082409540259502048200fc011001a00043fd849d134a265481f8eb91f52220c45c8807002f001c00183311292040c4a54011803e003424e83d9002e004475c8003066220543a281271331007e0028003022e00341e18177002e17f40af80df093a007c42a825d0816046c004810702aa0524893401f8036000c006815f01ca12744cd8b1d133d006e3fd800c802f000c00683c302ee057c06f8005000e00043fd885300363d7c0ba810b0292319c0cc8847007a0adc747809d0cda005c3ba922080370034429800100060f0c0bb815f093a001400380190236050c64b87750012041c0be828b047605540a4401981be102c74782bd0332042c0428d58801b017400680050032001c05340198006001c08b8d628027006400989f6803302fc0354011804e27e2006c00d232626ac008813a8027206440a80871d250046008800d00262694075899480270044001833107b2004c4cc8819102a0944096802680270014001811707b2004400680070ad201f404c811d0262055c01281d51446252c4f0810d20763ae40404011801a00140018ecf0c1226940098c190021004e263875d051e3ffc2e084bf0fb100460908351069e03ec99e400d8276003400c8005002226ac4ca8fa90066268a008c0070006004440c8359115a04da008c7531e82060c0318015002221ac2e084e9024100364cc8003000a010400d801f00321eec0038013001a00ac32b822500f600d47d49037015200cc01b402b800e032c062802b18c219c2009c003000a010400d801f00321eec003895712ea28ec50789d9157e004c514822513da11a42c680688027) (ReplayFast.packedGroup 4 0x460028cf10012000c08b80110d01003e006849d001e155c0048003022e001c01240139542042a007c003001a00040048041000e033c00286bf0042007c0858f5f06a2491c3d48541102a1ca462787e705764002006c05d001200140078045019e00342f08cf1103220541ac872902161944557400f801e0034004868f000a1eec00d80970ee6005400e802710320dcc009402795d2001200ec0050d7e001c00181670ea621640738121005e0cbc0b54015801e001400d800d012e002400a8003000a01bc04b8009103220541ac872901ce007400286bf000e000c02d8f5f0aea22a470b40158006001435f81670ea6018c03b801510b2039c7a081891e5600bc16080e9025233fc53e40258ade016c011cbcb026d008667c8004803f001435f800301fe03d4038401b801a002406780050d7e266440c835902161944356400f8012003400780050006045c0378097008a0f641988819102a094439480e7003600c4749401b8006037c00d801d82ea042c3ec80db2001006e00180df000e3d7c00d88a90229006e00286bf00b60374010400f800a00240018117012e011406f86bf0096059c0f0875310b2053c073802f02d60074007803f021e0fc4052400d801200140068011003633c43408044803700340088009000a1afc00380030082)) (q (ReplayFast.packedGroup 2 0x1c0078045000200440048bcb0015002600780050022001c02280090d7e005c0114011801a00140228001012e000c00486bf000e037c0af83c30ff6214c0bb80111ebe042c0ba81490332319c15b823d190e0272008c0070006089464b8018801f003424e8009000a033c00780110bc2155c40c83590025) (ReplayFast.packedGroup 0 0x9ea0174001800d000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2464491 : (runProg 6 (evenMask 217) (s2464491,get4 s2464491 0) p2464491).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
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
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h27 h44 h51 h58 h61 h64 h91 h110 h123 h188
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u46 := (R u110 Z2329 110)
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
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
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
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
  have good : Claims4 f s2464491 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u123 Z3083 123),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z990,Z4123,Z990,Z990⟩,Z1629,(R u110 Z2378 110)⟩,⟨⟨Z460,Z3323,Z460,Z460⟩,(R u71 Z1142 71),(R (R Z1798 u67 67) u115 115),(R u57 Z2496 57)⟩,⟨⟨Z622,Z3645,Z622,Z622⟩,Z1387,(R u7 Z1968 7),(R Z2696 u115 115)⟩,⟨⟨(R Z789 u72 72),Z4053,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1510,Z2170,(R u51 Z2807 51)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u110 Z3204 110),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z1025 u5 5),Z4142,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1661 u161 161),Z2395⟩,⟨⟨Z513,Z3386,Z513,Z513⟩,Z1178,Z1841,Z2580⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3754,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,Z1419,(R u71 Z2004 71),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z847,(R (R Z4070 u27 27) u91 91),Z847,Z847⟩,Z1530,Z2255,Z2830⟩⟩,⟨⟨⟨Z368,(R u123 Z3255 123),Z368,Z368⟩,⟨Z1057,Z4164,Z1057,Z1057⟩,(R Z1718 u2 2),Z2419⟩,⟨⟨Z559,Z3473,Z559,Z559⟩,(R Z1210 u72 72),Z1881,(R u51 Z2648 51)⟩,⟨⟨(R u7 Z706 7),Z4018,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1451 u61 61) u157 157),Z2043,Z2766⟩,⟨⟨Z880,Z4088,Z880,Z880⟩,Z1563,Z2273,Z2875⟩⟩,⟨⟨⟨Z428,Z3306,Z428,Z428⟩,(R u70 Z1100 70),Z1746,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z578,Z3553,Z578,Z578⟩,Z1283,(R u6 Z1921 6),Z2664⟩,⟨⟨Z755,Z4036,Z755,Z755⟩,Z1486,(R u57 Z2080 57),Z2787⟩,⟨⟨(R (R (R Z948 u67 67) u91 91) u115 115),Z4105,(R (R (R Z948 u67 67) u91 91) u115 115),(R (R (R Z948 u67 67) u91 91) u115 115)⟩,(R (R Z1609 u64 64) u160 160),(R u110 Z2358 110),Z2904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u123 Z3087 123),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z995,Z4128,Z995,Z995⟩,Z1636,Z2382⟩,⟨⟨(R Z469 u66 66),Z3352,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u71 Z1150 71),(R (R Z1820 u44 44) u164 164),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R Z630 u69 69),Z3665,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1391,(R u7 Z1976 7),Z2703⟩,⟨⟨(R u1 Z798 1),Z4058,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1514,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u51 Z2811 51)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1034,Z4146,Z1034,Z1034⟩,(R (R Z1687 u105 105) u113 113),Z2401⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z3413,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,(R Z1187 u8 8),Z1848,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u70 Z676 70),Z3811,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1423 u91 91),Z2017,Z2753⟩,⟨⟨Z856,(R (R Z4075 u27 27) u91 91),Z856,Z856⟩,Z1534,Z2261,Z2840⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3291,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u6 Z1071 6),Z1724,Z2424⟩,⟨⟨Z565,Z3495,Z565,Z565⟩,(R u57 Z1223 57),Z1889,(R u51 Z2652 51)⟩,⟨⟨(R u71 Z721 71),Z4022,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1457,Z2051,Z2771⟩,⟨⟨Z889,Z4092,Z889,Z889⟩,Z1575,Z2289,(R (R Z2885 u64 64) u184 184)⟩⟩,⟨⟨⟨Z437,Z3310,Z437,Z437⟩,Z1110,(R u51 Z1754 51),(R u110 Z2465 110)⟩,⟨⟨Z592,Z3606,Z592,Z592⟩,(R (R Z1293 u58 58) u154 154),(R u110 (R u70 Z1940 70) 110),Z2684⟩,⟨⟨(R Z763 u8 8),Z4040,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1491,Z2117,Z2792⟩,⟨⟨Z952,Z4110,Z952,Z952⟩,Z1614,(R u110 Z2362 110),Z2909⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z3104 u122 122),Z141,Z141⟩,⟨Z1000,Z4132,Z1000,Z1000⟩,Z1640,Z2386⟩,⟨⟨Z478,Z3373,Z478,Z478⟩,(R u71 Z1156 71),Z1828,Z2547⟩,⟨⟨(R u6 Z638 6),Z3689,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1395,(R u71 Z1991 71),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u1 Z806 1),Z4062,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1519,(R u123 Z2206 123),Z2815⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1041,Z4151,Z1041,Z1041⟩,Z1698,Z2409⟩,⟨⟨Z538,Z3427,Z538,Z538⟩,Z1193,Z1852,(R u51 Z2600 51)⟩,⟨⟨(R u7 Z691 7),Z3818,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1428,Z2025,Z2757⟩,⟨⟨(R Z866 u2 2),Z4079,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1543,Z2265,(R Z2853 u115 115)⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3298,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u6 Z1077 6),Z1731,Z2432⟩,⟨⟨Z569,Z3505,Z569,Z569⟩,(R u57 Z1235 57),(R Z1900 u69 69),(R u51 Z2656 51)⟩,⟨⟨(R u71 Z729 71),Z4028,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1477 u89 89) u125 125),(R Z2061 u72 72),Z2779⟩,⟨⟨(R Z896 u66 66),Z4097,(R Z896 u66 66),(R Z896 u66 66)⟩,(R Z1583 u91 91),(R (R (R Z2301 u46 46) u61 61) u173 173),Z2891⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3315,(R Z446 u2 2),(R Z446 u2 2)⟩,(R u7 Z1120 7),(R Z1768 u3 3),(R u110 Z2472 110)⟩,⟨⟨(R Z602 u5 5),Z3613,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1312,(R u70 Z1947 70),Z2688⟩,⟨⟨Z772,Z4045,Z772,Z772⟩,Z1496,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2797⟩,⟨⟨(R Z976 u148 148),Z4114,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1618,(R u110 Z2367 110),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨Z187,(R (R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64) u190 190),Z187,Z187⟩,⟨Z1004,Z4137,Z1004,Z1004⟩,(R u1 Z1650 1),Z2390⟩,⟨⟨(R (R Z500 u3 3) u27 27),Z3380,(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,Z1170,Z1836,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u6 Z650 6),Z3697,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1415,(R u71 Z1999 71),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u65 Z824 65),(R (R Z4066 u27 27) u91 91),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1525,Z2250,Z2820⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u123 Z3244 123),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1051 u69 69),Z4160,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1707,Z2413⟩,⟨⟨Z554,Z3446,Z554,Z554⟩,Z1200,(R Z1874 u5 5),(R (R (R u51 Z2618 51) u59 59) u179 179)⟩,⟨⟨(R u7 Z700 7),Z3868,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1439,(R Z2035 u8 8),Z2761⟩,⟨⟨Z873,Z4083,Z873,Z873⟩,(R Z1555 u27 27),Z2269,(R Z2858 u115 115)⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3302,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u70 Z1093 70),(R Z1742 u66 66),Z2444⟩,⟨⟨Z574,Z3524,Z574,Z574⟩,Z1274,(R u6 Z1909 6),Z2660⟩,⟨⟨Z739,Z4032,Z739,Z739⟩,Z1481,(R u57 Z2072 57),Z2783⟩,⟨⟨(R u51 Z905 51),Z4101,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1587,(R u110 Z2311 110),Z2898⟩⟩,⟨⟨⟨Z453,Z3319,Z453,Z453⟩,(R u7 Z1127 7),Z1783,Z2479⟩,⟨⟨Z613,Z3639,Z613,Z613⟩,(R (R Z1320 u89 89) u122 122),Z1958,Z2692⟩,⟨⟨Z781,Z4049,Z781,Z781⟩,Z1502,(R u110 Z2156 110),Z2803⟩,⟨⟨Z985,Z4119,Z985,Z985⟩,Z1623,(R u110 Z2372 110),(R u123 (R u121 Z3028 121) 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u123 Z3084 123),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z992,Z4124,Z992,Z992⟩,Z1630,(R u110 Z2379 110)⟩,⟨⟨Z463,Z3327,Z463,Z463⟩,(R u71 Z1144 71),Z1799,(R u57 Z2497 57)⟩,⟨⟨Z625,Z3651,Z625,Z625⟩,Z1388,(R u7 Z1971 7),(R Z2697 u115 115)⟩,⟨⟨(R Z791 u72 72),Z4054,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1511,Z2181,Z2808⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z3206 u122 122) u125 125),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1027 u5 5),Z4143,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1670 65),Z2396⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3388,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,Z1181,Z1843,Z2583⟩,⟨⟨(R u70 Z670 70),Z3756,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1420,Z2005,(R Z2750 u125 125)⟩,⟨⟨Z849,(R (R Z4072 u27 27) u91 91),Z849,Z849⟩,Z1531,Z2256,Z2834⟩⟩,⟨⟨⟨(R u1 Z370 1),(R u123 Z3256 123),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1060 6),Z4165,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1720,Z2420⟩,⟨⟨Z560,Z3488,Z560,Z560⟩,(R Z1212 u72 72),Z1883,(R u51 Z2649 51)⟩,⟨⟨(R u71 Z714 71),Z4019,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1453 u61 61) u157 157),Z2045,Z2767⟩,⟨⟨Z882,Z4089,Z882,Z882⟩,Z1564,Z2274,(R (R Z2880 u64 64) u184 184)⟩⟩,⟨⟨⟨Z431,Z3307,Z431,Z431⟩,(R u70 Z1102 70),Z1748,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨Z579,Z3555,Z579,Z579⟩,Z1286,(R u6 Z1924 6),Z2665⟩,⟨⟨Z758,Z4037,Z758,Z758⟩,Z1487,(R u57 Z2081 57),Z2788⟩,⟨⟨(R (R (R Z949 u67 67) u91 91) u115 115),Z4106,(R (R (R Z949 u67 67) u91 91) u115 115),(R (R (R Z949 u67 67) u91 91) u115 115)⟩,(R (R Z1610 u64 64) u160 160),(R u110 Z2359 110),Z2906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u123 Z3088 123),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z997,Z4129,Z997,Z997⟩,Z1637,Z2383⟩,⟨⟨(R Z472 u66 66),Z3353,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u71 Z1152 71),(R (R Z1823 u44 44) u164 164),(R u57 Z2505 57)⟩,⟨⟨(R Z631 u69 69),Z3666,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1392,(R u7 Z1977 7),Z2704⟩,⟨⟨(R u1 Z800 1),Z4059,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1516,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u51 Z2812 51)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1035,Z4148,Z1035,Z1035⟩,Z1693,Z2404⟩,⟨⟨Z527,Z3415,Z527,Z527⟩,(R Z1189 u8 8),Z1849,(R Z2590 u113 113)⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3813,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,(R Z1424 u91 91),Z2019,Z2754⟩,⟨⟨Z858,(R (R Z4076 u27 27) u91 91),Z858,Z858⟩,Z1536,Z2262,Z2841⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3292,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u6 Z1073 6),Z1725,Z2429⟩,⟨⟨Z566,Z3496,Z566,Z566⟩,(R u57 Z1225 57),Z1890,(R u51 Z2653 51)⟩,⟨⟨(R u71 Z723 71),Z4024,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1462,Z2054,Z2776⟩,⟨⟨(R Z892 u66 66),Z4093,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1576,(R (R (R Z2297 u46 46) u61 61) u173 173),Z2886⟩⟩,⟨⟨⟨Z440,Z3311,Z440,Z440⟩,(R u7 Z1113 7),(R u51 Z1758 51),Z2466⟩,⟨⟨Z596,Z3608,Z596,Z596⟩,(R (R Z1294 u58 58) u154 154),(R u70 Z1941 70),Z2685⟩,⟨⟨Z768,Z4041,Z768,Z768⟩,Z1492,Z2126,Z2793⟩,⟨⟨(R Z972 u148 148),Z4111,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1615,(R u110 Z2363 110),Z2910⟩⟩⟩,⟨⟨⟨⟨Z161,Z3158,Z161,Z161⟩,⟨Z1001,Z4133,Z1001,Z1001⟩,(R u1 Z1644 1),Z2387⟩,⟨⟨Z481,Z3375,Z481,Z481⟩,Z1158,Z1830,Z2560⟩,⟨⟨(R u6 Z641 6),Z3690,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1412,(R u71 Z1993 71),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u1 Z808 1),(R (R Z4063 u27 27) u91 91),(R u1 Z808 1),(R u1 Z808 1)⟩,Z1520,Z2214,(R u51 Z2817 51)⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R (R Z3237 u59 59) u61 61) u191 191),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1043,Z4152,Z1043,Z1043⟩,Z1701,Z2410⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3441,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1194,Z1860,(R u51 Z2606 51)⟩,⟨⟨(R u7 Z694 7),Z3823,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1430,Z2028,Z2758⟩,⟨⟨(R Z868 u2 2),Z4080,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1544,Z2266,(R Z2854 u115 115)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3299,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1086 70),Z1733,Z2433⟩,⟨⟨Z570,Z3517,Z570,Z570⟩,(R Z1237 u27 27),(R Z1901 u69 69),(R u51 Z2657 51)⟩,⟨⟨(R u71 Z730 71),Z4029,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1478 u125 125),(R Z2063 u72 72),Z2780⟩,⟨⟨Z898,Z4098,Z898,Z898⟩,Z1584,(R (R Z2302 u61 61) u173 173),Z2892⟩⟩,⟨⟨⟨Z448,Z3316,Z448,Z448⟩,(R u7 Z1122 7),Z1773,(R u110 Z2473 110)⟩,⟨⟨Z609,Z3632,Z609,Z609⟩,(R (R Z1317 u89 89) u122 122),(R u110 (R u70 Z1949 70) 110),Z2689⟩,⟨⟨Z775,Z4046,Z775,Z775⟩,Z1497,(R (R (R Z2142 u46 46) u58 58) u170 170),Z2800⟩,⟨⟨(R Z977 u148 148),Z4115,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1619,(R u110 Z2368 110),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z1013,Z4138,Z1013,Z1013⟩,(R u1 Z1653 1),Z2392⟩,⟨⟨Z501,Z3382,Z501,Z501⟩,Z1172,Z1837,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u70 Z661 70),Z3703,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1416,(R u71 Z2000 71),Z2736⟩,⟨⟨(R u65 Z830 65),(R (R Z4067 u27 27) u91 91),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1526,Z2251,Z2821⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3245,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1053 u69 69),Z4161,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1710,Z2415⟩,⟨⟨Z555,Z3469,Z555,Z555⟩,Z1202,(R Z1875 u5 5),(R (R (R u51 Z2619 51) u59 59) u179 179)⟩,⟨⟨(R u7 Z701 7),Z4015,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1440,Z2038,Z2762⟩,⟨⟨Z875,Z4085,Z875,Z875⟩,(R Z1557 u27 27),Z2270,Z2859⟩⟩,⟨⟨⟨Z421,Z3303,Z421,Z421⟩,(R u70 Z1095 70),(R Z1743 u66 66),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨Z575,Z3545,Z575,Z575⟩,Z1275,(R u6 Z1912 6),Z2661⟩,⟨⟨Z746,(R (R Z4033 u27 27) u91 91),Z746,Z746⟩,Z1482,(R u57 Z2074 57),Z2784⟩,⟨⟨(R u51 Z911 51),Z4102,(R u51 Z911 51),(R u51 Z911 51)⟩,Z1590,(R (R Z2328 u105 105) u125 125),Z2901⟩⟩,⟨⟨⟨Z454,Z3320,Z454,Z454⟩,(R u7 Z1129 7),(R (R Z1795 u67 67) u115 115),Z2486⟩,⟨⟨Z616,Z3641,Z616,Z616⟩,(R Z1321 u122 122),(R u7 Z1962 7),Z2693⟩,⟨⟨Z784,Z4050,Z784,Z784⟩,Z1506,Z2158,Z2804⟩,⟨⟨Z986,Z4120,Z986,Z986⟩,Z1624,(R u110 Z2374 110),(R u123 (R u121 Z3037 121) 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u123 Z3085 123),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z993,Z4125,Z993,Z993⟩,Z1634,(R u110 Z2380 110)⟩,⟨⟨Z466,Z3328,Z466,Z466⟩,(R u71 Z1146 71),Z1800,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R Z627 u69 69),Z3661,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1389,(R u7 Z1973 7),(R Z2698 u115 115)⟩,⟨⟨Z792,Z4055,Z792,Z792⟩,Z1512,Z2188,Z2809⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3211,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1031,Z4144,Z1031,Z1031⟩,(R u65 Z1673 65),Z2398⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z3390,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,(R Z1184 u8 8),Z1846,Z2586⟩,⟨⟨(R u70 Z673 70),Z3757,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1421,Z2011,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z850,(R (R Z4073 u27 27) u91 91),Z850,Z850⟩,Z1532,Z2258,Z2835⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3257,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1063 6),Z4166,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1721,Z2421⟩,⟨⟨Z561,Z3489,Z561,Z561⟩,(R Z1213 u72 72),Z1884,(R u51 Z2650 51)⟩,⟨⟨(R u71 Z717 71),Z4020,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1454 u61 61) u157 157),Z2048,Z2768⟩,⟨⟨Z884,Z4090,Z884,Z884⟩,Z1569,Z2275,(R (R Z2881 u64 64) u184 184)⟩⟩,⟨⟨⟨Z433,Z3308,Z433,Z433⟩,(R u70 Z1103 70),(R u51 Z1749 51),(R u110 Z2463 110)⟩,⟨⟨Z580,Z3598,Z580,Z580⟩,(R (R Z1291 u58 58) u154 154),(R u70 Z1935 70),Z2666⟩,⟨⟨(R Z760 u8 8),Z4038,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1488,(R u57 Z2083 57),Z2790⟩,⟨⟨(R (R (R Z950 u67 67) u91 91) u115 115),Z4108,(R (R (R Z950 u67 67) u91 91) u115 115),(R (R (R Z950 u67 67) u91 91) u115 115)⟩,(R (R Z1612 u64 64) u160 160),(R u110 Z2360 110),Z2907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3096,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z998,Z4130,Z998,Z998⟩,Z1638,Z2384⟩,⟨⟨(R Z473 u66 66),Z3359,(R Z473 u66 66),(R Z473 u66 66)⟩,(R u71 Z1153 71),(R (R Z1824 u44 44) u164 164),(R u57 Z2506 57)⟩,⟨⟨Z633,Z3668,Z633,Z633⟩,Z1393,(R u7 Z1978 7),Z2706⟩,⟨⟨(R u1 Z802 1),Z4060,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1517,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u51 Z2813 51)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1037,Z4149,Z1037,Z1037⟩,Z1695,Z2406⟩,⟨⟨Z528,Z3417,Z528,Z528⟩,Z1190,Z1850,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3816,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,(R Z1425 u91 91),Z2022,Z2755⟩,⟨⟨Z860,Z4077,Z860,Z860⟩,Z1537,Z2263,Z2846⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3293,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u6 Z1074 6),Z1727,Z2430⟩,⟨⟨Z567,Z3498,Z567,Z567⟩,(R u57 Z1226 57),Z1892,(R u51 Z2654 51)⟩,⟨⟨(R u71 Z726 71),Z4025,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1468,(R Z2059 u72 72),Z2777⟩,⟨⟨(R Z894 u66 66),Z4094,(R Z894 u66 66),(R Z894 u66 66)⟩,(R Z1581 u91 91),(R (R (R Z2299 u46 46) u61 61) u173 173),Z2889⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3312,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u7 Z1116 7),(R u51 Z1760 51),Z2470⟩,⟨⟨Z599,Z3610,Z599,Z599⟩,(R (R Z1295 u58 58) u154 154),(R u70 Z1944 70),Z2686⟩,⟨⟨Z769,Z4043,Z769,Z769⟩,Z1493,(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z2794⟩,⟨⟨(R Z973 u148 148),Z4112,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1616,(R u110 Z2365 110),Z2911⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64) u190 190),(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z1002,Z4135,Z1002,Z1002⟩,(R u1 Z1647 1),Z2388⟩,⟨⟨Z487,Z3376,Z487,Z487⟩,Z1163,Z1831,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u6 Z644 6),Z3691,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1413,(R u71 Z1994 71),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R Z814 u145 145),(R (R Z4064 u27 27) u91 91),(R Z814 u145 145),(R Z814 u145 145)⟩,Z1522,(R u123 Z2216 123),(R u51 Z2818 51)⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u123 Z3242 123),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1045,Z4158,Z1045,Z1045⟩,Z1704,Z2411⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3443,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1196,Z1866,(R (R (R u51 Z2615 51) u59 59) u179 179)⟩,⟨⟨(R u7 Z695 7),Z3854,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1431,(R Z2033 u8 8),Z2759⟩,⟨⟨(R Z870 u2 2),Z4081,(R Z870 u2 2),(R Z870 u2 2)⟩,Z1549,Z2267,(R Z2855 u115 115)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3300,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1089 70),Z1736,Z2434⟩,⟨⟨Z572,Z3519,Z572,Z572⟩,Z1269,(R Z1902 u69 69),Z2658⟩,⟨⟨(R u71 Z732 71),Z4030,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1479 u89 89) u125 125),(R u57 Z2067 57),Z2781⟩,⟨⟨Z899,Z4099,Z899,Z899⟩,(R Z1585 u91 91),(R u110 Z2304 110),Z2896⟩⟩,⟨⟨⟨Z450,Z3317,Z450,Z450⟩,(R u7 Z1124 7),Z1774,(R u110 Z2475 110)⟩,⟨⟨Z610,Z3633,Z610,Z610⟩,(R (R Z1318 u89 89) u122 122),(R u70 Z1950 70),Z2690⟩,⟨⟨Z777,Z4047,Z777,Z777⟩,Z1499,(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),Z2801⟩,⟨⟨Z978,Z4116,Z978,Z978⟩,Z1620,(R u110 Z2369 110),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u110 Z3198 110),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z1019,Z4139,Z1019,Z1019⟩,(R u1 Z1655 1),Z2393⟩,⟨⟨Z504,Z3384,Z504,Z504⟩,Z1174,Z1838,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u70 Z664 70),Z3750,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1417,(R u71 Z2002 71),Z2742⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R (R Z4068 u27 27) u91 91),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1528,Z2253,(R u51 Z2823 51)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3246,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1055 u69 69),Z4162,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R Z1715 u2 2),Z2416⟩,⟨⟨Z556,Z3470,Z556,Z556⟩,Z1204,(R Z1876 u5 5),(R (R (R u51 Z2620 51) u59 59) u179 179)⟩,⟨⟨(R u7 Z703 7),Z4016,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1445,Z2040,Z2764⟩,⟨⟨Z876,Z4086,Z876,Z876⟩,(R Z1560 u27 27),Z2271,Z2862⟩⟩,⟨⟨⟨Z424,Z3304,Z424,Z424⟩,(R u70 Z1097 70),(R Z1744 u66 66),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨Z576,Z3546,Z576,Z576⟩,Z1277,(R u6 Z1915 6),Z2662⟩,⟨⟨Z749,Z4034,Z749,Z749⟩,Z1483,(R u57 Z2076 57),Z2785⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z4103,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1595,(R u110 Z2356 110),Z2902⟩⟩,⟨⟨⟨Z457,Z3321,Z457,Z457⟩,(R u7 Z1130 7),(R (R Z1796 u67 67) u115 115),(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z618,Z3642,Z618,Z618⟩,Z1375,(R u7 Z1965 7),(R Z2694 u115 115)⟩,⟨⟨(R Z786 u72 72),Z4051,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1508,(R u110 Z2161 110),Z2805⟩,⟨⟨Z987,Z4121,Z987,Z987⟩,Z1627,(R u110 Z2376 110),(R u123 (R (R Z3050 u91 91) u115 115) 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u123 Z3086 123),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z994,Z4127,Z994,Z994⟩,Z1635,(R u110 Z2381 110)⟩,⟨⟨(R Z468 u66 66),Z3351,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u71 Z1148 71),Z1806,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R Z628 u69 69),Z3663,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1390,(R u7 Z1974 7),Z2700⟩,⟨⟨(R u1 Z795 1),Z4056,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1513,(R (R (R Z2191 u44 44) u59 59) u171 171),Z2810⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3231,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z1032,Z4145,Z1032,Z1032⟩,(R u65 Z1679 65),Z2399⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z3412,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,(R Z1186 u8 8),Z1847,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3810,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,(R Z1422 u91 91),Z2016,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z854,(R (R Z4074 u27 27) u91 91),Z854,Z854⟩,Z1533,Z2260,Z2836⟩⟩,⟨⟨⟨(R u1 Z376 1),(R Z3261 u125 125),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1069 6),Z4167,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1722,Z2422⟩,⟨⟨Z564,Z3491,Z564,Z564⟩,(R Z1214 u72 72),Z1886,(R u51 Z2651 51)⟩,⟨⟨(R u71 Z720 71),Z4021,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1456,Z2049,Z2770⟩,⟨⟨Z886,Z4091,Z886,Z886⟩,Z1570,Z2276,(R (R Z2884 u64 64) u184 184)⟩⟩,⟨⟨⟨Z434,Z3309,Z434,Z434⟩,Z1105,(R u51 Z1752 51),(R u110 Z2464 110)⟩,⟨⟨Z590,Z3602,Z590,Z590⟩,(R (R Z1292 u58 58) u154 154),(R u70 Z1938 70),Z2667⟩,⟨⟨(R Z761 u8 8),Z4039,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1490,Z2086,Z2791⟩,⟨⟨Z951,Z4109,Z951,Z951⟩,(R (R Z1613 u64 64) u160 160),(R u110 Z2361 110),Z2908⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3098,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z999,Z4131,Z999,Z999⟩,Z1639,Z2385⟩,⟨⟨Z474,Z3372,Z474,Z474⟩,(R u71 Z1155 71),(R (R Z1825 u44 44) u164 164),Z2541⟩,⟨⟨(R u6 Z635 6),Z3670,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1394,(R u71 Z1988 71),Z2712⟩,⟨⟨(R u1 Z804 1),Z4061,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1518,(R u123 Z2204 123),Z2814⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1039,Z4150,Z1039,Z1039⟩,Z1696,Z2408⟩,⟨⟨Z532,Z3425,Z532,Z532⟩,Z1191,Z1851,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z686,Z3817,Z686,Z686⟩,(R Z1426 u91 91),Z2023,Z2756⟩,⟨⟨Z863,Z4078,Z863,Z863⟩,Z1538,Z2264,Z2847⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3294,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u6 Z1076 6),Z1730,Z2431⟩,⟨⟨Z568,Z3501,Z568,Z568⟩,(R u57 Z1234 57),Z1895,(R u51 Z2655 51)⟩,⟨⟨(R u71 Z727 71),Z4027,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1476 u89 89) u125 125),(R Z2060 u72 72),Z2778⟩,⟨⟨(R Z895 u66 66),Z4095,(R Z895 u66 66),(R Z895 u66 66)⟩,(R Z1582 u91 91),(R (R (R Z2300 u46 46) u61 61) u173 173),Z2890⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3313,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u7 Z1118 7),(R u51 Z1763 51),Z2471⟩,⟨⟨(R Z601 u5 5),Z3611,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1309,(R u110 (R u70 Z1946 70) 110),Z2687⟩,⟨⟨Z771,Z4044,Z771,Z771⟩,Z1494,(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),Z2796⟩,⟨⟨(R Z975 u148 148),Z4113,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1617,(R u110 Z2366 110),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z1003,Z4136,Z1003,Z1003⟩,(R u1 Z1649 1),Z2389⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z3378,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,Z1168,Z1833,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u6 Z647 6),Z3696,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1414,(R u71 Z1997 71),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R u65 Z821 65),(R (R Z4065 u27 27) u91 91),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1523,(R Z2218 u105 105),(R u51 Z2819 51)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u123 Z3243 123),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1048,Z4159,Z1048,Z1048⟩,Z1705,Z2412⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3445,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1198,Z1869,(R (R (R u51 Z2616 51) u59 59) u179 179)⟩,⟨⟨(R u7 Z697 7),Z3866,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1434,(R Z2034 u8 8),Z2760⟩,⟨⟨Z872,Z4082,Z872,Z872⟩,Z1550,Z2268,(R Z2857 u115 115)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3301,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u70 Z1091 70),(R Z1741 u66 66),Z2435⟩,⟨⟨Z573,Z3522,Z573,Z573⟩,Z1271,Z1905,Z2659⟩,⟨⟨Z735,Z4031,Z735,Z735⟩,(R (R Z1480 u89 89) u125 125),(R u57 Z2070 57),Z2782⟩,⟨⟨(R u51 Z902 51),Z4100,(R u51 Z902 51),(R u51 Z902 51)⟩,(R Z1586 u91 91),(R u110 Z2306 110),Z2897⟩⟩,⟨⟨⟨Z451,Z3318,Z451,Z451⟩,(R u7 Z1126 7),Z1777,(R u110 Z2476 110)⟩,⟨⟨Z612,Z3635,Z612,Z612⟩,(R (R Z1319 u89 89) u122 122),(R u110 (R u70 Z1951 70) 110),Z2691⟩,⟨⟨Z778,(R (R Z4048 u27 27) u91 91),Z778,Z778⟩,Z1500,(R u110 Z2154 110),Z2802⟩,⟨⟨Z981,Z4118,Z981,Z981⟩,Z1622,(R u110 Z2371 110),(R u123 (R u121 Z3026 121) 123)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u110 Z3200 110),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z1022,Z4140,Z1022,Z1022⟩,(R u1 Z1656 1),Z2394⟩,⟨⟨Z507,Z3385,Z507,Z507⟩,Z1176,Z1839,Z2579⟩,⟨⟨(R u70 Z667 70),Z3752,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1418,(R u71 Z2003 71),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z845,(R (R Z4069 u27 27) u91 91),Z845,Z845⟩,Z1529,Z2254,(R u51 Z2824 51)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u123 Z3254 123),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R Z1056 u69 69),Z4163,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1716 u2 2),Z2418⟩,⟨⟨Z557,Z3472,Z557,Z557⟩,Z1207,Z1879,Z2647⟩,⟨⟨(R u7 Z704 7),(R (R Z4017 u27 27) u91 91),(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1450 u61 61) u157 157),Z2042,Z2765⟩,⟨⟨Z878,Z4087,Z878,Z878⟩,Z1562,Z2272,Z2863⟩⟩,⟨⟨⟨Z425,Z3305,Z425,Z425⟩,(R u70 Z1099 70),(R Z1745 u66 66),(R (R (R Z2459 u46 46) u64 64) u176 176)⟩,⟨⟨Z577,Z3550,Z577,Z577⟩,Z1280,(R u6 Z1918 6),Z2663⟩,⟨⟨Z752,Z4035,Z752,Z752⟩,Z1485,(R u57 Z2078 57),Z2786⟩,⟨⟨Z925,Z4104,Z925,Z925⟩,Z1601,(R u110 Z2357 110),Z2903⟩⟩,⟨⟨⟨Z459,Z3322,Z459,Z459⟩,(R u71 Z1139 71),(R (R Z1797 u67 67) u115 115),(R u57 Z2493 57)⟩,⟨⟨Z619,Z3644,Z619,Z619⟩,Z1386,(R u7 Z1967 7),(R Z2695 u115 115)⟩,⟨⟨(R Z787 u72 72),Z4052,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1509,(R (R Z2167 u105 105) u122 122),Z2806⟩,⟨⟨Z989,Z4122,Z989,Z989⟩,Z1628,(R u110 Z2377 110),Z3052⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2464491 ok2464491)

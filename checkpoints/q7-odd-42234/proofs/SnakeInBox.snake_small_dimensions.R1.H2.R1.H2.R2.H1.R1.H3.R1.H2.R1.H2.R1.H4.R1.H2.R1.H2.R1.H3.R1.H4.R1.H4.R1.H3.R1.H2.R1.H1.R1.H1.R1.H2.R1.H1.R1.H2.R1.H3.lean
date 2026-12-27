import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2155663 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3277079) (lf 286725) (lf 286725)) (node (lf 128655344124075) (lf 102266795671606) (lf 128655344124075) (lf 128655344124075)) (lf 125908377215173) (lf 15101305049)) (node (node (lf 46732801155093) (lf 3408201) (lf 46732801155093) (lf 46732801155093)) (node (lf 1387141674337476644) (lf 125358956118106) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 14027432139) (lf 136905372803241)) (node (node (lf 1286173) (lf 3187075) (lf 1286173) (lf 1286173)) (lf 7084382990303170461848) (lf 990909030104334484) (lf 140203773485263)) (node (node (lf 88253503491431971867082756) (lf 14228267092) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 106115691405471) (lf 53332555767837) (lf 2089087))) (node (node (node (lf 110512261243017) (lf 3326245) (lf 110512261243017) (lf 110512261243017)) (node (lf 15906218149) (lf 117660227125306) (lf 15906218149) (lf 15906218149)) (lf 14430101703) (lf 130307766132963)) (node (node (lf 47830836387863) (lf 3359063) (lf 47830836387863) (lf 47830836387863)) (node (lf 31339772698647) (lf 139653278580836) (lf 31339772698647) (lf 31339772698647)) (lf 7449731143) (lf 1071986469458493610)) (node (node (lf 14832607389) (lf 12080021509) (lf 14832607389) (lf 14832607389)) (lf 855787295844221098) (lf 9076798002144061571222) (lf 13577312605488510795824)) (node (node (lf 30239724199971) (lf 2031761) (lf 30239724199971) (lf 30239724199971)) (lf 9371810785588483047582) (lf 14832803997) (lf 17114800321))) (node (node (node (lf 1679533) (lf 3391797) (lf 1679533) (lf 1679533)) (node (lf 16040468655) (lf 128655746220096) (lf 16040468655) (lf 16040468655)) (lf 128106595147913) (lf 196819964190758)) (node (node (lf 18143619751945) (lf 3490145) (lf 18143619751945) (lf 18143619751945)) (lf 9076653869361651826838) (lf 53331750395977) (lf 130307900350669)) (node (node (lf 12819095703) (lf 10200743943) (lf 12819095703) (lf 12819095703)) (lf 106115557187757) (lf 119311307448473) (lf 17114800375)) (node (node (lf 10920724719606218145828) (lf 131951596797976) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 12953575601) (lf 69825364418591) (lf 3326211))) (node (node (node (lf 270353) (lf 3350935) (lf 270353) (lf 270353)) (node (lf 91882494582086001678942224) (lf 123159530176596) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 14698520779) (lf 132506789404901)) (node (node (lf 6789122479188201341064) (lf 3391851) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614297269) (lf 14698602707) (lf 69826572574799)) (node (node (lf 123705863938201) (lf 17046683655) (lf 123705863938201) (lf 123705863938201)) (lf 1564735) (lf 121510733439179) (lf 16712016089)) (node (node (lf 8560118009301034123428) (lf 16644374568) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1613893) (lf 8265145767599913156766) (lf 3293453)))) (node (node (node (node (lf 172037) (lf 3473689) (lf 172037) (lf 172037)) (node (lf 7315267629) (lf 117659958689846) (lf 7315267629) (lf 7315267629)) (lf 47834058006599) (lf 15504023779)) (node (node (lf 99516339658901) (lf 3539273) (lf 99516339658901) (lf 99516339658901)) (node (lf 11363464596172608667668) (lf 16644784218) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14027432133) (lf 9150666052579048063144)) (node (node (lf 4093878293) (lf 3309947) (lf 4093878293) (lf 4093878293)) (lf 9150449853405299277976) (lf 188022797295686) (lf 9372026984762366017742)) (node (node (lf 125906229469349) (lf 14630920282) (lf 125906229469349) (lf 125906229469349)) (lf 140200686117047) (lf 123709890977997) (lf 17114783983))) (node (node (node (lf 237585) (lf 3408169) (lf 237585) (lf 237585)) (node (lf 3288719399) (lf 126456320278586) (lf 3288719399) (lf 3288719399)) (lf 1035945575865450695) (lf 130307766132933)) (node (node (lf 47832447049751) (lf 3490135) (lf 47832447049751) (lf 47832447049751)) (node (lf 1396149973103861782) (lf 139653412798566) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 14966989007) (lf 62129722712165)) (node (node (lf 6375612447) (lf 13422362629) (lf 6375612447) (lf 6375612447)) (lf 855786745484361882) (lf 123709622509781) (lf 16175194345)) (node (node (lf 88858040197222780681601030) (lf 98966247473176) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 35738356260897) (lf 53332690034767) (lf 2040001))) (node (node (node (lf 647185) (lf 3522869) (lf 647185) (lf 647185)) (node (lf 12819226791) (lf 116561655005256) (lf 12819226791) (lf 12819226791)) (lf 128107668971721) (lf 135805726957799)) (node (node (lf 10330428900450345598984) (lf 3391845) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 31339772813353) (lf 101553310987325458780586000) (lf 16175177957)) (node (node (lf 1318945) (lf 12482723847) (lf 1318945) (lf 1318945)) (lf 103916399665309) (lf 136904298930329) (lf 17114783975)) (node (node (lf 10920724719606218129416) (lf 100066832859176) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 12953460897) (lf 123710025195679) (lf 3482023))) (node (node (node (lf 1319057) (lf 3473729) (lf 1319057) (lf 1319057)) (node (lf 106114751766697) (lf 131955623329876) (lf 106114751766697) (lf 106114751766697)) (lf 15772278987) (lf 136905372803303)) (node (node (lf 7969822190145161576584) (lf 3342701) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101717107875993) (lf 51132995510293) (lf 69826438291535)) (node (node (lf 2617548835) (lf 11275477032) (lf 2617548835) (lf 2617548835)) (lf 69823350956091) (lf 999920078253867210) (lf 1121531562716496056)) (node (node (lf 8560118009301034107016) (lf 105565196386356) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 55531042086981) (lf 1843297) (lf 3244303)))) (node (node (node (node (lf 188423) (lf 3195163) (lf 188423) (lf 188423)) (node (lf 11879686315) (lf 126456051843126) (lf 11879686315) (lf 11879686315)) (lf 12027736546106405347334) (lf 1892579)) (node (node (lf 98966516727957) (lf 3178833) (lf 98966516727957) (lf 98966516727957)) (node (lf 103916265447589) (lf 128657893703776) (lf 103916265447589) (lf 103916265447589)) (lf 15906480325) (lf 1925227)) (node (node (lf 10537361557) (lf 3408255) (lf 10537361557) (lf 10537361557)) (lf 105016045559963) (lf 1540282755446259734) (lf 9372026984762097385646)) (node (node (lf 125356406538405) (lf 15302008932) (lf 125356406538405) (lf 125356406538405)) (lf 140200551866551) (lf 14832853205) (lf 17114718399))) (node (node (node (lf 630813) (lf 3522857) (lf 630813) (lf 630813)) (node (lf 4228243499) (lf 139650460008506) (lf 4228243499) (lf 4228243499)) (lf 1477224663142154308) (lf 1062977070778040516)) (node (node (lf 118208171548823) (lf 3440987) (lf 118208171548823) (lf 118208171548823)) (node (lf 135802505339063) (lf 16644964464) (lf 135802505339063) (lf 135802505339063)) (lf 16040714443) (lf 59930565189677)) (node (node (lf 6375858207) (lf 15033171973) (lf 6375858207) (lf 6375858207)) (lf 35738222026781) (lf 123709622509769) (lf 8892402629997261095088)) (node (node (lf 127005875364007) (lf 109961363914776) (lf 127005875364007) (lf 127005875364007)) (lf 35737953509409) (lf 69825498701911) (lf 16712081601))) (node (node (node (lf 1433745) (lf 3473719) (lf 1433745) (lf 1433745)) (node (lf 1450033) (lf 125357748158536) (lf 1450033) (lf 1450033)) (lf 8560262138234951729288) (lf 135805726941351)) (node (node (lf 119307280507029) (lf 3539301) (lf 119307280507029) (lf 119307280507029)) (lf 31339772715033) (lf 123709085556937) (lf 15906676909)) (node (node (lf 35736342732825) (lf 14362001415) (lf 35736342732825) (lf 35736342732825)) (lf 106115557138605) (lf 9150593986187843240088) (lf 16577781943)) (node (node (lf 101716168335497) (lf 116559507521576) (lf 101716168335497) (lf 101716168335497)) (lf 1728709) (lf 122610245099727) (lf 3178761))) (node (node (node (lf 1812127763) (lf 3178821) (lf 1812127763) (lf 1812127763)) (node (lf 8855301943827363070096) (lf 123159664394326) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 1679437) (lf 136904835915945)) (node (node (lf 10404369013426501156891) (lf 3408241) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 106115288703129) (lf 1531274456545656852) (lf 140203907735787)) (node (node (lf 29139809902627) (lf 12215001142) (lf 29139809902627) (lf 29139809902627)) (lf 69823350956079) (lf 999919527894007962) (lf 876635)) (node (node (lf 10994736881380318609451) (lf 119858847760436) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 13758963909) (lf 53332555735073) (lf 3391763)))) (node (node (node (node (lf 40134926082057) (lf 3391779) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879686309) (lf 139650191573046) (lf 11879686309) (lf 11879686309)) (lf 15503794375) (lf 195720318328900)) (node (node (lf 1237015) (lf 3424597) (lf 1237015) (lf 1237015)) (node (lf 828761849185206420) (lf 126459138850916) (lf 828761849185206420) (lf 828761849185206420)) (lf 5436465223) (lf 130307900334251)) (node (node (lf 12684894365) (lf 3539327) (lf 12684894365) (lf 12684894365)) (lf 105015911276715) (lf 122609976631447) (lf 62129856716849)) (node (node (lf 56627600613411) (lf 15704662122) (lf 56627600613411) (lf 56627600613411)) (lf 140200551833759) (lf 123709890928845) (lf 2089201))) (node (node (node (lf 1417361) (lf 3457327) (lf 1417361) (lf 1417361)) (node (lf 91277957943850287122169894) (lf 119859653066816) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 128106595147973) (lf 1062977070777794724)) (node (node (lf 117658348617879) (lf 3375457) (lf 117658348617879) (lf 117658348617879)) (lf 7010591510958326464662) (lf 8781650092566125297862) (lf 13429720636300764741676)) (node (node (lf 14966595743) (lf 16107044869) (lf 14966595743) (lf 14966595743)) (lf 35738221977629) (lf 123709622493385) (lf 1859795)) (node (node (lf 126456052433063) (lf 123155503644696) (lf 126456052433063) (lf 126456052433063)) (lf 11806208975238779502624) (lf 52232909938767) (lf 3195139))) (node (node (node (lf 1695919) (lf 3195197) (lf 1695919) (lf 1695919)) (node (lf 62125695672361) (lf 16644636744) (lf 62125695672361) (lf 62125695672361)) (lf 1486237360290627659) (lf 8781695141208057757862)) (node (node (lf 119309428007063) (lf 3457383) (lf 119309428007063) (lf 119309428007063)) (lf 35737953443865) (lf 8855446076609772716176) (lf 69826572574827)) (node (node (lf 87045020344130017658339344) (lf 15435874311) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 12953559197) (lf 12765570287955624935450) (lf 16712130777)) (node (node (lf 128105521160357) (lf 125355600674856) (lf 128105521160357) (lf 128105521160357)) (lf 1859783) (lf 140202699612319) (lf 3178765))) (node (node (node (lf 46730922074131) (lf 3211591) (lf 46730922074131) (lf 46730922074131)) (node (lf 102266796671155) (lf 131955757547606) (lf 102266796671155) (lf 102266796671155)) (lf 7315529805) (lf 136904835899593)) (node (node (lf 120409073901723) (lf 3506545) (lf 120409073901723) (lf 120409073901723)) (lf 136901614280857) (lf 990910679573217476) (lf 140203907735759)) (node (node (lf 29140078370853) (lf 12886089792) (lf 29140078370853) (lf 29140078370853)) (lf 69823216672799) (lf 53332555816989) (lf 1941725)) (node (node (lf 129205167055019) (lf 128654940913716) (lf 129205167055019) (lf 129205167055019)) (lf 15369609413) (lf 1585320401457250336) (lf 3277077))))) (node (node (node (node (node (lf 286739) (lf 3375385) (lf 286739) (lf 286739)) (node (lf 1417261) (lf 105565330604086) (lf 1417261) (lf 1417261)) (lf 125908377247941) (lf 15101304993)) (node (node (lf 46732801187861) (lf 3424585) (lf 46732801187861) (lf 46732801187861)) (node (lf 1387141674337476628) (lf 126458467762266) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 13758980293) (lf 132506789159081)) (node (node (lf 2214830101) (lf 3195259) (lf 2214830101) (lf 2214830101)) (lf 9150449853405433594024) (lf 990910679573102740) (lf 140203773485231)) (node (node (lf 88255274378863047984037892) (lf 14362001425) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 140200686117051) (lf 12839366271999406604316) (lf 8523604031))) (node (node (node (lf 92369178460297) (lf 3227943) (lf 92369178460297) (lf 92369178460297)) (node (lf 15906349229) (lf 119859250413626) (lf 15906349229) (lf 15906349229)) (lf 15503843527) (lf 128108474425541)) (node (node (lf 47832447000599) (lf 3408215) (lf 47832447000599) (lf 47832447000599)) (node (lf 34638307581975) (lf 128658296356966) (lf 34638307581975) (lf 34638307581975)) (lf 7449862223) (lf 1062978719843958954)) (node (node (lf 8117414157133615939732) (lf 12214255621) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 855787295844221082) (lf 9076770979996205891734) (lf 13577312605488510795824)) (node (node (lf 56628003266595) (lf 17046683665) (lf 56628003266595) (lf 56628003266595)) (lf 9371806279240076607646) (lf 8265136760400524181660) (lf 17114734785))) (node (node (node (lf 112161730035856) (lf 3424565) (lf 112161730035856) (lf 112161730035856)) (node (lf 11745452199) (lf 131954281152576) (lf 11745452199) (lf 11745452199)) (lf 128107132035269) (lf 196819494158374)) (node (node (lf 10330320810210796666888) (lf 3514795) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 9076653868811560468630) (lf 62127843418185) (lf 130307900350637)) (node (node (lf 14966579351) (lf 11274616839) (lf 14966579351) (lf 14966579351)) (lf 106115557187741) (lf 136903762026649) (lf 16712130791)) (node (node (lf 10920688686960707141640) (lf 16644243480) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 12953575585) (lf 123710025195735) (lf 3350935))) (node (node (node (lf 401425) (lf 3375425) (lf 401425) (lf 401425)) (node (lf 97318524526761) (lf 125358553464916) (lf 97318524526761) (lf 97318524526761)) (lf 15772262603) (lf 136904835916005)) (node (node (lf 7969714099905612644488) (lf 3441003) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115288719529) (lf 1761491) (lf 69826572574767)) (node (node (lf 123708011454617) (lf 10200743953) (lf 123708011454617) (lf 123708011454617)) (lf 35738356244535) (lf 121510733439131) (lf 16712016057)) (node (node (lf 8560081976655523119240) (lf 139649252048936) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 46734412161093) (lf 9371954918371161194654) (lf 3326221)))) (node (node (node (node (lf 303109) (lf 3490073) (lf 303109) (lf 303109)) (node (lf 4094009381) (lf 119858981978166) (lf 4094009381) (lf 4094009381)) (lf 56630151028807) (lf 15772459235)) (node (node (lf 117108525703317) (lf 3162443) (lf 117108525703317) (lf 117108525703317)) (node (lf 103915996995749) (lf 139652607492186) (lf 103915996995749) (lf 103915996995749)) (lf 14832771277) (lf 8855486620552901755048)) (node (node (lf 6241361941) (lf 3416479) (lf 6241361941) (lf 6241361941)) (lf 1531963) (lf 1540282755446259734) (lf 9372026984762366017710)) (node (node (lf 125906229502117) (lf 15033171985) (lf 125906229502117) (lf 125906229502117)) (lf 140200686117039) (lf 15101305051) (lf 17114783967))) (node (node (node (lf 368657) (lf 3424553) (lf 368657) (lf 368657)) (node (lf 4228259887) (lf 128655343566906) (lf 4228259887) (lf 4228259887)) (lf 1646665) (lf 130307766132901)) (node (node (lf 84022336846697872777953286) (lf 3539287) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1396146674501730326) (lf 131957099724906) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 16040730831) (lf 62129722712141)) (node (node (lf 4228112411) (lf 14227767301) (lf 4228112411) (lf 4228112411)) (lf 1548349) (lf 119311441764553) (lf 16175177961)) (node (node (lf 100617059377319) (lf 100065759117336) (lf 100617059377319) (lf 100617059377319)) (lf 35738356228145) (lf 69825498701915) (lf 1974497))) (node (node (node (lf 385055) (lf 3359031) (lf 385055) (lf 385055)) (node (lf 16040452263) (lf 117661166649416) (lf 16040452263) (lf 16040452263)) (lf 8560262142083443769540) (lf 131407277777095)) (node (node (lf 10330428900450345582600) (lf 3424613) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 31339772813337) (lf 101553901283135817486237712) (lf 16175177933)) (node (node (lf 35736342749209) (lf 12885426183) (lf 35736342749209) (lf 35736342749209)) (lf 12685107381) (lf 136903761928345) (lf 17114783959)) (node (node (lf 97318121824421) (lf 102265856147496) (lf 97318121824421) (lf 97318121824421)) (lf 7121298999747529801888) (lf 123710025162959) (lf 3514795))) (node (node (node (lf 1450129) (lf 3506497) (lf 1450129) (lf 1450129)) (node (lf 132504104607913) (lf 16644735060) (lf 132504104607913) (lf 132504104607913)) (lf 129207314800843) (lf 132506789404873)) (node (node (lf 7969822190145161560200) (lf 3285391) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136901614297257) (lf 186923151433796) (lf 69826438291503)) (node (node (lf 2886000675) (lf 12080021521) (lf 2886000675) (lf 2886000675)) (lf 35738356211759) (lf 999920078253867162) (lf 1040491)) (node (node (lf 1400875) (lf 109963242962996) (lf 1400875) (lf 1400875)) (lf 11953868503918762827780) (lf 53332690051153) (lf 3260687)))) (node (node (node (node (lf 319495) (lf 3277083) (lf 319495) (lf 319495)) (node (lf 11611234469) (lf 128655075131446) (lf 11611234469) (lf 11611234469)) (lf 12027736550504854511622) (lf 1925347)) (node (node (lf 116558702772373) (lf 3342673) (lf 116558702772373) (lf 116558702772373)) (node (lf 103915996881045) (lf 131956428636256) (lf 103915996881045) (lf 103915996881045)) (lf 15906611405) (lf 13355938164705535279146)) (node (node (lf 12684861595) (lf 3441023) (lf 12684861595) (lf 12684861595)) (lf 103916399648939) (lf 1540282755446259734) (lf 1974385)) (node (node (lf 125356406571173) (lf 15435874321) (lf 125356406571173) (lf 125356406571173)) (lf 140200551866543) (lf 121510733455517) (lf 17114587327))) (node (node (node (lf 630829) (lf 3162411) (lf 630829) (lf 630829)) (node (lf 4228243495) (lf 109964048269376) (lf 4228243495) (lf 4228243495)) (lf 1477220814650114056) (lf 1062977070778040484)) (node (node (lf 118209782161559) (lf 3178845) (lf 118209782161559) (lf 118209782161559)) (node (lf 100617327796375) (lf 139654083887216) (lf 100617327796375) (lf 100617327796375)) (lf 14966972615) (lf 62129722662989)) (node (node (lf 10805829787) (lf 15301640197) (lf 10805829787) (lf 10805829787)) (lf 33539064504365) (lf 136903762043081) (lf 2023651)) (node (node (lf 100067236446375) (lf 116558433779736) (lf 100067236446375) (lf 100067236446375)) (lf 96716463925156082222497824) (lf 53332690001951) (lf 1144050660901912768))) (node (node (node (lf 1695889) (lf 3506487) (lf 1695889) (lf 1695889)) (node (lf 62125695688745) (lf 126457259802696) (lf 62125695688745) (lf 62125695688745)) (lf 8560262142083443769480) (lf 131407143297191)) (node (node (lf 119307817394327) (lf 3359079) (lf 119307817394327) (lf 119307817394327)) (lf 35737953542185) (lf 132505178579145) (lf 8855504637150434525356)) (node (node (lf 53328528777241) (lf 14630469639) (lf 53328528777241) (lf 53328528777241)) (lf 106115557138589) (lf 9150593986187843141784) (lf 16577650871)) (node (node (lf 128105521160359) (lf 117659019165736) (lf 128105521160359) (lf 128105521160359)) (lf 1859781) (lf 140202699612375) (lf 3211529))) (node (node (node (lf 1234000593027235859) (lf 3195205) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 12282405043) (lf 125358687682646) (lf 12282405043) (lf 12282405043)) (lf 5167996997) (lf 128108608430249)) (node (node (lf 102815008792731) (lf 3441009) (lf 102815008792731) (lf 102815008792731)) (lf 136902151184565) (lf 121510330785941) (lf 132507192090831)) (node (node (lf 55528088969251) (lf 12482723857) (lf 55528088969251) (lf 55528088969251)) (lf 69823350956063) (lf 1810525) (lf 876603)) (node (node (lf 102816082665643) (lf 123157382692916) (lf 102816082665643) (lf 102816082665643)) (lf 14295834821) (lf 1585320401457348688) (lf 3424531)))) (node (node (node (node (lf 79790579942186610048679940) (lf 3522851) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12685025453) (lf 105565599039546) (lf 12685025453) (lf 12685025453)) (lf 118211393167559) (lf 195720318328868)) (node (node (lf 30238247673875) (lf 3473749) (lf 30238247673875) (lf 30238247673875)) (node (lf 846776247694688404) (lf 128658162139236) (lf 846776247694688404) (lf 846776247694688404)) (lf 5302214727) (lf 130307900137643)) (node (node (lf 14832378013) (lf 1187845) (lf 14832378013) (lf 14832378013)) (lf 105015911276699) (lf 122609976533143) (lf 62129722499121)) (node (node (lf 30239724216359) (lf 16107044881) (lf 30239724216359) (lf 30239724216359)) (lf 9371810785588751548590) (lf 15101305045) (lf 2089185))) (node (node (node (lf 1679505) (lf 3211569) (lf 1679505) (lf 1679505)) (node (lf 11879702699) (lf 123158187999296) (lf 11879702699) (lf 11879702699)) (lf 128107132035271) (lf 1892455)) (node (node (lf 117659959279767) (lf 3408225) (lf 117659959279767) (lf 117659959279767)) (lf 9076653869361651925158) (lf 1712209) (lf 132507057873125)) (node (node (lf 10671579287) (lf 2031621) (lf 10671579287) (lf 10671579287)) (lf 11658630518499585654812) (lf 136904298930389) (lf 1859763)) (node (node (lf 1384489) (lf 125354526933016) (lf 1384489) (lf 1384489)) (lf 11806208975238511067168) (lf 69825364451415) (lf 3219847))) (node (node (node (lf 113261375897744) (lf 3277117) (lf 113261375897744) (lf 113261375897744)) (node (lf 62126769446957) (lf 139651399532616) (lf 62126769446957) (lf 62126769446957)) (lf 1486246156383649867) (lf 9076843046387410583718)) (node (node (lf 119307817394325) (lf 3506535) (lf 119307817394325) (lf 119307817394325)) (lf 106115288719541) (lf 14430150867) (lf 69826572574823)) (node (node (lf 106113677910169) (lf 15704342535) (lf 106113677910169) (lf 106113677910169)) (lf 12685058221) (lf 122610379350227) (lf 16712130745)) (node (node (lf 128104447385737) (lf 126455112319016) (lf 128104447385737) (lf 128104447385737)) (lf 1728715) (lf 140202699579599) (lf 3195149))) (node (node (node (lf 46732801122323) (lf 3227975) (lf 46732801122323) (lf 46732801122323)) (node (lf 1482805) (lf 16644751446) (lf 1482805) (lf 1482805)) (lf 6241755205) (lf 136904835899561)) (node (node (lf 102265185861787) (lf 3539313) (lf 102265185861787) (lf 102265185861787)) (lf 106115288604825) (lf 8117540287063797563540) (lf 140203773485287)) (node (node (lf 55528357437477) (lf 13422362641) (lf 55528357437477) (lf 55528357437477)) (lf 96114251522628260181950494) (lf 51133398294605) (lf 1941693)) (node (node (lf 102266259734699) (lf 131953475846196) (lf 102266259734699) (lf 102266259734699)) (lf 15369674949) (lf 1585320401323032608) (lf 3162391))))) (node (node (node (node (node (lf 1161947396767268868) (lf 3408153) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 3288703013) (lf 109963377180726) (lf 3288703013) (lf 3288703013)) (lf 1026937276964864197) (lf 15101272273)) (node (node (lf 83417800140907063963435012) (lf 3457353) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1387139475112755220) (lf 128657491050586) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 14832738507) (lf 136904835670185)) (node (node (lf 4093911069) (lf 3219847) (lf 4093911069) (lf 4093911069)) (lf 9150449853405433594008) (lf 1761367) (lf 140203773452495)) (node (node (lf 99517413531813) (lf 14362484822) (lf 99517413531813) (lf 99517413531813)) (lf 106115691372719) (lf 12839352759550854397980) (lf 69826438225983))) (node (node (node (lf 109961364504713) (lf 3309863) (lf 109961364504713) (lf 109961364504713)) (node (lf 8707709976289488486564) (lf 123157785346106) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15503909063) (lf 128108474425509)) (node (node (lf 47830836371475) (lf 3424599) (lf 47830836371475) (lf 47830836371475)) (node (lf 11437260579666835849238) (lf 131956831289446) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14027448523) (lf 1071985919098699946)) (node (node (lf 1302559) (lf 12482723845) (lf 1302559) (lf 1302559)) (lf 855787295844155546) (lf 9076798002144061472918) (lf 1657386792661942320)) (node (node (lf 56628540137507) (lf 17046839422) (lf 56628540137507) (lf 56628540137507)) (lf 1581121) (lf 1826911) (lf 2040049))) (node (node (node (lf 253969) (lf 3473717) (lf 253969) (lf 253969)) (node (lf 12819226795) (lf 16644571200) (lf 12819226795) (lf 12819226795)) (lf 128107668906181) (lf 1612349146650951718)) (node (node (lf 10330428900450345598996) (lf 3539297) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 1515577) (lf 62128917192781) (lf 15906726093)) (node (node (lf 14966841503) (lf 12080021511) (lf 14966841503) (lf 14966841503)) (lf 12953559227) (lf 136904298930377) (lf 16712130775)) (node (node (lf 10920724715757726105608) (lf 139648178307096) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 12953559225) (lf 123710025195727) (lf 3416479))) (node (node (node (lf 663569) (lf 3408193) (lf 663569) (lf 663569)) (node (lf 106114751783085) (lf 126458065109076) (lf 106114751783085) (lf 106114751783085)) (lf 129207314784459) (lf 128108608659657)) (node (node (lf 7969822190145161576596) (lf 3506539) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106115288719513) (lf 1794259) (lf 69826438324327)) (node (node (lf 8265006124671624773776) (lf 10201735192) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 35738356244527) (lf 121510733373595) (lf 16711884985)) (node (node (lf 8560118005452542083208) (lf 100067638165556) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 55530505183301) (lf 9371954918371161129118) (lf 3162383)))) (node (node (node (node (lf 565253) (lf 3522841) (lf 565253) (lf 565253)) (node (lf 7315234853) (lf 123157516910646) (lf 7315234853) (lf 7315234853)) (lf 56630687899719) (lf 1876195)) (node (node (lf 117110136316053) (lf 3195211) (lf 117110136316053) (lf 117110136316053)) (node (lf 103915996995733) (lf 125359358771296) (lf 103915996995733) (lf 103915996995733)) (lf 15906513101) (lf 9150666052579047833768)) (node (node (lf 6241624093) (lf 3359103) (lf 6241624093) (lf 6241624093)) (lf 4094124075) (lf 188022797295638) (lf 8855513644349823500462)) (node (node (lf 98967590600869) (lf 15033573472) (lf 98967590600869) (lf 98967590600869)) (lf 105015911309487) (lf 123709890977949) (lf 17114783935))) (node (node (node (lf 630801) (lf 3457321) (lf 630801) (lf 630801)) (node (lf 7449485359) (lf 131953878499386) (lf 7449485359) (lf 7449485359)) (lf 44535120453701) (lf 128108474179749)) (node (node (lf 84023517438318590189256710) (lf 3359067) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11437260579666835849238) (lf 16644915306) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 13893198023) (lf 62129722712109)) (node (node (lf 4228112407) (lf 14362001413) (lf 4228112407) (lf 4228112407)) (lf 35738222026805) (lf 136903762043093) (lf 16175145169)) (node (node (lf 127005338443943) (lf 102264782405656) (lf 127005338443943) (lf 127005338443943)) (lf 35738356162593) (lf 53332690034719) (lf 1974465))) (node (node (node (lf 9961593105864873607174) (lf 3408183) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 16040583343) (lf 119860189937736) (lf 16040583343) (lf 16040583343)) (lf 7969930299079227113608) (lf 131407277777063)) (node (node (lf 88520954929301) (lf 3457381) (lf 88520954929301) (lf 88520954929301)) (lf 35737953558569) (lf 114912858317001) (lf 16175177901)) (node (node (lf 53328528793625) (lf 13422362631) (lf 53328528793625) (lf 53328528793625)) (lf 12685107373) (lf 9150593986187843240136) (lf 17114783927)) (node (node (lf 92919941079177) (lf 105564391079976) (lf 92919941079177) (lf 92919941079177)) (lf 1630405) (lf 140202833862871) (lf 3547567))) (node (node (node (lf 1712273) (lf 3522881) (lf 1712273) (lf 1712273)) (node (lf 8855301943827497320592) (lf 139652204838996) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 15772377291) (lf 132506789404841)) (node (node (lf 1269787) (lf 3342703) (lf 1269787) (lf 1269787)) (lf 136901614297241) (lf 186923151433748) (lf 110621361574202983892762670)) (node (node (lf 1306066984232058915) (lf 12080783412) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 35738356211743) (lf 999920078253801626) (lf 1040475)) (node (node (lf 58826892337187) (lf 116560312827956) (lf 58826892337187) (lf 58826892337187)) (lf 11953940561512800755716) (lf 53332690051105) (lf 3293455)))) (node (node (node (node (lf 581639) (lf 3211553) (lf 581639) (lf 581639)) (node (lf 12684992683) (lf 131953610063926) (lf 12684992683) (lf 12684992683)) (lf 13893181639) (lf 1876069)) (node (node (lf 116560313385109) (lf 3375445) (lf 116560313385109) (lf 116560313385109)) (node (lf 846777897163571364) (lf 16644833376) (lf 846777897163571364) (lf 846777897163571364)) (lf 8707854109071898132676) (lf 131407546245323)) (node (node (lf 14832345243) (lf 3473791) (lf 14832345243) (lf 14832345243)) (lf 103916399648923) (lf 122610110881991) (lf 62129856946257)) (node (node (lf 1368103) (lf 15436226662) (lf 1368103) (lf 1368103)) (lf 140200551866527) (lf 14832853197) (lf 1148553160883421374))) (node (node (node (lf 9887797121271134814212) (lf 3195179) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 7449468967) (lf 116561118134336) (lf 7449468967) (lf 7449468967)) (lf 1477224663142154248) (lf 1044961022799544484)) (node (node (lf 118209782210711) (lf 3342685) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015642742935) (lf 17047683198) (lf 105015642742935) (lf 105015642742935)) (lf 16040714439) (lf 62129722662957)) (node (node (lf 10805829783) (lf 15435874309) (lf 10805829783) (lf 10805829783)) (lf 33539064504349) (lf 119311441666201) (lf 2023635)) (node (node (lf 126455515512999) (lf 117657945423896) (lf 126455515512999) (lf 126455515512999)) (lf 11806208975238779568176) (lf 69825498701903) (lf 3162371))) (node (node (node (lf 1433759) (lf 3522871) (lf 1433759) (lf 1433759)) (node (lf 62126769446959) (lf 128656283091016) (lf 62126769446959) (lf 62126769446959)) (lf 8560262142083443753096) (lf 9076870068535266394310)) (node (node (lf 101715094462601) (lf 3408231) (lf 101715094462601) (lf 101715094462601)) (lf 35737953542169) (lf 8855446076609906966672) (lf 1957999)) (node (node (lf 53330676293661) (lf 15033171975) (lf 53330676293661) (lf 53330676293661)) (lf 12953559221) (lf 9150593986187708924056) (lf 9372063017957162926262)) (node (node (lf 128104447402121) (lf 119858042454056) (lf 128104447402121) (lf 128104447402121)) (lf 1663175) (lf 122610245099679) (lf 3227913))) (node (node (node (lf 1220629) (lf 3227973) (lf 1220629) (lf 1220629)) (node (lf 12550840499) (lf 126458199326806) (lf 12550840499) (lf 12550840499)) (lf 5436448837) (lf 136905372803301)) (node (node (lf 120407194837147) (lf 3457393) (lf 120407194837147) (lf 120407194837147)) (lf 101716973658265) (lf 119311307415701) (lf 132507192090799)) (node (node (lf 29140078338083) (lf 12483436602) (lf 29140078338083) (lf 29140078338083)) (lf 69823216705591) (lf 53332555817045) (lf 745531)) (node (node (lf 129204361732267) (lf 125356405981236) (lf 129204361732267) (lf 129204361732267)) (lf 15369576645) (lf 1585320401457348640) (lf 3522835)))) (node (node (node (node (lf 79791760533807327459983364) (lf 3227941) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15906250925) (lf 109963645616186) (lf 15906250925) (lf 15906250925)) (lf 127007486189767) (lf 195719848296484)) (node (node (lf 47830433718291) (lf 3490133) (lf 47830433718291) (lf 47830433718291)) (node (lf 846777897163456660) (lf 131956697071716) (lf 846777897163456660) (lf 846777897163456660)) (lf 6375989323) (lf 1071986469458690250)) (node (node (lf 12684861589) (lf 10200743941) (lf 12684861589) (lf 12684861589)) (lf 105015911211163) (lf 9076798002144061571270) (lf 1657386792662171728)) (node (node (lf 56628003282983) (lf 16107315312) (lf 56628003282983) (lf 56628003282983)) (lf 9371810785588751548574) (lf 123709890928797) (lf 2089153))) (node (node (node (lf 1417373) (lf 3309873) (lf 1417373) (lf 1417373)) (node (lf 11879702695) (lf 125357211287616) (lf 11879702695) (lf 11879702695)) (lf 128107668906183) (lf 61029808136231)) (node (node (lf 1253401) (lf 3440993) (lf 1253401) (lf 1253401)) (lf 9076653869361651925142) (lf 53331750412361) (lf 16175177963)) (node (node (lf 12819095707) (lf 17046683653) (lf 12819095707) (lf 12819095707)) (lf 11658617006051033448476) (lf 123709622493337) (lf 1728691)) (node (node (lf 26940786663461) (lf 126454038577176) (lf 26940786663461) (lf 26940786663461)) (lf 11806208974138999439392) (lf 52232909938719) (lf 3227907))) (node (node (node (lf 1187857) (lf 3309885) (lf 1187857) (lf 1187857)) (node (lf 62126769446953) (lf 117661971955796) (lf 62126769446953) (lf 62126769446953)) (lf 13893214411) (lf 9076870068535266164902)) (node (node (lf 101715094446217) (lf 3539303) (lf 101715094446217) (lf 101715094446217)) (lf 101717107974313) (lf 14698586323) (lf 62129856897103)) (node (node (lf 123705863954585) (lf 16107044871) (lf 123705863954585) (lf 123705863954585)) (lf 12685058205) (lf 122610379350219) (lf 136905775456441)) (node (node (lf 128105521225897) (lf 128654135607336) (lf 128105521225897) (lf 128105521225897)) (lf 1859787) (lf 140202699579551) (lf 3244301))) (node (node (node (lf 29139004497941) (lf 3342663) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339638464533) (lf 139652339056726) (lf 31339638464533) (lf 31339638464533)) (lf 7315497029) (lf 128108474212521)) (node (node (lf 119857371906203) (lf 3252619) (lf 119857371906203) (lf 119857371906203)) (lf 136902151184553) (lf 990910679573217428) (lf 131407411994831)) (node (node (lf 55528894308389) (lf 13422960712) (lf 55528894308389) (lf 55528894308389)) (lf 106115691405495) (lf 51133398294557) (lf 1810621)) (node (node (lf 128654538801323) (lf 16644472884) (lf 128654538801323) (lf 128654538801323)) (lf 117111747322053) (lf 15101321437) (lf 3211543))))) (node (node (node (node (node (lf 73733) (lf 3424537) (lf 73733) (lf 73733)) (node (lf 4094042157) (lf 116560447045686) (lf 4094042157) (lf 4094042157)) (lf 1630279) (lf 15101272225)) (node (node (lf 83418980732527781374738436) (lf 3490121) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1387141674136010772) (lf 131956025983066) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 15906480331) (lf 9150666052579048063176)) (node (node (lf 6241394717) (lf 3277179) (lf 6241394717) (lf 6241394717)) (lf 9150449853405433495704) (lf 52232641372183) (lf 140203773452463)) (node (node (lf 125905692598437) (lf 14630469649) (lf 125905692598437) (lf 125905692598437)) (lf 106115691372703) (lf 123709890978005) (lf 1720444884026638398))) (node (node (node (lf 109962438246537) (lf 3375401) (lf 109962438246537) (lf 109962438246537)) (node (lf 1433647) (lf 125356808634426) (lf 1433647) (lf 1433647)) (lf 127008023109831) (lf 125909316706469)) (node (node (lf 47832446984211) (lf 3473751) (lf 47832446984211) (lf 47832446984211)) (node (lf 1396149973103861798) (lf 16644882534) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 14027448519) (lf 1941613)) (node (node (lf 4228128799) (lf 12885426181) (lf 4228128799) (lf 4228128799)) (lf 846779546229620890) (lf 9076798001593970114710) (lf 1657386792527724592)) (node (node (lf 56628540203047) (lf 92369177608216) (lf 56628540203047) (lf 56628540203047)) (lf 35738356260913) (lf 53332690034775) (lf 2040033))) (node (node (node (lf 385041) (lf 3506485) (lf 385041) (lf 385041)) (node (lf 16040452267) (lf 139650862661696) (lf 16040452267) (lf 16040452267)) (lf 128106595131529) (lf 131407277777123)) (node (node (lf 10330428896601853558792) (lf 3375461) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 35737953558581) (lf 62128917192777) (lf 15906726061)) (node (node (lf 8191210140627843104918) (lf 12214255623) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103916399665325) (lf 123709622395033) (lf 16712130743)) (node (node (lf 10920724719606218145800) (lf 98967321215016) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 12953526449) (lf 140202833862875) (lf 3449251))) (node (node (node (lf 1187977) (lf 3440961) (lf 1187977) (lf 1187977)) (node (lf 106114751783081) (lf 128657088397396) (lf 106114751783081) (lf 106114751783081)) (lf 14698537163) (lf 128108608659625)) (node (node (lf 7969822186296669536392) (lf 3309933) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136902151184567) (lf 1744981) (lf 61030076833839)) (node (node (lf 8265006124671624741008) (lf 11274616849) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 35738356244511) (lf 122610245001371) (lf 136904835801273)) (node (node (lf 8560118009301034123400) (lf 102266661453876) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 55531042054213) (lf 9371954918370892693662) (lf 3211535)))) (node (node (node (node (lf 73735) (lf 3162395) (lf 73735) (lf 73735)) (node (lf 7315365933) (lf 125356540198966) (lf 7315365933) (lf 7315365933)) (lf 56630687948871) (lf 15772475619)) (node (node (lf 117110136348821) (lf 3342667) (lf 117110136348821) (lf 117110136348821)) (node (lf 99517816152213) (lf 126458870415456) (lf 99517816152213) (lf 99517816152213)) (lf 14832738501) (lf 9150666052578913616040)) (node (node (lf 10805813403) (lf 3383707) (lf 10805813403) (lf 10805813403)) (lf 105016045559987) (lf 188022327394326) (lf 9372026984762365821102)) (node (node (lf 125355869667493) (lf 15301640209) (lf 125355869667493) (lf 125355869667493)) (lf 105015911309471) (lf 121510733455565) (lf 17114718431))) (node (node (node (lf 368645) (lf 3506473) (lf 368645) (lf 368645)) (node (lf 3154468903) (lf 16644522042) (lf 3154468903) (lf 3154468903)) (lf 40136939708425) (lf 130307497435301)) (node (node (lf 100615985504407) (lf 3391835) (lf 100615985504407) (lf 100615985504407)) (node (lf 101717107957927) (lf 139653681234026) (lf 101717107957927) (lf 101717107957927)) (lf 14966972619) (lf 59930565189709)) (node (node (lf 6375596055) (lf 14630469637) (lf 6375596055) (lf 6375596055)) (lf 35738222026797) (lf 119311441764505) (lf 16175145137)) (node (node (lf 127005875314855) (lf 105563317338136) (lf 127005875314855) (lf 127005875314855)) (lf 35738221944865) (lf 53332690001999) (lf 1843393))) (node (node (node (lf 1302673) (lf 3424567) (lf 1302673) (lf 1302673)) (node (lf 8781505959783715651750) (lf 123158724870216) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8560226109437932765320) (lf 128108608413863)) (node (node (lf 101715094462613) (lf 3506533) (lf 101715094462613) (lf 101715094462613)) (lf 35737953558553) (lf 123709085573321) (lf 15906676941)) (node (node (lf 53330676293663) (lf 14227767303) (lf 53330676293663) (lf 53330676293663)) (lf 12685107357) (lf 8265118743802991411352) (lf 16577781975)) (node (node (lf 128104447402149) (lf 109962437656616) (lf 128104447402149) (lf 128104447402149)) (lf 1663173) (lf 123710025162911) (lf 3383707))) (node (node (node (lf 1543675923) (lf 3547567) (lf 1543675923) (lf 1543675923)) (node (lf 8855301943827497287824) (lf 119861129461846) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 1053962173398221003) (lf 136904835915977)) (node (node (lf 10404224882845128286226) (lf 3375473) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 106115288703145) (lf 186922681532436) (lf 132507192090855)) (node (node (lf 1351717) (lf 12214255633) (lf 1351717) (lf 1351717)) (lf 69823350956087) (lf 990912328639266970) (lf 1040443)) (node (node (lf 10994520702001000833058) (lf 117659824472116) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 11953940565911115702276) (lf 53332689952801) (lf 3326223)))) (node (node (node (node (lf 1122313) (lf 3277089) (lf 1122313) (lf 1122313)) (node (lf 15906218155) (lf 16644489270) (lf 15906218155) (lf 15906218155)) (lf 14430052551) (lf 59930162274341)) (node (node (lf 116560313417877) (lf 3391829) (lf 116560313417877) (lf 116560313417877)) (node (lf 846777897163571348) (lf 139653010145376) (lf 846777897163571348) (lf 846777897163571348)) (lf 1695823) (lf 131407546245291)) (node (node (lf 10805813397) (lf 3506559) (lf 10805813397) (lf 10805813397)) (lf 103916399583387) (lf 122610110881943) (lf 62129856946225)) (node (node (lf 30239321546787) (lf 15704342545) (lf 30239321546787) (lf 30239321546787)) (lf 140200551833775) (lf 14832853149) (lf 2089209))) (node (node (node (lf 1286289) (lf 3309867) (lf 1286289) (lf 1286289)) (node (lf 7449600047) (lf 117660629778496) (lf 7449600047) (lf 7449600047)) (lf 1477224663142137864) (lf 1062975421309026468)) (node (node (lf 100066162573463) (lf 3318163) (lf 100066162573463) (lf 100066162573463)) (lf 135802505322647) (lf 16040845519) (lf 13429734148749316948012)) (node (node (lf 12819112095) (lf 15704342533) (lf 12819112095) (lf 12819112095)) (lf 35738221977645) (lf 136903762043033) (lf 2023603)) (node (node (lf 126456052383911) (lf 119856968712216) (lf 126456052383911) (lf 126456052383911)) (lf 11806208975238779568160) (lf 69825498701855) (lf 3187075))) (node (node (node (lf 1695903) (lf 3178813) (lf 1695903) (lf 1695903)) (node (lf 35737416605737) (lf 131954818023496) (lf 35737416605737) (lf 35737416605737)) (lf 1663051) (lf 9076870068535266394278)) (node (node (lf 119307280507017) (lf 3424615) (lf 119307280507017) (lf 119307280507017)) (lf 31339638497305) (lf 8855446076609906933904) (lf 62129856929895)) (node (node (lf 53330676293657) (lf 15301640199) (lf 53330676293657) (lf 53330676293657)) (lf 12953559213) (lf 1794139) (lf 16712130793)) (node (node (lf 128104984289445) (lf 123156577386536) (lf 128104984289445) (lf 128104984289445)) (lf 1728711) (lf 140202699612367) (lf 3326217))) (node (node (node (lf 29138736029715) (lf 3342661) (lf 29138736029715) (lf 29138736029715)) (node (lf 12550856883) (lf 128657222615126) (lf 12550856883) (lf 12550856883)) (lf 6241787981) (lf 132506789388457)) (node (node (lf 120409073885339) (lf 3482023) (lf 120409073885339) (lf 120409073885339)) (lf 136901614280873) (lf 121510330671253) (lf 132507192058031)) (node (node (lf 55528894275619) (lf 12885426193) (lf 55528894275619) (lf 55528894275619)) (lf 69823216672815) (lf 53332555817037) (lf 1702429935492874298)) (node (node (lf 129205167038635) (lf 126455917625396) (lf 129205167038635) (lf 129205167038635)) (lf 14295867589) (lf 12986944728738600452128) (lf 3227925)))) (node (node (node (node (lf 79791760605864921497911300) (lf 3309861) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12684992677) (lf 116560715481146) (lf 12684992677) (lf 12684992677)) (lf 127008023060679) (lf 1603340847750348836)) (node (node (lf 30238650343447) (lf 3539285) (lf 30238650343447) (lf 30238650343447)) (node (lf 1499191) (lf 16644866148) (lf 1499191) (lf 1499191)) (lf 6375989319) (lf 1071986469458690218)) (node (node (lf 14832345237) (lf 11274616837) (lf 14832345237) (lf 14832345237)) (lf 102816351084699) (lf 8191327264458147414166) (lf 1657386792662171696)) (node (node (lf 56628540153895) (lf 2031633) (lf 56628540153895) (lf 56628540153895)) (lf 9371810785588751483038) (lf 14832804045) (lf 17114800353))) (node (node (node (lf 1679517) (lf 3375413) (lf 1679517) (lf 1679517)) (node (lf 12819243183) (lf 126456722931776) (lf 12819243183) (lf 12819243183)) (lf 119310502125705) (lf 196819964190790)) (node (node (lf 13745439023113) (lf 3473761) (lf 13745439023113) (lf 13745439023113)) (lf 9076626847213796245654) (lf 62128917192783) (lf 15906726117)) (node (node (lf 14966579355) (lf 1187847) (lf 14966579355) (lf 14966579355)) (lf 106115557187765) (lf 136903762026697) (lf 135255098540210)) (node (node (lf 26940786663433) (lf 128653061865496) (lf 26940786663433) (lf 26940786663433)) (lf 12953575613) (lf 69825364418639) (lf 3260675))) (node (node (node (lf 139273) (lf 3309887) (lf 139273) (lf 139273)) (node (lf 91880723694654925561987088) (lf 119860995244116) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 129206509478091) (lf 9076870067985174806694)) (node (node (lf 119309428007061) (lf 3359083) (lf 119309428007061) (lf 119309428007061)) (lf 101717107974297) (lf 1745107) (lf 62129856897071)) (node (node (lf 106113677893785) (lf 2031623) (lf 106113677893785) (lf 106113677893785)) (lf 7084401006900703232156) (lf 122610379350171) (lf 136905775325369)) (node (node (lf 6789194545579406164104) (lf 131952670539816) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1017928978064261316) (lf 9371954918371161194702) (lf 3260685))) (node (node (node (lf 46731190542357) (lf 3375433) (lf 46731190542357) (lf 46731190542357)) (node (lf 33538661720085) (lf 123159932829786) (lf 33538661720085) (lf 33538661720085)) (lf 7315628109) (lf 136905372803273)) (node (node (lf 119859250954395) (lf 3449251) (lf 119859250954395) (lf 119859250954395)) (lf 136901614182553) (lf 972894631594852500) (lf 131407411994799)) (node (node (lf 55528894341157) (lf 14227767313) (lf 55528894341157) (lf 55528894341157)) (lf 106115691405487) (lf 53332555767885) (lf 15839494332)) (node (node (lf 128655344107691) (lf 139650057355316) (lf 128655344107691) (lf 128655344107691)) (lf 125907840344261) (lf 15101321433) (lf 3227927))))))
set_option maxRecDepth 524288 in
private def p2155663 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x242c4144bb597d62ed25ffcb3b0a112ff647f88a497f716c45fccaeb0a112fde48788a09777131c44c8bbb0be52e7633d8ba1126624a45e98bb117392e465d0866f1722247c49a8195033e2fd6599892297e7002c0038bec965b1cdc48d808d165a0a5c5f8c21f05312fbe1b0836f1712248a5f6c25d03912f1e59788c6972319e45e38b9097d719d45f34be985f21e7c3a28537011a136c59480e509fa177408d8164978f2f1c49947c78f8e24ea5f3cbd312652166482885897cb103431f4be38c161cfa5f0c76f0ed6249449b8b4784ea2bd23f7c275067e0a52151c2a307751f0e02687c30fdd1f1e3e380a31246002c00480070f52249c5f0892105aa0a1442087c5100a2d1c0654be18e8e09cc3cb893d0eda1dac497893717bf139457a47198f0e0eec38c85f897bb131c2fc4b3f8e8e00340038ba10ce224a459f89349767234c487887e96cb1cec34f47c7813224b43e38b6512461d143d4892705aa24843cb8273127a1dac2718af5126d2d162708bb28f8f1ea44938b450e8a0034004800702ae032c40288070f8a1f1c44b88bd09de24ac26d852d1652148c2d285f50ae60f3427c4bbd977a13c25d1c897121622ea5cec8811052003400580071746071421b891f098e2e725edc2e10ed12f1e5e38bd290631f34418482b91fe20aa5d2cba510552d961678b6497b32d8c5954bd78b6a1e1a5e9c00d001618725bbc4010c611b3636586cc87131d341c48b76967f2f4c2068b3f11b52f5636d863e97a706540d78685126a24a45e8c40d0c852f3e5be892a979b1b6c3204b9586fa2e525e5c1af0cad2f2613b839106452f1e5d88828978b107c32a4bc3969e22e25e0cbb710092efe124805a977b22642fd8bbb8f8e22f25dccbb710c9215e42b833a9723002c003868517212ede4858840974700340038ba3086e2ed626389389767170c2904bb192162322366c6cd00852ebe1538add104d202e461880a975b1d145944bab965e22e25d4c3fd09f12e9e425890f10c5203e480880e974b23fc4334ba38cd21a0449a819f123d2e863428b52973f05141d04811920a20425cec68112712e6e22e83de973311b42b74b9786960c8a5cac27705792e4e14986369723071448f4b8f881a06bc49a4b8d95b219025c5c4ef12552e263a3827305c20af25c3c845038a20b63e4882c970b1744235857097070fdc27c4b818da2010a5bfc24903692df6006800909dd2dee26d852296f32b7441f4b7784e60b6c15e4b758baa149a5b9c6d50cad21263e6884886af0d5c0214b71921621041424b6f84e60b7415f4b6d8f9622725b5c4c7086e22045b4c7c5119218725b3c4070a452d963d4892696c713bc5b0c8cd16bf23dc44d4b5d850a2d6e44e8b599186211a5abc88116ab242c44b4b5385ee1da25a8cb0710892d3e487890c969b23fc4794b4b8ba6149a5a4c40b0c7d2d1e0ab8b458f4e24c2411c8fd10452d0e005800905092d062008454967f10cc443c7cb110d2cf62078509094618fa59dc8a511fe244a59cc41f0cb521ee47e887a8b7316e42078508966f136c2958522966b199432d4b3384e61d1c17082be96631d3c20f866f0a66196c39c8522965f243c4694b2d8e6e1cd427e84ff052e0484247804296570f9c30e4b2989b614b42904b23896a2c8a593c707096a016a592c7430e7d237e48788de9647093402d4b21890e085c0214b1f858e09740cf817d0c822c760e08b1b91a6243c4134b1989ca15a258bc73d062a15aa58ac4e50ad52c4e2308568962307cc1924adb87c213aa22fc45f15b62a42587c0a9014e2b12586c85115b323dc46c445f88be2b62585c74b072a17743ca445f88be1db42368a7e96130c8c0a2856a960f1f244664b0581460aa2581c3e709d52bce28684ed15d72bcc450445f88be139457e445f88be07e40fb898d15d62b5c54b876d14fe03e407b805b0c262b3c021869d0b2a12dc2b44b018f121cfa57fc6130d392bae22f81f715d62bf653f8afb8eda2b62575c98d0ade2bac2cb804295f317642eb805a95ef1d24307873e8f731ee40024af58c261cfa579c7cf11292bc631b86310cf6063256fc00502fe2b7a575c59509ca15ba22fc98d15e62bc439c873b064e117c5758a970eda29fc1a7834d0ade2bbe2ca804295d7117c5798af10e760c9c194898d072a2bac57d86a088bf2bcc578873b064e0ca44c68aef152e0e541c9805b08be2bda578caf3131a2bd454b8afd15d61a9457c8af106492be64c68af895fb2bd454b8af3131a0e541928af995f21a8c57dc34f159d2be64c6846315ef0d3c1a6804295eb2bcc4c6876d14fe11b457a4aef869e2bba57ac6a3159e0d3c2cb83270e7a15ba579ca9515e6263407b8acf15c52bce53f876d0f2e2a5a578c98d08da11a453f805b0eda0e4c54b4aef931a1db453f834d08ca010a576c6130d452bae381870100b51f9e3f38ae9806a1f6e3dd87da95cf1b5c3204ae58f6e01ec3dac7b500092b8e309846d0d452b860028adf806a1ed448087d895bb243c4254adb8ed62b6654b8ad78f2e2a5256ac4070a112b4e3e7840d15a3234c31f4acf8d8e1b140214acd8e761cdc55d4acb883e1472564c415158f119c1ef4ac5834a069c561c005009a1ee448287e695831f9c0264abf87a60f3c34e4abd8166148a55dc1af0cb52ae604684fe956f044407d804f0085) (ReplayFast.packedGroup 6 0xec01b85a309c215742b987c512e21dac4cc8753134a225c307873f04ee1dbc4ba48978ea61c4c02980510e22014401c86130d4a1cfc13b81fa8f8b269438989810b4a014c028876b1332268464b897d192622ec3e2889709d60f841f389910d7e182c318869d0cc61c4264bc9a5130232744ca86db192d327e3538618992f32744ca853300da019c20b844d08a60f8464b84eb165e225264ec06d00ce107c337853308a5326e2998768993302041424c978d0a25a464ac19f0c81324e26385f2909f23fc4274c919226235e47f88d6991f1b6c36c899513323236307869c991702cc0744c89806e02cc0494c87834a19023e5cc590f9623e2642c407181d320e45488c310a5320620683e70a122bac2754c7f87b20f4c2274c7d9342014c02785fd0f2e179a5fccbf909d931ee3318675132a26740cf8c7984ba071a63bc0a30a19228601b80968f9f028c3e788a10a1931c6638828298eb097438f4c7380d6019c1758bce98e32fdc41f4c6f8b2215a2636c31501f531ae4cc8c0b8f2e302a634c2eb057d319e195877e98cb05342fc4c638f2e2682630cb6109e1317e60589989697055c5ee486d8e962d2a3e6c7cd10d930f6372863e919326640b788c90f8a23544d08c6118be25a40be896d187a09d41a5829498c31d944d04c5f80d6019c0ef81e9032a1a04338899d15ce265262ec2e104e60a5262dc4c70e393166263872698af01ac0338c5585d607a2629c6e50c8131461f28618989f028c626c3630551312e049829a989302dc2934c478ae60f842804c418d4e1dfa61fc19f0c85232646489a08d5f1abc61dc3e90c31305e049829c9193232460b8c3a9097212c48788029877266430c86a91885305e60b896902fa25b40b78999006e30ec4be853f0a96024c61f8c410535311649f891b00ba01e403f8ae0987730ec621c7a5133930ee60b896907ce26042a18965003214ec4c68c39130a185c0be896d02de26642638c3f18760a54620c34b187930ee1798c3b02ae25e261fc275187b1dcc4ba4c3b858a0b84179897112f2028c12e80c90e4e2d365a68806982f05bc0358067182e26544d086710eca07a261cc5330a5a25f41f38980986f1aa430c4c3582a201f406247bb82ae0ef23dcc7bb0f711f9e3f3804c9867028c287420b841608141de4c2f81460aaa60bc999182e267435486d7185d30c65d98430985f23240b78619134218ec614897d07ce2604296853b130a2634616c40d098e30ae38e88ef15a3243c5684c2980d6019c028868503c607a417581b8984f0db405482a8982f305c4cc4c25829e0db41dd4c2385ee07a2610c07d0505307e04084ee983b0cb41db4c1b832a190260cc76b1331305e3cc8c0a98071aa46014c158aea13aa609c6730ca91f663ec8034982305f45954c0b8ed62692603c08109d9300e1f386188f6f2d8c30c47b58f6e1ed2600c40d0a112fd6040828297e7113c4be4bef87ce18645b084ea970b13845c24beb96a2186a445c90111152fa626e856a97c30b8c5e7c1af03cd0d5e1ac8356976b12342448630973b182431a4b9185ae00640654b8f94fa14b45364b8b89c22dee2b885690b2e03ea577c59715dd058e17d816301d12dae1aa829696bf107432a48419802210259fc52f16f522164428b5f09dd2cb647b888492471a9c318491f832a0a9a0e1cb2d058a24ec3e3891d12361ea449381c30e6e1d1c3a08923127a0b1c166876f0eda1dac490891f124a24bc49b834b052e0a540448185159e010c2ca877e838724ec3d389310f52249c596800d0016001c0e1892105a6247c59f867b0d0a1a04499892916d624e259fc09912762cb416287a9124e070c49082c712460b4c48f87a712621f1c48e8c0b125a1da42a58c13179e24a449e88950ede16c43e78925114209dc2848b8f057d070e49d87a70f52249c59682c50f8e247404c891b17de1d840e18b8b125a301c4918b8916662cfc6014b8b813224ec59687a9124e0b145f78761038624a43d38931001a00240038be112562ed427741c38016001c5d0867f17ce247c49c88c9059a09743e2892310522ccc0ca81c2965b24ec3e3891d001a002c00487a9124e1e9c4988b910e8e1d143a187410eb21d6c491892d126a24f41b785b10f4a24e436d8787121a1f3c41f8895050a24845968b8a972324ec3d48927001a002c0048c1117222484142884117d221125c8c93b0f52249c6088beb0ec61d843d389310f8e247404c891b001a00245c884ef125602340738027173a07545fa4beb801a002c44b889b17d31f143e48829119a2fac30e8939126619ec5f9891e97c324ec3e3891d0132246c5f484db17c224f2608c93b0f8e2474006800b001230445f78921050a211c3e5889d0ed2150c5c54bef92761ea449387c7123a026400680090ed2150c2a585490a6e24ac4948931125a13bc44a87cf11422434609893d17de1dac2d889370a121e1c203840d0daa24d4307865498271e5c49d4c1192761ea449387c7123a002c004800705f20bfc490891f050a21043e288290f4a2fb449c4c0f8f9e22842844c0d848606e2605c7c7123a302629b8768980f0a84166891f0cf619c45d08933126a24a42068bd3180b2f1c3214be78cf22f9a601c02701d2039c08b813702c92ed644b889b0f8a1f2444088cd176a10da5e7c543179d1c8e35387229803)) (q (ReplayFast.packedGroup 6 0x1d446cd4b298ea22ca2699c2e51a652e5e13a8b969a231d4468840ad802202b2130c06304c105660308158810f00240434181801606020c1c00b030502ae00880aa8353004c0d44413802a104a208c01508210fb600683ec87d700341f544c980ca132200ec0070039006e003801a89970194265401f800e007a042c0090109326e33c8c9a87371d141cd4d9d80d63672657c537195d31ce3388c7289af01b426b44d980da136226ac06d09a909be035826e84e301ac138416780d2059a136c06b04d9059603481649b4319ec3b44d9f830a07f26cec21104d9366e13b8b289b33055c16a83b69b2f00840744d95899a11326c9c46b0c1e1bf434e4d91804203aa6c7c1951b1b101c32d4bc58e9e2f126c5c69b0add3626140884391fe210a6c3c1870c65238648588e09b0b04fc1914d8383ee0c823f2c7e50099360610b81fc87df0fbc21b4237846e08d41534d7f8b6231da6bec4250ca935ee212865e8fc300d445b87e091eb23d447b88be9af3248c38e483b81320aaa3edc60b0d7e355a12fc25f006a1f6c41d4b6596ca0c8243ac8fd10e935de1158229054d35d60fc832090e724144394d738222025a6b8c02101c135be20c865a9adb1b5420386549ad700842a580e896772cec63b4d698a961da26b3c4e30a3935963b58a669ac7084c0c9451f8e6a147a6b0c4170a45357e13a83209abb0f8430e4d5b8d0a1da264dc745193535663a287689aaf0fd43184d5588da15a26a9c4170a3935462e987949a9f138439f4d4d829217e26a5c7a914d5229647f88a50a1932e638e88d39972234a6a4c76d14bd351e52f876d14d9351623483de9a8716c42864d4187fe18c269fc04d0fca1f42594c1af05750e7601f803d0da50e6e0a0814516510b061ce805507350ae6160873705712f2e3a88bca9a7b0c9c1c780fc9a77091c0fe4d398b42167c02143c58b5e17e424c8508877f0f141df82ba9a6f05141cf4d3585320a5408e80929a670e1c05782bc9a630b341b182a69a5f136c29684fc9a5b05f469387c49a5705042934d298e821d2c53d47e592021f92693cb5105013496544853f1499348e31f8bc70c3134860bc83370501347e44b89a099af09cc3a68bde97e713ac5b0861c912f1e944ce8bf3132a225c4648cd70b16263402880530f2e269438885b10db633fc630876b13321de455f4d1d8f2e269268dc0bb01d1225e3cb88969a330f9c5abc431121b2d5c27548978ae623245f98cd70b1626343d28c6b133a014402989a50e2216c43be87790f521d844bc8897157e243244bcbf3132a1e944ce86db19ae162c4c688c90b62225c2b28afe9a2719fc67e4ccf8d4e333612e872698c301b40338407081a333262fc3f508a930e613b82c297e7335c2728c38921b01b40338913121a23fc48788a511721424649840717e530e666b8c6b0c1e1d0c01d873f08da15c468a8779198d2d0629f8b40913323fc44c84ea983323fc44c4b8b96c21862465c8ff11952336272873e9193335c2c88981130a268460c853712ca1d1427088cd0e7e00ec62f8527009e02dc139896d0102344c2b98b8b1322232461c4b8b809e00ec66b898513421d1427088cd0e7e317c2938c190a6e02dc13b8b8b079e09cc01c877915e130e661c8c610c3923364c2803b13421d1466b84e118be149c60c853712ca16444c0804f006e15cc39d8613016e024c30683dd13222e2c61c88c90c3a233447b889b09e202044b682e106960a5a62fc3d91342335c4c2874509c200ec02880530e7e0f542b88d15063e318c2128c5f0d4a2b8c35e8710983326843cb8c18900f23fc4034c198076335c4c289a109c21d1428e87790f4a26940288053199e10943888cc51831220e47f888299a314ac6684d178dca325242ac86f10a9333e3b58cce9a2b013c01b80fa9a2709dc2368b8a9a2318246874c498e9e10946244d0f84e61cfa686c2770e7d342e1f384f09a130bec1e54d078dae2662682c4c702ae17ea668c74f19a1340e0be82849a03103467fc5090c7e2b644534cfd80da019c1f9845499f709e439f4cf999ea21a2647c6d5191d330e4b28cc312d92d0633c806d00ce2d0267bc72519eb23dc47a4cf3881a33c6263843099df1d5c39f4ced8b4e33ae2068ce99926339e65d850899cb1d2c28e4ce389b614725acc6090312199c31a489d913a2d641414ce181460b3c63b836f19060aa266fcadd11293376333863099b70aa458782a68fd31fa40264cd9814610342874cd7931226843cb876d134933562fd88c191862302669c04f011a02da668c4db1595333e3098998999b11344be4ccb8d52186a664c0990551331e39e846d15c60c7c2b84cc588da1a72661c06900ce0be42a18cb29983026428848d9881a14243e4c8a70f9223643214cbf82ae31dc65d85f4997b02642864cbb97ee22e2067c04f019e02da65cc90f11dd32de388869c996b09d41914cb3811a03aa01dcc63007532c641881c8995f01a403380b3195b0bb4074403b8076014c02785910b361792655c6d70c7d32a61f9844c96cf02645b34c7d80ea31f23e5c7cb1181329e41588bc994b02cc59f4ca3860602341834c7d87c213fa3e2c17d0c3517361f0844c807700ec01b8c7d0f8a17342e985a28f8b1f14650c99d192f1e944d048978f0e1dbc1b0836f12ea25c413b83228f8b269463e85fd131a) (q (ReplayFast.packedGroup 6 0xef470a8a19138a05243a385431d6a1da46248a5b0cc603a4554809901663abc53e4ec393c61ea452387a515660b4c1968283050201d40b78ed11d863b5276bc7cd11893b566978e9b14fa1ce431986370cf2198c1f08a5b1552131c20685091da73aac2184ed18d7e3b0274dc25d0a0213f42a189c51186219c4418e9a9d9f1dbc55a4ecd8be604a42fd4ecb898a11f438e4e3982de38e2764c60b0c6e18cc3948abe9d8f1194762c6a30d3a091c0fd4ec38b22377a760c773155d3afe1fd85009d7b136c29584f89d7701bc0564e9b87c2100474d8a5a9d7314bc27e4eb789ba164427e4eb58a9623da759c2d717e93ac626d84dd1ba93abe20685109d5b01946e54eab97ee21fa754c7430e8e2842724c2d51c913a9e3378bc49d4b02cc29b80e89207152c4814cad816614dc6564ea38d3a1de42b44ea18a662b2a482c74312093a7e1b48df9865a37e274ec4a709a93a6e2638e229d3314fc7314e97902e15a274ac6bb0c613a4e31b8e91916e1a8a747c8b70c653a362c08e8b810613b2744c4c50be532963a98ca49d0f0cb46cc4e85898e324c08385f89d071b645494e8189861aac38e4c4186563102289c4110a2539fe00c84329cfb39dc2b74817827e15ba0acc1590fbe205a73dc5f908ee17d273cc1b10cbd39de08880908827006420984349bc700540078de3129939d61e785689ce71afc3bf4e719c3e2b02610c6bf0c6d0cd619a8c209cdf006c21a4e6d92da016a735c4db09fd39a60598753057904c609885af15810cce0bc8333041221040e44de59bca021a733c06f0a19205640a8ac102b2399625e85f88f8f002400387c7018d384e3a98e129cc7100427c407180e21432730c3fb09f1397e03d82869c231d1c27085371c21397603d84ec9cb71d0c32f4e5993f61b6c4fb4e57880e10c272ace1f180d394e423880b16da2114596808100320f9c5818b910be210da728c60b0c65393e05387b49c9b20a40e04e4b8faa066400e81c49c930cb47174e478cea198c55988af1551391652383631431390e44e84ec9c830f9c2774e3f80be018c0e4422d845a08d40e04e3d8fca2b043ec8e1f07d213c271dc7531c2138e61f086369c6f01ec2774e3592e2259465789849c670f9c30f4e318db628fa717c0811b3238b65dc82829c570cb4714c14f076d389e04182829c4b182c36186369c47006421b4e218d66131438e4dd982fa187a2bdc57b1bb11bbe37786549c3f16042bf8ae89c3b2cb44044e1b96a20a12706c08116ba301a474c57f1c191ade35b803511d12af63a98abc9c33264c4ac87e69c2f05f463e4e15918623fc4e282ed143110b621685f298fb2ec45db861d18fa0a12709c4db0a5e384605985209c1f06740cc8ac29c1b13042f94e0b82861792704c6350c6208840c64e0784ba0ed2199c33302f20a02702c25d1185380e55584c714a938065d184ea9bff23042f94dfd87c205bc5ce4dfb859a0a9a6fcc25d05a60ed26fbc375055137d663b8a149be7182433187430ca937c652d825d18b137be26f83fb07bd37b63568ae89bd718243184de98e760af26f3c099057937963fb87dc9bc7131c21a4de180ca01842fc49899312016a457c25d115d00161f6800510ed377e3b78ddd8eea2a2a43ec00510f9376e2bf8dd987d213aa480c32d1201375e3b7876d144537566ea8dd714fe16ec5384dd78b5616c45374dd5952e29f42d38a8a9ba707d43504dd1879a148a2eec5db0bba016a6e7c4a90966114a6e6c3d90a45372e26284bf0fcd372605185109b8f0f3c2b74dc5827e03f26e1c059095e370635288eb03f536fe25984af07bd36f625484d69b770da41ba8a029b73014c02785e6956f182c4848ab69b6f131c00c84349b6b278c5548c3f143136ce2ef84b70bca01540a187110c96148a6d8c4b70e22178e02a85e68bbf178c02b85de9b5f1ca4395869c9b5b137c57a4dab828602e26d4c50d1b4f320c1554da5828602ea6cec6110ca931260338026956f137430583fb08da140434e88eb0ade1b0455b490f89fe047c27c49098076163c484490b93520bb44f249098aba164c4758042920f0a6414b821f031d241629f89038cde1da2480c2d302fa0a0247fc363059a0ed247ec46d07bd23de33c876891d71a7410b86a49187055c16c83bc916f084c0c648af86c60b340cf82a7115b2e9c1da48a9859a067c0e38c77003922360bd861a90df138c62448618476367200ec05f0039006e02f801a803f017c00f401d801e007200dc00f0035007e007801e806b218401a400590c20012410c86110411f5e43087d6809b22dc02647df91d61f7a3e0c8eb0f811efe47587be8f7b23f43de481d91fa20723ffc8fd0ffd1fde47e87f68fab23f43ea47f3920a1fca41cc905111920d648288349067240441947fb92021fea3f5c8ff0fd505b6485816c80e7242c039481b921622ba40cc90f11591fb643787ec8fc721bc3f1480d90de20323fac8c3115108e647b82388eef241c3bb47f392061dda3f8c9090eed08e641c823882db20640b647ed903605b2039c7f100e51fae3f980728fc71fd4039404d8fda01323efc7eb009900d63f180348fbb1f7401a47c18fbe00d2002c7c100091efe3df80048f7b1ef40024c7b859a31ea587c011161d2b160098ac49a2714fc6894c3585aa30d26d1c6d717c935ae17f8d6a9b37) (ReplayFast.packedGroup 6 0x17d27e7c3d708a13f3608e80909f971b5c4fc476783c61d9c0ef4fc984b61f9a7e3c2731b593f1636a8abe9f87017448d8e558102055c7ca80cb1caa1f4c00f403b8e7a15bc01d85709f83048408a8324966b1cdc39d8b349f7f1b5c6804c31881a30c46554fbd8a8202427ddcbb10c31086e10d826c9f73044c07d4fb7840208927dac21303f53ece08a80fc9f63183c3a8865e9f5f183c3a4865e9f5b0a5c14d82f7031d3eae2d88ce09f53183c3a7865e9f4f0b740c74fa58b820dcc3c34fa18b6217ca56fc3e915bd22367d0888d045a3e927cfc50f093e1432446c61b111a3e7a7d2ce0f158207041048ae8845b067411686409f470284286812901893e860bd8f9f82e62b827cec17705093e6e05180c496c702045b14f998c1e1bfc7984f97827602e25b1c3e716c630427cac33702fe0a227c9c40d1f23169c2844f8f8baa14822dec0a10b7a143212bc25702f607025b8c17d16e13e3605a82c29eb706d41258f5a9f17055c0624f89829e1f9a7c3c09906c20af27c2c37106e61f9a7c1c5a70a193e0623586f30d393ba63388ee89eff15a47bec4b70d393dee38085d70f293de611f826c9eef1ca43ca4f7587221e527b8c2331ee13dce0b482809ee308a41da4c218c1630827b7c5fb0e371c6c1de4f6d86960a6a7b5c8cb0c393da612e8f67898e1c927b2c39306413d8e19b8281040a0ed23f1c07b0fc539ae2978e6a9ec307e41944f5f8a3611327aeceaf00353d6e121869e9eb307f41934c27858e309a713c3391c4d3d5e2df84090a113076163836318393d5633887689ea72d546034f518b4e31da7a7c5af1cc9394e0408e529e9b0aac56e88b89e9706cc32b4f498366197a7a3c379013e0aa27a2c5911e871374280485b8f82216a5bccb7905053d06207863e9e7f02a42864e2b95ba0aaa5ebc3671c5511de3708bd6821b0eec08283b4820f11d423b84ea820704341db8107020613b2086c10d021213b279ec6d50f0d3cee12a82370e3d3ce62d38c929e6f06ac1c282b89e6b1a6c1924f33846a08343f34f3183f21a7a797c36f054d3cb60a985fa9e5702c40b24e5382fa394c1424f2983ca07a411e826c9e4f09740e04f25833e070247fc25d11fd31c60408c7118ed3c8e07580e7026a059274ec4511d3a1152790c157180e2e8c2fa4f1f87ce3c760be8bf29e370fa45704f1998ee2bac6034f178dfa370278ac13902c93c4e0bf861a8d831b0c36080429e230be4787c08d052d1f263e4850e97672ecc21a4c33833e028c20680191866229c455882d101a21540e380c9075a0ab2786c40f15853c2e1ad835d00853c2607b856e913b020444e84ee9e0f028c4e2422f86460854194416b845e05ac0f74f05996a0c9c1228d809e0706243194f018db2186477fcc751dfb2ec44784efb85523bac1b687e49df30b843a38b3305760e3c05c4ef787220c8277ac45f14492b7e0bb8ade8ddf183c3774ef385c20aea778c2f10fdd3bbe3a585db0e0a1e52776c13b016d3bae154823305553ba60d782eb03c901de03b82829dcf19f401084509dcb18ac31684949b831cec6e04ee380ca017c21b897a9dc320344554edf84aa0ed25fac2d517e93b761ea869c9db7235c5f245cf82fa332a2e5c5cf0b96016a76cc06500c61c925c0c6cf17013b5671f817d131d3b461f184309d87166c26d84fc9d670054008850e9d4b0fa43598dd895970b4c52245318a622b2a74dc7430cd21da2747c0271c2b1dbc4ff4d4d85b2055c1dd45ed8d6a1c7a199c1990c8104c630786bf0cca3a3c34f40278ede278c4d18961127a2a5c76787a90f4a291c559832d05a609746a68027154205f44808845176e33d441688650392070447f88c3077a38541da8017046628644e2814902aa17bc752872714fa1acc35a8ae90261009e54b8d4d13c61ea452387a515660974169832d1346258449e8027108a20fc4238bb719ea2fdc5b6886511fe230c1de8e15076a28644e2814902aa04a42f683650e8e3ad46248a5b1d4a31646ea8a7d0b5e04c43f487ff1d3629b472e84eb01560f8c2878ae9085e0cca74dc5a506163a6c2a1859117d2022c0748e47827603ea013c9e30f52291c169832d050205c40b7828300ea2a5c6a687a515663a6c5368eb300f62714013886711063b0c3b98aaf0d7e182c31987631c8e19e450c8c49016614dc0734ec3952e29f43b98aaf0d7e182c31986370cf2198c1f08a5b19e62aa2013c9e304ba268c4b0893d077a0ed4013812906ca14dc53e85af15853a6e2d289e304ba2a5c7588e9b0b2237543a2852d19c6009c27f840710ce0f84200888319e2296a6a6c9e30f52291c3d28ab304ba0b4c1968d4d154205f44808845107e2edc4168bf710ca07240e088ff11860ef470a83b5002e065450c89c502920d8475282b9197a29f2757c7d50fb935364f187a9148e1e94559825d05a60cb46a68845107e2edc67a8bf710ca23fc46183bd1c2a28644e281490e8e3ad46248a5b098e1c9436a8ea514fa1424203840d1be62aa26a6c9e30f52291c169832d050205bc14180751d5e29b475989c50f4a2acc12e8773155e1afc30586330ec21d8c33c80271892296c43580eb098e23046a6402793c6269447f88c3077a385450c89c502921d1c0758eb5004d3abe4f187a9148e1e94559825d05a60cb4761883f176e2fdc43288ff1186)))) (q (q (ReplayFast.packedGroup 6 0x399267ec7d30039330e26f873e911b32bc815898d00a2013c01b805304ee09cc4ba8e6d01220da47248d2f13010c4e815878100a2013c029888d062614142f3876d0ed6262468f8d5513310c4e067831306d225d44469039130931868198984911b014402780530eda13944c44313a05626341898995134240f44c285b10f0e244c48b891911963064403882b10862ff446b88c10f9a2f9431f8641080e103c0ca897d20561e04029804f0bce26144ca898d00da019c44689811a2614fc4ce8cfd089a1a141f089690c3a09740be8d4d198522364be902b131a16c444b80cf127e0174028804f1236014c2738d4301323f446308b330a9639b44b28f2105aa170404e857f111a3f0a81ed033019d40e66358d0c9de709cc779503398d6014402780530ede1db44ba8989203b09dc803c4e10ea61cfa189c0cf062625a463989a09e8f00e40c782948627033c18989a112321f3448a8cf51a3e014402780531e8e25d4803832b069639b43d282d31c0e2672803c77f0f4a1a9c63a899c9e8f033c02780510f020e94185839f205626340dd8f470626244c48c87cd17fa0a7c3d28b89133a026412e8d4d1a8638d27a3d02b1d1d2166815827704e63a3c4ba43138ea240ac4c68c6b00a2013c02987870ede1db42d889751312261413b8d4e819f25c40678969062637244ca88591341372e35a87d89b930b346bec19f0c82338646e88551e5d21663d2899d0626033c4b4897106de40ac4c6825d10b221a44318cf5169e1c943c384c70b6225f464e898490b3033c4b4825d0626347c4b882cd06de40ac4c6893f00ba04341dd83b5029e0cac3bf86a70e3e23cc477876f1196213c5a7861b1e5e11dc0bd817d03360cf442c8ac092db1b6c621431392da2654027805100a61db44c486d518d626843a187a5133a1b644cc83130ede25d4664c27511990c4e3a18d1f019e25a4028804f18d6014c736876f02fa25d4664869f0efe0c4c4664cc992d21e944ce825d0e8640ac4c68c6b00a21a9c30d81b31762195c478866f18b225f2650c6bd0efd25b636d8ca0819f033c650475f832a3cba067c97106de40ac4c6806d00d6019c067896d13421d143a18985132a16c43c3891311ae2f945ea8bcd12fa101c0ca868508a61d7c0f3496d8e6a40ac3c08051009e014c36c86db1332265468f874f0bce1db46aa8988819f1c4c81583a50f021ecc389902b131a1e0430a8c6b00a200e40298897019e2604670896d12ca0bfc29b903516a62e84338897d132a1c4436d900b0d4e1aa44cc869f0efe0d2c0fd496d99c21854067898112e20dbc815898d127e0174028804f1236014c0ab82cf1afa16942da85b70b5626246648867117a0edc1dd820704aa2b0470f85fb098e372c4be833912d933262708971059e40ac4c6884f1106372426383e70862101c66485269b93210c4038c19205626340dd897d1f8625b6342853316a625b26bec2cf205626340ab836f1afa244c48b8919109e23043e68fd10bf20eec26284bf1e8e40ca6bec36f18d61e1c36a86db132a19c46be471986de22ac5fe87cd117a244c38c4ce192e240ac4c689850b62372467089649b9318540678981205626344c285b1037625c41b7805d123602f417f90070a9625f426383e72072225445c88ef10fe372427585f9086e407400d86b52077387c3e95039a05626342d88c6b169e2fdc3c38c010a121b544ca84070ce219526e4d02b131a131c2d8893f00ba225445c88ef10c621fc08185f91fa610dc218814f003610243e890330fca1b8c39240cf92e240ac4c68dc912fa131c0678985207225942a182ff200d40e62d8836f02ae0b3c80f8cd3917217e2067c89700d6019c02880391fda136c2968d2f079a148c0678cd30ed2064c33890378372077a6e4c89712e20dbc815898d00da019c028804f006e014c29f8ba10d0a39b42298769058e101c17f89651b9226140488d2e9b9316c45828c831b9134363a98d0c846b08d4560503580d2019c01b809701d540ce49f805d12363f2612a8fc8a0631034817cc0f10fd323e36c899908da323a2e0c0a10b8214325f6c01905b22fb2816c3e10c61248e1f089229a2b31ac2b5873f04ea3452815c7a7134140a60fd86a49577199c55d502784ba0ef2812c3d10e7d408e32f865503a61a3a810c36f1609407e56e8b04a03b0ec462c501b8e3617e20a6c14d0be9406604c83d90a4d31ae63589a0a02f2f344d2501584120ed2809c36f1349404635387170efe0cac1da500f86661ed2800c5a50b4e4002635c61318d540361958288a017131c1f3871d1dfa1862804cbb11145401e0348067009e346a802c2771b593d5e5fb8f568cbb1ccc32e50038ea21cfa630c051009e014c4c0850918c20f841e784eb07a215d4800c56913113ffe04684fc9ffb114c1e6845486b30d645674beb82fa2fac4804d5f8696357a5bfc2bf16fe0af27fcc299052a04747fc4ffb84ea0a541a4c3470692010a7fcc223008523b63e188ec9fef19c45a94ff58e6e0c8c1948121042a010a7f9c2f705f2008a7f8c3431fdf03dc0914fed89b614b427c4feb892604840214fe984ea3c3a7f3c10f01f93f96280862f053519b63368fe3835a195a7f0c143016d3f7e3a88fdd883219527edc08f01f93f660418fd11faf2e8c2764fd5858e0a9a7e9c4c50afe3e827e8c1550b02) (ReplayFast.packedGroup 6 0x2f0c2ba898900d2259404081571932211c40580c5014625d44c24069902a01a4489902b131a033c4c887a5133a009c4be8b4100ba152c81a82ff12d22e1c4ca8c9d130a1e5c4d2836f0b621dac3c389991076323a034c05300a2013c02e8e6d019e2644013897d1682260440a82c700d2019c421884f050a326403a89650a96038c04c879720260aa25e1c815019e26440298051009e0174736802712fa2d044c082c7178638344b24bc380ba033c4c8802712fa2d044c0902b131a01b4033854b206a115422982ff07c2101c4b48b87132a32744c2879709d62fec4d24b878f4a267440a825d00a60144027805d1cda0b1c0cf81c10f2e209c4d28add1e5d25e6013897d019e264448dc74705da3ad2189c1b903cd01ae200850080bb2684189806b12d2246c02e82cd12e1246e48d8815902a25e248dc91b12262e1c5fe80cf1322009c4be89a107ea009c4be889700da019c22a844f0a66330a5c3c02712fa033c4c8896d8cf2268248dc9a1123625c40678991004e25f45c38985181625b475a8bc292db40ac4c687410e8626944ca85b106de25b43c34c0b930a0be45e1c96512e240ac4c687a5133a1c6668e80a302ae16c438c8d42970f033c4c8802712fa19e4036806712eb14cc62f493f89c62f8a48dc05d13412286353883b1a0e1c7a02ec273019e2644013897d2056263444b8b4100d61d1c170898112d2326c75a898512ca055c02e88bd118a2ff43e687a50f2e26744d2825d1a863e1c6a6405da05626346358051009e014c02e88a080770b1c1404027992e033c4c8802707f600ea0dfc40d08622b4443f403b804e0f3c1e8902b131a260463189a5037e20544ce84c707c231ac028804f00a6246c4c4893f00761cfc4ba88970e8a36e42b4497598c640ac40a87b28077013c01b8c6d007524fe815877f112e1eca48dc5ab0aea38042f948c997863e8240ac7a9134111f63a584db0e7d094e00c82d90391009e01380cf132231ac31881bf9076266460589a0824f131c36b8cb91b450176815898d00a2013c02985a50b4e26242728d14804f26840138985019e264433a899d0cf625a433189951a3a1034815898d098e24fc02e891b0b621b6c56888b911de21fc74285f90e4a1c7421a843104a6097412c847d003206fc5748645102a2b6409389150f0d20ee06786bf132106663a6827707220aea013c0cf1322009c4ce86751341031e0598b7e804f033c4c8902b131a31ac01c84c7134219ec3318969004e219c45e88f3018e1ea44bc8ccd0d4e2bc20b8c019170e3262063c50511923fb44ca89690e8a0144063897102e209cc17081b516fe0aec6448361052e0cac0cc8e0712f1066613983be818f40ac4c6850511923fb44c084c7018e259418982d12056263449f805d123609740ab8ccd0e4a30942fd8e650dba1b7c73840c78e8a033c4c88c6b00d2019c17c853701d61ea44bc8ccd0d4e18dc1479038804f141446489a11fda033c4c88663132a19ec4b488d7004e031c0b8819f059a25e43d0901682e30b144b487450a0a01444b88e3504e60b644bc81b516fe32241df8296818f268406789910cf6198c28288c91fda009c441884f1056201c815898d130226544b48745098e05c44b88e3504e60b8465780191c460f8c398816f039207145bf82590332026462280c68e6309cc69a4171819e264433d896902e2259400c8c7b062505c606789910cf625a43318995033e01a403382f90a6e20ec0744027909e201c4c0899512d21d14282806900ce0144027803700a639b43988027033e05c41558965013214dc04b80e2804f25a40298051009e39b4398902b131a25c471a8081172200640ab80c712f202643d082e7172a009c4ba473185921cc281cc4e30e7d40ce04082cb0505308e60c8c0680d7033c4c8867b00d6019c0c48c22a0031d2439f4fdf86de3f525b9c19516e523b633187430ed105c60cf902b131a131c00c882b109e220c0e381c5055610d41298171081623b2067c0cf1341216e1a5877e867b216c19e4fc39a7e006a7c4c08d053521b6270886c9e8f2d5427547f18fc21fc2661c40720562634028804f00a6261428483d707aa4002639c4e315ed315e37d8c438d3a30161ea865491db24fc02e891b013e026c56148cd82d2186a376c8ed0dd9033e68e80cf1341223626f84fc90b332443c3473185ae38d2067c0cf06271ea44bc40cf9342033c14f83131c6a225c4c2888d0e8e138c635873e86272684815898d0b6221644b288cd12fa0c4c4b48b6918850c4e466897d13420c4c36a80cf00da01ac0338c7305d6265436d840d133a1a0462b873103ce05bc3538195180a186a5b4c01905b2055c12e84c70bf222f445f882b110633d40e48e230c2e3162466c0cf0626268436a8c6b12da26543378fde914317d42ba88cd131121663c083a52056263406789a11f86265463988590e8e0bb466189690b621854028804f120625f44508b690a1a02645c4839f06963d1a5b4d02b131a0c4c4d080cf1f8626543d2899d098e1e046398859198626044b4825d0dc61b842d8893f00ba246c4538bfd19ea22f462c85f91fa23f4c35a8f88914326041f3806900ce014402780531cda22840be80e1013214345b488a299871d1c6358cc29d37150c74d4fc3934225b41894e658412083c1de4d1f88fe11e42fd4d138b6a)) (q (ReplayFast.packedGroup 6 0x42561f8844f09020f7a395c04306a21caa83ec53920f9424e37d8794a123182432a865f0cce06ca46fc8df1005248e67a8b2d0e3a248c218508f8a5e39ac04684fd091e34e4785908d830a0a72845cce50a42109c058804ea11305540ab8f5ca10f217c1bd4e6b811a39aa638cc710775421632f86590c121a3a841c6090cce195a825c41f209542061e7844ea0ff177466850158c12405283ec6090cca3472833c5cf0d523bfa832d0671af71e3c2ee81b120ca1cec6bd506583624192833d07d0f2a33c48338425208d41f61cb83990f221094308906d056a197a83dc339077941e62ba8c0685cb02cc17282b8a0ef01d41418bc10189326e2958c9aa0eb0e5c1cc804ea0e713fc4878090a0e306ac15c45fd8bfe17f2837c67308322b322fec5fd09f141b60278421208d3d2e3828f4aa0d70e64834c0af0571419e05a9048a0cb3e3482490638c2235ea7c6c3991f1941861748c4901c5417e1c6838f009d2aee3048aba90f721ec3ee437d86fa0c8a1c2c387070a013a82ec6110cbd416e37f86fd009d207640e87dc8ca702d402a8653208d41662368ec4a0af09cc16e8b28a0ab09cc16e8524a0a71f943e8801ea0a3079c0f2821904d9413e3808794a09b00f40c7504b8ce61962824c7050e0e013a823c5dd1da3138c29346079892039c07086070a9907ee0fd86a08e5f041c768472b81120a5a292c1af0ea20afa28fc51f0a490d4e397872b04490d461a983510085410e821856aa08b13745f490438ad203dc232804297730ed45dc828099c71d142968ce29b070d346c150418d0a14fc1758768a07f1dcc3b88a22a07b15d41f38e0118bd40e63a8839719e140d66128eac9a9b09746a6502b9926292a810c0230899405e193813d01f90d0e1a18341008540563328052a0271dfc7fdc34f1ff30d340214ff594de3fce3b68a7c841f083c80a4feb859a065c7974cdb99b627e21acca950aea2a22013c02706b13f2e0138fea9f67009c7f94faf804e3fd27c5c0271ff53c2e0138f0a8b97009c2e54b81804e2e02360c0270d811b3601386cc86af009c1ab4aef804e2bba593c027164d2c860138b208047009c0114025804e0092021c02700852b3e0138ace9f0f0c9c1908f55827a3eca7a5c41d0cb1322e1748c8a9e6f009c2c9858f00853c36046811902363c3c39e84fc9e03087c0c94ef985aa01da77bc22105352be60138af89da7225c5744d39804e34e2764c02703123c0c31a84911ff13b0e559836f148530fe5978c3e8693009c1a44e85804e19bc227844b0a96008a736c027159e1a7a729c51d0a4e14d405b4b13804e13940218aef162526760138751057e196c4ce86569c6b13842b8886d0ad2386608a8e469b0b05146c248578592067c0be861d118e23445978add106221243208643054e0aac11681c105020a14250812d040e0e9c08487e510ad383e39b873b1bdf196c6ce8dc3849606ca2ceced30a1d166601385990b3a010a648c7871922190242cc6db10b22f326dcc36f0f0d348e544876d156917b612d85ec9a431a8412281fa9a3b009c2008e630c6218d448784930442010a68ac7431ea9341e46d87f50b623002234c46903f92ce63398b3899e31c1c3ca4cdb8ed627fa661c5b7158132be0a28cae99731db44ff4caf827a15aa64ec0f7064d326e20d851c992f130c1f28430991f00842a84c8985fe364256acad50ca931ee74789e698e3053c7564c6d843e0c82635c6e51b91318e1f38c61881a348a62fc5a70be531161638c4c9867289c0be89ca98530b1c16989c89817055c16780c897f70f9c6784bc393f63f2c4fb4bbf894a120426a4b87980e25d45af4b7983560aea5afc08105aa3e2a5a0c16502ce045c01080e69647215466d4b05881a0f9c2638adf9da630024d2c2c7014602040ab8b05109603124d0cb79160926760a08b22933305f4706499587c211424c8c02103d12636125804e8bbb009c2ee498985ae394a4c0c6a91e0125f616790208e170b2c58246b18d623c4a37bc7330ded197601381110085196632e86588e131c2402c870a92f3002c56f4971859a30ca4b6c0151e1925a635d8ec892cb004c707490384ee3be2450c2cb18e105660308158913b24d470c489785a6348241dc4b71b851bde39c8dcc8cdb1bdc33648158e86240a38cc6fb1f5d0b8e1718f36819f14a4761406784ee3bda02ec60d1bdd016e12181fa80a72d7c027405185aa2272027c02700b500e64f081af154d00de5df8027804e25f4067899112da019c63189a518c21414815898d102a033c4c889a100a60144027805d1cda009c4be8b411302019c4bc89650e8e225c1d28039006e1e5c4d28db90b621dac79089990aea39cc4c4835f162e01b62728be280d31d3439f4067934225c440a805d004e25f4067899118d601b40338b410f4a2674034816f0c6620ec4cc871912ca152c81a845305fe101c4b4825d170e265445088d319552e1e38c896500ba033c4c8802712fa2d042a5903505fe31ac4b8806902de18cc41d87a500a601443a187970e1e3d2a4c2c0c512eb203444f471992e21e944ce881500a60144027805d1cda0b1c815898d12ea1c644c24975817a033c4c8897100d205bc40a805d004e25f41d28c9b193a30a41804069a056263440a80cf1322014c028804f00ba39b4013897d16822604163806d00ce) (q (ReplayFast.packedGroup 6 0x15bc8d9c3170d45458684c89fd01c629ac50b916114f546c6509836f148146be8d58042a35b12cc25b865ea3570d343bf51a99346258455089e313fe215c50c49719552278c52d8a7d1432291c4b889c4a34f073c1274ec39d8628524c2c0a31309409e5558a41204e277273fca55154640c473f51a58536037c14a4c4b84ea0cfc7788c4aa30f1a748ae8710a2f33a3c8c39157144e272c4f38a1b0db2419a05cd1790171178e02c85e2a34713748a384fca3431b6c6e4519f83620aea8ceca3115522acc4f18a47115e28628cdc9c7192a27928ccc4dd079e451a65bd15d1efe32da8cbc27305c2241a8caca5521ea273a8c9c29b052a0be404951918e7a15bc74b80faa31f34c47a3884c9a63067c698518d9c5622528c5c76f1449462650e83691465461e3b78a2aa30b221c47c4e459c8a28c25bac4e116e9460e5148369147d45e60a19178a3030dbc50d517fa16a2ad28bec13b0a4d45ee3b78a1ea2f304ec2b65177821e03ea8bac08b09f93dfe2358f7ea2e707d4132c26504493df62358f7c9c6338c4521517184e60b7414a516f9f7215ba104c72504121c728b6ca3f204e276a5a1cb43124145ae5328a5d180229228b4cde1131520763c5873e830320740c05167834e4596053896ca2c7286463b89c4a2c322844e1515f8ed6284a8aec69d048e1a8a8adc76f144d45668aa86db22af1dbc51651558ede28a26e9c7031ba5454e02a8710a2a31c0c0fa869ea1271d24849514f8e0e06b432f514d830a0a528a5d0f313f9452650d836f1401451e2b491230add4516619861ca2831cf439a82c305760b7c6d5437586ea281a894cdc71d6e448e09f90da9a431dbc51743118ea6148a0dbc1b703fe093a158c3111a420ac427283cf07a6448c8a0862d223244a457791450f520e82372c6e50db61b6455146e5954a1b945555145869a45128a0c3110b223484272912307a60f3c1588311091e101434284e522522bbc88c87a9069a0e848a290eb19dd44a627291290e82450288cc2770e8e1cfa875c27503210ac66908311091e13941e783cd2232448c158862d07ea2bbc2c5834d228a013c8a384d9216244a487551479a4244643cc90b0a28b091411f82249eb30e3413b8f588563348488c83110b220ac288cc3d3079e139435190df157e0c742b8814522310ac618882b10ae60f8461bd11d153e2ab461b8ab0a2871d3c28e5129872644a28a0c57106361cfa158c3110b220ac237cc27720050ac61e983cf1a420c4457782b1056f07dc35142b19a420c4457785970b16123c20286830cd6111c222844307a60f341e784e50ae6448c3d6834d0df213948a083a1071e09dc0b2804f0e7e1ca415882b7097203a42d28093052e29ac5228a9513fa3c844e15141871a2ad455689e1154e285c6358a44a27f12e402746f987260e5402785d70df212e289eca770b622a42891c145224543362e990cca1db09d48764319a1be07dc34f86a308d61c42187c319061e089288bd117223544ee2ae869d096e1c4288dc4e5223544e63a68d0ea23711b488d5137952e29b44ff8a471e42271289ac1450e9e174401b804f049a197a899c76b14d944c614d829505be024a090c11f02420a6a897c2dd2201432e13990caa25b287c895c76f14d9449e16f9100a1d71e4425c4d21862243ac89381450aba348488c8abea253175c027512786220f3c272911aa24b0d4414b511ba23615c2891c13d22430f3c2b850eb86220f3c272911b21d615c288fcf0b19f544764678b6d09d629aa88dc115027a03ea876c34905350c4618890eca23312dc0275117828a20ec027511589ba39d2876d0ed079e4374690804f09ca15a41e9883a9a4309346e98d20a2271dfc1a6834f07f2010a73fca5513ba2a8c53b8e7f137d4446293851d0a6e3bb2887cecf145d44365498a8f1522283487a89d6a2171dbc5104e7f881a39fa884c7c71239441e7478a30a20b1dac520510389ca39d2880c273053130ce61989e6a1ff289c87ec76f154143ee17a8296a1db43b4188c3cf09ca0c42864cbf70ed629548648aa2a1f32d8c4df50f78ce21d0c7a450f5833e2b9a879ca17058e2912878c84f0552285a877c27316d52c662eb8b18a1db0f3c272856921d71e4c76050e98226391a760cec121cf1dbc872c76b14553b067608a308887110c244840486231dfc188856ea1c71dac55550e194ce281c51a8a6914ca274436c8dc8a1bf0934122869ea1bb051409e856ca1b7044407d4c3d881a341c61e4bd194fa2aa45e88a5a9863131c61850d989c21d4c28e50d7945e43563b98aaca1a7039c0748117012d43465168a4313f62a4c72489c0a19f29a44fd8c1f138143362708ce4a1970d4416d8294a193300453b50c793f205f44ee50c58ed62ab2861c2f7052932460cf8c90a15742ac53950c1956629e42d88a929f7f3efc53e50bf955242f63b58aa2a1771b9467f50b9954a103452b4fbf94b62acc5578fbf155142de3b58a9aa16b29ec2d88a94a16709a411250b1955a42be3b58ab4a15b1dfc1a287b2a15716c454650a98eaa1cfa853c29505360bd404950a59aca29b2851c34f0085428613a8e76a13f1d3c291509d958a0a9a64ec3491939426e0a0813b0651426609d80baa12f03ac6d08c48838b05f416981c49aab13946aa4f6d84ea3db26e3c4dd1b8d1bce37986f5009d) (ReplayFast.packedGroup 6 0x18b4333826f1f6e0de6272804f01f215c20acd10f229e16445778051091e15cc1f08159079e0f4c20282b70cd630da0acc2b1229e2bbc580834d0b22162c2cb80510402123c2b983e10c4618b433086650cce1be426c83cf0f6615c41e683a522c2312c07c804f012e125c25c86d50c9246dc18f822504a20f1c0ac90990c0e29ac53d917f142e3c644fe41598a4e21bc04c80bd12be29ac4f08a5915622a5455a8a1713fa131c164872511e623e460c884f21e223042788eeb06f217ec0418158888f296c54b8f671565084646588bc80a301443cb8051040247548a7848f09ca215c1e785710b2e0f4c1088b5684cb42dc5504211a3aa453c2478265080a139402888570f521a141e78aef07a615cc1f0830b056e44646778275218d01468ea8265079e453c24784e5040215c45778597080a111c22283d3079a15cc1f08969219a44fc72380fb00aa04cc3cc8689186e2b8c10a821104261e7402891710372077c16282f514d6285c5228a7b138628bc1b1901f09d5014604b80e314d629144fe89c3145e0cb4028513f856e1e6461b4969a3aa09941e7914f09ca08042b8859707a615cc1f0896901f6015c89f9187186d44fe1e7896907a636bc7604969a3aa09941e7914f09ca08042b88aef08860f4c1e682b1069a0adc07c89690d121c2425c804f04c6469a4b4d1d504ca0f3c8a7848f09ca08042b880f915de0d342028443079a0ac43418729227e46fa132c9690f2e09928f4c7450a4d47168e281b484cb453c247820123aa099427283cf12d2215c3118571022a2d5e07d8057230e3b024b4c26507ea0f341e791d50402453c2b983e10b1625a471a879915622a9c5358a5914f62a5420684c716ad25a6132914f0b2e0f3c27282010ae203ec02a80570b162bbc1fa862d0c46123c8f487b304ca18b44b48ec0a2633c2c89851e98f5a0d5c346918704d23eda8f3cdbb1c890d4e515876b14610996132879706a52c0639e8563045d0d4e1fa914f15de0d34132858b06a618b431191d50402123c2b982b107c20f3c26c84e5079a15c407c8b010e6e479a580c34d160244fc19051e78f2a0c7c36a822504a22ac422f8a6b14b213ac2638cf71135479653084c7149109961a986230402453c24782650cf619e462483cf09ca0f3488c8571022a03e402182b70b161ea40b287570ec21d8c8888d1b237625c28f1c34904ea464a132c3530c5a188c100914f091e2bbc2cb858b0f6609941fa83cf09b20adc27283cd0e1215c425c91e181f2013a1a9c62d0402453c24783cf09ca0f342b8811501f2010c1a6872d0e5244fc1a951df93a2067c50351d983ee2b8a8e0d0ed04ea084c8e0513f83e644fa7bec6630cde101242bc6750cfe1012100c857229e157c2ae82b11efa08042e985d10baa477c33783d323b1477e8ea82010baa17442e988571efa453c2af855d091e0ac420286230cc64766027918723b22bba8eecaa913c62abc5238a19146243d45868d30a3b70d0c192420190ae1e5c100518f93a2299c5318a3520ce27b22adccf7117d08067be8857229e157c2ad848f0ae60ac41f08aef0b1616442f183d323b61014342866f2276477410087a904de477c7858cef044a09cc0b790bf23c229b452389e31462463c50c51e1a16e2fcc87051dfa2f2441a8eec30b045e2e5c13b87a9218f42fc8d490b721c21dac8638bf2a3b7453c7be88570cc6169433c858b07a6178c89d8fbf23771dac8dd4f7da29e215c33a848f0cfe16442024c3d943a273c5298a051a6228ca42bcf7d10ae174c158914f0abe476c5774857a29e475442b8f7d0ae60f8461b8857229e162c57783d3079a16942b9862d07ea30f42eb85d9009e47743a487070cbe1df48e2c2432389477654a8a7b154e2ac46758a58987b3df442b914f0562123c1e683f5221e162c577855f0b4a3ebc1178b1104ee472c8488fbf152a2ab453d8aa7187a296242bcf7d0f320ac48a7855f15de215c8edd1cf23b32c447604e7f829e2b02588c34d1621215e3cc914f0b16165c57791d51efa157c24782b107c239fc202866b0d06215c76051d784e644c242bc30b069a08bc65a8277156a42dc4af899f154e27844fe8857142d39fe2d283e107ea19dc33087ad0a9a3c547608c49069a08bc65a8277012e0c0c0758ab50ed639fc53b4f199e32270a7bec3d3229e15745718f7d22ba013c2ec91d7221d407e80f8894a3af07dc57751d58b22453e27283cf07a6453c8e9c77f0ade3a5c67791d1862a3ee28e7c5d10baa013a779c7471de5472e25b870ea38717142e4804ea35f09d439f50f994aa27744fc90f914cd458631683f904cb0d0c1328042a29f0f3c2728569079e13948a7856f1d2e3ee43bf4c2f940e30bc4d94e798ea239e28a7c3cf09ca15bc07b885b1ff2025c8d783d31d2e16941e682b12396175c2e985c7009e1e648e787490e0e1e748a7865f1e2a1a3c0c88243047a06c4222844707e245848e18042a39f1e64343868907e2010c1a682630f1e469a8e6c9ed02fa27427fcc77f07ee3fe28e5c3cf07a63dfc85851af87f246ba8e4c68f238f1d248a751bfa37e0d4a8e2c23d0449470e1958224a3830d2419051bfa1d60c82132c1f304c946f650b836f1489469e0f991a704493dfe2728e971efe457402751bb95462abc52a8a7715221b948dccd0717c946de311873ea36b))))) (q (q (q (ReplayFast.packedGroup 6 0x2b6467a86df0c8208a438f46f5850a185c27741a38346190233bc6df0e2a3b34560456180f625e21bec05124310d0e8a38f42804f009c33b8a9e804f009c86241619df216044bc4027954e1bd45588343138605844fe8ff1152a158456786c70b2e1ecc013837d14d6348426e85971e6b03dc5cc437d8db6348404081010d4e267c4af893b0aae03dc878837d0b4a285c79a8a7b0f6e31dc91b88a29e6b13845c2856f1a2e3cd22b0c6f51fe2158285ac61b12f218627f8caa70dea2ac40b089fd068619dc34390b50d8e489c7f88a7b159e040435385e91386267c4af893b0aae29ac91787af148948be04087b707d21b6c91788a311aa23c42e08bcd0e3e08a412d87d918ca1f92917c2d501022d545db8c071f2a160a913c4e10b8647cc69050b58b161bd433b868702b2489c918877e9fe30fcc3304f5f89fa3d7c39647d78fae21da7afce771b8d3d063b589be96af2efc26a84ab0d390d0e8628aa70dea2ac436d816113fa267c4af893b0cee1a1c91787af152a155c7a090b514f62d5c35386c5159e04042cb815f1ebe15045358cff0ede103c51780f71fe20d0c03a8a170f6e48dc45188d50a1a2c3c5e6523787d21dbc5d8861b02fe25e43e080a700e6204c6a180f117fa04ac48987869ebf48bc5538f4116ae2b3c0af85970d8e009c3538a7b0cee1bd434486870f5e42d455886db05f6008407580e900ea022c088876f14d633fc51787b7080e43c41f0844d0952050c2f34b578dea1ebc2b0c1590ede28bc8568aef0ac2184c5ab4f418cee1bd43448687245e1ebc17d802109c214d47af86f50cee3d043434f5f8d8a2b3c2cb815f01d603a40888b8509aa15bc2b583cf1ebd48be91790c4a46b2a445338a770b623e847d28fd10f0e48ce1b88eaca45f19dc37a8687245e1ecc3bd858b02b2489c918cffb1a4148be37a87b30b1648bc56786c71a4203dc87885c50b92013c0fc83270e7a2e62917c58b0efd48ae2d88db8a4533fec8ab51c3959e1dfa8b9c6c710c2098c73686a309621c420b0c6770dea1a240b091732456431427283550efe1b1c56786c5193a34828b9d0c50dea19dc34387b32452470c69041618dea19dc343868902c245cc86241618cee1bd43438689218a1ecc0b09228a45b1de41124d8b88da451a64ec0f71b163272915c2ef06aa16445778597182f061460b517385de0d5401091730efe489456782730112057c09180eb1ae214d484c517386aa16545778779030a09a46509173219606e28e1c58b007e47ec1ae803d04ea03dc8518c9d21e209148e152298b162b3c0ac92290efd05862a382f5011205846c852298b163c2c3bd922789a2327a912c77f21f60224567522386c2357a803d00721b30f6486c522191d6411290fc3f31cd5160e01a88b50b0548766b181de8233045c08c8296a4371cdc6a9521989c2215a37ac6f51569485e2a08ffea42b0d3c1a68b12a42718745a8803aa4230914191520f81f615b2906c1f306413286177818503bd1bd637a90c48e5b137427c46f58dea348435e815924161cb4650520b95de15742af9209869a07dc15b873b064d1bd637a8d20a40f16446aa46f58d7a1bd2396c4650e594816032805f1306103421a52038356013a82cc347030a09d414a472d8e5a12527c0c61320b11bd6309846d1f021bd41bc4c9d84ea327402145618e72158415b51d9a3b22bba7a0c4e102b2215a265c03515d2224c2654c658dd23d02265cac109963192822cf372089215e309846d10ad480600e81c8a3ff018403183ba99433fec65051fd9d1e289a269c4d3092947de13b90a3a3ee360c85151fb9e161dfa8fbc323064203dc8fb4ef58ede3bd247ec61311f947e60ce86eb0c8147de0fb8042a3eb00540098642a3e72bbc8214c9f88ca1252330c4dd0a721982028c3e1193e0142714cae9067a38a456051f18426063a8f7ce1f23db05542fd449d893a11628f5c08306720a228eacf430a8239da8dfc9d9192a283a763c099019131b62638a5a8cef19dc55a47299d8e46fa33bd13d0e521afc305867718d946fe0c58aef1ce53b1e10f86bf0c163b1c78547298e523b028decaef0efd46de5558a911c061c72782c2751e091ca639486bf218919de89e86c90e5219dc8db860b0c6e062c5778ec51ce6119478551b78d921ca476046778d921ca489e8ec10d92182c33b8636a30b02744b64ab98a822ae28b0c60d0c6d453e044829c9573137455c513f8a4e10f42904e6f8faa39ba4b4c4dd011e25a2094c12f0252032289ec62900a10d0e1a1837ca1e3410c2b6873d0d360c9a1bec27706f943368de8ab4a1930e4c863c395009d42c62338b18a03f0c6c23385708e530564858860b0c6e3cc463686778c1619dc39488b70d3d3ede3b58a769a2f0e041bf804e99c3067c6708d169eef43243b5913c9e63216c0c58aee9e33182c636c4e516ad312e236918696af11b41ef869d096a461a4b4cf370a01215e20b83de8e5713942b5856901ee118402142f185e21caa37ac6f51e6119ae636818c8cc3161c27c464989f2140404685528c4708bc79b43c788ce013a158ccb5064e09140fe41718592067c0b84159a29e123c02881590b223df2100d1851c4505660288201229e15cc15883e102b2424c3a48f770b2230dc0ac8201056201443a4879d229e1df457790930f2a0f3c3828f7719e2) (ReplayFast.packedGroup 6 0x4344534473185c21cc2150c689244e0a82928cad111de1c92913c675227a3b0478cc6bf1e311896937877d0c490a8634487a70d124a1415050ff94d23b0c8684be79d1e272c5008a1b1f0a2f668d0928e926327fc52d89e313122712150c9310d122f643428681253a4a3c87f87a905412f664988bd90d124a9433f92a71f0a1ea45f349318d121e9c3448747250624c289fca3d144e27d45508a63151a26ec1b48e48a21727fc52d8a6d148e2a5c4e283e7098e02040ab8bbc926343fc344913f0d0a4aa494e8557037e29f452d8a6d152e10342638d190ae6355476041bf8db648bc498925107ce131c0df910a926324c44c58a4f244e29c2928c76f143948be5248a5d14c2341c917513fa5521c4c14f8bd90d121a2c215913f0f4e44b289fc74709c244fc2999250a25b43fc5c98f859d1e28a25c9c713225a1ea463d8e8f220e24944b98a211292272c6198a2514361b6c2d8825d19fe103c9558f8506561dfc3538b931dfa1f127c2c25d05a64ab42c0857f1f094ab612e82d30b622fcc7ec83e91f0b34b45dc86b51f094aae16985b10ae62bbc5f98f211fb2080c1f487dd0faa1ffc00e81c91052209c5aa8b4f17ee39747d280ab1a854aa634492a70d024a3a953c689254a19fc94752a58d124a8e3d2868aa4fb27fc52d8f1f13c5305e1f38bf297b31a245ec927d0d0a305c94a929ca4fb49f494e4bd997b24a7651492978ede2aa294ad2950f521e9c87f82a1a52e29f452d8a6d148e2a5c50c8e4507ce10342638bfb1a321674440887f111215cc5d88b2f0f9a18645e8863f0542404294bc6db0ede288450e91b91449305e34482f70e8a4a4492b85950b2e2bbc29b8f0b182d2f665ec8ec0a1bb296c536900b152d2f6694b927d253a43fc344924d0f4e0bdc3428bd90ede288450f8a1d144a16c45824bd98f4e09cc53e8a5b14da2a5c1f3840d098e16745ec80991e160d745c4846521b94a8664f91faa53f1b6c5198a37237228ea94ec6890e8e4a0a86ed0dd241d49f693e8ec0a53729dc6a18a90a5332abc3548c751dfa186a94bc689252b1e94947527d8d121e9493e87a90f4e4a3c93c8be797ce28c44e58a012342286a5f3cbe721fb2a5c4eb8a0d234228ea5f3c68b192236ec5f390358ede097449e89611432467469882cd065e0cc4428884f19ea08a44339035199936ee3b789e297cf43f435386b50d6636ec0cf8d31115e0b341b1884d10a2214c427832b06622ec456c88c110ce1dfc5f38bcd23ea36d464a91ff0ae62ba425086769b771dbc50c4c91948e28dc50189cd1c6236ec2d88c90a52723cc39248ad915a3f52835d06b009d4a463a284e10ad615a41ea9110a51f455c559528d849206e2945ca9d0db62a8281bcd6303ea218481b51538ae223ac07d805722a54a2637286d7155d2ece5d9863ea50f235c5f28a5c9c230b8470852858e8a4a0e3b09256a5031dbc559527f87ce296a93ec68b09c21a2493dc7450a66354a913c3e717ca318446a86b50d66489a93cc4e524b149de0b7807522012e9e5d38d30a4b31d1c9274bd987ce0a5c14a807502de2f6292bc4e124a21482708ce110e61489e5aa922709d50dd61ba8a1ea44f489c27752518a3a0f5470c52278216160a738c2c913f91a2634490d69c3315a470c85709c8f061c1124b23898e2a9c36b899f12be24ec53d8be5081a236c46b8cff110e230447985b30b5e10d43928e810412422412a8e710bf51a26344913d0c161afc31b872924ae4962344c6890f3a009a42bce1f1cb91a2686b84e524a2489c3438689145e2c8c6aa877910ad2c8e9288aa7244e1a1c6aa8aef0d8e391a42bc0270f360564381885714f62a5452286d5154e267c4af893b15de49340c28a17037223f45718363080e1104430863f19fe077c46e85af058a2c8a93acb2f10c5391e0ac859114d6165c2b989fd0daa025c23688fd0ae2101c21e84411c8e45dc31f80e311aa3d4c4e15251a4a2435a939c773145d49c60418560a4a31394928511da23a42d2928c61324a149be5778779031618da5c9ca2d139631d450d49699e8625a45c08b930efd49b65528a43142a34c44ef41b7836e0f1a935cb810efe18dc10f835ea4d32a440ab89bea25f062489752678b22446a932c10f02c9492e1ad924aa4c72a4c5348a4313f62d7c4e05261882e394a92fc39d0efd49763a683970f29496e739856b043e044c0215259916e2b8a92bc6bf1c4a3e0292ac465241d47568ea872ca4a747ec232869ca4a311b4751524f84e62bd2926caef0efa492e0c29170a49312d425883dea0431544810524784262b8a712c1871c49189639d86250529491609b814101d1449620388fc85df0bbc89252438e1a1e52920c2690795445688a911a99371d2c64d5237a46e2a9a8bbc13322ed48fe0c58f370c9148f68ef82a7140d436e4e3819f13ed2fa65f48f43027a436a88dd11b17d148ee30590df0d3e3ed431b522188d6488291cc5b3158948de6988a169aa31d2c6a85205932648144bd5231a4622942311c55f0c453dd63a68f74a43328f45468a73141e48644dd523195323004539522f94ca29745f28a48a44f1e64013521982ae3e6a88dd0db1e853dfe309846d1efd43c688d8d5492d300f44b44d8b89ba362c28050c58c2624227f8c737052d3b3617a80eb03b60a7247ec4e511f9009e0138ab48453)) (q (ReplayFast.packedGroup 6 0x16448ea4ce185a63382158c2750561425e894872ca113001c844508b8e9e422a75aceb5212d3f662c08fd89593139456451358082470288bc4f7233144463089134a0c3184c88b46538e8a4442328c6510ca5039683080e4a11f136c8474c5f8aea317a71ac5d31c69486e39e921a994309a465051e78c764a228cfc751233d411e3a59046a0db1d2c83645318e9e14c27c6c74b1f1933c63a48cf096731d3c59c50ef8616479a820c3a5255d1cb62c8872c893b11cc24e42db85b643ba55dc75115753f9e3a3904088d301642344fcb88e61162099c1331fcd146628c8daa8447088c7e541a395d21f6456081a30f69264617d8990a4af3b2c1f652478bde0eea728c06100c60ef270cc6bf1ca11f6e8858b3b0d1224ec4af899f14d62a5453d89fd148a2ac4196836713862ef470c87db010616047214e1993fa0b1456589e109ca355423685970ae2386404b91771ae147a60a785ef254d46262d9911d829e17d20d1c6df03451f6e3ed8ae195620cb45358a7b154e267c4af893b153e158403d8283108a20fc4238bb7160e2b645fb8b6d10ca2cf42778bd7223a186c35a8ae11c7944760bf8617045238f22b0c32d0ac2211441f8847176e2c1c56c8bf716da219485a8b3d1bb62f5c35a87d90fca2b8636f8f710c8115861968283050205fc0bb856115c21acc2bf911ca2b71b7456051539562267c4af8a9f0d5242d2885cb3b221628ba375c3710dd61e1a885cb3b0f323b3a373c6e721d3069c3204f858ed6291a5ded0d516771e5c3d292d70f4e2cec5de8f8525221de48854f8589c24962799d24d1aa92ef634487a525ae1e9c59d84e10e8a1e5c3d4927b24ae2e4c29b913f1e6643447c28a29143e289450d89ad13ce287436d84c702ae02041f3900b177a1a9c2b985690ad61dfc87491e89987387c661510b89c2184c6aa846d1f02165c8a9500da312293c51989eb1c9226c27c2c76f1e671e5c34487a525ae1e9c59d927b17261ea43a292570a6e44fc55992c522152cee3d292d70f2e3ccc59d85570d122e4c9479155037f06fc8ad4b938c161afc31892bf0c652cee96b87a50d122e4c9238b931e661ea43d291571f0a1dbc5148a251442286c4d68a010db616c459d8db89f0b49e496b4b939e661e5c96b87a90f4a1a245c9860b0d7e18c431983ff02de2d5c5ec90370a964a3c45b869f0daa0f34229801712363a3c5128a211436272c50085b104ba36e45a78c7b05a6209c0e44bd98c161afc318863302de0f843d4876f143e28945108a1b135a279c2d8808105aa307c790889f0ae621248068e72972710ac799879725ae1ea43d2868924b640dc8fe928f1d1e3e1450d89cb17b22e4a92dcf330f2e1ea43d2868921a2496c514893512b2264c5328a8f147e29d44fb83671379496e868913f0db613943b7892512e6287c4a48a251442286c4d689e70b62055c04082d51e4233fc2b98581080e103c2b48bbf079e113c00b80cb100a20244018b55176e2b645a78f95179a3e943c382331c7943468688a2c9e671e5c96b87a50d1229f45368aa9127a25844d18a971566496c96e8aa125864b4c52d85810afe103458283e717f616bc2d9888110fe2ec45978b2b0c322f447998be4a5871a2496b925b25ba1e9421592c3248f0be42a592b10ed22bbc3be87790e6e491c14a52dd8c161afc3948632a5871e5c4e292d724b61e945598a9714da29f43d48aa124f24ab65238157134624f45188e451432313c16780a3109a214c4278b551016219c6ed80c902060edc6a692aca4b71e5c96b8689220e496c30586bf2585496e3cb87a50d124b5c3d4910725ba40dc96292d2a06f0bfc2a587690e661cd481b86bf0c6218cc1ff818715de496a81bc2ff0a961da43a3873300421ea4958859515de1de45ab903708aa0f3c35152ef95324bb653292eb951e4ba65528aa3259e294a973ca7d155225844d18aaf148e2a5c5598a5b0dae10346d184c71f7e2ecc46b85af0b6623cc223825d04aa3f0a958c54b0ed21cd42b48bbf256147a61ea91e8a5cb04442b54d7f93e626a46bf89e49beb29e44e090c11be94b8e24386d2a5c326f44d592df961e190296eca6d25b228c2969ca6d25a62aca96dca3b14824b3c51950d194860da486852d994fa24f44b089a3138a27fc5238a9706ce2aca91eca3513da30a491e4c098e8a302296bc7971d814b564e289ff1c92291a969caa114fa2aa454b8d1914b543868708a6ca5a32a744fd89c114ae26244ef493192622a82967c6a920154b365128a21143628c44d68fab140149ee270927aa597462c54b52c98c16343a943c6db250d268604082cb134132262a58c88a58f0f3c74852afa55e0b3c4d44367865a055c04082d51c922fd4721836706ca20fc4238bb717ee230443283c5077a2b0412d8e1ea58b15cc6aa52c38c6218cc1e781871d894b0636f8ac0a57f0f3c95ed15d1f6a1a8a95dc2f91d694ae675685faa56f183431852b585fe3ad2959c7470ed1313e1678c4ea5630f3c1ea844aa55f0b1c16589ae974f2e9c6a652ad803e0cbc75752ab8ede2a5a088c11101254aa617f8768a54f25b428452a58102342a94ec5b11e4131ae54b89d714762a446358a0c8d131a2415084dd0b221d8427e919909f10a8634487970541346620684c71a314a1653989ef146e274c8338a76a50727d435489f8a1a3) (q (ReplayFast.packedGroup 6 0x1fe0ab91891d5a01fc4c284ec80f3028c4038bfd11ae3e6c63b8f9f0c8201e491c483582ae02047a985f5100a2d7c065812f20a51f2660c8807108639523dbc9dd05a6409a22cc0150022004c3e4416b8e3e1c7412d8255097e12742d98fd90fc200d441b888f08b21a4c0f7816b000619045e390b4893b12fc36b8ac11d5a20d441c80831fb23a343db849d112a1a4c597816b15cd3e062a5868525513cce74a804e9d9f11b41bc4e958e0607e43098b8d88da1a9218ec31d0d4117b667f840f117a23cc4898fd30dd63e943f285ed0fb122be3a3888584ee2f7a394c2c7109e2ff46138fd50552459c284467f8cfe35a2186d271050106fe5c68a2f1d9e1e745c68a2f037e3b3a150c1890471086e35f872925ba44f431b41bf971a06fc4fe8a2f04360a8457c878f0ee62ab430586bf1152494a150cb8d037e27f4517821b05424b7486a423983d2079411e81b884372e340df89fd14d628bc3cc8a9514f62a7c3b98aad047216942d785b305420c345228ab1145e2a9c4af899f1276285c10d89e1246e22bc426885106620cbc5aa8ad91bb6325457492c0843729145178a1706c62ac4553895f133e24ec10d82c505ea270c0ab8c4f19ae2134428884f00f201fc5aa8ad910ce376c1dd825b0345086e50b8ab1148a28bc5538e9500ea335c4e18089159e086c0108a59081a0f9c4428bfa8437086c5778da5830a07a40f282630371335e0ab82cf189e212c7cd4239971a06fc4fe8a2f0ee62ab466b8238861b2e340df89fd1e663e0211ccb8d14d62a7c53d81bf13fa28bc3cc8ab1152a2a9c5828a590ee62ab45228a1715c2270c11c89e1061a2be44548da5011236ee5678f7e9b4b008417a8da5244a0d747858f1508ca13946b890990add369639e8da501c211b48bb856e9153157457787791ba50c365178a6b148a2b844e182f5154e0a846dd4239942e0d8c553895f133e097491b88af1152067c428830d0dbe08e26ddca2f148a2b844e18ab1160a29644af899f12763a54010807501122b3c816857304371dfc1498dbb03d2015410d502d89da22545aa8b2f17ee22ec2868509167a3f448c485f3014e101c25d84c50346113c35a83e10f6d3e065c681bf13fa35542cb87790efa475c8f88ae29d2b3554577877d211938561398bde9b770d7492a8f0a9b63182c74a4b8d8f522e326d3ca1913c627148b1819f05a2028c6d34bbd983213b25c6d12d167606fc5de8a2113ce28946d887a5145a1e5c2f18a311a6e1b6c7798b89032a02646a18b8d114d36c65108a25143625cc4928b3b0b4a28043d28a2d0f2e28c436d836f0f0e244c5fe88d71a86142420792de99231aa411d4bbd837e1e5c5de927b16761e5c2f18d3719223a3c0da8ef29a7f39b47604c918f2e2cec2f18d371c2a3bcc5c4819509ca02642d2850d114e2b643b78bd10286178c02784af24b64934641cf970add2ef63cb927b0f2e4aac5de81bf16761e943cb8e151b62178c9408c911b76320c81a86a70c2644ec9294c83a3ba47543b58dc914252ef60df87a50f2e38546418bbd2555320e17b8b3b0bc6489c0c481b903c2086c1368295043a1cec7814bbd967644ac3d2879725024a54215925b0ede27149568aa095c331dc6418c4e9153097469882cd10a2214c427882d15b21fd44338b3d1152309469f427da05a2a8211dcc7511a632520dfc27d037e28bc11d85c71d9d08ee0df8a2f177a06fc517827d1d9e2be411d8773155a182c35f91511f010d9e1749070847706fc5358a95133e29ec517893b148a257c13e8aa704f63b3c3cc8ab106ce270c2d28fd915f22a7c5828a590ee62ab45708703058a0b4c87989e10e9a0e5c01081ab05761cec23688eb0d4a064c11d81dea47f2a8435f8aae837f1e9c0df5165948e2fd44e24fb58d7e38647da869e837f06fc896ca290f2e4a5a0dfc7a9037d2f6660389c4837f09f42d2827b0f4a48fc5108a2d14362f643cb8a3122ca0a7c0df922717263b020dfca31144a28b450f8a210b4a155c51381bf160a496c89651658db625cc4928a0106de0b1c6dc8913109e2ff461382a7055214240d381a522c92f665128a1f0b4a286c5108a2d04f626b479085730f2e36c451886db259a0a7c93c8d01225a489c5ec90e4a4f31d1c51885e305d6139493c804f073e12bc2b78f97057a370487252799d2e11b4872523f84fa1e9489585a504f61e5c747923f24b649e493dc76f14f949e691f80bd0ede2a5c5598a5b25ce2c1455092271725496e2a580210d0a373c2f38143027235aa91fc27b0ede4b62904c6d7259d23f61f088fca2571e5c8954c2b8d5230aa8f4ce5d2169442e24684d49e273ab42fc4d1984d2061c4c8427d84fa2cec517879b1d9d09f659d8a2f04fa2ef63ce8ece8fb7376c2b08ae91c3e3a2a2b0c6b51e2509f659d8aa714f628bc13d87db14b210345228a9514d6257c4cf893b0542442c5588bbd23d20f9c5fd8d1911022ec45aa8b2b09de01ec085827d0ac147a65c98a9ea2f31e048bc50658e9e4192898c273226125a69378968a12f164484b508980c242228f3c6c7241144462129110a11f0bd484751d58e26479a84ec2a90152029c84e4e5585aa3952714d1ff1c51132e6f084caa38301848f448a9980222a288fcffb223d327664e8042a377137491f51998f0246ea717c2d51c5d22b616388aca253) (ReplayFast.packedGroup 6 0x402c35386b30d6a1adc4658c11041d1ade45e88f30e4a09541d685b70b6a2b048f78fc8875b244c47988bd075a17e2107c3e7098e232c60c884311062cac21b817709d615cc2c08e1f0efe1f643e9832b0f6a3be400d416b8f4a02e453c8a750f2e29f436d822d037e05ac94289d31b92083a0b5ca7114fa292c0b589130d6e16d40dd88f3117a219c53c8a750db625444c187f102aa160419c85fb097622144da82d50e3620d2442c6850042152c7fe47f194e229f42da85b714f229d436d8e2112a2260c4968fc90e4a1c7c2f585ef0d521ad491a8ead205a0dc44da82d507751ade53c8a7514fa1b6c0df876b1b7229dc107c8af141105ae53c8983125a232c41588430ac205ac4e982d302fa097475281c923d62ba43e98c99003905ae53a8a7d14f2235c5e68195149606ec342816b00420bfc92d81e503ce4ac410c8aee82d729c44c1892d0f9226d205cc22d0f4a1e5c05c816b126a25645478aa90b623f6410789db04ba1adc47188bd11e61fc47e98c590dc61b8444248e387ce05f47b546b793b609740be82d3155216c47ec899312b224d435b8867117a3f4c3f886e30dc2221430d88c7119e23445fb8b6d101620c442481c911c600740408fa31f2a38f2471c9db05a6264c4ac89350fa21f4c3f28ae9029e0cdc8b648858d6a1c5444e87f3829e17e23f8c91311e609742d88fa50f0e1c9463a83710d6a3ab235bc25d02fa0b4c465882b10863a9468181c90102007476987d2841f2a3c55485b11fb2256449a81bb041e131c11a88bd11e6244c7e985f9029e0eb437186e1113a096c35a8c58875b1e1c1d68724846b0f9c4658c191106307c277843700f6006c3e887b502ee2caa107ca8f155216c40df8a530ed62a8c81689bd08fe028c5088ea9110905ae0df845f017208b43cb81bf08b2083c3f8816b0b621b6c7ec8b050d6e22f48b485ec82d708d4215816a8fe32df45b08bd28d6f232c4158bd30d6e259c1698ed48d6f235c5e6819517fa350c04c884f0b621b6c67f840f178e1adc3e489c9134e1d1c13b82ed057d1ade169825d0d6d05ae22c830b0aae24f44d189e305a6097435b886711e605ac34887f10b5e16cc47186df0fe62b0248ed1ed15d1238e12e82d31dfe1c9435385ef077a0cac8ec877e8fe30b4c12e86b7117a05f422c8fd90fe21b7c36e88e30f8a3a942b0871515d239fc2fc48e3918e23445fb88310a1218f40e047f19fb20b4c12e86b711e63bfc71086b50fe11ade0be88cb183220ac4218d030fb607240408cfc841f08b405c84590f2e06fc10788e3117a08d42d886db1fb22c148b489290bd908d622c893d1346296c58286b70b5e16cc440887f17622d5459787db17a208d45f248e39196220c5fe88d717a6481459e86b714b6350c5e68099032a2c3c2658a048d6f10345fd420f845a02e422c87a50f2e06fc18585570856083c43388bd11e605ac81686b70b621b6c7ec91690bda070c23f891c8d6f06ec22c893d1346271404082d502ae1adc2d785b311c61b7c56087e50fa2007c0658805132b2ec45aa87da91c716bc0ab82d508b2388441a86b511c6160419c8f6e91c716cc2d7815705aa02043ec8ae90fca1f4c12a801f0e4a032c2f58f53100920d616a871d0e3e17ac12a88348d6f271423f80a3115e286223fcb5f1dc214320b5c8f308b2475476c816b0b621dac7ec89370bd905ae47991d51db238844718459127a2abc354816a841f10ac0dd81bf11962ff45e9820f205a11fc2d88d430db602645fe88d7167a06ec320819509961adc6f088f51db11ade46b87c925c1132e3a3827718d111fe4d187c91389083e46b91d50c7e101c10785b108fe1dac4cb447f97fa143446b8641167a232c5e98685085606ec3e48b0f0ed6284c7a0874705d635a2107c8cb17a61a1421581bb13462abc3e486a9138a1864010854b132902e611687970f4a06fc55290c10172277c0be820f18024024595420f85a62a4c8608fd9133624e45598aa50996219c45e89130ed62aac37487871eba083c35b847908fe3e827aec17d05a61f1469688c7119e234419b8bf716da20c442485091bb6326431e8ae919fa0712374c8af1d85132e169899b127230644158843109e2ff446b8ddb1a06350c632808101322f1c76989c1142a1f4c176874704ee007415f8195038902e63d28797045a2a4c8608fd9154a266c49c8ab30376409c43388bd12261dac55580b92172295c28483e711d2228c4538bb116aa2cb430c8b2b183e10cc1068f5c81731e943cb90c1154a2acc375895d12722a4c0df842b01721e1c374902d1382055c6cc8e7b066e132a816c68524b640da05cc68506c23b0c3a3827705d61da46c190a3057a152c57784650171409e0dd899b1272213c5fe8c010a12295c3e4840f0d0a27045e382ff0a964acc50a422d8f4a1e5c0df8a5d14ca24ac4bf894f14c228d45318a6d14d216c436d922f0856409c4e891cd05a6097477f86b5045a219c47989130e4a3e943758ead02aa41ea116c6db1dfe1ad4359825d05a6232c41588d70c3a08b463283eb10e221dc3f2803506e60ce45dc4eff9dfe1f12813ca690db616c451a897f12561a143b58a67130a244c403884f11ae31945e68195178e281c3a3827705d61da415d82bf0a960e3404c89b320a20b540ab801701912f1e1b782c7213926166dc88af140d)))) (q (q (ReplayFast.packedGroup 6 0x155c0438be50c2a09640b58bfd1d6630645be8e8d11ae220c41584e90ff21c6c39482d304ba0ccc2bf87bf02f22b9427741798fa21f6400e817903911efe421861507da21dc44b80348e53481448d896e8e37235c3fc833304ba0b4c5fe8eb318322df4415861509d6397441a88850f6a1efc016814f0fa2200400e80ab038e3e7c4b244e997fa3acc60c8b7d1d1a235c4278615058e309c643880f0afe13a4277807b0e521c6c0cf8f2f13451ca64f189670e51203e30a825902d62ff47598c1916fa235c2758e5d106a00b42628ecb0e3623e44f188c11f4109665fe8eb318322df446b880701020b540ab8c0716be307c065857f013a09646008b910b62278a12cc7d7066600120b5cc1917fa3acc5be89c512c6269c2d8816a810f235c5f281bf017201f43cb88e311ae2ff412c891b14b6021c6a14259817201f408287130f2e06fc47182ff0cf6235c5fe830b04b2281450c902d0042152c6a18a130132314c6b58b41032a0154828425997fa3acc60c8b7d1d1a235c441884f0c2a155c6138c8704b215cc2bf84e909de01d43f5920514b61ca62d8836f0e511fae17f92b50042496c2a587350ad6426407344e991ae321c27483ed000a21c405387eb101e03c212cc8d7190e2ff47598c1916fa18542758e5d110a018412c48e38376235c4038c190c2a238c04082d502ae301c60f80cb0afe2f943ebc01f0fae0fb2471cc1916fa235c5fe884f138a258c2d88d430a1202642078bc7046226aa45ac91b233522862068db6910b1ed4438800524ae131466a88f8906b18540028333190e1fe64e7891b13911fc6272855b8c1a446212cc8d717fa213c6138641167a2b12082c55b037e117c03e879717fa213c60c80b916fa096408247ed8cea36c2082c07d17fa3acc60c8b7d0f2e041446b8807017218543d289c1219e498c86089df180e027460083330fb715fc002471b91ae0ccc427819f184e19147ea836b12d90416082855b8f4a27ea082c797017201f40828bfd109e30645be82598f4a266c55990c11802142452b840f12362f1c50a41058f2e06fc3d288d717fa201c6fa9263010f0264118407d837e2994082807d1226096404344cb8b6617e2043ca3514c2021c115407d820a01f453282598db608ae3cb8a6c833b0dcc91940878b621dac4c28a6680fb02e40df8a65020a210c3cb8a6d250e292433c8a610b62235c4278a3513da185403e89d105a6097419980870456246c0ce422b93a20b4c50391df1e5d067653085b1146a25fc49589b302ae067419b822d067208aa116c4c50ab639ea0cecef9077a218c5a78ad11f4a1bac4b6408798ea1dac4778a67169e182c35f8db90f0e18c4503836107fe47da03ec0b9037e2994082879714da4a1c52489ed146a08b451a8a611366055c16a85b111ae201c30a807d010e06741158c350132028c50382319836132a115c97f12561f8447386b90d2235920cec6ab1cf608c453340878d5a3994533822b10c501f651a8a611366055c16a9287149219e44218807010e0ce461a807d033a028c14480cb04a2281c0b7801718a908b653688d7109e29944f6897f1256246c5038c65178d021e53085b1146a25fc49585571366055c1168087066e00d445a85850bea3594118c8b904572d3c4c2408794c228d42d889b302ae08b416a81bb0c2a067412d80870e8e08aa116c4c51cf623d438e422b837629842d88a350c2a021c13b84e517c635920cec71f19f20ef2095c4e52231021e4bf892b0f821fe43f0881f17fa213c4218a07058e00ec14181831cce069404380bd185d04163d28a68817306fc3d28797017225ac4a2892113ee27bc4f689f313d227d44fd89ff1cb216c467f8105117a3f442f64105881e24844b58bfd11ae350c5e68099032a2c3c4f2874704ee132c15f89c7121647e419985c1230902e63d28797037e08b405c8aa1153224cc4ab898f14e628f454690ab25162a7408289d9025605ae12e8fd91832210c5fe88d70a120ccc0b58915122e33d4460871f1fa6225c3f088e70ed61ae20b5c40f1f4a1bac4b68ac11cba225c70f4105820a04ae489876b1b722a6c4578a0e820b29cc7ec898f12ae24cc54c884f17fa48c46a185090d0a02642078bc7141e1d1c13b82eb0ed20af42a5836113761e1c16a81571e42170448c857f1f921f341dd40b9845a1e943cb81bf061602e451f8a37148e28ec493894b12ee290c71885b102d627340be80a5117a23cc4898fd30f0e08ac35a812b0106160474685f5113e041438d412b82fa16c467f840f15d21f843ec885d067604ac56091f9033a08c446a88dd0fda2edc72f87b4825704b40958d43114e22ac56c87e3201d08ae3e2871d0e3e231c467822b04b22fdc5b68d431d1a04b475640a58b6233fc20788cb18322ff446b85611d4a1f6c7468d4323f20ccc3ee8ac1014a1ef20b5c0b9146e28fc3d28a43045a28ec3cb8a471c6216c467f840f253e25dc49381bf061606ec0b588bd11e6244c7e9876b0f0e29041b0902d135e020441a87f10e3e1ad43f0885d06762284501874704ee0bac6c190a309ca0af4577846519051fc611587f104bd20d62c0815382a617d23f8c17f0ac2081c468871b90920a1a0b5c977124e2ff446b8d43179a026458781950996280a05cc22d0f4a1e5c05c892d1306254453a8a7114fa29e436d816b098e) (ReplayFast.packedGroup 6 0x6fc18c800487db36fc2f3431984ea0d2c18c82950eb62f7a18cc27507da063c11083191b050fb60c28aef10b61b142728c9c878b049c51943779c56209a12cc349008603dc1584231a1ea234c63a41c3800a02e40df416b84ea0d247c582970316022402140b984ea0d2c05080b90ef2165c798919281730d2c42d8b8101ee3c12050c60b0d7e3cc403fc63702b218ca002c797000a29f405c81bf0f4a3edc30586bf00da1df457781f7056e0c6403ec565064901b635f8f7e800b02e403e800513ee1e5c51f81bf155201b436a87a50dca182c35f869d0d3e11940fb807e80db2a3c55487a5154a01b42d88fd91326256449a922b06de0b1c4898915122e2464421884f17fa33d446087cd184e3f541548fd31ec6029c3ee80a103421ef2050c993126a1f744ac889d1d5a0f142f987bd01420ebc7b9406d94223aa413b806d217902862b983b507760cac2f887230efd00160df80b9010e001204ecb2d1cde1fa2043c6d50f4a1e5c04e8ab30dca182c35f8086813b1e5c36a86150dae1b6c8ea923f0c16021e34e869f079e07dc57840058172001451d8797148e1dac2d88a41010e340451940878d7e182c33c8d5680ff3fec8de4005800a05aa017c22f03f900163cb8087122606fc00289ff0ed648ac4fc88af13c900160028087122623cc0df802f013a131c8dc872504ba278a017c005010e244c03e80b9037e027401789132456278c12e8961127a296c163829f11e622f44338c750e4a02844e28da702ae17ac05f8e6500fd0286479825d0e4a31d43538867058e309433c80bd256e0f841ff8ffb0efe2bbc05082030bde02fc1de83391d590286479825d0e4a131463a8ed9033e0b1c7ec80a109d6225444d8b2f15ba20b464382ab1c9e05e2050c6a7117a219c2b985f10efe0cac80d402f922623cc45e8867005e08c405085b113c628644e28d4d18ea0974461874704ee0d84353832b06460c843bf8f97116e2bbc8e282c2814323cc76c88bd10ce3f6412c82d502ae11fc79085f91cf600440e180a10ae612fc7e4871f18820ef212cc91311e6269c4e289ab18ea1dac3c383ad04ee1a9c4df83610976360c8518aef07fe327a118c929129a273c52d89b105a631d412e85b11f4a1bac0ab87251fb23994756402f9db2185405e87f909d20b4c63a825d0b621dac7d286eb1fa61c947ec84bf08b201343f288e70d7200bc44b884102f100163cb8004817f0dac12a83ba800b00140438913017206fc4ff85b10ed61e1c4fc836f0c1604ac4f2409d8f4a2acc860876b0f0e1ba45554005817201f4043891311e622f40df8005013a1e5c8dc80bf0462055c7a7842b1d1a301c2bf87a51566041426384ca813b1e5c04e422d898e08b204ec09d04632b4c44a409d9d1a46e4206842b013a28645f288db11ba221c3fa88550e5e300461385af0f4a04164d18961127a2acc7e48446813b02f421581bf0e8e09dc2728be30f4a4b9a002c07d017206ec0438913117a06fc04e80bd0f2e001444a889f165e2b745fb8849020a13a452d82c7184e389c4d1893d1d6606fc18585570f4a40b45598aaf15ce2cf458781a7158a1f7c3f180f1902603c2082ceb30b62350c7d285091bc21bac3c3840f06de0412002c1bf017201f404388bd11e6244c04e879705fe08c427485b11f4a1bac3c38361000a378467f8459114e103c56c87e90c8221d40ca825909d613bc2b9807506661fac50243338e8e09dc15d4259810e23cc05c861524ae1e94871902d14ad00163cb84e90b621bac7d280bd0c2a3acc00288db110e1ca46a18509081e1f7c3f4880110ea02ac03d8e5d09de15fc1f64231853e48ac33d8a5b256a152c39987a5094d001675980bd0376001427485b11a863e942848de10dd6103c082c04d0fbe190441288010352000c05540058c2a0a7c64387a5000a13ac277857300ea1fac9158a5a800b3acc7468b7d020a15fc00280a71a8614347cf89a3156616cc2f5822d9f921c92082cb7d1cba00140838ecb1f422aca04ec1bb0f2e02fc04082d502ae041444a889f165e2fdc40688491d661f1c5af80cb013a007c3e887b50c8205a464c4105817e055c16a80810376185408288ab101a203a082c1bb0c2a02fc04082d502ae301c60f857f078a041446d880b0fae032a082c15705aa02040dd86150fae0fb40658877100a20845db81050fe23acc50c896f0b62170437587c2820b0b546438bf519320cdc0c140bf938a16c46dc8258810f01f405c81bf1832213c5fe88d7010e28ec4bb894b124e27a430a8797148e16c46a18c010a1228cc20380bf139a0ccc08289af1236280c16480a9033e029c153837712d904166038c1f013a1f6a05fca330cf2026405f89af0f4a1c6a05fc099014608c4501408780fa02e40df81050f2e021c4ff8bfd13e616c460089eb124225144b5871311ae185441a89c7017e22d44d440bf91ae0ccc12e8bfd0b6214242078c011a8620ac60c815705b202742e0822d12ca00140e380bf09dd20d65fe89f30b6230044f586790a12101c6a1809911ae1c6c1188d7e901f301c3dfcc1f019615fc3eb471b85fe00842a58d6b1dce114c5a083ff00ae1352274ca5b12362862253c4a707c213ac277857300ea1faa253c0211dce11542538bb509a909663f889aa810f021c0b5c45f037d021e46b807d020a1e5c05c81bf0616)) (q (ReplayFast.packedGroup 6 0xc048ea9209174218fc4ff88d511b62d545db880b1ca90cce0dd86e5012a244c60c88071086235c1998b530dd229945ea8a688dd31b943748731085620045ea8a431526266c49c89fb1caa2702400c93513262a3c51f89bd1caa27da398c63f25d51ba631f8a9886671a1431f92ee855b08c40438319000a138468682ad0dd2473c37b851b0e621b94199880105c2203e8c78a688e632aa45238aa11566278c55791d520ce4a644ff816f0e61200600291cf00461384686880106661d8c3dbc3d308a10cce1c68277066606541218d5f06420cac882876b0dca2a8c4fc92690c8249d43db48018dca1fe62d287d7216e1dac3f1ca91155629544df8b6913b91ba627090d91a190ab600282770e8a0bac12c91cf200d096613b838d16f108c618c90a50632021c00284e104621ba413282590fc60ab41f6caa9148e2acc50c89e3155e475464842ad8dd21fe4156827506960a541f6818f0abe088442d47f985f20ab615691048fd72a944ed86a918e90ab613286e5055a1dac5518dc913b91f8e3a28d52855b27945098a03142a419c4e442598be209943a2868b06021da437282c505f21f5c11f836f04b2169404a8913109e235c974919b0c7e2d9c397425986de147429084070132096439790db05590966372885115b218fc85e423f8fc6284a118c319010e001417f8c090d0a0964180823104ea0d2c87d90c3011206145778b1310b6169411f42318632021c00282ff18121a1418086e50fae09643a2870909c208c439d83dd07a60f6437b851d013216948e78dbd012a244c48a884f19ea1fe43f886a7236e1f8c1b787ea8ff32bbc2af877d03e60c9a3f8c77f092a3fea3f5c72f13ee27cc4fd89eb241227d23f1ca0f1422283450a920914091f5e52192db14791ef694189fa8e5f0b1c154430f941e284c3548a148463001417f8c090d0a09643a284e10e7e08c42d285d5239e0c3c11fc6a7047d0c3e17f87df0b2e2bbc2af809702ca2c44131830f03b603aa180caa915422a5c5598a5b24122aba11fc6e5012a245467a876b236d08c6270851d0a421c8c1ea84210162013c2ca8aef223e1de42b882630636469a043c60d010d05c65e08b5e817327945018a0d16be26aa04ac4cb0ed646c2043c319214a00142708d0d01720c643de80870a6e14cc04a82310baa059c8e7872f0b4a1f8c3b0857315de157c3198b1102de0d840b8423189c21d8470483cf0ae20f3432940878f7a00142708d0d0e8a1cfc05c83190fae16948e780870ae6165c577855f17022c441188361047e0c3c180816f11ee05c63f589ff155228644f18a5b02e227123f5c4cb1226245c42188d7118244343f591050ff2324c8ca8a528fd7279450189ab18523262118c00506321ef405c84e11a1a1f5c2d280870b2e2e043f5867907ea4ada043c4e10e8a343405c86150fc61a9c5c080f70ade0f5429180990fe22aa45238ab31432278c91f808704611fc6372915f220a1fc43fccaa513f6277c6708aaa8fe336e41b78913122a213c67a82a918ea0b1c4e347eb8f7a312400284e10e8a02e468687d7239e169418c85730b2a165c577911f0abe025c78a81f3064a3ad40718361058a026422f80b90fd6132c5548a47156628644f18a5b010e0aa47b48cf510a11fae4898917109e23041548a15192628123f1c7c70fbf474c3bf87db88c23fea3ebc74509c214742908729079a0f540588e090ad215c42cb8d7302ca1d8c75a47bd800a138468680b90cf61ef429b80950f864a442ea81670f8e2e041a78fee8f8f444c31847c38b2e2bbc5c08d868f7b19ec27087451a1a368417f80950e5217540b380b70a460f34318872f97021dec3bc8fee8e53138428e852107aa3bb42b8472389c214741ea85688e3709040f346f589221012374c2770e8a02cc1768b7e8bdf131c80586b30d6a1adc60c88430de90c6618c8004894f0f9c263900b0d661ad435b8c19110610dc00d903b09d50c663a28bdf09c211b418c8acf0ef23c2218ccf7f2416331a12cc5370e8a13840598dcd203901f603e82b68387367c8f8412b93c626644e240058f521e5c0958a7d000a3eda050c1892185001600281bf0f4a0284309831882571e943cb84a7038606fc0028275069604ac1ec825907da03e407b919323e2063c6af804104420d8442d8573214a17bc1d085f100b21354374890700ea13b444a8b4f165e1c6c5548ab3155e286487a89e28e3716c426546e99f661d943b1845323324b4a2f7c1c3094e09640df800504ea04ac1a583ed01ee464c852818f0442216c2b9816f0e660b845bf9197013201d457990c109da225444d8b070bde2a846658aae8bdf2fdc3b5929a84b3129c0e181bf000a0d2c13a82f721860a5c0b7818515de0ac442d872b02221a9c2d285e324b602f46cf92e71abe1b941b087871eee244c4638bfd0c3648c2095c1bf000a0d2c25381c304ea096409590e107da03dc8c9816f23e2063c6af822106c2216c2b985650be2158c13a873f0eb6241c03a85ef09da16c4860889515522abc50c89e3165e43d22f8ca8f21fa2a4a2f7c4ed17f2225444d8407169e2c1c1ef83e10996187455044cb8dca1e1a1f6c27505620c9c020803d23e2478a12cc1bf069609d4861818515de0964158885b0922121c07c84e507da15a2253c7a5037e001413a84a70e822f7a253c6130386) (q (ReplayFast.packedGroup 6 0x96247bc60d07ea2b22474c7470461238e1fa8e08916b06e48284885a1f22a6a423c275196a0c8407b91f1232520d693e8aa090431cd47d7856a900307cc39547f98c1607dc36086a28ecf01042438af08be31e9c2f847318c6a0884318470985fe3682312c0b720d917c63cb84a68bdf17cc6368ab2894f1ea404343ed9266255c4c787e686fb1d142998d5a866706ac0f340878f4a021a10dd211064d080605b8d60836f0cac90940b98102032a04fc16f03c5021e0438201013e02e42f881b7146239145548a47156628644f18ba7138906de04f82010172021c59d85a507da244c48c884f0f9a0ccc0db821a86eb114c228848909a9086e5478a3f2306276c6a689bc8173027c1008087000a1d1429b80b9043628c48838aa9148e2acc50c89e323ba0be495d8d310ed22a844268bb106f9086e05c80050a6e027c1008087167616943a283ed1226213c5f382f90ed2086c199d26d1459086e1f689190f9a244c42784e1043606de36d876f036d086e51f918313b6284451482cd04ba37dc1dd80990292148c22080e8836f286c4e58dc9140102e60028537013e080404387450172441c55991dd05f21da4345860b043502e604f8201010e2cec2d2800501721a2c0db82c185f230220dbc3ed1226213c61e88cb066647f41f38e8f228902e61008087013e2cec2d283ed1226213c61e891519ea235c6de80050a6e0b042ea80b905f2356489e8f190c4a4a3c38486e5221a131c38e87250d4e09443bf91fb06b606dc24a40b98402021c002874501710cce5328375247902e630682791a9d027e100808716761694002874509c2027c299868517420cc487f86e907da244c48c88071086213c46b87cd0bde02e416287688173129c1998bd5080e148c04c80b90e530aa46fb91808dd328c47228a6d25aa2a5a2f7ca2514c228ec4dc89f3065a2fd2253c375146a26cc4f68e87143d0fb68ac876f22921e1a198c68505430bfc604420f8cf60bdc150409f810e027c7604105a01a287204fc0872596021c1f68105167606ec10085a5041e28c47228aa914da291c49e896113462acc50c89c514b62a840ab82cf07ce131c2fc88bd118a232c42788830f9a18641548bfb076e0eec359809f08160cc47e44333866628fa1f6c67b172504160438b3b1b7a08042d280050e8a14dc17f8c091b423b0405e81bb020a0fb45368a971566296c55084a7117a232c4418051224a2fea253c4c7192617e42b98149094e2b3c3bd80891d99129e0ac92a087db462c107c3ed22aa45ec8ab876f0db628745138a0107ce131c6dc83ad2016245c44186b30d6a230428b8436820b129c5188e45155229b45238a97127a25844d18ab31432296c4ff8aa1058e041436e820f109e220c7ea863d17f5083e1968867117a2f5c1da88e91fa23f22082c32d14b60f9c909817f15662a5c26382c71346258449e900b0d4e1acc1078867117a23cc60e8bd71fa20414844840b1765129e77a83ed22f645548ab876f094d145e84485f8894f1b6c492894912e628742538a26863328747b489ca8403021c760800509c21d1410085330462021c59d85d10632493c28b913f0c2611b48c386a70bde28c452389e317d627fa2f7d0d107da45ec2f78333151d17be36d8c7b1d1e3bfc4e545178a661d1427080b31ac10c6630586bf189508c61758d5a8403021c59d85a5000a1d1427082010462493c345831905da302218cc31914da24c454b4319a27e43447478a25143628744e58b69135908c60028087167617542e8874505d608c428b9203057e0ae439d839f048a09345c64231800a021c1008b3b0b4a1d1427091cf0462385489f8319146229b45238a971566271452d89ff065a055c2638bf50bf223044234319a1a20fb48bd83191de90fb63b78a1a8667460c4de89f71c9228a218cc76f124a25244b98a29143a279c4d686db05aa02042f7423181660d9c2918245049a0f541ec86a484032cec2e8874509c24b2430586bf1726461c89e855d0c6e2bc410f8e72810f0c640028087046214dc29983010dca4bbc199872907da438413285f10fae372410089df2412273a1f6c0050a6614dc1f685a5012a245c46086e886670c640438005046214cc18086e50a6e1c2419990a50ff200142708d0d0dca4bbc3a287670e624064372800510022a4c4eb8a4f15220f9c4c048018402200452b89c113be055c16c8019019220145d88b2b02de05f470889fa90031aa490487eb139e23cc83388cb13d6186c0b78e1084032aac52a89bf13ba380c1f382011ed11fae354920918ea273a3b3ca3d151a2a744ec89bb14a200640ab82d9098e3da45d988f3080e201c76385268dd31b9485b87310ed62a449348e030bf10fb600285330a6e138494885730b2a165c57786e91ff6024c20383ec86030c0453646e98dca42dc39892ed0c7e2eac3744731946a4b6c52146e98ed61ba2394c23f140d1ba654892691c0617ea1f6c5370a6600943a286530a4e02dc02a8141064a44d46b1886103721d9a199c74509c23434175825907b2473c3a282eb04b2138468685330a4e02d402783dd055b15a425c859509b108c618c8087000a1d142708231055a1ca42d285d5016e148c203833304ca0fb437280951226245446b8cf50c7e28fc3f58aa2866706ec1998aa914da291c5508a97127a268c55989c5155e) (ReplayFast.packedGroup 6 0x171c2ec85d70e921e5c30487310c6a26048dd818d15f22c9c0d69082870729cc54c83830f2e171c26e85d90e923d0c27c855301be036c57c861112621cfc11e856f23a20f2a54cc3831e6e163c2af91db03e62be2539c7970b8e13742c886490b22175c2ec85c70f2e36f43a4878f009e184449886570fe206b43538ab1148a2a7c54a89e104ba29cc4798c5914b129ce465861b02fa27f2528c60f0df63f72525d0f1212528de3088980946b184439f4a13835a1962504c155076d281e10d8af894071e5409e857107aa3672156c611055927be08d8d1a93db06bc82849e5a0721c14326906a93b70cb45dc49d9879a0dd24ebcf970585188e13b862293a709d4490411b82ca045c08d84fc93a309e46d6471b809e263438d49cf8a7e2e824e6ccbb0bf1272620684c724a1271e17b9058878b290c1e28a409377234c7b449b99f9a0c921e2ca3f14760f1451b49b58dfe3f8a4cec7431d4125960d782eb133a2ca2498c965126126ce2f889b302b126be308865693570be440a443f85ee10fa4d3c7070832367208cc11902c920d63cb807c8f8f0e4c67840e381ee35cc0b280e28e73122c26a44238e0a108a03ec5f10c2201f206ac7390e86107c29987b70a461da406a80228653123c202407d8f4a01f204fc4b3096e195203ec4e50be2269c04f85a5055a446419480550b92175407c814500fa1c3c4d590f70ce2198c337840707aa3a5c2b987c7106a29b203ec07d173126ae88c809f134e0ca42ea85c90be21d0c02a85a50e1e203c32b840708320f540d98e970f8615cc3e38a7d152e2acc6748a5a8f8f1dac53b902f0f8e299a3efc50914f10ca62f8809f0652013c3d385e7084a44444d587df16220c9457789af1ff51f7e2f8855f0ace1f7c1ef89b389223df24d7c4610add0ca63a187a7065126ae12182471cb50ca62f38425130100be0178328847b090411e8656934f027c2f8874300b246b425984b70caa19c427291190365027e3d3809e933329f44ff8a190e1627124adc9fb14d22a744e089df16c6295a18dcbd914d9027e3d285f10c22027c18d85f10e86139480f873e9273291c70389e2863717c4308809f063617c2464c24d0e1d0c6e272874312721cfc88c831b0ad615c42cb89ab07aa232412682491cb524e63a184e50e7e261418d85970ae226ac1ea880e813f1e9404f442388461952498c3d513011f1e5488aab136a2a6a04fc7a9013d194e2118ac6855b09d4592409f8be2027c49c84e10f8e194c21391430a66184415646538c2213843a1807d1a1a194c21291211262203a49cc4e10ad61844329d11903c31094329409f8be218444ad85730be2027c3a1805900ae266433780530dfa24d40ca89650b2e2bbc49c81651602078439f8571213209d46b58ac907c2269c5368a7d148e28644e284eb2082028c8c649a78ed6299c5488a77148246c450989f9134a26fa4ccc09f0f8e256c156c5f100b2015c2ca8aef080a2c049248423078e0ab24adc09f110b016402b84e5078e15a2423ca6d14b627fc4f189c516c62a82407c65b0caa092c38742358e8619c40d6865a813f17c4308809f0be21d0c11a8aef16021be439f880f0cde1064707480f846a01f42f88aef1602165c2ca87c7013e3fec42380970df23124202880f12620f541bc857100aa42640b2876101c62212498caef160201f41ef85651622232638790f6901f08d403e85f10e862bbc580873f0f8e027c87586f90b2a3fec42388c91c1e0de420381f312b6195c36a8241101e089435387d71262117a4adc1f3047a48b2498c93114f22acc49b8a1492634a144dc893721ba099211ac5f10e8608d43378998846b17c43a18235013e1f1c2728c490be21d0c37c873f0ad6261413a876101ee42643b1809701ce22164ad8885126229a436c8a6c926324c47418a96926324c436c92d092b7203c22f88850ed624c204fc5f10c22027c2f886710e86256c03e84191192196c0d6837880fb16547fd8aef0b2e2b3c0fb807c92b7269c2f849378b6226ca21fc769087e079a11ac2350e7a428c36284650efe46cc2b642358e7e47cc58b86c70efd07861758d9a813f17c430885f10ce206ec3e38743134e15cc2cb859515de101458086f90e7e09d44d588c906f20f7c0f081ad04c6101c16282ff0cae009436a809f046a28d44f48e0d135d232657783d50aca1954588870e83c317c433881bb0e860de41ef81ad04c6101c32b81e10daa05bc11a87d7146908d611a8a791526430455989b3142908d64ad89b904ca08d452e8a6114da4794464922a846b08d460b8a4e846b24dc11a89f8926f1dac86e423594ee24dc11a49b9940e2834502900b141d256e187895b14f22a4c8608ab313672ffc915495b8f7a0b1c4d98b4304ca1aa45338a9114ee08d64ad8aaf14aa380c9158235122526ce422883f165a2fdc4d986a914ce2a444dacbfb14a926ce5398aa1215614224d5cacf198d269e3388743133313944c2c5690ad60f5407c89818cb6263432a4965896212b432a493995de2c0437c81b2926b195c25a865a92572c5407b8b810c621dfc1ff8ffa8f8f17c4331892b0f8e17c433186090e862bbc58086f90e7e1cc4499c3cd1c1d1f1e30487c6925b1afc70c92c70c6124ae2f88663125318243e187c78e561b443e349278ae20c6c490c60d0e7d242e027825985d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18442e3865712620f340d8856f0176038c704895b14b22a545228a9f13c22da44e140fb8f1636f407d815906f10c7e5478a4f180229c207dc3930ef6139402e80fb17020e0c3438041162208741e384050ace0c7a07dc6a70726174c1ce80f70c4215bc19283d50486197c07d43838d4e0e4c2d28b8100861a3c34392e308e212440dd8611130a0f7c18f840704a20e0a311c1af1e95171e3a48d9c8b1f25ac76a896680bb1e6402e4587877a13ee452886681eb28944d687bb1435017607a83f30b2213ec6aa805c89f713ec02e8af90e06431227dc05d1b1617642eb8f3300bb137402e85870b8e15a41e780f50cc201763cb805d21ad0d1e33286090e6108be17d8d9680bb13ec311805d04ea3cdc1a3822f078e163c02748018b222e0442d43c78726483202ec05d09f609d426e85690ad603e43958347078e1f3e4008f648c47017427d84dd04ea16442b5834b10b615a407c92e3042e0c841c983c68b1f03d4200860d1591157613b892089f7017407a84dd0b2215ac73a9128845f0e5407c822e80bb1e5c55692730f9e137440e805c83e7055c1678f9a80bb2be41c980f50f9e100426e84fb1e6e163c2af862303e6476c02e8ab720e513ee3e784dd01ea398c2a084011e8639dc2b784570f2e270c57c83931372090c0f5807513fa174c53d8a9515622ab44848fcd09f60f545e48b35142e2a9c16586d70f3a1dfc52286a702ae1a4c46f8f9a80bb157479b80f508021834398843d00b9188e1c88622956f03d420084dd0a8213fc2ae85d90ba61e5c3068d1d00ba19f42208ca313dd207613a860d10391f3e5688591156e1e5c5568a9524e61e5c7a180750ba603d455c8dab138609d43cb8af90726174c53d85a51abe1e74121878b148a0b0c0ab8a17059e3e6c3e78802956f2adc568c3f301e92ade2c88ab7158f1e5c86b4ab795f20e4c07a84dd0e5a3d1489485410ade2c449718fcd0efd2a6624d8fca9373137427c8f430a8239dc4dc447ba3f63c2c77b447588f611d42f94a078ce6269a501c41907bd27967dc925e930b1844800490989ba13e47de8f4291fb2fdc66c47a3a1e23542391c4dd0ad639dc7a1466d87f618c2211c5910d8e46aa07ac0f5240e108a329c47b086103d63cc87970ba6171c07a85d7085216942118a59152a2a9c53d8ab1081a131c81888fd0861149e16f82bc88471e6c21180f50f2e13742c887990ad61e742b48a4507aa194c3a587230a4e14bc776813b0cda0f3c933466d89ba16442b4856b01ee0c5c1c88d5f079e39dc7a2465394b22a9c5588aad0dae2a542638591133e257c26e8a7b01f610346d186ad0d562ecc46d88d7110e230447984311ece3da41f08255211219247a285f91e9e39dc2d980bd1f850c5e18b8b210efd191e0a78fc888471e64211451787a61cfa27dc0f7023a281a211c0f50ba6175c21484fb0846157402e4423884613ec3cb85d30b8e03d484b879d0aa6145c1f08a5914f62ab454a8ab118622a9a28bc4dd0c923d0c045860d24d5108e27d85c71b7a174c3cb83fb09ba108a27dc0f50f2e171c2e98263955a2ac454f86a901f5043e35380fb94b229ec5568a951562049c55340f58b221d2407a85d309ba15ac07d8569079e446c09d842516e903ee07a80fb0ba6137408787050c2216443a48984821f174c3e38b0b009e164485840fb8b2203d42e9874909ba15a42b583cf01f6043c325917d2229043e2e9864681f713742e9851681eb03d407d85870b8e355207dc0fb01ea098c52580f50df6098c55b40fb81ea098c52580f50df6183c13187490f2e176457c8909021e1e8c33680fb08da183c6d7410f8bae176407a860f0df6242457c82630f2e194c3a491c9130103d63cd84fb0c12043c131879709ba16443ce8569079e03d227dc79b0b22098c08784fb0f2e13742b483cf0c9213742b483cf0e921e5c3cc879d24ce280c36a861107aa1cfc13c8acd15621f6e5568a9f13c2291483389fc8c5318a40ac40f589ba15ac324911b01ea49aa27dc5910f3613ea323c74917d21e5227dc79709ba043c2b483cf0c92098c3a4872d1e8a2fa42a980df0f2a191c4f28cfa821f1e643ed40fb9892137430889311b3a195c8a3856f079a06c427d80fb213219241818553021e03823edc5910fb526be3a48707035a26ba3edc6110fb617642eb82630e9213744c08931079a0d0a3edc5910bae17643ed804e946f121c3bf47db8c221c1c3a485c704c61e5c26e873f0ca6471c73c868f07f6192413c465389ba0f341ea834284c7098c30786fb1d2a2be491090c72125193e3088653009d098e3cc8262863f18441ef856f0c9e0c7c12745178f8e15ac85891e084c7098c26e8517079e31ba28bc2630f8e13743088653009e03e42c8856a84c7098c26e87970b8e36f42c883fb08473d0c27c855301162e041bcc77f0fb61fc2131c3790f2e1a3c13183cd07a6471c57c426395f21e5c2e384dd0726164432483790d1e06b438381bb1b7a16943a48611238e101c1ea856f0f3a1cfc3f8831f0d4e093c12882630da611c41c1ca59155a2a545588a9f148a27f42638c5911e623e4465888311821ac428b843486f30e0c51b87c7079e108c1bc4a3787061d242eb85d9079a28da539c04f08471d24308842287070e0c3e384dd0b2215ac2b480f9078d18d60ad8d08870718d43cc83828c6b) (ReplayFast.packedGroup 6 0x1e544fe8a45131a091c11f827700ce0b0c1958099016640744e1860d16be2a7c40286a917622edc7a9861902c2186a11fc05d14d601b41bc89fd03de34a41c987950482091c3ce8a450f8e2a9c74a8aad14f613843cc8ab1152a257c49d822700aa285c879823f108a22fc713855d06124984020834d0da2089452c9013030e131c2b989e109f6053c2fd455d8f8e01745358ab1154e3a5455684e100aa2a7c904926114b108fe03687c7142e07bc69483930f2a09041238aa71d2a2ab43ce8a7b0f322ac402e8a6b152a33d456c823f21ea2784184834d0da2391a24ec7030f4510a61e78bbf0706323c225437b943e28945138bfb143906c612481b0862b28746018a26847f0e4c6a886d500b201b474a84e10e961f1c02a863f080e21b428e8e53016e08fc3eb868701ae036464a871b13ba46fc3f589de86132bbc39541ff8b663cfa0f7c79903de1e7452241ef83fe141402e81bf062a07fc113805500b201b42ab8e9507262a545588aad06f227f407d84290f122634123860d06f227f45538e95155a1b5c4cf895f06160e9428282270f0207bc2d985af009a1f9442f849d13c20974565830910ca235447890f50e4a0dec923430993fa0e944f08acb04ba1b5c4cf895f12760c2c3c08b55176e3a3427d8a1706f60664033830906563fec05e83b508e2219c41588d717ca05e227dc25d0dae43d444b88d71d5a4a4a24ecaad03760cbc5918a5883df0e4c306837913fa3a5455686d7133e257c49d830b074a089c3c08cff1a0207bc7ec840f14b22edc19789e104ba2b2c24e804d1582217c2ae8a1706f609dc03382c30656026427d83b48abb43d444b88db1d5a387c6ff449d874a2b2c12e814f093a285c13b806705860cac04c8586893b309c58690f481f72a9c55886d7133e257c49d830b153e1aa407d85b30b5e2b044ca88f11c421c7438f825b1f9212747468b6d11c903ee5538ab10dae0c2c67f80fb03dd0de613a834b06f103ee5aa8e8d01f510a61c987950e6e48541bc44058f2a1ccc39a8ea287072efc84043798f9e0f1c577432f8cfa1f0c495431580ba29aa13cd1ff1f922ba419783b48363184432f84e5036107fe03684e503fd093e12e920083ff1c1c67882490e92184432f87c700aa06c61ea8b7a80db2be43cb806c81cb183c33889b480db1e7403640dd8d7e3864314863680db037474a85d300ba06fc3cc85d314f62ac406e8e95145e291454a860f0e06169412781b1072e3ec4454806d080e2a7c07289e103fe27f44808c0f107d039606e81b10e063ec4203860f0e92195c1cb8e95145e017453585d314f62a542d29057062a19cc4fe888110fe2cb42a68a59065a2edc5fb88bf09ca131c2368bf50a1617e48a389c301320524072424f80ba29ac2e98e95145e183c3a487030b4a285c12788b911de218c43f8fd104f227848e38407062909e674a8a2f0e06089c4548278862b183c4da81ad210619cc54f8bfb14b109e61b1895f127609746fc88ff059a30944fe832f24a63ab4667424f97ee2b7453d860f142e14241b184070e32471c0ca8dfb13c107fe8a09138821f272c6198f2681bb1e743cc80dc81c7184437c40dd8f2e043c2e9805d037e1394071881d0b4a2a9c02e85d314f62ac455686d719fe101c0df839303de2ec46808a59153e1aa430c861b07c2037206fc4e5124103760b7839304ea175c02e834b172e0c547b682950efe03dc04980df01ba442c226410f81c6043c86b41ed898e102462c86470bf1043e13a810e81c701742e980e303fe2ab454a89fd148a06fc1c984e506162ac455386d700ba29ac2d285d314f63f644cf895f127610ac113855719fe07bc5aa80fb0c2a1e2c0f6850d114e22ac67a8ad910aa2b9c127855d142d093e20782c71df60694613887112da495c71b41ed8c2a2d5436b8cff081e267c4af893b044e157450b8b0f0152029c573896d1582236c46e88d710e6230442a88f324ae09e427581ed1c3d07be36b8cff081e267c49d88a311aa14345738099032a2c3c1278a1681f72ac454f86a9154e1b5c4cf893b176223848a986b10d5e000c01a87e1111e20dc0f780fa84f3103c5aa8fd9184e029c4b68ac102da05d470f8ae9020e17ca138c16f0471093e3a68c3883ff1c1c3a480e30ba616940ff8aad156227f453d8a45153e093c3a48a0713c1093e2e7817d05a6097446388d117ee20c40e081950a12101c82e41ff8e9219944d3410f89ca2612071c05d0ba6038c0df80e300ba1694087857303fe18242b9874909ca169457786d10e7e093c31486670c6e29645588a9513fa28bc52289e102de324c19682d31b1222f2127c6090e0e1d244d786571c1206c4499421194ae10b43ef41ff94b22ab45588a95153e29ac64982111805043e087879303fd043e3838749135e043c3048655079a3822087c74909ca038c51a87490bb213943838279021d07fe3a484e50e0e038c1bc86290cce1824935873f007a07fc138824f04f306c413c43798e921764272870701c61a3c0d68a35021f1cec32f83d50ade27948c840e38f1e038a07dc69315321862071c78b07260c5407184e5021e03ea18acaef0abe2c42087c5d301c6183413140fb81f615bc2e98461021e404a07dc5d30bae10a402e856701ee1cfc18a877f07be2e0437a40e38ba6176427280fb135e312402e854d0b4a)) (q (ReplayFast.packedGroup 6 0xab22aec9ff1332271442788671b31155630586bf172612b425a864b0e220f548ae44ad8c163b7224ec52f1579115e0178a22880b1e3c3c8814686f3182c360863703163b14242804283ff07fc53e432f8ed62aca18ac02f037e439c01782298ee628c20dfd0e7155d0586536927f1541037e16789c280f3062c31940738e064972036c6671e0500be3cd802e80bb04848c9402f8f2e01cc0368079045201e40398a95005e058403681bf01be1a245c9840701be2a9c3cc8ab100ba29ac54f87a30daa18fc46d888717f6105c52c424790ce01d45de40df809e1e64558805d14d6138484986fb0c1e050465780df10da15cc30a8407083e06c452c890d17f501e6556927300e72a54017816100da01cc1c88f7500ba29ac27080790f3a291412384b1096a15a42b8886d0ae62bbc04c80b31386044489a8b8713f9091e13b8f75009e0cbc06cc6511f1901ce54a802f02c201b403c879d155a1e64558824700e60de455386d708ce13843a58379154e101428e886d00ae2ac45228a170ae2249c4908eed1aa21cec72980d701b2492452c8629116a2784184c9bb192901ce01784e10e9601b40b0879900f20174027831501f210942b8886d0a3a0c241e780b100e5091e03c8aad153e0174535874b09c22ac4354849d10da115c1238aa72412394c52c4247848e013a22bc0990f3a291402e8a6b09c20e5458580f901621b542b8856b172e270c22b877d13fa0c945af81eb100a2384349449d956201e4556805d14d6109455383152412106c52c44058e96138425a84ad124e35421bcc74b084e1c148484247816e13843a584270a3a015c29a8246837f11b471a4073868e1552017c02f00e601b402e8a4b037d037e06f8a9e861b2d545db830d09d50c7603a8d7086071b7c874426383661c62114c70108d643c420240fb833e071a06fc6bf247618a47da407980f2013c1ca80de80f31c0403c40df81be3dec76740df8e6a1cdc8f9878d1b0501ce039802e80f311ac2728b1923e61de40fb86a080e7058403680730e023b3a039c16100da0c0c039804f0e661cd42358ea280e701b40b083030f2a013c23584e5163215c43bc831c805f1e7402e816100e61d3401781bf00da3dd43cc839100f227f436a827714d629142ab80df15620e445538aad14f62a544cf893b04c62a7c07d842b0d52419c12a822913c21c7c44d8809108a23cc72a88d713862b9c174819503310cbe7ba87990e1903c60868c7080f30d2c6af8b9701ee475c10981fc80e701cc3cc8ab080e700bc02e81bf142e29140b0806d0e260c5403982c521e60b344fe89e104ea0d2c14a818515de42c2039c06d02c200bc02e81bf0e260c5424b8a7b154e285c5228aad152a267c4af893b00e6213445188d511e207fc87a89e100f227f41a5827501e20404853909d1b3e488a03ccaad154e2a5402e8a6b03fe01b40b08713062a125c522899f12be24ec03c889f1092389c078c6d709f61b9c7568ac10e3a1aac5744079892e3a3436b832f213901ce24b805d037e2a9c53d8bb116aa01cc07888a711562ff456c87cd117a0c2c522805d14d62a544af893b00f21b9c2d9814f06da3f4424e40f1954e2a540ff807993fa1b5c522805d14d62a544cf895f127603c44288cf515b213ec6d186e70fd22b0443a8e1f00f20de2214c18905ea0a52078c9fd148a01745358a95133e24ec0368079153e03c41b0909c81e301745358b97085203dc3c48b8113a6158c42d4079869609d436b899f12be24ec354823b0c3627840b78f6d052a01d417a84ed138616040ab807911e6041a039cb55092e2a9c36b8a4514f601745358a95133e257c49d8073114e22ac67a8ad910aa13ec65586e7190e309c4b68857158101ce53d805d14d62d5454a8e8d092e2a9c0df830b148a257c2ab81ff00e603c459188f714b103c60cf90f5161a3a3436b8ae71faa235c479832e80e72ec4389899f12762a7c8a985610d5e029c03d87c101e201ca293c1a706d60a9a27dc25b0d5a1c7a24ece7b0776096c7144429972e1e5407b87331702216c2b98adb24dd0de692b84ea865f3b645be81ff06d62b0408386ab1bd9041e76c8b7d0e3e1c740838fc8862b1c34027830381f20e543ca8735104216542b5402f8f3a00bc86b41ef84e607ba11fc1af210507be0578526822f0c54515402f80da058408b8f75072209dc382804f01f200ba08bc06d0e92058402e81ef06c20e5411f86090f2240541978cc90606045c54a837914d5045e624854d1a36059408b80bb0c0d0cbe3338928847f07bc1ca8161047e07bc1ca832f085205843a4804f0c2210747a4442982c219cc5394393a11210da197c4e5065d0de653d8a45142e27f44d289c2865f058403681ef072a013c123c05d110a0ca432741ef89ca1d2403681ef048e199430491af065e238a123c1ef0e9201b43ca86d50f3201740b0823f01f218442b88b9707aa1cfc1bc824715610de62148e0e848f19cc3ed423f8e0a013a0f7c74900da1e54382879902c207bc304804f01f215ac2b88309079e1de43be863704260c920f7c06d02c2017402780f90ad615cc61b8a6b036329641f38a9e82c301b402a805d02c217c438388350e8206c4678416180da07bc53d8161093a435c0b0c06d0f322ac40f78a7b00ba29ac6948a95133e257c02a80591d2a0e4c1bc879d155a) (q (ReplayFast.packedGroup 6 0x138c2ed8ce486a30bec044815f1b210bc622183df09021294237403785de138c20b80b1016609ac14e86850792034401087330e760f4c930844d0952013c01b838b1942179426882f085df0a7406882fb00420d4413982ef08720224066835523ae06140eb804307960fc41c284151b2910e616d835085df034404684df09fe0bbc247921686a30d4405d43c9805e009a1a8c29d0d0a426406882fb004205040ad8d910112034c0208351087210ec1ec83d50792124c5cb879d1d8a06fa1e4c14101a6426424a879d172e2b3c76043518282034c1f8844d0667122c24683550efd0a7606882fb053a056c6c8808904d602bc0108ffd047206141498043091612343bf429d81a20a74349866101a21a4c13582fb0042099c0f381ab082e192a14ec26b01a20bec0108089019a0a742288415082e013c05d826706650a761f88351008609a4356426b81a20bec01086730d5e09ac027841d08a612ac3db8bcb178a02ea135c67305f60084068814102b6364420c808908a6114424480d386a2490402140d181a2015c1aa80d281a3008417d826b0ce61abc06886470a6a013c20e83c906a21ac414e81cb0cb61cec17746b18ce62f8405d43c984d619cc01083f107911abe0d6826703cd034e068826b0ce6191c17d802101a60a74355804f028218441e584190396196a1e4c41d07071334227426b8f3a0bec068826b06aa0a72135c2fb01a214d4357838306a20b6c05d81410c6a075c1e4826a8d5f1cec5b543838a6a034417d802106aa2dac16d873d0176050431a81d707924252135c535213206140c4854b01a2034c2a0854705f600841a880430d561ab4091826b0ae60e0c357844f07c202ec02b81410e2230dc5cb877903f51abe29a854709aa015c05d827305dd1ab635581e707960ad40dc46ab80b2015413381e7006e0f2a349c2fb00423644229845102be1224328c351211a010a1e4c4170c8e0bec01083c903ce19443258d330356198620a804e8ca309cc325c1b900aa02ea1e4c26b04ce0f24644864b04ea0f5420a87111b8206fe85781be8c970bec5b5464785f61cdc5b5462b8c1219943184229955e08a43d9808d155e01f43b88a8a8c5305bc30e46078c0e137c1fd890e8c0f181c310c08f007e3c2c3b282968c0f023c01e873d07f634e428045d9997614322ebc08f05f2150c78680ea895b0b340cf8b1d19290a2e0b783a50bd2176455486790cea18ac52d8ab3098e0974303828b0c3e138c25685f30bf616940ab89c50bae14dc71d882714320b3479244ad8e8a19d4559825d0bd219e452d88bd117e20ac67a82531ed2271436a91d50a6e12b434e851d0a4612bc705461f8bd229f46ea8cea8c0f19d4559825d0cf2296c26383a50bd218ac0c585d915162aa40dd8d3910b63fb45188a7d1f26103492888ab0daa475442a923b1eb634c47798a188bb325a404345d7874a2acc3a284e31cd614dc1458c930b4a147471d8407187e28622e9c25d0bd218243318b9d0c6205bc3538c5911e623e441588c104a6324c4e282c11ba90a2e53685e90ae615d4545877f0f66021c30486630c660a2c2728b248b5f226c5aa8b2d117610dc84485fa8b0f29b40b085af0b0e2a2a2d7cab3074a278c0b08a5b0bd2021c2d785c70b9f15cc7bf45c7913616ce2758a6c8b5f183c67a8f690daa33122c3c9e314b62a8455985870aea131c275903d11362d5455a8a7d165a22ec3a28bfb1c46324c20389c50b4a14dc6b34587952e1e9c55a45678a1e34542f8450f85d60bf42b3807d1c8a291c17b89ff143229b417f89c514620cb44d0850f14f9159e17b82eb14320bfc17e82c515160c5c2a2c7a7152d143e4ff8a19148e2714536874500fa28c41968bf5107e2b746228099168a1ba218bc9ff148e27145368961127a17a40ab857520f244dc706889f16aa1e942d688490f9a22ec5598e27017e082c95c40c591d23f9c2a285330be229b454b8a7d18be2a2a002c5e90f66291c0ab85e91432028c28282cf000a164426e853f1d321cb475b8aa107c20ff403a8ffb018a1dfc40286a71f7505c60b8809913fe28c43d48a47065a27142f485f114da45945db88650f4a1ba452382d502ae2acc71783bd06c2097415c81af13c505c64ff8a310f52291c196817114da164418b8a7d171e3fb41e791a2862f27fc5188a47065a271416a815720ee291c4ff8a31065a05c453684dd0b220c5c7a283cf1d2e45ba18bc9ff146217a42828a47065a09e43a3817114da164426e8f450f4a1dfc1e9873f07f60f3c8c88e970ad20e7441d85e682e3291c4e2817122c909e650c8a3113fe141419683630ab9070e50c8a47138a0b3c0ab80a30bd214144d18961127a1e9455981c3062e28c46278cd715c22134429884f00ea16bc2d98bb110161fd446088670192143c05f8d4d076e1fa456089e3065604243ea82f704f2007c14e8d1f085e05bc0c4861f15410c5e3d28ab3138a055c1a5807d0b221dfc18b855f05ee1d944f18eb71a9a01d443388070189157e13a82971f16023c1108042862f01f41a585910efe13743d289c50a0a121c24886c50ad213e428085a50a7e157c7df41c38f4a0d8472282751abe2e5c1a5807d01ee164426e8801062e1dfc2b48acf042e178c36981c309220a543b284f88ac715d465f455f80ea157c0628ee11f05157e545807d09ba) (ReplayFast.packedGroup 6 0x26e00c8157100e213c44180c91fd6104c04d887c8717391487791488713282c1b78a38870f43bc153438392ea032a05bc057016d0cfe43888770fca00d42508208861f28342d58a0a8567148c7f0851c816b0cb47168c1c812b025415087450a5a2d4c3b482eb0a5a0c4c19f8350812b1e9c3d487970f4a14b426d867b0d0a1d8c33880b5211e02540598e13093a0d44259890f0e5a3c542f28cad0736075415c4095812a34e47f68d2f01160fdc02140958f2e1e9c3d4852d09b61d1415985230a3a026405885a5070e0e0c3728095122624544278cf507160e8c1e0830f147a27d41c48a0e878327cc51d838914190e8e7618a4313f61cbc50a430f861e316a1c5c9eb146628141c4c36f0e5d0c3e3de86a9061e46c43978a4087072acc54b8aa114b60e0c5544387807a2b3c1c3815982b21cb21c3c03d1b8a179425791e713a10e0e2638aaf23aa1aa438e88f311f2232c46b88c10c3218fc1f0842d0ae63fb2159c7970f4e14b420383d5079a3fb4396877905660e0c1bf8ab3152e2a8452d8aa9155e131c8ea8c2a87070f6415b437f8ed61db454242b3879a14b439687971bae0aca199c3d919dd0ace6ee8a30816b1d8c3d387970f4a14b426d8745016a3fb4189872d1a721df43bc89c7229a1cec1598bad0a4636cc1ea869d1d810ace05a8fed1a7219c4296868506261d8c3be914d0e7606148b884db004a271c48787a90f2e1e9405b80550372077c8b98ec0816b1d8c1a8833f016a09cc1598d390efa4532159c76304e634bc04783f71e16453402140b58666136c296867b0d0a0f3c1ac8351067e02d43b187a70f521e5c3d287451b66179402c82b309fa1de41e98abf1a1a3b02159c025012200f41e9826d0326077c159873e86b33adc2c88e7c86a314b426d87451ba10cfe05b814306670f34671431389b641ca00bc01715690bee3598dca802f1e94215816115422acc2a288cb14da220c26382fb086e2aa45958017119605bc0be817f13c63ba450c8619108630644d1893d0d4e13ac2b98e1f0efe1f4c195903300350bee5368c190c7617c460a8a8a85e33e4c54542ef90fe2fdc7c942e38316010a16dcae114310a764218bf514d90a3e19b82d504160a240408a6d1fce00ec50c426b89ce150c7838b8e840b102c56141538af2054a0dec61b0e3e233410281bd0301099e5318a810aea2a32122c76d150d08be2208c4883af1c2c42581f2839715d42d38aa51902295c7c08741028d06fe03a890682c70ff4281415f8c1e19c44b2415b8f2e051e3b68ab2826734540d785250ce2035c82840ff87ce305206dc3e717622d54719927709dd00de2778a6c804f008417d86af004e0f041e18991009e49140a0854101c200dc0c980d388320fd4227409780862e046a04037807a025a013c15f006e010c01380210ce60ccc20c8162806f009c3398132804f057c01385350a82151c2a5803705f600841aa87ad02b61114224843d01fe194402180db030a32840699171251903fe1aa82fb01fe2dac1248485146d03fe1aa82fb01b603fc13383cb049a09141bf838b037e184c73640ff81b60f241aa82fb039606e4117879d0bbe075c3f781df01fe0f040a341d78f3a015c388804103ae0f2c1c081bf159e118c0fd422f81b601041aa82fb009e03f422e8249234a075c11783ca84931cec39e83de845f0d84027807506aa0a3c3ce85df1baa0e8c25c8d4b05621b54912857309da22545a787871569072e8eb81d7039e0f2c5b783870e661cd45cd804e82b70d540af80270a6a152c01b82fb004208bc13482670086056c19983f118fe0a7422783d7049246940e5879d21520e1c15c424984e60a3c11c415b806e0bec0108d7102b60a72117c35502be00dc17d802103ce09ac16d8b6b1ae23fc4117873b04ea056c124824b048634fa135c15f1322061402182fb0042079c1aa802701b61aac135829d87e2013c20a83828493009c29a8547006e0e24117805904960924068879484d7072c13581b882bf00dc17d808902be35c2135c3870c6908be17d80210625058e1f8844e826706141348990804f00dc117815b00420bec073808d06a2058c1aa802702660334021818504d2264489886730d0a0cfc1e4879d0bc904ce20b841501a3178401785e6804f008417d803701ce02341a8822f02b6058c0688419082a013c1718133005e129c58980271b4904ce01b822f078600dc117802105f6039c0ad8415009e0b8c1ec83d7082e10643ce87a90eaa04cc147873e8267008417d8037045e056c20a804f04ce1e740998b9707b20f540ef824b04861a9476040d180420bec01b80e7011a0d441aa8163019a010c0c28ca1214e3bc439d82692196264433981b904861a243418225004206e4125824300b239b488585cd132219f43428a6b06b230da066c3f108a2113434184cd2216122c3bf403785f60084068826b053a19f434283c905de487c05980b106a20d5420b84e30836486c7298b6b052a1ccc066818503ae010c1e583f1006e0bc4226441b81a209ac14e868507920bbc1a884170f3a02c40598021067e1ebc2f2433f80b212a40dc844d19420fc4021403785de02c4135829d0d0a0f24068835101fa02cc010843909c60cfc1248ca100860fc42318417006e0f7a19fc04f0746106c19f8275064e07dc02183f11b2910e61c5804f0836)))) (q (q (ReplayFast.packedGroup 6 0x8be42c8244842720d41d08d850282084c3ac873f09c608ba109c213045f3fd46ea8afd045e28645368a8b0ac62712117c22f04cb1db4505422f9f561db44db42138e8a138c29041bd84220ab4066883500ba216c35387a50f2e1ea43d380a104ea0d2c13d82c505ee0b847d987630eca1d6c109829b232601d4088803f020200f41ce8327043632d41a4869703660d8439f865709c60f447e78971037a26f453a8a111f562a3a0decdd5037a08863c3876d0db62a1a0dec913122a232c60c880711062ff467a9219221248146fa831f22d621646ed86db0379084e110818e8423017442d86bf019a20d40fec79706fe2a2c3b88aae824f2aa43b68a82819b017442d834b019a2e04367808f0abe3db43b2862f0a050336066805d10b6049c0fe885b0f4a0844369849109be13e2108cacf011e22320fec7a50f522184050827506961d943b0853f052a157c01291f10d8a07f412181e6824f0ab4066805d10b61a9c3d287970f521e9c05082750696357c1938361027a084414b855f1fb61b14243849109ba15a47f6872d0b4a178c2f387610eb214fc1d091cb0966240c6ce819504262a5c5598aaf155229f40938a5a84271b942658f77122622e446b8641137a2a945478b4b14a5084613a83270eca137c0edc4f909fa124432e40cd80ba216c13a834b008200f410b855f03b61d943ad84dd0a2e1cb202ec7a50f2e1ea43d380a104ea0d2c3bc816b1f0e017469c85a1138e167c0fb821300460a5414d812105c21d8c3b2875b09e6084431c873f00ae361415683d90c221354671844d04ca375485f87e318d60dfc5598a7d14b61aa4093405d80ba084c117811f019a0a5c30687630eb6099e8128630845f024c02182971f5a123c3b192b6845300bc0b5c59100f9033601e811f1f59028613a834b05f20a5c14a8fe9106a02240ed821300861e9c3d4879702d602840668dd5042201540fe8acf08c6184c34e86d504521e1c3b683888453244c60c827506960be414b80891fd220d40ed829504261ea43cb816b042201540fe8acf10b615cc050807504cd084613a80fd04360e8465a40cd84ea0be414b80891fd220d43a2853704ea138c39f86f70c2602c407e82b081431e943cb87a704ea0d2c17c82951fd220d414b808903b602843a2853709c61cfc30680cd23e1076e13a834b078903363a2837d1a2a138c57a830081431e9c3cb8a9705f20d2c7f48835151629b42ba87a5156609d414b808900ea0a546ea8a7d03b602840c2821100861d0c3ac92d317f2008420380cc83b71ea43cb8a470f4e2a5c3d2827506960be414b80891fd220d414a822913c62b3c42d8f870b46123c8f8860d0c62198c145416b8f4a1e5c3d487a704ea0d2c17c829701123fa441a8295053e1d1c0ed822f0426010c0b58a7d14da2a5c5458a47156615d410891f113c62e0430683f909d218c42e9828a842302847c08aa114b6131c81e416b84ea0d2c17c829701120a547f48835045e084c02187470f4e1e5c3d481db1baa08440b591f104b207f43098acf244a118c34e86d509e232d41b0878689e33d540f780fc845f09d41a58d3d1abd05ae3a3827506960be414b80891fd220d414a816b0142062c5c0885b0c1a0fe424286310cc62dfc05780fd196a3d641b08f3d0d39084617c834b1fd220d43d387a904ea0a5414b81db0f2e37543a387a5011201d4489891718322ff4460822f02d64aec0508b8110b618341fc85730c62198c18f916b16fe13c404c82110a1a40aa117c34b05f21e947f48835045e18860ad8a86845f244c60c82f906963fa441a8275052e01d411782678eda13b452f422f855a245467a891311961d1c3d3827506960be414b80891fd220d42b9826710b61a9c567876d14be2a1460186d9149a31d47c089d483b70b0429b81370166076c11784e306210ab63d48797148e0ab433043c5a02e357a156c7a90f4e1e5c52387a50d06164442d86a709ba09d435686ab0c4214fc56782ad07891aae2c8885b0f521e5c52386ab1d6d1ab62c8885b0f521e5c5238d2f0d57023c56791048d2714b420f866f19a21a266e783748d0720d4330c76d1471094e1298e391c451946020818c8c971afc3058e928c8f1d2431ec6670c12196a2f0c5751c19173626e85910846410a2e5c5a7197d15163a186690ddd14c62cd84fc8a37116c2ac44ab807a07dc73642079a260dbc1db83bb040e02fc26385f9198617ea254c40d1a0e2f52253cd6310c2077a24ec74f083e1edc1e88d9d0cb614c412585ca89270dd42558452891309cc76441058f2e0412240c74f0a36050c4c0410594b627ac51984e70bd226c4082807d149a15d42d58f2088bb14b417c85d7011a039c07587a91e5504de17c8273195a39a409b8118889f4b3c36c87971515112633882730c222592222c4c707ce38042fd44438e8618246f98dc30cb50d2639d834921da1974193821b0d323602220c425157510f639b8735011e3f92090c48f0536048427b85a28877286453e89c5148e2b8451844398e8e2f6a216ca8b152e29f46ea89cd1f25106e3a382eb1b41104e75b91170e59102e4c3802f13450fd63b68a1887e30bbc45043cb84ba131c00c81570bf622f445f882b110633d463c84350c7a3d9a1e4c8bd17fa31da1e1c1571c0217d21e0c5e31a6e36ac5c443a3901a03221cdc6111649) (ReplayFast.packedGroup 6 0x1da439a8005004227bc02b81ff13b213e2002c17114da0a3c482808713fe1ea452387a515663f9c50c809514fa1e9c54b89c503ae001413c428f810e27fc0b88a6d1fce286429f87a9148e1e9455980950f4e0bfc4e281d704630fcc39641d7952e055c53e80a3058e258449e8a8b1baa3d4465f88a311562ff42bc8bb710aa1f3445e8eeb184e0a3c7894171810e27fc3d38a9709ce05c417582ff05fa143c50c89c5148e14cc0408a7d03ae028c1c5847f106a37520b8c4e7010e1e9c54b82310be201f440a817084630df404387a71baa08c40e5c7a9148d021e3d387a5010e29b44e7853f0e6a1cdc0de877d17523c2a043c7a7152e1ea417b837d14fa017427381cb1baa021c40a81330385072e17b84e70f52017451881cb09ce09362f88dde8463139c1d282310be22a2c1be8a7d13fe1e9c54b8575049a3e043a38a19058e096404c850d114622ac5fe877110aa22f455782a90bea0ea434142598a960084869424d95162a5c2ba84e7226d08c627388150f4e2a5c0e591370aea2a2c03e8170839720541be805d087604ce3d289ab0e861a14139905520ae06bc69a8141030a0e7c7bc824d087e1962093cacd0a49041641a805d0f2e04cc41a8afd0396049c41a87970f4a1ea402e857304b204141188623106a15cc02e87a90f4a049c0e582590f2e1db4082430f9eb20c8a082ca4715162acc4e282d520f20c5c5aa8a1911760bac682837d020908c62d58a87136e02042d58a3905aa055c4a9892f0b6e1d141978a4d0a6608c418783891c5e0ce419b84ed113e2d543e688bb017e4ae2197cd05184622f212cc1cb024e1d1441a87970f4a1ea42b981bb05fe0cc429b8da11a2a0964265832f0b5628e45438a4d15060e8636d84c707ce402c35a86b30b5e13aa197ca471566296c0b08b03098e2fcc5f7817f04fb1acc2d74259906a09645598a5b002e22f464942598eda28e45438a4d15062a0436d84c707ce22641d641cb906a1e5c6a34127906a1e5c3d4805d0ae6375409391371a9237543b68622824f20d43cb805d024e04ce65c89f0824f0bfc3cb81cb024e20548998671106a1e5c6ea87790f4a15cc57e8147026618243b88a4d089e2a020a3c147150d04ce1978c93117a232c60c8c0309d61dac13e41278266072c41a877d0f2e1e943d4857315fa049c7c0873704b1049e348832f0cc2049a197c411149904f61938321027a0e8212cc2ff0d0a00842a581ff00ae01641d08d1b24ca0c8a0ffc7391ff904ce0e588350f2e1e943d485730e8e09dc12c8f81026637541fa81ff065d0fd63b88a6e83ff2bf40ff876b155107fe675876b14b5072e41a87971baa1e943d4857303fe1d1c13b82591f020fd40998473106a1de43d28a87152629e455581cb153a19ec305863107a22f8a099c2ff026511ce6ea81271fea11cc53f8ceb149911ce57d8ceb08231db452d43f594d2299c2f3815f14c907fe41a87971a8e20d43cb81ff07ea282a0ffc8350ae61ea43d2879715fa0bfc6ea877903fe24bc4c38a39150e29bc5458a85058e3f641b7847316aa2edc27583e10936244c48b8919109e2ff446087cd0a12324c7e985f31ec612645e3887b0821126e17f836f08e62d541108a830ce220543078631149a2c0c5404473950e22ec4888c930442293440a8a8283ff20d42b987a50f2e2bf46ea81ff114622ec7f9850d0bea02640a48d6b0eda17ba0ffc7971fe61ea43cb81ff0eda291a0ffc30b106a15cc3d2879715fa2d5427583e11d1a39745be881b1baa1de402e876d13462acc5578683066e11cc2ac81ff01de204c3e084711bb6168c550803d0c162bc20ffc1ff19764622239c4730fb2222c22d84bf0936339c62f4683934625841638b5509da2edc186803b154205bc33d8e188cc31a0c3b5866115091a0e30f8ab28cc31db4557465d909a4272317cbb116aa47a2311c9f1147229fc79089b68bcf292452f8a6114ba178e79c8cbb1801177e4fd89a913e627a468289ea8ba72a5c5238d051565158e5548a471432278c6988a308abf414402a871a8a4310641f9844a8903427c24091428a2f18cc318818b0806010a279c04f036646b2278c09f13010e66333839889d31cf469a42b18c1e1bec158871889b3183c02c86fd2051132e5508a8d0b562a021c0c3810641111632a9249101d1056271909e828b051469543c58c1e013c4988f168733182476443978db22ac21bfc46300850d26231869c863729f418d8aeb22c504565c2846b0ba213842b48115159e364a1a1d147214215ba199c53d0a610c7e79b9216821305dc0018f9d050204246f24301872e0e64311804e8563016c35242ad804238ec0598c8b02722d02145cf37068508be33e8b76842716ec85d4211905a2cb463c8d8f086506f63cb84df04220334047821300823c4426a81bd229a008c7fe8333195106f6066808f0426010426a8fb3037a3ff41ec875d0e7d084e69c80430efe124427c421180ba3c441f9841509f234e40de914d004611443ab8dad1d8106f61f98fb30ec61142066c3f309fd03160ab844480bb1e943cb87a90f4e028413a834b00ba216c066883504220ab40de8295052e01d40498111007e0e74193821b196a1a6434b869b23e20d841098747071e242c88c84e307ae240c2ef84b9032a06bc25d84d9024e37541178a6d152e2a2c06285751fad)) (q (ReplayFast.packedGroup 6 0x137454342458f2e29a452185d513be150c559861f06560914330c54302ca1644313ceb70116470a30fc17d00762114583876d150e3574396414789ce1e5c03ecab322ae01f40a346038cde1844240445d85f214dc7ff845d0c0632ca221c425088517be2718537084a2af206ac66f01aa138c24045e78be209122f1c7450be217440b2811501ca013a2efc08d1e45155633882eb0aa917562a182ff1a291746270853701623e3a240c4811789171e33882eb06fa00942aacee9179e08640c9452585d63452278ce8f21ca441a24fca47152e37c44f1445f935a289421dca0106f33eac51043438e863fda149c4d71b7a015c90741fd884a36720b5c11d043e0a4c1af416583fa00bc76087a500ba20d40b584dd0f521e9c22f837902ca14b42a1853f068610ec3b58fbf088b16942b483cf0e4510ee5558aaf14ee2a8c52a8e030dca16c41fccedb075905960fe802f1d8205ac3d4837900ba336c3d3845f106a13743d284f91d6e0f846e3807501ee03e473b816507f210ec04a82ff1a2a01443b58aab14ee2a8c2548a551ad623a405d443b99b610ec54d89dd02fa18741698e1a8877336c3b589e315662a8416986a902fa386c30c43f988062e04809434383fa00bc760883509ba05ac02e8f5f03fa00bc760883509ba1d0c0b587a50ec2184439f8343079a0f3c8818e9709e10d0e30884dd005e3d1422283d506850f261e485f886f33e1452042b386de2ee211aca9714da2a2c2f089c4841f1c04381804e810f021c5364201820a1d143d2860b0d7e04bc33182010be2083c3cb87610f4e08ae11a84e3045508d61ea83cd0c9508ae28e8523028636cc2f284af0d39083e097860b0e8a1e9402e87970ec215542718d0f0565080629684db07f63fb4189890f00ba0de2097c7a7025d062630586bf0c6238645c983cf00ba3a42097c60b0d7e18c470c83fb07f20f3c5c9805d0875041604a867b0f4e0a84082860d03120094097820f0d7e386431883f9079e10ea0c4c4e30e8a0df4299841705d614742918143040104be04a822b0cf60a8404a87a70f521e9408285f10c1a00941078235031204bc2e38525093e1dc44db449fa0f2127c51c452593f62f0c4f889eb0aea131c2ef84eb117e0f8467a8d78893f055c83c808105aa2a1c52684ef0dae131c1f086310d4e1c74479880711ae032c2178caa825f02543d381050be22bf45aa88bb113e203444d8cf50cf60a8404a87a70f521e9408285f10c1a0094107823503121494543892f12a6261c51c89b7149a27c436b8b5f02ae131c6828f670bf23a044918581093e04bc7e445258f520414306867b0542009410787a7012a17c43b88234831328fc4de8a83154a29945478a53031215d4292420f8cf6083c17b84888b8f025408285f10f4e2bf2292cba31a0908ae1158a66885b1e5c002423594822a444df8a8513f215d479085ab0f2e2aba0c4c9bd15062a3c83c89f6820b06243cb805d012a1d1433d87a7020a182415087a509c610946ce86f9046a1494304842d0d7e0fe45da876709291496292870f00ae21ba0c4c6090e8a1ea433d82a10f4a10946f98abb09c61204012818919f5161e5118a1f135a41e44f345258bba472a28fc273084a37ba28acfe10a450b6e51889c505b6291a095c12b13fd132e81f8a2b0eea2a12240c5330cde107c4ce84b7090112b63d38a248937183c80140dd8d7e182c61080dd0241087679c88f51ed107a68088f688313182417b818900da07a410e81891e5102de3448375016e147a133c60d04cd124e304818900da2e043bd914e81130224249449984ba12b2249c2df052d0486090877e80f31b4403c44738f963ce2227c4b701a108ae3b5822a85c70b8c14a443f84ea0f3c762443b8c161a8c95e88b71ff60414739442d8c1e198c5c98e190d7e01747fd86310efe0f3c0828e90882319c415043f585d241a21e0c6270a010e7e550860b0d220fec91f8630871b182c1fd8e0886631f747258f1a865f0b4c5b843178d3e12c435142a98e8a09d42718af4851f0e347b042538a860be404680e683ff3da452341e18aea2a2c27389ff0ae607fc27087430ce20bdc5a980050892009412981e10ad5094e2e885d50a2a1c6c509804e83ff1d0c2f481ff04a619c45a9826d800a153a129c4e51a2201748cb83c125c907fe53e805d0bd207fa11ec9ff0e861c4c2f4823d14b6001433789ab0a66107c01180d50926195211ec9ff09ce1c4c523842b098e08f416086710cc6278c55081610b8e2c1c67a8c03199a2abc3538586847b131c21584e7148e00944e28d05117a22ec45f882b110633d411e81611e8d08f64ff8743148e1c4c331860904a6278c03682f703121b440f4823d04d9094e12e8ccd0d4e094a0ffc43b03863752028cab3152e001452d8aa900a229b40ebc5f10c3e021e2ba8a8a80a329f40028a5b155210345598a97098e0bfc4d18961127a150c04387690e122a84028872d151637542168f93029e055467f88a3114e1b7c36e8bb1165a2b042b08c9715d10146554840d07c210c4440887f17622fdc0288f911515021e2a18a7d14b62aa42068ab3152e131c3998735010e0f84218887f165e2fdc6d18f91155e2a2c2c88eb701162b3c0b8c3cf196d021e54b8a7d0e5a13e45458dd50ae6178a002c6850f4e05c453680951fce14fc3d287a9051e) (q (ReplayFast.packedGroup 6 0x9740f68a210d26287400c8d05117a2314403882b0f9a03241518c7883db3eac2e58456813708c43d38a25135a0634500809b13960d0c2968a2103da0de419e41ed822e00bc3d08a230b96286a04dc7a7135a1e5c0c68231120a28743d28a2d0f5228c450082d1144a131c118863b124a252450d838b1f5635340f6809b10cd063611884df04e60e6a08bc70d0e5e289408b8a1f0ae608c43cb8a31067e06342bb8a2309ba05941f786c706ea355423691a31d2e1ab21f7ca250f2e28c419f818d0aee288c2e7816486f328c451282310baa02541bc433f8ae604042bc8a231b76059204fcd5508da027c74b80d0831b063419ec7a9143506365128117143e063450e833d135a06744e58fe7012a10ea0ceca25135a055c38982310e8619bc4828925129206ec12e80230d2628842d88fab14020b844f3819d067e12ec2fc8725117a1b5436c8bfd1456183c56a433f846214fc3378520833b09740ab88f911f623043e685f91186353419b819c867b08c408b8a1f120a0b141d287810baa26ac17689cb13ce28041c5825d067a0cfc25f86e108ee33dc48a433f8462045c50f85d5139609744b98949067e0ed41dcc32b0cc2375a19fc867109e3cbc3b6819b0b090cf61d28231184a219c4278f2f0e52309c0ca8099166228820c6ca25022e287c11884c703da10bc19e85d50a860cfc3b3823108560c6436c8a2b0c1e131c4e58ccd0d4e1b8c492897312921d745608a2715d2198c476863304060be40c6433f944a08c408b8a1f067a175421784c713963334353825d0a8607b42b9892512e6252446287cd0c4e0bb44768a270eba1dfc1b9814f06560ee219ec42f022e287c0f68a2508560e9438982310e8626b4012833d0ce202545108fab14020bac4f6876b01ca28aa19ec4c7085624944b9894913960c6466680190dc60cf446288890ece10d43ae833f07dd0cf616c801904ba055c40688310f9a032c5f688c31cca09fc19e442f822e287c0f68a25098e15cc4928973129223cc47c88fb119620ac4418bfd11821f343b38fc9085e26b40ab85f90b4a16c45108fed19c60f8472b442f8856289408b8a1f046217542a189cb1892189c17685ef0dce23b451085f9144e052465980e913ce30cc04c82d30392187421785108c4f08c408b8a1f0baa272c2a183a50f0215cc500838b059a1db487283b514460cac31341ed8856289437081ed063223bc47c88c10dc216d45a78db9140208c47ab8d131442055c2f789ac8bc7272c37085b5085608c418c8b6911de26b45a78db9140217bc7ab8a2083db28942da84c70462175404a89ad1442055c7ab8cd2822f15cc118892512e6252427387230aea15fc2c08a230f4a00bc0b287a9145a28c450d8739143a131c3ad8a27022e231c4678bb11196230447881ed14421d9c3ae8d130dc2055c18c85e313591d9e2db87f28ebb131c7e4822d0e4e1b8c3ae41ed97ee131c2d88f570a120eb42fc81ed0dc6053c3aec7e505f51d6e3318b928eab186c00e8cb111a11ce611881650c1e12042f4866f0e86139420c8d5508da367440b844e890319bc27084808e6341bc0af421185b20064304882d042237f45f641378a6e04da397c7a51459039e276807501cd1cae2ba8cec81cf0be475a80e7029202647a685fa8ca31e5c51846398802442c26a86510c711c4636d87108e471c34512471d9a0a2872118c79704611c3e1f0831284631e94518870f145a1c6c51181650b2208c4510852d08da468a118ca290e1e1e9c51284a9143a14fc118437986f226b238dc76d14611c3e2f887970e1d1c5e2a187688827150c20946f782ca1afc37b471185a635f2387cdd71461132e3078315862a132a386c7a7145d1bde2c88f7e8b0b1f94459858488af115c51846f587ce1ad412d8f4711e23162261c4c3086d045e50e8a230ae6045c51383e70c321ba63538f7e852747ec950803f08ca0a4a0bdc6b502f638ca24ec5330e8a2e84011866f083e10e4228849d016d1b9e2d285b11c2628820a6c5b702990ab6174853505591b9603d82848da31ad43598717184a04343f346c184ba309408680f10fca0bec66646b18286416a356c52d01a10e0e1c184ec834747d40d140518f4a0142099cfe702650ace16382b28d5700bc65b428b89ba0a2a05ac2c701690e1e14f83868b27138c2c9415b8df6056a2b3c02f0acd0d6626e83588d37138c930425389ba094a044c27301110c7e26e831e8c9f1394327469989b6326a147c277051d1a5e37d8c8c8d13137c73043cb85b20f2a341c391158d18862ba911c80e7016402a80d100e5179e3b78a2280fb01f44e045938bba147226ccc0114990dd623584d880a726d402942b18dfa0dd20b8c9350abd014e02786fd00a5056e30788eb056104d6399873b16fd01f63cb8ab300fa04d42f3413781660bb4624813721a504d62a1815b150e1374129802f026a01f40b28591159e184c0b842538116164c27e41358a861cb431040bb85f2150c6248cb304a604d405d845d89b6117230fc08d224d18460598350848b0b2470b414785a6225c4208256814301f405085f10c4102862a5879715661db4543872d0cc20ff4914407d80fa27ec3cb8ab30142455a03ec7a90f2e051c54e824500f90e365c98164848b09ec2ea8663071a05920a3c7971566051c5349157048a285430891190eda) (ReplayFast.packedGroup 6 0x24f44b08ab302ca131c1008aa102c22da471188891106203441887cd11e60bcc065812918f22fb46a681ff00de08cc0b984a3158507b64f18a5b138a00643d38a970a5a136c22181ed0622338c04c85a50f52291c0ab82f3100e22f43d28451952e2f7455941ed879a07b2179c15705b203220f6c4250a5a110c0f68313254614b40f684db0cea0bca221c44309b614b43a2851519c5110e4f189c514b600643d38a97080e1e9455984c7086a21fc59784251b690e7e5508663073d024e17082730125110636a8c4302c910f682f832084830bdc6d0423f847e2f3c12089ec88770f0447c44399bbe10e21bbc3e106ed10e602e809a86030c04175906f165110be02c805501a21f1a20ec30120ad0fbe69289b7169628e21e0c2d90032055c263880b110e23040658e231a0a01d462343b985da1c5a1cdca7d1baa0f2211fc7431dd208fc0d782eb179e1cec15d82191ef10e3602e82a286f70be42a185d70bbd031e13b80c686f3198c22143778cc637aa1bac5d314b50d4e3a2860f1a9e147c2368425136609220c6c44103190cfe19f821b0ad615bc257804e867f03e4584433d8ce62f3a179c74708721a2c9648164831734e41ad85a11a722e040c582f305361cec18cc3fb0c6d0bce69c818b0b422e0427b9160824309d41798d390b221de40c5812122c10bce13a84df10b62e04367808f087a43b41e0873e85830ddc63c42b58dbe456a049cb25120e13a48268092856326dc0408a5e85471dbc04d423f8ce22f2a02dcef318ba085402d42318c1e137c88c421185be3c3a0f6c52d0e8a1da45ed82ed062506fe3a882b520b905c60408382826304ec07e41178e6637a2087c6dd0e2a247433b40f5945e026e11880f51402043c0ce89ad0136287c08b87a7144a04c4511802f02ca1ea4518860f1436139424d848104e6288494e89e6826308c4512813102e21e5c30783528263026c50f823101ea2804087819d135a155c09882c505c20bac4f38c330b0e02045ae4171944a155c11880f51402043c0ce89ad0cde1d0c3b487a90a661e5c50d8dd502e10676176881482e304c4118810f0cde03d4500809b143e045c0ab8f210bea279c45e827305c230644b281bf09d9043e386823101ea28040b885ef0262043c0c6c4490b8d043e50e8131144e1e5c5188a25021e272a098c797026228c20b8c797146228743d28a2d0136287c08b823114421c3451285b1192622f460c84eb0ed60f9c515875b144d04c611886631726439208ac66f0bde14cc20f8ea700460ac2087c7a5145a03d4500809b143e045c11883e7098e13ac44d8b55165a22ec7118fa1135a17bc51040f58ca21ea450d823101ea19bc50e809b143e1e945168663144e045c3868a250dea19c44e5892512e625242f1810f06de0b3443388f31ed21b8c360410f846203d4337809b143e28743318a2707ce045c44c40f58f52286c07a89ad022e043c51081ed0959043e08780f5053e1e9411887a7022a14cc20f80b7004607442658b38822b03d43d38a25021e1e5c50d87a5145a26b408b8a1d1a0a23143e688bd18320a7c04d8a1f14620e2c3b58d4d1456272c10082f7144e4a944f3410f81ea26b450d82cf053e1e94516811704621d0c3b487a70f2e2894518838b02ae117c2998a1d004a341445e88c5109e1f346a683bb139609443af81e681eb1e94516809b143e045c1188743021e279c16082f9135628843b48a1d0a9203d4512410f8f52043c11887971462045430184e11bad045611887430f2e28c420887a704f61e94516809b143e045c50e84f10c1e04bc51383e70eda288c2e881151302101c486837a821f1e9c51287a5145a026c50f81171442043c2a58a1d01eb0e342638a27207a0f9c51184eb005e2d5407a8a30821f026c50f82310e861e9c14f8a211436289413d80bd0ed20bfc3cb8a310b623f640b2860f021e05c409886d50dfe24dc0d98d8c82e310ac11889251442026c50f81170f2e28c451285b10eda288c0b2860f0f4a28b44e5825d058e09ec4b98a2718660acc5f9833707c20fa43ee87390faa16543bc801d16ae07247428c85104d043e11887430ed20bfc13d87a5071a043a07ac8bb1f41026e3d284ad145a06340b88023139608c407a86630f52286c4d6809b022e1d0c2f482a3143a341410888be82e308c407a86090cc61ea450d818d135a045c3a187a5020a1e9c5108a2503da28047f381af047e0bac012817081eb03d43d48a1b031a26b408b809514421e9c51281ed14023f9c01280f504621ea450d809b0f4e1e5c1bc8555140103d60c6809b05e6288c07a88c50f4a0594516819d08da0d6207ac09b186603d44e542f38f2e1c6a0cec7a9143606344d681170a7614fc38e8a2481eb1f34418818d135a026c4f387a914360b543d28a2d04ba2fb450e87a70f2e03d4518833903390a8e331853f0802114422a841d0c71063604d82310baa150c0c682ed0bde3a6c48288ed0f52043e4f38a1d145a28844e581170462286c169825d0f4e1e5c5128a31098e16c48bc85f30c1e22f445f882b19ea043c18c8c59032a1b543538edd1cb506363d48651143608c4872875b140208c42ea89cb0f4a28b412e809b13ce30cc1dc82b2813708c40c6809b0baa26ac05d409b8e1a026c1798a1b05ee3ecc162818d14021cbc4d68a2502ae272c08b82310e26))))) (q (q (q (ReplayFast.packedGroup 6 0x21c5458a6d15422aa44f1806f13fe05f401b842b134624f44b087a5156603c46ef9107025617843d48a47022a0a7c3a382ed018e29f46ea8bf31fb20fa409787c51a5a18bc467833710522db472e8330825f09740be86b505f62ba43fd87d3003a07244148827105e2d545fb88c11cba3e0c8c480aa822b278c12e8aa113fe05f44d1893d12c228648d4819f163e0fa40e08147105220bc5d888c1021e1f12078c2d3039502860b280370cde1d0c05084190ddd028601b866f0e86059430780f1120a045439f80a1055e35ba08ac4df01e3059430780370cde1d0c3d380f1083e04546f740f194da1ea43d38ab300de27fc4f18a4705a62a840be803708562a5c4d1893d12c229f409780bd033a28648838835151637540438fd901e2306441588431cba13ac7938897032e3c6a078ca471fb2278c12e82d302fa24f44b08867117a30942fa8c5f098a12fc09a8337075203c40cd8baf1e4d04d64f18a4704ba0b4c4d1893d12c2390c49c830d06d620a43f28178825f2acc52389ff152e2714097883501360cb414e88671c0904be54b8dd5010e44da050c4191bdd01be01b806f025e1ea4050412f93561e9424e40a1806e01bc4d580a105c2241409a8164814301bc3d38037135602cc54b81c314f901be55080370f4e2a5c4f189a3127a258455487a9148e01bc39b827304ea28642b1838b033e0b34428884f19ea20b456c886704ae190c64a84a1014205644e240a1859a0be433f80a106061b02037c7a9148e00dc3d38a9713c601bc09c89c5025e158c1c5884f10ce05663d28d4d156504be09782a902c904be01b812f027310e417c85f1063e02345f88f0e825f1ea403787a7016617c401b853f00de1ea43d387a500ba06f4195919c816729f46ea805d05b501be0b2925909be0174126809a80b717c404340378f52291c02d89ff006e27143d38a9714b602cc53e89e30f4a01745598165025e2a845b48dd500de036c0e181358c1e024a037ca5b13c62a5c5598a4715422da42d28eb10b2201bc2b486a7079e0a4a097c7a502ca1e9c559805b13fe01745238037138a02cc52d8a9713c6182c35f81290c0e137c28b83c10eae198c4298d0f0ac504a63d281651566296c3ad80da80b7278c52d8037138a00643d38a9704f60b5c02d8a6d108e02043d48a4702ae0e0c04388350be21d6c0b2405b82ca278c01b89c505ae296c00c87a7152e016c3d287a90d7e2acc523812902ae222440688310f9a032c5f6827f1c0904a601b89c50f4e2a5c52d80b314fa278c0948ab3098e22840978e228253278c52d8037138a00640598a7d02521fb41f08432825f0ddc554405b93c600dc4e28a5b0f4e2a840be805a8253101c2068545155101be52d8a9713c6291c21d849e80b72a5c3d287a91566291c5f68b69105e3ac41e040378f4a1e9c02d8a19006e02ec4ff89e30592150c0598a9714b629f45598165098e1ea4523825d00de2aa40cf840d02522a8430586bf025e18dc03f83e11baa2b7a097c9e3148e09740b788b703821a7c41586d511e607fa094c19f04023ac446c406f8f52291c0b28ab30f4e016c01b80bb13c6150c0598a7d14b62a5c3078e8f013601bc545811b0ae634e410e86d50955046e26f84fd09f2022c042cacf1ff101be30785430b22137412986610e5a2b3c1e791b4806f29b4059805b143202f43d38a9714b629f44f189a3127a1ea452382cd0f4a2acc0b284c701b6046c5508161207a2a2c41a809b0716441c13d81290ae615fc2c0812f17622d540bd80370fba1fdc042806f189a21444278cf510ce07a424f412f94b6278c52382cd152e268c49e8961109a219444088f1070e2fec24f8f6903361024368412989d6225444d8b5515ba2cb445d8c4d17f6141c64940db81b629b202dc7a900b5039e55485f105e1016e0738a6d0166296c3d38a970f4a2acc02d80db83ae2aa202dc7a7152e296c0738a470f4a2acc263816505da278c08d805b0ae6021c3748aa114da333447988f1002e036c4ff411b8cc6062202dc0e7148e1e940b289e30f4e2a5c52d80b314fa183c55984c714da2a840b0903d09d62a2c44d889f106a33d459688490136127c7b48bfb12021a9c36a840713fe1a7c73c925323e2418402d40e78e8e31243d387a906f605948029106816731243d38745025214dc0738a6d09b6046c2f783b90c220bb46528cad016638ec48783d5027204d42598f15070a17943d88b9505ca0a2c0b2868b0d863d6a08dca19189204a40738a6d08ba27fc26d85370f4e278c3d287a915660594523825d0d22046c5548201154248fc0978159045508060cf82c902fa0914726411b93c61ea452387a5156609740b2845d13fe286416487a7073e05f408d809b0716276a08dc60f0f52136c29b8745084a338c59f8def02861d8c08d84f301d63e640f6c08b159d039e27387a7152e05940738201010d039e09487a9148e278c3a287a709ce04dc50c82cd152e296c3d28ab3098e059429b8c4903da04bc3318aa90be2067c115805d01ce337c2b1422b825e182c35f87a50e8a08aa0f6c4e702c207b42754201906a17c41a9910683db1e9455987a7152e1ea45238a5b15421bd4273816113c6268c49e896111362d5467a88bb03fe127c359810f15523c7411e41298f5207b43d389e30f4a271452382d9152e055c52d80191346) (ReplayFast.packedGroup 6 0x163c417882d1056230443488f300fd016e4cf86691336018c02f805b032a071c417882d1056230443488f300c6018403fc7a912ee1e5c3d383bb1db245a43c2800480b7267c337897b0cd2266c307805f00ca016c417882b110e23cc21a84071cb61b5476c405b933e19bc334899b00fa00ac0168045008e0124014807707da06ec71f805b00fe05bc043829a80ff19bc39e809d165a22fc3d3898b0f2e1d848b4800500fe051a04ec27512e625ec02f8065086a101c38c80858ede001202dc66f12f605bc02d896f013a1cf413a828d12e6021477183e107ce25fc3b084fe810b0cac44487cd010a018c030836307650276337816f0cd2266c04387630531021e4bd816f00b6183c031805f00c2019403a80871dc610d41f38617080e25fc72d80bb0daa258c3908b4d0195021e03a805f00c222044448b55101a032c4b1808d1c8225fa02dc06300be0184032827318ba3bcc599832b06c2050402d8407086a22243e683b3077e25da042c35512ed01fe30784250cbe1474358852280fb1d0c4cf40778cc6267a02dc60f20b6197a028c3e10c5100de02185991751005e07b833e800b1e9c01b8a9700a21e94559801700b617542928d150686271404a8a1905fa291c0ab800514b6131c1cd872d079e0d6202dc05b1552005c3d2816500a200dc0dd80050f52296c03b807f09ba1cb41e7856f234603dc042407794fa10345598a97098e291c4b089a31516375405a8f9319fe053c0ab88a70dbe1b7404e405b802e025401b40178f4a2acc0288a97006e06ec5368567010e005c02d87450e122a8400287a914b6058452384c716062fbc37a827c80b7016c01b801705fe014468a4017952e00dc0288567010e271400b8dd500fa1d0c292831b00ed01f64e2801700b700dc54b87a51566036c0028a5a802f2a5c01b874500fa19c402d801680fb1d1402880370a1e1da200bc0770f4a00dc33d868514b6005c45e87a906e901de54b8a6d0f4a014401b89ff06862e8412085f102c2021c27587a916aa22ec1ba40518f4a1d9403b8743006e059407280510a7e296c54b8ab3098e150c4e287a9148e027c4ff82d502ae19c401284e7171e14b44f6905114320654051839b055609e44298423208a230403e409f8f5200dc03b86710e86014429f8543004a14b417b87a502ca137c072860f00ba27b459280b300fe062203bc7a900a2150c4e2809f13fe05ec3d281650a5a139c5c7853f14b62aa454b8a4702ae02d403f88af1462137437b8aa1088a291c1968ab305aa2a5c0ab840d127a268c22888bd118a232c421888311ae3b6c3e68561066a01dc64b86dd17ae068a05ac0b5152d027e54b80510a8627145238157155214fc52d84e7171e14b43d2809f016b2a2c6ea8f931976114204fc05102ca1d843ac853f0a8600942738b8f152e3f1c0b2805d25ba2a8403f8a31006e0bdc52389c5143208e466b8c4f02de01d44268f431762357203ec5a508a1014601b80050f522a5c028807d117a306404f854f14da00dc08281610b66021c0f085f0813f014403e88bd17fa306401b89ff05ee296c5368a970a6e29f40de80e7010e13ac249816080a302d429b8129117a29f45238a5b14da2a5c01b87a500a22acc0b287430ce2131c3078c5f151601fc272809e825329f452d8a6d152e30645fe801701ce04a40b288350d7e021c1bb84ea816b296c01b854f016a22f4082801680fb296c54b8187017a14dc53e81bd1516021c79c87a500f906f601b807f0be220d43a1867102ca139430789b5164a06262368e970789061e52d8a6d152e00dc4e281870be21e940f08374830f061c54b40b5938a296c54b8037016a28640c685f1030f021c3d285d2816b27145368081152e291c0ab80b514621e9441a808706e905ee55489c514322a5c273852d0a7e09ac5c78a5b11fa22e4431880310fe061c0bd8a4702ae307451887a502ca11442d285cd1ba9061e2068a19138a0b2c54b827b006e06ec49e896113461ea4523815703e630d41058f4f04fe15741de836b06da0134560883d15d2098426086531a0905ee50c818709ce14fc5c7817b14b5061e50c89c5059617c411a417b8a0a2aa44e282cb085610342a788fd107e21fc14287b100ea2a5c55984c7086210d41f080c1073601fc7a1415992be24ec56141478b62260a09cc02f12a501fe2c887a900fe00bc01b85f10ace20d451887a5027215cc1c5858b148e27145368ab3006e2a5c724823d04d901fe01780370be219c42b38835146201fc3d281650c1e1d0c5368ab30272286455085730a92152c54b816114b6131c275889511362d5456e8cf5165a22ec5fd84070cb619540ca86d50f5217ec2238a4707620e1a09cc02f006e04e433885910be104e60b285910e8e00bc01b807f0be220d42b3860f136a06bc39886010cb60ca4212864f20c20fd42a7407f805e01fc35f814680ff00bc09c815900fe061c5774159805e182c0a3c165156904e601b8ab4826b12fc2d485f2825f16b4310412b8fc21f7442e87d5049e0cea078c4650d8a16548da406f8cf201bc0b280a18c1624b2037c38d006f00dc037867902ca182c6ab806f0d7e0592037c7a50f52291c01b80f10a7e2a840508aa913c601bc4ff8ab302ca0974095809b022a286426f8200825701bc3d38e8e822b09dc3a38dac81e302842f887a7152e)) (q (ReplayFast.packedGroup 6 0x1e9c179895480bf016c4a8805f12c2018c2158011002a1e9c4aa85b100fd017e031842b00b625440088015005e1e7c4a9895500be01fe28588a7165a378a03bc50b1a86017c032c13912c1016e03089590026003c00887a50f5225744a5805b0bde10444a38943059a0b0202dc7a512ba01844ac805b12a6059430784810f52252c3d38955001e00444a081571bc6222440682f30192250c167818d128d018e3d2895c80c3257c22c89510026003c00a806112ae1e5c4b080630f4a25745e688db11ba1ea43d38887106221544a58955038a3f7c4a18947012a0bac4a7837d17f62532031c06312890186030879712c10186031894500c2250c009800f002a1e943d4895d12961b6c1698645163631e2031c79700ba25843b7894880c31164082895080bf16ec2d380050f3e255202dc7970eda2582023c39506460c8402b861301e62b3c34e8d850f121e743cd87970de21b540fb813b01da424c0178125151229143bf8a95154e2ac456780430c261a442b98d390916123c535873f09c60f5c53d872b14b2016c50b804705860af42a8902103a6112a02dc0290e5629642d3893b12be010c238805b153e33fc207805f060619045608b0f1072143422d88a31036156202fc0290b4e235446d88d716aa206c46088f30ab23f44083845b11160bea02dc0970c6e19f40b7849913c1015e0fb80f306fd012602a8057087a04f2023c2c3057a0ba47ad4045950e1e94544402d8bba422a015c27702bd007e01480071d5e007a014c99f005200ac4c381650b2200b44b185430236104a016c0611306267c01587a71316036c3d4897708161e944cd8fab22d202744b7402b81661e5c4cf4029933e00a44b5805d00be17c46eb80b48053267c02f85f1130e25fc3d2899b008a011c0158049005200b444e80611306016c4b3806504f601dc040896300c60bfc4c580db18be1cac45e897b17fa32f412c4077933e017c2f8898700c225fc4c1806500c6262c2ba8fd718bd018602f899f00b6259c03082c505ee0bfc4b58963012a17c44c38147017501864cf805b12ce0254031898b00ee25dc02f899f00b6259c4bf85f1130e01fc4bd8061020a263a03fc99f00b60df44b340638f4e267a030c3e7005600b402d80650aea16bc581405f81f6267c02f807f12d5017e4cf87a500c6016c4b387a70f5202e44bf8d1512ee262c4cd80fb00c2019402f82d5058e258c4b78537013e260a05cc977131603ec02d8967133e19c42ea8095120a258c4c180251f5608fc4b7405f80b6259c4cf80630ce21ea44bb87a7131603ec030806500be260c06d85f9117a23145fe87cd1a8614248ff8099080e0dbc093896e80bf016c4b3899f00be01240238045005a0184014802b020a0df420883ed12f6258c1f380811dc63874065406381f6016c4b3899f00c6017c03082c505ee0bfc17e82eb12d6258c4bb896f06de0eec4338807109e25f44c18095017225fa07dc0b5133d03c60c58ebe81b7169c2d8840a813f16c42fc809d917e33d45968ed90daa016c4b3805f00ca1b6436d8997132606bc3a8860f0cbe2f2c2038673086a25ea043c67d0911016e4cf80b500b6021c2f880da810f02ec04389870816059426e8591013a1dbc4c789731ce6182c0788ffa810f17a40a0897b008a011c0158049005200b402d889d0f4a266c0dd80fb0252258c1f880871306136c3d4897707960f042b9886b1a5e027c04791c302c904a662487a906f5021e16c808681f725ac07d896305ae04a207dc14112f60114023802b009200a4016805b113a03ec4c182ef240903ee0a0897b008a011c0158049005200b402d889d0f4a266c02f80650f5225dc07d8435080e32944b78711016903ee030806511122cb441888bf01f617e44b785a51c2504a60a0897b008a011c0158049005200b402d889d0f4a266c02f806112c60fc44c1852d062604a41a8888901320e8a0a0c1410169051e02f806112fe15d40b8414183761e0404e806f131d0276022804700560124014802d00b622743d2899b0db63b64479882b0376185403f896b013a163a03fc05d00fd04a6771870f240903ee022804700560124014802d00b62274031805f059203ea059c76d1345016e02d80b281cf33e41dd40e587e613e206dc76d130d02ee3d3898a816b1e5c4d140b382ca267a04fc32b06aa39444bb407f8ede25ca03bc7a9133d016e03b898f00b606ec4cf807d8142183c35f86311c32017495f407780b6183c0dd899f0e861ea44bb8077058a0b4c16c82cd0f4e1da44b5896312de152c139897b189202d203bc99f0e861ea44bb80771336018c030807d00ba1e9c4b9898b013e0eec7288369065601fc205409f80b6183c031805f10ce21a44158cf5038e2dcc76c407f80ba25cc031806100ca027c353872711e623ec41587cd1c7e0eec0b7836300fd027e02e897300c201943bf85730f2e00142d583690bee3b5c8ff407d80b6267c3a180771336185430781bb00c601942c7882b11e61c9c76c86a70daa310a03bc7a5133d016e4cf87a700b601f4015802d008a011c024802900ee0fb430781bb0cde25ec624809f12d602cc4b78273016b1cfc272898b00ca261c3d4897705b2258c1bd85ef12fe40f44c140b3859a021a04fc05b013b0b4c043c7a912ed01fe62e896e80b7267c334899b00ee06ec031806100b6) (q (ReplayFast.packedGroup 6 0x1dc25f85eb04421bac1b980b4812b1ea451c8045010a297c082857f0b0203240378a81150615cc0dd892f098e1e5c00284a90db629bc80582a10d4e1ad40e589b70efe057c19588cb1086235c5958bcd02d20252064c04500de2a0454187a91472021452f81050ae606ec4978685149a0f9c3d38a7f098e16042bf8797000a1b6c80586a70d6a072c3bf815f013a0cac46588431106235c3ea8b2b086e2f340b4801b012b056477c80c8810b053404289b703fe1a0454385d515060bfc0f98797000a12a404a8a6e810b021403780bd04f60994541823d012a29bc0a680d714163eac0684265812a29bc3d28a8701a205342548a4d03e63f9c17e8a0b1f5628e2082c7a5020907fe00b82ff0e2d04160828a5f150e1e9c04a87970f5229fc5378005147207fc4db82ff0baa07cc2548a8283ff041452f8fab14160bac0f984a90ed61dbc5418a850056026a0f9c017149a34946ad41058f4e29fc08289b700de2a040dd8017008a3e0452683e70f2e1ea40028a3903e62a0c20884eb1baa2eea0f9c06f07422a02082c105010b27c402e809b0f2e0212082c08100de2a040828a4d1a162d5445d87a914720114682814d8f4e29fa082c7a9010209ec05e806f150228e416a8c07113e2d5442487cd11763e5408287970f4e3754311410594720b54022892f0f4e10b41be8a7f029a0bac0ab8a0b071202fc2fd81f301b501be03780d78f5228e2037c06f01a31e5c00240a1916e19aa037c06f00fb01746eb406f8f4e29fc022878113e201f408289d5014201bc52684e31ed223ec3e68e9f0136034454187110ab6282a037c10500dd0346304807d020a02844ea89f10f4e29fc0228a4d09c63da447d87cd1d3e026c6868378814301140b286db1506198c050407d802e034454186090cc601f40b286bf088101f60688a830cc618243c087a71baa29bc4f88a7f0f4a0e9400b807d03fe0bfc384826b17962aec0d78265096a035c2af426b874a282c1c482c71b7224dc4898407109e247c31e42658cc618243d2896517962aec0d78277096a0ae45c988c883ff198c30487a714fe1e941d289b71f56282c4b28bcb15760bac0d7906f096a00942af407d81a22a0c331807d02c903463c087a714de27c453f80450db603444ea825d139201bc52640d1808a1b6c53787810f4e375453f87a5074a185400b81bb01a2282c175841b03fe26dc13288bd12260fbc1108dd714be0d8413b8de708fd09964db82d502ae30644038edb1a4a297c15887bf1e4107fe0688a0b008a1b6c53787810f4e375453f891b149a131c1fc40d1808a1b6c31d87810f4e37545378a7f002e3eac6dc89b712264ad45fe81fe80b32734600405580b20154068411f823e0d7414b42618172208c0d4425f80ea0a2212cc3572165084e206821284af41d43c887930971094e04f88e70d7109160468d390efa0912127c5db0d31093626d8eb8842309cc108424585ea4232120c39113ae2f2211fc77922ea2b3a112c77f044a34e211ec5551fce009211ac4df242d08ce2cf86cb07fa134a116c60b257a18da115c16b0c6d08a60a78138841b1504281420787fa3af2102c1650409021e16e860d010d01ae26f806a840b0e5c5564201952a29ec8bf85a7005e2a220bdc9e11ce2285a030cc8701da18fa00bc7a500c21d04002876d150e375c02e89f10e8a29bc3a18a830f4e3bd46ea80170e8e1ea436d892f14720e241638db9126e244c207884f02f507fe26c8a8283e70ce450441e98eda00120c0c0c900ed05661f38b2b0c3208340c0412b816a01da014c02902b1043e014812a801f00a4007810e83c3003c01482b483af003c014875c83a700a400786c0839700a417d41c5801e00a43174109805204220e1c0290cb906f600780290409068e014800f0dd906360078029040d062600780291e3506060148180830f00a4007830c820f003c083417b805242720bcc00f005208b20b8c02903450586014825e82bf00a400786b6828f003c01485ec828300a40bc413d80522f1a09dc0290f9102960078029014904e600780291f9104ce0148582825300a472a412780523b4a092c00f005225e207dc029001e3bea076c02912d9036e0078eac8197003c3dc40c9801e1ed205dc00f00522b0205cc00f00521fa205ac029001e1f92026c00f00520132059c0290f81027e01487e0806b00a401a409d80521f7203fc02915d101de01487d880cb00a4587406380522b12030c7430be21cd439987a502ca16443ac872d079e1aac2b786c703b5005e3a0800505461d04002874700c209941a787370e6a08a400b40618e8e1d04002806104ca1e943a187350e6605941148acf0d5501863a38741000a1d0c13285f102ca1194211804280bf10345fc40538ce6183c029405b8262148a00ac76b1509004e3ba8a3080231cf42a0808d0199003e4af87a712aa003c5fb805b00ca2542007c00f0f52252a007c80300be253402d895100c225640098011002a018c4a387a712aa003c4a089ab128a0b1c15588530fea01da032c011002a14447c185b100c9003e00780111815018e3d383a5100601844ac805f129a19bc007801112aa018c4a289ab05c22504179894306020174099406380c6253c401805f129a01844ac801116be06744a04063900601844ac805f129a19bc3a1800f00223f9c1dc89431282) (ReplayFast.packedGroup 6 0xa8e3a5859285431cec21f429d8cfa3462103c59f040d07f63a781fc80db182403642998e9235ea0d7c0210ce606ba149c56900290a362b68014851715c400a41af835e41bc19e80171ef22ca2144c76b03c90a160e982191ece074213ec76f0009002e005914a82f7002c0bd420180160802014c00b005106c600581b084f3002c866426f80161922136c00b21e509ae005910e84cb002c8424243801642b201cc00b007108f600590228463002c565422980161532111c00b060d088600589e08433002c54a41ff801624ea0f9c00b148907a600587b283cf002c2a841e580162ab20ecc00b0609075e0058a1683a7002c55841d1801629620e7c00b0aa507360058a7a833b002c5354191801627f20c6c00b13850606005868c82cb002c553415f80161a1a0aec00b153d0566005868e829b17743c98d7481bf002c50b80df1489051e30683d10c6d050e0e781d903310186181806082771a7c02b869c82430d2c0904137805e0052098d21b082e3f8459b412d82aa08a2068c12d0009002e068800b054504b601787750029002e0b2800b0261016e0fb8321064a1cec15b8ae307aa016a005c797001604b2098c797106a04b60f48014825304e416383bd017e0cdc0954005800a2ad206acd3901a904560b78c20821f0d2c78586c5062904163a68dac81db1d34802408985be09cc785808905c503a613a874d05be0e440448bc902620af2073c08d21f5039623a83ea81b7183418c40d78efe2d940fb8d38819719f404b401b8036032c3e940d589be0392069c59b0a72039202bc1f903ee015c234804e8193137c5c140c7814e03b2062c36d0175005600a8a888123146c3bb406b8cca18245bb806b0d76137c2008a030d2a0352035c3150cca182426f8d1d0a8210040638b5916ee0d1c0698d3900d639dc5ce84191406024406280d50192073469d84b1064a191c46440d5818e19942008b9d083203140e6865881a7199430486c916ed032608e822300d5031e332860916ee1b24332860909be34742a08023018b137c83e84010cca18245bb80d31406129488540b789be03c427a916080bb0134843400b8b2201743bd8f7e800f001c00581c8814b138c156409b82ba02bc07440958aea0312049c60f0df102162648035112501f612181b2801f1bd45aa86b31176003a037c07b01060602022c79d0f5201141a28d2300bb13742c88f352385011602287a91a4101163d4879d156900ae2108d44802f079410c81e6802b1e5c0a68005002a275400b8a5f02ca375c3d48045147200ac54191a1022a282a015cdd700ba1e940b287a9002a01bc118807d1a721de43be81f71f3209bc0c88224802f001400b802b0ae601f6022806f002a282c4ea8a81125e375c02e87a913e228e41c4817d05920974159832b066e1dfc353861b118e23445d88b4f15ba1f3447884771e76074a015c005008a01bc00a801714162a044ea892f1bae377c02e87a913e228e40be82c91c1a3c7c12e817d05660ce419b82c917e60fa40878829104e2d5456e8e5d1fd6062200bc005071a0014022806f002a00ac54084e713aa24bc4f8807d149a1ea451c8017136e0ac404280d51505021612e86db065e3bfc402886511aa23c435a8b5f1c0a35348fc8725025a0ce406d4017800a005400b85ef05da031c2f3407d89ce17a400a89d500de2a042158989136e1ea409b402b80de2a042f48005002a27545378dd5005629341f380450952131c3b58a83150a183c1c689f10bce05f43d48a39010a1a9c03e86d50c3a232c1d64085999a3bf46ec407d84ee005c39f83db0d3900ae2f48dd514de001401587a91506011400a89d500de2a044978a3900fa1b6c7ec80a5028d00ae0028a6f0bd23754273806f150200544ea80170cde06744db8085058a0b9c1708a3913e23a3c01582b102fa026c04c804504ee024c1b082c3032a3c9c5b88828812700544ea80171a9a1dac4318a850c1e0322042c19d136e001400a89d500de2a0400b802b013201143d48a3905b20a8c02e827713e20afc15e817d032a0d847938ba51a9900ae00285e91baa26dc53784e7002a01bc3d4876b14722a1423f860f012627c200ac095005629343cb8005010a1cc400a40858f2e001400b802b149a3e044db87a714fe025433887a914721e945058fab14de14cc1be841f082a138c05b9143028607442f284b7209500ae3cb842b012a19c4037802b0542009404284490aa902163d48a390f4e29fc04a867100560a844db8157000a01140428a5f020a15fc2c0806f150224bc5058389059e035c2da85b70272039c0eb40d7800a1ea41c48a390f4e29fc04a867100560a844db8157010a297c02284c700de2a0400b876b0bf22a1445e88b90c1e220c5a78bfb1ada1e1a015c005010a297c3d38a7f008a01bc54083e70f5204142bf80950ce206ec00b8a6f1baa1dac542860f0056035c03e402b812a00ac6eb40d7898e28e44978a0b07120b1c06488b910c620fc43f818d1ec60e4a064cb4f17ee1e1c6b68508812b1e9c5418a7f012a1e5c00b8a4d1f0226dc3d48a3914fe021452f81bb00de2a0449780050192233c4688b6d101621243b78129013601744f840c9808a001453f808514be005c5268f81136e1ea451c810500de2a043d281bb125e032403ec07d13e1032636d857f0b0204ec2b0891302be)))) (q (q (ReplayFast.packedGroup 6 0xafc0d58dad07b20f740f284950c0a1dac0029075208e13341374153869603d4068827d04e6137c03440c383e6034414e80c304420b640c6861f011a08442a0821f1e1634e40b140c3858a03440f9829d018600149258d3904e6137c15b808f006e010c3b682d7046607a2061d24b1a7209cc26f82b7011e010c1038273249634e43a684df056e01d415681650f32074c09b8235031a06ec21581cd0f3608641008f8302ae229c4558bfd19ea203445e81531cf6030c6d6801f03ca1b5c27d42b7852e14041fe8f0a853b034402a874d026e09cc6d6830080ab01540e680d10ea60014139876b1b5a07920fdc4db04e60b148808297043e3c2c69c80df87ee140202ac0050eda001428281f3058a0b6c0848055011e02340c682d90442037c09f82670ed607948e182411e1504fe047810905b6416418c8043090e0fdc2fe829281bf023408482db039e09bc1e78267002a41640ed885a80ab042416d8505000a034413982c5052e0bcc27e850106963c2c1e78491002a0a4c09f85ff089e01540fd828881a3037c162829d01ea034416280df05760a761a58fe885330b340f942698b7e0d0a121c6dd169105460a88138840b04241028e77002a0b9c24185fc840b042427e85010bfe120c149417b8b5a02ea062c36b0189058636980431a7213f408e877e808b470c12c8320804f0abc149401b84b22bfa005c00b0f5a0cd4005804506ae1dfc005879d000a1db4005817b008a0b8c02182690f0208141ab82cb066a006c3d78021058a0a24013826b02c202f630983170179009e01086730d5e183c1978b57009e009c31a4205801601141ab817b05960cd400d829d0f3a010c00283550efd0116022800b066a1e743d7824304d50586606921c808b002c3ce83530009006e005833b065200142f48335008a006c0ce832900df0d1c002401b865200140e9801b03a20cd40bd876d00de0b8c167804302c2079410292cf053205720b0c00b0eda0b8c1678043066a183c19782bb017b07dc15b8d1705c2476a037c329000a0cd42f4804584860aea00dc329000a07440e98335001605943d782190ede03d4022819d048606440ff8335059602f40eb817b0376002c1d285730ed6079400d88bd192616ac17182cf008607dc1a0806f02ba05bc60b401b8db6131c1b482091ece306444188d7177a3974643808302c23b2c00d843686d31b6c47988f91832235c4608e5d192616dc0de4045801601141444161860605821aec60919b90d660fc87030d3d06f664386410c7e069c0de434184d20d040fb8e4685df4574027818705920a4a0e3c2af05de071a197c60f0dfa0cba1aac76d05c50d4e3b682ce86a31dfc1a3c76d05b50d0e20485108597075c1658190867f02a40538028867b073410c82010bb217e219dc7af04310c762ba850d09da026418e433580161e74002876b0ede1db40f280f5159e0b8c07b818704b200520e3c1c7030e0abc198c2c105250cbe157869c86531e74005432181ee0052109c52904250c7e7fd832286371db400242ff85660bfa168c85b05750ad63b681088563138c0e6410b821604ca109c2130399071e15882b50085006600c82d1038d0c66159885a85970b2c0c6431383ca1e6c0a743118802074c0b2822f0c6e08840b78498861b206441f4307865a03d2182c13706031dc40f2411983ca0a240028771026d036608c80d885ff061c14942df8c1a19b215dc76f01e90a6630486671b0d0a462718d5282230d2c6af8b9702220a5c14d82dd23e1099e149912300290996144800484530644005828282ab15045d4414f8ed60012095c155029e04aa0f7c34b04ea3e220dfc4e30e9a493a075c2ff0d0603aa08cd0750e0a1d3414c8427037e3b42075c2ff01d61e640f281d30d520572075c19104e6036482b86a70e9a04dc688879b09be1e643ce826501120b7c0f7919f023241241338795202a0f6c0a38dbd189208a477280eb0ae601d40e981cd033a08640e88fd71e7109960c886a71a2209941e8862a84cb06443ce879904e61e6c68884df026e415c3a6829107ae1e5413285a50a32065415e82c503e608840e9818d033a08640e880190aea324c6538c78852306443a686a71a22182413980d9026e0c043ce87990f36415c36a864d0576051c148877f0ae607cc11081d3039a086410e81d086030f4431840d98e9a0a64777879519e2036402742ff83221a9c30786970e9a09cc1ed873e85f715dc17d42fd8c6218dc33e88b685f715e409c42cd83ae0b3411042f98e3e11e439242f78a8e00842268ee709a2133c2538ffb05510046295801081d31d3407442f3808211ea078c4df01e10bc63a7906285df00f43fc42ed8aae168a07ec55701f90bae2ab846e802b15bc00a42e78ad60052172c46700290b8e2cb801485c3159400a40f781ee005207cc0f900290b6e2c8801485af118400a42cf8b2a0052164c5c900290b062e280148573170c00a42b58b1a0052159c58b00290ac62c48014855f11ac00a425988da0052120c4650029061e27280148283138400a410989ba0052003c0070281000600081088263061c72140278ce6009a008c0110261031e05480c681d309dc12040378a7200da017c02f01d106263a48a5080df010412c4009801201ba024c3810091003600681888057184c01542ad8ce61072154c2770879) (q (ReplayFast.packedGroup 6 0x41858011032204dc3c0805902ca0c140378865114622ec46a850d0b72026403081d704ee1d341c8807305860af40ca81b505d219040c686df02ae16f402e85f480c3228c28485b90a1a235445d884d03fe10ac27381c3184e149c7a880a7018e0d840628061031a05dc43986d50a8208fc07281b701ad01be01b80130002073402c830502ba0594100806f01da075a037c01103221e640e98bb10ac207cc01b8219026e07fc0378f9119fe22ac5fe86df0dba215445e8c2700ca02ec2bb857900fd01be00881910f32074c5d88561043207cc0ff8137080e103c037818d0a8208fc70b808f18fa088469c85a10b3e1df40b7802103ee02341128453089a077427b8f2280df32fc63b80a30aee15e4455807710aa03ea02cc059060901962fa85f3026a131409540598832016202ec2fb00ba0eea02cc42f0e92024c37d860f0e32304c0d9400180261e640088191026e1e0401b84e703fe07cc0e8815d043207340e98201098e01640b2842f00721dc40f2809303ae01942fc833d079222f445f88c5014e02a4465884317fa33d43e680410a1202fc2048029034608240004065826e1dc40f2860f0df612ac69c809303ae07343cc814902ae063408d806507aa0f3434e81ed0a01019630786fb0e921c6411e8655032a06cc0ea8da90132038427a808b06fe0f7a01cc191058a002c1698039033101662638f93081a33b402c88a319fe15dc5d886df0dba158409540418d663142009c4df00de0104009876d008301bc18a82db00de010400886bd0efe01941af82150182140412c826680df01bc02082650d7a1dfc7fd831b002901a63098348802b090400a801b803603e4379404183d200de3cd87ab006e166c02084db0a5213e403483cd157901a6008804106360322020c4df0081012617481ae8083034c00282b50022001401b82bb000a166c02080cf0eda01a2020c1cd03a600140e8859b02ba010429e833309f2022c07183e102ca1b6c63086a71ff10106002876d0b360334024877f073a0102067c53d0d1101a62cd80cd0efe033c07b8b8080cb047408980690a0101262cd80cd01a2470a020c2770092010424885011cee0c3a024c2770086085c19382a9009203f403240378f3600da047c155047e404a01bc037000a0a2404782ba81830f3c1e986a2811f14f42cd811a806f00dc008800b03e6075c00280c1011e0732060c191031a14e42cd897d109a2edc3b5876d03ca0424298807501820c1c14140c181820d3406a40c1a38600f406a40378f56004413c8005006e023e3b680c8806f00440c881d7031a07442cd81cd0e16028c426885110a6213c3b68bb7165a1fd443382690ed6079401b8e73019a0aea01bc0110322074c0e881f303fe002c0ae803706560edc141808f01820f942614037802206440f9859b2386034401b80f500ea0cb411440d182120c8407b83cf0bfa0b9a067c10905ce01a42fe40cd8b3608147fd40c98212166c06782b91cee0b9a05bc4bd0b5217e2047c3b5076e052c0a8408d89aa2efc38086a080d30f3c00a406585ca0cc2008c01104e601540328105069609aa032c01100aa09cc03280690b361dfc8e18e730d8e023c14d8fa7052d01a6139810503d101963cc86bd06a2001202ac313060a07a40f28799029d004608c80110f3600142cd8037011e470c1a58f0b0eda04241208266806f1e6c002859b0eda042429885010bfe0f3c14940118192046403481f3043207a4008808d006e15cc69c84df0ef2091402a854101990156110813703a607440ac8055039a33b410e81650daa183c34b874918090156735852f079e0f346e982a2806f023410c81d3049a073401b8f0b06b61dec02a81d109be140415081370a022bdc1f081651f263aac6794037846a1dfc35391c3007a023412681cd040208640e981d703fe074426380b7006e1cf428083e1079e0f340ad8165185a103446c86dd00ca167201bc0e7031e3e22008c0c9023207a409b821900d2075c0f98037031a03442b98d3909be1df43bc85cb039a34a400881d7026e06340e985cb039a34a45a380f506c6055c0e880251a0a23143e68d4d077608841288185044a07d42ee810f212621bc2128144821f057c60681e281a3032408c81e901a203c2008c0111b5903c609b80df8eea03d2068c34b04ea216c02391c30d8e059c047812309be184c0ed850108fa0fcc0e740c98f32001408c86bd068e0b42061c24f078e43242ee907f248502de046827503de039c179818e80d3062c0348005051239cc35f80f106963c2c0b580b7019101a60c5879b01e21834090808f170247ec3bf8403045501561fe820c806f00dc04680d10422187c10f8d391e16137c06f403783e6034413982c5031a0b64110924b006e3c2c021808f052d00de16280d103e6063416c822109be492c69c8273006e0adc27e80550f3607ec0e74037807e0b1406881f3031a0b6411084df249634e4061809904e6043c0648117006e1dfc01f84870d9a12340f4874d00d20af41ec8256822f03440f9818d05b208849258d3923860794061809920aa059416281d1022e1b3418a8305000a07a4109813e822f03440f982d90442492c69c877e821f03440f9818d05b208849258d39021e045c27a80c8822f03440f9818d05b208849258d39058a137c27c80c3013209cc0a98733022e) (ReplayFast.packedGroup 6 0x5cc3e88754806f004402a81370036037c008815d00a607441a58275008e106401b405b839a006c10c8011026e00040ce857503ae07cc1008cbf031a015406f805985ea004409b8001069609d402c8047244a1a9c107811f00d20bb202cc2f502ba004409b8001033a08642ba834b04ea43ec14a807502de13b45b0861a80a708640088137000206740e6903d098e1e640e9405180a218b41ff8f0b01b90146139874d17c60f6c116402f869600bc074404d84e60b741cc40418c161bec34b806d0d3e01f41ea8718807b006c56b8010806f1d24217805304c500c613a8c72805b09cc008800106960e44017811080571e64008401b8f36004618d8010802b09dc09d831e802309940088005002a00c415d4015800a0aec00882650d7a005413280110d7a006c0c3802b005a2e7c30990de805b3fec19281f7005a1dfa015c6bd003600aa018c6bd003600c400ac2cf030e0052018c28f04ee3fec1918327030e0e3c0fb804f00860abc1718320805b0b8c021402b84b20a2a008c01103d1009e35f869f0d3a22dc1e78c20804b3f4403b857f1d1100463d58010804315f47454011800a00dc0028011004a0992008c0110009004e20f8fa8802300dc008802b04c90046002803704ca004c0ff81f303a605740e6808d005a06440138913122a2464465884f11ae33d43e6803d02ca18fc5e68c65080e065409e81d7002206440ae81f3058a0b54118818d0442008417b84a707c20f3c30c86a715d900460ff81cd11ae05940f98191109e319409e81d703a62f340ca863f080e232c2b08bfd108600040ce842b0bd200c4713808f00b2094412e822100220ba401082f700a2077a008c011039900f6045826480630dc412a810d0e3e1ad402c4027832200040ce815d03a607cc0ff826500261db40208165007a0b1416a826d0462063411085470042026c01384970b7e3194207905f009e236c1b387f51981009e00982650eda0b1413685470042026c018823100820acc21585e9004e235431f8bcd080e065417b83cf030e0bfc19082c1159e184c8c340279f4a1db45d88bb7004d00c611386eb009e169415782fe804f158416382c5009a02d40478825112200c419c808309920a1c0b781770352061c5e688d711e61c9412883ab03be1e1c0d585a5004e013a01ec76d0082059401e85bf081e33fa01ec1ff0eda01040b2842b0bd2024c426886511aa23c45e6813d03ae09dc01e837104aa3dc4086833700b100f67d2876d085617a405a803d0f0e0d846c1806b11a2212471381cb18ea1c7c02d826080d702d444882b3085617a42b0808f006204042648acf00861c942688241092a09741f0826102d2187201ec0b50f06028c01e806b0066226c583808e8147389c5ad810281273e943b68bb116aa2edc2b08e27011e095402c88f311ae024c1f486b30c31024e0998e5d02e1016617c8058811f02ec05a807f039630ea046c1d304ca1b6c0458164805b09943b6834b04ea0acc8e180f7005a086c6c282c1009d016e1d38f72807b224401e401384ca004c02d80048027023400282650eda1dbc00980f4811b00040ce81d1039a05740d881d3000a07fc2f4808d02ca1b6c3b68be518c6235435a86b316aa13ac08584ee811b0014132803701171db4020c60f056600b402082c90582013c0fc82590d4902163fd80b506d602aa030c2370345010637f86fd00c20102037c13903961c7a035c1cb020d0186164804e80b7009401b4059810a1c92020c6ff0dfa013c07c828d04821a54809403d8396132409c8726806f1dbc386402d84b20bfa012c76d0c161afc0e382b3004a0bbc1208ffa80571db4009c2b90566050400982e7048203dc7fd91c2804b0acc3bf401385720acc0a08292802317040c64001802604dc00081f300221e6401283050d7e182c20082fd0d3e083c3c4822f00d61c0c0da87910daa00ac0eb802d01bd00ae0358310804b004401b800100261e6402c80f10c161afc01e804109b60fec16f802b0302135c01287f11ce6118c7fd404182ca07440e98137043206440e68201180233b445188a70ae62edc5968c6719e60f843188637030205bc0a184df0016097c280403d8c161bec34f874918ae199c45b80da805b09dc84d82c2804b34e41fd8e24802f0d9476f4001802603c426f801300021d2c00b82070a56093c0468ffb2192035401e86c700b5005e009800100b201bc00b401986062c34293401780261e640008059005a057c0b280370432074c0e884c703e607fc0088191026e00940c6806103b2055c0eb8017118e233c4688b2f11821f341218d05011617e42bb85ad0251005e0eb815d02ca01042b080930d4e023c45e882b002e08840cf825d0031005e11c8f010326005c0dc928d0496035a047c157098e07fc682808b016e15cc03f808f18ce03140d382551159024e3e2861b04e20882016c79900ba1bec58581fd05e205640d6802d0c4901661828012805b14bc016870700b1023e04585f900fe05ea046c2071ff6093c295874b0f3204dc0b082eb01860fcc20b8248811715e4796406f8a5e1d2c11f811b1a7216843be81f700b6030401590c880c309dc3a58dac80bb09dc06c4059835a0bc2000c013002200040f980590322002c16a8277072206342a083051b06035202cc0370402004c3cc81d3039a08640ae81f303fe))) (q (ReplayFast.packedGroup 6 0x7fc0e682011e72317c0e8801d02ca47040ba845b00760c342ac401d8cca0622006c1f3002204dc000819d0aea04d40978691001e064401780070c2a0034282801302ca149c05c87ff004202b40d282aa801300040ce81f3000e003c0c88b55176e13ac011803a8007015401e800f0016075c0e98009109a219445d88f103e6004409b8001033a15d409a812f001e064419b8691005e07fc0038615003a000c00685050026007c0b284c500c617ec1d48fd4803b07cc0088137000206742ba8135025e001c00781910d7e0cdc01781ff0c2a008472e889f10921b940b7801d184213142fd83af1f8a1c92010c1f3002204dc000819d0aea04d4097801302ca149c014400d8aea17a40ff81cd0402317c03284c51aee08dc129871e8013001c008800f032207cc02a86bf18ce0cdc1858691026e00040ce81d7001600f42ba802f03a617a40ff861516aa397427584ed07c209fc0068165004207441f1807f013e094c0048837034a05b40f8804b03c2316c46981bc8043001c30586bf0c62003c0088137000219f417e864b062e12148648fc105d9007e001807f02521ff406280bb02ae02b40d082a4803b01fc04f80c50176207c153819b03050066003860b0d7e00443a68277028e1cfa00ac143014100360038609001e004435f86fb0019004e0038609001e004435f86fb0d2e0f3c006c35d004d001e008879902ba001c008813700360864000819d0aea07cc00781910f02074c006802d00260b1411882d50442063400a8881114622ec46a8019014a074426380310bf5006610c8575026a04bc0b2802d03fe07341008c011fb217d40e8814902320c740208691113622c45838561006a02cc0b8888f00e21dd404840158022003c0c881f300260b540c682c5000204dc0ae801b0432001c0e9800d0e9a06742ba8b550042071435381190eea03d413b8391057a02bc107861300d20052009c001002204dc007819103e6057400d8219000e074c006819d0aea004c4148865114622ec4788019005e08640e981370aea04d40f9812f02ca00b40ff81390056007c04e807f031a1f540f08179050a0074052822102fa0722016c6b307d22e2c2bd402b8ac205fc19b8d26803f15d40ab80810bc202541c1820b02fa007a00cc219026e15d409a812f0e9a07fc0e682010eea3c847ec8f8318be03d40c68099098a09dc1c882bd058604e41748195044205f40e040138022000409b800f032207cc0ae801b0432001c0e9800d033a15d45aa8bb70042397427581c5024a1a9c08c828106560cb407a82771792019c0238057041e2bfa006c165033a15d40ff81d700160064017800d117604bc09a80b5002601dc0478b610af5004e2b08b51005500360ce802f003207fc5d88b550ee204c40e285611cba13ac19681cb001a049441981a503e205b2003c011026e07cc007863b000e00e406f40078022006c000800f03221e6409b8219033a05740f9802d1052213443288a3117623c4009906504023f6410c81d30aea04d40f9812f03fe07341008f391e42317c2fa81d1031a13140968049044205f40e480070382007405a8f710fa60cdc03f4013826e08640ce857503e6004c017c0830672390a009c1d70432074c09b819d0aea04d40978013005d00c61f38f1f098e1bd41c940138c7605740ff81370f020c0434886fb00c238840bc806f03a202d4009836b123d00be0eb821903a604dc0ce8575026a04bc31d815d03fe1e040e6820118ee317c7c18509098a029c20381190d221c64030819500de02147ea402d83a618ec09b82190aea05740f981ff16aa2edc010857b20f203fc72e84eb031a0744092802d053e0124110890104ba049c07a87d30ffa21e402e801d039a08040e48827105e2fdc460812f026a02ac289402d82ba04945db8bb103ae00ac006861b0e921a9c08c86fb0c1e1a7c0f5816d032a065c32b8673044100ae0bf83370075008e1f08114801f0044078800f0022008c3a58275127e0152007c0230022003c0df8304801f004409b80df0056004402a879903a605740b281d7026e00040ce801b043215d4011874b03e607fc1a58275008e083c0a6879506c200b4110800f03a200bc29a8290805f08840f9818d044635341238296801f15d407f8bef001e0c22016c01100aa09d41a5804700461d2c0a6879903a6057409b8001033a006c10c81f300b2063404a869b03a100ae00881370046015401880de804700040ce8011026e073401b8273003608641008575005a0134011816500aa1e6435f807303a61cac0da81d1005e01445c940238056004413d803701d600040ce81cd0036080409b82190aea00b4026822103e6074c12e802308e60742011c609033a0734100804d0432199403c8097007e02240c681e700460f0c1f08e9c809b44bc043804d00ea074402f8164805b004409b8037005a037a020cc1917fa0c7201bc011026e006c01b80df0432004409b8001033a15d40eb81cd03e6080465f818d069609d4015842903a60a64110825d00aa1afc305804701ba0104107816f02ca04ec0cf8b9703820d845d74037803608640088137000206740eb81f304020574029805b053208843cc81d3006e05940cf857503fe006403586b500ca22f460c882b09d6185c793406b82ca00640e68575033e097465f823b0dba36a4054833f016a) (q (ReplayFast.packedGroup 3 0xac2005c011072209dc00c800f0029002613b8bc9008e083c09d400383a6004409b8001033a07cc0ff800f0322075c005803d0aea015400180f5065a0d8c72180091c5e213443288bb189a2f5c00b83b5026a02e405a825b0ffe00942d38eba80070154003860b0d7e00440078191026e00040ce81d703e6002c01e8575005e074c2f481ff06160d640018e43010201ec0c68009109a219445188bb11e204bc09a800d0066080c12d8129076a05241b0836b018a02e440888390ffe03bc00e85050e96004c2ee80ad02ca413c3ca82ab009e1b540cf80b1080a0a1411080f30195007601981370aea04d434885e903ae) (ReplayFast.packedGroup 2 0x4001879d04c9000e000879d000a1db415d8007030e000a003c00105c60b3c567804303ee02f2001c001068a0112000c0110f32004409b80030036086402a80df00260594003860b0d7e00443a681d30002067409b827707222f8c6c18009069e002c04b81d10e56)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2155663 : (runProg 6 (evenMask 217) (s2155663,get4 s2155663 0) p2155663).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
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
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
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
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h44 h52 h58 h59 h61 h81 h97 h122 h126 h128 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u97 (R u65 Z23 65) 97)
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u33 := (R u97 Z1640 97)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u62 := (R u126 Z3158 126)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have good : Claims4 f s2155663 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3427,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1056 u69 69) u81 81),Z4063,(R (R Z1056 u69 69) u81 81),(R (R Z1056 u69 69) u81 81)⟩,Z1733,(R u128 Z2473 128)⟩,⟨⟨Z437,Z3653,Z437,Z437⟩,⟨(R (R Z1291 u25 25) u58 58),Z4133,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,(R u70 Z1935 70),Z2691⟩,⟨⟨Z633,Z3866,Z633,Z633⟩,Z1422,(R Z2168 u122 122),Z2846⟩,⟨⟨Z866,Z3994,Z866,Z866⟩,Z1563,Z2342,Z3211⟩⟩,⟨⟨⟨Z187,Z3496,Z187,Z187⟩,⟨(R u70 Z1102 70),Z4080,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u97 Z1783 97),Z2568⟩,⟨⟨Z481,Z3716,Z481,Z481⟩,⟨Z1330,Z4152,Z1330,Z1330⟩,(R u7 Z1977 7),(R Z2750 u125 125)⟩,⟨⟨(R u70 Z679 70),Z3907,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1476 u125 125),Z2219,(R Z2882 u52 52)⟩,⟨⟨Z909,(R Z4010 u60 60),Z909,Z909⟩,Z1585,(R u126 Z2374 126),(R u128 Z3297 128)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3564,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u71 Z1146 71),Z4097,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1835,(R (R (R Z2616 u49 49) u52 52) u59 59)⟩,⟨⟨Z538,Z3762,Z538,Z538⟩,Z1373,Z2022,Z2785⟩,⟨⟨(R u71 Z729 71),Z3943,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1509,Z2264,(R u121 Z3026 121)⟩,⟨⟨(R Z973 u52 52),Z4028,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u128 Z1622 128),Z2401,Z3327⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3613,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1186,Z4115,Z1186,Z1186⟩,(R u97 Z1883 97),Z2674⟩,⟨⟨Z574,Z3803,Z574,Z574⟩,Z1405,(R u121 Z2102 121),Z2814⟩,⟨⟨Z778,Z3977,Z778,Z778⟩,Z1534,Z2307,(R u128 Z3095 128)⟩,⟨⟨Z999,(R Z4045 u60 60),Z999,Z999⟩,Z1693,Z2430,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3436,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u6 Z1073 6),Z4067,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1751,(R u121 Z2516 121)⟩,⟨⟨Z459,Z3660,Z459,Z459⟩,⟨(R Z1295 u58 58),(R Z4137 u60 60),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1944 70),Z2695⟩,⟨⟨(R u6 Z650 6),Z3871,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1427,(R (R (R Z2191 u41 41) u44 44) u59 59),Z2853⟩,⟨⟨Z886,Z3998,Z886,Z886⟩,Z1567,Z2357,(R u128 Z3242 128)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3509,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u7 Z1116 7),Z4084,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1797 u67 67),Z2579⟩,⟨⟨Z493,Z3722,Z493,Z493⟩,⟨(R (R Z1345 u25 25) u59 59),Z4157,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u71 Z1993 71),Z2754⟩,⟨⟨(R u7 Z695 7),Z3915,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1480 u125 125),Z2250,(R u128 Z2890 128)⟩,⟨⟨Z919,Z4016,Z919,Z919⟩,Z1590,Z2384,(R u128 (R u126 Z3303 126) 128)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3570,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u71 Z1153 71),Z4102,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1842,Z2625⟩,⟨⟨(R Z552 u44 44),Z3776,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1377,Z2033,(R u126 Z2790 126)⟩,⟨⟨Z739,Z3951,Z739,Z739⟩,Z1513,Z2268,(R u121 Z3036 121)⟩,⟨⟨(R Z977 u52 52),Z4033,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u128 Z1633 128),Z2412,Z3335⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3617,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1200,Z4119,Z1200,Z1200⟩,(R u97 Z1890 97),Z2678⟩,⟨⟨Z578,Z3817,Z578,Z578⟩,Z1409,Z2135,Z2823⟩,⟨⟨(R u1 Z795 1),Z3982,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1538,(R Z2323 u125 125),(R Z3102 u122 122)⟩,⟨⟨Z1003,Z4050,Z1003,Z1003⟩,Z1710,Z2435,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3443,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u70 Z1086 70),Z4071,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1769 u33 33),(R u121 (R u97 Z2528 97) 121)⟩,⟨⟨(R (R Z468 u66 66) u73 73),Z3689,(R (R Z468 u66 66) u73 73),(R (R Z468 u66 66) u73 73)⟩,⟨Z1306,Z4142,Z1306,Z1306⟩,(R u70 Z1950 70),Z2700⟩,⟨⟨(R u70 Z664 70),Z3882,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1457,(R (R Z2195 u44 44) u59 59),Z2857⟩,⟨⟨(R (R Z895 u66 66) u81 81),Z4002,(R (R Z895 u66 66) u81 81),(R (R Z895 u66 66) u81 81)⟩,Z1573,(R u126 Z2361 126),(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3515,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u7 Z1124 7),Z4089,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R (R Z1820 u44 44) u52 52),(R Z2588 u122 122)⟩,⟨⟨Z507,Z3737,Z507,Z507⟩,⟨Z1355,(R Z4162 u60 60),Z1355,Z1355⟩,(R u71 Z2000 71),Z2760⟩,⟨⟨(R u7 Z706 7),Z3923,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1484,Z2254,Z2908⟩,⟨⟨Z942,Z4020,Z942,Z942⟩,Z1604,Z2388,(R u128 Z3308 128)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3577,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1163,Z4106,Z1163,Z1163⟩,Z1849,Z2638⟩,⟨⟨Z557,Z3783,Z557,Z557⟩,Z1383,Z2048,(R u126 Z2797 126)⟩,⟨⟨Z751,Z3959,Z751,Z751⟩,Z1518,Z2272,(R u121 Z3040 121)⟩,⟨⟨Z985,Z4037,Z985,Z985⟩,(R u97 (R u65 Z1675 65) 97),Z2419,Z3351⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3632,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1215,Z4124,Z1215,Z1215⟩,Z1905,Z2682⟩,⟨⟨(R Z604 u5 5),Z3827,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1413,(R (R Z2143 u44 44) u58 58),Z2834⟩,⟨⟨Z847,Z3986,Z847,Z847⟩,Z1543,(R Z2328 u125 125),(R u61 (R u57 Z3122 57) 61)⟩,⟨⟨(R Z1028 u5 5),Z4054,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u97 Z1720 97),Z2450,Z3403⟩⟩⟩,⟨⟨⟨⟨Z161,Z3479,Z161,Z161⟩,⟨(R u70 Z1095 70),Z4076,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u97 Z1775 97),(R (R (R Z2562 u49 49) u52 52) u58 58)⟩,⟨⟨Z474,Z3710,Z474,Z474⟩,⟨(R Z1319 u122 122),Z4147,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u7 Z1965 7),Z2733⟩,⟨⟨(R u70 Z673 70),Z3886,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1465,Z2209,Z2869⟩,⟨⟨Z902,Z4006,Z902,Z902⟩,Z1579,Z2366,(R u128 (R u126 Z3292 126) 128)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3540,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1132,Z4093,Z1132,Z1132⟩,Z1828,(R Z2593 u122 122)⟩,⟨⟨(R (R Z522 u67 67) u73 73),Z3758,(R (R Z522 u67 67) u73 73),(R (R Z522 u67 67) u73 73)⟩,Z1369,Z2005,(R Z2778 u62 62)⟩,⟨⟨(R u71 Z721 71),Z3931,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1493,Z2260,(R u121 Z2942 121)⟩,⟨⟨(R (R Z950 u67 67) u81 81),Z4024,(R (R Z950 u67 67) u81 81),(R (R Z950 u67 67) u81 81)⟩,(R Z1611 u64 64),Z2393,Z3319⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3599,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1176,(R Z4110 u60 60),Z1176,Z1176⟩,(R (R Z1874 u5 5) u33 33),Z2643⟩,⟨⟨Z563,Z3789,Z563,Z563⟩,Z1392,Z2063,Z2808⟩,⟨⟨Z760,Z3967,Z760,Z760⟩,(R u126 Z1523 126),(R Z2298 u41 41),(R u128 Z3084 128)⟩,⟨⟨Z992,Z4041,Z992,Z992⟩,(R u97 (R u65 Z1682 65) 97),Z2424,Z3372⟩⟩,⟨⟨⟨Z425,Z3644,Z425,Z425⟩,⟨(R (R Z1263 u73 73) u81 81),Z4128,(R (R Z1263 u73 73) u81 81),(R (R Z1263 u73 73) u81 81)⟩,(R u6 Z1921 6),Z2687⟩,⟨⟨Z622,Z3831,Z622,Z622⟩,Z1417,(R Z2164 u122 122),Z2840⟩,⟨⟨Z856,Z3990,Z856,Z856⟩,Z1553,Z2333,(R u128 (R u126 Z3198 126) 128)⟩,⟨⟨Z1045,Z4058,Z1045,Z1045⟩,(R u97 Z1725 97),(R (R Z2460 u44 44) u64 64),Z3417⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3432,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1057,Z4064,Z1057,Z1057⟩,Z1736,(R u128 Z2477 128)⟩,⟨⟨Z440,Z3654,Z440,Z440⟩,⟨(R (R Z1292 u25 25) u58 58),Z4134,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R u70 Z1938 70),Z2692⟩,⟨⟨(R u6 Z644 6),Z3867,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1423,(R Z2169 u122 122),Z2847⟩,⟨⟨Z868,Z3995,Z868,Z868⟩,Z1564,(R Z2353 u62 62),(R u61 Z3227 61)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3501,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u70 Z1103 70),Z4081,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u97 Z1784 97),Z2570⟩,⟨⟨Z484,Z3718,Z484,Z484⟩,⟨Z1339,Z4153,Z1339,Z1339⟩,(R u7 Z1978 7),(R Z2751 u125 125)⟩,⟨⟨Z682,Z3909,Z682,Z682⟩,(R Z1477 u125 125),Z2220,(R Z2883 u64 64)⟩,⟨⟨Z911,Z4013,Z911,Z911⟩,Z1586,Z2377,(R u128 Z3299 128)⟩⟩,⟨⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),Z3566,(R u70 (R (R Z280 u66 66) u69 69) 70),(R u70 (R (R Z280 u66 66) u69 69) 70)⟩,⟨(R u71 Z1148 71),Z4098,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1837,(R (R (R Z2618 u49 49) u52 52) u59 59)⟩,⟨⟨(R Z549 u44 44),Z3763,(R Z549 u44 44),(R Z549 u44 44)⟩,Z1374,Z2023,Z2786⟩,⟨⟨(R u71 Z730 71),Z3945,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1510,Z2265,(R u121 Z3027 121)⟩,⟨⟨(R Z974 u52 52),(R Z4029 u60 60),(R Z974 u52 52),(R Z974 u52 52)⟩,(R u128 Z1623 128),Z2409,Z3328⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3614,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1190,Z4116,Z1190,Z1190⟩,(R u97 Z1884 97),Z2675⟩,⟨⟨Z575,Z3805,Z575,Z575⟩,Z1406,(R u121 (R u97 Z2104 97) 121),Z2815⟩,⟨⟨Z784,Z3979,Z784,Z784⟩,Z1535,Z2309,(R u128 Z3096 128)⟩,⟨⟨Z1000,Z4047,Z1000,Z1000⟩,Z1704,Z2431,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3437,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u6 Z1074 6),Z4068,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1752,(R u121 Z2519 121)⟩,⟨⟨Z460,Z3661,Z460,Z460⟩,⟨Z1300,Z4139,Z1300,Z1300⟩,(R u70 Z1946 70),Z2696⟩,⟨⟨(R u6 Z651 6),Z3875,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1428,(R (R Z2192 u41 41) u44 44),Z2854⟩,⟨⟨Z889,Z3999,Z889,Z889⟩,Z1569,(R u126 Z2358 126),(R u128 Z3243 128)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3510,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u7 Z1118 7),Z4085,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1799,Z2580⟩,⟨⟨Z495,Z3724,Z495,Z495⟩,⟨(R (R Z1346 u25 25) u59 59),Z4158,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R u71 Z1994 71),Z2756⟩,⟨⟨(R u7 Z700 7),Z3917,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1481,Z2251,(R u128 Z2896 128)⟩,⟨⟨Z929,Z4017,Z929,Z929⟩,Z1592,Z2385,(R u128 (R u126 Z3304 126) 128)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3572,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u71 Z1155 71),Z4103,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1846,Z2626⟩,⟨⟨(R Z553 u44 44),Z3778,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1378,Z2034,(R u126 Z2793 126)⟩,⟨⟨Z745,Z3953,Z745,Z745⟩,(R u126 Z1514 126),Z2269,(R u121 Z3037 121)⟩,⟨⟨Z978,Z4034,Z978,Z978⟩,Z1634,Z2413,Z3337⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3618,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1207,(R Z4120 u60 60),Z1207,Z1207⟩,Z1892,Z2679⟩,⟨⟨Z579,Z3823,Z579,Z579⟩,Z1410,(R (R (R Z2138 u41 41) u44 44) u58 58),Z2824⟩,⟨⟨(R u1 Z804 1),Z3983,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1539,(R Z2325 u125 125),(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨Z1004,Z4051,Z1004,Z1004⟩,(R Z1715 u33 33),Z2437,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3446,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u70 Z1089 70),Z4072,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1772 u33 33),(R u121 (R u97 Z2531 97) 121)⟩,⟨⟨(R (R Z469 u66 66) u73 73),Z3696,(R (R Z469 u66 66) u73 73),(R (R Z469 u66 66) u73 73)⟩,⟨Z1312,Z4143,Z1312,Z1312⟩,(R u70 Z1951 70),(R Z2723 u49 49)⟩,⟨⟨(R u70 Z667 70),Z3883,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1459,(R (R Z2196 u41 41) u59 59),Z2859⟩,⟨⟨(R (R Z896 u66 66) u81 81),Z4003,(R (R Z896 u66 66) u81 81),(R (R Z896 u66 66) u81 81)⟩,Z1575,Z2362,(R u128 Z3247 128)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3517,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u7 Z1127 7),Z4090,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R (R Z1823 u44 44) u52 52),(R Z2589 u122 122)⟩,⟨⟨Z510,Z3742,Z510,Z510⟩,⟨Z1362,Z4164,Z1362,Z1362⟩,(R u71 Z2002 71),Z2765⟩,⟨⟨(R u71 Z714 71),Z3925,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1486,Z2257,(R u121 Z2936 121)⟩,⟨⟨(R (R Z945 u67 67) u81 81),Z4021,(R (R Z945 u67 67) u81 81),(R (R Z945 u67 67) u81 81)⟩,Z1608,Z2389,(R u128 Z3315 128)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3578,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1170,Z4107,Z1170,Z1170⟩,Z1850,Z2639⟩,⟨⟨Z560,Z3784,Z560,Z560⟩,Z1386,Z2049,Z2802⟩,⟨⟨Z752,Z3961,Z752,Z752⟩,Z1519,Z2274,(R u121 Z3041 121)⟩,⟨⟨Z986,Z4038,Z986,Z986⟩,(R u97 (R u65 Z1676 65) 97),Z2420,Z3352⟩⟩,⟨⟨⟨(R (R Z391 u25 25) u41 41),Z3633,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u121 Z1246 121),Z4125,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u6 Z1912 6),Z2683⟩,⟨⟨Z609,Z3828,Z609,Z609⟩,Z1414,Z2150,Z2835⟩,⟨⟨Z849,Z3987,Z849,Z849⟩,Z1544,Z2329,(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨Z1032,Z4055,Z1032,Z1032⟩,(R u97 Z1721 97),(R (R Z2456 u44 44) u64 64),Z3405⟩⟩⟩,⟨⟨⟨⟨Z162,Z3486,Z162,Z162⟩,⟨(R u70 Z1097 70),Z4077,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1777,(R (R (R Z2563 u49 49) u52 52) u58 58)⟩,⟨⟨Z477,Z3712,Z477,Z477⟩,⟨(R Z1320 u122 122),Z4148,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u7 Z1971 7),Z2736⟩,⟨⟨(R u70 Z674 70),Z3900,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1466,Z2214,Z2875⟩,⟨⟨Z903,Z4007,Z903,Z903⟩,Z1582,(R u126 Z2367 126),(R u128 (R u126 Z3293 126) 128)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3546,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u71 Z1139 71),Z4094,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1831,Z2594⟩,⟨⟨(R (R Z526 u67 67) u73 73),Z3759,(R (R Z526 u67 67) u73 73),(R (R Z526 u67 67) u73 73)⟩,Z1370,Z2011,Z2780⟩,⟨⟨(R u71 Z723 71),(R Z3933 u60 60),(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1505 u62 62),Z2261,(R u121 Z2943 121)⟩,⟨⟨Z951,Z4025,Z951,Z951⟩,(R Z1612 u64 64),Z2394,Z3320⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z3602,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,⟨Z1178,Z4112,Z1178,Z1178⟩,(R (R Z1875 u5 5) u33 33),Z2644⟩,⟨⟨Z566,Z3791,Z566,Z566⟩,Z1402,(R u121 Z2093 121),Z2811⟩,⟨⟨Z771,Z3969,Z771,Z771⟩,(R u126 Z1525 126),Z2303,(R u128 Z3085 128)⟩,⟨⟨Z993,Z4042,Z993,Z993⟩,(R u97 (R u65 Z1684 65) 97),Z2425,Z3373⟩⟩,⟨⟨⟨Z431,Z3645,Z431,Z431⟩,⟨Z1269,(R Z4129 u60 60),Z1269,Z1269⟩,(R u6 Z1923 6),Z2688⟩,⟨⟨(R (R Z627 u69 69) u73 73),Z3832,(R (R Z627 u69 69) u73 73),(R (R Z627 u69 69) u73 73)⟩,Z1418,Z2165,Z2843⟩,⟨⟨Z858,Z3991,Z858,Z858⟩,Z1560,Z2334,(R u128 (R u126 Z3199 126) 128)⟩,⟨⟨(R (R Z1051 u69 69) u81 81),Z4059,(R (R Z1051 u69 69) u81 81),(R (R Z1051 u69 69) u81 81)⟩,(R u97 Z1727 97),(R (R Z2461 u44 44) u64 64),Z3422⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3433,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R u6 Z1069 6),Z4065,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1745 u66 66),(R u128 Z2478 128)⟩,⟨⟨Z442,Z3656,Z442,Z442⟩,⟨(R (R Z1293 u25 25) u58 58),Z4135,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,(R u70 Z1940 70),Z2693⟩,⟨⟨(R u6 Z647 6),Z3868,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1424,Z2170,Z2849⟩,⟨⟨Z882,Z3996,Z882,Z882⟩,Z1565,(R Z2354 u62 62),Z3231⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3505,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1105,Z4082,Z1105,Z1105⟩,(R u97 Z1786 97),Z2571⟩,⟨⟨Z487,Z3719,Z487,Z487⟩,⟨(R Z1343 u25 25),Z4154,(R Z1343 u25 25),(R Z1343 u25 25)⟩,(R u71 Z1988 71),(R Z2752 u125 125)⟩,⟨⟨Z686,Z3911,Z686,Z686⟩,(R Z1478 u125 125),Z2221,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z913,Z4014,Z913,Z913⟩,Z1587,Z2382,(R u128 (R u126 Z3301 126) 128)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3568,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u71 Z1150 71),(R Z4099 u60 60),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1839,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R Z550 u44 44),Z3764,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1375,Z2025,(R u126 Z2787 126)⟩,⟨⟨(R u71 Z732 71),Z3947,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u126 Z1511 126),Z2266,(R u121 Z3028 121)⟩,⟨⟨(R Z975 u52 52),Z4031,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u128 Z1626 128),Z2410,Z3331⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3615,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1191,Z4117,Z1191,Z1191⟩,Z1886,Z2676⟩,⟨⟨Z576,Z3808,Z576,Z576⟩,Z1407,(R u121 (R u97 Z2107 97) 121),Z2817⟩,⟨⟨Z789,Z3980,Z789,Z789⟩,Z1536,Z2311,(R u128 Z3097 128)⟩,⟨⟨Z1001,Z4048,Z1001,Z1001⟩,Z1705,Z2432,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3439,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u6 Z1076 6),Z4069,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1754,(R u121 (R u97 Z2522 97) 121)⟩,⟨⟨Z463,Z3663,Z463,Z463⟩,⟨Z1301,Z4140,Z1301,Z1301⟩,(R u70 Z1947 70),Z2698⟩,⟨⟨(R u6 Z653 6),Z3880,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u61 Z1437 61),(R (R (R Z2193 u41 41) u44 44) u59 59),Z2855⟩,⟨⟨(R (R Z892 u66 66) u81 81),Z4000,(R (R Z892 u66 66) u81 81),(R (R Z892 u66 66) u81 81)⟩,Z1571,Z2359,(R u128 Z3244 128)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3512,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u7 Z1120 7),Z4086,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1800,Z2583⟩,⟨⟨Z496,Z3733,Z496,Z496⟩,⟨(R Z1347 u59 59),(R Z4159 u60 60),(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u71 Z1997 71),Z2757⟩,⟨⟨(R u7 Z703 7),Z3919,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1482,Z2252,(R u128 Z2902 128)⟩,⟨⟨Z931,Z4018,Z931,Z931⟩,Z1595,Z2386,(R u128 (R u126 Z3305 126) 128)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3574,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u71 Z1156 71),Z4104,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1847,Z2627⟩,⟨⟨Z554,Z3780,Z554,Z554⟩,Z1380,Z2038,(R u126 Z2794 126)⟩,⟨⟨Z746,Z3955,Z746,Z746⟩,(R u126 Z1516 126),Z2270,(R u121 Z3038 121)⟩,⟨⟨Z980,Z4035,Z980,Z980⟩,(R u97 (R u65 Z1670 65) 97),Z2414,Z3339⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3619,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1213,Z4122,Z1213,Z1213⟩,(R u97 Z1895 97),Z2680⟩,⟨⟨Z580,Z3825,Z580,Z580⟩,Z1411,(R (R (R Z2140 u41 41) u44 44) u58 58),Z2832⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3984,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1540,(R Z2326 u125 125),(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨Z1011,Z4052,Z1011,Z1011⟩,(R Z1716 u33 33),Z2439,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3470,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u70 Z1091 70),Z4073,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u97 Z1773 97),Z2541⟩,⟨⟨(R (R Z471 u66 66) u73 73),Z3707,(R (R Z471 u66 66) u73 73),(R (R Z471 u66 66) u73 73)⟩,⟨(R Z1317 u122 122),(R Z4144 u60 60),(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1952,Z2729⟩,⟨⟨(R u70 Z668 70),Z3884,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1460,Z2201,Z2862⟩,⟨⟨Z898,Z4004,Z898,Z898⟩,Z1576,(R u126 Z2363 126),(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3519,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u7 Z1129 7),Z4091,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R (R Z1824 u44 44) u52 52),(R Z2591 u122 122)⟩,⟨⟨Z519,Z3749,Z519,Z519⟩,⟨Z1365,(R Z4166 u60 60),Z1365,Z1365⟩,(R u71 Z2003 71),Z2766⟩,⟨⟨(R u71 Z717 71),Z3927,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1487,Z2258,(R u121 Z2937 121)⟩,⟨⟨(R (R Z947 u67 67) u81 81),Z4022,(R (R Z947 u67 67) u81 81),(R (R Z947 u67 67) u81 81)⟩,(R Z1609 u64 64),Z2390,Z3317⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3579,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1172,Z4108,Z1172,Z1172⟩,Z1851,Z2641⟩,⟨⟨Z561,Z3786,Z561,Z561⟩,Z1387,Z2061,Z2806⟩,⟨⟨Z755,Z3963,Z755,Z755⟩,(R u126 Z1520 126),Z2275,Z3050⟩,⟨⟨Z987,Z4039,Z987,Z987⟩,(R u97 (R u65 Z1679 65) 97),Z2421,Z3353⟩⟩,⟨⟨⟨Z421,Z3635,Z421,Z421⟩,⟨(R u121 Z1249 121),Z4126,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u6 Z1918 6),Z2684⟩,⟨⟨Z610,Z3829,Z610,Z610⟩,Z1415,Z2158,Z2836⟩,⟨⟨Z850,Z3988,Z850,Z850⟩,Z1547,Z2330,(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨Z1034,Z4056,Z1034,Z1034⟩,(R u97 Z1722 97),(R (R Z2458 u44 44) u64 64),Z3410⟩⟩⟩,⟨⟨⟨⟨Z163,Z3491,Z163,Z163⟩,⟨(R u70 Z1099 70),Z4078,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1778,(R (R (R Z2565 u49 49) u52 52) u58 58)⟩,⟨⟨Z478,Z3713,Z478,Z478⟩,⟨(R Z1321 u122 122),Z4149,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1973 7),(R Z2747 u125 125)⟩,⟨⟨(R u70 Z676 70),Z3903,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1468,Z2217,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z905,Z4008,Z905,Z905⟩,Z1583,Z2368,(R u128 (R u126 Z3294 126) 128)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3550,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u71 Z1142 71),Z4095,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1833,Z2613⟩,⟨⟨Z527,Z3760,Z527,Z527⟩,Z1371,Z2016,(R u126 Z2781 126)⟩,⟨⟨(R u71 Z726 71),Z3937,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1506 u62 62),Z2262,(R u121 Z2944 121)⟩,⟨⟨Z952,Z4026,Z952,Z952⟩,(R Z1613 u64 64),Z2395,Z3321⟩⟩,⟨⟨⟨Z315,Z3603,Z315,Z315⟩,⟨Z1181,Z4113,Z1181,Z1181⟩,(R u97 Z1879 97),Z2645⟩,⟨⟨Z567,Z3792,Z567,Z567⟩,Z1403,(R u121 Z2096 121),Z2812⟩,⟨⟨Z772,Z3971,Z772,Z772⟩,(R u126 Z1526 126),Z2304,Z3087⟩,⟨⟨Z995,Z4043,Z995,Z995⟩,(R u97 (R u65 Z1685 65) 97),Z2427,Z3375⟩⟩,⟨⟨⟨Z433,Z3651,Z433,Z433⟩,⟨Z1283,Z4131,Z1283,Z1283⟩,(R u6 Z1924 6),Z2689⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z3854,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,Z1419,(R Z2166 u122 122),Z2844⟩,⟨⟨Z860,Z3992,Z860,Z860⟩,Z1561,Z2336,(R u128 (R u126 Z3200 126) 128)⟩,⟨⟨(R (R Z1053 u69 69) u81 81),(R Z4060 u60 60),(R (R Z1053 u69 69) u81 81),(R (R Z1053 u69 69) u81 81)⟩,Z1730,(R u128 Z2464 128),Z3424⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3434,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u6 Z1071 6),Z4066,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1746,(R u128 Z2480 128)⟩,⟨⟨Z443,Z3658,Z443,Z443⟩,⟨(R (R Z1294 u25 25) u58 58),Z4136,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,(R u70 Z1941 70),Z2694⟩,⟨⟨(R u6 Z648 6),Z3870,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1426,Z2188,Z2850⟩,⟨⟨Z884,Z3997,Z884,Z884⟩,Z1566,Z2356,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3508,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1110,Z4083,Z1110,Z1110⟩,Z1789,Z2577⟩,⟨⟨Z490,Z3721,Z490,Z490⟩,⟨(R (R Z1344 u25 25) u59 59),(R Z4155 u60 60),(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R u71 Z1991 71),Z2753⟩,⟨⟨(R u7 Z694 7),Z3913,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1479 u125 125),Z2222,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z916,Z4015,Z916,Z916⟩,Z1589,Z2383,(R u128 (R u126 Z3302 126) 128)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3569,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u71 Z1152 71),Z4101,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1841,Z2621⟩,⟨⟨(R Z551 u44 44),Z3775,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1376,Z2028,(R u126 Z2788 126)⟩,⟨⟨Z735,Z3949,Z735,Z735⟩,Z1512,Z2267,(R u121 Z3029 121)⟩,⟨⟨(R Z976 u52 52),Z4032,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u128 Z1631 128),Z2411,Z3333⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3616,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1194,Z4118,Z1194,Z1194⟩,(R u97 Z1889 97),Z2677⟩,⟨⟨Z577,Z3816,Z577,Z577⟩,Z1408,Z2117,Z2819⟩,⟨⟨Z790,Z3981,Z790,Z790⟩,Z1537,Z2317,Z3098⟩,⟨⟨Z1002,Z4049,Z1002,Z1002⟩,Z1707,Z2433,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3441,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u6 Z1077 6),Z4070,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1763,(R u121 Z2525 121)⟩,⟨⟨Z466,Z3670,Z466,Z466⟩,⟨Z1303,Z4141,Z1303,Z1303⟩,(R u70 Z1949 70),Z2699⟩,⟨⟨(R u70 Z661 70),Z3881,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1455,(R (R (R Z2194 u41 41) u44 44) u59 59),Z2856⟩,⟨⟨(R (R Z894 u66 66) u81 81),Z4001,(R (R Z894 u66 66) u81 81),(R (R Z894 u66 66) u81 81)⟩,Z1572,Z2360,(R u128 Z3245 128)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3514,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u7 Z1122 7),(R Z4087 u60 60),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1803,Z2586⟩,⟨⟨Z506,Z3735,Z506,Z506⟩,⟨Z1350,Z4161,Z1350,Z1350⟩,(R u71 Z1999 71),Z2759⟩,⟨⟨(R u7 Z704 7),Z3921,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1483,Z2253,(R u128 Z2903 128)⟩,⟨⟨Z933,Z4019,Z933,Z933⟩,Z1601,Z2387,(R u128 (R u126 Z3306 126) 128)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3575,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1158,Z4105,Z1158,Z1158⟩,Z1848,Z2630⟩,⟨⟨Z556,Z3782,Z556,Z556⟩,Z1381,Z2042,(R u126 Z2796 126)⟩,⟨⟨Z749,Z3957,Z749,Z749⟩,(R u126 Z1517 126),Z2271,(R u121 Z3039 121)⟩,⟨⟨Z981,Z4036,Z981,Z981⟩,(R u97 (R u65 Z1673 65) 97),Z2415,Z3341⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3620,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1214,Z4123,Z1214,Z1214⟩,(R Z1902 u69 69),Z2681⟩,⟨⟨(R Z601 u5 5),Z3826,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1412,(R (R (R Z2141 u41 41) u44 44) u58 58),Z2833⟩,⟨⟨Z845,Z3985,Z845,Z845⟩,Z1541,(R Z2327 u125 125),(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨(R Z1025 u5 5),Z4053,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1718 u33 33),Z2444,Z3390⟩⟩⟩,⟨⟨⟨⟨Z141,Z3472,Z141,Z141⟩,⟨(R u70 Z1093 70),(R Z4074 u60 60),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u97 Z1774 97),Z2560⟩,⟨⟨(R (R Z472 u66 66) u73 73),Z3708,(R (R Z472 u66 66) u73 73),(R (R Z472 u66 66) u73 73)⟩,⟨(R Z1318 u122 122),Z4146,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1958,Z2730⟩,⟨⟨(R u70 Z670 70),Z3885,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1462,Z2203,Z2863⟩,⟨⟨Z900,Z4005,Z900,Z900⟩,Z1578,(R u126 Z2365 126),(R u128 (R u126 Z3291 126) 128)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3524,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u7 Z1130 7),Z4092,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R (R Z1825 u44 44) u52 52),(R Z2592 u122 122)⟩,⟨⟨(R (R Z521 u67 67) u73 73),Z3756,(R (R Z521 u67 67) u73 73),(R (R Z521 u67 67) u73 73)⟩,Z1367,(R u71 Z2004 71),(R Z2777 u62 62)⟩,⟨⟨(R u71 Z720 71),Z3929,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1492,Z2259,(R u121 Z2938 121)⟩,⟨⟨(R (R Z948 u67 67) u81 81),Z4023,(R (R Z948 u67 67) u81 81),(R (R Z948 u67 67) u81 81)⟩,(R Z1610 u64 64),Z2392,Z3318⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3598,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1174,Z4109,Z1174,Z1174⟩,Z1852,Z2642⟩,⟨⟨Z562,Z3787,Z562,Z562⟩,Z1389,Z2062,Z2807⟩,⟨⟨Z758,Z3965,Z758,Z758⟩,(R u126 Z1522 126),Z2276,(R u128 Z3083 128)⟩,⟨⟨Z990,Z4040,Z990,Z990⟩,(R u97 (R u65 Z1681 65) 97),Z2422,Z3359⟩⟩,⟨⟨⟨Z424,Z3641,Z424,Z424⟩,⟨(R u121 Z1255 121),Z4127,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u6 Z1920 6),Z2686⟩,⟨⟨Z616,Z3830,Z616,Z616⟩,Z1416,Z2161,Z2839⟩,⟨⟨Z854,Z3989,Z854,Z854⟩,Z1552,Z2331,(R (R u61 Z3129 61) u62 62)⟩,⟨⟨Z1039,Z4057,Z1039,Z1039⟩,(R u97 Z1724 97),(R Z2459 u64 64),Z3415⟩⟩⟩,⟨⟨⟨⟨Z164,Z3495,Z164,Z164⟩,⟨(R u70 Z1100 70),Z4079,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1780,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z480,Z3715,Z480,Z480⟩,⟨Z1322,(R Z4150 u60 60),Z1322,Z1322⟩,(R u7 Z1976 7),(R Z2748 u125 125)⟩,⟨⟨(R u70 Z677 70),Z3905,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1471,Z2218,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z907,(R Z4009 u60 60),Z907,Z907⟩,Z1584,(R u126 Z2372 126),(R u128 Z3296 128)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3563,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u71 Z1144 71),Z4096,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1834,(R (R (R Z2615 u49 49) u52 52) u59 59)⟩,⟨⟨Z529,Z3761,Z529,Z529⟩,Z1372,Z2019,(R u126 Z2784 126)⟩,⟨⟨(R u71 Z727 71),Z3940,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1508,Z2263,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨Z957,Z4027,Z957,Z957⟩,(R u128 Z1617 128),Z2399,Z3323⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3611,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1184,Z4114,Z1184,Z1184⟩,Z1881,Z2646⟩,⟨⟨Z569,Z3801,Z569,Z569⟩,Z1404,(R u121 (R u97 Z2098 97) 121),Z2813⟩,⟨⟨Z777,(R Z3973 u60 60),Z777,Z777⟩,Z1528,Z2306,Z3088⟩,⟨⟨Z998,Z4044,Z998,Z998⟩,(R u97 Z1687 97),Z2429,Z3376⟩⟩,⟨⟨⟨Z434,Z3652,Z434,Z434⟩,⟨Z1286,Z4132,Z1286,Z1286⟩,(R u6 Z1925 6),Z2690⟩,⟨⟨(R (R Z631 u69 69) u73 73),Z3861,(R (R Z631 u69 69) u73 73),(R (R Z631 u69 69) u73 73)⟩,Z1421,(R Z2167 u122 122),Z2845⟩,⟨⟨Z863,Z3993,Z863,Z863⟩,Z1562,Z2340,(R u126 (R (R Z3209 u122 122) u125 125) 126)⟩,⟨⟨(R (R Z1055 u69 69) u81 81),Z4062,(R (R Z1055 u69 69) u81 81),(R (R Z1055 u69 69) u81 81)⟩,Z1731,(R u128 Z2467 128),Z3425⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2155663 ok2155663)

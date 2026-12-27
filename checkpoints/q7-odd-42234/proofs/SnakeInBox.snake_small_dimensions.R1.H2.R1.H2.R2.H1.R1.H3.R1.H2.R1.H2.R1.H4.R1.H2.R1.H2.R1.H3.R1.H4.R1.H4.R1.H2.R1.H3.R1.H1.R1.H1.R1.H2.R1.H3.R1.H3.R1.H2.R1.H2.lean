import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s2268766 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 7248511036) (lf 286725) (lf 286725)) (node (lf 2751766563) (lf 139649252048936) (lf 2751766563) (lf 2751766563)) (lf 69823350956091) (lf 53332287234073)) (node (node (lf 385055) (lf 3178785) (lf 385055) (lf 385055)) (node (lf 6789194545579406164104) (lf 125359358771296) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5033730115) (lf 140202833862863)) (node (node (lf 100615985488019) (lf 3252619) (lf 100615985488019) (lf 100615985488019)) (lf 855780697969082534) (lf 3837319128084159971396) (lf 15638241477)) (node (node (lf 14832378013) (lf 15435874311) (lf 14832378013) (lf 14832378013)) (lf 8120705081) (lf 6375989323) (lf 15839617194))) (node (node (node (lf 73733) (lf 17249067257) (lf 73733) (lf 73733)) (node (lf 1368103) (lf 117660227125306) (lf 1368103) (lf 1368103)) (lf 106115691405471) (lf 119311307448473)) (node (node (lf 270353) (lf 3178801) (lf 270353) (lf 270353)) (lf 102816082649251) (lf 11953940561512599404548) (lf 53332690051161)) (node (node (lf 31338296188937) (lf 12483338298) (lf 31338296188937) (lf 31338296188937)) (lf 450611) (lf 128106595131529) (lf 128108608413863)) (node (node (lf 10805829787) (lf 12885426193) (lf 10805829787) (lf 10805829787)) (lf 136902151184553) (lf 12396576851988690042896) (lf 130307900350637))) (node (node (node (lf 1630343) (lf 3285391) (lf 1630343) (lf 1630343)) (node (lf 127005338443943) (lf 136352327729216) (lf 127005338443943) (lf 127005338443943)) (lf 9371810785588483047582) (lf 999920078253801626)) (node (node (lf 3025491222364862709779) (lf 3162439) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 7315267629) (lf 1630279) (lf 123709890961617)) (node (node (lf 7969822190145161576584) (lf 15436128358) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 32988704571412) (lf 129207314784459) (lf 57731139051561)) (node (node (lf 53328528777241) (lf 15704342545) (lf 53328528777241) (lf 53328528777241)) (lf 105015911211163) (lf 14564368533) (lf 15906709681))) (node (node (node (lf 1286289) (lf 3244303) (lf 1286289) (lf 1286289)) (node (lf 2066251531580122365960) (lf 15705210986) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 106115557171377) (lf 1826911)) (node (node (lf 1237015) (lf 3195229) (lf 1237015) (lf 1237015)) (lf 3288719403) (lf 127007486189767) (lf 6913024067)) (node (node (lf 837756402579759250) (lf 12482723847) (lf 837756402579759250) (lf 837756402579759250)) (lf 101167352037526) (lf 7315628109) (lf 16712016073)) (node (node (lf 8264866511433774596240) (lf 126454038577176) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 532541) (lf 122610110881943) (lf 6577340466)))) (node (node (node (node (lf 9518817198302440767492) (lf 69826438225983) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528357437477) (lf 14228570166) (lf 55528357437477) (lf 55528357437477)) (lf 69823350956079) (lf 119311441764553)) (node (node (lf 1302673) (lf 3293473) (lf 1302673) (lf 1302673)) (node (lf 8560118009301034123400) (lf 139653010145376) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5570617411) (lf 122610245099679)) (node (node (lf 6715326495144419672198) (lf 1089543) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 11215841098488869093392) (lf 3837319128084159971336) (lf 15906676901)) (node (node (lf 8117414157133615939732) (lf 16643981319) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35737953443865) (lf 7449862223) (lf 1941613))) (node (node (node (lf 1122437) (lf 141304358772929) (lf 1122437) (lf 1122437)) (node (lf 56628003282983) (lf 126456320278586) (lf 56628003282983) (lf 56628003282983)) (lf 140200686117047) (lf 136903761928345)) (node (node (lf 1319057) (lf 3277113) (lf 1319057) (lf 1319057)) (lf 837765199746654370) (lf 125907571876035) (lf 53332555735073)) (node (node (lf 3246879176145877762056) (lf 13422862408) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 3959873587) (lf 7969930299079227113608) (lf 127558852591782)) (node (node (lf 10671579287) (lf 1736721) (lf 10671579287) (lf 10671579287)) (lf 1116998273120780456) (lf 14027448521) (lf 69826438324327))) (node (node (node (lf 79791760533807327459983364) (lf 3178761) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127005875298467) (lf 14631370824) (lf 127005875298467) (lf 127005875298467)) (lf 35738356260897) (lf 1810525)) (node (node (lf 84672462880915) (lf 3162443) (lf 84672462880915) (lf 84672462880915)) (lf 11879686315) (lf 56630151028807) (lf 123709622460577)) (node (node (lf 1270031589472165906) (lf 16644087928) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 34638307680295) (lf 129207314768067) (lf 128108608659657)) (node (node (lf 87046201075363972919820304) (lf 17046683665) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 103366643761306) (lf 14295802005) (lf 17248886993))) (node (node (node (lf 1417349) (lf 3178773) (lf 1417349) (lf 1417349)) (node (lf 3837174995301750325256) (lf 123159664394326) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 141300197728433) (lf 69825498701903)) (node (node (lf 47832447000599) (lf 3277151) (lf 47832447000599) (lf 47832447000599)) (lf 3154468903) (lf 127008023044291) (lf 59930430972003)) (node (node (lf 2214830101) (lf 13422362631) (lf 2214830101) (lf 2214830101)) (lf 4362543159) (lf 15906480331) (lf 9150634525732254580904)) (node (node (lf 2617548835) (lf 100066832859176) (lf 2617548835) (lf 2617548835)) (lf 499741) (lf 122060287959190) (lf 16644866260)))) (node (node (node (node (lf 1204359) (lf 69826371108926) (lf 1204359) (lf 1204359)) (node (lf 95119098552483) (lf 125356540198966) (lf 95119098552483) (lf 95119098552483)) (lf 69823216705567) (lf 123709622509721)) (node (node (lf 1433735) (lf 3162407) (lf 1433735) (lf 1433735)) (node (lf 10994520702001000833058) (lf 139653278580836) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 13624713411) (lf 140202699579551)) (node (node (lf 7896026205551422750854) (lf 1187973) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 106114751783081) (lf 119311039013063) (lf 57731273482279)) (node (node (lf 4228128799) (lf 10200743953) (lf 4228128799) (lf 4228128799)) (lf 94300641436780481776779288) (lf 14966989007) (lf 7315742765))) (node (node (node (lf 1105927) (lf 17248821441) (lf 1105927) (lf 1105927)) (node (lf 88858040197222780681601030) (lf 109964048269376) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 105015911309471) (lf 9150562459341049888920)) (node (node (lf 1543675923) (lf 3277119) (lf 1543675923) (lf 1543675923)) (lf 1053944579064422562) (lf 125907840344261) (lf 436900846807679008)) (node (node (lf 119307817394327) (lf 14362386518) (lf 119307817394327) (lf 119307817394327)) (lf 3959840787) (lf 8560262142083443753096) (lf 66527500755045)) (node (node (lf 14966579351) (lf 1785873) (lf 14966579351) (lf 14966579351)) (lf 1531963) (lf 15101206729) (lf 69826438324271))) (node (node (node (lf 7379382255801213173892) (lf 3178765) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8486322021408760414342) (lf 128656283091016) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 292766964886405152) (lf 123709890978005)) (node (node (lf 10182728842672787832836) (lf 3211601) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 11879686309) (lf 56630687948871) (lf 9445746397716005126304)) (node (node (lf 120407194837147) (lf 1105937) (lf 120407194837147) (lf 120407194837147)) (lf 279253966913945622) (lf 5167996997) (lf 15638257833)) (node (node (lf 106113677910169) (lf 102264782405656) (lf 106113677910169) (lf 106113677910169)) (lf 4362575931) (lf 52232641470535) (lf 140753327947952))) (node (node (node (lf 1679533) (lf 3162391) (lf 1679533) (lf 1679533)) (node (lf 128104447402149) (lf 136353804124246) (lf 128104447402149) (lf 128104447402149)) (lf 7121298999747529801888) (lf 12913153249393488019486)) (node (node (lf 84023517438318590189256710) (lf 3195245) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 7449468967) (lf 8486466157489772093574) (lf 55531981545509)) (node (node (lf 6241361941) (lf 14362001415) (lf 6241361941) (lf 6241361941)) (lf 35737953558569) (lf 14832738501) (lf 59930565173291)) (node (node (lf 3422871587) (lf 14228455464) (lf 3422871587) (lf 3422871587)) (lf 105565801365676) (lf 1777753) (lf 16712016089)))) (node (node (node (node (lf 1597587) (lf 140754602934462) (lf 1597587) (lf 1597587)) (node (lf 774711505958748292) (lf 139650191573046) (lf 774711505958748292) (lf 774711505958748292)) (lf 96114251527134608856825886) (lf 123709622493385)) (node (node (lf 1695919) (lf 3162411) (lf 1695919) (lf 1695919)) (node (lf 129204361732267) (lf 136355146301546) (lf 129204361732267) (lf 129204361732267)) (lf 55530236715075) (lf 9371954918371161129118)) (node (node (lf 18143619768329) (lf 11275378728) (lf 18143619768329) (lf 18143619768329)) (lf 11879686313) (lf 128106595147913) (lf 495453140528414758)) (node (node (lf 6375596059) (lf 12214255633) (lf 6375596059) (lf 6375596059)) (lf 101717107875993) (lf 999913480378728646) (lf 15906726117))) (node (node (node (lf 581639) (lf 3195139) (lf 581639) (lf 581639)) (node (lf 96218610196643) (lf 123158187999296) (lf 96218610196643) (lf 96218610196643)) (lf 140200551833775) (lf 122610379350171)) (node (node (lf 1812127763) (lf 3195205) (lf 1812127763) (lf 1812127763)) (lf 4094009387) (lf 8412634141899923931268) (lf 141302345490649)) (node (node (lf 6789122479188201341064) (lf 15033475168) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 4093943829) (lf 120410416455883) (lf 66527500754985)) (node (node (lf 35736342749209) (lf 15301640209) (lf 35736342749209) (lf 35736342749209)) (lf 270248416591036442) (lf 1522263958621798418) (lf 13503516619794991923246))) (node (node (node (lf 630801) (lf 3293453) (lf 630801) (lf 630801)) (node (lf 26940786663461) (lf 1786068) (lf 26940786663461) (lf 26940786663461)) (lf 141300197744825) (lf 121510733455517)) (node (node (lf 117108525703317) (lf 3227987) (lf 117108525703317) (lf 117108525703317)) (lf 15906218149) (lf 113812943986883) (lf 7181475939)) (node (node (lf 102815008776339) (lf 11274616839) (lf 102815008776339) (lf 102815008776339)) (lf 101717107859607) (lf 6241787981) (lf 16712016101)) (node (node (lf 123705863938201) (lf 117657945423896) (lf 123705863938201) (lf 123705863938201)) (lf 4094124077) (lf 423386749323591702) (lf 1153051262549885104))) (node (node (node (lf 647185) (lf 3162395) (lf 647185) (lf 647185)) (node (lf 128105521160359) (lf 15436824678) (lf 128105521160359) (lf 128105521160359)) (lf 9445602264933327044768) (lf 123710025195679)) (node (node (lf 118207768879251) (lf 3211631) (lf 118207768879251) (lf 118207768879251)) (lf 12819243183) (lf 40136939708425) (lf 468429893160960036)) (node (node (lf 12684861595) (lf 15033171975) (lf 12684861595) (lf 12684861595)) (lf 66524279136297) (lf 1695823) (lf 486447590205374506)) (node (node (lf 11476967587) (lf 125355600674856) (lf 11476967587) (lf 11476967587)) (lf 1564735) (lf 66526426882121) (lf 7315628093))))) (node (node (node (node (node (lf 286727) (lf 7248511036) (lf 286727) (lf 286727)) (node (lf 55528088969251) (lf 102266795671606) (lf 55528088969251) (lf 55528088969251)) (lf 35738356211759) (lf 66526963769369)) (node (node (lf 647199) (lf 3211553) (lf 647199) (lf 647199)) (node (lf 8560118009301034123428) (lf 126458870415456) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5570601027) (lf 140202833862815)) (node (node (lf 118208171532435) (lf 3187075) (lf 118208171532435) (lf 118208171532435)) (lf 1450033) (lf 3246987285079943315464) (lf 15638241445)) (node (node (lf 12684861589) (lf 15436144742) (lf 12684861589) (lf 12684861589)) (lf 3825541145) (lf 7449731147) (lf 129758144315562))) (node (node (node (lf 172037) (lf 141304358969569) (lf 172037) (lf 172037)) (node (lf 30239321546787) (lf 14631256122) (lf 30239321546787) (lf 30239321546787)) (lf 140200686117051) (lf 136904298930377)) (node (node (lf 401425) (lf 3211569) (lf 401425) (lf 401425)) (lf 129204361715875) (lf 11953940561512800755716) (lf 53332690051153)) (node (node (lf 3246879176145877778452) (lf 12885426181) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 483379) (lf 128107668971721) (lf 15571148998)) (node (node (lf 10805829783) (lf 12886089792) (lf 10805829783) (lf 10805829783)) (lf 136902151184537) (lf 12396644407632502292496) (lf 15906676941))) (node (node (node (lf 1122313) (lf 3293443) (lf 1122313) (lf 1122313)) (node (lf 127005875314855) (lf 139650862661696) (lf 127005875314855) (lf 127005875314855)) (lf 9371806279240076607646) (lf 122060556427418)) (node (node (lf 10134659219) (lf 3211591) (lf 10134659219) (lf 10134659219)) (lf 4094009381) (lf 47833655337027) (lf 141302345474265)) (node (node (lf 7969822190145161560200) (lf 15704342533) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 32989107224596) (lf 120410416439491) (lf 66527500509225)) (node (node (lf 53330676293661) (lf 15704662122) (lf 53330676293661) (lf 53330676293661)) (lf 104466222637226) (lf 14832804037) (lf 17248919761))) (node (node (node (lf 1417361) (lf 3260687) (lf 1417361) (lf 1417361)) (node (lf 3837174995301750325284) (lf 16644735096) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 106115557171361) (lf 53332690001999)) (node (node (lf 30238247673875) (lf 3277149) (lf 30238247673875) (lf 30238247673875)) (lf 3288719399) (lf 127008023060679) (lf 6913024035)) (node (node (lf 981871590655615122) (lf 12483354682) (lf 981871590655615122) (lf 981871590655615122)) (lf 855785096552431766) (lf 14027432139) (lf 16712016041)) (node (node (lf 8265006124671624773776) (lf 128653061865496) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 4362575917) (lf 119311441649815) (lf 2040037)))) (node (node (node (node (lf 1204357) (lf 8523726942) (lf 1204357) (lf 1204357)) (node (lf 6778331173) (lf 117659958689846) (lf 6778331173) (lf 6778331173)) (lf 69823350956063) (lf 119311441764505)) (node (node (lf 1433745) (lf 3195173) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034107016) (lf 126459138850916) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 5570650179) (lf 140202699612367)) (node (node (lf 7895918115861830975622) (lf 1106053) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11215908654132681342992) (lf 3837319128084159954952) (lf 15369543845)) (node (node (lf 1302559) (lf 16644104312) (lf 1302559) (lf 1302559)) (lf 66524816023593) (lf 4058707078566841499718) (lf 7315742821))) (node (node (node (lf 1220741) (lf 17249018081) (lf 1220741) (lf 1220741)) (node (lf 56628540153895) (lf 128655343566906) (lf 56628540153895) (lf 56628540153895)) (lf 140200686117039) (lf 9150593986187843240136)) (node (node (lf 1450129) (lf 3162431) (lf 1450129) (lf 1450129)) (lf 1053937981860438178) (lf 117111747289283) (lf 436900847076180048)) (node (node (lf 84122774184073) (lf 1736709) (lf 84122774184073) (lf 84122774184073)) (lf 3691405347) (lf 8560226109437932765320) (lf 127558852591782)) (node (node (lf 12819095707) (lf 1736849) (lf 12819095707) (lf 12819095707)) (lf 1116998273120780440) (lf 15101206735) (lf 61030076833871))) (node (node (node (lf 79791760605864921497911300) (lf 3211529) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127005875364007) (lf 123158724870216) (lf 127005875364007) (lf 127005875364007)) (lf 292768064666533936) (lf 6510321741)) (node (node (lf 1220629) (lf 3195211) (lf 1220629) (lf 1220629)) (lf 11611234469) (lf 56630687899719) (lf 9445746397716005191888)) (node (node (lf 1270046982769180699) (lf 17046683653) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 34638307680279) (lf 981897982156300482) (lf 128108608659625)) (node (node (lf 88521357631641) (lf 17046839422) (lf 88521357631641) (lf 88521357631641)) (lf 104466155389082) (lf 990910679573102740) (lf 17248886961))) (node (node (node (lf 1679493) (lf 3195157) (lf 1679493) (lf 1679493)) (node (lf 3837174995301750308872) (lf 125358687682646) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 141300197728417) (lf 69825498701855)) (node (node (lf 47832446984211) (lf 3293535) (lf 47832446984211) (lf 47832446984211)) (lf 4228243499) (lf 127008023109831) (lf 57731139264549)) (node (node (lf 4093911069) (lf 13422878792) (lf 4093911069) (lf 4093911069)) (lf 3825655849) (lf 14027432133) (lf 1925227)) (node (node (lf 2885984291) (lf 102265856147496) (lf 2885984291) (lf 2885984291)) (lf 106115557187757) (lf 118761685827734) (lf 2039929)))) (node (node (node (node (lf 1335431) (lf 141304358756543) (lf 1335431) (lf 1335431)) (node (lf 125905424130211) (lf 126456051843126) (lf 125905424130211) (lf 125905424130211)) (lf 69823216672815) (lf 136903762043081)) (node (node (lf 1695879) (lf 3211559) (lf 1695879) (lf 1695879)) (node (lf 10994736874783114616866) (lf 128658296356966) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 13624729795) (lf 9371954918371161194702)) (node (node (lf 1253401) (lf 10200743941) (lf 1253401) (lf 1253401)) (lf 11879702697) (lf 114912455614601) (lf 61029808365607)) (node (node (lf 6375612447) (lf 10201735192) (lf 6375612447) (lf 6375612447)) (lf 106115288719529) (lf 13893198023) (lf 7315693645))) (node (node (node (lf 73735) (lf 1157564758855778496) (lf 73735) (lf 73735)) (node (lf 88859811084653856798556166) (lf 14228652096) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 140200551866551) (lf 9150593986187843141784)) (node (node (lf 1812111379) (lf 3309887) (lf 1812111379) (lf 1812111379)) (lf 1417261) (lf 125908377215173) (lf 436899747296051232)) (node (node (lf 119309428007063) (lf 1785861) (lf 119309428007063) (lf 119309428007063)) (lf 4094058533) (lf 1663051) (lf 57731273498697)) (node (node (lf 14966841503) (lf 1786001) (lf 14966841503) (lf 14966841503)) (lf 34638710399019) (lf 8265082710607389065360) (lf 69826438291535))) (node (node (node (lf 7379454313395251101828) (lf 3195149) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8486322024707362447494) (lf 136352864600136) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 106115691421873) (lf 123709890977997)) (node (node (lf 86321931657363) (lf 3293521) (lf 86321931657363) (lf 86321931657363)) (lf 12685025453) (lf 98530627489893313900199942) (lf 9445746397715736690848)) (node (node (lf 102814874558611) (lf 1187975) (lf 102814874558611) (lf 102814874558611)) (lf 252231819058266134) (lf 6241755211) (lf 136904835915977)) (node (node (lf 123705863954585) (lf 105563317338136) (lf 123705863954585) (lf 123705863954585)) (lf 4094124077) (lf 47834326425623) (lf 129757943038128))) (node (node (node (lf 918828892453732484) (lf 3211543) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 101716705222823) (lf 139652339056726) (lf 101716705222823) (lf 101716705222823)) (lf 9445602264933595545776) (lf 123710025195735)) (node (node (lf 84023517546408279781031942) (lf 3309933) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 7449600047) (lf 8486466157489704943750) (lf 59930162274341)) (node (node (lf 6241624093) (lf 14362402902) (lf 6241624093) (lf 6241624093)) (lf 35737953558553) (lf 15906480325) (lf 495455339820105802)) (node (node (lf 6644129827) (lf 117659019165736) (lf 6644129827) (lf 6644129827)) (lf 105565801365660) (lf 53332287348809) (lf 16712016057)))) (node (node (node (node (lf 1597603) (lf 140754602934462) (lf 1597603) (lf 1597603)) (node (lf 1026913085091496068) (lf 105565599039546) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 96114251522628260181950494) (lf 136904298930389)) (node (node (lf 927837191354318982) (lf 3195179) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102815948431523) (lf 139653681234026) (lf 102815948431523) (lf 102815948431523)) (lf 55530505150531) (lf 9371954918370892693662)) (node (node (lf 31337759301641) (lf 12214255621) (lf 31337759301641) (lf 31337759301641)) (lf 12953460909) (lf 128107132035269) (lf 468430992672604198)) (node (node (lf 4228112407) (lf 12215001142) (lf 4228112407) (lf 4228112407)) (lf 136901614297257) (lf 1712209) (lf 15906726093))) (node (node (node (lf 1122439) (lf 3219847) (lf 1122439) (lf 1122439)) (node (lf 100616656707747) (lf 125357211287616) (lf 100616656707747) (lf 100616656707747)) (lf 140200551833759) (lf 121510733373595)) (node (node (lf 3422740499) (lf 3227973) (lf 3422740499) (lf 3422740499)) (lf 7315234859) (lf 8412670170696942895236) (lf 141302345490641)) (node (node (lf 7969714099905612644488) (lf 15301640197) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 32989107339300) (lf 129206509478091) (lf 57731273269289)) (node (node (lf 53328528793625) (lf 15302008932) (lf 53328528793625) (lf 53328528793625)) (lf 279255615845777434) (lf 14832836821) (lf 13503584176538449985582))) (node (node (node (lf 237573) (lf 3326221) (lf 237573) (lf 237573)) (node (lf 22542605918217) (lf 15034122336) (lf 22542605918217) (lf 22542605918217)) (lf 106115691323553) (lf 123709890928845)) (node (node (lf 702645114753925252) (lf 3277139) (lf 702645114753925252) (lf 702645114753925252)) (lf 15906349229) (lf 118210990497987) (lf 6778806339)) (node (node (lf 120407194820755) (lf 11275395112) (lf 120407194820755) (lf 120407194820755)) (lf 105015642742935) (lf 7315529805) (lf 15638241481)) (node (node (lf 123708011454621) (lf 14630977560) (lf 123708011454621) (lf 123708011454621)) (lf 4094124061) (lf 396364601467912214) (lf 811091))) (node (node (node (lf 253959) (lf 3195163) (lf 253959) (lf 253959)) (node (lf 101716705222821) (lf 15705260138) (lf 101716705222821) (lf 101716705222821)) (lf 9445602263833815416992) (lf 123710025162959)) (node (node (lf 100615985504407) (lf 3285391) (lf 100615985504407) (lf 100615985504407)) (lf 11745452199) (lf 57729796874311) (lf 486444291670442020)) (node (node (lf 14832345243) (lf 15033491552) (lf 14832345243) (lf 14832345243)) (lf 66524279136281) (lf 5436465223) (lf 495454789460115498)) (node (node (lf 11476983971) (lf 126455112319016) (lf 11476983971) (lf 11476983971)) (lf 35738356244535) (lf 48934106505241) (lf 884828))))) (node (node (node (node (node (lf 286739) (lf 7248511036) (lf 286739) (lf 286739)) (node (lf 6778298403) (lf 105565330604086) (lf 6778298403) (lf 6778298403)) (lf 35738356211743) (lf 66526426767385)) (node (node (lf 647215) (lf 3244321) (lf 647215) (lf 647215)) (node (lf 8560081976655523119240) (lf 128657893703776) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 6644342851) (lf 122610245099727)) (node (node (lf 118209782145171) (lf 3219847) (lf 118209782145171) (lf 118209782145171)) (lf 35737416622121) (lf 3837283095438648967176) (lf 128108474179749)) (node (node (lf 14832345237) (lf 15704342535) (lf 14832345237) (lf 14832345237)) (lf 8120639529) (lf 6375989319) (lf 129758144315562))) (node (node (node (lf 303109) (lf 17249067233) (lf 303109) (lf 303109)) (node (lf 56627600613411) (lf 123157785346106) (lf 56627600613411) (lf 56627600613411)) (lf 106115691372719) (lf 123709622395033)) (node (node (lf 663569) (lf 3309873) (lf 663569) (lf 663569)) (lf 129205167055019) (lf 112713432342723) (lf 53332690051105)) (node (node (lf 3246879172297385738248) (lf 12885991488) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 417827) (lf 119311039013001) (lf 15571148966)) (node (node (lf 12819112095) (lf 13422362641) (lf 12819112095) (lf 12819112095)) (lf 136901614182553) (lf 114912858317001) (lf 15906676909))) (node (node (node (lf 40134926082057) (lf 3326211) (lf 40134926082057) (lf 40134926082057)) (node (lf 100617059360931) (lf 14228717640) (lf 100617059360931) (lf 100617059360931)) (lf 1581121) (lf 120960977551514)) (node (node (lf 10403094675) (lf 3227975) (lf 10403094675) (lf 10403094675)) (lf 7315234853) (lf 56629748359235) (lf 123709890961569)) (node (node (lf 1269787) (lf 15704563818) (lf 1269787) (lf 1269787)) (lf 1499191) (lf 129206509461699) (lf 13282128667113555558440)) (node (node (lf 53330676293657) (lf 16643981329) (lf 53330676293657) (lf 53330676293657)) (lf 104466222637210) (lf 121510330671253) (lf 17248919729))) (node (node (node (lf 1679505) (lf 3293455) (lf 1679505) (lf 1679505)) (node (lf 3837138962656239321096) (lf 17047388286) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 141300197728441) (lf 69825498701911)) (node (node (lf 30238650343447) (lf 3342685) (lf 30238650343447) (lf 30238650343447)) (lf 4228259887) (lf 118211393151171) (lf 7181459523)) (node (node (lf 1286173) (lf 12885426183) (lf 1286173) (lf 1286173)) (lf 104465886920854) (lf 13758980293) (lf 15638012073)) (node (node (lf 8265006124671624741008) (lf 136349643374616) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 4362575901) (lf 122609976533143) (lf 2040021)))) (node (node (node (node (lf 1335429) (lf 8523726910) (lf 1335429) (lf 1335429)) (node (lf 6778363941) (lf 14631223350) (lf 6778363941) (lf 6778363941)) (lf 69823216705591) (lf 123709622509769)) (node (node (lf 1695889) (lf 3227941) (lf 1695889) (lf 1695889)) (node (lf 1400875) (lf 128658162139236) (lf 1400875) (lf 1400875)) (lf 3615931174303144902723) (lf 140202699612319)) (node (node (lf 7896026202252887867526) (lf 1187845) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 97318524526761) (lf 114912455614661) (lf 1062977070777794724)) (node (node (lf 2214846491) (lf 17046683655) (lf 2214846491) (lf 2214846491)) (lf 66524816023577) (lf 14027448523) (lf 59930565189677))) (node (node (node (lf 1351813) (lf 17249018049) (lf 1351813) (lf 1351813)) (node (lf 56628540137507) (lf 136351925076026) (lf 56628540137507) (lf 56628540137507)) (lf 140200686117023) (lf 8265118743802991411352)) (node (node (lf 1712273) (lf 3211583) (lf 1712273) (lf 1712273)) (lf 1053944579064430763) (lf 125908377182403) (lf 436900847076180000)) (node (node (lf 101715094462613) (lf 1736837) (lf 101715094462613) (lf 101715094462613)) (lf 3691405331) (lf 8560262138234951729288) (lf 15503769766)) (node (node (lf 14966579355) (lf 14362001425) (lf 14966579355) (lf 14966579355)) (lf 1116994424628641944) (lf 14027432137) (lf 61030076833839))) (node (node (node (lf 110512261243017) (lf 3227913) (lf 110512261243017) (lf 110512261243017)) (node (lf 6715398561535624495238) (lf 125357748158536) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 292768064666533920) (lf 6510321693)) (node (node (lf 1677893651) (lf 3342667) (lf 1677893651) (lf 1677893651)) (lf 12684992683) (lf 56630151012419) (lf 8302034753247350751392)) (node (node (lf 87421711769747) (lf 17046741118) (lf 87421711769747) (lf 87421711769747)) (lf 34638307581975) (lf 1053955576194228418) (lf 16712016103)) (node (node (lf 106113677910173) (lf 92369177608216) (lf 106113677910173) (lf 106113677910173)) (lf 1548349) (lf 1761367) (lf 15638077617))) (node (node (node (lf 1417373) (lf 3227925) (lf 1417373) (lf 1417373)) (node (lf 97318121824421) (lf 126458199326806) (lf 97318121824421) (lf 97318121824421)) (lf 141300197695665) (lf 69825364418639)) (node (node (lf 47832447049751) (lf 3318163) (lf 47832447049751) (lf 47832447049751)) (lf 7449468971) (lf 7896134315035445444742) (lf 59930162520133)) (node (node (lf 6241394717) (lf 1736711) (lf 6241394717) (lf 6241394717)) (lf 3825655833) (lf 14832771277) (lf 61030211084387)) (node (node (lf 6644080675) (lf 105564391079976) (lf 6644080675) (lf 6644080675)) (lf 106115557187741) (lf 999917878962077846) (lf 17249018089)))) (node (node (node (node (lf 1597575) (lf 17181958366) (lf 1597575) (lf 1597575)) (node (lf 125905692565667) (lf 128655075131446) (lf 125905692565667) (lf 125905692565667)) (lf 69823216672799) (lf 119311441666201)) (node (node (lf 1433759) (lf 3227943) (lf 1433759) (lf 1433759)) (node (lf 10994736881380318609451) (lf 136354877866086) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 111063963566275) (lf 8265145767599913156766)) (node (node (lf 18143619768341) (lf 10201636888) (lf 18143619768341) (lf 18143619768341)) (lf 12953460911) (lf 128107668906183) (lf 61029808136231)) (node (node (lf 2080595991) (lf 11274616849) (lf 2080595991) (lf 2080595991)) (lf 106115288719513) (lf 14966972619) (lf 7315693613))) (node (node (node (lf 188423) (lf 3162371) (lf 188423) (lf 188423)) (node (lf 88859811120685952419553286) (lf 117660629778496) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 140200551866543) (lf 9150593986187708924056)) (node (node (lf 3422724115) (lf 3350935) (lf 3422724115) (lf 3422724115)) (lf 3288703019) (lf 125908377247941) (lf 123710025212065)) (node (node (lf 88520954912905) (lf 1785989) (lf 88520954912905) (lf 88520954912905)) (lf 3422855189) (lf 1486230763086635074) (lf 57731273498665)) (node (node (lf 8191210140627843104918) (lf 15033171985) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 279256166205636650) (lf 5839151171) (lf 69826438291503))) (node (node (node (lf 237585) (lf 3244301) (lf 237585) (lf 237585)) (node (lf 8486322024707295297670) (lf 139651399532616) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 106115691389105) (lf 123709890977949)) (node (node (lf 117108257235091) (lf 3342673) (lf 117108257235091) (lf 117108257235091)) (lf 15906250925) (lf 98531217785703672605851654) (lf 9445746396616225063072)) (node (node (lf 120407060603027) (lf 10200743943) (lf 120407060603027) (lf 120407060603027)) (lf 279253966913847318) (lf 7315497035) (lf 136904835915945)) (node (node (lf 123708011454623) (lf 109961363914776) (lf 123708011454623) (lf 123708011454623)) (lf 4094124061) (lf 52232641372183) (lf 140753327751344))) (node (node (node (lf 253969) (lf 3227927) (lf 253969) (lf 253969)) (node (lf 97318121824393) (lf 15034171488) (lf 97318121824393) (lf 97318121824393)) (lf 9445602264933595545760) (lf 123710025195727)) (node (node (lf 87421443301523) (lf 3342701) (lf 87421443301523) (lf 87421443301523)) (lf 11879702699) (lf 1646665) (lf 486445941139456068)) (node (node (lf 10805813403) (lf 1785863) (lf 10805813403) (lf 10805813403)) (lf 66524816023607) (lf 15906611405) (lf 495455339820105770)) (node (node (lf 3615787041520735256611) (lf 14631108648) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 103916332482716) (lf 66526963769431) (lf 16711884985)))) (node (node (node (node (lf 873787397950718084) (lf 140754602934462) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1026915284114751620) (lf 109963645616186) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 106115691405495) (lf 123709622493337)) (node (node (lf 1187857) (lf 3260715) (lf 1187857) (lf 1187857)) (node (lf 129204227498147) (lf 139654620758136) (lf 129204227498147) (lf 129204227498147)) (lf 55530505183301) (lf 9371950412022486253726)) (node (node (lf 48929945346057) (lf 12214902838) (lf 48929945346057) (lf 48929945346057)) (lf 12953460905) (lf 114912455598217) (lf 495453140528185382)) (node (node (lf 6375596055) (lf 12482723857) (lf 6375596055) (lf 6375596055)) (lf 136901614297241) (lf 53331750412361) (lf 15906726061))) (node (node (node (lf 1237127) (lf 3227907) (lf 1237127) (lf 1237127)) (node (lf 127004935774371) (lf 126456722931776) (lf 127004935774371) (lf 127004935774371)) (lf 7084410014100092207262) (lf 122610245001371)) (node (node (lf 5570224147) (lf 3260741) (lf 5570224147) (lf 5570224147)) (lf 3288703013) (lf 8412670172895966150788) (lf 123710025113761)) (node (node (lf 7969822190145161576596) (lf 15301910628) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 32989107339284) (lf 120410282221763) (lf 66527500738633)) (node (node (lf 53330676293663) (lf 15435874321) (lf 53330676293663) (lf 53330676293663)) (lf 105016045559963) (lf 121510599237781) (lf 17248919785))) (node (node (node (lf 368669) (lf 3162383) (lf 368669) (lf 368669)) (node (lf 57727649128487) (lf 15302557796) (lf 57727649128487) (lf 57727649128487)) (lf 141300197744817) (lf 123709890928797)) (node (node (lf 954848892909928580) (lf 3342675) (lf 954848892909928580) (lf 954848892909928580)) (lf 8707709976289488486564) (lf 127007083520195) (lf 6778806307)) (node (node (lf 120409073901723) (lf 12214255623) (lf 120409073901723) (lf 120409073901723)) (lf 104465954168998) (lf 6241755205) (lf 15638241449)) (node (node (lf 123708011454617) (lf 123155503644696) (lf 123708011454617) (lf 123708011454617)) (lf 4362575917) (lf 423386749323493398) (lf 811059))) (node (node (node (lf 385031) (lf 3244315) (lf 385031) (lf 385031)) (node (lf 128105521160357) (lf 16644784248) (lf 128105521160357) (lf 128105521160357)) (lf 1597507) (lf 140202833862871)) (node (node (lf 118208171548823) (lf 3309935) (lf 118208171548823) (lf 118208171548823)) (lf 12819226795) (lf 44535120453641) (lf 486445941139210276)) (node (node (lf 10805813397) (lf 15301640199) (lf 10805813397) (lf 10805813397)) (lf 4362543145) (lf 6376005711) (lf 130307900137643)) (node (node (lf 93469629776035) (lf 128654135607336) (lf 93469629776035) (lf 93469629776035)) (lf 35738356244527) (lf 66526426882073) (lf 884796))))) (node (node (node (node (node (lf 548899) (lf 2089087) (lf 548899) (lf 548899)) (node (lf 3020234789) (lf 109963377180726) (lf 3020234789) (lf 3020234789)) (lf 69823350956087) (lf 123709622509781)) (node (node (lf 9961593105864873607174) (lf 3277089) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118005452542083208) (lf 136354475212896) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 5033746499) (lf 140202699612375)) (node (node (lf 118209782210711) (lf 1105925) (lf 118209782210711) (lf 118209782210711)) (lf 35737416605737) (lf 3837319124235667931144) (lf 15906676933)) (node (node (lf 14832607389) (lf 15704580202) (lf 14832607389) (lf 14832607389)) (lf 8120639513) (lf 7449731143) (lf 15772237994))) (node (node (node (lf 565253) (lf 17249067201) (lf 565253) (lf 565253)) (node (lf 30239724216359) (lf 125356808634426) (lf 30239724216359) (lf 30239724216359)) (lf 106115691372703) (lf 136904298930329)) (node (node (lf 1187977) (lf 3211577) (lf 1187977) (lf 1187977)) (lf 129205167022243) (lf 117111478853827) (lf 53332555800609)) (node (node (lf 3246879176145877778440) (lf 13422362629) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 417811) (lf 8560262142083443769540) (lf 127558852591782)) (node (node (lf 14966595743) (lf 13422960712) (lf 14966595743) (lf 14966595743)) (lf 864792845495894168) (lf 123709085573321) (lf 1067481769849749676))) (node (node (node (lf 79790579942186610048679940) (lf 3350935) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005338427555) (lf 117661166649416) (lf 127005338427555) (lf 127005338427555)) (lf 35738356260913) (lf 122060489179290)) (node (node (lf 10403111059) (lf 3342663) (lf 10403111059) (lf 10403111059)) (lf 7315365933) (lf 47834058006599) (lf 141302345474257)) (node (node (lf 10404224882845128286226) (lf 16643981317) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 34638441930775) (lf 129207314800843) (lf 15638257893)) (node (node (lf 87045020344130017658339344) (lf 16644186232) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 855787295844155546) (lf 14832803989) (lf 15906513073))) (node (node (node (lf 1286277) (lf 3326223) (lf 1286277) (lf 1286277)) (node (lf 3837174991453258285064) (lf 14631485526) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 106115557105825) (lf 53332690001951)) (node (node (lf 47830836387863) (lf 3244383) (lf 47830836387863) (lf 47830836387863)) (lf 7449485359) (lf 127007486173379) (lf 1876069)) (node (node (lf 6241361947) (lf 12886007872) (lf 6241361947) (lf 6241361947)) (lf 1515577) (lf 14832738507) (lf 136904835670185)) (node (node (lf 1335331) (lf 139648178307096) (lf 1335331) (lf 1335331)) (lf 499757) (lf 122060287959238) (lf 1876181)))) (node (node (node (node (lf 1597573) (lf 8523595838) (lf 1597573) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 123157516910646) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 69823216705583) (lf 136904298930391)) (node (node (lf 1302663) (lf 3309861) (lf 1302663) (lf 1302663)) (node (lf 58827831861283) (lf 136354743648356) (lf 58827831861283) (lf 58827831861283)) (lf 13356277955) (lf 140202699579599)) (node (node (lf 7896026205551489900678) (lf 1089553) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 11879702701) (lf 128106595147973) (lf 1892455)) (node (node (lf 2214846487) (lf 17046757502) (lf 2214846487) (lf 2214846487)) (lf 66524279021593) (lf 14027448519) (lf 7315742797))) (node (node (node (lf 1613957) (lf 141303956119745) (lf 1613957) (lf 1613957)) (node (lf 56628540203047) (lf 139650460008506) (lf 56628540203047) (lf 56628540203047)) (lf 105015911309487) (lf 9150593986187843240088)) (node (node (lf 1204243) (lf 3244351) (lf 1204243) (lf 1204243)) (lf 1053944578930204834) (lf 117111747322053) (lf 436900847076114464)) (node (node (lf 101715631349911) (lf 14362001413) (lf 101715631349911) (lf 101715631349911)) (lf 3959840803) (lf 8560262142083443769480) (lf 1908841)) (node (node (lf 12819095703) (lf 14362484822) (lf 12819095703) (lf 12819095703)) (lf 1116998273120665752) (lf 15101206733) (lf 69826438324303))) (node (node (node (lf 6198790635083801870468) (lf 3260681) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8486285992611741450374) (lf 126457259802696) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 292768064398032928) (lf 1567305453124812828)) (node (node (lf 1946361877) (lf 3178833) (lf 1946361877) (lf 1946361877)) (lf 15906218155) (lf 56630687883331) (lf 9445746397716005191840)) (node (node (lf 102815008792731) (lf 1187847) (lf 102815008792731) (lf 102815008792731)) (lf 279253966913945638) (lf 1679437) (lf 15638257865)) (node (node (lf 123705863954589) (lf 100065759117336) (lf 123705863954589) (lf 123705863954589)) (lf 4362575931) (lf 48934106488855) (lf 140753327947984))) (node (node (node (lf 1679517) (lf 3277077) (lf 1679517) (lf 1679517)) (node (lf 101716168335525) (lf 128657222615126) (lf 101716168335525) (lf 101716168335525)) (lf 141300197630113) (lf 69825364418591)) (node (node (lf 84022336846697872777953286) (lf 3178857) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 4228243495) (lf 8486430125394151096454) (lf 59930162520101)) (node (node (lf 4093878293) (lf 1736839) (lf 4093878293) (lf 4093878293)) (lf 8120639543) (lf 15906513101) (lf 61030211084331)) (node (node (lf 2886000675) (lf 109962437656616) (lf 2886000675) (lf 2886000675)) (lf 864795044787617948) (lf 122060220711062) (lf 17249018041)))) (node (node (node (node (lf 1335443) (lf 17181958334) (lf 1335443) (lf 1335443)) (node (lf 125905692598437) (lf 136351656640566) (lf 125905692598437) (lf 125905692598437)) (lf 96111964126363120197550110) (lf 136903762043033)) (node (node (lf 1695903) (lf 3309863) (lf 1695903) (lf 1695903)) (node (lf 102816082665643) (lf 139653412798566) (lf 102816082665643) (lf 102816082665643)) (lf 1613893) (lf 9371954918371161194654)) (node (node (lf 13745439023113) (lf 11274616837) (lf 13745439023113) (lf 13745439023113)) (lf 106114751766697) (lf 119310502125705) (lf 495453140528414790)) (node (node (lf 4228112411) (lf 11275477032) (lf 4228112411) (lf 4228112411)) (lf 136902151184567) (lf 14966972615) (lf 13429720636300764741676))) (node (node (node (lf 319495) (lf 3187075) (lf 319495) (lf 319495)) (node (lf 88859811120685952352403462) (lf 14631305280) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 140200551866527) (lf 122610379350219)) (node (node (lf 5570207763) (lf 3178821) (lf 5570207763) (lf 5570207763)) (lf 3020251173) (lf 7822338331541218279556) (lf 123710025179345)) (node (node (lf 101715631349897) (lf 15033171973) (lf 101715631349897) (lf 101715631349897)) (lf 4094107685) (lf 1486246156383649867) (lf 66527500755017)) (node (node (lf 1318945) (lf 15033573472) (lf 1318945) (lf 1318945)) (lf 279256166205636634) (lf 5839151123) (lf 13503584176538450182190))) (node (node (node (lf 368657) (lf 3260685) (lf 368657) (lf 368657)) (node (lf 1384489) (lf 14363033686) (lf 1384489) (lf 1384489)) (lf 106115691389089) (lf 121510733455565)) (node (node (lf 117108525670547) (lf 3162451) (lf 117108525670547) (lf 117108525670547)) (lf 12684992677) (lf 98531217821735768159698950) (lf 6913040483)) (node (node (lf 120409073885339) (lf 10201653272) (lf 120409073885339) (lf 120409073885339)) (lf 105015777091751) (lf 5436448837) (lf 128108608430249)) (node (node (lf 106113677893785) (lf 14228324376) (lf 106113677893785) (lf 106113677893785)) (lf 499771) (lf 423386749323591750) (lf 140753059315888))) (node (node (node (lf 385041) (lf 3277079) (lf 385041) (lf 385041)) (node (lf 128104984289447) (lf 15302606948) (lf 128104984289447) (lf 128104984289447)) (lf 9445602264933595480224) (lf 140202833862875)) (node (node (lf 100615582834835) (lf 3162479) (lf 100615582834835) (lf 100615582834835)) (lf 11879702695) (lf 44535120453701) (lf 486445941139456036)) (node (node (lf 10537361557) (lf 1785991) (lf 10537361557) (lf 10537361557)) (lf 31339772715033) (lf 8707854109071898132676) (lf 495455339819909162)) (node (node (lf 11208532131) (lf 123156577386536) (lf 11208532131) (lf 11208532131)) (lf 105565801250972) (lf 53332287348761) (lf 1153058409375531192)))) (node (node (node (node (lf 1089541) (lf 17114579134) (lf 1089541) (lf 1089541)) (node (lf 1026915284316102788) (lf 14228602938) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 106115691405487) (lf 136903762026697)) (node (node (lf 139273) (lf 3309867) (lf 139273) (lf 139273)) (lf 129205167038635) (lf 11953832472922519257092) (lf 1843297)) (node (node (lf 18143619751945) (lf 12482723845) (lf 18143619751945) (lf 18143619751945)) (lf 7084346957107568115856) (lf 128107668906181) (lf 495452590436827174)) (node (node (lf 6375858207) (lf 12483436602) (lf 6375858207) (lf 6375858207)) (lf 106115288604825) (lf 53331750395977) (lf 130307900350669))) (node (node (node (lf 1368199) (lf 3260675) (lf 1368199) (lf 1368199)) (node (lf 100617059377319) (lf 128655746220096) (lf 100617059377319) (lf 100617059377319)) (lf 9371810785588751483038) (lf 122060556427466)) (node (node (lf 5570256915) (lf 3342661) (lf 5570256915) (lf 5570256915)) (lf 4094042157) (lf 8412670172896167501956) (lf 141302345490593)) (node (node (lf 7969822186296669536392) (lf 15435874309) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 30789681315860) (lf 129206375243971) (lf 66527500738601)) (node (node (lf 35736342732825) (lf 15436226662) (lf 35736342732825) (lf 35736342732825)) (lf 103916399583387) (lf 14564368581) (lf 15906709713))) (node (node (node (lf 9887797121271134814212) (lf 3211535) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 26940786647049) (lf 15436775526) (lf 26940786647049) (lf 26940786647049)) (lf 141300197744801) (lf 1008927826794610844)) (node (node (lf 954848893111279748) (lf 3178845) (lf 954848893111279748) (lf 954848893111279748)) (lf 1433647) (lf 118211393167559) (lf 7181492323)) (node (node (lf 120409073868947) (lf 12214919222) (lf 120409073868947) (lf 120409073868947)) (lf 104465954168982) (lf 7315497029) (lf 128108474212521)) (node (node (lf 7084274890716363292816) (lf 125354526933016) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 4362575901) (lf 423386199232135190) (lf 679987))) (node (node (node (lf 647175) (lf 3277083) (lf 647175) (lf 647175)) (node (lf 101716705222793) (lf 17047437438) (lf 101716705222793) (lf 101716705222793)) (lf 4765294659) (lf 123710025162911)) (node (node (lf 118209782161559) (lf 3342703) (lf 118209782161559) (lf 118209782161559)) (lf 12819226791) (lf 44535120437257) (lf 15906709733)) (node (node (lf 12684894365) (lf 15301927012) (lf 12684894365) (lf 12684894365)) (lf 4362543129) (lf 7449747535) (lf 15839617226)) (node (node (lf 1351717) (lf 136350717116456) (lf 1351717) (lf 1351717)) (lf 35738356244511) (lf 66526963769417) (lf 753724))))))
set_option maxRecDepth 524288 in
private def p2268766 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x249c0708b37155f2c145cf445f9622244c22f86211255117e4958b11122601340708b7b02820094011845f173a0774597445f955e2e6c0708b7b1622244c026813f01aa2d840a0817d162e248c5d2836f12362e4c253845f0a592e4e483801f1725117e5b08b99125e117c5bd8aaf126e17d45888913009a03840a0813f02fa2c5c49181d1036e2eb45d1893f16461ac449d859b16192e960708bae955f2c4448980e1009a2dec09f80d516c2241c00f872f17620dbc48d8aaf0a5a129c5c9cb8500392abe5b08bb106de246c5888913009a03845bd8141027e05f45d28b17124607443978907175a24fc5c9858f063a2abc1444bb19622244c02680e116f6050409f817d174a2c5c4918baf966e246c5b38b15962a247a5d2c72f1622244c070804d16f605045b081d3174a24fc5d48bad921a241c270809b175709043924b1796c20e04222890d03c62cdc04b8b1712352ea62d8852e974b16c45c94b999622244c0268b6101c22434483861516f605042f585e909be069c04d8ba512462e645d3c36f166d2e9648680e11622244c30a804d16f6050409f817d0bd2069c2228b2503c52dee1b38b7a974719840ee89370cca20544a54b9b8ebe1d5c5934b9789be17aa22fc45f12552e1611d8360960b1cdc5d1445f972a2d845cd8b97172a0d9c5b08b11122603845c2892f08be1884493836f160a2e7e5cf891a9747009c010850688bf2d845c2892f172e2e541b380e106de246c22f892717432c145cfcb3b127d2e160708b111226182c2f584c1172e2d84013802108be249c283873d1709117e5ca8b6106de246c1c0892306ce2c4448980e1009a050422f835e972f24ac2f88b9516c22c444898b97125e17d42fc8937124e2e740268b9a973b0d9c5b08b11122603840a081dd0702248a5cbcb9516c22e5c5cdc385122d2e5e07085f10bd617a42cb8b9506ce2d84588890d120e2e5c33f809b07020dbc4918b99923610945578362972f03842f885eb0bd2165c5ca836716c22c44489890d120e007c49b85ff124e136c0268141027e05f40d380d503c6026c00e845f04720dbc1b1891a972b2e5459b891b01c200940118343162a247c5b383e112452c5e0708b16972b2cdc48d8b11122600940118395165f2cbc4914b938e5e1cc429884b312752dee5888913004a008c1cc8b7a97231d443e94b8f89821cb25c6c221069d2e2e2068b489713250c3c5893a960b009c010873716092e1e203880c96c7199458e4b17962a247c58b835e963b101c4074b11963a251c1c38b109667021c20b886311f622c2588cb1101d2246c58e894701c22d8c491892b162a247c5b3841d07260d9448b822116661cfc5c2c7e712752e0e265871696c700940118b2f87c20d0a588c0e116c62c744a3892f1706246c5978923070e2c5448f8b67083a0e4c1b2892b122e08845888b32965f0e1c012802300420d0c0948449038a2cbc49b4b83963a251c1c38b3696231ce43a18b1096af15f45ab4b11962224fa423c087108e219a420c863108223a43384b8187f22d225bfc3d7076d2df61fc835e96f72cd448d4b79891e13ba5bac6610bdd2d8e5b180e1125e2c745ba894696ef057c1e547a38f4601ca5bac6030be22c9449b4b738f321f4a5b8c7b310152dbe27185ea96db1e8c3ec4b6b8dae1c5a5b4c6d70e352d9e20e835e96cb090c3924b638bfa2d8658e894696bf1a3c40a4b5d89c61c8a5adc2ff01352d6633486b116af15fc4054b558ce617a25a9c3cd07891c7e3d4871e96a30ca41a74879920621e25a7c023004204a25a6c80f0b1220325a5c6870c8521ee482887a969319944074b478bae161c4054b45863a11e25a1c6df0e312d061e887fe967f1a142a38646967b19844054b3b84860d8259cc661101d2cde0128023166b0c8419f4b33804a00841334b318d1217ba597c92b0c0e17a4330867d101e252a596c39b06c12cae2a48646965319443214b2792762c8c49f4b258bd219cc4994b238dae009c01286f896431a1c2f74b1f89921c5a58ec7e512552c6e1fc836496330bbc40648959202225258bc90d120e10c4217809a962b0c8c589c02500460cfa588c927161f138c5814b0d896614c2585c4d10bae162438b4b0989c61ca2583c90111892c162658506960718242f54b01804e0084283857b0a15227643f88fb11392bfe19183d706752bf636b86f695f70a9c3c34af98db21e2c3b94af78f162afa57ac82110292bce0ab815f02ba2bcc00e829b054201cc29c809a95e7055c0ae853d0a8601cc14b809a95e31524153801c95df08ac38c4aed81da03ac575c22d045e2ad655a800895d30f043234ae7829e0f12572c4370d22207a571c0cb067d2b860af864295bf13042cc4add81d20d4256dc22b069d2b6621a83ca95af1e043c382db0ad201ca56ac85f15a7017c41dc83b10a52b461208300959f20d40044acd8a921e12565c00900be20d4481885095930b3c1e14ac7908e2352562c54715871a2c31f4ac1881a203255fc3e10ff92af627185e69577136455cc54309292ade1e08642956b021c41c890510bd2ace42f8086956312443bf4aaf847e026c05380a913262ab61cc81409557090c3944aa9955229a42ff8a46955317d42fc8a4a954f281c2fc8a0a954b0dbc1c08a04954729ac2fa8a809543298c52b85f514b52a7e0b0800b00e5) (q (ReplayFast.packedGroup 6 0x176a658c4ed0b1e1f4a657c7310e3532b621380fb06bd32ae36f87e0995328ac1e88a3e994f15bc2d94ca586520fec1a74b5b807e2d6a651c435102d328618987d6993f25dc04d4c9d86460c845014c9b9316026a64cc6d70db22a4a64bc90310b9324e248854c98db324c4e58c4d138e200c05480a700c20194324881f102a0fe441288270cbe268c5a0899f0866266c2e385bb06ea0f84190833d089a0d4408a8c6c992726cc6498c36992b1d3c6354c93989a271c4dd8ba1013a243432485f50cca1ffc3fd86ab0d5a30145a4816b058e1e2c3c98b5705e6324602f87b910a223de48188f6991f021c077886311f621da646c3f9103d322e191833a991310cc1b24c55815a029c26084cb18a931363f289aa977319243fd4ba19772271c401864919121a7c5d0882f189932265dc89c700c201943f2865e990b1b5c39a8c3097732ee44d74abd8c122af261bcc7f136d2ee63248c370ffe0f343fd8789190a2ee43f589b300c20194644865f10662f3c4cf841d0fce0f144dd863b184b1e2c6124c898c9220c46264c85815a02ac3248c84977319245dc80ad0156321663187fa98ef02b40558c638f121f525dcc99b06de318c4d58c37139626cc32889b70c921fec3ff83cd177231dc4cf4bb98f121c3c4a780ad01560274206832915820d3c17887d317721d1c3c589ba98ef1e244d988030fce26ec3c589c30efe16ec31d83c50bd20c84629c3f918a5318e4cd8c371396200c03080650c9226fc6428407134620c44db865f18c61fec3ff8c45058e0f344cd840d133e101c4d18413082a0fe44a7809d121a1b5c3c98c770f662024043885f10ba24144818853119e017c0b586af0d5a17fc2d04c77815602a4238899b0e321c5c11584c1132e17bc1cf8c76990f1b7c3d48aee990b32140708c8696e72dcc4dd4c879006018403285e90d8616ec32f4c859336320e190836f06a1320607085ee986f311c61b4c7f8ca226aa63ec019018e303261bc80300c2019432f8649103e20541fc882713462d0461b899f086616ec4cd85e901c22f92631c7310e6e26ec4d3860918c531ee00c84e9021217ba63cc221176131de044895318eb0424639c0c707893146628833e98e302b40538953011a14bc29884a709e531be418882b13460e044e34c6d81c204ec4c94c6b815a02ac634c7890fa5319e11e872498cb01141334c638e5e1cdc6314c2386de308c4cd4c63961a269a60fc3f90802307a586c0ad014e2c32630c4011019317e36c86f6977b0d9c5de4c5d90c2021a62dc4cb0bb531663ae899697970e3c5e5899698af00640af8c0c98ab14a44d34c5381c20d42628c20b132d313e07085dc987b0f844024803987a192440188271899200e3248c3d100631365dd89a290031e244004803815a02ac62684230faa267c3c483d71005313605580a917a211da625c1fb055531263a7875b137e1b5c4dd4c47935619444d94c458fce26ea621c7e5138d31061fc8c3f879a11c261ec9cb0cc2192405680ab011a022440787ff0ff62eec1fc83cd07ae1e244d1899f0faa20c41e286390d3130ee36f871698730c8419d4c378152029c1b38375071a266c4c980ff0c16050261ac0ff162d305e3018c169867082c57e4c3184161be2617c74d0fad30b63ea8c2b8f121bd2614c20b0675309e07f83950281308e05480a706ce0e1c6114c258efe270a611c993184303fc0a04c1f878a267a60ec20b067d306e1f08c1984160d0a60bc1c50d5930561fc880e982706ec3584bcb8156029c1b3837b17953046124872c981f09243944c0d8a9a191a605c0ab014e1cbc39f828b132d30262a68644980f1ea438b4c058cca202a601c32906a13006265871a97ff02ac053824305012ff63d4871897f70e4c1404bf9893a1bd25fbc5b5159d2fd60748bf387f60d425f8c78b0ff92fbe1b38bed86420d4a5f5c1bf019e048a41cc90510712b5656a808697d30b0c15e845097cf03a41a94be586420d425f1c77b0eea155429a4b878f522e1a5dec0ab01520e041b78bbd13452f86067833c97bf07143584bdd879e11325edc38106460f3c19d4bd98eae1c8a5ebc24306c92f56428805e97a70e7c4cb4bd1879a1ffa5e7c3d70ffd2f36211847697970a24121899a97931e2c3fd4bc793762f163f389aa906f0fe41e1483582e6017c4288837040a0ccc41a87e10b6e0022567c837159d2f0e1e684769783132c2eb4bbd977a266a5dfc7890ff52ef6214847897770f843ff4bb9901a203c2c4866b176f021c3dc886511da23f2464c90311910fce248856509790fc61f9806d07e12db62d78b6c976b0e4c12182889767091c3924bb187260d725d7c4eb0e452eb62b884b6974b13a43914ba38ae212f25d0c0a9015a26bc4db860f0da52e7e1c18b9d808a04a25cdcb9b149e1d044fd4b9b8e661cd44f74b998bd214442f74b958b1a1f5a40ec42b10392e4e2d487d696f710a440c4b37873e07740a0445f96c2117c48b838517292cbe31286d2964b13843914b178c1617aa557c74f0e49117e0708b1706ce2d841b7891b08be249c557892f0bf22e8258bcb3712362c44489839916c2117c4938aaf125e17e40708ba0955f2c444898aaf0c1624aa582c66116392abe0708b2516c224dc22f89270bfe2dec07085eb09822c141b78aae960b2d8422f89270bfe2dec2608b6108be) (ReplayFast.packedGroup 6 0x1c1e18e87068ecf0d4c3ef85da8e0f169c504846f1a2e275c074886708e611e41e681b706420db43838a630bfa0cec1a98ced03fe338a383c5a71412275c239836d08f206dc1e680e90ece1c1c6398043024d345e43387e91a2b1d9c31487f69a1f20246874d1389821772688c0c502ee0372687c5dd09821c9a686c1f90439342e026813890cf0c744334d0789ba1c8a674c1fb07852cde2ee84c10e452b1e1b6835290cf169c504846f10ce1d7c1908b37079a1f8c5634c73864233bc1454b378b4e282443383210ebe31cc23785cd135224ac4d5892d08e206dc3f18a63166e0dbc676828b051207fc10b822106760cfc1a9816f01d203ac4eb80d103ae21b403989010a9e21541f3805e8e571cac52f48678b4e2824237876510ce0f34190882d158f298c1b7833b19d207fc110828b06a6013407489d690cf31cc2d38a0908de173427a89a912da11c40db8d07166e209c532883114b630143328b59196e2d2417986b10d5a021c3258867158e1682683c765135624b44178d0b19ed33b6021804d13ae03a41bd812698e7341c234896f08de17342d38c7319da0442683c96f0b4e11bc2e687651a0d1c1e496870713ae342e026828b051207dc10e82d705960f0a684c36f06a5341e66881a308d631cc0884af195e21762682cc0514b5334e1a980e119a511be52b846f1a07297c3ab8b5c99fb1ca4571c22106a512c65f88a6088df295c2d38a0915c633f43af87e314c60c841b7846f09620c7423944b1935624b4258446f863a1d7c2d38a0906421f8c531836f08de26ac496883119ee12c61e683ed07d60cec03981ff09621ff43c4870c88df1854026813f0282032c237833f03fe0a2a67ec9ab125a33f418e876508e634061e683ed07d601cc2d687fd0f121f6267fcce1078933f641687e899f71ea44054cd38bde25bc4d58cd301361a2452c4cf9854e0f0a67bc3c519c211c263ac4db0bd52b8e2d38a0914ae038463a875f06421f8c5318ae306de0d4c110831d08e60a0c67ac3cd19df07fc19d4ae38ebe169c504832101c22b8c4eb836d06a60884674896f19dd2b8e3af8615009a1f8c531836f06420d4c1108289050e11bc0ff8ae3028533ce413881699df31cc0848ced83520f12674c3cd08d233b263ac9ab18ea33a418e876519de11cc0d183cd07da1ff40f087890b621f62678c1f7043931d62d3896f19d231d4677c765063a3342676c33b03fe0a0a63ac1a308d631d2675c6610bcd33a652e86d714ae25bc4968615009a03e418e876505160a240ff81f7003a136c2968ce7892e1be2672c687103d338e110828099c306840ba81e099bb07540ae81b4966f298c52b85f1154217f44eb804d166d2aee55d871699b3166c29445a799ba0e4c5b385a714c626ac4b7835d047624b44168cd90fc61d8c18e87f708e604c40bf83eb03c2087431180510515337e1e687fc99bb0e4c5b381a319b30e4c2d38a63105a2d1266bc7e314b9334e3428a588e0f17c42fb85fb14b62914417862f8ece1fda2d3c39306ba08ec11f8b6712de26ac49687eb0c5e17c43838a57154217e42fe8a4513ae03dc0268cad03ba00740a1809b09b2169c297827708e20fb406e47078be225bc4d5892d01fe041c08289d70136007430184e514b619ec2f3462f8c5e295c1c9835d0486297c66c8a450e6e0e4c1ae82210486297c5b3810712de26ac11f809b19a62994496823b020a007427287eb19ae1c6436b86df14ba29842a2877f0e0e125266bc96f125a0e4c1ae823b16ce041400e89ab047e041c04d824314be1ea4530854519ae1dfa66cc62f14ae25bc4d5839306ba08fc5b38107013624b411d8105003a13941218a5f19b21cc452e84a9092a150c52c4cd987260d741218a5f125a25bc11d862f14ae26ac11f8b67020e026c082801d09ca33743f5822119a6299466c871899bb1b5c36f8a5d14c212a466dc545092933664b789ab07260d7411f8b67020e026c1218a5f0f52298418e87650b521f4c66bc7990fd1334e347881e95e3198440f462f8c5e29941c9835d047e2d9c57881b1103d2bc64b789ab0136207c3458a588c5f0e4c1ae824314be2bc439b862f14892bc61c9835d0486297c1108b6701c218bc52284cb0e362aee3ed85da8c5f24b44d5896f07262d9c1ae8abb0486297c3d48a61063a17343f580e10eca2bc44eb8cd514b618bc1c38cd299ab20c42d887d699a719942ee84c119a206dc09386b10086166c2974cd1935624b423883cd07da0fac3fe80730f1216b43e94af18eca0e4c5b3835d047e08ec18e80f7009a32b400e828b0136136456b85a90a560a7c254821c95770e4c1ae824314be08ec11f8b6715761cbc3988737063a2974522880b135624b43328cd114b6076c41885b10f461f6255dc35d044225bc4d5892d1016198452c87190e3a1b5c36f84cb14ba29845228abb0136057408083cb15e2191a55dc5470c8e057c00e84a9157533464d5892d0cc2199452d8a59106211d41f683eb00e616bc32986d095af0f2c1e1817915ad333e40f868714b11e8e3d287a2999b0e041b78a33083a2822665c087192e2282460c9031181332637b86fd0db6127a663c24306b933161218bb099870ca420683b6998310045024cbf84920d9265ec4cb0bb932ee07485dc997319343ff816b0d5932de20a8cb58cde203a659c0e90bf6))) (q (ReplayFast.packedGroup 6 0x138426e8d0484fb06b41e241c98e2a0c742378a6303922914631839f13ae169c50483671a7634dc4d5892d101619844288a5b04fa0f341f6846307d61ffc0398649117316bc368427d8b4e28240e48a4508de298c69d8c6306ce0e7c4eb831d0e2a214452d880b1a6e25bc4d5892d08ee076c0ea8ad104fa297c3c487fb135624b46a388b914c1347e06681229173192433086df0ee614cc68f427d8faa1f442d785ab04fa01cc04d829705b91c5618e846f14c607245228c63073e275c2d38a0906ce34ec69b89ab125a22e41e683ed07d61ff403987890e2a1f542d78a5a91730c7469d8d3708de298c0e48a450b4e28244b789ab125a11dc0db88b914b6076c0ea8ad114be1ea46a38a6095a31d443eb8cfd0fa216ac039809b059e2b426a3cd290faa0f0c2d7829f00e534a63cd879d00e5318e69b89ab125a34a452d831d08e60f341f683eb00e616bc63187fc9a8b05c43ff4d2988de298c69d8d370b4e28240e48a45135224ac4b689ab125a17fc18e847308f20f341f683eb036e01cc190836f11720cec3fe854f058a34bc69a880d16b234a264bcc97010d350e16782aa9a7734ec5324d4194c2297c61dc4cb187534ee40b8d378b4e28242378a630392291418e88271062299452d8d3b06ce0e7c4eb885190a21c562ff8d35064234bc12b89a9125625b438a880d1016104c334808710be2414429888b1a6e34fc3ff83e700be156c2af86b30a16046408f8353067e07a41074715864217fc69788b90e2a19a42bf85870d5614243fc811f06791c561908d310f1234d44d4892b12da021c42f8865120a23b442988fd1a6e34fc52e87ff0eba0f9c3e9805f0b36157c3c786ab0a021ee44048715069d214669789a9125625b46998851120621746a0880d1016104c33480869a8324ac4d485ff1a662144481885d0ff60c84697896d117234c435480870f66161c52f85090ea20464571cae30e4934ee2d38a0908de298c4138a651062296c0e48a450bfe34bc18e89a9125625b469d880d1016104c334808710be2414429832106de34d46998d3f0ffe0f9c02f83cd0ab611c40db86b29a7f192c3fc805f1a7b0b1419d4d3b8b4e28242378a63104e29944188a5b039229142ff8d2f063a11144d4892b12da0c841b78d311a6a22e40db8471079a1ff43ff833d0676192c35482c500be214442b890311f621744438087038e161c08f8508917317fc69a832106de34c46978257135224ac4b68b59010e217c42e89051206214c45c88491a661e2469b8a5d0eba1f4c2cd86b10d66202432587f91a720d4419e8117008d34e6284850b08fe128269bc7930f2a017a69ac64d07d21ffa699c7fd0ff60fa41f3864b00bd34c617982f1069d34be20a8d2d8cd6203a695c0cf07d20cf2694c41315a9349e190836f1a4b0fa469087fe9a4733bc3864d2182e20cf2682cd050135210642080869a3f18fc52c4d1d820606d2682cd050789216602f88ed10b134160ac801c9a031b243ec4cfd8fa215bc3eb4ccf834e11e2563c32101d22b1a395c22101c20d4a237c3a1135624b44168763063a1f4423987d707da0fac2b78072839311bc1d08a63073e275c2d38a0906421cac12b844509ea0d9c40b8a65199e03a42fe835106a608844b6892b1352104c20a81c919fa202a0e4c6650cda021c431885d11f6240c44388490096049409380cf039133f62fe8c7314be1d5c6874ccf88de0e7c3958ccf14be1d5c18e8d0110c333544304ccf94ae333c237839f0e560c743b28cfc9a07122438b4cfd9a0221843068cfc90c326ac4304d01935624b46804cfd8b6233f43ec4cff83b611da67ec78919be26ac496847719fa076c38b87a30dae297267ec4c114b2334e33985e6999f169c504872b102e29941908d0318e713d44d4892b0f52298418e876519aa1f4452d87890f32297436b8d1d0fc120e641c800890c333fc23b472b8b4e282423783210742298c1cf89d706ce218452e875f0e5611bc1d08a63073e275c2d38a0908da11941b3886114ba1d7c52b8c73064213d412b89a9125625b46698a5f199e29944188a5b0c06202c406866b0cd2104c0438cfd10ba0d344818849009604940668aeb0dc21c5c24487e099fb0d4c5bac71d01c213045ba880a99a71d7c2718729044209046694c73999e299463988c592de26ac49687a914c21e643c0829f0fa60a942d685a900e62b9c04d486188de0d9c1d08a630b4e2824190839f13ae1d94430872b8bfa03a41a983510e56209c53288311a0920ee02f883b11451cae11080e9104e299440485dd09821c5439548618eca11bc1b385a714121194236832109ea26a44b68a57104e20c45328a5b1a3e20344058413082a1984334808710c224044628d2114be138c2f780e119f9348636b87170fc212242694d1f98e613d44b789a9125625b44d5892d0dae1ecc3da87a90fc2298468e87890f261e543e985ad0b520f0c152829f013601cc0c5816515a934763fe87fb0dea0fa41f38cf58c96120c676c05f093e215445dc901117531ce5ae8a5e90cf0b94171834e8e0f0a941e1446f863a169c504870719ea275c1b6846f0ebe219c2398479079a06dc6398ced0fc6298a676c5fd19d9346e1e683c299eb219c02685a714121c1c190875f0fc6298c1b7831d19e934661e68d1781960cf267ac47319ea0a2a671c9051171) (q (ReplayFast.packedGroup 6 0x2404436484d9202213246cc90511e1235e48288e091972414465489b920a226a445c905111521ae482886a90cb240c43248ab920622aa44cc90311312246481889090e3240c43845b991b616e2432c8d70b71218e46e85b890b723642dc408790ca021a42bc863010d017e42d805e90ab215402f484590ae017a004c8450011210e4218008907f20fc004483d907a002265ec5f919792bb601a8aec95d700dc5754cb1808232c263dc01518f532be36b8cae97d70dfc5f5471f8dbe1c7a686c3a51a2932b61ca8cac98671cd4619481d904e2072078c03501e10c2e051830a8613028c18441c78142071a068c02301a1083e012820e81e700d407940ef806a03ba119c037046508c601b8230846b00dc11a4237806e08da269c03909a5135e01c84d689ab00e426a449f804e127a250c027094101260108048808f008402345a3814a168a2d0c0a50b41012e010804a8947009c2514cf185963432653c0ad194d2de60208b78975b00bc5d64ba3805e2e8a279c04109e513b602084ec89e3010427844ef808213ba25dc02f0975014e01d80528b6702b42d940db8056036a06ec02b01b90c7e055831e83bf02a40ef41e581520792027c03b009d014601d805083c302a40f04109807a0422085c03d0215043e01e810e821b00f40864253807e094a126c03f0499044601e8110896f00bc25b40df8056037a10fc02d043d078e05481e284a300fc1284255807e0952127c03f049d12f601784bc897300bc25c44bf805e12fa10ec02d0439086e016821a843300b410c4ce181523382666c02b1a21324e2b28c9287e700bc1f94c738c1e179a631c1c506fe1132568c1870cbe217e03883f690bb01340a041c9839225bc4d5841f0842026c568885d063a1d4463187d68c631b4436581dd0c61217652f8ad103921074504842314ca25bc4d5841f0842026c2bc83f9125a217c52d85ab19e2298c6668d23073e275c4068321063a297c4d4892b12da217463987d70faa29143ae878914ba1b5c37a880f069e0d4424c819d01c62baa691c96f1356072420f8421013616ac18e842314ca0fe46918d331019333666681c89a6726ac49687a90faa34a45304d2387da076c23d4cf1863a0e843f187630fee1f44313862300a20a2c14482d919e1217e0e4842314ca0fe442f880c9a3b075c23d485f94be07242118a6512de26ac20f842101361ea453083f91692217c52b4d0f8b221f5a568c1c9084629944188a5b15a21d444d5896f0842107c04d83f9175e2bca682cb8d0e4933de2a3863e99a3151c3bf4af39692295a568c1c914be108c532896f1356107c210809b07f220c452d880d16921ea452b8a6110bf29642a38b3f07821e1a3a2c5470b31169e1b68adc896301340a1446f89622972235c217051507263a281c90e5e26ac496846b08de291442f8a5f102e29945688a630e7a297418e87d10fae1e8c1f6847703b6169c5d78ca695a31cbc4d583a10fee1c8c18e87d10fae11e4364858f194d217e0e4872f135624b439b873314c6297418e87d107421e8c1f6847288df0c7423783eb135624b41f6807308d607243978cfc8b4f296c6028a5688df0c74235874503921cbc4b789ab125a11cc1d08a6308de11dc3978a5f0e621f4452e879914c21b7c682446b863a1d140e4872f12de26ac496882d14c6169c522873714be209c4188a6514b6202c602866114ae29645d787250e46217c120823d09d211ac04d801d02ba347242fc96f1356301452b8a59175e1c94120809b10a705741e245a783921cbc2d3846508d633422d3c5a7039224b44b7872f135611be392824108dd169e4138a650b4e28244168a630e8a25bc4d4892b12da26ac496883114b62b441b383211a6a20344058d2f082619a40438a5910be24144298d331a7e1e243ff83e700be1e3c53083c30efe2bcc1e24ad18392297c3988a5d08e21d14397896f135624b467b8a610dbe34143e985ad15a134164d5892d0f121e8c0ba83c7051a1dd2568c4710fa6341410b8ad100e53416145851d0e1933de3cc83c30efe1f4c152829f0b1a16b404d81cd00e51d1618e874490c305d423a474583921d14397886107da26ac49683eb19fa01ca430c74503921cbc4d5892d08e611dc1d08a6310c2291439b873d14be297467e87d10fae1e8c0ed85b318c7163c391486183921cbc3a28473073e2182477c2211a1d21763978a5f0f521cc43e88a610f3229723a2c1c90e5e169c50489ab125a0c744168a630e8a0f341f6846508d60fac1b7807306423344522873d14ba1e8c3e9856b1a451d164138a65105a298c2d38a091062296c18e81c90e5e26a4495896d13561d1427a873d14ba21741b383211a5e34c442888ef14c1214669a87af010e217c482885310a234ca477c7990efe1f4c2c685630b6521760e4882d14c61d144188a5b0bfe1cdc4138a650b4e282418e89a9125625b423881b706420dbc69a8d2f16b234c4043885f10ca2414476885311fa34cc3dc88518f221e3c02f4745948a20c452d882714ca07242d38a0910a229843d487b10f5e095c4d4892b12da34bc043885f10ba2414481885311de34cc3c58744918b0a5c180485183921cbc4b789ab125a21444628a5e95a3075c67b48c587860a942374851904e29944168a63063a07243978731118a297238ac4a9092911be392872319d2) (ReplayFast.packedGroup 6 0xc8c5898e271c771f944b64e3989661c32718c0ff027d000e0018d4f87ae26a46f287e71371000e1918b131a9e2f3c32583d70ffa34d420784110646389c01a80030066262430183d31c56049c42c83b90d4a227c405876f052538b63ca8e2c9c4f2f3c3258d35081e104419183d719160f4c715820115a621641dc8ab3113e19a414988511015353e1eb8d4f1c4e275c6f287e713bd353e19186651c622c4c6a74e31807200d44c485f50bb9353e2e68bcf0c9634d47188aa10bea1f9c6a74e3799160f4c71ac201159538c63328401081e10447184e338b6e02e42ec4e2787ae389c52b8de50fce29aa713c401081a0fe47198e2712ca37144ae4e339246371448d4e27979e192c1eb87fd1a6a103c20883231c4e1a8440588511c660ee415d885911e625fc3cb4e3388220f5c715c32307a60cf442280b310fe0522713c40d07ae38ac208840f080234d45e7864b1c4e38c671183d315a538be5318e2d8fce2a3a715ca091bca1f9c5084e29800a001c2dc4e239106388c5594e27881e104433086691b9e2acc5318ddd15a538963348e2396ae071c3584e2183221ab270fc80d06460f5c17683b49c3b185c6e64e1b8c521d4c3fb4e198fc62a0270bc7610fed2d1e3368b469c2b19b45b84e138f262b2a708cdc313e537d63348df49c1f1d3c5ae4e0d8dba1b6c41c4e0b817203ca704c6a90a15381e0fd82a89c0b0e8c30b87f7195a03fc2f485eb06be0d843428721084a004c1274e03879e318a700ca4307f628625b7c0ff0c2a2dba6ffc24909d637b26fec09f014609aa6fdc1450c8537e617382f104c537de1768ad4890b12143f04da586a234c46d280f09beb2d5c355489d829222741494df3853a1e026f8c3cf1bdf06f42264ded802a004401f45558eea15543bd4deb816605226f4c22104c5379e022850a9bb3082c36b8c330f6a37626f2c20b1915378e10586fc9bc316546494ddf8dc21b8c55a4ddd870a0f4e19183d29bb710044074dd98df22acc2af8ad289af11fc26b4dd7937a260456a4dd5861609aa6e9c7431499374602281c5024d373e3058dcd81fe17a26e5c1c70d65372611482251569371e2cf86aa9b8b0e546e1c0ff06bd0f4e1e98dc1840e0cea6dfc26b04d207a411b4dbd8be629126ddc14901a221b443e4db9881a0d426dbc58f0b6536d6208840f15a936ce068883f10dd36c63c48c329b5f1cbc37b4dad81c20d7a6d5c86d10a936a605280a10d61327e4d98c9e9b4f0c8c3f04da590ea31726d1c1c7108a221a004c4d50012231a6d0c381070a27b26cfc38506de27a24bbc3cf12ed367653f8a751b3719945334d9985321e0a6cbc5910b2e14ba6cac3fb07a2112a6c9c2a715ad36465158a3f07f60eda6c7c8fb17e2241a6c6ca150f1628426c5c9f70bfe27ba6c4c38f008a09aa6c3ca910e7e28026c2c2470e59360e5478bf115313606694877e9aff02642ca878712de0aa26bec74f0e4535ee020803d0bd535e60d8810e9aef27446af89ce9aeb165c2794bfd8dbe2ff26b2ccc11ac935ce200840d140933064078d5f198135b66b68d7195361e2c5484d6f835a05826b6ca9b1ac22a426b5c08d01121a6a6b4cc991acf1e2c37a4d6594362c745014d63920e23ec6b0c6d90de9357e206880e8d2f025434d46938d2e025c3494d5d8126023c34d4d5b8f7a1dfa6acc1b10215355e6ab8d590bfe18144ee4d599496180c4ea4d57950e27943008a529aab12bc2944d23894e14a2688cd231a21354e0d881109aa3029c0294389871227a41b989cc87130e241b889ce9a9f25fc5474d4d9502180c4ef4d4b802e0bec1548063002135264bf8a109a8f276c0748a0c9a47348c53485fd13b934fe69b8a2292f7200c32b897a9a7704141af4d3787ae1ff2699c2c90f01348e2fa860313b134564a985f5003934465438a710bee2792678c02b005e172a4c7c041007e1cb24c5c22b0fc21c6c4c3c5d306a5260e0fd835c843307e410c497f84162bfa4bdc6370cb225bc039497786460df461449738a9212524b7c77f059e1e1a4b5c1c50712114210cc2cb0431259e19483fb06e22b6a4b1c20915f90076498801c92bf24b44b1495b924a257a4abc91d12b5254e49c895692a325244a94935929a2542483c945120d241649489049207245448149019282240247dc93d11f523c648c88f091db248447648eb926a23aa04dc9110135238648888e091bb243c46e403b805200ea018c909006122d600f88b4921700b467840538052014a027c029009d014601480508093027c0244047813e011a025c09f009501260198048808f00cc023404b8066012a04dc90b0135005600a809a8027004c04d40118022026a00ec9730039258e4b7801c92bf259c00e495b92be00724abc97b0039254e4c5801c92a3263c00e4907930e0072482c96b0039240e4ab801c9203260c00e48fb92fe0072478c95b003923b64b1801c91d725dc00e48e192a6007246ec95100390246048801c811f023c00e40418082007201fc03f003900ee01d801c806300c400e48b5920e0072049c093003900f601e801c80bf22d402f4009916a0022043c8ed010d210e476884291a723b4469488991da222246dc8ed11d5215e47d8856908b23ec422483f91f620fa45ec8fb1179213e47d884e90b7240442d483d920220f2446c901111921d6480887490db)))) (q (q (ReplayFast.packedGroup 6 0x7741ca847905a60fd40c381830daa050c2d880529db316bc36a4eb79476284475b89de9daf0c6c23b4ed58c0a379a769c31b0fa93b4611b830b04c53b3e0f582b7052507b60f6820e85db0bb45594ecd8d3e3952765c3b50ede2032764c61d14c53b1e32885ca9d8b1f9c5314ec38c922f3a760c1dd0d9d3afe33f867b1bd93af6019803712fa3aee10582669bfb37f410589b89d73275c75bc1dd072a11d275ace0d0fc1200e75a80a9015a200c36a4eb5815202b43694eb3807200d42ed4eb180923abe13582e384ce0b8c1854ead80be2352755c6111b993aa62fc8e489d4f0e141be8a409d4b17cc2658ea38e2e1f6c2eb44d78c02135a750c64d07b61ffa74fc8bb10a93a7665c8dc717a93a6e1ec87fc9d2f1e443fe4e6b8c2a3732730c6e3044a1c6272cc4911caf159425c4195832a000c5008e57153a39ac1be882d1485395e1c28e609c7b132c2804e2d909a215270fc4c31c5538660e181710d59382e7298db29a9f02c40784003832a000c6a789f7105a28e44bb8e1883e707cc7054d4f9c3e353c4f84e1f800606546a78e2d1c3e203c33286611c7a0dac72b4e1f901e0e0c4d48d35125625b470f4e2d880220b45194e2b8b6a175a713c023004a0d02711cdcf135938161eb8bcf1a6a1ff4325879517a937de09f814102fa078a6a7c7e500051a8674b863e8007000c53180030d4229f268fc86d01a11a865e7800313fe065441986a106d62a1c1c18e05101e285c4f2836707ae192c3268e5914e2347c2f98a530fce2a3c4e28989138e25244a387fd1b061e243ca8ad31cf615e45b88a950e9e1c943c081fb049632b46f64d1f800627fc350836b07062a1c7028e2d101d1a865318a870d4227fa001c00313ee0e146fb400380060e144f88003032a20cc22283851c4e0e1c1b78d9f06ce203c207841107f227346e189f30bea388a001c00312b2245c4ca8d1f101e2d343358d351a9d000e35080031c551a8600186a09d332a6436c8a8e9d2f06b43224e95838e215c4434e938d6215643564e918e86011473b4e8f84961cb2746c177018a036a745c6090bd1135e022850909ae142a744c22b16a13a1e068833e87ab0c8c1ea8d209d0b15845694e8384020cfa5f0c32307aa2f8273fce7f07693a0642480470a1139fe14687809cfb0f643fe82bb076939ee208840f156539e62ce84c70a1139de5ab85870a11258e3ca89629b730ca46dc4e7581ae0622739c55b15a939c62b185b29cdf0f440e2844c9b9737d464b8da31102156c6e54e698bea29ca0cac19513ea065452c87e51cd20e140ca8a7c9cd306544fa819514b20f5c6f28af38fce29da0cacaf31402299473783851cd102e60ca80b9029139be5798e6a9cdb1f945324e6b9cc22802734c7e51539399e0cd8191024d140e2ce84c70a0539960cf86631565398e36b87350df1398653283d71bca1f9c5484af395e639844fb43d3979e1ff42b083d31caa059c1db4e6194b637dc1c287e5150d397e19183d7179e1ff42b083d31cbb34ac72ac64f108a238a6fbca5b07ae37943f38a809b7b158432788e507a6017a579cdbd15e627c46fb8e55101d396e00988f09cab3954713cd9f070e389c4e64df7901e19a43358d3512b2245c4ca8d4f87ae2f3c3fe864b0646322c1da880d058a37da579caf31a9e0dac1c283831c22203a72cc9c71b9e370c3448685084a326a721c01312a138463f28e05942e390c4f24d4f95e61f94350c6a11a9e38444a38b4f974e246a350cd4f101e2f3c33086650d421a947088b4f125e373c4894af3935638ac72b836b06fa0e0c5048a3313ae38145794e5792da26a4495880f1a6a387e334866b179e192c1e98ad31c3e2aca6d5cdab01a138ae4d4892b14c60e14708c32307ae2f3c69a83b7101e192c3358e2a9b7b36f44f88e111cab1f944ff4dc78c96371a708c40d13d20fe468f8367070e2734708840d0802103c2088e2393e20f5c5e787fd0c9634d44f489cd1c4e256448b89951c462b4c3ca8e4b8fce27e2724c5dd0bae02f40774e278cc219946e789f29a3f10344f48959122e2654200840f08220fe419183d71c4e180c5e78d350ffa322c19e864b058a033468f884517aa2164405887f113223cc42881490f2e0ee410282929c4f27b44ac8917132a27341ca8e271c2317d47084e2787ae2f3c69a87fd1916192c1628da29b7b39243f28e2707060d9c200840d1356282451989d71c0a295c72585f11c2e36f2729c0b10b6e17626d1cad31b462aca725c665080226a44958e3b081e10441eb8bcf1a6a1ff43258e4b15a6388a725c79519ad39267138383070a0d9c7258e489ca300140684e4f86361f62726c7a91529392e531840d142e27947218401148227144c48947081e10441fc83d707622f3c69a87fd0c961e246e18a710be6294c3f38a8f1b061e545698ab316e22a543a787d10e4a1e0417b831b04920aa2724ce271c5b0e141c18e2d14c5391e4418ab3038e39162ce86b09c5b103450b89e51c8627144c489470802103c20883d71972388c5e787fd0c9638b45694e438cc219946e78a709c4f000c7138e418fca26a271fc7e519ad368e3348df516ae192c6d186b09c171dc41494b118046008458881249a3f103c2068411064619a433286a510ae2acc5a7887f10ee2b4c15d83b90292382c68f4e3d9412275c70e8a569c4f) (q (ReplayFast.packedGroup 6 0x34405883511d9223ac1fc8dcb0efe0f142f8863b0b95218e48a802f0056003c006800b12be187476388ea8a0b24541b7820b06421cfc19d83e9079a0cfc7788445121e24240158029001e003400f800b1eea1fe47968de30db21b7436d895f0aba241c5678ad301620d4476483f91b462acc1e183c5127215e415281dd0c3a026c0d4813a829724741b787eb1ed60ec478e894d088a243c484802f0056003c006801f0016095c28286491eda24a47b989390c9619342ff895f0fce172c49e873d1de234bc5ea88790296218c48a8da30c16104c5a4893090c7243c49c864d003e192c006800b001e257c3f3893d1de2017c42a8bd515a61924017802b0b9624a408986330b9a3dec7be8005000e218a7bec321121e242400f8f7f016e20f424184890a02141c2ce81171ef93dfe3ed88930642243c484833d0ff21bd424c886501c60d4c7648123156608cc3528b709ef70c84484801f0fc23bb436d8acf01c603340604f738a0a3c744a6891d1ee63dec7ae4f678af23d9a7bdcf7b12593df67648ab29ef73db4494873d06de0c84014800f001a002c01686070c3a24c448180e906a60d44110831d050a1d4448086d7099632f440487169ef3105407283509eef12742ac85009ee30e7c77748ef91de0d4a7b6c64906de0c84017802b0052003c006800b005a0c743b28f25050a0e7c110890306a603a400e895f1eb718242e54f47805e00a42d8860d0a6114167b583b11e3a253448e800f001a002c18e8f47127220c428289051e9b1d9466a4f47801e00340058f470bfe180c48289150eca3db27a3c36f0642243c484801f0ffe1fec69a8d2f1bea0f9c3c48f71127a1e4c7a34505801e0034005895f1eb6095c1b78321121e003c006801f00161cf43ff87fb1de20fa43c487930f162f5442a8ad3109a1f543e8859b0ea2240436b87e11eee0cfc10286f31e9a14042828605008d3d364878909003e13242628acf017a0d447648f4c9eef1b5c44c83211212007c05b83390df21264567822d03ea0d3c17582949ee300bc016875d0e193db61cf8f249ed7248478e891d1ed61a7c4a68f6d1ee13dd62f88f73805e00ac007800d001619242e5895e9ee30f5c2068329121e007c3fe8bcf1cfa3b7e1ea8ede9edf1f944af4eef805600a47774f6d805600a41b3836d06de24544a486271ddd3dae78e894d12422474005800f001a103449c83d70652243c00f895f0fca1f9c4a8893d06de2fc4702889906760ed44068d311d9d3c76007800d00163d8c78e8cf28b07160c7b4c4810a693d9e152809a9e3b10ac2168f1d0135115e22b86ce9c43199c7104f6581da17627b1c82710293d86346863e9ebf05743214f5d9eb224f27adc7e712793d663f3892c9eaf108c40c4f55801e003400586490c7e23aa7a9c60b021137c61ff8df09a5b10446964f518c2a17a27a7c66910153d3620a8ab29e97090418883009e9308fc21283629e8f2b4c7a2cab31e87104c698880c9e6b37d4405880f121e242400f880905e632e479a86ac9e83151c04d4f3f854a1e0279ec00b001a003c4754f3b969a210279cc407069d3cde2d081c10d653cd60c88ad49e67003c006800b1e6319444754f2f83ba11e2792c029005a3c92796c73f04161bda795c0e1036e04e2794c1b708993c9e43d80b89e4b0c741454f238db61b745674f21920232144784e31805600a47184f1f828604fc0d181e29e3b1a2c4754f1b8b2a191278cc02b0052074407d81389e2f06ac21e4f15834e078a62fc79507c620123d0c20d18bd00263f085db0bb20c9c192847f0b0a00223cfc7a10f3e01ca789c22b0dc20d4c075883c9e2301bc03687a69e1f1d842984f0d899e134455a4f0b82ae1912784c48f09e53c1e2d886d49e0b17dc3318cba859b0f2c16683f69e070f1416683ca85d30ba40f782909e030f940df84509dff156472a4efd8dee3bee3ee833a9df310cc1e14ef78aa2127a77ac9b7002600444a94ef38c86191c0c3856700e53bc61f387950ff93bb636e83250fc13bae01c8ad31dc93ba63f08351069e1b8407180e515d53b9e0d481089dcb16140cf8ab29d930d4417783529cbf16d426185da9c4f0334193833c9b7b0134296405387ae06540298e271b7a397c7648ee69cbf36f4547838312fd36f672f8dbc9c4f389c7624eb98026005401e4e279dca36f61c28bcf07aa0c8c1eb8e270ffa1a7c75c861d135236f275ccbcf07ae1ff41c283d50646389c34f89911b79014e0ca83b11d720fc441883d7081a0fe44018ee91dd637940298a169dd73ba40ca83b11d720fc4418880307ae10341fc8a1100a73bac0298ee69dd73ba472f81949dd33ba40ca83b11d720fc4418840d07f23bac6a887e71dd93bbe0ee81429ddb0fc450489d7072a077423c814305a6060c1fa4eeb832a0ec41f888310b621f9c50489d7072a077423c86d505a6061c1fa4ee99dca0652773c9e513be37961c28de49dcb0f5c34f83830fce26a44958bcf0ffa2f846de4ee38b6a20e276fc5611ca93ae61eb84011d723a9c5198de50fce28ea75cc3d7080210341fc819510623ae47718e5f87ae0c8c34f838312fe389c4dc8e5e9d7320c420683f90d3e1f9c4958edf1d713b8e75b8de506ce0e1423a81dd13c93ae675c8a089dc318142fd8a709dbf0e0c4d48e5e9dbb029404f850b13493b6e1858dbe80a7) (ReplayFast.packedGroup 6 0x182c49c89291262132c657871704420bc47b8813901c2397c65e85db0cce198c2db8c5d107a0f842244f71828e019c09881e3034a0d8a66cc00f001a002c4af87e512a23dfc007800d0016257c3f2895106ce0e1c48a838512323d6449e8029005a3e7c48087310dae0c7414082210e363364310860b1252132c4984cd99eb224f4007800d0016257c3f289511f3e24043988367070a246436b8029005a0e1c48a831d0502088438d84c11ee224e40a3802f0056050c7188cf1036e24c432484cb0d6633644824f9f86ce003c006800b12be1f944a8838512320e1c48a8f71028e3e346634f718c3a3dc27c6c429028e10744908939032a051c78c8067001e003400583f908521074212894d02c2026c5a4880d003a23ac07f8b3f06c2251412187a912013e0607f86110bd53dfe1c089249efb18947774f298a8e1ff43c4877e9b831a2c40f4ccb8322064c4074c5f872a2e3607f8b6695e303fc3088b54923b10cc40f48bd8f122afa427c39503ba11c23fac22106c915f612783648a07209c250c429102d11260f881e906750fbe2bd85a287bf18f43bf42598c7a1e0a0a3cf9f1262317c49c8259129a051c4928b63123909761908369171909660a38c5f0016003c006825911da09741ef857d122a00ac01483ef02761fd409c43df80d2019c0f181a515e10976005800f001a09644768c5f0afa24540a3806900ce00ac014825d07be0fe41f78f2902750fbe0a38f9f126201a403383f71f010f7e48e8c5f0afa24541908147124a0da4033802b00520d44070884f0275097612e892c87bb0f746e042bd87ba0cec15e844a84bb24740a389251f3e24c462f8939001e003400589510bea0da47c3857d122a0c8448789090c4224a412e840307de0f7c00285b701d60d4c2ec85db0cc6132c7c68c5c87bf17d4487890907be212c7328ab3008e16742638f7d1cf2140c35585d708921cf42ae85b510de22f425043df921e242443584491efa332c1ef444983861124068833c87bf21ac1ef80d11e570f8419e43df80ba0f7c184845087df051c492891d0016003c006825d08063e7c4988c5f127225442fa8f870afa24544878909005600a412b83a907de399455984c71efa3cac2ee43ef828e095c1d4800b001e003412c88ed04ba0fe462f857d122a01a4033802b00520fbc07081391e53078c578c1a11f2d0fbe005800f001a09741fc891d1f3e24c462f893912a217d40a3892506d20c84484801f06a6397c11188390b6e2bc212ec91d18be24e4007800d001625440a3892506d215f448a832100ce00ac014835101c20fbc12e8257075204e4427c1b703c606940d08f7e87df0f7c0e1844c84bb051c49283e11f3e24c448e8321028e24941b48c5f127217d41a880eb069e3e1c2be890f12120cf412e844a84b324747cf893118be24e42be89150642051c4928369121e2424007800d00160fec1e7895f07de17c43108929089a070c0de8c8b067a2d441a8844b0162096412ec25d10ce0344434886f192e213c0238e7887df051c034806707620fbc49283cf123a0fec7cf89310afa3ca448a4f7f828e249448e8369001e0034005844d17ba0f347bf4fa180ce00ac014860b02763c542f44f9f8afa24540a38925005e00ac007800d0016257c3058f9d8b963e6e3248bba9f331d443924da5969a36927cbc3f707893e5615283ca9f2738b40234f918b0a1c5a7c7c2fb0f013e3644a82329f170a943c34ad9854a2b62794c369005600a47c08f2902753e261f0844a98bf317c4964f8786420da420280ed06a138d61038e349f0b209440a425d86060884014802d0e5e097414289189f0719b426385d697bb0da41fd8bdc9f0324742e68321028e24941b4800f001a002c070811103520d440d783fb1eff0f144764f678db620f262fc57d122a003c006800b0c3a3cc4678457d801e00340058f6f12a215f449c8c5f0c92257c79d89310bfa24742be893918be1924005800f001a051c492836906423dbc4a8895f1e7624c407483e11c4e0cec69583511d920d4c20281e90c923cec498890f121200bc015801f0b961f9c30c893d1252083439e8e5f107220f45598855098e3dda79dc02f0056181c2e54e739e76203a62fc92d0afa24e4007800d001624741908147124a0da44878909005e00ac00f88eb0ca2172c1f085f10c32181c3f38929126224f4074880518be0cec7138d2b06a6397c3c981e9159515f6007800d00163dbc4a8891d028e24940e2832106d2243c484806900ce007c1f08d2b07ee0cec631895f17d20fe41fd8403080a23b41e183c50afa192c4758ad302ba1f9c5598f671b1d15f60e28603121e242400f8c17100a1acc2be8e729efb198c7224f6f8fca24b20a3c00d0016003c0a38f6f12913dee30785e89ed70e8c3148e17905a385a7aec24d0e49358e126872c82971e2c6b14147923a3c744a68f6b001e0034005814b11e2051c7ae4f75878a190c1e68f738c921ffa282c7af192d051e105873f06de0c841d88445121e007c778833f06760fa47638ad317aa2154451887911763db428280cd028e3dec3ed86f90906127c6c4886706153db620a8351033a203a763c7931bc6218e2ae87fa8a0b082c282836f1de2007c190833b07d2243c3fd879310aa21b4007800d00161e2c4838789079a0cfc2228909005e00ac431893912be))) (q (q (ReplayFast.packedGroup 6 0x1e541a1833b1a6a187e1938daa8c370ebc0154259801e003400588eb00d600ac496865119e2186c30e83ae80d7003c006800b11d6002c007800d0c3e007466c802b028e0e4c4788f59127a0e5c4a886d71e5a1e24387897f0f1623b4483841d00d63a7c1528b9904b20f2a74fc1470016003c006802b072623c47ac893d19b225fc476841d0c3e0074387824f1d3e041c1b24b99828e10741c983971eb20a9418a83010fa21f541ac8b990ed13a7e0a3800b001e0034015839311e23d6449e839712a21b5c796878b120e1e24668809a80d7051c005800f001a00ac1c988f11eb224f41cb895119b225fc476841d0dae3cb43c589070c3e007478e894d072a240c10584451292398c2af883108ca24e41e183c5054a057404d85790d0a151c0358f550cd63cd230fc61f1e3a2532743c8271031187e7ac893d001e0034005802b028e0e5c4a88445072a240c1c988f104161b5c66c8f2d1c2a187c731855f121e007c035894901ce332c65e85dd0246133c24f80cf1d3d187e007800d001600ac0a3839719b20e4c1ca8903088a19b4337806b9eb224f4007800d0016254436b88f10e62051c1a2890f121201ac4a4861f0e3220341148b3292933d64778893c8c3f243c4848f59127a082c00f8dd909430fa4067834280d7201c007800d001625447ac893d0e6223c44878909003e014c5f08ddd1bb22032015c02b00d62534413802b028e01ac250894c80d701ac015861f0eca3c9248cc8bf093d187e007800d001623c4035802b088a33647ac893d028e187c3b0874f12a2240436b897f1e5a23b43c4841d06ba0884127891905ee24e441885b10fa924467c7824e8c3f01ac015844519b2051c007800d0016187c7b58951122223b420e835d044224647be89388c3f01ac015844519b23d6449e8147001e0034005891111da10745b3835d0442187c4a8873f04162464131893906063d1c418810b03aa11e248ccf59127a1cfc487801f04163b1c7788d3504c62164452830b05ce0b94406461f9c2e187c49649119eb224f466c897e80d724b448c800f001a002c015814700ce24444a4806b07f21074213842902c22534407866111d638c62dd864280d725243038921028e019c1af81070bc20784007800d00162a7c1e687ff0c9223ac0358642953f11d43e5847092930034005800f028e33c43248bcf11da10745b38107001600340078cf10c923d6449e80670ffe1fec1e687890f160f1448381630c761dfa490ce31028d2446015814712422a7c48880e11f1a0d7a488c02b1242051c78c800f001a002c7b78931125224444a6842906ba25244754a9f8c3a3bba4a4c00f001a002c4a889291ec6051c330868b197a026c12589409223397c0898cd91eb224f44878909001e003400f800b11d63bc44888cf10c3a24e43328d350bb23a746e388450fbe16dc567886f040a3a1a488cf59127a192432887fb12721e4c3328f3480d72444033806900d62a7c005800d001e3d6449e83cd077e2fc43fe89070f121e02490c00f001a002c498802b028e240c4a48f71021635641ad81a912423dd447549219242003c006800b11d63b0e76186429ee333647ac893d0056051c487801f16ce0d7c49083f908522f844a68b491de20f5c3ff8f711a6d25260a3800b06ba0d84213810a923324647b78948923300ac7d68f2512313eb64948cd91eb224f439e802b001e0034005820b1f4e3eb424e895f1f621bdc7788fae9f633d6449e820b0f123ec27d9c7a910193ec6005800f001a3d6449e892912be095c39e81471f6224047d9835d044232bc27c82669f67051c20e8425084e10a4490809b032a20c47bf4fb19252051c00787230e4a08841318267060601146588e3112293ebe7ac893d028e243c484800f001a007c00587db0fba1b7436b833b067e25040b7872317aa130456780cd016224542ed801d1c63182c7184fad9eb224f41058de31cc61e244a087230e4a1304110850104c63eae2cd8fa986061f4a7d3c4990db61be27d2c909003e0c9c7d1c325159d3e7e0a38431085e026a7bfc5ab0f9d3ca65ab85a296fb2124023402b925a1f945be869f001e002c00689510056240c7ac893d124a3364487801f07c23ca41fc844d037e2eec55f8ef11ee31e4c72a4f29801e003400589030d3e3d6449e8147121e007c5dd8abf1de21e4c72a8dad17d52df6007800b001a25440158903124a24e40e28f2919b2051c1f08b7d08993ca649c800f001600340158903124a3ca41fc83e118c53ca60a3800b001e0034015802d003a041c4818b4b801a002c007892500d2019c1fb88eb07c224e47ac893d001e00340058bf118c6241c5a588ed07860a9404d85470d0a3d545dd4b4b80ce002c1d88401168205844a68649169500b6006800b001e01a403385cd021635640d781a911d60fdc32183c50c922f3c490402b9eb224f4006800b001e24940a3802b00523dc44a08f7f0c3a182c49c89311f3e04e407d88eb07c22fc4483802d06ba092c794809a805b3d6449e8cd9028e00a4007800d001600b41fc835b08960c0c14088f112ee23b45a4843312993e7e0a380670262078c0d2835e9eff0034005800f00ce00ac0148f7e9ee30034005800f00ce00ac0148f711eff050c09f8cf103463cc40f14f719eb224f436b8731124a33644878909005600a400f861d0c42) (ReplayFast.packedGroup 6 0x31162fa89ab136e3ebc6224c558e1e02b4053808d0e5e1cdc7d089a6985b19944db80890116023464f80a90cc202b463f86cc96331ed458c871c959726ec7d789b70cca26ec7d789b70bea173439886d70e1e02a4053809d121a1fac72b899313563ec456580cb185a03840a0836700523edc26784cb09a231544d3849718e21be4105899707323e3c576899a985b3ebc4db85f50e621b5c05680ab0bba315424b8c2c9597253c05480a7013a243409d85cb01c2125c2ec86f50df216dc2da8cb90f2a1e4c1028aca9f631b5c7d886f9136e1b5c38785cd040a082c4cb8fb70996269c3b28c709f6f253c04e890d0bae177438d8ea30b6e16d417887b3169220f47dac19b18b93ec640380a9014e027448684971af631542ee871b1d4603843d9883302822bb41ca899a9f5f307c4014e578226201c2e6808b0112023434d89ab1cae3a343218c9e9caf26ec39886d7015a02ac2e584970dea1be43c4878b04161f543e989c3132e356c3b28e569f5b19944a7809d121a32e43fd8c051c2a2d243ca87930f6a388456a4fa58df21f7419f4fa18a5e3c242984f9f89e6124c3bf4c1f906217341efc9a3100e02b4054808900c6018404683e1157e2eec5f883f70f1219244e186cd0cc21a7440783df183d3e5e043889704613e3e65784cb0eca269a7c6c31d0fa1261e3ef89869caf2ac472b4f7d940628bc6438a2a9ee30a9c3c24f6f8cca202c2eb858709a93d6621a881e9eab1a240ad86429e8f15d40c380729e8319ec2cc4f3d8b6218643654f3b8ea22eaa5fcc79317f13cd61eb83e7082e22ac5ea4f339b8e1aac356859d02d62b52798c42d10313c9621588169e3b266c0098011002a255a78dc7ff1e331a9422642e7901a2d3466582e715653bce3ff8e7d0ffa0ed41db8b4d089a112c2b08ad305c206345594eef8b6220c436a4ebf804e009437e4eb98e4a1c8c26e8249008123d602f88f50f2d38ae3778efa9bff3c6c32149039326004c00a8011120537b61908369069d364e0c180da9b0329b47448a209af711fc715400980123bca6aec0091d7d34a60048eb88f3f00243cf4cf5801237fa678c0091bd933660048d92812300240484b99801235725a5c0091b0125ee004897a811f0024047403d801200f2049c009012500fe004803e95af00246bd4041801201024c7c009131d1e8e00487a2929b002456b4949801234a2039c00900e525163f087fb1a6a33d24a0c5690a9924f6310813a927315942a5493182f20582496c2cb055124a60be8476924b0dbc61c4921877607bc11949158cde102c408490f801200fc020872f0e621c9c48049099616133c29b848c84cf176c2c285d884b308a46fc8718828f08241018aca81370e4c20e8cc68057002401f803d06420c8c4ab8c8911d900a61028325067d003e1c98362801b03a4091400b8ec61fda004c0090be2003c006800b12be33c47988147001e003400589390fca254468a8603122a248407f83951f4100267ac893d028e003c006800b0056002448a839d073225444788029128a01a636c80678f163cb2014c00b001e00347ac893d028e00ac0048915073223c41058395124a0e744a88bdb11da00a44a0806706ae3e7c396859304b1019e005800f001a3d6449e81470056002448a839911e2082c1ca8925073a25445ed88ed00d2019c79e8abf0f12334479f809b02ba3e5a12cc8bd0efd01ae3ca801f87c61ff2004c9490016003c006895f0226007c004402f8352042a00fc445005225040158147003e00b63a88b64803f1f941d740098016003c0068f59127a051c0148941005633644878909003e256c1cb839312a223c439f820b005a0d0c19d80cf0fba1f7c37b86f90abe2f547d28fa7120a1d3c707872512620884004811704cd00b666c800f001a002c015814712b63d6449e839311e2082c016833f019e0334007800d0016256c66c800f001a002c0158147072e25447ac893d072623c439f820b121e242400f897f11da107401786f70dba1b6c7638aca805f002c007800d1eb224f44bf88ed079a1e243c58907078a0f0c152877f11d605747a0402d879a003c006800b0056051c4ad839712a23d6449e839311e21cfc10580291282243c00f87dd06461bdc37c88ed0abe10743c583e9120e0f141e18bd5054a3e947d389051afa23ac270815d013500a6496800f001a002c4758b991272003c006800b028e00ac12c8399120601ac49283e118c60fe44948b4b126200b4007800b001a00ac0a382590732240c0358925038a3d6449e839b12a200bc0148365044209e465784c10a56166c35886610cca207c4a64b4b924a24e41f08c6307f2051c5a58609020e1a242f4492980d62494006800b001e051c0158259173224e41cc890307c2318c1fc870f12522d2c04b81070d123a7e27785ee925324a40358925001a002c0078147005609645cc89390732240c7ac893d073625441f08c6307f224c401684cb0fea32ba5cccf59127a003c006800b028e00ac12c839b12a21cc41cc890304ae01ac49286d719b20d144878909003e3ccc79d8cf11262186449484cb195e1c5c17883e11c4e11241188893112e20e42da8e5f16162f040ce80868c370884070836484b3003c006800b12be1f94005800f001a096449c88f100d6249466c8f59127a243c00f861b0226082c61983e10f26)) (q (ReplayFast.packedGroup 6 0x2a405385f10bea17fc4d989ab135e269c6138c2313360c84620839f132e082c19f80cb0b96125c7318e0f137d310605580a9014e05040a180e11a2e31041a84c25989a271c6a289a30dce018c397873f132e0e7c6128c0a8b4f0c842d34fc98032036a7ddc74d0e4535166268d449caf03fc72b4f0190661f52779c2c1058e1142741c5610ab61aca72bc0a9014e04ec0a080cb0732306c4cb4e45857e0c226a2c065088a201c4198fc89a4719a47224d098cd6102c4074c918c4226aa63fc72f0e7e3512637c72f189a271c39f8731132e2d944df4c25984a0872624c6d70e31311e124821f03f9310e36b873515dd309605580a7051607dc1444b3d85160a240fb821c9377124c277491583d21bda032c9ab188626ac48a89a70c32311c05480ad0d9a2cf404680891396342434e87e71376198474188311346019426085e509c626fc6578221163a203c58d899a80cb3a0c4d58915134e186462380ad167a02344e58d090fce26ec05380650a52348c29784970a961cbc62487bd184a1bd248ac915133e0c8c62689c71f9a0e0448a899f07a22d0459e89cb08023bcc5b9c16d089920ee41d8308922b24544e58b3d904a3a0a48ac9ab18862dcc62389ab015a02a448a89af0c0e2cf43664bc587c20c8419e49159d063f345b98c4713561a7c4a7809d0116022404683470bf2187435c8993071a202c40689150cda0fe42048fbb192e327c46b88a10c7e2b845e28c6f0ffe1584327805d1e0205c40b68b9d061131be04e890d079a0f941f183c315a61e3c63f89c2978b311c74186b915c218fc40683f90ffa0f3472b8c7f07852dce5b989c31f9a26ac3f38af713752dce7418c6f1f9a22f4741882b138e2dcc41289cb178a26ec4d5876b1f9a111405680ab013a24343e9877f1fa617c430e8607132626bc7e889bf0ea2265c7788e9104163b1c6fc8c1f19213f4e62380ad015202240318061011a01943668d090cc2152c407801907ee0fe40b183c496e702b4055872f0e7a2dca7e8ce831056271c41289cb068e1ae4623808b0112023464f863f15c2152447084cb1d0620ac4e387370bf23f3434f809d121a0a9c3c087891f621e643fd83e507c626ec7bb8e549f9f05c472a4fcd9d0620c44d14e83988e02b405580a90da21984741867713963f244d1880f07f21f5423b8fcb8f12337a7e4c0ad015622f43ea4fc7901e066c2ec4fc587c61ff416084509f870dd41aa4fc184ba1c92617c0ad015630ba75ac37306423ad27dfc3af06bd3ef6073866f0bb13eee4a7809d0812102c5594ef3929e027448683d108023bca7dcc4091f6f1ed44064c7f8a9231fa7d8c7890ff93ebe55f89a29f5b0f443fe4eb5880e2b72756c5490c7d3a0e0458089011a327a72bc9c3101a31841fc899f07860a343bb8d6b8a6618fa684c0ad015234243664d4596ca265a684c673068e26ba63fc2a711c131a60dd86ac98b30b042254c5186ca09e41af4c3782be0f224d9c9b3174217d461b4c458f161bda616c3d706792f4e486809d10aa253c5e982251079307e1f48d4506852f4e4a7809d121a21545ea883d11320c9414a81f4966f19cc64f4b0d9d5a1682565c8d10b41200e0af86448e5702ac0548bcc8ba711e421183f487bf1fac2e6834507be174c22283a88ba717341a283df073e268c1b383e1064202ac05480a7124a0cf40ff80cb050a1cac09d43df8152029c0448c54868f2b2c4df83470bea17e44d589b7134e200c1ef8c1f1375130e05580a704860e6414443df8e922c321a3cbc5068d0d2e1928e82868f2cdc0708acb0152029c4dd8c6d18b2203c1a587df07be0d1c0748b1d1326268c0a0813b073e032c62843df966e0d2c2e985b50b6e1f7c3ed8acb137e0f7c39789bb18da316462289a71356203c40582f30336130c2bf8501092e1d442e58c7f132d130e4a7809d121a2acc62e883910ea081475486f9070e125c01480cb0b950d2e56589bf137631b462c8c45134e2cdc407880b05e6066c4a7809d121a3e0c2eb8ab318ba1304261834b13361cb41218eed132e20f41c2820b01620c9c19f434b929e2434075834b1d690f7e6228acb137e2cdc0708c2d100e173405480a701160224030808d178a26ec6368c5913561c8c26084ed0926175c00c848f0fbe172c64f80cb01b618fc0a08d6b067e0f7c1058bd2985b02a40538c2c98ab050c0a080c302212cde62a80ad01562cdc3248c690ff52cde62a8acb137e316459b4c55978a1cbc56589bf18da31642ee85d909821f6c3ef89ab18aa265c3968221048634244cd4c55959626ec6368c550b9631fe0658c71870a307262ac9bb092e30c2622cacb137e1d3c5658c4518da31644dd89bf0b9a02b405580a700ca14bc29884c1091e125c25e8c550bae17743ed87df01c2203c1fc8c71132632ec4cd83650486265c39f8c690de931c605480a70276050406580d51d720cfc4cd820b080e265c1cf89a298b302b405486610cca1b344db4c55815602a4053808906ce2f2c4c981410286030c08888e104920a241c28996988b2b2c4df8749161a26aa616c36702822f2c4c94acb8b9a31546168c45159631644d38c71135531664a780ad0156027448684cb1782177475187db0b6e16d43d487b3101e1c6c4e1819b0f32372462c87d2959731144dd8acb1f5e19247d689b698e31c3c2e6875b18e1) (ReplayFast.packedGroup 6 0x7c4d3894f013a2434557824918fe090c4708997015e082c60f86f90dfa3bc436e86db1c25029e3f289c7011a02241c38065136e03044e58603003e269c07280ad014e35f426084e3135e0ad44cd8aaf0e42090c29889970b8225fc11a899f0d2a247215ac34717d908d639286e70e1e31b41218eb9132e25fc4cf8ae102be198462780c88413022c044808d094e137424a8549193d007e11a80e50182272c08980ab014e08244e382bf104e268c1c682b5132e1d445b28c6b1336007c17181ff07560a2a171c94f013a243437e86f71f4e1ff424e87dd0dba0f941a98bd501c62b3a15ac235057e03044e58209138e209c4d1838d01ca0ad215fc0c1139608244e3823501ca02b405587d70ea2265c1c782b5808a3aea11ac0c113961cf44e38209904230ba072c22101ca1cbc39240e5846a266c1b68065136e0b8c4d3860104421cb439284c10ea21d344cb89c70446089c02285090a0e16742cf849901ca082409340e5929e027448680e501c62ad2104c065136e180402280c1129e027448681c503760704559808715a620e4459820901c60cb46c4812506a20afc15a80b30772106248ac6dd122908d611a89c704421d343924235846a2f2c4d182210182272c214835d124225fc4cf8be908ca205a5f4c0c113962f4e413872a97970b8c4d38235008a095c06089cb12421fac03289b70c0208840898445038a049c07083af06c108d64cb82210182272c11a89a3083710a45d842358182272c49082e3134e0d1403289b70c020884387894f121a07144d9836501c2048c0938beb019a2f2c17782351126224444a8e0d114222bc5e9819f08360f3c5ed845117d20c225e9c73d00ca26dc04e890d0d623a4c27f8855041a1be25e5c065136e071459dc3e1089926ce03289b707f210cc701899e92430d9c1c7838d132e268c2148cc685c7088455740c18dce02ac0538c4d138e0304397873f0e621cf46378c25132e26fc4d3899b13262f2c19082e306760f344d5834706a20d4c1fc840d0442267c142890b07850d1e07080e9161e26ba171c0c1184a264c637899b189a271c39e89a70e6226fc39f89970e5e02ac05381ff18160a141108bef01d22d744d740c1989a271c6a2809d121a03044c98387068e265c10589210fb61f7c79686f906760cfc163855f0906033c02f8859117e229424f804505c63622490c921137e0d1c4cb820b189a271c03289b7129e02744868d351de23b1c776885513661f741938f2d107a3e9c64a89a69367243404e8c4d138e01944db80c113260e1c7788d35068e265c76388551dda082c4a7833f0fc203347b3492192420d1c4cb8c33041631344e38e630abe1b5c060899300ca26dc301894f013a243469a8ef11dda1f845ea805f064e2b3c46a847f1f4e1c5c3d98dd90b4206ec33586b092430d1c4cb8c33041631344e38e630abe03044c983870dae09640328807032a1f7c241833b067e0b1c06780cd0f162f4a1a3c065136e35144d1894f013a24341a38d2d167624847028ba1192d24866a289a300ca26dc62689c7068e2cec0608993070e2f84696832304ae253c04e89bf1366266c2068ac106a22d446988ab318ba21ec44a80b9124126ce6a289a30156029c4d94b3b80ca26dc05580a70cd22dc46af89bf133626ce3a88bb4868f31344e380c1132601944db86031a8a268c05580a9013a24344cf8d351de20d1c04180850cd22d345ac8df516e2202c1fc864b137e161c42c88b30ea2105c6358cbb0ffa26bc1e68b5d08e21c944d382211cee04645f74347989a271c03289b70182264c30183871de234d412b8d451346253c04e890d16761e4c02f885915a6235444b89b313360e4c20e8347198e0f344df8e2b17422acc0dd866b0d62203c2d08bff9cce13fc27e86f90e3608141184ba18f6a20341778c4893670e1c4a7809d13652cee03289b71a6a0e1c4a7809d121a1ff43fd83cd0c960d1c569899b13670c847bc8f44868f02ac0548393083a11c2060c9ab136631344e38065136e1b9c05580a700c60d1c3058621135e269c3328e1f18822e841b3836f070a266c4cb80c11846079c36e821d17fe0a044df8221180103062db8e531c662f0406089bf01c22cea611c065136e0d1c30589af0cca26cc31089a71c3e253c4868acf00ca26dc04e890d1de23a725d0c065136e26cc1a3860b135e199431089a71c3e31040898ba1184630fc4cd4c4180ca26dc332894f013a24343ef8327064a2d244058b470bb220f41798fb4987f01944db86651a8a268c40386e7015602a46298c41132e0654105899f0676107461f4c53929e018c48681ff043a0cec19f81e702de382a620cc4d138e02ac0538bff05160a044df82211f1d308e5d08c4d138e35144d180ab0152029c1908c2303fe082c4cb828104420d3c1a983f901c211c468c813898470c8405580a9014e249419f83cd019611c46298138974301944db83470c1626bc3328c4d138e26cc31089a71c3e044c6a289a3129e0274486839f072a265c4cd820b0642249419f816f1ca60344434886b159e088c1a78413082a391a1a3c9b3022631344e38065136e35144d1894f0152029c04e890d068e26bc5d08c271846266c1908c41073e265c1058925067e032c0b785cb0276125c07086fd1d920d4477887f9082a372a4d9cc4d138e35144d18065136e))))) (q (q (q (ReplayFast.packedGroup 6 0xedc3248dfa87df141c1f7850aa02329345f88a50a01f0e3c022812498cb0e3c632500d8b1e13b2805cd510c5604fa804cd5102813cd633c8f34a00f0c4c3e95005873e077409e45058f621412801c39516cd400621688169fff1f2c3de82dc9d0b190c31f81570e27150403942e7880e1c4c40642c187c23e242268abf17760b04173816d1d093ff64b789a29ff70e741cd804e9ff319744a442a38546004a7fbc72d0e4a1d242764ff58f921b3a7f9c3ed07d601ca7f8c749129d02a621980a9103e0d941cc8d589fdf10741ae4c59901a2d345db4371858e3162111c3710656088c79c4f479e8e27e439c8a8a9e8f1cc439f89fa803f007c7a34009803e00226aec01f1ab91e7e00f879e99eb007c67a4cd9803e33625a5c01f1695004e00f80128023007c0084015803e00523d1c01f0f45253600f894c9293007c4a4404f803e013a028c01f00a101ce00f80729fdb007c1e183c5053e055c039420d8e62083457e82c706753fae3a78fe989c21c9a7f3c01f0e56004400a80131fcb01043934fe3955e1c8c27088e09fc31b5c39886f498430e646104fdf803e196432b807298b717e462d4fdd86ba04bc1b24c458db231127edc2d704393f661cc8dc29c87007c00a8e429937007c345868d19353f5e507822b1505396e00f80151cb53f563238b210c7e3f4e0bd8c4084fb06cc13e4fd1899216742844fcd803e196c32e80729f6b17cc5e04faf8cae19127c7c01f0026004400a88ec9ecf0bf41544f4984561cec38d400b874220b40054f458b26124c2a54f418caa190a2a2c01b0a8a0aaa79ac01f0a8201cc32a8f0d82a2190a584c75716113bde0828364988306a46204ee789d616ac7a04ee58e8e1c9275dc6d917e21e2c5e487b10dee2fe40b982c3108a2b4c4718ab30cd6193a75cc3f916713a560ab83c89d270a7c3c04e7985f21f4a5cbc0ff172d395e33d8bea96b71d945ad4e47836606ac3214e2b90623e3270bc7891f59384e3b287d88207040c0474e0b835e0322704c09500da0c7c210846115cd381e00f827f009d38162078fb69c0716347384dd781ea023a6e5c397036206cc1af4dc985920c7a6d7c01f0d7a076c4a487d49b1308fc5d84d698e9a34626a4c613125935163248bc89a53092c3924d1983661c94391859711c1345e5ea88990521177e337880f0336177a5b5c4cb0f522daa621c7a9188533c636c8d66992b15242764c9189962daa63fc01f0ec216c43118e170d960e8c1d0804f1e1e14bc2478ba298ef132c3998b6a98df159c2a64c6d944e082c4f54c6b9a9227a2629c6470c7e05ec0b04c4d80da197a620c0c702c130fe3f28a589873007c0088d28985f0fcc323863f02f615c432f4c25847e0d72611c1e303ca05f4026813e9817007c152894c980f0a7c601c18307ed2fbe21c881697d7137c2f34be986422b725e9c52d0a5e15ac25e4bc790462f1a5e5c2f905112f1e33e8814977b01341454b5b809a0a22592c1070bd11cae00f872a93970f844e547a18ed635a23c6c78d0f412ad600f817700e5272e1f48f3480a7095c0294147804a051a4e3c0391e19000e4038002938700dc6e449bf81423a524ddc93f1bad0f761be83dc936f17cc73c49b38e8636224d7c6df180d258e39a8962935700e477249a787263d22240c4811ded07ce15d81f293470bec703492d8b2626ea0fcc1f91259267e0638ee6933714b42c78530932f007c0098011002a24024c9c01f0026004400a895a929f2c94490402f818e00ba490c01f00220054009898e921b035406448e1803e2d6a395c01319e1007e00f8bc68c3f10345a8460187c2174e1b48c388987332c79943df86760d0c072c32701a10306066833e8157324c31f40a988660d7204ec01701b501963348b70803f313400f406390920124134406186de0d4c19e80b101a1007e05580a90182272c03088271346271c1c083e101ca0f7c10589970eca269c37980630f261e5400f8065136e027448687ff1a6a216456988a510960b8c0238e0887bf1e4c3ca801f013a243460f833b0c3e0d0a104c86f01a1039606089cb00c2209c4d189c70702007c4c98065136e17c42fa85ff135e269c3b289970416249472b899a815b0a9c3c040ab98d602a63fe80c11396018441383e11345018e03089c7003e264c06089cb0e5e1cc439e873f137e269c4cb84c30e46209c4cd84e3134626bc64883de80c3271c63b8faf0182272c5de801f132601841cf80ad132d018605580a900c601842e9847a815b31dc06089cb12fe03943fe408d84760d72045c01701b902261fd8c02803f007c4df86d70182272c10480ad1042209c4e387310dee1e243c589c30efe268c1c6808b0112018c030808d07ee0f84492899b15fe26cc4cf881f193e18f41e240ad98ee36bc056459f89a23c12104c9ab0182272c03289b7013a24343f289c7070e082c1068d3504121e4c63b8ad3104e228c4d18347838a0f84171c44d08a20b9418442bf889a114456982e511460c2215ac827046b108c40b42099a6e1ff44cf83cd07c22f4c4d140ad815a02ac3eb40e5933e0f3439540a781d22fb200fc9ab003e269c3f289c7014e270c0728aaf0486265c39f820b0db202b405586f70f121d3c3e940e5803e269c072899b06da0ad2053c7e5138e007c4d380e5070e08240538497046a0ad44cd4235870e) (q (ReplayFast.packedGroup 6 0x115e221843f0c7e151c4708f8f1872408c1b0839308ae000a86fc6610e0a02ac86990db07f24374253880f1269437672c877ea1b7435c38280ab1c8e0fe45628f8f002a004401583d71cfd436600a80110e5e1be43b2820b11e1435e84f80aaa1ab0c8c19e50d387e61dfa055c7010155434659c8934a1832b84860863ea19f00442ca8802a19b3ecc514832307ae3b2c69b4f7d8bde179c30b899e88b328a47be89ea88af116422b4d81941636044f950cb945a0c8c1db4b119622244a864c195145d431651f8fb3147941a604c843c8297198486240ab81561c14822815f218218fc72383f9092e41a43978435158600540a550c5892e419a860cc930922024a85bc19518d905de30390c08157391c85b817701552dae5478a9914a629c45b58a948d730dbc50c4177a18a1ae485b8e4707f210940bb86610cea203c811417782ee1ae486288311e7a396431f40ab8156110a862d0b702ee0fe424b90692189431e342801500222b5a862c7e507f2125c3978d6d218a3264848863f21361d9472c50c5892e1cbc3a88195218728ac831ca2718da418a860c5e90bce42fe61c8105217b139402050ab8a1e42f235cce47216e10fc055d0ab01551ade35b86b90fa902ae04c80aaa17b123c27650b9818e042a85bc705092e1cbc82281ab21721a2c40986772176409485b50bb8a3615ac2d950b9a08a1c1431f8c930aca124404c84b901260ac40aa8073102a42a63e58765104e086c1f882dca0f7086c16e507795222a6c36c907682ef1c140bb907b07e60fe424b872f215141ee1f9907b092e1cbc56190b7802a42d6008814b920e052c47d50af954a285c1b48a40a0d3198483450a9a14618fa0bbc3f3215218fa062c0c502ed42ae33090aaa1530be485084970faa1cbc1fc88132145428628d856b097d30c62b587d48e0b30c4723801321421c1484f90ae8e0b1c1485450b387c228ea858ca9114022a5c6b88c32a15f42846188c930c7e19847238013086a42ae1fc849720d142866188e4700260bf447090a10e0a07f2850d09f012a0bfc17e81fd03fe005c6188c9318a642ac1fc84970e5e198440790a0a15b1ff41eb8a26a157427c61882f9012a006c00b8c93208a18fc0b0881300de12e428d87d4a1530bfc853c2a103f9429621a84370025428e3309066a1432a448318a9aa13f0bf43c0509d94022a741c28a01152e2b6c50c507f993241fa84cc8310fa942468408a9ca0ff1be483f8a90a0f706cc0d58640988f10ec21c80129863125c618907b2122426428f850f0a3612cc66880970132110c21f801707f21cbc6ff816102ee01b40ba82ad0fca311c64c909f0d0a19d484e509f9932005c2f386cd213b35b4840909b04760e4c258810b06c1426e00189eb144e019c5154c478eae311a0bbc17702c1426638090988be72aa45298a710be62a1a84cc0971862006c00b84b900de05846ff4c0194e62a5c6008a54a12341ec61884970d162b1431f8dff0a72051484884b30e9e0fe43978765212f4224513909586462dfa849c78b1bc5424600d8701097141ee380907aa11f298436f8a5e9faf3f5c4fb508d8a3e143c2f3507b9862025c1f98017003612f403781610c8930c63808c310fca41ea845ca9b0f422a42844cc992109421e5468a6b1516293426589aea10b1be43d0820b13f941ee84285951ee21cbc24b907b1d7235b2842cdff077a41ec0ab83c100361cbc31f85390a8e12e43a7876500e60fe424b8d6d210a0c6c16e81ff20fd42166b683f9210742046d0880d20fe41f401287a1138226141608a3ea1032a647d98a94a0ff326440686f920f939367268a98a0fb2a343d48a8aa0f737fc04c801b0e5e10cc5618ac50a7212e43a787651932094c21983c107f2125c0fe81ff20f21be454789f91422367c82f4c318e02006c24b872f07e612ec3a787651ee232641fc86450c7e0f04330868b186207f40ff880f0df22a42618cc9907f2088483b907918622ff45464c3190221ea461889fca0f327ec6188a8aa0ef28046188a90a0eb0c7c7805073953a28045488d711e5941968328a6aa0e32a0c3328a6ca0df29442658a6e9933326454686df151541b65388665150d41ae33083f920d31cbc8334aa395462a3a734ca891cd22a72833c80f1ad941963328a80a0c71b6437c506186420d3a82fc32115b5417634588149dd32afc51944b78ad612da6efcee90fc2104c6ef505b95d60d3a82cc5710929415e03990558a822d2a829c2ff088141460d480c70221413e037807107e941363988c48a09708a43d68718a047004c8114ed990623b62824c42508f1411e18e8751051141166ff8c930c89410e3ea87cf05ea0b243ae831e965f16c4597474b8e461cb43a5824c9f27070c0e28f92a0831d2c392503f8f121e046c6503d81ee0eba77bc24b06ca3bdc2f28d84a07703fc1ca8362a07318245f55037914a0b8a81ac23f06c940ce21c843b00293fa63ab8fe8a05f4084348902ea06313a4020502fa0421a3c0084ef786ca3bdc814803ca05b0e646a8813a8e531d2c394502b820e109c1b2501f89d6109c212901ea05313a43965027883a0f12812c2f90fa9408e00880151269408608285eea03f004c80b501d8fae1f3c16a831ea037223442a50198a921dfa80bc4e909d60044020501582fe077a809c0150022004c00e450b9682) (ReplayFast.packedGroup 6 0x455450451579242263e6c2898e9983287c6608a648187030c01e515587f628ca8a9c2fb0e5945461b78387139d453e5138ac114214536880914ba27a01ca8a4ca291abe284a8a3c21105014516508836f0679450e10881fca28324f409f839f03c544fe14e81fca27b0a643c0512f82b6023a894c0ab103d43fe87f823f06ba0d941cc90b8a0d7286c2038a0287e741ac1f94d6783aa3bba5eec19522690fce8978bdd1ace125c3bf854107e6396487885bf0a361d3c89a9129032944ee2068adaa2730a8c3c0512fa0d644ba89bc29d0f0944be6b3912f21e215943bf512f97ba359c86e851b225e1a841f985c922631a842a080952266190c0d88679019244c483a513382a2056c8988072a25f1dfc3c085470a820fcc15185c907e244b404882f505321f54039883302aa190c35f8188a07b0d941ae903d0079441e31f91070c892f768358bdca25b004472d8f8f1c86442647d8fdd87ae37925eec0ab19e63f740558d67221244b428f850f21d2146c85087650a42125c3bf881f07e61a3431e85c907e20ea45ee8c55031235e482b80c91be644bc4ad4bdd875206dc0f2813f01c244cc5168a1717ba2902899cc9d1b3e44cc89aca2713d631b47318a28a26731ac1a883fb147625fc4f651319be6023a7eec0ab1ace4424896851f0a3642843b28ac50a06207c40b868d1ab61e041f9863d0b920fc47ee90571be60a6448890fc9fbb01b40c489a31fba0792897c8f111f623b41e88de512a144b686e8d66a24708b488ccacf1d3944263a788171cb2356a883c1ad0189359e6b3872f2212441c88c851f0a361d3c891512b930e1c6a892ca8f0f422a62891c49720c635b43309123095e4494894c8311dde076c893ced300e5449624b911ea247125c83186790cea35b464984bd0c8a01bc33091012236447e8338f610f42442a88ccd672212441c83180ab092e12e40379119223d44864ec85f913a9447e330872f223b444c6b6511b862a4262889d11320cd446633a8c930cf244643b48645188240d488051198c8a3104880911784960d92883d1091ace02ac39791070eca42d2883c661092e1cbc72c84b9097635b4037854f1f5e31040d691070ea2445c3429101206a444c40751178be6326476e880f101641f437c86f5004a0b143d08985145629bc5498a851c2a32e46da5115943a17fc5125113a222103488951099ace44248548765220e20c4831851f0a361b2a889d113144d44468888a10a22733c45155111942a36346b05109a212418c31f86432152324c2b2858d07e6147c3b2809701323cf4366817507e201cc0b0801704360ac47ff510f945a2a3c4ff8977148144363038b54a217289c2008a3aa21342a43b28d67220f1cbc85a50a99cb212e42b8863e9ec328ac2008a3e9acf3d8428d90a90eca02ac24b872f1ace209c40f9103220b0c543ea51038d161a34851510180220582850c677104a1b2c831c6511745359e850872f193244042e18497208a05148318d66a203125c87a50ff8e5643f661c8364a15302ac40f868b0d1a125c39790a3015642843978f610eca1fa424b85c3208a051425788170f9643f404880c702aa0d9403982fb215143f61228301051a43ee8448a2721f30c8c87bc3d7077143d653087a114b93d8605590a11932125c3978e59097212ec3b4806f00e215ac2b88faf15863d8431f814502c21a1c00b8011055e0c4c18087d5044208fc41390e79ace327487a83d721ce364450a50f5945a289c50e8a211452132c6574d67a12a289c6b38a2aa143125c397874f0ea2396425c84bb102e207c03780711f5e1f2c413868d0d1605140b0801700220abc180824b2142418e64e9063142a32a46c85063a0c6439e1eb8d3717e23634868c3fb1475430e86887ff179232a2850d095218541fe33a8598a0d715c42e184bc81571c040554c2f85fa0be416e4705886a1a2c00a40ab8e0a170c0554acd86de2842382c0ab0ae212fc3a7870521ce124424790a121ea0fe424b872f20d630bc323865502ba0f041de8073159a43dc0ff907ea1ef3ffc8128599002941ae38290e70922123c85090f5092e2ac483550f5886a10dc00a868b0b31439e05585c321cd43ce486803aa1e31d743b284b8a1db367c406880f169a1fec3ff83e921de3ecc876866b150543be54989fd20be2852876cfb30f1e1ec44dd509d94320c8484e50c78026431a875c687102943a634385e6a1cf02ac3808ba2a1cb0eb423d47058e021c12871cbcf1459437e1bc8ada88af00642a48456a1b7195403950d994c229947d98a5ea1af288407489d09c7b292c71e8a829c8f065450f47058e0a02ac72386370efd391e05585c31c8d0e266d08389148143465138b4114751c1605585c30e0942d60ca8a2b144e31b462250a3802a004c85a470581562e8c85083f307f2125c3978705214602ac723c3f31746006422bc4570c8d1c1600c84570c8e06cc409868b204a005222bc17b03560582055c70121b2437c723845721c6435c86780ab0e0a0fe486d84a721a1436e72c90daa1b3391c22b90e321ae433c0558705092e1a1c3458ab10efe42ac4708e590e5a265c47d86d721b223ea871c0ab08ae43867498e84a1bf115c05583f321b71e141e0864488af1c0422b50d3802243426bfccf70021115e86b87050156434c72390db0b7e115c86f8d7f0021))) (q (ReplayFast.packedGroup 6 0x81437c51b9895a3264330876920e6129c8c65105841627fa256c4ad23a941de3ea82f70e5915ae00a831f23b1146e83b875107e6124432286a10e02055c055851b23ae00548dc80710ad644141fb51b9a0ee0fcc24886a10e5e19140ab877f0e021d44055851b23ae00541df83cd0cc2125c0398ff305a6419e180824b20ce46e46b651d7a3b20b4c8ef451b8036086c8ef91d7061e146c16e51d7a3c2005283bc3f309221dfc3808661092e1cbc83b91d6a3c3476416483c2a3af475c1f984910c8a1a843bf870102ae1da48f0801521760c4c3ea51e1a3aa4764255831900e5477e03991dd89561fa28edc297078547662c887d4a3af0fcc24886a10efe1c0433084970e5e19d400a91d720ef1d948509076a3af0fcc248877f0c8a055c05584970e5e1da4189851b0786467c86090990ad63fca8cfc31321e308fc18050c1a116419c40591bf1e431ea4618ca3f163a285228dc297186201ca287c8211945118e410881687e70fcc3ac8761233d0fce1f9850f23ae118c878856523a5118e8eb80ab07e6143c86091310e02118c3b4851b1e4144c67b8863d23753c8624b91d30aca44c48748f20a263474c31e83cb053e0a9403983ed03063c8489890cea3af143c1f980ab0efe15947f651d38c8a45be1df8784a1d31a340af8ad9219d430628790e107e53c8679088faa15326045418a3d0702102c64b89bb1142147e0e182e28a1f0fcc28f8de10d421984231850f2182079c38080ab092e1cbc854876522de0f0c15080130d0a19d46b685f320ce2dac874919b99323b74843880b0dea1be43d082f30f2a1fe4012898514de29448cd8a84a2df42a4878856b00e21c043b2850f07e6147c6f0864502ae1a8433084632182079c05584970e5e0f341df83f7063a44948948685002608e41805129a11642642f990e98ffa3b74843878b0f2a2614549894314de29445428cbd1c3e2f0474e80bd159d42a628787010a3e118c3978c9920e6198424b90a08a3f118c28783f321821c0464c80ab092e1cbc85491d30eca0a6c1e182d707d641cc850851f04424712850cc99210a46ca841ca9914822bdc5475079a1122a2a28fcc9920e6420c404871920f1143e860870107e602ac8b7815d0a1e1d9472c8ac300260a8411c83130601143e1f990c10e02118c055872f0ed2147c290850f0a3643a489490a122de055c0ae849722060a841e183cd239a078c1fb8071061e12f41808221048a41448e585c902761e841c480a7942229ac05389dea39b209c88250c188c60fcc86086611bc2200c4808907239a0fcc38090c11bc2200c04884970e5e440a8eac661231a29928e9c63f0c8615948e8c15700e5473e50a8407147d473667d8934931f00f401f836706de0d8c4ab446388c61c044c750ab82ba0f2a4c7c74f21b912ee33090231e3a2c744c944638e020fcc3a790a91cb21a8439787510976200c055898f215612e4038821f238e19d404c86610ad6125c6b6907508c6419a771cab30b6e3b8a8dac7b1127625f44288a8088c719d434285970af2198472c86a11006354424b91c91822088467485bf0b9204441e691cb236a04fc231813aa3972a6454689fd142a082c49251b5a36a284484989e8a36b17cc20a8413236a29c44ff89e50642470e1b58be6a36b46d43fe80230f161e4476e897d149a2a0464b8e9ca157125c8e1498f8e9e396440184970e5e2b0c34390ab131e440a8e4c5970e59471e85382470025471614d81fca38723ec4789093120d09c61388300a3831be44928a108c6320c431851bd987646f28dfca3d080e284a8deca4f14622e1c50351bb854e0f2a8dcd1110ffa101c8dbca3b0f1628fa8dad111236e33c44ef8a4d13f246d453551b794a229bc4f189fd236b03a480751b3a0fa202a8d8c7a9180946be0098245214d46b65d08ad49887297c4f88a61188628228d5ca412102101c50b464182ba19e432050a7a14e004a8d4c935214e408a8d3ca4f0bf229b234bc0990d2d4696125835ca347441c8228c93012e03128cfc7e509750fce1f987e5233d468654589fb12ee28f28cfc3f30e021d8425d43f38e020fca8cec9f112ce28228cdce211e6546665258a69150630ec54251978ffe0f5c5dd8a1aa2cb0f5c8b2519581f630e28c9c6730c7d44ee4e1871aa2432a6c54b8a0114aa286453986df1e9123a651589fd227628523e6c7cd08f122c63d486df135e2ff4405803905de16140cf885711d222c433884171706014c4f7412d86ba04b41b24ee1a2423b842fe8a46a32305b4228518d901629843d48a5e9ec3203c8c68f60a31f1cac61c8362a31b1ea48c1518b9a6e28a28c4ca2b17fa28a28c3c0c7007938067008a2ea30b2a6c54b86df1801460e5148401147941b68368a9ca303410c3c0517f8cf244cc321513b86520de489d517d854607f28bdc03d007e003a8bcca250cca28828bbc381148545d616983f4a2e70f5472a51718a8e19d431f516f8c8619143458c92a2db065c0a4516b87720edc1758292a2d305440395167802205548a5516587c2286a8b1cda107ae1ff43ff83b50ac20fec491896513da28c470f8e3690c305e4430427784ee11c28b0c3a902713d262658f489b0328845058a3507f636028afc24506c924a60c18928a29b1e048a6915d80da055404882a8a2b736a44da515988e611dc1cf8ce0a2ab) (q (ReplayFast.packedGroup 6 0x18c63188a60a0871fec3ff82c705560b7c04884950982410c5098a8307d234bc6fa89baa08726bc53046c38e5e1d6c17386c311b7299452f8a5711b61ea453048db980a4662361c2e70eb61d7439786c30c7e24b42f785e70c6a03fc53291ab109e46fc31891ce8d870b9c3ae864923be192441986c307f24704427cda121891b0e56883c5078605ec32f856d208518c68dc8bfc85cf1b0c3ad875d05ce236c31885af0c86055c427807291b70b9c361875b0eba1cbc84e9193125a14cc32185cd088a1a7c1d885ef133e236c53248b191623eca46dc34514c2297c7d987a911621b7c405807511b61dca84ec61103ba2f7246dc6df17fa26bc3bd87910b0a0ba433888db113d0b9e361875b0eba42741734b4386e21ff2173d0d907f22d0c1738a6296871cbc890918504422d0a173c72f05ce2d0c848c221212144765a389ba96870d741b283af026604bc5ee42e79b4243140a591bf10122d0c88e91bd14a2285451f82e71705431686290e51f6626f44c0893f058143964e0898512860b0284ec6c30c8605743ad9193125a2b843ae872f0bde179c30883af02121c0c84e822106ba0f0421790b983fa30e42a1803ca13b2994848ca5f17fa298276bcce90a351b1616b83f68d87194c32a80730eba1b0c362884f9062213c1fc841f08421074848909d1b3e3b4c87785ab1f66265a427c31b10623fcc8cd8477109e075478183c321720a6c165851b06c91b16329865500e61d6c3ae86c50bce24b4812870321cd1b16329865500e60c6c4188ff31dae1b14308841d21c944a64ab890112a223c485ac37920bd1b0e397875d0eb61924361911f236a47841a28a650ff61e3c3ff90b52252202c337892b13e226a48478a5f2096272a8f0d1b50ffe448489490b5237a46fa361c75b0ca6195403986490d8624b43ff91b523c60fe48f051e3a04a471668d87fea04b191c0af829b052e010427285708d87194c32a80730eba01842f385ef0d861b0430891e3035e40942208c39020a0d6c38191c5157200f28f1c3af0c923c0c0af863b133e0d7424a803d17a233a28f0d0b523bf2eec52150b5a252203263dca95135e2a622b8c01502ba191a25fc7930ff512b62f3861118f5018685a80610ae212fc85a84aca3bb0f84520451b8a36093a6b9cd731c0145866a891609daf195436286c31dae01ca5a1c9f314da29bc505822b1685475e009895ea3832eec52051b993e208ac50451b5977628fa8cdc83106363fcc23b847303ba0eb288fcbbb146944765a1871d09962942889c2d3060143d652885ff150930c63c58a3a8297052c61850f1808200f42f650e786363fcc16e44bf8eb21d8425f50d187062bfa85dcff3078d146e17d851aa16b170c03050a18c723c0c7ef43f385360f2a030c3f30922018431f508b8d0a1a2400a50818cea19e400a50779ac2378c4fe506787860bd42394ff5862a11da030c3f309223fd403087610eb2006483384bf00de35bc3224ff580c21d343ac83f309221dfc83386a11fea1d8c24b872f14ca198485050678fca01827fac68b0a1e00527b0c9c11ca93c86790880a80c30fcc24880610c7d33c65168a99151e2904654c78b1f592f9e18e839308e12f767fa86cc8e0329142ff8a5a8ad715843fe40ab945a420402989fe814f28245f389d680c315ac33b868b21760fcc24886a1002a1a1c00d877f00c200643228d6f00da0abc0ba806f220e123c05584970e5e473438080a7094e1d3c87a40a7828a125c39784bf014e1d441898c990602088411f90e6814f1da43968221049641446a885bf014d24c68688a26814f1cbc24b813b0712029c65491ca8ad7125c05583f300c21244350877f0c8a00644988d6f02ea1c045ee806d091e1cbc67887511ada3d84419856b013242ec83b4f618cc219d400a8e8f222533c633084970e5e447c8454bdd8cc23d84678874f0eca2f72678c72f19e21d4485a4f61906219d423b8315002933c63978769063a11c41c9911c90b73d84405430d841627c20a5c80b101e1ea48df406187e6124432281570efe052c34386770d421a2c00a90bb0e02123c05591cd1e2a0184396822105f6092c3f4874f0ea2354424b872f07860f348e583a90b9216fc0a18389014f33c405340618e021fa43808c99239a11f424b872f094e12ac2f9876900e60c3415982971e020c041e68221047e44948e090af004a444476e8321067a2fb405883210ffa1ffc3f0856102e22154436885b01d2018228dc2f705b912b638087e882970fcc248877f0d421914055851b095a052c3a387cb23ba124432283bf079a1a8433084970e5e3fcc419867520ce00520a5c4ad0ea21d3c3a387cb02ae1cbc0a55093942e101c5204b6b94762c74508414b8e1e477400d821b0cc2125c03982b305ba0a5c00a85790d0a19d40a58d6d106617cc2228b6b15322a3c84989fe96d73b7440582f316d633c44a18a51150a43063dc88f71d392dae40582f3127627e45468a4d14d62a048da83851b8e32e474e8191033632dc56988910d62177445184fd1db512b60ab84ad077e1c0439784970f9602ac5b591dd1fe52dae845866110664284860867521e20052256c4ad0f961f2405591b90eca2dac00a8f0123bd44a63d483e114793c0614b827105b92dae64c8661092e1cbc34286751ada2dac0a58f010be6466c894908723ab) (ReplayFast.packedGroup 6 0x2f245f8855d02e60ccc4a28e54a3ff1ea44dc897d13f2202c4d7904b1f6616140cf8053166547ee8fd8a60a3fb20c42d8860d0ce63b4c7fa86ca9bb31ecc6ec406793f6019c54551fb94ba0c3462251f7a3ee27ec54591f9841631128fbcc990f52202c3308d6b13f22bbc508484f8e5e02ac4278da119321da48f991f7138226144a18a8d152628fc4fe91b5210a2e842058ef11d8e0f841058649092e0d0c06581710b962b4c3048ab31c2a29ba8fbd1f30e5e02ac3b491f10f5226bc40584c10cc247d433081351ad641928fac6090bcd35ae5e48d6b15f104d659485b10c32194479e8bdd0f7a06840ba806103be14a409a85caa3e702ac3f451f1947a2bdc54551ef94521ea451551898cf2190a866c5330ee537ee6fd90949f2f10041604f2781ee00f2789c6e10e2d3b7e2f785150bd12dd63398b749d87334489c4e7f82f6191a63dc7891cfd2dd62f885e71b9a17a44968d570c7e191c32a8c4091d30dbc50345a386de2822055c0ab18f5116602289e68267055432140ab826602ac3cc875d08b2168a283c84711aa141a2d1ca2d06460f5c4ff80531cfd116609980ab0f3233443ad875d0e5e11620c9c19d032511662d18611032a1a7c4748b75137a24fc22c89fa96eb0d145ba8959132a27bc4f983d7179e0c8c70a8ec30f020a3456d83b9101239ec0b38f2719793b0e265880d17061c7420784110dc63e5a5bac781051a014c56d4b3183f6244256dc3d706460ed2474c781051a1f9c4f88c9d00a60f5c1da48b18dc63c4a2d1c5a30c220654339877f0a9224b481085ef020e44e401e46118fce287a2d1c6110b4628a2308c1950ce61dfc49685e70bde18444cf8ec28b4732746cf85cd12c226744f58a0304562b6c7b68353082603845ba87b30efe215c2a4892d10ee1f9c2f58b310bde44e433988ed0c6a02bc08980f08327064c09345078a0e14242ab85a281571cbc099875d0eb602ac4e4894b153a28bc8648a010d3e11661c28bcf1a6e377476f40ab88b202aa37fc1452195116622c834511d206545e78d370d3e158437f90cd132a27f43d48c611161433619180531bba0e147d98b1307aa3d82474c91f133a287451489eb145646243d490cd135e202c61d84c10b0a1314330819f1442179c4e185f1064e17bc65580e101fe02dc80789d088b3116447486ff93f61bfc54948e991d21ea48668ac100a627a237fc053219904ce37f8132a3cf3fcc81351e19fe619148dec77d079143161f58ac8a127424c54e50a79fbe190a82fc4cb23721c6a721c437086610d400890c4956f153440147038eb61d74099905f0fce1c0c85383f9086a10cc21b825323be390c8de868b156e07f2853c0610e5e207c345868d23ce478400990a719460a846748827079647b60ab83f6a3c31a2c34384f10d1a47b48f088271946433c00a895ea3c319dc343866107ee055c1e582ab05f647941b280e114ae17cc2ee91e114bd47968f291b914bd47b61e183c50556057c8f5c63d23d3125404851e78d0e1a2c2788f0302be18f424a895f053607f411091e594c2297c8f1c6df0e36478652b84cb1489477e8678ae0a37b42d400a8f1d132e396c61c8907120a010436f8b211e920072862c3f9086a10dc72150b5a18a2b0a721cf1d132e390c85a8e5aa0bf1d7409986490fce46f47fa91e1104e2b448ef83f9086642bc5dd8a3d13da417c50251e19fea328c82e91e115a2108c40f86390d1a0f2c00982aaa3c341748ef90a519460aac1e486391029477e1e28639103d46f662686771f0946ae1e5830102ba004a8cdd09f0366447a8ccc4db09294616321863f02ae14f40394d6b8c9235aa869c15f15c23c0c1e286471fbe3fd40c38e9f8ace197a25dc15d1ee904ce63d8e9f02661d6c3ae8f3f0f020a7c153824f097619e413e83cd1e7e33443ff864923a6415c2a083ed0b6641d225dccd11e7e1e04153829f002a30e4869877f20ae0fe431e83c506ca0fb425d511f8022390a74fc1331e7e334474f911ea243004c00a8011202617e4482511f8fce43b40ae86430c8e1504324815d0ffe0f347f683c907f2108414f880f1776447c7fa8665147143b600990db802a4366008895ea1733fd4742509186ca255a7fac65321b53a7e3f3875b1d3e334479f8e9702ba191c49685e70bde03f431a4e9f99a23a7c84f8e97035e1dfc7a0c92d0bdd3a7e6058e9702ba3d0478190569d2f005461c8e9e826704cc63dc7e714c92a7e20f8ff491b70f9c74b4133826619843f3918c8987203c40582f30c923f7c3ff86ad0566130a361ca9519f62a62099c7e7026518c63da8c9685cf325c450830a82671d6c39782e711b604cc532422584020c9411281f482671b0c173875b0eba1cbc0998a9513fe2a646438a17083a2a6454a8c7b17fa130411085e7207618d2099c6c305ce1d6c3ae80610e5e18c431f892d0266179c2f780ff0c6904ce39782e70eb61d7403086c30c62190c31f892d15c2179c2f7863502621c0c09990b9153e3fcc1df853d007a42440fe50b982ba107c1e08253217143162a18092a087150c00a46318c6210746e286350bce130453089af14bd31360388c4c8c63192438087fb0ffe0b1c87683f9079a0f140bd865f00e2153c1fc86490ffe0f341e18219078a057431d815f0ff60b1c8218ce9214e15e43188a1315060fa469784131375)))) (q (q (ReplayFast.packedGroup 6 0x2a3c3b4820b23e60c1c09a8481145a32140ca4481826a02ac3b4806713fe2a3c10591f3060e423209ac0ab0ed2019c4ff8a8f041647cc52091dd12ee375451681350902148c34b90750d3606cc0d891310af941d641985470b5247643c182c920e9148e29190d315d3336480c89508a4710c4217911f0a8e2ba43c144818c1244d43448685090104d6328813522e219e4240cf3f223d0c1e73080610cc204d40ca906d145a1824183913523323fcc2408cf90a4546668ee8dd4a26b3b7c08392128a47148c4a890f382be434c59f83cb0d120a940084c85901e32140298a2c990b16c490b8ff3190a203a6eaca410ba6285a3a2c05f15a623543a24c138f66134438b4745956616846094481883e108488f43078b52137c3a2412b886210bc88f40e59ee2057c4a8406781561da403391f31cc2120407287890f3a25247ef8abf1a6e28ec8798a2681cb02ac24089f9151625f44dc91f300ce1dac3b4812b150206541c28a271a6a3754405908d16e2203c3da8a3b08162acc55f83e1177621ac46c864b0f2e081c18383dd068625ac0724dd58156120403391f30256065451387691cc248946ea4f9f9fbe3a126eac0ab090227e41c2806723e604ac540897d137224ec51d82c1157e2eec20486a50c963bcc90845238a924662240c0ab0ed2019c8f98e610902148c3c4879d0f7a1efc4a48fdf1baa06547cf8a29157e43cc51e4f9f81561da40ca8fdf0f121cbc36b913521e63e7a89acf2d13d543ce0ab91e09bab1e2430c86d503b605d40be817f0c8a172c3be84971d2a44d47f091a08a471204055876900ce47cc7308061025637544fd81951452082c1c2880f211a0fe451e88330a520f841a18fed0196172c29192229bab1cbc055876900ce47cc240812b1f3e37540ca89eb211b203c1fc91f49bab1cbc055876900ce47cc240812b032a39847cf844509ea481440783f921e647d4636838518921b5c9038b2310c6258c8468d35022621646ea8854a3eb398485b50f3944a42de7f98feca11b258c4318b71244227443018cb923fd3e7e7cf891712b226544fb89ed1b42202c3d987b50582218c205806b245d3e7e36b84f51b42202c3d987b5164648149038f9f1472082c69a8ec71de247fc42c88550c063756452884d009237527cfc80f08162acc431896315a60f943ff8d1b84162ad60b883428a5319247ef87ff053e346a095c06101561da42d886190ca204d48b885cb0ce619e47cf91390efe14a42a4863d009e04ac879448181561da403391f31cc2198409a848120e2182485b879d1fbe429c55a908d0b9542de055876900ce47cc73084810cc204d485b921b1cc2489285bc0ab0ed2019c8f98e6109021cbc4fd8a3d00d60e2c3308135150624fc4c089bd0582102476392109cc31e6c2a085ad095e195c2bb448181561da403391f30cc204d424087890f3a3f7c742872f216e2bf2240c0ab0ed2019c8f98661026a1cbc24089f71cc2489490c4349a3fa0d243f04e61932a256448b89ed1bb3218c0358ba12421120636b80ab0ed2019c8f98661026a13d43978b23240e31242408445244a37644048e610e2e2bbc260896310c648cc4da866523ea26b2919c585033e021c62e88b3160e105c8fe921f0fc2210419889c69bb31b5c9038b23101a06549028a2512c634d43358dd8a44b3fcc33092251d0a0c6c14f8df320f548967f9922489031cbc62486d7240e2c8c055876900ce47cc3308135090228e44d0896310c648c6334866b245f2acc916cd3515a548ae05080a3089d1206055872f240a1202642c3f91fd912061c5872f18921b5c9038b2301561da427a82c11012218c2408c84a4533a4c7ef52259fbe0a7c9128782826b18643288b291e7a2f748b88ead0f7a20c40ba81a100c204d40ef91390b96035402052278022396a2bdc57b0e2d489631d83c8a4471f543c082f505a60c7a910c86312c63a845b88db5101d487e7508db48e0f3fcc38351279292449a90ec72f2409486e0ca8a28a43306544f54df99bf2203417282ef04c5485e3cd806124113cde4678f36a42b168435952138bce17a426f84db020a44e487852118cd219ac5598ad3241f19341f287fea41b1fec3248e84989308a43da8c48a417158437a52098f361504329857696e70f945b987fe90c71e4c4318fe0a40f00e401b871aa40b0e146fe52038a8215da8ffc05f15a6235455985a119961ac2615c72f092e30ac0304555988a1e845e48bf1135e2e847d982c30aba05cc77544878aaa121c26985351196230a8fec5850ba2122426951fb83ba2cba8fbc1a102ea077a427c5b10c1a1b2a135c2e90ef5019e4278445015632643b484f50e5e47ec03389c112862a3454989fd1e5a0e143c487950f260184842897f145609ac53791f723fa2a1469a85f500be35ec48c51fd906216c430c86511ace3bbc84c8f3d0b96076c0ee8315219e036a8fbc6610cca2a144188ce38ca23cf2240c80b0e2e20344d5847f19c6127a135c20b070a096479687930f2a1e244a189851382111427a84810f6647f45428d351bb2216402f8855199619ac45288d5109a0c2c2d0826b0d62180c02444819016480c38b40679932019c8fb8345193213d43d491ff210a31145918bc917e22be42ae82c302e6120445b88bf1192017c03c8f68a407130433091f4a4031e2c3c69085188a) (q (ReplayFast.packedGroup 6 0x464e8c98e9d192e102c0cd8cbd1469464e51c8631870218c28acc80f07f214a466c90f322b224048aec5491d5a3e2e7c5908aa2b3203c1fc90f3101614a48ad8cd905e61cbc36b8b23240e2dc44318ef1232645747d7c31d216e1e6c2a08faf0aee1e0c1df87c922b1464e8798cd9129a01bc8d68ad6a2bb0fe412b860b22ba3a7464b8415081628144ad8c510bc23ab28aec9dd14720e1c31850e399b217fc2f990f312a615243c3896f054a422c7cf5037980e47cc06d80ab206e019a856c6510ce6181c85650378eca194479781330d3e095c405880f07f20bcc4a685f10c0e18743649037137a260449f8a6d13c228f4778838717762afc2b08e550c6234ac3ef8b46a06f203c3978863164641d47789036a0eb029404f89ad0996142281bc3f902661a7c7f683cd0ffa1ffc3c48e5502ca3a4c0394f2f80c239647858948980f036c0338765180e287452789a512d2249c3b58b710f7d301e0338765149e47cc06d8c071496218c7788d35124e26945ea8a4b12d22dc4405880f0f6a0fe464b84150816281c518839323fe3aee2f98dc31aad301e3b28a4f0dae04cc4318c2b1de2301a6f9c41d216d301e328869f134a25a4493825716e2202c40787b507f2253430e89d5070e18c451886c9863a20c47f984770d92076c893463187c218c24a6c5cb1fda25347f98c069bb30e4c18e8765026620c423c847303b607540ee8073224e014416b85ab050208fc39547bf86460f5c4318bcf1d36203c73d8db5113605c40b38341040a45aa318cbbb081639542aac08702da40da1d9ce9b243d04ce2d7921681b702ac03387650e5e036c54781331d762a62099c0db0cc2019c2aa8133145a0ecc7ef90a71d5a18fc2a0807302a205544a88ec30f1234da1d9ca950cc20acc3ce8d7f150e28b44e28989128e438c32583b2826727144c489470cc23e7c3ce83190a46321409983eb1482424c85782c0897f192c25f455581b6298a1d9c6690cd63a8490f8bd50c622032099c29f186e44d44a840e581ca191a06dc0ab00ce1d9412b872f0266326406d89b912fa2a2c83e8a4d151a2ff44d78fb305de16144d584c5033e317444d88cb112a2f8c0f78231081a0ba43c882b90ff9036e3df81330156019c64c86610eca1cbc61583b30f121fec32480db0f4e15a431f40db8f121ff475d80db07ae28aa1d9cc2b0eca1cbc8ae8dd90f16462c3c58ebf17e21ea42aa8fb30eea0ecc4ce4dd98eca1cbc4e0898512862a4c5288a2b1d3637cc18e8a3f1bb241d274dc7951d3537ce39789c1130a250c5498a511456218c5d08df3179e0c8c1eb8863128626144e0872f0d3e464c83a8e550f9228fc1ea816706ce0e1c1db89e307f23cba8aec6611d7627044c28943152629444318ba122ba3f7c8538ae10c7e46140ab815d120e01cc2b1853900260c4c7788df32327250c4c289c10d3e41d484c8a3ea2bb036c75dc6610f1635ac75f87a90f5e26f44c08ebb149d036e15989c1130a250c5498a5110c62e8406d8df3a46237ca06dc943130a270418c806d0566198412b869f0ca241d45708a3f07d620c489880db13c6172c1c3860714de19b43378c910996317464b880916d222545ea85a707d2112411847bf81562974099872f0f7d42b68c9892d0bcd37ce5418a85126e26d42aa47bf94be29844d4892b0aa91c4e049854c826702ac6f981330f1242b409989490f3a1efc3de87891be619843898fdf214e05d4368872f0ff634dc51286690cd6192c77890e08e2734dc50f41338cc202ac8cc9019026645747ef8713214d4576055813314b91c4e31f854100e605440aa8ec311f504ce8cc8df30cc204cc183d0191fbe429c31f854100e60544761915d0f0104ce6f99199203219843978133060e192450f871312be3b0c0c58a5b0cd23a843258a5f12da26a44958ba1192e3c367788bd4860f1ffc3fd82c7234104ce80c80610cc20c1c7fa807302661984786895e8e27190c31f81550e253c367868ec2a3c344e44ad51999be61dac33080ab0566466449d89b9144e47845408ea1179e34dc32588f4a3c335fc52e51ad8a922d2a8ccc6611be646b4321919923b3190c756806d00e244cc0b051ad8cc237cc8f98d7f05661cbc32491a18ff61e4c8bf86690cd62f3c870c91f21c145fe5e78a24a1c325844ce90e1145135fe03680710ca22ca4756917f1afe05828ccc15b1aff44f46bf513584220a7416e5131873e077423d508d943a2d045184df38cc237cc3ce8789241937ce33080ab00ce32146f991311f3e42343248ae10c8618fc89a88faa26302ac6f98a5ca1cf15047b8508d80e20a7c5dd87ff14760f348738c37042223ea6f9c661190a019c3b2872f23e642347cf829f1be644c43248ae10c8618fc480913582ba151c240513180e22eec3ff8a3d079a439c61b8211120137ce3308f9f1be619847cf8319053e01c41598c852262057c61b864707d6151c41985b30fa944c64a98031116a2374334866b10c6438669a91aca11b198432890e0a0eb1b5c55f838117761e4c72a8b731012067c2048717170616144204e0b87f20f2a6ead0d31c160042642c54919a23cfc2b8457d82ae191a240cf3f00250c1e2d79208826b2a3c18389fe80cf019c09a878913fe02ac547830798662a5209ac067026a1b0c54a80ab151e2a643d486611ad504d603380ab13fe) (ReplayFast.packedGroup 6 0x19c500815b0cc22a4454b86d7153a252c4e4872f14860e2c6158963060e2a24532857b13ce18841f0820b0686032c7ce457b8c06305c0e2864b0c9a1ac456988d10b4215fc2bd4307953a2a445008a4307160c1c53286190b96032c60d43078cea19e481186490c6e19547fa834d0d91056e05580670c7628bc8f98d37179e1e246b88649060e476431f86430a8e056c89e902290ef0c8c1eb8651152e1b5c4c6894b13921cbc1c387e118562fe41068e2717c22bfc19e8bd5040a032c56785cb0b6a181c539483589822da231dc067106a02ac5488a970dae1cbc31d88771ae22a6c83987650c7e14cc45c8a5515222a6c3c68d7107621b5c4a589c9151235b424e86f7040a35ac69a8779154f1eb468b48b994aa2a443c68a970dae252c4e4869f0ffa0fa45fc8e55179121de57088771d5a3fcc49a879b21cd18ee0338835015619245328fdf0d920fac3ce829f190a18ec1e4483580ce02ac548883507e20f345f88a9b14ca3e7c3ce8c851ee622e231dc63b02be44dc49a48b995c224d47af8ec2906b019c52180ab15222a744a589c9106a22e451783d11f5a2fc43c48d710f261e548f98643028a2a9c5448ea117aa2154569889910da228c8bb8de506460cf41a38e5122d52a9e6bf830692a3001419781eb129b0ed41dc83ff029122e6033883510ee02ac0338d71157e290a448c2910eea1de43d5853490ef2b847568935054e33e41e481ab02ae252476148359f36290a3dfcec3204624d41528c368d9335c43fd46c385ea1f5235bce9502ae18c617e83c48a530fac7f98ff51171148e18a8dae87b3005477a434d92923662174cff3083e11da099ccfb1519045e44d88cb05d22f8a06dc393011a34ec8bd406781b6045c361811701b602ac8d9872f0156019c3b280db022e0d3409983d9152628a43c58d3687b31cbc05580670eca036c08b834d026632645b88b23240e202c3d491ef13821efa1a6d08719320d344de8981127e293c5498a6d234e1e2c37b8bf902362f245f88e1f10690d3664c8257069a2dc41ec85f9099632f4070803510c62c8c08d9075174226bc5b4880f1c3e2bb411083f9033628541b1800f010e2acc1b38a3f114a2b4c8da83e1098705b417143d999f629ba1a6ccfb14a104ce08b80db00ce1d94055918d23661cbc05590ad0762326409989bd127e293c5498a830f1617fc37b8bf90f42046c40584991d3a1ec43d782051132232414885350ef104ce39780ab215a3264405880f16e21ea43da83f9138226144a18a51150a43d408d8e9d192e062c20a8ccb081628543588a3f072634ec2cd8bb1011a088411f803f16d21cac821908b15bd046e3ca86f705861ff208bc117026628b408d806701b602ac5478a870e5e1d945298a950dae2dc44e28989128e203c5fc83b28267046c08b91f301b6019c3b280ab101e0fe4090815f21a643cc78186971fbe477c79788030362150448686331299048666c8ae912a21e744a485491fbe3c2a08dc067022e036c08d8a2d101e376c6af83f91482376450b411b80ce1d9408b8a53152a02ac8f9865102661cbc06d8a8f1e5e194436b8b71138a2624405880f0f6a0fe44a686c91482424c205885711c61a7c5fc8bbb157e193c3c481650a461adc0394117a3e6036c05580670eca1cbc090893b137225f45458a4d022e2a042ff8cb9101e2dc46e383f90236289c8858d5f1cf636d4508887b07b21ff416282bb069a29ac7da8cbd0fbe02e487b434d8726289c6e189df070e2bfa08dc0ab0242036c39780670eca29348f98117150217fc40783f91516202c3da897d137224ec2618dc716e2095c797811b14d63ebc7da8a3b23261f7c1f083811a7a2afa08dccd921e6457447d4117949a2a2c4be89b912761a7c8568a6b0bf2132c65e8ea3101e2dc45e08e1f0f6a066c28387db0fbe16dc42b8c5d0e3620f443b8aed03d2392408b811b067d04862948c070ed6036c03387650e5e202c40782f3069a04842f9915b0c62260449f8a2914da2a0c6ed8d2d1d423a6c6e389bb1b46161c4db8b5902321772318c5f322b61cbc5b886d7240e2c8c407886316ea0ecc5108ef1197a066c8704121869a14a406d880b101e0bcc1fc8c0700ce1d943978aa722b618c4222831d1122260449f8a2922922a0c6968ea11d360e4c6e389bb1b462d6473b81b70242047c23883cd21a92246318876b0e5e2dc436b92071646456c405880f05e60fe412b886316ea0ecc7788e9d21c2224420a8ccb14061ac41c98dc313a20e1c5ff4b758f7e2892318d15b101e1dac12b872f23061b5c591920716e2218c31887bf1de2286c20590e0954f17fc88a8d571bb6357c51c8a0f073e3aea1a6c52901b6203c60391f300ce1d943288aa7215a0d341fc91491bb2460a1a6c69f101e0fe43b582570e5e1b5c591920720ea2dc43188dd90f7e288450184cb197a0d345b4463190c62dc4405880f05e61efc778863114351ade18c86b6954f203c1fc87650bf218145ba8a211bb6357c51a8dd9154d2dd65ba86731aee42746b250378a9246b40ab86590c8914a681b8c0723e6036c05580670eca095c397880b101e0fe417990e322b614a479791591f5e466449f8a6d150646fc51e8ef11b8e32e474e834507c20e042058ad310e242a44518587068e3aa28ccc80b101e456c17986d71646481c5b888631de2))) (q (q (ReplayFast.packedGroup 6 0x3a6e19e820117aa1f847298bf69d2b421474a8d3707ae1bcc6454e95a10a009c4ce92011455366686185f304e21fe42b0915b2022366449d897d151628ec5138a8114d62a341c08df11a6a3a943c88ad30f561eb45594d998f161e545498985128628fc5158a8514de2f045ed8e9d1c3e3662749ca1f14ba29843c58fad146539ee51f8a8513c62854006c1c5001939de0c9804506113946007801d12b6190c0a2881f1bb30fe46bfd095144e28ac57b8a1a97ff3b7c7a0495b8c92430a00ec00f003a1ef44ad82b517fd35de0ed86d097ff003c5ff8789102a1a2c7928afa9857205c0074afb9a6e3e3a4adc01d0f3a003c615895b0cee42e24adc00f003a1ef4615894902ae2b646bb88150d161a344ad90e9002a475a4adc68d0d1619245688637078a2bec21a870512b535de00e89491856055c007879d0f1219647cf8ac50c8a1a348748549185e10d466c8090985f2afc4c94c2b803a254e3c482719a6e2afc50d401d803a30ac007801d104e2ffc76187e9188e09c480c8ac5102a19dc4a98765183630a64138f24983700447c791091cb5254e00788270ed233b418e87d484e3003c4138c4717fe3b0c3288659224e33b43b285a912f62ffc5bd881b07f210ac22b8c1a803b1fa4007872f04e243ac4a98c290eca30bc80c8ac5102a1984346867721d23b0c2f9890523c2237400e4c2f8ca23f7c32b8ced06321f524a9c00f0fd209c44a9897b20321a3476186770d16198462390eb00c235dc3b2912d1d86086c1f89019012230bc73b9056985f0fc461788169aef1da42f985b30faa0c4c8ad8e7a92a7003c40a82718fd2018400788250f92254c1f88dd90ed235dc330868b0d1a1a1c4098ec30be6456c6bf9019240639ec098c09104e201cc0aa80d70b9606243198131019109c63e58e51053209c273dcef500223e3c4c989972026241401888fb116a0e0457f8e1f17823bc474e8d99840a16dc5674d7f8d1a1a2c3248fdf0c6e36645e74d7792a61f24030800f1aee3ab45628643240635fa5e7c011002a2f3a6ecc00f12a60fc441287e900c21d946ec868b0d1a3b0c10d897b203244b473080911ca201cc73bc15501ae172c0c4862103c9394614c8ffe9bb31fa47308953001e35dc7568ac50c8635fe8998ec3229935de4a98d6b8c92465a4a9c00f104a1fa43978c290eca355c330868b0d1a1a1c76185f322b648a48749019120a478400ec953120200c447d88b5003a132c7da838107c200ac77886d71c3e1c6c2db833b03d244626abce931f3d30a63f4800f1b423a4c7ef8e8521d24064562868d23c23b0c47d88f107c230a2676c8150d1616ca623c06f20a9256e0088bbb12b530ae15a800e985300ac6144c1b802244a260bccbd14bd301e21b881520ba1c1486c4c01902e41746234bff885a1a3440d4be39466467450f4bcf91da2d044ad4b75886e429486d4ae981f200f24a2c60314b522e61c389d08d930bec0fd825486c7057c049430792de3e7a0adc7fd06662512055ca830bea29b2033c54f1fd9003e0ad86610156019c5488a970dae2a744c6894b13921cbc183876514aa003c54485ff0d920d8c5178cb907ae0c8c7788bf10fc23a7443c8899117229cc6008cbd1c3e16dc05c8acf03de43da45cc6850d12408c16f889106ce1ae41c384251b86279a448c32307ae2bfc19e82051d9e02dc8b5916d15b50d8e54e8a91152e1b5c52a8a890bfe2994330898d129627244488a7318023ed465e8e1f0b6e08840708ef11d3a2b3c1168a19072610741b148918762295454886d7153a2a242ff8bf90cc2252c4e486850d12408c16f841f117235c454d8d6d1de21bdc24c8e9d040a22644648890917340dc8798cd912691b2603383070eca29540558a910e5e2a5c36b8a9d001e2a242ff8bf904ae056c330894b1392290c3648a2f19720f447d6879510aa2b4c43688a322ee0c8c1a388778fc20cf43dfc0b701a11b26397806701562a440ad8661060e1d9452a800f153a2a242ff8a970dae290c5328833131a252c4e4917707c23bc45f88a9b206e1b245398c011f6a387c22485b722311b261f08bf11536295477886d717f226344a589c90d0a1a248118313054a1b243c489490dee3f840b281ff040a12645ea8acf181602bc17f91a88d931f547388782801f019c183815b01562a4454e8a65001e28bc36486750cf2408c3b28a55152e19cc53984cb0bf219845e085dd0fbe03844d386b907ae21dc19e89e70196187480246c980ce003c51780ab152e2a74548815b0cc20c1c3b28a550ce629cc2fc869f1296272452183d10ffe1ff43c987951caa2f040b887df22ee0cf2007c30700ce056c33a867920460c4c3b28a55153a19cc53985f90cc202ac5488a970dae1cbc364841f14aa2a5c53984cb129627247518c011c3e177411080e10602003c1528a1915361eac57646c980ce056c33a8679204602ac5218abf0f123cfc6b8430780ce056c055876914021efc5178307032a2a4454b86750cf216c481186c918651efe055876909ea019c500815b0cc22a4454b86d7153a252c4e4872f060e22e48f9907304160e147968e610f121e4c3ca8ff30df240dc3df8a731cd235ec56fcc1f19d91efe34286890f7d22e6183806701561da40ad86750cf216c481186c914022a446198a968d930c5431dc78921310c1e055876909ea) (ReplayFast.packedGroup 6 0x5d488040e5801e039440a4afb8ace191a053ca5f2372029a575c3d71f1d039656f83f901ca19246fd8a1e95bf1f9c00e40e5801e209c8cb40a98c723c0a00ec01d001e02a40728c9b15b22a6421a8a95151e1b5c4e2872f0b052b6679f894902ae2b62090cc9b086a048485090e881cb003c40f801d001e02a421a8437223e039482e46ff8a8e224473f8ac4860f151c18340e5801e00740548a8f152a10d421b911f0f7a039454c878b1a8a2b84321863f216a055c1de83c10a7201cc7ff8211186627fa072c547190a0392054c00f0152209c40b800f0152209c00e842d08561bfa4c3c5b70cce2baa448c94919a102a600e8a2d001e29040548677104a207c1e883f91122285c194850a81530074531801d145a29041e88a8f17e202a2448c43b08721bfe82e911e8263192432240a9803a28b40078a99015220540988816846b0f4463d8fac82630074520801d001e1a2c7d68789233502a6007801d15322a3c3de8a2d14820f445a08649203202a411a868d1026326c761813112ee27fa098c7c90f7a0184901876507e204c211ac643028a323486540a98d0e339432183f90dfd007600780a9104e43ac00e8c99046a22445458ebb14d626e449d88270e5e2a045518afb144e108c56f8a4d0eca27e440d8661130e2ffc5084987a0960de4115898695bf26e449d88271876132c3d5871b1036140c3308adf14212bee397897d137224ec4138ea115f629343b289f9180e19841c28d3707ae0c8c6ee8aff0f1e3a6a603c9f916f628441bc822b16a20fe440d4afb937224ec61d84cb0f561c6c576850314212bb619487e10b6a16dc5768aeb0cce32f2448c00f0152224433b8f63001d2246054889115f608d40078423104e1cbc6228bc90c92206c345868d180e433c1058e5a980f30a40074afb846a003c054882721d6007464c872f0eca17cc4c588910846160a56fccbd1c3e2bb2448c00f0152209c11a878b102a1a2c3468afb085630aa11ac00f0152209c75d801d001e02a441390eb14de2a3464c88070e5e2a142fa82350ed213d454989fd12c6250c4e09085070a082c7968c1f04b21e4c569805f11f222fc24f848308fe2c2c3dd8716846b003c0548827003a3264546872f21d629bc5428a930eca29442658c9117f21c6c11a8943130a27045158d3505e2132c40383231de21f84569884510b22f542da85b7102a21cc47c887f113e2b3c33087bb112208b404183871d51262e4de90751349261e38d898719561764195832d01da271a251c013002a23ea054c00f0152128c4c5868d0d16366465188170026301a251c00f18a219dc397801d001e02a4617876521d613d4628866115be366476b893b137228ec5408bbb0c96193455f879110aa22ec2518ca3220531463978c2f0eca003c6cc801d1a2d30be00780a91d76003c05490eb1b32007464c872f0be6262c3308c510be619848ad91f1240e30bc49d8a4d14762a045358e1f09962f041f08381157e1c6c2db879108924462617c68d0d161e2c6518c2e98a331445ffc433102d262e00780a91029160e5e487a117e21e2c62280270aba0f340b982c307862f5414688c90eea160c3bc40a9803a02a42bdca611e5e2972054c00f17fe204c343868d0d1619843de80610f961f244128d99003a326439780a909ea1d946d08adf0af6262c56f8ed7993247c46228b232402082c4ca457b9b4213d434386611dae24ec4dc897d151627e451d8a8114d62a8c1f08abf177632e43c8878f0c9221542bd89df0c42172c065812d06960cf411083270e36133c41e4ed78d1a1a2c5f88c4517920f340ff8649078a3be431e81570aee01cc76b829721f92b7e6d08c99151a2a4c4e08943147e2a144fe8a6f210a258c55f820b0bea35ec3c98ade81533264007872f0ed217cc8ad80a918a247c4780893b149a29ac5088b830996387c65e87ab15da1c6a780c72f00c20ec45e48f530c9214cc2bb86451e0247427c9caeb0e353c063b48bf10f160f347808c2e98a3456c64c8a8d152626144a18a8514a2285453784cb1de2387c5e0871b0b6e448a054d0ff18a23c0c1e283cb18723f7c1fb82fb0c8a01bc0548f73803215327afd22b13412ffe5ff8765001e366400e872f1a2e1fa2797c78b1dd1345e48e8f411b420ec464c8f2f1a2e262e54589f914d62844190898a9a2f3b8c324863f0a66326468b4f41947e0f848e54f2f99ca40e47214bff8fd2003c3978d99123a3cbc57088250762007464c86430c7e0574299892d17fe3d047a9893b137225f45458a4d14762a045358a1117063e1c5dd8abf1a6a1eb43d58c970c961e445ea4f539792345e3c691f10f422fc43c58af9188a2c8c2ae83e907c21de43d682051342345a7a0c76904ae209464c88070e5e2a3454989c1128628fc54290f514a20f841c08bf91de23bd4537864d1922132c5ea8ad30e3623dc45182f105c61eec7c98fd097ff2ffc2f3891d1ea53cbe324801d1de939ee73d8a6e9deb46d4771cbc9177628ea76fc9f112ee28ca74aca5f14ae32445224c0da20200546064d99801e3a546cc8ebb8cee2052728c32307020f3c6f887e108923b8a6ccce510cc2003c74a90eb003a366274ac00f1ca21a1c330801d104a36668618c990e5e366427a87651b423a5449d89b912fa27e451d8a27150229ac5518ddd079e2f6c69a864b0646)) (q (ReplayFast.packedGroup 6 0x16c4005804f1f4124a64178af503ba0e8c3138f6b0ec6354462a8143028203dc61c80dd062a1094494430da1da335c18a882f1e020c3457a81dd0746189c3b184791aa2109462a430d8dce014418687631a030e84680800a9e030c543b08cd49a1f20ac3b085b10f9d30061898c00999f20b41d0831d1a1e1a6c0d98cce9cdf3c947c74db38fae329e65387d097c7297c81e8be3143e36cc4168a571cde065418e87631a1e372c34d4db38d161a34876842b08c5174e0088015002624121b4c3690ba60cf41028db297c740f45f18a1e9b6336c44f54be397c61984686ca331bb629925f1c68b0d1a2f8a600c7630fa12f8e410881718020dcc21e82f90fc62974686876317c534363e887d70f12329c6868f0098032fbc600903321b1085e18b8217177940f63148a6282b700940ad48518f622142802c04d200940de21c8ef6a01f18148074c658e863192816c69f00052d7e875881716be205434888e10e5a248417e8787213e15a47a2501186a203b4075905a9ca300dc72847459b521d12799cda91e650d1e1bf83469edf17d47b74e918c0a3a42430c40710c134064188d009bab057c6ea50058c424502664cebf19913fb6373908880a7201c02947cd8f9a2bd2294c8310a510b9e05182e6895b13a42564daf883e419a35fc6bf1b5d31fe4168c7e9fc71cc45d045238d7e148a37fc68b0dfd312639a8c489fab17148d14fd38dbe412a7b4d02d02793b863438fd49bdf1d3c7f1434d80da0d32628c68318a10896371822499a7181c669445788ae3ab2382c1b30e092e5e30a8b9686970e141a54cf5849633d26b9c3b11ae524e63f58ee08a8b02642a245518aa23da2248c4911271007e16d801e977b0e7c5de43ff87fe37ba7e8c0a1014611420dec667037a1ab2331c4cf091a175c3318536902310243da88108a3f16dc5ed83cf06460e046f2820d040a2fdc43488a10a3e03427cbc79919a13c26059916a9a9317a46a485ee9dbf164c29746298fc618a25fbc5b717ed39be5328a5b1716282272dc627074a1fda6eec52f0a623c245e3cc91103d0dce8aa8a091466275c1b98a5b146639bc4eb4b2f905616c459787f69047208c40a4af5905e189c1d187f68c5318a45e38af4965f2cbc36986cb0302068c0ef4b2f905616c459786cb026e3c3c297848f20c52f1e4158a5f178e0e5c63f83a10746327476b8ddd14ad2f1e4b689a91256287c1b38a331cb62f1c7cb8a649cb7287c52e8fd1143e396c52e8a1f074a3b7a7e8c39b1dbd2bd650f862906ee20ac3fb8af50c4e188c0288d01061a2972680c31d05120a2c0fb8fdb043a11ec16c8d0095eb18a41bb882b0fee189c57a892b135225b451989d714ca0dfc7cb4b7f87f62dfa72dca3313ae45545048a5716ff0ca41b98adc8c532bd4314486186d20b02314ca650c523f4450f8a3306461004321814516fd18a67e98a5b1fa221843148a5e90c30ddc41687f70c26190c31f8e9b125a17bc0838c4100de01b443084251872151c2c687a70f9d18a61bb882d0fee3f44321863f14ae396c3148ce114ca391c18e8b8108f1396e7238e5b063a15042a385b30fad3f467e8882d1ad53f466b583771fa23f4e1d08e469fa33ebc18e8e469f5f3d4c7d7865e9ea715d47a94faf830e060423d4f538ada1f62666cccd02713cc639d89f89e5f0fe42d34f01986627c277cc01111f53a6e321863f125a3df273fc2ff04a91d668a78a90894700442514377803a1f9452f801d0fca007457a8a65003a1f9400e875906ee29725eecbdd0f990dde00e8e7f06ee287c3b18ede86ef287c00e87611bba1d8c74d8c9d0f9a3be44f98a0b06ee276277cc7631daf27c450491b92386275a3e6c82b0ec21d8c6a883a303ba189c0a086d318aa06bc3e64e9b97ba1d8c186c9f1061a43444eb4bdd872e1d843b18d5103ba189c0a0814317ba03dc32a80dc9d1307dc01f4d999b3217a273fc01d15ea1d8c7234377881a0ddc7444e5b94b6295c5328dfb9a8a30126eec60f16aa36662f3892d1a81355e83e8a909a8b29843d48a649a8318fc7e986469a2f10ac216911e99db29bc56e89e2801b289450d8a03144200344e84c91812e41a244ec439103d0b864c98bdb1f1d0636225844d05c2063444e470388761c0a63ec55d241531ee4c983fb1e3931464148f30985f3fd431f4c2b83b21b3260bc0c718fa191c2b3864297ff44e48b3809095bf151c4b7476d834a06bc0a047038022475a240c1ab103d03962ba863e803b2b7c531801d0eba1d6c007872f01ca1db4345868d0d0e1f9c240870317fe4792240c79915b2120486d476d803a03943b6800f182e2054381c7bd0e05305e3cc8f59190a1e0466882a721b22cc621b90d3011d1db6598876d0e052cc63d287a302ae429a3b6c7991aad039600780e50cee00743ad86870d1a1a2c330875d0e5e2cc43f38c170eda29842818a4514ae30ac52f4c178f32311c67687812272460476991cd05512cc600780e50cee00743ad86870cc21d7439787bd104e204c5988adf0edb291452b8c1708be1db2615c6df20bd1db65228a57182e00d45548a1f131629841388d410eda297c8f187ad0f5628cc7288a5a966319dc3438aa90d1a1a2c33087810efe44e41468b310a921f9c4af80af00220a6452b898b143e415c0b2903d193a458c50440e5801e039440f4c078342) (ReplayFast.packedGroup 6 0x332c22640a7814e057486991bb011d029e04a809720b900260538009104243aa004c0a7087e002406f86130016391a06fc0a7001218a4342843f1c8e20b418e87631b65002621f80a70af63304004861302121a1434487e3105a3dac3b0804f01be31d400982a1083e0c541e18cfd1fe5037e34486850032057c0088bd30c62179406f4109814e002430985990af610fc7b58dac80131664660857b087e029c6a880090d0a1a2441687e30bc2094408480192116107c18a83011b661fc43f98daf08f23fcc1f683bf03c214f406e813f0c8a179482c410989de094c08445e18026107c15085e107851cee6a28a5e84a720b40af80110c62107c18a83ed1b661fc43f985eb08f203e40f04109926a2414478890712021cec4ab4009998215ec21f80a71d3631343f1821f0012005c7428421083e094c0fe83c10c8e352449681090c2e179a742c009003616643f18c990af610fc41680a71d363dd40ab8f7d0cbe13bc2c785750f9e1cbc4d48e3f0b0629826eac943130a270456a4b3f927625f44dc8ad48013029c2bd8e9b189a166421f8b3f0842107c74b82ab0012224482184e521b100260af8009186d2cfe2cc87e30af610fc41680a71d3631348698b3f1eea22440ab8f7d0cbe139400a83151ea61fcc2f08dae9123010401e85ee8b3315ec21f80a70b32184c7b58dd50d0a1a247c588911d0a2b5a6eac5e917d642a44cf8dd51eea005c21081089bab43c406190f3083e37522ccccc10af610fc05387e30b321a143448f8b1122257c742c013190b107c60548918d121a14879841f002116660538e9b189a22442cc801b054e15f410f84ef03fa3df412980090c61166605385990a821e6c86c8c850081166605385991d3533060e4843e81bf03241f680de967f025c04a815d011e15c4155856721752246879815f0842107c59f8e968b33197c0ab86471a92152401e457b887e1074053839716ce041c1ae8dc30af61a148c782f705f60f2c670882d08f115ee2bd843f083a1f8c1cb80a71b860d742cc8f7519c220b423a85e1879a11ba2ccd0b700e2150474285751ee224422bdc0a7087e0e5c5b38107083a34ec1ae85e1184a0234395917b0a861394323863f02ae197c2b68598887f15ec3148661198215ec72387e3014e15ec31486890d0a0e6c21f823f06ba3a4c21f8891213d10fe21f918e98870c4c60bc23f051115ee0538c170fc615ec62186610d0a1a2482590d10295310e2bd87e3014e431c3098c1720b6310c858457b8fc6431c053861321aa15ea871c3e10ff2439a86acf21215a416a318c63107913e2e2a48f8a9887310c71f504ba096408a85eca330fc64352790c42f18151cee39d8c86982f299405390c721c642f460b86611e41305e3098c1717d6179c2f483a5030a136c07c8c3915ae0c4c11c8b5a9e433c8452f50e794762f2451f50e3814e431c30990d120b7416c5f585e9030a30e285ec6130736178485e8c2517d643860838c3898eb2b5c0848c74a1b729843c58a5ca1b33df432350c78fc6431c2bd50d594ba2bdc53050c7814e431c868c6850d1243b44488f3ea18f416c86350cf843a3c0285ec5e107362cb42f78d4906be08ec323843111c2057c85e45e1873630942f090aca18f15f40c28e968bc30e6c61285e09b5b179c2f490a909be36b284ec5e70bd224b484e4dad933e31be3238c6f0c85305e2f48beb182e36b22f0c6850d1217843958b2ca15b1a1434490c6984b10bc61250a98bce17a4249909d933e191a844c5e7125a18fa6d6c5e917d606140844c4b885e10c43958360988f0f0c5c2c2db07ed2d8e07f8b84814f295c3f58d0d0a1e029c52f4697883a36b2053c0a716c61f8c3f58d0d0d2e072452e8a6113e229948dc873517f91a5e0538b630fc61fac686841d072e0d741108697039229745308a6517362ff234bc41d072e0d7c1ae8f6b005e3dd41e58f030d2e312a053c7e316c61fac6868c4714be029c416831d0ec60e846678faf0afa3a14321807100da1e741f5815d1e7e1f6423d872b0b662d6c0f040a794ba27c4504836b064242247b580a6a113282436b8f491489311e5b187eb1a1a107462390b6a0c72b6400990a520c532263958c3919123c72839cf0305553c4e2678f12a0d303ac5f65067886e418a77ccef920c62b64251506382ba46ec8314ef9886a429421b80151df1418e04a868d20ba2cc282fc435086e264a82ec5490ae12dd621a8b74a07b2a4c4cb8f07886a302a6fdc27d1e06300c0644b81901e0fe466c4b6394ae3c1c5b18a651bf63344448c7891dd115f62a3857d11212d8e78387eb1a1a2d8c34d869704fa06b40d881b315a20f2c781864507ee01bc0c180c920792d8e78387eb1a1a06145b18a651702416c52b8dfb94be37ec52d4b818e5630e41ec901317020d925b1cf0716c5416e79f879d12923a1456886b6a0ab078c0bf86b6a0972a4454b8a01216230cc3c48f3e830b02540ae86430c8e159c5688c4d0cbe0f240c28dd5207b40cc2a6801b055540ce2a482a7011d2d8e52b8a5b146628245b18a649e0f1fac686850f8a1e208482e8f070d1a43b2783c8210a1e2dd440c46278c4e315268bc82720ba345c40b4f0185160a1c17b82549a1b0c34531462f874218ba186c30d143d2f8e3118f06861b40f45f186770cea19e4330830d1a19335e49487610c46)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44439285c7047a4584723c5e11c3b2f247a04d018126057c323858d0b261c9c12683190fa60b6c6804cb18d161a3433b8cb11fce209c4098dfb8c4e1d8c1e583c302ae2e1442f85b30fa5372e54c878b151d363e85991449b0b1cf439f89ee8fc73f7c32b8639052e0c3c2d987e3078d351663f89930022341e1f08d8e98d731ac5014cd789ba149a666cd410a9a31bc0378c40965f1a2c5974cb199463f9a598c1c513bd16f640f81ab18de2cb432344ff8aae13fc24f410f8032057c598810f15c216f406442b1856241ea655cc5320861f343894c7f8d161a3400a4c7b995634d4639cbf717a9315e3458306988f004400a803a985f2f541028bf6981331ec7c74c01993a28845018add13a12f2e648843d11c22f2a5f1c9e114da28a45bf8a12965f13b43914b2d89261c8a287c50f01c92bee00d801309da3612568cd0701212ae62ba881e956f139c39147e3803e1f4a314c24b0e4d042642f8ad1156d039607287e30cf200243a686290d12333c0d9815d012a372c08491bb1eb9042600487e301ca05740d9874d17ba0424480c09512511f8e00480e50e9a2f743f187f79766004a3f1c62900121d3441680e517ba1c8c3f1869b09d215d457d8b2f12bd1f8e5ee87e300261fda3f1c3150fae33f435e82e88c530394004874d17ba18a400d8bb3002619e40ae81b304fa46ec568885f181118a600480e50e9a2f7431487231d36415c0ab87e30cf22cb23f1c57512023f9a314c00901ca18a404a8ab88c531d345ee85750fc618a40088b2f8c4e2dda3f1c74d17ba15d400c8015165e189c3b1882b0fc6311c3e84bdd8b2e1c8a597c69b20621c8a596c1b3165a18a42a486a115a20f12596c1b1036637ea57dc69b202e1c8a55cc15d036624a683983ca92030a943c38b770a9201023fbc67921020044314476385ee1c92313c2fb0e490d8e6268ad1055630da072c0e500120d8c3a6882b0b5602a43eb87cf05aa30ba2f0ca6b1422169c4ef457b89d631ca22ac20b13dd0d8e07280090e9a3ad41b184548ae30574637445581ca00243a68eb5030a18a431384550bc215c4249857a8bc31d3404a82970aea0f0a22ac0090e9a039475a81850bc218a4313882b05a6007c3e84363803631bc0ae8575021106160af876315c10396004874d01ca0d8c00b801b1766061404b8baf0e4a253c391823d049207ec8068d510882044441687d708b6115422987f707923334316485f80de217a411ca391bda283a1b1c0090e9a061405487230c8e139c1b1418581ca00243a681848f9b164c608476395f6315a0c2c575084206122bac8e10e490396004874d01ca2ebc2ba40e5a1a600243a68575012e026439280a9129e1c8c273858f012608f40fd8ce90796055c3b1882d1fe603943e747638e9a1fcc5c28cb08cbf0c546d9457580121d342ba8bb30976004a2bad0d300121d3431485e10af6124c2b8864702ae1c9432f82f70aea15b43e94629807e3f922f0c63f0e46124c020457b9f7600221d3c4e715710e8e00a801311210e6e054863e861b026404b90430c7d094e1908a1083bf01048ab41098e4a091c0fd90ab1fcd02a62c98722801302a40048677104502a600487eb01520c34339862881531f8c00480a90ce6183c6398109105e31fc33985e9026e422449686531fea3fcc81283c3083a107c84e8e9703ba163c3694109801202a4339860f0bd21f8c0848761165d04de0ae81af1ee9042605480090ce631cc30787e3211224b432486551fea4094084909d1cb6391c5cd90b10ffe0f845964109801202a43398c73125a191c0ae860f21123fd481286550c9238740ef882b0da616ac74b842f238902a600480a9021204dc33a867919ae1f8c61889290f9904de05480090fc631fc0548109001204dc6a882530f9904de00480a90fc630c2084c009105e10741cb8b6706ba04dc08486750cf2463a13fcff308e904de17d82f7079611e40ee802e82130e5c20e80091e622f7457a40a9801220ac76b86750cf204241cd86230ec216c43fb8fa10af609fc1d3813717c602a47fa439b8212002476b86790cea19843f1839b1202412c0a58c1518150e6e08480091dae19e433a866110561f8c3b18e5b00a20e8c189839b0bc215ec82985af050a300416c87a68bc31d8c3f185e11e2230021cdcc0b07f2203c5e9410980123b5c33a882b0212188c3b085b10fee3fec7d0410980123b5c33a86790212240479087e31736297c71f8d451d2904261cd81088bc30c4c3e88cfd0bc21e9a7a9cbbb14653b5e76b90bc9e633dd4017835e821330e40844ed780123ad685c8e9b853e1e743c04e5b90561d8c72d439b87363092742c5930a4d391e4a487829a9346ac1e183cb05a647b2623cf11188d15ee2bd844084ff1d8413f87d69a030b3c61b4bd394e628642d389e697372e6c5e98a4c99ff0a3418047cd94120c843e64cc194d629345458a111e9227e263accff0f451f3652b8ed714bd094e3e6867904a530c641587631a02396c0284bd39e622a2a596ca3d13da28fc6438a04926b36348e784071861240633a867921d91fce18f82c905a60f0a3f8c2d904391e7e8ed80728c4f3fd48c245e1970a476a2ccc2cf170a0f222bdc2f90fad10fe3cc8f3e8747264c80990231e3a3ad448142538746077431341e1853e1e7c3c2410987362cb4470835e81bf) (q (ReplayFast.packedGroup 6 0x1cdc2658907116a00c446e8ea31d3a1eac3d681bd192d147e33b868b086a1f8a255c6770d1a1a2c14b87e5003a1c1414b87e5003a12ac34386770be61a3434586610a3e12e463f8997202600442e980131f1e0f642658737120e22d446e86df1d461c6c3d58aed0a063c7228fc7e709561f9434386770d1a1a2c33082970a3e0b7c63f801100263e3c4c984a31952241a28fc5f30a3e125c82281451932334c011876f152627045378a5114562a145468a3f0e62132c6578ea31ca215fc280476f99622a2c5358a4d144e132c39b8d371d461dbc87c451f993217cc57b834519a6008c06585cb0c66044c4388a93130a29bc5158a85151a28fc28f8da690e3008c6588a8b137229ac5268a811476289c8598cbd070202c469b83ff01de1e444388e9c99a7341c6588a2b19a628fa683ca3b144e334e19183811e5532c63c5827095ef32642f98c9d154a09c43f091971626456c2b087f9120a032c0b880b70b9618cc08980d110de21143ca879115192416552833c895719dc346868b052e1f9400e84ab0e0b447c25c865f8fce420a25cc8270cbd12ae15a87051bc2411440187e702ae125c14b87e5003a19dc346868b095616cc03984b918fe0c3c3e987890f923f843e5cabf14751f268f88a928957125c255885f0b7623ec48389050e7a1e82382c7e70cee1a1c3f28297003a1a2c278868d0e0a0d1464487c90b663034036830f0f951f26038885f0f911c1633b86870fca0a5c00e868b09e21a3438285cb0c662bdc2d98c0d00da1f2c78a830f063230e48b04c0d8d1601cc3d381570fa61f3c32288130a9a0f2c17a8c7e95ef1a34345807110be16ec3e48d449593341c4c947c98d161a342dd84350c62057c57b4705852e1a1c345868d0fca19dc00e87050b662b2403987c90f960c641d44ac98d16055c0c186450c6231fc2a647c98b66198403987c91aa20c643e5cdb30fa6204c5c28ac88e0b0a5c33086870fca19dc00e868b09e21a34037807110be16ec3e587c90756035457b87051a0e417a57bc3c5078618f48f482aa8f97014462380d523d618c23e4c7c9140a285457b8a108f931f2c2d980730f922d7c7a347c98f9616cc2f9915b19322d7c72187c896bf0c641458ae585b21f4a3e5c5f322b63264038885f0b76433c7218b9b0f9333042c18a9314de29447a489fc8b77004c15090a507850c1e23a917508f10ac67f983c4852f0a5c1588b5f104e1a1c1838d6b0dfe207c22b863f0c861f2c2a081ab0f7a2ffc49043078d0e3d641838ae512410ac63f382970d0e33941588095181a1d4465842b1852e1f24158865721d6209c2dd8cab8d0e02642758bc7204232aa2ddcce511c21a1c2dd872c85631f2414b90eb104e33941fc82b10d0e18fc3218e59028a06ac06285cb0c16430c13887f9212a289450d8c6313a11f2614b86871eb22474572892109d617bc2f3860b133e38c22ddc4e9199a123e2dd85e885631a1c8868b2919a6031c27584e9008233348528ce4852f0ac414b86510cee2ca45628ead103e06ac27688e10e590a5e1588297091e207c40a84570dfe13b4396872311c20bfc3a887bd035610ec3c090a7053a0932247c2b1052e1f94345868d0f9225ec6148f3b091e2bee57d854909da1cb447082fb102e1ef43c04afb8f0e356c17e881685631f9c158864915f60a5c40a88272185306e40f8bc70ae9303604b85bc85630ac457d881f0f9718fc05487ca84df0c5c238826f05b91f2e32181ab0ae90ac63f38afb052e207c3a88815104e1f2c3de8c1b0c9219647ef86571cb632c4606843d1956005c1f882b09963025c0d5843b18de191c00d84931ac5306e1fc8643028a35fa597ca2717e228aa57dc7e70d1a1a2c14b8afb1fce2cbc3248e5a965f1a343458afb1fce30a43f2867717560a5c247cb2f1aa2006459687230e4a441c322848f0496172c0b09051075218cc0ba813895f71a2c3468afb052e306c3248e5b18fe32c272dcc292185306e3a8868b0d1a2bec14b87e51cb6326c63f8c1a9cb71a2c3468e5b09da1f943a882971dae1d44747872d193a367c11088e105f6205c4138e949cb71f943a8868d052e006475a8e5b1daf345c8874eb580c2411478881609cb71f9433b80190ea21a2c3468afb052e396c7928bef102e354c17f872d0926441c32285cb02c218cc0ba91609cb71d443f2868d104e1f2c4098da11cb63a3c3968c9d04420bec74ad0c304e240fc3fc834f23962fc44984e5b8032124c39086450602058403682ae9c8f34dc5124d018fce128a14bc29715b21f24183881f086e24823e4c68b0d1a24821cdc7ff1c3a42ca14bc2971eb20e6c40f8437102a209421187e50f9219640f186490e8e0fe448e87511aa216ec1d48c551c8d0e9e1d380148f9318fc3218ae102ae0ef41e090431242164c29c872d00e63a247ff429787361d1c345868d15f61f243248fdf0c6e0a5c4628cb18022128c5e48906918b10d485042978e0a31fc40b8297061e1ef418080610e4212523e4c68d0d162bec3e4892119460244413815f100618c442f854c8f930e6c3828c7f102e1f2c3de87c9118a18f424991530795231603084950c8a15dc3908157118a01ca639cbf71d392ade65c8c728b8f0fa472a439b8fca32c47ac891d102a207c4128827086e3f9c55b839b0fce3f9c1fc86490cb23f7c0f18d01002e) (ReplayFast.packedGroup 6 0xf341fb8d490566088411c8f47120a1f243ff91cb0e3205c43fe87ab0b061e3c6c68b3f14d63e1c51d4251835218843f283ab0c7a326400e84350d1a1a2c27a801b08fa125426085110a2e1e7c7a38251128e3f5c25c857718e61e243e544b982ae12e23cfcb5f219d144e3cf8d7d0926315a166c2cd1d1a364c31842cd886a036428982cd0c61144e06c85c1019610d4346868b0d0e06a43f2863d18ae00748418513012235d42dd852d079a1b1402691af120b3d1c64c8aa5239632c465485828a271f94841863d003611f424a84c119321a1c21a868d0d16144c87f812d1e8e08844a34513898232643f286870c7a03642e080cb0d1a415421a868b035213d44828f4704a20ea44a38c551fae144c6588c73097312e403983bf222531ce5528f471952153c2bb878918e532c61298d8e98e732648428ebf0dee387424f864d117631ca654cdfd132931ce2c18855040e27f2482cc990fca007434380d90b82032c21a868d0d1606a4189804d1f4216b425c83cd0d8a0a1411089470ffa31cc129890498e71cc4635c78b1525251e38d89bd128d315e35b8aaf048e024261bc04d1f4130be64e835318d530b603086270f0130068b490a693d3322c3548d81041627a44e68b7f13d92f8e3548fe117c628f25e7cc5720ce00425cdc0970a8e314a591c3ab05052bde8578d3718012bb669b8a02933f10e481a49739a6e28b2006cc9d154a30b400649718b821e7c0648d791d1e092c28a49518b26124c637485d873e2172087c1a90c12188400b810e928f2a2c2c1903c9263124c6ba45578aba155c355479f8122455c12385158a2a1c9235bc4dd09291aa650889310bc11566027852a89731adc3cf41e981aa18842e541a983d206a440f43cf9d5a18fc321854102a2252489941a9879e06a40f4842d07ff06ac6b58642835306a437f81a903d20f3c40f881507f2115c41383ff0022004c7c78993005608d21ffc953213d0f3e0d481e9052f3a6c7cf41e983d219dc34582970fca0f3c64d801d09710f3e0f487e50d0e19dc14b868d0d1600744138503097236cc78e85d3132e404c18e87370996489c1158b691a010afe8b683b883d31f940d4868b0cee0a5c0f48c9b02421a1c00e8a95057e28b2170c2f50f010afe1918a5314e227144c489470fce2a3c36b87330fc22bb45fc87891292059457b86f683d30b8424b81a90d1619dc14b87e5003a1a1c2f9868d0cc207a44b98951079e0f647c780110ba6004c809899315d6237445a80310e6e132c65e838106461ff419e80b119722f3c5ed85011c3e371c16286a91c6e0afa1e7c76b05be156449389a51462291c5258a1d07020f3c191827107fe32e48468bdb067a192c1628e5310b2211444f887f1d9e052487c45598e6e262c2ac8923146a132c65e8bc1133e03843ed8a050e3610e43fa45598e6e262c13882df0ab2371c591892f12e228847508bdb07020b146f88ad315661674264850096471e2439b84cb0a02166c8cb87d3200e1fe435483031b4211422acc98b126e29a4512917f1c7a2f6c1c0855915930f541628e5492a324fc4c089bd147a293c5368a8314520f5c4cb82710f1232e4761809117b6387c6e380af058a2f5443c8951159d25ce4a9901883d319dc346868b0d0e198456c8c7f03d10b860d4868b0cee0a5c3f286870be613c4346866112e607a400e82e10ba609c43c48aec85c317cc00e87e715922a9c4c584f112e609c43c48ec315da0f647c780112026128c1708ea11b8e22d40188bc115ef3bc46174aed8efe1e0473882f50fa52b2651483d7132e2a2c69b8de50f1227ec3bf8e71200d07a656c906307b200442e989972026264c01588dd116a00c439b84cb07020f8419d8bc10fb61ff438d82c503d231ca4cfc737099632f470f8bc10a023a8c05e80ed0fb615fc7c941bd8c3a3b020d4c1bd1f0a06a2240c481018921c672c85ca88d718742e541a98fca06a468b846a8cbf372c69b446b83521f9432f42dd862e11aa0d4c1a905ba0a5c0de83771fbe19248cb882706362efc3e842dd837a0ef416e470582be0614323858d0fa60b241698c3685bb06a432487e71de906a60de82970fca18fc321892d0e0a007416e90890bde182c0d48c39133e14e42c6850319ca2474620806d07f2190c0a287e70f4e1f4c18190c3212a22e43b742dd85ba209c0de88148edf09c484a87f90896286a16ec2dd037a190c0a287e71bb21dba400cc9d218609c43fc890485bb06f416e83bd904e3d5a16ec7e70fca06f431f87050c860574821815715c20ec42f982970a6624743b783f9077a0f043f18539216a01cc0f382b310e20c6410882dd0f1207f411088230f922004553c7310e6e2932400cc9913161c6c83787fb0ffa2afc32590b312462002438c5f3154a32645cd8cc10736262c63e87c9164643bc400cbf10f162be43bc8173154d1f8e0098ac88edf06f440f4705837a207414b87e5003a06f431f80991ce23d6440f851f85f212ae4a987d2837b19dc34584ab0cae16cc7ef86490fca0a5c346801d037a447c25c830f0a3e29043e98a2d07a220020dec2970fca007433b868b09563f7c0de8827063636ca0dec2970fca007433b868b0956195c2d98fdf0566196432486870be606f4187851f0fa61e8c86141bd8cee1a3434586870cc231fc4cb90130022174c00983d91326))) (q (ReplayFast.packedGroup 6 0x164c0a280990b5240e409a802f030a207c1fc90c3048e01b478881550fa6024c181831f04760d841b3876e848f12bc03985bf071214ba0c2c0c3018e18fc649810f178d04d60d480c3018e18fc64985a90132025c32181450b26043c25984970fca0a84310852f009a253c40f81351e8e0fe484b410f8352031c25984970fca030c150891d021e192432c8fdf0b8a12e4159824704a2344440f83f9086a0cd40c291c0866b253c0d442b3923a06a41598435187240e482881110b321c12159c91d21a63394088410f818624740d480c70966125c3f282a10c7e190c6498593015205740ab85a9207241440878d11103e0fe40c28a7113ca285c8578be8830b326455285e10f921cc488887a10df239ec19a8cec821f1884123852f019601348418f471fda32c2063c0c31ec61f9c0638649021e430a0b0c9510c8d031e0c280c30c8606a43f282a1021e18fc0b08e8d0b96182401787e7018e207c21d9043056644042d485390b2601cc2958389809e0c6425542b380de01b4788854d0b52164c3e9852b1c0e0c7c13a8360830b030c321810f018e3c5c40f41618c4212042e5410f81861f9c1de87e503520a840618161123a043c06384b90565043e0d4810f03090ace7ef864905420fcc2d4839b06321f4c3c4838882c306a43f282a10186031c1d586090be2190c0ab815d15c218fc0b084f5123a253c40f83f307f20f042d48539216a164c85780730a560acc027831922861f4c11087890712146c53889e517d2285a28dc5e110462c44326864b0f9232bc7f0847f093e22fc7af805e871330f4873416181861f940d482a10c42061425c8160830b06140af83890c8d058606181a90fca0a8406386210756247432c864902c112e621b881e82c318840f183f30b5214c4026816120720ea40658111027905860b08e1d19610fce00a87e2875718fc3218ae102ba410c1c480130a9a010462385ad1aa90e262d48e8484a306a43048dac848f078c3108250818f1f9c06380c3048e192440e90c2855f18846de424781863d620b0cdcb187a2902063c0c3103a025404c87e503520a8431f86430fce207c1fc82f9087210d46f780c50b96188430483ab018e12e45e581610a4a00644a087d2818f42bc06390c2826b372c09a40c784e243bc3fc878b13d2289a061c0c70b86030a10dc24103d3013414240c78d161a3410d801118521a2c346821b002206a406184af208a0554039830f048e031c0a28de1220e1f9425984970d0e0a8478a81e906020e246be850d09550a863a7801c83d312bc039830f127a148428e84aa81871f9c345868d04360044614821b01861a2c3468011118a256a061c68b0d1a086c0088c290d16086c3468011048e06a40f48019002e1a1c3f282a108720c0401780c30c8a172c2a6897100e216b400e8d75055e14ac8cf804e860310e418042a18d16086c3468011048e06a40f486870fca327415082cd945a29c45208a1713ca42bc5fa42a18fca1a1c345821b0d1a004412381a903d23444166874f1afa1d8c00680cb04e2172c3c485110fa5091e00c81a902be200c21a83c50a9a16b42b491cd10bd086e346868b03521f9410d84970966091c64d90a309461cbc3988fe7132d091e0d4821b094e12cc04882470c923f7c31c8e5b086a0fca123cc29043641140a281a9094e024425984970fca1a3434382471ab20a8475a8bb30a360e261c48cf08a3710e48af4389993a1f2486186a90e623f843d091110ff23642150d0450fca1a1c0f381a90966125c346868b086a16ec0ab82a1079a1b141fb8d49238e0acc110824504720e246c1451797e22a3a1c4c38919323d1c48291cb128e008c3d087fd007241e47718ca9150229ac129856118f5091e10d9045028a06a425380910966125c3f2868d0d0e091c7ea8eb51ade2ecc03681750a2e144c122821f03fa0a3428d89ff151e2a5439a91248a373d1c87d45178c42354c09e893d009a0ea2123c1a90c421a3434586870fca10d42dd815705422e141fb8f151a920184187824504721f4c1d4851d18a9086e346868b0d0e19840d487e50436326c63f83d90026241c68a8d010026311c02086d90f163cb447887650a56166c3fe83cd15d60f843588993036e209c18e8bcc84371f9c614821b048e256a289c399009a310a128d005075204f2123c8c5043730a43f281a9048e0074128821b059a197c516421b87e21a1c0d487e50872205c10d8d590603267c7df421b8c42172c88380d9025a24c4122803f047e149c10d853d0f86146c03942cd8fca007434382df0cc206a427a8c9d154a0b3468883ab0d52003406585cb0a2608841808f4721863fb413886f30ff20cea180c31305120c0429288131941144e64c8c9d0fc2003405b915b0d522a9458990c30f921cc49038caf0e3231f42c3820d041305c472a88450e8a0822180c28312160c0225cc31300da3c443e98525219e08e414442cd8c42172c0658800848f2abc3a7824715a109463f290830fca06a4345868d059a172c289801d0d0e18846ac85f1086a198412886311e060f2c1e6885f0542242c17d8c0d06ca166c29283ab1e02472c5f88a8113be2f7c51d42518d0e06a416685cb0c42356421a868d0d161f9412890ff1f7d09460ab81a90d161a3416685cb0a2632643f286870be210d416f866122b6094404885bb0542) (q (ReplayFast.packedGroup 6 0x2b4c02f8bd503ce23345fb855104122be41768778865f042440a430184864102133cc97159e03ac13342cd81c2320a062c00d018a0024084850f012a207c40a843908561fb460d40c582120b34006889d103a031452b8ce507f2003450f8a3314120ca41e8850a859b10d4062800d19ca295a062c00d14c61734062800d1542042416685cd125626a44b68a5b14be287c40e889d1466455450483d106ea3c6c0c686df04a10bf61ba8f1a859b04247ac42098cce3d92062c00d0b9a025404c8109103e3d6421582ff04123fdc749881f05fe025404c80c5155e2bea104c0190e5a124c62941098d1a1a2c084800d21d907be01a8c8e821307bc0848463001a0024346868b0d0e0bfc17e85750e5a1e1c3a98c9483df30a4006868715420b3400e800d0cc21a1c0848ad91a1a07bc16f868d125626a44b68a5b14ae28cc52f8a1f065e0c0426884cb16823eb4325878920323b0c4af80af07a20c8c1c0833d15fe0b14104432f8e6e1cc439c8a4514ba27c43cc8513200e275c2cd8bde860300343438a57087219842eb87db060107be3b5818d94ae28cc50f8a0907a245541ba832916e639f41da83b716a207bc719818c8603177430d871a859b0034531810915b21a2c343800d1466287c1e887fd0f121e04166901905f62abc27642cd94661cb47478221141245541ba8b50821330a408442b388e611e47f982db02fe0fd2147cc83141104260068109001235a4231425187a232e47d687910f1e2f5414787e10bae0cc41978250851f21e43ef85b717ee0a3c4a64109801a298c00686870212295a14bc7310b05042600686610d0e2a840848235925626a44b68a5b14c2423c5198a5f07c20e043fe87910f1e32e4422885917aa21bc45282350fc2175c193832504a3133c56742358fbe16dc5fb833b067a080406881c505c507965418737149506a65538a4f02fb1cf45454109801a1a2c0c0874717661c94110824b02fa2b440848a1f035228ca0bec68b0d1a06043a38725049600342ba8f3b075237ec0be8373143d042600c800d02be04243184181801a1fa20becd510d0e0034315868d0d1631540f1817502fa01bc0c0900b0c8a3dcc6a941a9941245546f640c3801a298a015c30319fd00360d4800d0cee2094671400d818606a43f282a1005619647ef8949001a209c087400d8056030c324800d052e465a0c2c0f51219048656983fd1cc900ae0618ac5005600341e78643028a04847c78c8d21290486061800d052d00ae0d480c31cc200ac32c82cc8057030c56c800d0fca06a4150881d0056061409086090bce3394286851e830b003432180c31d5a2b6404a8099035239843f28a2d1a6e1e245ff4121835200ac25984970fca003432180c31d5a227415080c5103a2b6404a80991cc216fc1668bff102a207c03681550f121f0c17f80911bba45f410f804d17c5031604a8099157100ae0618ad9012a003432180c51d5a227440e8099035239843f282510b9618245ff881f0f120fe457b400d8fca06a415086870d161a340068c29193631fc7f390131aea00aa087c31b0fa100ae61485031e3a1f940d482a11fce265c413802b092e12cc25186d70e623f8437c878904163e34913402b8026311c0d4852d0c42240c7978816801b030c006810f1fbe18dc1a6400d8352003425384b3092e1f94346868b0d0e19841508c9b1fce00441ec80132026265c251802b121e345445a803111ba1b5c7f086f90f261e541028ab70fc1043e08783f10352003425984970fca1a1c33082a1018639840908bef193a06140f280d9102e0fe417c82fd213e34643eb87870f12166c31e8189036e0acc516823514810ace1598aa31fc202aa159d18b1fc21ac454041e5818606a473087e5054204840c2810f07e20034253868d03ca0acc04889531d8506164a48073061e1f42090c10f07e206a400684a70d1a1a2c0618e610b920b3409081e505660624048863d05461e1a090c0c303523984006810f094e1f94346868b024228b452083231c2e3b0c5ff8091121a038407b90af17e6285a090c0c303523984166806d030a00342e4810f07e2129c25987e50d1a1a2c34386610542048476187d317fe1e046168091043a166c28e8189121a352c0db80e101ee0a145528c2f1fae3604170c5f50d6104864a9810f8352003425384b3092e1a3434586870cc21f9415080c30ed6048456c9063179e3be468a8c891fce0f648098997132622d401888dd0dae00ac1b783e11fc20cf449287930f2a3864729820517aa23245678bf70cc50036061897b021e1a3434580c305c2003463f801100263e3c4c9802b102e0fe411a42e1821e1a3434580c31026003463f872b002230e40098f8f132600ac11a8365181100360d480c31cc20034166c9492295003634680c304a2079408783f10d0e1f94159810b060232741668d1107e2003406581890c7a254c3bf42b382aa39d2128c1a90c42172c06c8949048f44f482b41858f8a0b82087c68d0d161a1c33087e503520a84061812115b2418c5e78c7f07b2264c6238d15008214ac296859b0c422f7c48140c7824e2642061c0c30fca06a415080c7096612bc08781850b8618fa0c2c827192616a45c987cf06361e9a09ac04d1279043e06381350c92043c0d484b3218504d6063810f0352129c25987e501860a8431f86431926) (ReplayFast.packedGroup 6 0x156478e83211a6200540088013017223b44758f790082237401d88b500621cac14983f9063a18ac4cb800f0f660a1469a8c9703fe0cec1f3806717a90a4e56e9013101e198417640b986423de400a8013002223740188ac11b7210345f08b511a622d34559892110f6226c4cb80b91f6608b41dd8cc305720a4a165c5591e3a0c840088013002a00ec61c872b12060b2c1cf83cd06760cf40ff80cb0502119c09c4559897a0f642e39023002a004c008855922f50b2e25e83d90b8e408c165855987f21562165c5c7204612f41ec80150026004446e803122f63c741908f6d059623b45758637158210345c5833d01663692165c903073e0054009801100761cac1e1862f05560c5c16582808c5f0f0c0098015002212f4475829f12be18bc7cf4637802a004c00888ed15d6330a317c90300260054008804118720e8c58b895e8b3337d44df86ac897b12f48098b3705d914ae2d887650a5d12f630d85c5223e16ec00a8013002200ec39584bd0ba614ac4cb873709960c742cc828907260e7c78e890301d2320c55d88090bb916662e285990a57004c00a801100821cac31544bd80260054008804100761cac18e88310b621d94142852f0a561f6430c870b097915ce18e8f4c897b15cc25e462b8ea21c9a30dc5c72045170e31185c28b8f003464f45bb8b7617163f290ec8b871d845d445bd81b2076409d45bba23e17c400980150022010461c85bd0bd616ea2dec5990b7916fe3c48fe08b7b447c2de8015002600442e985ff07b244842f88b3721e116f688f85f1002600540088041007630e429785b11a2a2c0c4af45bb8026005400880410076448468a85b10e9e14ba2ccc01d193d160e2da86e50fc1156600a80130022203c5a486611122404a29ecdc719723a746d18e91192d12e66d984b9203903e607e80f90fee00f2292c4290ec6329a290c5e50e45147e3ef83870679147641786230c5d0c362c8830c8a3700345068503146d14464d8800d1391142e33284d19432003450644b98b6601c418f44b39486003451b44ab9ae21296006842c8947092439244818e463d143bf446387f20f1222bcd470bb510f67008d7320d510b653b878b14f510a63b187d6883719fc7bd43ff9a6e28721fec23f08350fce7818c0307890f8e5218bc514310f0623f84d2875737341b0835f0cfe19ec47043a99442280c56389d086c702a42a642d783620e8a137c4dd095214aa07ac04d073e0d8c18e9047177a1cac0e880f505b20b2c16b826f0eda35f42888b5e81eb013418e839f208e2ef411e83a9176a0d8c039821d01ea3a2426e874a81eb0e7c06980f4875301bc03885ad043a1e8c3e9434d894a005426c834c84a30e7c026825105110e8e34a800d0d350e6e0eb84b086ef0c4460b436384820c44144434d8b4a14aa198c099012a0c4414488e108e103d607a81d11a1503061c3832701810cbe3c686d917922fc463e85c6859b0b6403942ad888a465a147c00d144506463f28008831f06440c7835084f71544148877884db0034532425d8f3a34cc3e841098f020a3456d400d801a04220fec78f0f2221520c0c2cd0bd1058600a80110026241a006c8250019042675d800c818b0c745de40c3892613b2006c32f1042003453180c3018a04240b0828f19ca0d34214825d06c60ddc0c0826d16423b8481780ff06b614e42c685430e260cc413d81fd055a0b241c4c7a50fa509ee38582130ab109b60848ce5085209741b18377012e031400684df0b2613942c78c530c7e191c6a08c4d175a05543d187d30e1a0c7c13d826d06c10d8e04b84eb195614e4770434d818604241478161102a209c1a6428f821224740b081811f2e030c0c0836316420384672800d07f20a3a1b9c7470e450d8e0b080c3018a042400684df0b2613ac272858f19ca18fc3238423003a31345d6815706c61e8c38687d304260c7a1b1c0c502120034049836315c10d366488ce482c3042406180c505da05842168ce482c3058408480c501860bb483383ff103d0cd64a289d68663003431a8d9885fb03f47a841618212031406182ed19ca06bc0d5816116410bb600883a2818700340618a6284bb151c5cd864702aa2d2a0c6c5470f0e2b7c6ad89a30e49030e08480c304ba06346e0854715be1e1c7b380171735099e0a481eb0771063608480c50186099c00680c502120634876842d1d0d0636061800d04ba1dac0c64267801a097440f84570e0506365508a5b031a287c5048a3322aa0f4417e425d81861bfc12e800d16e9097608480c3014e00340628dc121d909465de81f704a908d61b78a0a83cf21545ea883d04ce03ac764412182920ee2061c0c302123d8a061c0c3046a079c0068aa1125626a44b68a5b14ae29845198a1f04ba297c8478b410c9619341c083d10ffa09443c881211e3509760068a33143e0314084881f087643b412e8b410c9202a4561425d8e8e3a4a11ac1e7021224720f3c00d14ae003455081e7001a04245198a0906ea207c1fc8a3314b60f8478d823483cf0034062810903ce2f1c40f843d1d261d1c2de41e7801a295c0068aa10212207c1fc800d14b629845198a0916ea0dd45b9825d14ba079c5e4873f0e7a19244f88a4515c242d411e8fe884bb097477241e78af20034530896d135224ac52e846f0f162f2436c8d6107c619243258ae1216a)))) (q (q (ReplayFast.packedGroup 6 0x14842f34185927229c44f285fb14a504c619a8a628127108400740918ea20c74141408f811e024c048800e807f06143c4803f1a6e28ba01fc185031a00fc0988751063a1f5c3cd8ff30f3a25240168a7f02ae073c5ca877d1c0603d41e38e0f07f22f4a0e7ca7f06f21912098c185007e00b450c8257148604c43c48a890f322a4454e8375129205944e4894b064230f477888670c9620ea098c18512921e2401f802d14322a74521837514fe055c0c6875104ea1f5c0988e03039e090431881df079a0c84677413194fe055c0988a4284eb06144a48789007e00b450c8a9d14860dd453f81570626073c098c3e1026220120e7c9490f121df453f85470a92055c00783e1187a112c32483f90c8633645bb8689173106160c6802d14321d4454e8f8d0f9e1f44521830306ea09d40e7818484eb290c50c8d95145d06163a8818d0fa20c64039802d14322a747c68a4306ea0c4c18187cf007e2a243c0877f0b1a380c007814f04ea0f141e68183030e11440e289e714ca18840c285cb2066124213ac3f91f11088e110862a831b00fc419832d0f3a25243c48751005a3cec3928723047a09d453f83d3044615f40c643d394fe003c1e9903117723d521e9c4ed092605441bccfdf14c909d63a8872309821c94110803f005a286454e82cb04e90cb63a8831d04e600fc0168a19153a1f4c7cc82210e4613042c785b304eb03d470789e71a2229cc1bd80e90ecd09ce3cd87d3039f158c3bf403f8ea200fc0e782730f3616bc3e94273807e073c3a88f3b04ea1e245dc8751039e3cec13a879d12921c8c1968273001d0cb61968a7f02a3054432242758fa61b1c35d85ab001e0f3c2404273a2e229fa0e7c7c50632073c82b8a7e839f0c643a8806f039e0de43bf41cf8626003c6688a7e807f00b450c8751153a00fc181831d06320c4c521837504e601cc0e7800f088216ac3e787891b2a28bc5dc827517ba1b4213ac1d9202a47dc1e241cf8ea2073c39242738f3616bc3e741cf805a00fc18e831306321d4411e827304ea2a7450c8a4306ea08841e9878912921f1c0e783d9187a29cc3248d5d0da10f6650c83e317da032c07080e90272279a1e9c77f0f9e158c1bc403f8ea21f4467e87d70b563cec007803f0f3a1e1c1bcc32d0e4500fe3a887d70b561f443c489491e76003c3ce83790e4a073c11e89a3007e053c5328fcd01ae337c0c443798ea21f443be87d70b563cec007879d00360aa45328fcd0c8229fa1aacff3084211da196cf351e890bb64138815056a16548e48ffd0f0d0b2e2708d7c849b426c8644223813247245ee87510499080e0068a7c83bf07a459141618c4a013429540b9840a0014014833b02de36aa033c04d1b9a03fc61081a71845010601a803717da2572018c80b05e6203a00ac39f1689004e2fa86ac80231e3c3fd400f80260054008800f03be265a007c0150026004461c872b0082255c58d85c72046171488f8067244e003c4c9838b002a004c008803111ba22d416040418b8a447c0339227001e264c1c587390b8e408c00980150022010446e88b5006230e4115840704460d5479c87dd065a2c74165880d0e3619842ea819d0f6a404c55985ed107213142e9860912bd003e00a80130022257c05c83210b8a447c03392270e72171c81180b904560b2c1bc800f002a004c00888dd116a00c43f090df1eda1b8c370841302c23174101883c85972dc43d985850e39080e8098067244e171488f80150022004c115837906a6010461c80e3162e240a0b0cf6d1162385462e40b9802a00440098957001e171488f8067244e171c81188dd116a30e4395838502c21f7405c88ed15d640b402983d282c3369c47680b9883a0d9201dc7df0fb61ce4577880921bd003e3ed85c5223e019c91387390b8e408c00a80130022237445a82cb202638542db85b5001e19bc2e8913a801f1c3c2e385c50022004c00a82cb202623ac00785b50b6e447c8118067244e385405c81610fb6010446e803b116a203c17685d31cc20eec1ec82031a5a34bc4768df312ad080e00a8013002200ec020870f0b8e1714165901311d6003c88f9023116a237403392270e721f6c70a85b70b6a203c17685d30776202c3da84450062021c62e89c3116620f4101862112060e3c8958195082d080e020803b0a5a1f9c24b88fb0406398a1ddc61917510bb639c84cb197a1c6c0cd89c28597171488f85c7204616ec0339227088a004c00a80110082237445a803118722b5c5818b171122181c2e989030cc20f64022838f1016203c3da8e670a7a258c68040b98b8e408c03392270b8a447c39c870f002600540088041187233ec4d786610ba2404c5818e9680cf186c0338993002a004c0088c390e5602e400a8013002200c445a88dd0b8a447c033899305730e04160429380ce264c14980150026004461c872b163a203c58d895681730fe4203909080cf171488f801500260044033836f0ab2255a033c4bd07b2171c81180150026004446e88b5006223ac2ac8f1d06420b2c7bc80b911da019c1f58ff3079a153c19d87fd1a6a257c3c482c517aa0ae40b08851101a202c2098669192d0ae67ef854123a5019e1658067097a0f642e3902310160a4e330866505da404a033c5c72046004c00a801100821cac03381610f5218ac4cb4067897a0f642e285c72046) (q (ReplayFast.packedGroup 6 0x12460b68490891f218c7f18ad4855b102c65a40e781ce0a86516824d8fca287a073ca251406247c4ce8961143e1f9c51382a10c92192c3268a23001a28bc1568603070e3bc45698bd510aa212c46188bb091e09345108665169200c429680830376039c7338fbd0d6217742da8bf709fa13fc102804b1cc61352296c8ad0c062acc20b851d838a2d62247c00d145e247c4ce896107f20b04406880f143619843358425084e18fc4288f8f0a8e28aa126c1130fce093424791170496147455e863f0c86396474685cb0bc61cb228ec5e50e59123e24786850d123e3a247c63f0c86123c8218f8f09d61f3408285ee891f041c2f78cbf09d244ba126c99d123e289c0068a250c063bc456988a3070e28bc4b08a291fc6123c31f824d0a3a3e3c0c58065156514760068a2f133a25842bc8547156628ac3358cfa849b289c51486d7001a28947788099012a14741ae8365049a095c1c98347143509363218c4100da0034126821f1d5a45f4082451d944e28a436b8245047e27ac1268f2d0f122442247c99d123e2b4c0068a2f12c219843428689101e2dc43a2800f1566102c7338a1b008a36244f542ad944a288c0068a1f0fce289c3f58a0313a20ab42f885f5222a288407f8b6f1b9e30d4514801d215a130436b851313d609347968caf0f12088484f8364855b280c5128a1f0542288c0068a2f13a214b4326864b0fce289c48f899d12c20ab41f087fd0f2a0ae4569803110160fe4205887315662dc42c38a291c92288407f8dcf0c16445c85642ad9406289450f82a11446003451789d10a5a193432587e7144e247c4ce896114360e54778880f00622b4c5ea83f91b4623441ae819b04420ab46e18a20855b22640188ef10ab21ac45ac85d90fb61f7c5fb820503ea0a542d0873d18890a8650f87e7144e2894501891f133a258415689d1091e28bc1508bbb0a3a28a401689eb0e7e1ffc1f383e91d8e2b4c44185210d5a14b633086651b9e2882290cccb038d14765dd88631a6a3bc47f18da30a0719ac66586ac8543123c3f38a250bea28846e78c3509820a8465691968543445451285f514422dbc5148a270dae2e5c3f586990b760a8428989eb049a3cb465787ff0f1208848b2909f2075123e5dd850314350ab65128a1f0c061fec3f38a2717920ab44ce8ef10f26247c69a8ad30f1228ac50189611446146c6688a2f1bea147455982df00623e3c330866514420f3c083848e8a3b19ac6344067873218540334281897a20620ccc28f145d05360cc819f219500f601e814d0191058e3f5805282bf056448041538cf2337209bc1b1026d023e0a9808e829b0534047415982b2023a082c105011d034e069808e81ab035404740dd82be023a057c0af011d006600c80dc821b00640864017802e058a085c0170215044600b81108427084c14082830ebe0142285c82917de148225ac04d155905fe0bf8175065912a60a791ba88a72eac4a7408d9a760234047415582aa023a1dfc4a919ad004e01885f51ca60efc0b8816900250efe068886910da325c4428e2487570dbc19083a787ce34f43fe43a581fe0eaa1d0c08101061ee2186c1b30ae90646387819085ef3964649858d009a3b7a0bdca0f0a16282a005c7e5001a002c0bd40e58ce606345aa857b1999002e17b80e50c2e002a072c2f700121d5457a83a5001a0394416831d1f5e333c31f86431e762e54603800f0356005217bc0090eaa003417b83a1105a0c7479d830d074e14746678faf0c8618fc6708b9508f206ac00743a7801630c4316430d80120c74416800b0eaa183c3098baf1b650bde006817b81ca3a4a064c0c9011d04060bd83c4807b040401e429b85ee1f4214bc99d12c2021a07bc1dd106211ea030c9f508a60e1c4e68da11b3e0d9c006819513d6107403080f706bd018622989f7001a28046cf8da1032a27ac20e8367070e27346e189f30cca152c1df90270786055c0ae82970a5a27f42bb91a5096a0c6c14d800f131e0e9c030830d0fa515de0068a0119f627ea14bc41d132a43144a487a313fa27e436c84b5052e27ea25ad1a506ba092415543bf8a96114c0068d9f1b4206544f5841d06ce0e1c4e68dc3079a3fcc4f883bf0ff911a63e984690f9d0efe1df854113fa1e2c72543bf8f12003431f86450d421a6c2c883bf0aee1e0c25a857d93fa1e2c4fc45598cca2d240188ccb082e22cc4448cb9038d152e3248bd10a96195c4f8454b9b42367c229800d032a27ac20e902702ae19244fb8a0106ce0e1c4e68dc313e619942fa8073063611c40db86ac8a5b33e480c898e88a736841b38d9f070e20c44e681dd0a5a114c23d831b0a95114e4e681dd0a5615f400785ab0a5a007c2ac8453213115664e681dd0ab115f64e6852d03ba109c23a855988f20b4c2a5cff513e914b60ee852b0a5a003c21380fb08ea11e4169854b0c4a354409c818320060fd22a5c1dd1dde4022296c1dd0b561b4433a89f48a570c54824452196f6314429045278dc61f840f8871a8a431a0400744b78a1a12da25ec6810d06003a24dc5970362003a248c8a105c506960d281a306c9110641c849b15a50fae3c087870ad2152a1f1c39316cd0f662178f9487930f241e181ab08810f4e348800e81af035c04743799d5a0cd6570808e865b0a9c1e44275906235da0e7c4dd094e149a0c6c4e90bd6) (ReplayFast.packedGroup 6 0x163c007452d8afa0e146e587e509f3002421644d594a21e2c52643cf884a109c00743a5803a10b2176c57d05da0df451d42ed8afa1e2c1be8a3e85470a741c1857c853b278c3c589de85330c6c039428f8e9e16a43e742459dca430a073cb710f663e4205acfe309a900a63ab801c8027004c50e824d145a247c4ce8a1f0fce289c39e80e70d3e0cbc515802902ca0fa44a487ff0c92288c668878120ae0a647c78679079d00a61268a2d0026287450f87e7144e1cf405a8a290dae0a3c51781991de2218c073891f133a258442a848f199608345018029098213142658a210c0e30d42f589d1117203843028123024e033427c91d5107900a61268a2d143e0a3c5178961133a247c05a8a290fce289c7788013143a1cf436b8199091e08344318855112a3f8c5b4824500520c941938231107a082c24c8e62848b09345168a1f051e28bc4b0899d123e02d451487e7144e3bc40098a1d0e7a1b5c0cc848f041a280c43180e70d3e017c46a8f2910aa21341b38385070e22e4023861d074a14242fc8a208053287c3f38a27016a28a436b824d145a0a3c51787e10026287439e8b69044225844ce891f1de20664247820d1406039c34f832f1456218c02f88d51e5221644528855112a21b47f18029016e034430285010a121264022883d0612112448a91650f120914485878080530cfc014820b0461091650e824d145a0ce405b80d1022626cc02889eb063a2fea106c36f06423db20ccc7b3163d039e50f87e7144e02d451486d7049a28b40098a1d0e7a247c4ce8961144a039c1b7832117f2083469a8bd503323f8c7b68065192d02d650f87e7144e02d41228a2f232e209c5e4900114560bb47374245816a287c3f38a27002628743fd87ff1792465c3c483cd14561e043bf846b13d631b414e8a0301ce14b4396859309260914276836520560a8c082452d849a28b411089a318ca0c6c4e8839501ed13fe392825d134511ae3a8831d1f1a1f4c4188e02853b09345168a1f06420dbc7b6899d0fce289c778891f016a1fec3c987ff07d22f544b08f43192e2d5c2bc8859114a2eec185885510da2f2451587890efe1e040098a1d0e7a27ac63689b3067e098c0688221016e1cb43f084c109261bb451180af0a021504151829d222a19e460040b5849a28b40098a1d143e1f9c513891f133a25843248a23001a28bc77880b50d3e17fc69a864b01ce2f541b783211eda06047a18c9708d619a44f5853d101511ae4b0899d123e0934516800d145e1a7c073818106420dbc7b687e7144e3bc469a8bd5002628742ff8c971b4615e4334880b0b0e1ebc79d8cbb14563e3c5108689079d060620382b8816b287c1268a2d14460034517891f133a25845128181088a0e0415c80b5005a10f20c0c6491446289450f87e7144e09345168013143a1cf44ce891f065e28ac8b88ef11436060405a846b1406327427f81ff0a5a39541f48d208a5b19248b88a1b030202d42a78f3b1f1e1a8433c8c010a92190c897823d227d13fe49281730ff239542ae86fc88d7091466240b58fce289c778824d145a004c50e873d123e26744f58c6d016a3b1c5ea829787d22ad2122c425084e3e3a0c0c24d145a0d9c1c288b906de27ac5018cc7195a10947c740b58c9209345168013143a1f9c513873d123e25844f58c6d1f4e06043fc8343067602d47d14181849a28b448f89611e5a378c3ee8f23092e0cfc06080cb08d62742009c01303021d3c5144181849a004c387801d1445004e1268611002628a45168a270302091434f828f145e28844ce89611c2a3f8c27f8a1b22ca0e0415687ff052e211c29688a511ca218c3278ef1098513fe27f8245802628a412281988303004c514828f145e0604122c611144e09345168a2501ce247c4ce896110c63f8c697806515663bc49164181851e28bc1268a2d0c1a09141a284ff087a3594330818089ff184427f457783ba20c400a44ff802628a427f8a26848b091450144ff8b6220c42b98db10f9d0916122867314450916306801314520a3c517824d145a2fac2f385e90982136c08381051f1e091427f87310c22289a27fc9af145645f40ff91390f121c2457e8a2680272d7400943a981c22fb2009c01309fe15dc418857b0b62075450f86191dde1b4c3248fcd03661ffc18d8bc2802713fc2bb8a2514420934516828f145e11143088cb70cca0d144ce8961193a1c94165836f04422b1c1d4801301ea31b419f458d904e30a4800894e8aef0d1464e828f049a28b450d8375068a10f468244ff9442280c073857709fe287c3f38a270d3e0934516891f133a2d944f5873f065e28ac418857b04ba3f346b345858336203a2bdc5b1106210a44a7457781ce186450f455f80d6199474e82ad192d15660ee839508f115563b28ca08a971cf46b044ff8c2213fc5148a03049a28b450d828f145e0e040168a27143627ac6369165055a1cfc48f899d12c20cec1a18efb0fbe032c79686f9092e157c50f82b917763bc4204864902e22f542e58c970be22d1a27fc24d145a286c1478a2f0702039c34f84ff0c221ce451386d718260ab4296c73904ae26744b08a2718da1b5c6248c330df2325c2af88df07c22eec1a181710c9d13fe1268a2d14360a3c5178381123e26744b08a1f0fce289c1f086d70e621ffc7788fe318260ab426ac555091d))) (q (q (ReplayFast.packedGroup 6 0xd941ae82df01c2174c07f83670e5e1d343a8829d1b9615f43028045201e14240938e670ab62d5c0b4414781e603bc27584c1005e051c67a800f06ca0d7416f80e10ba603fc1b3872f0e9a1d4414e8dcb0afa1814022900f0a122d3440781270ab6064c0b4c1690b8d051e07780f3020e0d94390824306be0254275802f09ea051c0d5c39708361fbc25c414781de13a4275880f0cc2051c2b8842c828f372c079810706ca090c2be802f06be0d9c4078661169a08840c58807028e32b414e8c6518da18440ca4147a36e430c5b987f90ac2051a079c0ef09d60fe480f91b70496003c21d84311ae203cc3a887210afa0a8c1ad8305048a1fe422540f381de407c275824b001e10ec6b881ab086206cc08383f909d200bc27a8725048609242be80af0192032c0798595097206ec41940f3820e062c2e683450d3e3aac20d829d1b96403c0798875169a203c4738670849703bc80f83f905be092c21c842f1ae21c941adc751054646dc5b98245169a1fe42b080df0b8d06ee005824c81df03bc2ca81bb0bde3a3c1abc67b0cfe003a0ddc0ef0b2a304408381051d1e003c7738543085903be0778fbb1b9503be07781258ea22aaa077c02f0bfe04948db857d054603bc07080ff1ba20a72092cc11005e03bc070810701fe041414e8ba5005a1cb4747872f0e9a15f4151822106b20d6c0078dcb008a15e43028269024a049c18181b702d211e42388831104e0f342ca8d710ffe06ec2b086a5034700c42e340ef8bde3a3c315842c805f135416584d5005e13746be402f89aa1d3c077802f0c52003a017c02d005e013c14e874f06ae0e746e583bb0bd600b4151857d0e9e068c1e3878b12fe28aa1e3c59505da17f430b85ec873b170c126800b0b290d5e3a78c0f061b10c40af41a3831617ac176802d054615f425590c30ac21fe48db8b2f1bb610043368b73028f112c18285c6805f00bc0a3874f181e068c1af8365072a092c0078e93085a035489780c8834717ac176874f07f20f3c1ce8595034610ec5a48d70834723843934147828e312c1af41478e9e303c0a383650496057c007414786ae1c9a077c4d5005e00b4151857d0e9e1e24260814701de16c40d18dcb061a0e541ce8cbf06ca092c00787cf0fa6209418f8d7105920b4c22f8159078d117e8db83e108be1e2c6f28a2a88bf46dc4be893b1372442c160439d8c4a16c43a7878908be10c41ce445f9cf2003a1cec1d303660e72186c4c101de18942d8802f0e9e0d7c1b083cf11c20c340e98431073b35ac36641a390560e7470d40ef805e17ac176802d0afa1d3c2ca80ef073a0d7c005857508620932077c59502260d146e585f5085a00346b885bb169232e42ee85d7006a02f422f819b01de16d4439886b107203441a54147898213542f582ed005a0a8c2be829d034616542fb85e31b962c44216800d1ae216ec65c85dd0bae184c8ad8035017a1f6c2da87950f261cfc0a3805f12321be22f1c5950fca002c2f1824c8347068c33085b1005e1d3c3c487cf104a35c440783f906ca10b41258679001d068e2d8802d009e00bc151874f0f12068c3e787d310620c0c8db90db0c32188c1fc8fbe8c47113c21681b70ca21b320d1c5b10c4620ac3f28638805f17ac176874f0f1235f426084e109ba18c414e802f0346372c68786368c733c3c5d186ca8c6f0b5c637842c834703842fe842d0bba00343308d71034616ea318c0fb0fee3c9a0d1c5b10e9e436c21686190ca21b340d187f7230e2ca21ddc3bb21b517ae3a784e3181e17ac58790da8c5f11743e943b38f161e4c4c289c112860ecc515462d8c5e1e2c4c289c1152618b4515462f92fa26e45458a270c5b3814420417d954e05f2315c6890d0a003a005c42d00161a7c00681948c3731ac545400b801610b22f6c9b9151a1e3c49d87910b2a32e45ea87890c2613ec2f68d710b36209c3e746178cca29dc0068d708c272a343c78791137224ec65c805f17aa23542f685a116ae12aa2f6c9b912fa2a3435881bb085a00346b885051809043e08782ed0f1217542f28dcb0b6213542fc85af0b3620c4546878f137224ec7c687d10afa354418d874300e605940fe88bb21b634e432e8045053a18742de81b1037917564188f7f0ba917963f290da8bc7143c216410f8f1220c42f684eb0baa07542f286110bc61b3c86d810f1f9918462f4841b0c0e1fa22f6c7890bca179c30390da8bd72e9408245e5906219ec33f85d5801e0c543e845d389d213ac08387f70209174679d800e81f313a427580f88a0317e42dd8595101e00c46fa8dc71c4232e42e344fb8bf216ec2ca915b1972371c2808df509f516562ca8a808a0316ec2fc856122b6202c32684fb01062d5c3d78b4716b2131c4a18a8d0b6e17743ca873d10aa21144db850110ea221c08c86f30a42180407744fb8bf2202c018880f0b8e34b466582ad082a066c3588d8d0bba32f427e84fb0ba22a3449d8a3b1516289c3c881fd15a6026c44a88a31db615f22e8c78b0f2a250c86045c78b8a2a343ca8dd48b8b1e443c58b3e8a7320c42d5907f0cea3b4c29c85c48b77173433285ba8b8b01cc7fa82748b7741942cac78b150916463128eee8af71e2c3ca89c1091e2a4a296c66f1f8d0bb6537878b14d50a8e2be82ed05461e241b583851b1a372c416852d0e9a32b43e78d290e46) (ReplayFast.packedGroup 6 0x26cc13482290f9e0b142cd85af0b56379c039800f0de605940c58b3e844f20c43c487d082a716c470941478016186a087c3a50fb103961e683211ae21a7c5c481930b5e3fcc077840d0ffe249419e8ecb058a05c47b0405b90621fac0058789074a3e3200ac83121b600548fd810f037a0c6c324805b17a244c202dc00b0fd61e2402d401583ba20c43f5800b0f12051c25e83150856005407241478f12002c41881dd21b618743f5814702a61b540ddced31f99054e30e88310b5e16c42d587691aa21f4418d831500e6003c0d885bc828f35c441881dd0cc2305400a410f9f9a06f2072d1cd0b62016e3b487d0805f1f946e5400b80b6372c0a3805b1b961d340178d8d094a35c4206800b0b2a039414e8af51f8246da072c05b1b960ec43a6802f1b1a169c176860f01ca10b2005c05b0016372a02dc05b0955033e4128ca300ff12f440a405b80b646dc0178d8d06ea24d45b9805b005e24d48db8d8d163a2d341ba819300fe171c0ce8be480ff016c0178935101a46dc6c682f11bd901f669a85c680b701fc0c5805b005e3634387878900fa16544188f8d0f9e1f44151810f0b5e0c6c3c58073130a27046288d71035631641fc840d01de3fcc573407d89561a7c03f802f0f12201c216807d0c92436c0a980ef019e0bb43448abd037611ac3504153812a11140ae86430c56054c176407d885a1a7c03f82270ffe01f41e6842110a5089e03f809700b600bc6c6878905460dec18e829d0fa603d470185b30ada1a8203fc42d0f12016c2ea802f001a01fc07780cf05da00346b881bb0e4613ac2e8407d805e36340778329081a1654387807c837700bc6c680ef065210342ca870f054601f67a1807c819f35c42ca8b8b1b1901fe006878900b617540178d8d00fe107c0078579175e0bb406784d50b5218bc147407f801a1e2402d85d5088a00bc0a982ed00fe0f147f984690b5a380c2b6864482a736341b78d710b2a064c2dd85f5180a2e9c65b8cb9006201046d485c710a2161c5468cbb0f2a368a067cd710b761654280864d034501fe5d280dd175e1fda02dc02f1b1a064c3a882a300b610b40068d71035606ec0a989c1044e19840178d8d0ea20a8c216800d1ae206ac067870f031601fc20684bb01dd054e1138661005e36343a882a3085a00346b881ab019e1fac0c9878b048a062c69385c70cd219b43d7859505da1d6441881d502a614a423a80fd075909160178d8d0ea20a8c02d842d001a35c40d581930377003c2bc81bb0489089e0178d8d0ea20a8c216800d1ae206ac0c9880b101e105411387910f161ebc6938b3e844f00bc6c6842d001a35c43a882a300b6203c20a880b03561c3c4c289c1044e003c2bc8bb6844f10b40068d71005e36343a88d5f01de033c3f5815d16a6472a0d1c1931a5e068a067c05b019e0ad40178d8d1ae210840078579044e0fe40dd8193101a1ec469385c4844f1d44151805b019e0ad46b88421001e0fe40dd802f1b1a1c3c4e081ab00fd06ee0178d8d0f1232dc69782ed085a1654275853883570c847a140cf87f21d442be82a300b600bc6c6870f01de033c4c289c103562d4411384a518b235c20d5c18b094a110a067cd8d01de064c255832907f2201c221818b1d962d347a183db0b8901f65a6880f032619ac2e380551d42033c03f405b85be1d3c26a87510afa1cbc22287eb005e36340c98789094a35c402d82ed0376198421681ab0b2a19ac03e82459a4e171a0d5c0950132446c2d781ab095a33342a685e90d8218fa0ddc7510e5e12946b882df0e9e13542be84450fd600bc6c681930f12203c6af8415002606ac2ca85ff197201f42e341ab862a20c488d85af05d23fcc0ee83ad1b5d03be51580cf8f16289a03fc98518b101f62ff807900fe19a4580880b0a7a1ebc3ca8a8c80b71d4415182df0e9e13542be802f1b1a064c3c484fb196e446c2d78d270b8e19b441883151abe202c74887af053a28ac0ee82e8805f1e2401780ef05da12946b8805b005a0a8c2f28dcb0bf213ec03e818b0cde203c0cd85dd085a130429c8e8f001d01f603e802f01de016c01682a30afa111417684a51ae20d140c985f90e8613ec6548ebd019e06ec2e383e903561ffc33083d51666203a0ddc7eb098e19b45a68ea900a6105c43a88ae819f1d0c2fc8193008a033c2e384c716ae1422067c3e9019e1ffc0b68b9e80fb00bc077805b005a0a8c2be82ed094a35c42f28dcb0bf201f427d80310cc206ae41883e90ffe436c324816d02e206f45cf829c80fb021403e8077088a0bb41a281930e8613ec41880310cc210b46fc8025058a082c5ea8a8d0a0a20341fc8db505ca0bbc5138269008a0a7475b81dd0a51016e07782ed094a35c401791b7005a15f415185e500b6372a0c9c7930f1e2a3202dc2ad09f61a7c3a185f9177637f42b081930812016c7c18b010fbe3cac1ee8fce80b72eec2b087431bfa3af41f08c970b8e22dc467805b183e05b4794820b08a2097c69c4193977615845b990e5169a20343d885c682d3165c2c9863e828f093421680f38fca143a077c4ab01de13a40798169020e0d94121857d0e4232fc1af8095028e13ac260802f09ea06ac083836504420d7c1b387891b96064c14e8cad236e0f84029815f165d064e3a18605008a09a47d5850882d3051c07980ef09d613040178cf5001e)) (q (ReplayFast.packedGroup 6 0x5602d903905fa003a005c7eb00160e9403e84d5029616542d88015236e051c0058c990f1202ec2be82a31e8e04cc07382290816332c7d4844e826702ec151807d09aa052c2ca85b1002a46dc3c483e50ffe05b47d48450817704cc05d414b828e00548db8fb903260194684920f0b8d02ee0a38015236e3ee40058c991712064c0a58731151a26e483e87911f6633ec630840b01762f542e38eeb11321604135871e817701f426a8015236e064c5c4814702961cc4546879112fa26e47dc8cfb242216542d8866107ca1ffc86d86490c321b342168b29017647da0a5c257002a46dc0058c99028e039c9038fb91712064c1f08bbb1fa20ae420585c7192e017424841179e4e04fa077c67b2071039633f8b24817701f426a85b1009a14c425384af01ca0e6405d80d901aa01cc11d831916b5039600a800b20fa24d440640bb80fa135402685b1096207645af807280f701d403d80ba80fb12946b884f5001617946e5817d002a46dc0a38c991712481c03e80750177102c15c407d828e00548db85e51b9612946b88fb909ea002c0be8c990332481c03e85cd0326171c02a83e50ffe436c326842d0b2a21043398607029637340d181bf053901f62528d7100fa13d400585e51b9605f400a91b7028e32645c4819305da17e42658eb30fc2385483a8527016a421c4d782ad18b62acc05d88cb107214dc24c848c80fb01f425540b58e360bc438b407d801632640a385e51b9613d40be8015236e02d49038b89032606640778fb901ca1ffc16383e50b8e01d42058245101e01f43309211053a3aac2ca40e58bca372c27a800b02fa02d407287f90382045c326846f0f161e54305807d053907062f28dcb028e13d4005817d193200548db80b5033210b43fc8fb901de481c2e6859515e20a741c681bf1fa2210406fc40b01bd02d627a800b0bca372c0be8015236e051c64c8b8905da17e426585b50b6e10b40069075240e2e0c38d8d7105e2355c0cc82ad0f2a157c4e1848f18ba141c1f2884d0ffe011c1c680b481cb039425580ef802a46dc2f28dcb09ea002c0be8d8d06ea1f7c0a38c99032624d40cc8b871eda3d0c5b983711ba9039607287f90b9a068c0e084ab01de00548db85e51b9613d4005817d1932051c0cc885b08023c6c06f862c838313d400585e5002a068c07286490f1212946b8842d003a42243308673215a06fc419829b085e0a7407f8364837f17946e58605002a46dc3fc84f5001605f47e88c99028e481c5c4819910161ea483e880f0f2a102c03e80b5037e05c45ce41a38bca372c099c015070246da072c7ff002a438a03ec14709ea002c2f28dcb02fa326400a91b7071a066490386051712064c4e08a8d15a6123c7f188a3081606e44078e77089d005600a8dcb001613e40178015894a04cc0728589028e00542ca800b032635c403e8d5681cb04cc0058c99028e039455380150b2a13540c98717099212946b8811700fb3f8c335807c826712940a380e5154e13540058c991ae206640a380e5154e00542ca84d50bfe32e46b88117001632649038b890af604cc14e814701ca00542ca84d5101e34bc1fc819b1b1a32f41ca8dc305d904ce0058c99028e039455380150b2a13542ff92070fd62e243c481330f16097c2528d71038232e4407857b03460fe41d98ccb1b1a1ac453d859b003a11a43e787d307860c6c18a846d13060aaa0e0c14701ca2a9c00a859509aa17fc09984a51ae21e2c12f800b1932481c3f58b890f1219ac216857b003a19340e087ff0d6605bc2cd87d3063a15f41518b9c84bf051c0058c99033235c40068a7a8267051c0728aa7002a165426a84ab022f2a343c889b9028e002c64c8b890326066483e8bfd135e33ec7d982ef098a3bac4d58ea1022d039600a8595028e002c64c84f5094a35c407281330e622a344be89b91aae019467d8fb30cd6097c14e8d4d06920bbc175871f090e1dea1a4c1930b8e325c3268f3684bf00542ca84a51ae2051c0998731151a33ec335806500163d1c39780e505da064c0a98acd04a6363469a8f430b89092e06a813e82d7136c25382ae82a718540268513184e07446e68d97001d04ce2528d7109ea00542ca8445028e002c64c8b890326481c0328133151a26e43c88cfb17fa3ecc4d7866b05de3bac4238ea1118e0d245994133802a16542528d71028e019427a8b8903261e2c3ca89c102a604cc665848f0c9a05ac3ff4153802a16542528d71028e019407282ed00162e24301829d1a6a15ec6968d2f01de317c6c641339fc60194099866b091e325c32688cf242904ce65c813281cb12946b884f5002a16540a3800b19322e240c985f50b76039465c8c13006230146d485c720fa332c3ca8133961a1ac2072c015094a35c42dd81470e6204ca02dc68f07a500563c4800b106200542d887eb0495005626a84a5002a0c7402d866109aa12946b8880f07f20054418878921321af423b847906ce0e4c0728d8c80b7129402d410f90620c740a9405b90621fac005878900b6005426a85b104be0c6c087425f80b6005426a8831044e436a125c42d003a1f3a122c79119f63ecc77589ae8453002c64c8147240e2e240c985c70af63f4c54642279f9a3cf200ac00b1e8e0a8c64c8d71028e039c2be8015053a20c43f581930f1213d430280450ed2089c181831b062a) (ReplayFast.packedGroup 6 0x945f886ef22d61f8444f85b70b6a210a087c10f028a05a41eb87ff0006095c69b856101660b14012807d0646276c53a83871a56389c4228855029a21fc4468bf104cd05a6087814502d21b9c3f3800304ae34dc1eb87ff0ac202cc162802500fa0c8c52d89d7032634d41c38e2703fa2114446887f04cf083c696826683270f5c4eb83871c4e05320b4c10f1a6e00bc3b581450006095c1eb87ff0ac202cc162802500fa0c8c0b49151067a0f54422885903da21bc44f87e1032602dc0a641698452043c69b878907ae1ffc324802f20321dac0a2800306e20c742b080b3058a00940ff807d06460e4c141823b015e05344aa89dd13be34d410286ef10aa20f43f085b513b204140b4414d9a6e0f5c3ff856101660b14012807d06460e1c695884510b2395447a887f113e08148b58d2d02910516114810f1a6e0f5c3ff856101660b143c4802503fe0f4c03e832314fa2a1c1bd8d3514c6216444f814513fe07b418e87e1029a285c1c9828b0506014411d8e39151e372c1028bf1203245ac0578292829b02cc0128d3707ae1ffc2b082c500fa211443f82290762330c05f8149029a357a0b1c39305e1051612b8194821f106c08782290166082c717410f8452106c4f2816307b60ec44ff810f142e0db40a2410f90620e4c087414587ae0c8c11480b3083627946958e2714c6285c661840d15b607ac15b814514fa11b443e8f79029111b64c48025111a20f410786db0fc22ca42da867314e1106e0b183db0d3e0f5c1d887ff0772106c21fc3d50821106e418836722a2043c030441180fa02cc01283d70ffe34dc2b082c51d990ee60598d37058a0f5c3ff8561004a01f41c2917282c71a7c059802500fa0f5c19184111a6e1ffc2b082c507723f740b1838507aa3b2c47a43b984520ee44e6837113b51046059822908350f6e34f80b3045210441ed841b94fa0dee1bd8371220a2a3a1edc2291a6e106c1ed43b9816634dc16283d70ffe1584012807d06460ee220dc78906f6334401744118b5620c469b87890f9d0f6e0598d37058a0f5c3ff8561004a01f419189db07730e1c72e4341827204f43128d50821f0c741e7847908360754087800f00a2310a090c5ab0fad02ce19183d70682008c03e8d370ffe15840b881210dce1044059884511ea21fc3f0877107b50aee1c2806106de11b2059c32307ae0d0469b82bb077202cc73e81970ffe05c4645843f070e36ea236ca0f140a15dc8a8445f863a110e4188558887f08a453187e702411046090832307ae0d043ff81711a6e322c114807d016e10fc15d8e7d0772065c0a4887d10da104221fc0b702e21584011884510de104606883871d89103e08280c882430c8c1eb83410ffe05c469b85610f12008c64583d3045201f40178121016e103c068838706da0dfc1c18989153a2a3c50b8a4113fe3bc40168a9505260edc6da80651ca90a4e422887f0c92051472a814914fa1a7c0c590190c8637fc76183a3052604144d3440f87ae1ffc69b856107a601f4191886910de21e44228ef1057639f454881f3877210440a4412186460f5c1a087ff02e234dc2b08023191608a403e87e102420e1c0668989151e3c8c786412186461f8469b802f0ed60f5c1a087ff02e215840118c8b07a608a403e81f3151e25f454888f5070a2b3415d8e7d00c200b41dc8a8b01661b8c370883f108621fc44f812083e70f5c3ff81711a6e1584011807d06463bc4422885910de227c0c94121881e10440f9812088573b3c56d43d387a610aa21dc75d0fa110ae0068a3707ae1ffc69b856102121a7c006822900fa0c8c53e838117b62c4c564441b88e6413c15943dd8dae29aa1e9c10900ff209403f4109821200345798a5882130034114807d07ae0c8c53e893314ea3f7469a8d370ffe3bc45f8856115a6216442a88a3113e21b40848827146e0e0419e8347032504263738d37005e1e2440b83f9021108a63f2822883db0b1480d81ec845329641e9822887b70ed41dc81971bd50f4e3f283d314b200241eb83b11a6e1e2471f86e708de20b43a684ff0f010f4e5198abf08021e2456d828d1c7e1b9c3c0802e85f71f940048a5885c32eec200909502ce2afc2b080030d3e193a03ec9a900fa1f944e2407d814602841eb807d13420e04228407d80b2015403b807900ae01d41d98b3f064626a469b83d70ffe192403e87891fba26541e989b51362144466882e10526427c3c0828d05f60ed45d8840d13310b864da80a1014a0f5c350854107b626b433282e087b702541d8862b1802190c03681451882330c0b4899887a71fac4188f8d078f0dc44d8407f9e4a01fa1ddc7511f190ece3f389a8874b0dbc4cc41ed8dde07b21cec00d12e90e5e241848485d30ba4007438d9cda28041c28a9c86f71d1c00e40a79f2e10fc007842104fa029a1b8c75100390d6e3ab8b64869309f40da42fd8d420e8c31f42f184860a0a0a8c187030605442a480c885db46948ca835e854719440ae9188853b055485341698726269c1af862b079e05a42f7429b82661e02136c1d506a909ae1e18431085e003a12fc099012a1a72122c5970e4d06e620581b9167508a63f2826c838303642e541bf8cca12ca0d1c00d1485064e06880051e11052e26585fb1975051e2658a308267189c6e487d2817734bc428402fa1b600bc03ec00b0955))))) (q (q (q (ReplayFast.packedGroup 6 0xcd2063c83108ee1f5c0ea810e814b01f41108043133205a4052408f82d201f411080431332023c052c99d0c3e1442047c16900fa08840218999013e01f4047804319b2302c12a408f818e01f41108043133205a4047899d0c3e2d444e483f919e5023e00489950ea20c74139872300fa08f41208e9b1fe601cc05289b5032e26b45d29017011e10840e681030691029641881db0fae0d54087409f87f2418203ec009132a01f43a8872500fb027c0f9814b134a01f43028991135217c40b180a51369043e2d5800e814b00244ca839f03ba0c7407b80a11fe6043a050c65b1db1027e0a589a500fa18144c88163136a010c4cc83f9001226542bb89a1080e0fec4e480cf133901f60a589a500ea01dc02b807900aa01644dd873702c626d40218999032601f44e480cf133a027c1fc83fb0142268204fc0431332058c4da807d1392033c4ce832903da26b433e814b134a1cdc052809f02d214242608c8106a101f60a589a50e6e07b44d68163136a00244ca807900ee01d402c805500ae07ac4d0883101420fe47d989c102523e343cc807d167d04a633989b08143052c0b48edd092e2694052809f0a1213040f689ad02c626d40218999001226540508577063a20c44c8805102520a1406581ff124a0f344d484770c0e179c35a85ca83271fac0c941ed829626942fc85cd013e01e403b807500b20154052805703da2cfc39e898b171e14220f6c14b134a17e40048995013e02940f685090e6e41044de41ed8012265426084cb0e5226f20b1c197029626942ff8da90cc2058c03ec9ad029626940b4809f0142029439e8509135213042f3860b00fa17ba0cbc5f5032d052e0a580c683d7010c4cc840703d9028e021899902d2028c050844f1b2a0fe4203899d139220946518280829700244ca8167132205a404f80a10296038409381eb0ae626d20a5c009132a059c4c880a1014a07f44da81eb0d62052c33089ad1d1626a20fec0090ae626520b3c31d02cd07ce4d081ed82d248aa0f5c009132a0c742ff8603134a26440b3c39f16b5054e04780728297010c4cc8169013e02840a540438086031e4d0816902cd01f607080c68087054c4e4807d136a010c20e810e808700244ca8393106200244ca8043133a0c7423983cd1fe61ff42d7863a82a701f44da8009132a20a41fe84bd1eae043e002899c80fb00244ca839302d2027c050810f1322180c03e899d0d2e049a087c0a1014a054c08789c903d61ac20cbcda90cca14420b4c16906de26641c38991032e26d408789c903da07ae0f589a883db065c4da838713220dbc4cc8da902a700244ca85ff02a61d944d24153801226542fa85ff135a054c4d241eb8cc219947114197874a065c1c3899083cb1d745b64197870226843f58009132a0c744188577079e0f1c0904193803a26c20b4c3811341029e18b823b228d002600489c5070a01d403b805700f2015402c80a7137600244e2873904ae0ecc654416787c23f42004c0a70fca00244d840a780ae01e402c807700aa01d40538dd51c8227140348163876626e20a6c02f0ff5052e0748126821f201c28840a78296043c12b816702c605344dc87990e1a1f9c77287230c4e1dfc55881fb0aca12dc7a287d30266029c18d82a882c7059c0a5810f04ae01e403b807500b2015402b81630f321c343f38723156212dc234813282cf015c02c807500ee01e402a814902c72cfc0a6c14d0442082c051809f04c209941be838507061d044d089c513223dac4d2414b84ae08640a5821f05b21e020a6c10f0e49052e12b821902931e643c0410f8766390490e89c4817f3c9c06440b3899603a41b68bed1966397c0a5859f130d00161e98053000a0f5c191838d067a1ffc0b88168800b043c12b80b3004a01f41eb83231a6e1ffc1628561108a07b443f87e1029a02fc00281eb057d051630c8eee821f0f4c0298229153a0f5c19187ff1d42059c1ea8a89076e0e1c8bb86b907f2117c4f34053828a043c1eb80530ffe368421f8002828b043c1eb822900a61ffc69b80b306460ec412b814902ce0f541db90f906ce0e1c857838107f207ac4e98a3312ca370c51a81450fce442a0a4cd3707ae1ffc2b080b3058a009403e8323108a07b443f8148829b02cc56d81eb017d043e11480531a6e0f5c3ff856101660b14012807d064629042008adb212a07ac0b38859108a23cc471810f0fc202fc12b82e0821f0b1437787710f2d014e021810f01660f5c3ff814d00a62b6c0f5816304ae05a605980251a6e0f5c3ff8561058a01f41e98ecd0329058e69b83d70ffe1584059802500fa0c8c0f680bf0fc1014e05980251a6e0f5c3ff8561058a01f40878043029a2114454886f0452044c2228323081a014c0f6839110ed053611483d706460ec40b2864d02ce0f5454383b706ce20c40ee83f9060d010e0878445016607fc11483d7064634dc3ff8789058a15840a6864d02ce0f541dc83b721f20d9c03083f903d60c7415d844312f229d41b88dc305162ef40b18a690086292c55481e5028a2a04107870d111e125c46983ee829b34dc1eb87ff0ac202cc162802500fa0c8c422887f0822000c12b81ed02931f8405f800503d607cc1da40bf816634dc16283d70ffe158403e802510b2227c42a888d108a21fc191820f17e245ac05f81490102065c2154145858a) (q (ReplayFast.packedGroup 6 0x1fac02185f5154202740f487eb1a222aa402685f10eca05bc18880f482df010c2fa81e915521fac6888765042e2a04026816f03fe059c1108aa115061b5c3988ce715062a0441a82ae83d3010c2fa8f9b147106860148a7482df1d9418c828a813b3f7c53a40438fd634445508aa90be202740898a0b14d20c841b787e7008627cc535824f03d2082c492816f040e0f840d041e994d629b41ad822b087d068651a873f125e1d3c392858d044229cc1318df9097e0c2c062c10f1149010e505832106de0ddc02180cb1e5628d419f81ff0eca0312021c7e714d6172c32481a114da2f24537804d0eca0abc4cd84c109e632bc00d8221008607a20d0c757055e13740d0872486ef172424b87e714d60ddc536835b0e623f8437c81ff085110fe1b7873106421c6c826834f17da34c42c3819b1a9e10ae43a816888531e2450587e7005e07a420dc6c90f0107a63b2804d06de24bc0b381e9146a0c0c1f0803508a2112c53981b707f2207c09a8d9705ad0dde2538f990343090411e8757009a0c440078dd702760684064431189c216a4297424f983a27ca04ec7eb1542344455485f1013a27cc1c287e714d61cfc1058005144247e45378289146a0e54656841d1fde302c66c800f0596093a144c3e106863bec06586f9092e3e72053c399027e3c7c0538f26813b0274533412d809a0e640f1800f047e0a2418882f9025a3c7a04ec7eb1a222aa40268399154217c420d80291886078c04e800f049703ec25a41e3809a0e640f180731336129c1bb823b1e4e092a1bbc28705a20a220f1c4af0b4a14c204ec7eb155200a42f88aa11a22106c0268399013a003c1bb81e2813b1fac688800d14e62a84497809d03a2288451a84010571106e32c80d9082205d40e586431bfe0e8a208c39909610ff63308d9b14b2276c6e78a0c87df1d3c02c901c84db42642d585af04da003a1eecec707b705443fd43d7941a0f5651b893305e10f1e3f38a588773026404a83a2876f05a444a82308767074c6eb813a874b017c45f439d9192028a1acc35901910e2e5d78d29001d0dee06c8188840f081c1f3892486e315740a841fb858605460b981ec826f2a641b78a14813b015400d815d012a04dc0a884211eea02744944151826e015400d87e702ba01bc0d98643165619240a6406f82ba025478183c5125205441fb405582ba003403781fb0c86429c3248f03053e10845e8805485472a74548904d152d07ee03781b30362027685083710d4101be3f280970ae206cc85086a102ba0f2c0af81fb208a09f415180970a9a217c2b1856900de119423087d480df025c2a6885f0d12158c2b4806f06f602742e5863307161454396438d9b0e2a6c54891f914010dee04b854d10be158c2b481b1034e1a241c6837b02710e3604b854d10be158c2b481b1034e1a242e0814106f70dec1c5c01d08d10dee39687250a3213b21b8c15d078a3c0c2a091bb02a201ca101c20320d90dae6cf89ff06d6285a1b4ca79178229221adc3dd14d90d560c980a281673fcc2394009801202ca0c0c00911e900d601a800903010d460048efe869300d40048e72817700d400480ba866b00d40048b32865f002401a848e8647002401a84408173002405c4307801200d471a42b9801200d415c42f1806a002443042e780120cba0f3c0350012079a170c009202107be00481ee858300d45fb42bf806a0da20adc00902b50aee01a82e6856f00d43a242a9801200d44204293801200d4908426b801200d42834267801200d462c4265801200d41604261806a3c8a126c03500121412114c0350012377a10fc0091395086601a8f3283fb00244e341f3806a38320f6c0091ca907ae01a80091b45073601a80091cc906fe01a8838832f00d441e4193806a2b3a0c8c03500122aca0b4c035001231720b1c009006a325a0a5c0350012211a09ec0350012215a043c0350012021a094c0091089043e004885880bf002402f40f380122152052c00915a5028e0048bd4813f00244e1408f801200d4428407d947206fc51a40779b0a374c4fc40758eae114a020c1d101fa04f201cc035006232e42cc403783ba164201ac035006e38ec4c4803913020e141b7895906b6257201ac96d0fce00d40478958806f010401b89590072260471d898906de00b44ae4041806e00d44ac40379c7626241c289690e8625b43f38ebc806b00d44b28039130200144b0809b008100d671d898900ea257401b80351f86101c03b407580fa01d44ac408f9c76023c4c440759c7626241c58075011f25f439f8ebc80fb00e4016898080f30e645b14077873a263201cc97512da06444c4803700721f9c657897c80eb1f9c4b640598e9e10a202bc2a7053e05640a7853f00e5015604a809704d60f22025c7e5045209340798a588087242c3f88780804300240108e2d009500ce004802100662b52004c0091c822712004c05700b201d403b807900aa0ecc59f80430e7a269439889bd001226d40cb89ad09c61cbc391400980ae016403a807700f201541d98b3f00861cf44d28009132a028c2b989a0808701f411081690086266404f807d0442015c02c807500ee01e402a808f1baa14445fe89bd03d62684052805700b201d403b807900aa0ecc59f8bc90c922fc41e68009132a1d4403e823d04820c744d880c7136a065c4d68ba50c56) (ReplayFast.packedGroup 6 0x17543e787d103aa16bc18d847500e600147048a22848b20341758348835f01fc418839b04961e8c0ed8477035e29fc3e087c7062a1e243b580050ff6288c32486d10cc233ec53c83c304fa350c0078ce90489092e34f8a770766092c52483db065629ea1edc07f14ee0014511839b07b6054e1e18cf902a61dfa1edc07f07660e6c77888310d3e24cc3c489490ffa1fec0ed8477063a27d41dccec702a1092e1d9839b005220c403f869f126616c42b989f5041600148fc8a2314f63b1c778824b077211dc181826307e21e241ed8efc87e333e43e783c30e9e29e41158a0d204e0fae02b877e877316c441881db03aa25240078ed300e614ec5a5424b90620c5454f824b21310ece61f8a7d0e7a1cfc524857313e90e6e1cd85af1fe60bea1cdc3cd1f620f34014883100fe1a7c49987cf0faa0c74233831513ea0a0453f87ff000a192451186d10daa3fcc33083570be2153c533839b14ee082c778839d983e07b21cdcc3f14fa203c39789330eb61d1c5248a7906d232f470f8b7109961f6c2db819b013e1c6a0a9c3c500af0a9414f8057001e14ec2a2815286b70a9414f8c3f14fa062c106800f141a14ec2a2815323cd0d263ba87770dca154c2c0839d0a6901fe014807f0b56024c17d407f906230fc53e807f14fe0d6c1fc869f21321e243fd86491a7e2034407841d0cc2283436883211eda320c69881dd1a8e0d22049c41f01250d6e1ad82f90b56003c21082fa86b70d6c17c837d897a0dde75c8a7e86b70c6c22d845d0da23f3452c432b8db229dc5fc893314f605345f881fb18890bf661f8a7d0e7e2bca125c1db129105fe6708be680e31b5c073832e80530d9c61f8a7d07020e141b7838713ea276c52c832b141a28dc03886210052092c0bf412d8c4200a4125812c82ff18843b2817e849707441254071941a28dc17e8a75187e29f45248a0d146e00145118b8d14ce0d6c53f8d9d1692019465e803100e10d6e20e8cf2865730fc53e838713b60dbc506838513ea0e0451b8005144610742bb43238dee0cdc3fe430586ae3aaa17eca7901360bee0028a2285ef0c7407b42bf922a0cac1a742bd91420c22157c73115e50a7653b8fa714921b6c37c847f14ce16d42f886190c42115c6bd86611b3a0d1461f8a7d0a3624745ed8a22850f296477889331df60d0c19d87ff0ffa032c3ef8321064a19242b08a0d03da028c34f8193053a1be4143847f14ce175c330891d1b390a7661f8a7d0e7e1cc44fa802d14f10a1e37c8fa7092e3d6c5244139873e034c09c421b809a0a1410d823d001e03541d942558a0637d419a40398a0600e2127c7371875091e36b8b69016a0eda10ec4990de9063e202818f089908461f2919081630dd4190833d057a320c63180f30162347a0e6c375080e3c6458e40ab9506180c05585ff13c2019c52741a18342072e17d8a948343095c7a38abf151615841be820b0c9224fc1f0879506763bec1a187df064a0c9c37c80cb02e2125c19180f314be172c43681970be2034424c847f149e06843048a8314da318c4b585d7060a07320d7c825062a0a020d0c6190fce2a2c10584f5070e24fc7788ec70512128406080a500be028c51e82611126228c45f86f9093e001c1cb832114263b442858df9152d05fe0f18513001d05d61cf8d1c82df0c74898414188e21f1423a413f90621d7418e8c751f19030e4fd8cfb13f900463258010815302a4061413b854a382a09ac7811b921f52097c1d301f6050200cc01915d1045e81b805a822305641e240a79ca6098204ec49f0df101d60d988e080e3066c19a405589ca336a021c0d515d204fa014c0d900a9006e00d87eb008617d42f88aa9154234443f38a8104161cfc1c28937022613d41448ef11d8e307c08780a5114a212c758401b8fd6010c2fa8d1115422aa42f889f7013a006c01484af0eca05bc53a4029808617d42f88aa90fd62a844fb809d1a22013401485cb01b201cc3b285ad0a6101561cf839a803700a402185f50be22aa43f58aa113ee0274688804d00aa172c06c807300e2006c54187570a6215bc2b18f71014d006e02687eb003606844cd401b8e1e006c3f584f303420aba038c5cb01b201cc06a853f092a136417e8a7480ab00a402185f50be22aa43f58aa113ee027468884af094e01cc06c805500e2013403a8111027501d603a811182fe029e0028a2480eb1044258905102220e7c0c481af09520fc2038c0d902ca1f9c540804d126e044c10e80af00e201d454186d7014e283c1908117230e04bc2588189073e0f3451c87e10b6a0afa097c04d025e1d941434117827605d406440a787323c9c1b040558fd634445508029155212bc03980d9094e010c2fa85f113ee1f9c540804d00aa01c403a80a70732045a053c2550d9202641dc829d07d501c606c81cb1bae04d202ac2210bea08f411d8a83141e1cc4190836f06a6173c5b44029808617d44fb8a7500e202743f58d111552013455085f1005205bc02a8d9719ed01562f88aa90fd62a84688809d00e200a40b7800d1cd2010c2fa82fd0a92093c18c879d014e035410891351d862ef402a83f0814f1e7418c87eb005201b40268937014e283c1238251006a28e2127c07500aa07a6002801282df1f9c0b782fd0a9a324c24982ae82df01344cd8d9705ee18fa04ec7eb1a2202741cf81e8813b))) (q (q (ReplayFast.packedGroup 6 0x6b453f8693097e203c6fc8ef11a6a043c45288b30616105c131892504420f34814815880a7001451189f500a60ad453f4053801600145118a77024a06cc0c580970cc2049c53c8a751266201c25f86931de234d40518053063a1d441398ba51fe605620d7ca77187e002c0938a7914fa1cf4524800514460ad47078692824b198461f800b0052049c53c8a7d036206b453f86990af213ac0f28a77041206bc39e8125044229245068a5907522c0a104c12714f2002c53a8933101e202c17980051de212fc69a8a23021e029447e81911a5e283404d89f523f21ee20f2c00b035a1a640d8812714f213ac1b941b180161a4c0d6c005056a288a0b4c4e90e5a2e9413c82768113022452c415999f20f141e18159054a327a093c2fb187e002c0148a7d14ea24cc15a8a7f1a6a01941e38a77097e3bc419780a50cd634bc66588d1101e28341fc819b02d21ac42d08cbd14ce317c4ed812709fa01146578c7913e9069e3bf8e030fa505a60058a75187e29f4301801b18be276a071c0e30451045e2098fb6821308243fd87fd0c9a0b0c0f340cf89d61c9a029ca7b049a202a00bc053002e0f4c511401780a6005c1538423146e22f43c04017802e207c029401785f633e48dd81ad02f2005a029c00b14ea29fc06783f9101a203c5a6866b00520fe461f8a7d001629d449987e714ee014c77882b91a6a12fc5118a37014a10740c88a0d064234c2067c00519b2288a044c00b14ea30fc53e85ff00362af452440598112288c15a8a3717760164330811714ce30fc53e800b003628dc1f0802914ea24cc326864b019e03842ec87df0b6e16d419d8307034d033e02c8661022e299c61f8a7d0016006c51b8a5907c20224511843300520d9412189f50fce29dc1058c191ca60a1a044c1090017002c53f8005019d002e52c800b15e501fe0b18b7d04d500ae3028b9c801706c4506807f146e1a7c499802900d6002c1f08bbb157e158401681ed1a3627d2005c07f146e30fc53e80290056292439e806b0d3e24cc53c86d710c606647f1800b079a1ffc04481ed081605c40c8816311ae228460c8168801729e461f8a7d005200ac524873d1fc61b5c0cc886300fe28dc035800514461b9c005869f12660f843ff87fd011207b43c483f90816059410883c30322058c181829f11ae228403981690b5e095c3b487d2836301fc1ea408996862dcc2b581ec80b3001448e8a2280572964579802b14b200a461f8a7d00fe016453c8619146e1a7c49987310dae02243fe87ff0f2a1e4c32481ed1e7a2dcc0b68211104a0b9453f80e70816021c45281e505c5022603f83e1146d016602c802d0111002e53b807f146e1a7c035800a811329643a785b100fe1f9c53b8a370d3e27d404482fd14fe01ac0058abf0f120a6a005cc3f14fa29dc4998a7b001605345f883711ac101663a78a59005616c402c8a7f104a1f3c11380ed85aa1f5a044c5b1104a0fba02cc07f07ad00ae03f8a370cc202240158a7f01da06c453c874f0b6230fc12f8059163a283452c8619039e35f42cb849b001e32fc1b2835f17ae06b41ac80d5075d06c6076807f146e00ac53f808904be299c02c86611bb60ab467d8b71144600c453d81b104ae1fcc1258a770eb61e64075424b987e29f4330807f146e00ac53f808916e2299c156803103621ce4076802914b218640f2c20b051106c60a588e5010e2294014807f146e30fc53e869f07c2296457981698ffe218c035864f06120842076c029187e29f403f8a37005629fc0448a670cc224cc52485f9163a0ab40188e1f07c203b453c83690e6e132c5b887db0b6e1c6c04f8449076d03b603f8a37005629fc5248661163a28340b480ed034f00b44fa4169805629fc330807f146e30fc53e808914ce292458e8a0d14b22afc6ed8a23101600c4156825f00b2276c30e81690af2003c0d381ad03620fcc7b441698e1e05a40a5887511fe3aa43dc84c10ed60dcc00540ed987e29f43a1802b14fe198403f8a370052022453385f9163a1c3c4058031055a203c34f80451d2209ac0b4814b0982225447f83731b7e1ee453b844717e100ae61f807f14fa28dc0768a0d06ea12f402c802b019f033c511402b87f600aa076c82517de12f2075c7d10d761f4a015c32907a232946ca83b5044200aa044c089141a19f453f835700b219840028a23181629ec40587a91dee29e2044c07f146e19f45828a7e80b30df41fc8c3f14fa0ddc4098439086a28345118329011229242d8855500b227d486f8a78811330fc53e837d06ee204c33e8a6703ca29dc21a8a2308722834194807f146e0dd417c82df07f2198449984f50e7a17e46528b7f0112387c07680eb0496096c4fa875114f20da463b84cb05c208b4160857f1d01096e03f8a3712ee288a125ce1f0fa21f5c3c4859b057e064c0cb884902d2131c2eb85090fb6011c12d86f683cb01fc51b8439141a10d451182ff05f23b9453c896713ea1d7470b87d0835f30fc53e873f0e621cf44fa8a7916122922092cc3f14fa1cfc39889f5024a29e20a9c39505d904fe18e81e480ff01fc1cd824b027e29ec3cc800502a6288a09fc1af04fa29e403f839b049604fc4fa8831088a30fc53e80051446067c53f881b0502473435e8a9e833f1ce47e986df01ce321c7d98cfb033e0cd213ec07f0736092c09f88310e8e) (ReplayFast.packedGroup 6 0x28dc51f8b8106f101f61c0838713a60b94330807d1b9e28ca037c63f0015019e172835f061100763878067003a002a033cda105ca0e041c389d300ce0d9c195823f01f601bc6d08381070e274c0268367012e0d246fb406f86563684172823f0e563684172832b04760e04002806f0862286a037c005143601bc0054361800a286a195c381070e274c1b382e51b420d84289806701f7006c38780fb187216a403e8a3506920caa1b4c1b30b2e1caa1afcda105ca08fc07f835b8bde0d66315800a86ab191c00543498c4228ca1a3c73709963a8c75487b30f6a10aa195c04d0eca082429780970982313c6fb43299d560d5c11f830981fe0e641b0418f95d2063a025c04b1c9904de0258136860f012c1b542a380960a8a101c04b04050c0e025851685ff012c74c41df8096077a01fc04b007d061602581848263012c09842fd809625ca17dc04b1b9504ae025812a803b012c00e42f98096424a176c04b23b90b9602590ae85c3012c73442d5809617ca163c04b1d4d0afe02589fe856b012c54342af80962902153c04b15310a7602583ac8537012c50b4293809620ca143c04b0fd10a160258a528503012c538427d80962a8213cc04b0c6909de02589e484bf012c547425b80961da2126c285073e0142125c9a7032908a60258a628387070c3564227899e089c78940a981521c8a113c0b50f7508263b28c3683631d9402686251f4106be0258d82835b0fac3c0418f81a603220a5c14b11fd05a6152842f233d05665988a3a829f02ec60241278cb2002a086c00d00150376785800a81370374005406b830e0fda014ce6d1539005e44c88c9052215443bb4015814a2b2a005c017146e2eec61f8a7d002e28dc1c0802914f60f1c53b800514460f8400a8807001620cc53a89330c9a192c0e68a0d04ca2afc0358d0908121e24051829302c6202c3d98a79010b00b479f8e9b0efe0c7c09a87d10e9e380a02dc3e107022eec3fe864d0c961e4413280a51a12102402b405988023c646ed40538aae127a00ac017146e002c53a8a7f07c200a400a8bbb0ffa19343258053001629d400b8a37002a0f843fe87891776192c3268a7b000a288c02d8f3f00b1016e61f8a7d001629d400b8a371776192c32683e1000a288c499891d141a32340584059987e29f439b870f001629d42ff84f5002e28dc1c089330cc2016c53383691c3e132c3ed87df0b6e1c6c19d8449058a0d52029cc3f14fa002c53a8017146e0e043c48a7b07c200145118a7f126629e402c877f1e7e283429983210c0202c40c782c507f2100c08780a5103e064447e866100b6167453384c70f6e162a00aca5914f6005c51b80051446292455f87890fce005453c874f05961dfc79f894f0e4610dc26e8f4510be056200ac00b14ea30fc53e8017146e296453d8a491a6a24cc5dd864b14ee3bc402f88cd021e229407988bb01460e0455f83e1000a288c02986d7010a0d1c17189db0d4e188414482050de6026c5338f070029026e16089090fc202261938196810b29dc5248c3f14fa005c51b83810416398c144849f0c120a72029cc3f055e29f2014c76b002e28dc1f083c7085a1ff200bc053000a288c00b83bd14fd005e00b8a7b187e002c53e8029024e29e40028a23100e02143d88031035620346ce8a0d07f2026c4fa806914ee1d1c1c58ba5020e32fc0af4085801629d461f8a7d0052049c53c80530112005c69a893314f6004446d805f11aa043c45280f3112a02940028a23088a0c2c02b818b010619ac6978ccb101e2834358819b013616844fa80690e8636fc53b84fd0e8e17741c58a6680af04943348190802f30fc005812714f2014c04480051446111453a89330ed60ef453f8d35035a06c43fe83cd07ce043c05288fd002e25240f280570f0e0a94042819103d6099c10f857916b2044c1fc834502b2003c0db814f036a05040868169075902160938a7900a630fc0058a7d0052001451183bd002e1e6453b8933035a29d469a8a7f03621ff41f380f3160e06bc04280311b3a19943518e0f14921cf40d58a0d07fa026c1044057801629d40938a7900a61dac0028a23077a29fc0d689331a6a06c43fe83e7021e23f40f280170f3603cc58381af14b23d1402b80850062367433286a31c1e179c3918a490c161cbc3a889db0413135c4fa41e58cd60e844054057802e1df40938053000a288c1de8a7f03621ff41e6876b106e099a00bc029024e014c0028a23077a29fc0d887fd079a296400b876b0efe1e0402b835b204e28341908f4308c6099a0d8ca5903623bc457941b1801600a40938a7900a602240028a23077a29fc3c4877f035e296400b878106b6015c79f87f914ea06b469a876b088a24cc079810f014a060444a88b3036206440f582670af22d6471383f9082e327c0db8287036a082c10280e104662fb20d8cc3f001629f4014812714f2014c0028a23077a1dfc53f80311b3a383c524846b0e7a27d41058df8835f06b40938a7900a6002c0148089000a288c1de8a751a6a29fc49985030ff61ffc6fa8789058e0f343bf8781014a0a9c0c88057204e06ac50641ad824e29e40058a750a9e192c25f87fb14ee1e243a3848080a70f1c0294125811e202a029c1250366062c04b8661187e002c014812714f2111453a8a7d126629dc0d780051446014c8fc820b14f6)) (q (ReplayFast.packedGroup 6 0x22c020879b1292075c06c837b101e1984093887100dd010617283070306050407d817501f20d9c202831d03120a1411f8789011604dc17f804102f10746209841503d501066b086fb0e5e1ccc0ff81cb05061c8c11e824109d2405c06a804082f30ad45b0814f050105d60a082b505ca0c1c0c1831d01162d840ba882701f608a4305828105b20d9c3cd894903ae0dec19b417585ca0c1c0c1831d01160d9c0e8810d0f36252407d81d702ea05e41bd801f07aa203a0e8c13702820ad40c18b61011608a43058281021a053c07d414185ca0c1c0c18367063a20c40ee857701ee0b6c00f814107ea07061e480928283060c1b382e5060e0c7407b83ed07d503e61b3830703060b9418e8497045203e441881dd01ee187416d80a1003e070403940f9821a0d9c17283070306101418e818904520a1411f84970f1207443de81410c160a2c4a482ff0646182c39981cb1e760d6439180f90bd1050614080fb05ca060c04582b516c205040eb894905b3053c09b414185ca0d9c07d82031f9630540a041d181f61e2466f836705ca0c1c0c1831d08f611cc0ba81d107f2252409b83db078e1d445d785748517036409385ca831301343b28b3d05b20a2a0c1c08b22a20db207ec157065a062406983790015006630a804d062e03f40a1800f0032060c19840fd81fa0c5e30a885c85b70c5c16d9130883f0e2c037440d86de022a1bdc3f9081a11c47f982a0866f1a7c1ed408b883e022a184c0a912de0ff4037429f87fa08d61c581f7875201ba045c4d1053645440458425000a280c11a8a0903ee055c1bd423585ca0a6c8a881d703ef08fc14d81f7061245441b3808b05ca0c1c18e80f7141e109414f85ff070e34d422284bf12363bc405288830a42348c11a842918290a7e0fb830905361cf43c489490ffa04dc19b8c44846b08fc14d81f7061245441b3808b05ca0c1c18e80f7141e10940028a030bfe0e1c69a8445097e246c77880a51106148469180a3115610a4358880f0062166c20b87d303361d445098cfb197a04dc11a83c3053e0a940398359017201ba214c91b05361984335806f065e11ac5094425847e0a6c0fb830922a20d9c04582e5060e0c7407b8a0f0bfe246c3248425036e348c35686b30cd6166c77887fb1a6a1e241978b911425109611f829b03ee0c248a8836701160b94183831d01ee283c2ff83871236111423883f916922d342818005097e3bc43fd8d35029a08d40f58a030f120cbc16f80ad0842284c80b87510e45022e11f83cd05ca2fc409b80050ffe1ff450186490f123fcc05c916f00150066045801888470e2c3bf41f783ee107e3f38a0883ef0b94183829b22a20d9c3b28167009a0c7414581f7167a3f6c4858167009a0c743b2828b03ee2d7c2d480f51cfe0f0c0028a0288231d9418e85a90fa510163f381a288070e1401c440187e60322168c09b076d026604c80970e8e3fc41b983010fa6139c18f82d10e1a1f9c5d643fd87320e6c039413f906204fa1fdc39907360a6441887d087ef05741d683b6879316ac1d486d085930b2418783c887e32a7c00743ef8826058a1b6c36d04ed0fae00282a087ab19841db436386aa0edc2b38362849b003c3fb862707a904e60eb813881230c74126809087b7080c40742fb85f60f5e1e9825e87ab026c1e543d38fce08a21e8c7af1e9d0f1e7d981ca877f05741e243bd870609da17dc6e705f50cae15391b10395086e17282c7005a0afa0ecc6df0f562c7a0cec0050655033e4708ee4816b058427085b1039e0c64572821a80ff1d4412180ce803b0034172838713a6007451a83a11d55007600682e51b4200741c389d30b9a01fc5188765009a058431285b11f4213646ba89d30b621d9405a8a32828f07641cd86cc816b18940f1838f185501fe00682e5058e0e1c00e8a3d1b42274c0a385f90e6e1a7c0868a43033a1f6c07380b500fe07863378585197906762fc87371782316c7c1819d163201fa0a3c4c11f0205840a38a34801317ec0044001864a00020e1c64d038506b605681ac80db01b40f0400b8c8a002a1dbc643001505560aa800a876b150c00543b38cae002a0abc157001505760ae800a875f1a2400543ad8cf2002a1d4c67500150e86339800a8737195400543998ca6002a1c7c65100150e2e2a3800a86fb1a1400543798a92002a05cc5410015000600080b883570dbc0d54377813214920f1c62103c506e61bf81b88203061c080402b871e00aa1bac7431da903d63ab80f482ef0d5c0bb4371884a36220a9c3cf02a50c463a7831086d71d241df42178ebe085a137c74904dd0da630e85bc86c31d94289435f8c1a395a1a4cb4f16c105f627a817c807f043401f4235846a0a02195c8b905410c264748284847f2b3412f41a38b4608a207dc6b9005101f68d381ca80cf361c01440619b160afa01cc061057d00766d0802d05c900361728da1070200340168a3c801b0e0401c800d00ce28d2006c07d070228e400e8a310e6e3a94006800b0f66068a033c381070e274c0338da0801b01f41c08a39003a28c439b838705ca0d142658cbd1f6a002c3ed85b7001a02d48bb858503dd01d67ec8075061100e61c0801d0e1e0e1c4e98da105ca0d9c01c859709e20d846128fd906d20c2201cc07d070228e400e8a310bfe0e1c0028a1b021a45dc01c8cfb0c92) (ReplayFast.packedGroup 6 0x419400d80310616042416085b704020d2c0688eaf023e2d644d982b6821314b45a38b3e808b27e449d869f071e20c401b8a4d000a289c18887fb0ffa0f341f383e902a20d442ae837513be07740de83c9153e0b6a011c29d032a011421b802300c2383c03b40618ff63afc77887fd1c1e04241f4806103da03cc10585ff11763322011ce0f00ee383c21b87fb0c921ff41f483e7088a1c3c0118109021e03cc02f80a303da227c47e88bb119a0bcc1eb86f7188a1f7413081e5067e03340f582df1bf2004c1d189fc87af082c1028c6d02e641dc4fe86f109320f44045853505221ec457c42f388aa33220b9cc850745011614e8195088a1c3c00d8ef107ae1fec3fe817303ce1cf4011810902a2028c08780a711ee22944f9820b23f23abc6fc81e5008a07aa084c4bf1d8e27da053c73d0ffa1fec0b98ef102a2028c07986651c3e022408486f7014e0cfa084cc0516920bcc10282c1021214b410f41e780361ff43fd81731de2079c39f891713e627dc02984bf014623041d286fb0fb61b6c7b743a5840a1bac199c33305821f820f3c01b0ffa1fec0b98ef10046079c4f9820b1d8e0e9466441e78ffa1fec0b98ef100a61bf46f186f5040a0ccc4fb87db0db612fc5a48c050a5a079c179821e80a705cc2ae815101e6199445d8d7b00a50f5e00d8ef1088a1c3c3c4802f0f161e4c0ba8a25144231b48bc89eb162a32e460280310e7e043c0798897114a23f445d8eaf03ca1ee400381eb16b2047c59a429d850e0e3c01b8077000a10dc3fd8ef1000a008c418869f07ae1ff41e681510a9e1274763907713d63a6c03981db02ae0f2407e8a9f204e0a7420844378f1200bc0ba801287af3bc400282e713de294450e820b1d8e307c0ba81ed177d0b660168b6a851b1b64418831d0ef20a3467e8f4b1fe6031a0c2c8310ffa0f342b9816f0309063651f873d05cd040e3a8818d0e462eac633901706ae040c2f44263946200d450342378f120b6401741118ea21e24715409d8222003a003c20b1bf20c2c1318237000e000436e89b301390da6418874f006e16c47278fcc82c31d3c2d883d6816b18642d88751009a02d40b08531095e01cc0a383691e76126a21ac77d21750e062d581db07b504ce2d8874f02650c463c48175005d0b0e0b986f718fa0b0c0f640378e9e186401b8d67009e0c4466a8315862a003a0c4cc5f13bd05fe0bf902681eb062407a430593ba317c512426b90620774295830483130c741cf818883fb26bc5fe8fb305de07f204fc16507d225241d087ff035a0e02023c7311fc6039c77884cb03de16d42db8b690fbe0784197816304d6027c6928849070e011a219c5fd00020b02123c5b50b6e017c05188bf0326127c8ea41ef8e623f8c0738ef10fc23bb42968321064e07f419785db048e07bc1058385094110be0ab8949035910b61d0860d0b62213c36683b7106247da215c60d0b62213c36a852306ad10a6495802d0392282401a8a32884f0e842f443db87da0f6a212c2b91435107e51d802f157d106e0ae841587ee3c0c1fe44118126003c0ea8474881b1cd43a081cb1c1e0a12202c19500250f1e1e38a1087eb0754213847887b7024c23b43d78c3214c21eac38713c50f1e8328d5e87470d6416a43818c920eda16ac41f05a90dee496806e86df357c86b88ef144107ce0f986f483f30dc40074149807a0e8a013c1491e7607e2012c2a506b1008e0138023004a3e921b6c75102690d768fb83b6861b34a4391894f09ba0c32194c2af06fe0b1c13b8329057d0cde1d085e6860f113c722844c83e307c411842f7841637a2172c3d9001d0b6e1d6800e85ab003c0ae83b68297052c3dc4089864a022211fc3131b65042e1bc810a843b055c1e241f795021cf4525417d82fa08720e0c0b9035a002a00ec3810039060e0058de1076d05e61da81f682bf012c63b81ca8143077430e80a0826f35c455f410b894e1ada07dc41d04920d741b283950215022e3bc87750f5e14d2020c0b90f09006617283070306010420680190502043407d815f056a022c16a80f502ce072c20d91b1026d022e206801902be080c08680fb060e0b940208183011603d40b3880b0836012a045c40d0032057c08680fb011607040bc81368383057c086840d05ca006410182b501f60a045b080410306044c0458445060e0c5c3ae823f097e32e477881d11691057e20682e506ce0c1c0c182f703ba15dc0af8831073207048274019821a0c1c172831d081a01040c1836700320bdc84c85af02bf3fcc1f54019881a0b9418380410032057c16d81cb01f62d8404582b5062e1d7411f8065097e34d408b8d2f03223bc4052433186f21dfa18bc31d034d0bfe701877e85b70c743a882db05b31c8c1398db70fa5057e172830705b20bfc3a88ba5175e024c2e88c6702bd0bfe20683ea85b71d4471542d9881a072c17d813700320a141eb86df0e660c8a00cc30705ca0c74206804103060d9c07a876502ce09445de87d30d9208e473f84110b5a00647ed800507860a8200cc765042e1f9c03981d700310a7e1c58092851702e40054283965a0b42036c38b00da0a7a0d1cd35014905d679f80ad0efe0e2c1bc80b90126003c7f9811081eb104407a41418efe3a6c05c807281f30e3c367404181160dbc08681a305ca0c1c0c180fb02ea0d9c202831d0312)))) (q (q (ReplayFast.packedGroup 6 0x3f3200bc10d002d00861ab85e6802f0a1c00b8a911296008c544802114aa1cf40028ef11a6a28bc01e8751007e00b454d8d6d026e286436c8011188a126452183210fc2028c0ff82050122064c11080bd17d900f65488ef10e7a252c500838d04163b1c7d3810f01e60224452833b07c2290c75780c708b1008600b80231512252c54884f5007a095c01f802d1c1e00bc54d8a1914e60b8469b87fd0db20c841f083e707d2160c3f08bc9148616dc32580f50042028c12389e717a622ac0c983a51cce106417782eb03e900f600b80231512252c5488a0100ce43241058ef11a6a3b1c07988bb19920c440844023802e252c54882870d3e0e3c0118a550e7a00141738ef1145e2a6c06a803f0f1228041ee87fc8047005c011803f0ae602d4017827080470a1c1c78017006e290c0748abe802f0a1c011803d002e28ec8598061150201dc3fe8bbb0f1200bc02c8111144d01de83282d880c342cc143838f0ffa1e2403b802e802f00f401182870ea2020414980c901ae005c01680530f122524093806106ee0e8a030c01b0692098c09984bf157e029c51a405385fe1f3a00bc3b1050e0324017805300c21ff41a480fd07c20f9c1f48263147e281439e8c45097e152c1e883211e8602ec1028017014501863a8824300c201fc11f800e80a700bc00d813500a5035e016843d0692001421240c989ea383c002810300a603243c489490ffa049c06e8157079a46f2064c10b051e05040d680ad024e0edc06b82d7019104ce51c8a0f080e0992029c01b1de200bc0a687fd157e0fa44918a35147228fc02984bf0db2358437d83a50145040e8bc802d1ac902063a88287071e040c05a802d026603540408949029702a406e41338d3e00bc07ec7fd06920f840c68262816b0a1c1c783f70ea202d430c85b101fa0ea4007824106261f4c01681df17661fc2081c751050e45940818133005a10f40408b39061104ce01787fc820702d430c85b1005a10f459c80fd871e0d74366406182ba041c1d78431034a06d201ec023050e018451d8103157d00ae1c785b1039e00ac01e838f01fa00aa081c10302130a4c0994103805e1e241c7807781aa0014513406180461c3c08482930266052c7078077020601843fd87fd0c9619341f083e71d7e27b4051820b23f237e479688f704c2079406081ea8297006c0f38135957e1fec4918a351472192c05341338f1200bc3c0877f023e1d3c70186c30269047e3c0825d0fa20bd418f41119e7e050409383a282131a7c07481030e7e2afc4f641038ff63afc55f8ef10ffa0ee44f6403d8e4a34a402285c90492253c01e894881fb060c251809a81d30a1c1c78789005e07a406ac42306623cfc05682db05a10116099878080571d3c30c85b1039e05842e5804f09460352011c023005624ec3a8831d005a28440228a8101d2383c11b87fd1a6e0f9c1f48a270ff634bc0d586490c9605cc0528057151903a60228a81005a284449d84450e1e29ac832801b078e301407e87fd196e053c65c83e70ff62d240d5814b0c9607442c38f04808b0a1c0408573022220c434f802d04a6284418e8751127629ac3fe8d37079a0f9c51391310ff6277c2f0815101d20fe42a78353077e11dc11085d503b60b34048402b804601143a8831d0056383c11b81031c1e173401687511de21fec25f8d350c9204241908d2f03562c4c05180a500ae2e9463380af04c21f8443284830dea1cf41ff817314a104263fd86491a6a12fc778800512362bb450380a302e61cf444c88c9142a444436c8c4507a212642a88773040a022c3d88290820724dc0fb87fb0c920b9c7238173150900ae0168045088a006c1a480051de203f43fd87fd0c920fa401584bf0146029408181091a5e06ac0f5816300ae19a45a6880b07f2161c7828a2114de05d43cd894901ba055c21a41099416029c50341038036001407e87fd07d200b41a480a501460f3412b844509ea03d401081031a5e06ac0f5816300ae19a45a6880b07f2161c7828a2114de05d410e8948820705ec4e7880f0062399c10f402b808a006c00280fd0ffa1fec778802d069211143878a0f14d205440d5855d020607dc52582e705863ddc3ed84c1044600aa081c02d141e0c843a880f513ba03a457140fd803600b418e87510f1200bc188827308461f4c5128a2122f2327450185b3180a2d2407a836e818f05d43cd89491fe6049c0eb80fc808b0a1c0168111008a02063038102808b15cc022873d148e281c190892710620c743a8869f1de21fec3fe83ff079a05440b7855313aa2b741fc828d08ee0efc52881db12921752022c38f0ae60c743a8869f088a1c3c3fd80051d7e3bc43fe818505ce0f3416181510fb61f742ae86fd03fe02441108241008a00ac0d5803115da285433082d4808b282c1a783f9018d00ae75f852d168e099c0c8833520d207ca011c287004627e40228195144e0c4401580770e86383c540893b14d6419400d8c050ffa0f9c1f487fb0062192c08480a302520b042db886f0696034415b8b590b0e04542ee402b86222a0449d84450ff61924325864d0ffa0f9c08788a5023e383c5268173151a0494040820d00560c2c508833913660622092c7fd07ce1fec326864b12760f44092808f048a2cfa015cccb041a00ac0c48a10823f24ec094886f021e22940518a8114d6) (q (ReplayFast.packedGroup 6 0x43c09480a30cd6332c697886d112a2c1c44f880f19f60a540cd80770b9a023404580131c52029c118802f195e3f8424484d309ee17fc35840a7901e0fe405d408b8fbe31c404587be811b0a1c01b8731002e2c9c36b811b000a218c0738fe3006634d4038866b199634bc407819b00ee17341fc80f3160e22543f08089011a095c0f88caf098a0f047f0802f0176004a046c287101e0fe4593808d014e02ee21782b101730ecc3cd81c0814f00bc79680c2811b03cc0448c9d18da37147d389d10c060ada03bccfb101e006c3588015197a29bc5058a21085e01da019c7311fc6218c00286d702360b9c5128a85008e00cc69287e100e2043c051818b041a227c5078295060a107404589f700ab0e4c0b4808d00aa003a045c20b044a398c0608483032500ce3988005144a1b5c08d8321141e022c1f480330ffd022e1908a0f000a289420e8fe310c61cc422280f3021e0224452847d0616336408283e306ca0bdc4fb40478dae1cc400d8a69008e07bc3ef8d2480d30de4330835480930e2c1aa40338c9200c679083a2800f005c54b8287002e00dc0408a830092001c0d486091e8e001451487df006600c402b8f431425015e1c9841d19d6136c0464033802e00dc04085cd1de224fc54184bf1a6a04a402480071c52001439f80a31192226405288f911261114119829100ae079401940578fb61e2c3bc848b011500ce514893f014a22b443987df00ae099c4dd8a9307f2105c2178353017a03c43018b59022a0f141e6851e800f24fc25f8ef11a6a03cc45d886d014a23e445188930252001451485cd088a001c4fd80330356284c1c9841d18be02344f083e308fa180c07085b9016e389c09183cd036e2f9a019cef1127e12fc69a8129000a029447c80a31c52232444c87db052200cc0f2878b0f423114045817d02b500ce778893f097e34d40948005014a23e47148893114603cc43688bb000e08cc45688730fbe1f6c02b82671376105c1a980bd01e216e430183971bea2d6437a81150ff20cf2003c7df0fb6082c03480071d5e3cb463889251bf2079401987f90f7e180c6fa4049802e00dc04080491505010e1288239008501260248f47127e001425f8d351de228a407980a70fc2326437487fb0c9205ca024c93f088a001425f8d351de228a405280a301e623e402489fb014e1f8464c86d904c210bc0f280250cc219a41aa89bb017206ac8f38a12804b2e0405783790f0e00941aa40a7927e0c840448a1308fa0e4c20e808c809312fc7788d3501e622ec05288f91146224c42580a3041601a40038eaf1bf22cd40f283210fc2098406681eb0bfe0122040c93f150641c400d8a6d197212fc778803101e6028c45d80810fb61f7c2da82c1040a000419d80a70e7a0adc24f8df50ff21bea053c7df19723bc425f80a30582081419d87db021e23f40188247014e31140f287f904310206296911c80ff04544048c8280ab015424b85bf156101de222834504aa192414591e6806f043401b406187f2320a023c8630dae3bc403880a301e6011c21987e10bbe133c0444037806e1a7c00b828700c201dc39886d7164e046c03f8a43000a04dc55f8bbb145e1e4c324842f03da0fdc1db8d27075228640b4800e80ff1cc412b869f071e01f400282e7143628fc1fb842f076e19841d4880f0276003a03ec7311742218c36b811b00fa332c2058b73018a0c1a03ec7310dae039c5d08071010e0f9445284c30ffd01de0308017147a0f8449f869f000a2fc47788abf177628a454987890f2607b40b2814080c300dc1438831063a01dc030838f000a01f4517406181021cc403b8037063a20c434f8017050e15cc593838f00c2001403e86d7144201fc50e40b5a13209b42d78706810301dc01b831d1062005c143800514520e3c03ec3f7085e0edc00586bf075202e417440218c0e0dc40104077805e005c64c869f00ee1cc43fd8b2715fa31f40fd87fc80ef00dc18e8017127e2a4c34f82e70e5e33540d44061871e0e841bd803d8c0e0cda01bc03d002e3d1c34f8287164e3bc401b8a0104163b1c03080771485018654b8a0118661e240028a2f071e01841fb825b0ba900de01b803c80ef0e745dd4037802e3bc47a38b27000a0a1c01b807700fa02044f589ed013e0f8406f80708103181c7788005041630cc14487891436027c038818b041a28140568f3f02ed01f643186d701ce2e84778869f0102082c03e85f10c3a307c0388047146a06e44ec40478dae011c12381ee81033bc44f989ed055a2eec1978163057a084203ec005041630cc144878914360e3c06a4077947a27ec0d08bba806f3bc47a38b270d3e20c403b807d10c6020401b825b0baa1e244a487fb02ca07b2040c60703aa19fc07c407d80ee0014514838f02e501de7a38b27000a1a7c03b86d700fa27ac4f9806113de01fe2fc804680fb3d1c593807718661e244188005071e01f412d801307ee06b41db87d107520c5203ec061002501de2228ef1000a27ec5148a6d04163b1c6fc8061149e01f47d38c1f014e02940798789114621b404480ad06620c2c63880af13660342033c60701ca03bc790800e80c320c41c783f71e7a05141d48523001d00de4188036807f198479e403d802e1a7c0178c991e8e3cb448b82e713f900de2158ff90b6206ec21540238e9e16c401b836901da) (ReplayFast.packedGroup 6 0x14e20e81dd01420e5413f40218042107401984e501b5011e0008017050e0e3c18e8751000a0a841fb85d519fa1f5c3d385ab059e024c7a5800e802b000400b869f04be2d8400a8046809320c418e875107761f5c1c08948802b000400b8287071e00541f5404785ce0a9a00bc10d002d002e05c842f07e63c0c1e28073030e0b5400583790716052200bc01700020abc01482b504be2d840248203008e072c140820305260abc01482b51692376c17c82a1157e1e2404282fa8093005c149800105da0ad4024800506060a8415382af1c1e22f479f877f00a6380c1b6404980020abc12f81cb07d60124025c2fb157d0126157802916c2011c330842f1f360eda023cd0900ca20440c880259de212fc0d1401780020a1c00b8025008e00a4101880b050e0ad4140804305420c4401e82a70e5e097c5b0808f031632dc14d802d01f60afc3a0830d0509011e1408029056a072c01f80050542080c0538028806f002415040258002005c140820300520ad412f8287004a010c150825f097e0a1c188803d054e1e345b08d35014600dc14d802d23f20afa021c0291abe0654016829a804b072c1f58025007a00fe8d882a6807b1fec3248014804b1e4c3ca82fb16c234d405180090536045c0328cb702c5005e000825f004a005c20682be802f0004143825f004a005c0e582b5005200141508007054e00b414d8b611de212fc69a803b814600de697808f1016203433483ee802f00a415a87330e6a0a1415f8609002e0bec15382fd050a2d8477884bf1a6a02940328cfb1f6619ac02b819108260a6a019c3e306e24382012c00104be0a1c01281cb00660bec15380370002097c5e48649188a07fc10582bf0ea2383c0488241047a0d64141806e806f000417e4033850e001c00083ea804b00a4387801705f60a9c02586d71792192467d8661219a01ba00bc3eb000f02ec217809306fa0122000c10d0002009420f876b000200cc53580251476001c34f8a91002e2a2c01acbbb157e158470a82ad1f72064446b88d90f2e017432740338002009420f8001000a289c0128a3b17762a4455f85610f1219243b58287000e181c859893b013e060401a82c514220d0c03380cb21ba172a018c831016900960038001002e2a2c1438013004a3d1c2b98aa6804b0e3c4188a91000a289c00a8d57210e00fc4054015885e02ec14f800a80270e3c4188607007a0e8436786cb037a3cf40ed85ab16f213bc7e485ca800f000400390b314762a0454880171276005400d906500b62eec3fe81c30026192c02c81cd0f1206041628a2714223bcc1a180ad066210bc0ac80cb017d005651d8a8115221ffc009864900b2073451380311421001e0008a811522005c143800720ca29ac602907d000a029c513400780022a4400b8a8b15020a1c003872f1e8e2a9c0128065000a289c4ef87390b9a24ec009801500121f6c3ee871114223de40718352804b182418e804d073e059c096816b008500560008a81002e2a2c1438005144e02e421780091fe6284412987e1074e34d403281171eda064409e8b3f10d6222c714864b041e1fec59a80b701a2180c741811500c20f12003c0011522005c5458065000a289c14385cd088a24ec00980b9085e00247f9832d1422094c00381171eda1b843718191037e02bc034802480272a446ab8a8d005e202c3358124801302e421791e6800f000400b8a8b1422094c1d587e100ca045c7b6813d1c52058c4408191111621ac69a8b3f0576192c3fd855b000e083c59a80b701a216e430184890d563a0c03f8716800f00ec11582690d5e1aac1a9811d038d00060868037002e00040038a97010228f41f0893f150612fc3ff81a10c9a073415c89fb14263bc468483f9081202ac7ec89bb0a3a2782003c001006e005c3988b27000e2a2452180051a6a12fc5dd8137145e1924217800b076e0de41c5800906b2003c16b81b323761002004c005145e0f841ec82a514320f2c1fc80b0800f1cc436b80e70236218c00480711996001c00d80470cd634243588a3503c20052003c007001334d41f48a390ffe01f41058296800f1cc436b811b00e2001c03d8a38800f1cc436b811b10c6043c44f80f310da01c410680a3000a2e843358d09101e33ec51f8a1b140a0fe414a8b81000e022c4f6842f02d20f14781806b0745001e0028a1b140a1f84044842f08fa0fcc2074001806e005c14380070e621b5c593811b000a004c5448a2f1a6a12fc051803305c229cc0008d710dee1ff410283328003043c47e80a301e61cc436b876b00aa091c160842f017200048f38009143101563f08b0b044e0222019c731097e34d40028a2f0dae046c593803300be01dc50080831432107402a8bb1153608843d6904c810734c411782a280ef1b5c105825880bf1b5c39887e1023634d425f805f119a043c47e889f01e622ec051800500ee35c454d8d6d0dee120c24f820503b209ea03bc6d70e621f844368a2f0ed60a540458a0100aa286405d83f901260d3c6418579045a02f43dd8d03032d015620e83e3020e0152019c321143210743988b270dae03cc08780a5011223f423e80db14020e34105825908fa00cc0c884cd195e08841b28cd9020900ce3b580830f76336415181050fe9004e39880050dae046c00b8b27006e0a1c43180e71fc600cc69a807101e6))) (q (q (ReplayFast.packedGroup 6 0x85c00b82ab009a1d740f4841d078624a47f9815d069a026a00bc0470f32100c0b3823b009a085c4d180410efe01cc1bc8f270271004e0008403070e001c0068019050e005c00989d913ba279c4f089df0cca1b5c398880f06460fe40ce80bb005d005e0d4801715222a5c36b8005064628bc0048d70802f06a41c38017210e00bc64c8322802f001400b80091451005e1a28009003628848bc8a1d03c20d1a009c7650259001e0008019000e005c194800100320d9c418826b04ee0e0c15f831d07ea00840098286802f00041b38007003a20c400c826b08060c741fa801700431d7409f857300a2310c16e8357001e01cc2d5839b04e9005e0008007003a00641b3826b08060a1c010819c800f001c1e98007000200641438017000209dc1bf82af07060afc00c800505421074019802b01b60df41da8ff3076601ba00bcdcf186a165c1ac8017058e01d415f401781fe317c12582a0800f00041b38019000e00ec201800d063a013c3ae87e7002e014413c8c4306b2179c2f48107217d005e0008019001a100c1b3831d009e011401a8107020a005c1da81f8809f08ec1094035806a0d6a022c4db09be0f3c06d403b8002006400680ff006a001c1b3840300f20c743ae80ff06b217bc6e183cf09ca163c3e987a302aa063a003c28700760004006838713be278436b873106460674003802e8077000400c80ff1b9e0d6401ac00d0032269c2014001821a000200bc4db0e290046016883103ba0e542958011012e054a008c747001e1c941b985ab0492139c3e78f270f46034c1a040018002005c3a3801103d200ec02d8035075a0574035815d075a025c00080570b620fdc1cc839b07fa1e8c1aa805d009e0114137854c80bb1d1c18c87d2806b016c3a3803500ba0e6c1fe87a300ca01a4007405d806a019c01d87470752017201ac0570e8e16c401a83fd07120c3c18c87f30596033a01ac5b100c6013c137803480c717447f583a902f208f4168405b80ae00ec3a3805b075a0574031806b81520d52031c1d302ba0eb43a385b10c4a051c36687a307fa3c0c21880630fa5016e3a3805b00ca003c033839b07fa1e8c034c30f0fa21b1c3e940678e8e003c01d805d02961d1c3d1876301d5019602b803b0e8e16ac1d4805d07360ff43d183890132018e16982c880bb02a4037405b8b6218941b58035859600d202bc0570842106a02bc8310e8e015c0ed805a80af20c43a3805700b71e8c3e787d10b5e0a6202bc83107360fb41e483f080771d1c1d08baf174a00d40ae83f706c60e6c3cc8140806b1d1c067824c804f1e64217806d1e7e04ac20a800e802f005c114801714ca005c0088027006a00ec52f869f125628cc52b8a6107c22afc5dd88db1c2a3ee41568561010e07b4452817102da0cf41718325064e1ce40fe403b802e297c0088035004e07a400b80010b9a1a7c519873b211e0f8401d8a450e6e202c0cc8fb901be0aa201dc3a10c1a20342038a091cd6039419b8427085a0d7c26d83fd020a08548d74035804e07a400880010f3201b479f800f006a28f45dd864907ed00d6008800103d2009c01d80170ed61b9c34f8a33006a295a02ac5b1036100ee3cc842f07420edc1cd8140804f005c52f801703d20ec42228001002200ec01389f1033e298201dc79900da024c01d40278eba009c1cd87a307f5009e18e883108761e8c0ed83c907b500560028a29143a28848f7824f1455004600880170451004600a801714ca015400b802700220a4c00087471dd21e2408f8a611256016c5194027802e299400b8055085207a2008c011002b005c52d4011800201540088015002e1d1c0138a650002015c5308a57125630143328b49011e0dcc0cd8d12804f2ebc5d28093049a02541d7802680af09f47078700802b1e640ba4011880a015400b8a65000200540e48010804f2ebc049800f02ba0d541db81011d3d004658a83010021005618e87470f321f4c00a8175004e1c342868bd8802300145018011145500563a3801480ab005c114801714ca015400b80010dce015c52d4055802e299402a8195002e1114000892b14b6297c50f89f10e7234d40cf806514c201740238a092372045c106820717da058c05182bb1102192c13487fb1d0604640e3405d94b601944f88739088a09f409886030bfe317c50491b9022e083410381630576018a02ac0170452005c532801714b6000400b80550dce015e4958a5f14663d4c7748d3500ca0f8402d8fb91a12192c0b1818110d23f1416281c507bd015600b81c903d1012620e803a808f10743cc803b885e46ec3c0877f02820cc4152838b07da0272015c41d18be05fa008cd3511b6004401d40178fce000200ac799034d00060868055002a1cbc000801704be0a1c02380050542015c01682bf0e820a1430c802a808f005c000825f050e20c402e800505420124023405d90620afc011874105090156000802916c201740338055055d019e00080150396005c12f8733050a1cd4030c573057d017600b82870002005412f81cb0e660a1439a82bf0ae60bb40d78059800a0164150401580020054157802916c20174178829a80bb000400a800500ba0a8400b8059050d017e2d88765009a08240f18d97185501661c7805880bb000417682fb0ff901661fb842f046a0b9202bc2af00522d8402ac2f904c9) (ReplayFast.packedGroup 4 0xafc00382810052097c00b828502be00041b3883100320c7400282a1083a00543cd8030802f000413b837f055e0e0c0304013801600240008019002e0abc009804b000a009c15040138016000400b82c7057e001c140802900120064143825f00260a140af800b000200640048059050d005e00b800b07a5005e00488310016000400c828700a60faa009c61d00aa1d940f1865d00bd002e0048001070e100c00e800b13c20004201801d001620c418e801906ce004c09f819d002b1074059401380020e1c201801d001600644ef86d70e620e1c4898403063a1a7c0ce82e7064610744f187890061002e418831d000200642bb816f03ba0f3c09085ab0eba0a1c30e86d5003e4262004c007002600a415a8281001609dc1e9800103960064143837f055e00141508009007d002e005801307a5002e08980070026080c14082b500522d840008019050e097c1958015002e0b1c15f8005054205a40054017800200641a284450722095c0ca8036802b0094453400b800200644078b8107f2002a009c007000200341c38013002a27644ee89e713c2000400b91b107a9005e00080190f3201240ce401580260004003800d0fce005c00d8a650806072400a401b80261e6400b8001001a100c3ae8316802f0004201801906c200340b3823b0026)) (q (ReplayFast.packedGroup 3 0x640028003005a20c41b3801103ba0a1c29580230c3a02846a88143025e036400780730b560c6c76986d5003e03da001c0050002000c006821a800704340038001000a00640168039070609dc004874700060a840a9900309463c9c27383728007001c0008005003200b400180288013001c0148001000a00640168039070609dc15a834506ce0a1c12f8e110416010c15081531fde400c1248f270622139c01e8723054e1cbc62240078002001400c802d08050016086800100320d9c004800b002609dc1c1837f057e0abc18e8831000a04fc3ae87d110620acc09083ce800b00240058001002609dc1bf82af0706) (ReplayFast.packedGroup 0 0x40028003000e086a001c00500020064016803900060e141de40038002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2268766 : (runProg 6 (evenMask 217) (s2268766,get4 s2268766 0) p2268766).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1719 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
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
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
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
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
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
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h26 h42 h45 h58 h59 h61 h62 h64 h119 h120 h122 h126 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u90 := (R u26 Z1269 26)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2268766 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R u62 (R Z3182 u61 61) 62) u64 64) u190 190),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u26 Z847 26),Z4047,(R u26 Z847 26),(R u26 Z847 26)⟩,Z1538,Z2241⟩,⟨⟨(R u7 Z295 7),Z3469,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z998,Z4140,Z998,Z998⟩,(R u1 Z1647 1),Z2416⟩,⟨⟨Z512,Z3854,Z512,Z512⟩,(R Z1158 u119 119),(R Z1820 u164 164),(R u122 Z2581 122)⟩,⟨⟨(R u70 Z674 70),Z3967,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u26 Z1388 26),(R u7 Z1973 7),(R (R (R Z2748 u113 113) u119 119) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u120 Z3295 120),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z898,Z4080,Z898,Z898⟩,Z1563,Z2264⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3545,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1041,(R Z1718 u42 42),Z2436⟩,⟨⟨Z544,Z3912,Z544,Z544⟩,(R u57 (R u26 Z1220 26) 57),Z1841,Z2630⟩,⟨⟨(R u71 Z714 71),Z3989,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1419,(R Z2034 u56 56),Z2786⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3324,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z931,Z4099,Z931,Z931⟩,Z1585,(R Z2324 u105 105)⟩,⟨⟨(R Z391 u137 137),Z3642,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u6 Z1073 6),Z1746,Z2472⟩,⟨⟨Z578,Z3928,Z578,Z578⟩,(R (R (R u26 Z1294 26) u58 58) u154 154),Z1886,Z2663⟩,⟨⟨Z752,Z4005,Z752,Z752⟩,Z1468,(R u122 Z2159 122),(R u120 Z2898 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3385,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z972 u148 148),(R Z4118 u42 42),(R Z972 u148 148),(R Z972 u148 148)⟩,Z1624,Z2382⟩,⟨⟨Z474,Z3743,Z474,Z474⟩,(R u7 Z1113 7),Z1778,(R u57 Z2502 57)⟩,⟨⟨(R Z627 u69 69),Z3951,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1372 u89 89) u123 123),(R u6 Z1925 6),(R u120 Z2690 120)⟩,⟨⟨Z787,Z4026,Z787,Z787⟩,(R u62 (R u26 Z1494 26) 62),Z2203,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3231,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z858,(R Z4066 u42 42),Z858,Z858⟩,Z1543,Z2251⟩,⟨⟨(R u71 Z301 71),Z3473,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1002,Z4146,Z1002,Z1002⟩,(R u1 Z1655 1),Z2421⟩,⟨⟨Z521,Z3897,Z521,Z521⟩,(R Z1186 u56 56),(R Z1824 u164 164),(R u122 Z2585 122)⟩,⟨⟨Z682,Z3973,Z682,Z682⟩,Z1392,(R u7 Z1978 7),Z2753⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3300,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z905,Z4084,Z905,Z905⟩,Z1567,Z2269⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3585,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1051 u69 69),Z1722,Z2450⟩,⟨⟨(R Z553 u140 140),Z3916,(R Z553 u140 140),(R Z553 u140 140)⟩,(R u57 Z1229 57),Z1847,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u71 Z723 71),(R Z3993 u42 42),(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1423 u90 90),(R u120 Z2043 120),Z2817⟩⟩,⟨⟨⟨Z163,Z3351,Z163,Z163⟩,⟨Z939,(R Z4104 u45 45),Z939,Z939⟩,Z1590,Z2329⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3661,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u70 Z1086 70),Z1752,Z2479⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3934,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,Z1333,Z1895,Z2676⟩,⟨⟨Z763,Z4013,Z763,Z763⟩,(R (R Z1479 u89 89) u125 125),(R u122 Z2163 122),(R u120 Z2902 120)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3412,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z976 u148 148),Z4124,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1628,Z2390⟩,⟨⟨Z484,Z3754,Z484,Z484⟩,(R u7 Z1122 7),Z1786,Z2542⟩,⟨⟨(R u6 Z644 6),Z3955,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u26 Z1376 26),(R u70 Z1941 70),Z2697⟩,⟨⟨(R u1 Z795 1),Z4033,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u62 (R u26 Z1500 26) 62),(R (R Z2219 u105 105) u123 123),(R (R u122 (R Z2998 u90 90) 122) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z872,Z4070,Z872,Z872⟩,Z1550,Z2256⟩,⟨⟨(R u71 Z309 71),Z3498,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1025 u5 5),Z4152,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1673 65),Z2427⟩,⟨⟨Z526,Z3902,Z526,Z526⟩,Z1194,Z1830,Z2598⟩,⟨⟨(R u7 Z694 7),Z3979,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1400,(R u71 Z1993 71),(R u62 Z2762 62)⟩⟩,⟨⟨⟨Z88,(R u120 Z3310 120),Z88,Z88⟩,⟨Z919,Z4090,Z919,Z919⟩,Z1572,Z2273⟩,⟨⟨(R u1 Z370 1),Z3610,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1056 u69 69),Z1731,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨Z560,Z3920,Z560,Z560⟩,(R u57 Z1235 57),Z1851,Z2649⟩,⟨⟨(R u71 Z730 71),(R Z3997 u45 45),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1428,(R u120 Z2054 120),Z2821⟩⟩,⟨⟨⟨Z189,Z3372,Z189,Z189⟩,⟨Z948,Z4108,Z948,Z948⟩,(R (R Z1613 u64 64) u160 160),Z2356⟩,⟨⟨(R Z443 u42 42),Z3690,(R Z443 u42 42),(R Z443 u42 42)⟩,(R u70 Z1095 70),Z1763,Z2485⟩,⟨⟨Z610,Z3941,Z610,Z610⟩,(R (R Z1345 u59 59) u155 155),(R u6 Z1912 6),(R u120 Z2680 120)⟩,⟨⟨Z771,Z4018,Z771,Z771⟩,(R u62 Z1485 62),Z2181,(R u120 (R Z2907 u119 119) 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3422,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z981,Z4129,Z981,Z981⟩,Z1634,(R Z2404 u45 45)⟩,⟨⟨Z496,Z3811,Z496,Z496⟩,(R u7 Z1129 7),Z1797,Z2551⟩,⟨⟨(R u6 Z651 6),Z3959,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1380,(R u70 Z1949 70),Z2707⟩,⟨⟨(R u1 Z806 1),(R Z4037 u42 42),(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R Z1529 u90 90) u126 126),Z2223,(R u122 Z3092 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3260 u123 123) u125 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z892 u90 90),Z4076,(R Z892 u90 90),(R Z892 u90 90)⟩,Z1558,Z2260⟩,⟨⟨(R u71 Z313 71),Z3517,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1034,Z4159,Z1034,Z1034⟩,Z1696,Z2432⟩,⟨⟨Z532,Z3906,Z532,Z532⟩,(R u120 Z1202 120),Z1835,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u7 Z701 7),Z3985,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1409,(R Z2005 u119 119),(R u120 Z2780 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3319,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z925,Z4094,Z925,Z925⟩,Z1578,Z2306⟩,⟨⟨(R u1 Z379 1),Z3633,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u6 Z1065 6),Z1742,Z2467⟩,⟨⟨Z574,Z3924,Z574,Z574⟩,(R u26 Z1286 26),Z1880,Z2656⟩,⟨⟨Z745,Z4001,Z745,Z745⟩,(R (R Z1453 u61 61) u157 157),(R (R Z2086 u42 42) u45 45),(R Z2829 u56 56)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3378,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z952,(R (R Z4114 u42 42) u45 45),Z952,Z952⟩,Z1620,Z2362⟩,⟨⟨Z460,Z3701,Z460,Z460⟩,(R u70 Z1102 70),Z1773,(R u57 Z2493 57)⟩,⟨⟨Z618,Z3945,Z618,Z618⟩,Z1356,(R u6 Z1920 6),(R u120 Z2684 120)⟩,⟨⟨Z778,Z4022,Z778,Z778⟩,(R u62 Z1490 62),(R (R Z2193 u59 59) u171 171),(R u120 Z2911 120)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3441,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z986,(R Z4134 u45 45),Z986,Z986⟩,Z1638,Z2412⟩,⟨⟨Z504,Z3820,Z504,Z504⟩,(R u71 Z1144 71),Z1803,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u70 Z667 70),Z3963,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1384,Z1958,(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R u65 Z824 65),Z4041,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1534,Z2231,(R u62 Z3178 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R u62 (R (R Z3183 u58 58) u61 61) 62) u190 190),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z849,Z4063,Z849,Z849⟩,Z1539,Z2242⟩,⟨⟨(R u7 Z296 7),Z3470,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z999,Z4141,Z999,Z999⟩,(R u1 Z1649 1),Z2418⟩,⟨⟨Z513,Z3866,Z513,Z513⟩,Z1163,(R Z1821 u164 164),(R u122 Z2582 122)⟩,⟨⟨(R u70 Z676 70),Z3968,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u26 Z1389 26),(R u7 Z1974 7),(R (R Z2750 u119 119) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3296,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z900,(R Z4081 u45 45),Z900,Z900⟩,Z1564,Z2266⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3546,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1043,(R Z1719 u42 42),Z2437⟩,⟨⟨(R Z550 u140 140),Z3913,(R Z550 u140 140),(R Z550 u140 140)⟩,(R u57 (R u26 Z1223 26) 57),Z1842,(R (R (R Z2641 u113 113) u119 119) u123 123)⟩,⟨⟨(R u71 Z717 71),Z3990,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1420,(R Z2035 u56 56),(R u120 Z2791 120)⟩⟩,⟨⟨⟨Z141,Z3325,Z141,Z141⟩,⟨Z933,Z4101,Z933,Z933⟩,Z1586,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u65 Z396 65),Z3644,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u6 Z1074 6),Z1748,Z2473⟩,⟨⟨Z579,Z3929,Z579,Z579⟩,(R (R (R u26 Z1295 26) u58 58) u154 154),Z1889,Z2667⟩,⟨⟨Z755,Z4006,Z755,Z755⟩,(R (R Z1476 u89 89) u125 125),(R u122 Z2160 122),(R u120 Z2899 120)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3386,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z973 u148 148),(R Z4120 u42 42),(R Z973 u148 148),(R Z973 u148 148)⟩,Z1625,Z2387⟩,⟨⟨Z477,Z3746,Z477,Z477⟩,(R u7 Z1116 7),Z1780,(R u57 Z2503 57)⟩,⟨⟨(R Z628 u69 69),Z3952,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1373 u123 123),(R u70 Z1935 70),(R u120 Z2691 120)⟩,⟨⟨Z789,Z4027,Z789,Z789⟩,(R u62 Z1496 62),Z2205,(R u122 (R u121 Z2974 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u26 Z860 26),Z4067,(R u26 Z860 26),(R u26 Z860 26)⟩,Z1544,Z2253⟩,⟨⟨(R u71 Z302 71),Z3489,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1003,Z4147,Z1003,Z1003⟩,(R u1 Z1658 1),Z2422⟩,⟨⟨Z522,Z3898,Z522,Z522⟩,(R Z1187 u56 56),(R Z1825 u164 164),(R u122 Z2587 122)⟩,⟨⟨Z686,Z3974,Z686,Z686⟩,Z1393,(R Z1979 u167 167),(R u62 Z2758 62)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u120 Z3307 120),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z907,Z4085,Z907,Z907⟩,Z1569,Z2270⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3606,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1053 u69 69),Z1724,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨Z555,(R Z3917 u42 42),Z555,Z555⟩,(R u57 Z1231 57),Z1848,(R (R Z2645 u119 119) u123 123)⟩,⟨⟨(R u71 Z726 71),(R Z3994 u42 42),(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1424 u90 90),(R u120 Z2045 120),Z2818⟩⟩,⟨⟨⟨Z164,Z3352,Z164,Z164⟩,⟨Z942,Z4105,Z942,Z942⟩,(R (R Z1609 u64 64) u160 160),(R u62 Z2343 62)⟩,⟨⟨Z421,Z3663,Z421,Z421⟩,(R u70 Z1089 70),Z1754,Z2482⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3937,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,Z1334,(R Z1900 u69 69),Z2677⟩,⟨⟨Z766,Z4014,Z766,Z766⟩,(R (R Z1480 u89 89) u125 125),(R Z2165 u105 105),(R u120 Z2903 120)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3413,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z977 u148 148),Z4125,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1629,Z2392⟩,⟨⟨Z490,Z3755,Z490,Z490⟩,(R u7 Z1124 7),Z1789,Z2545⟩,⟨⟨(R u6 Z647 6),Z3956,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u26 Z1377 26),(R u70 Z1944 70),Z2700⟩,⟨⟨(R u1 Z798 1),Z4034,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1509,(R (R Z2220 u105 105) u123 123),Z3052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3247,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z875,Z4071,Z875,Z875⟩,Z1552,Z2257⟩,⟨⟨(R u71 Z310 71),Z3500,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1027 u5 5),Z4153,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1679 65),Z2429⟩,⟨⟨Z527,Z3903,Z527,Z527⟩,(R u120 Z1196 120),Z1832,Z2607⟩,⟨⟨(R u7 Z695 7),Z3980,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1406,(R u71 Z1997 71),(R u62 Z2770 62)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3313 u126 126),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z921,(R Z4091 u42 42),Z921,Z921⟩,Z1573,Z2274⟩,⟨⟨(R u1 Z373 1),Z3611,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1057,Z1733,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨Z563,(R Z3921 u45 45),Z563,Z563⟩,(R u26 Z1274 26),Z1852,Z2650⟩,⟨⟨(R u71 Z732 71),(R Z3998 u45 45),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1430,Z2059,Z2823⟩⟩,⟨⟨⟨Z190,Z3373,Z190,Z190⟩,⟨Z949,Z4110,Z949,Z949⟩,Z1615,Z2357⟩,⟨⟨Z448,Z3694,Z448,Z448⟩,(R u70 Z1097 70),Z1768,Z2486⟩,⟨⟨Z612,Z3942,Z612,Z612⟩,(R (R Z1346 u59 59) u155 155),(R u6 Z1914 6),Z2681⟩,⟨⟨Z772,Z4019,Z772,Z772⟩,(R u26 Z1486 26),Z2185,(R u120 (R Z2908 u119 119) 120)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3424,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z982,Z4131,Z982,Z982⟩,Z1635,Z2409⟩,⟨⟨Z500,Z3816,Z500,Z500⟩,(R u7 Z1130 7),Z1798,Z2560⟩,⟨⟨(R u6 Z653 6),Z3960,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1381,(R u70 Z1950 70),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u1 Z811 1),Z4038,(R u1 Z811 1),(R u1 Z811 1)⟩,(R (R Z1530 u90 90) u126 126),Z2228,(R u122 Z3093 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3261 u119 119) u125 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z895 u90 90),Z4077,(R Z895 u90 90),(R Z895 u90 90)⟩,Z1560,Z2261⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3519,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1035,Z4161,Z1035,Z1035⟩,Z1699,Z2433⟩,⟨⟨Z535,Z3909,Z535,Z535⟩,(R u120 Z1204 120),Z1837,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u7 Z703 7),Z3986,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1410,Z2011,(R u120 Z2782 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3320,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z926,Z4095,Z926,Z926⟩,Z1579,Z2311⟩,⟨⟨(R u1 Z382 1),Z3635,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u6 Z1067 6),Z1743,Z2469⟩,⟨⟨Z575,Z3925,Z575,Z575⟩,(R (R (R u26 Z1291 26) u58 58) u154 154),Z1881,Z2657⟩,⟨⟨Z746,Z4002,Z746,Z746⟩,(R (R Z1454 u61 61) u157 157),(R u122 Z2155 122),(R Z2830 u56 56)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3380,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z954,(R Z4115 u42 42),Z954,Z954⟩,Z1621,Z2366⟩,⟨⟨(R Z468 u90 90),Z3703,(R Z468 u90 90),(R Z468 u90 90)⟩,(R u70 Z1103 70),Z1774,(R u57 Z2496 57)⟩,⟨⟨Z619,Z3946,Z619,Z619⟩,Z1365,(R u6 Z1921 6),(R u120 Z2685 120)⟩,⟨⟨Z781,(R Z4023 u45 45),Z781,Z781⟩,(R u62 Z1491 62),(R (R Z2194 u59 59) u171 171),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3443,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z988,(R Z4135 u45 45),Z988,Z988⟩,Z1639,Z2413⟩,⟨⟨Z506,Z3823,Z506,Z506⟩,(R u71 Z1148 71),Z1805,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u70 Z668 70),Z3964,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1385,(R u7 Z1965 7),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u65 Z830 65),Z4042,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1535,Z2232,(R (R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64) u190 190)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u26 Z854 26),Z4064,(R u26 Z854 26),(R u26 Z854 26)⟩,Z1540,Z2243⟩,⟨⟨(R u7 Z297 7),Z3471,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1000,Z4142,Z1000,Z1000⟩,(R u1 Z1650 1),Z2419⟩,⟨⟨Z516,Z3868,Z516,Z516⟩,Z1168,(R Z1822 u164 164),Z2583⟩,⟨⟨(R u70 Z677 70),Z3969,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u26 Z1390 26),(R u7 Z1976 7),(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u120 Z3298 120),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z902,Z4082,Z902,Z902⟩,Z1565,Z2267⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3550,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1045,Z1720,Z2439⟩,⟨⟨(R Z551 u140 140),Z3914,(R Z551 u140 140),(R Z551 u140 140)⟩,(R u57 (R u26 Z1225 26) 57),Z1843,(R (R (R Z2642 u113 113) u119 119) u123 123)⟩,⟨⟨(R u71 Z720 71),Z3991,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1421,Z2038,(R u120 Z2792 120)⟩⟩,⟨⟨⟨Z161,Z3327,Z161,Z161⟩,⟨Z935,(R Z4102 u42 42),Z935,Z935⟩,Z1587,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u65 Z399 65),Z3645,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u6 Z1076 6),Z1749,Z2474⟩,⟨⟨Z580,Z3930,Z580,Z580⟩,Z1322,Z1890,(R Z2670 u56 56)⟩,⟨⟨Z758,Z4009,Z758,Z758⟩,(R (R Z1477 u89 89) u125 125),Z2161,(R u120 Z2900 120)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3388,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z974 u148 148),(R Z4122 u42 42),(R Z974 u148 148),(R Z974 u148 148)⟩,Z1626,Z2388⟩,⟨⟨Z480,Z3749,Z480,Z480⟩,(R u7 Z1118 7),Z1783,(R u57 Z2505 57)⟩,⟨⟨Z633,Z3953,Z633,Z633⟩,(R (R Z1374 u89 89) u123 123),(R u70 Z1938 70),(R u120 Z2692 120)⟩,⟨⟨Z790,Z4029,Z790,Z790⟩,(R u62 Z1497 62),Z2214,(R u122 (R u121 Z2975 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u26 Z863 26),(R Z4068 u45 45),(R u26 Z863 26),(R u26 Z863 26)⟩,Z1547,Z2254⟩,⟨⟨(R u71 Z303 71),Z3491,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1004,Z4148,Z1004,Z1004⟩,(R Z1661 u161 161),Z2424⟩,⟨⟨Z524,Z3900,Z524,Z524⟩,Z1190,Z1826,(R Z2590 u113 113)⟩,⟨⟨(R u7 Z688 7),Z3977,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1394,(R u71 Z1988 71),Z2760⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u120 Z3308 120),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z913,Z4087,Z913,Z913⟩,Z1570,Z2271⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3608,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1054 u69 69),Z1727,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨Z556,(R Z3918 u42 42),Z556,Z556⟩,(R u57 Z1232 57),Z1849,(R (R (R Z2646 u113 113) u119 119) u123 123)⟩,⟨⟨(R u71 Z727 71),Z3995,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1425 u90 90),(R u120 Z2049 120),Z2819⟩⟩,⟨⟨⟨Z187,Z3353,Z187,Z187⟩,⟨Z945,Z4106,Z945,Z945⟩,(R (R Z1610 u64 64) u160 160),(R u62 Z2345 62)⟩,⟨⟨(R u26 Z424 26),Z3670,(R u26 Z424 26),(R u26 Z424 26)⟩,(R u70 Z1091 70),Z1758,Z2483⟩,⟨⟨Z607,Z3938,Z607,Z607⟩,Z1339,(R Z1901 u69 69),(R u120 Z2678 120)⟩,⟨⟨Z768,Z4015,Z768,Z768⟩,Z1481,Z2170,(R u120 Z2904 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3415,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z978,Z4126,Z978,Z978⟩,Z1631,Z2399⟩,⟨⟨Z493,Z3756,Z493,Z493⟩,(R u7 Z1126 7),Z1794,Z2547⟩,⟨⟨(R u6 Z648 6),(R Z3957 u42 42),(R u6 Z648 6),(R u6 Z648 6)⟩,(R u26 Z1378 26),(R u70 Z1946 70),Z2701⟩,⟨⟨(R u1 Z802 1),Z4035,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1510,(R Z2221 u123 123),(R u122 Z3089 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z3258 u119 119) u123 123) u125 125),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z878,Z4072,Z878,Z878⟩,Z1553,Z2258⟩,⟨⟨(R u71 Z311 71),Z3501,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1028 u5 5),Z4155,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R (R Z1687 u105 105) u113 113),Z2430⟩,⟨⟨Z528,Z3904,Z528,Z528⟩,(R u120 Z1198 120),Z1833,Z2613⟩,⟨⟨(R u7 Z697 7),Z3981,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1407,(R u71 Z1999 71),(R u62 Z2771 62)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3317,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z923,Z4092,Z923,Z923⟩,Z1575,Z2275⟩,⟨⟨(R u1 Z376 1),Z3613,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u6 Z1060 6),Z1736,Z2465⟩,⟨⟨Z564,(R Z3922 u45 45),Z564,Z564⟩,(R u26 Z1277 26),(R (R Z1874 u5 5) u45 45),Z2651⟩,⟨⟨Z735,Z3999,Z735,Z735⟩,(R (R Z1450 u61 61) u157 157),(R u57 Z2078 57),Z2824⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3375,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z950,Z4112,Z950,Z950⟩,Z1618,Z2359⟩,⟨⟨Z451,Z3696,Z451,Z451⟩,(R u70 Z1099 70),Z1769,Z2487⟩,⟨⟨Z613,Z3943,Z613,Z613⟩,(R (R Z1347 u59 59) u155 155),(R u6 Z1915 6),Z2682⟩,⟨⟨Z775,Z4020,Z775,Z775⟩,(R u26 Z1487 26),Z2188,(R u120 (R Z2909 u119 119) 120)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3425,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z983,(R Z4132 u45 45),Z983,Z983⟩,Z1636,Z2410⟩,⟨⟨Z501,Z3817,Z501,Z501⟩,(R u71 Z1139 71),Z1799,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u70 Z661 70),(R Z3961 u45 45),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1382,(R u70 Z1951 70),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R Z814 u145 145),(R Z4039 u45 45),(R Z814 u145 145),(R Z814 u145 145)⟩,(R (R Z1532 u90 90) u126 126),Z2229,(R u122 Z3094 122)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3262 u119 119) u123 123),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z896 u90 90),Z4078,(R Z896 u90 90),(R Z896 u90 90)⟩,Z1561,Z2262⟩,⟨⟨Z315,Z3522,Z315,Z315⟩,⟨Z1037,Z4166,Z1037,Z1037⟩,Z1705,Z2434⟩,⟨⟨Z536,Z3910,Z536,Z536⟩,(R u120 Z1207 120),Z1838,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u7 Z704 7),Z3987,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1411,Z2016,(R u120 Z2783 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3321,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z928,Z4096,Z928,Z928⟩,Z1581,Z2317⟩,⟨⟨(R u1 Z383 1),Z3637,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u6 Z1069 6),Z1744,Z2470⟩,⟨⟨Z576,Z3926,Z576,Z576⟩,(R (R (R u26 Z1292 26) u58 58) u154 154),Z1883,Z2661⟩,⟨⟨Z749,Z4003,Z749,Z749⟩,Z1457,Z2156,(R u120 Z2896 120)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3382,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z958,(R Z4116 u42 42),Z958,Z958⟩,Z1622,Z2368⟩,⟨⟨(R Z472 u90 90),Z3706,(R Z472 u90 90),(R Z472 u90 90)⟩,Z1105,Z1775,(R u57 Z2497 57)⟩,⟨⟨Z622,Z3949,Z622,Z622⟩,(R (R Z1370 u89 89) u123 123),(R u6 Z1923 6),(R u120 Z2686 120)⟩,⟨⟨Z784,Z4024,Z784,Z784⟩,(R u26 Z1492 26),(R (R Z2195 u59 59) u171 171),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3445,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z992,(R Z4137 u45 45),Z992,Z992⟩,Z1640,Z2414⟩,⟨⟨Z507,Z3824,Z507,Z507⟩,(R u71 Z1150 71),Z1806,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u70 Z670 70),Z3965,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u26 Z1386 26),(R u7 Z1967 7),Z2736⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4043,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1536,Z2233,(R (R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64) u190 190)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3211,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u26 Z856 26),Z4065,(R u26 Z856 26),(R u26 Z856 26)⟩,Z1541,Z2250⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3472,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1001,Z4144,Z1001,Z1001⟩,(R u1 Z1653 1),Z2420⟩,⟨⟨Z519,Z3896,Z519,Z519⟩,Z1174,(R Z1823 u164 164),(R u122 Z2584 122)⟩,⟨⟨(R u70 Z679 70),Z3970,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u26 Z1391 26),(R u7 Z1977 7),(R (R (R Z2752 u113 113) u119 119) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u120 Z3299 120),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z903,Z4083,Z903,Z903⟩,Z1566,Z2268⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3582,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1048,Z1721,Z2448⟩,⟨⟨(R Z552 u140 140),Z3915,(R Z552 u140 140),(R Z552 u140 140)⟩,(R u57 (R u26 Z1226 26) 57),Z1846,(R (R Z2643 u113 113) u119 119)⟩,⟨⟨(R u71 Z721 71),Z3992,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1422 u90 90),Z2042,(R Z2804 u126 126)⟩⟩,⟨⟨⟨Z162,Z3328,Z162,Z162⟩,⟨Z937,Z4103,Z937,Z937⟩,Z1589,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u65 Z405 65),Z3651,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u6 Z1077 6),Z1751,Z2475⟩,⟨⟨(R Z601 u5 5),Z3933,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1328,Z1892,(R u120 Z2674 120)⟩,⟨⟨Z760,Z4010,Z760,Z760⟩,(R Z1478 u125 125),(R u122 Z2162 122),(R u120 Z2901 120)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3390,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z975 u148 148),(R Z4123 u45 45),(R Z975 u148 148),(R Z975 u148 148)⟩,Z1627,Z2389⟩,⟨⟨Z481,Z3753,Z481,Z481⟩,(R u7 Z1120 7),Z1784,Z2541⟩,⟨⟨(R u6 Z642 6),Z3954,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1375,(R u70 Z1940 70),Z2693⟩,⟨⟨Z792,Z4031,Z792,Z792⟩,(R u62 (R u26 Z1499 26) 62),(R (R Z2217 u105 105) u123 123),(R u122 (R u121 Z2980 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z868,Z4069,Z868,Z868⟩,Z1549,Z2255⟩,⟨⟨(R u71 Z308 71),Z3495,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1022,Z4150,Z1022,Z1022⟩,(R u65 Z1670 65),Z2425⟩,⟨⟨Z525,Z3901,Z525,Z525⟩,(R u120 Z1193 120),Z1828,Z2594⟩,⟨⟨(R u7 Z691 7),Z3978,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1395,(R u71 Z1991 71),(R u62 Z2761 62)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3309,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z916,Z4089,Z916,Z916⟩,Z1571,Z2272⟩,⟨⟨Z368,Z3609,Z368,Z368⟩,(R Z1055 u69 69),Z1730,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z559,Z3919,Z559,Z559⟩,(R u57 Z1234 57),Z1850,Z2647⟩,⟨⟨(R u71 Z729 71),Z3996,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1427 u90 90),(R u120 Z2051 120),Z2820⟩⟩,⟨⟨⟨Z188,Z3355,Z188,Z188⟩,⟨Z947,Z4107,Z947,Z947⟩,(R (R Z1612 u64 64) u160 160),(R (R Z2351 u42 42) u45 45)⟩,⟨⟨(R u26 Z433 26),Z3689,(R u26 Z433 26),(R u26 Z433 26)⟩,(R u70 Z1093 70),Z1760,Z2484⟩,⟨⟨Z609,Z3940,Z609,Z609⟩,(R (R Z1344 u59 59) u155 155),Z1905,(R u120 Z2679 120)⟩,⟨⟨Z769,Z4017,Z769,Z769⟩,(R u26 Z1482 26),Z2179,(R u120 (R Z2906 u119 119) 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3417,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z979,Z4127,Z979,Z979⟩,Z1633,Z2401⟩,⟨⟨Z495,Z3793,Z495,Z495⟩,(R u7 Z1127 7),Z1795,Z2548⟩,⟨⟨(R u6 Z650 6),(R Z3958 u42 42),(R u6 Z650 6),(R u6 Z650 6)⟩,(R u26 Z1379 26),(R u70 Z1947 70),Z2704⟩,⟨⟨(R u1 Z804 1),Z4036,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1528 u90 90),(R (R Z2222 u105 105) u123 123),(R u122 Z3091 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z3259 u119 119) u123 123) u125 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z884,Z4074,Z884,Z884⟩,Z1555,Z2259⟩,⟨⟨(R u71 Z312 71),Z3505,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1032,Z4157,Z1032,Z1032⟩,Z1693,Z2431⟩,⟨⟨Z529,Z3905,Z529,Z529⟩,Z1200,Z1834,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u7 Z700 7),Z3982,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1408,(R u71 Z2002 71),(R Z2776 u56 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3318,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z924,(R Z4093 u45 45),Z924,Z924⟩,Z1576,Z2304⟩,⟨⟨(R u1 Z377 1),Z3632,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u6 Z1063 6),Z1741,Z2466⟩,⟨⟨Z570,Z3923,Z570,Z570⟩,(R u26 Z1280 26),(R (R Z1876 u5 5) u45 45),Z2655⟩,⟨⟨Z739,Z4000,Z739,Z739⟩,(R (R Z1451 u61 61) u157 157),(R u57 Z2080 57),(R Z2828 u56 56)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3376,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z951,(R Z4113 u42 42),Z951,Z951⟩,Z1619,Z2360⟩,⟨⟨Z454,Z3697,Z454,Z454⟩,(R u70 Z1100 70),Z1772,(R u57 Z2490 57)⟩,⟨⟨Z616,Z3944,Z616,Z616⟩,Z1353,(R u6 Z1918 6),Z2683⟩,⟨⟨Z777,(R Z4021 u42 42),Z777,Z777⟩,(R u62 (R u26 Z1488 26) 62),(R (R Z2191 u59 59) u171 171),(R u120 (R Z2910 u119 119) 120)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3427,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z984,(R Z4133 u45 45),Z984,Z984⟩,Z1637,Z2411⟩,⟨⟨Z503,Z3818,Z503,Z503⟩,(R u71 Z1142 71),Z1800,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u70 Z664 70),(R Z3962 u45 45),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1383,Z1952,(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R u65 Z821 65),Z4040,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R Z1533 u90 90) u126 126),Z2230,(R Z3103 u123 123)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R Z3263 u119 119) u123 123) u125 125),Z35,Z35⟩,⟨(R Z897 u90 90),(R Z4079 u42 42),(R Z897 u90 90),(R Z897 u90 90)⟩,Z1562,Z2263⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3524,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1039,(R Z1715 u42 42),Z2435⟩,⟨⟨Z538,Z3911,Z538,Z538⟩,Z1210,Z1839,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u7 Z706 7),Z3988,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1418,Z2022,Z2785⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3323,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z929,Z4097,Z929,Z929⟩,Z1584,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u1 Z386 1),Z3641,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u6 Z1071 6),Z1745,Z2471⟩,⟨⟨Z577,Z3927,Z577,Z577⟩,(R (R (R u26 Z1293 26) u58 58) u154 154),Z1884,Z2662⟩,⟨⟨Z751,Z4004,Z751,Z751⟩,Z1462,(R u122 Z2157 122),(R u120 Z2897 120)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3384,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z963,(R Z4117 u42 42),Z963,Z963⟩,Z1623,(R Z2381 u126 126)⟩,⟨⟨(R Z473 u90 90),Z3742,(R Z473 u90 90),(R Z473 u90 90)⟩,Z1110,Z1777,(R u57 Z2499 57)⟩,⟨⟨Z625,Z3950,Z625,Z625⟩,(R (R Z1371 u89 89) u123 123),(R u6 Z1924 6),Z2689⟩,⟨⟨Z786,Z4025,Z786,Z786⟩,(R u26 Z1493 26),(R (R Z2196 u59 59) u171 171),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3446,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z994,(R Z4139 u45 45),Z994,Z994⟩,(R u1 Z1644 1),Z2415⟩,⟨⟨Z510,Z3825,Z510,Z510⟩,(R u71 Z1153 71),Z1812,(R u122 Z2578 122)⟩,⟨⟨(R u70 Z673 70),Z3966,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u26 Z1387 26),(R u7 Z1968 7),(R (R (R Z2747 u113 113) u119 119) u125 125)⟩,⟨⟨Z845,Z4045,Z845,Z845⟩,Z1537,Z2240,(R (R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64) u190 190)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2268766 ok2268766)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2471399 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7449747505) (lf 155653) (lf 155653)) (node (lf 2885984291) (lf 3309933) (lf 2885984291) (lf 2885984291)) (lf 1564831) (lf 136903762043081)) (node (node (lf 385041) (lf 17249018081) (lf 385041) (lf 385041)) (node (lf 10920724719606218145828) (lf 15301640197) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 125908377247941) (lf 123709890928845)) (node (node (lf 117110136348821) (lf 3424547) (lf 117110136348821) (lf 117110136348821)) (node (lf 11745452199) (lf 15301640209) (lf 11745452199) (lf 11745452199)) (lf 12175328513094859710530) (lf 123710025212065)) (node (node (lf 120407194837147) (lf 3490121) (lf 120407194837147) (lf 120407194837147)) (node (lf 1515673) (lf 119860189937736) (lf 1515673) (lf 1515673)) (lf 6510223433) (lf 128108474212521))) (node (node (node (lf 1335443) (lf 136904835801273) (lf 1335443) (lf 1335443)) (node (lf 55528357437477) (lf 3375481) (lf 55528357437477) (lf 55528357437477)) (lf 12685025441) (lf 9150562459341049888920)) (node (node (lf 1695903) (lf 3547567) (lf 1695903) (lf 1695903)) (node (lf 8560118009301034107016) (lf 10200743943) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 98531217821735768159698950) (lf 69825498701915)) (node (node (lf 10671562903) (lf 3522857) (lf 10671562903) (lf 10671562903)) (node (lf 3557187619) (lf 116558433779736) (lf 3557187619) (lf 3557187619)) (lf 1679437) (lf 6913040483)) (node (node (lf 6241624093) (lf 3277139) (lf 6241624093) (lf 6241624093)) (node (lf 34638710399027) (lf 139652204838996) (lf 34638710399027) (lf 34638710399027)) (lf 5839151123) (lf 13355938164155175485482))) (node (node (node (lf 319495) (lf 1794235) (lf 319495) (lf 319495)) (node (lf 8412490009117514285188) (lf 3359103) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 5570601027) (lf 14832853195)) (node (node (lf 5570207763) (lf 3326223) (lf 5570207763) (lf 5570207763)) (node (lf 1053944578930204834) (lf 15033171975) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 44535120453701) (lf 123710025195727)) (node (node (lf 10330320810210796666888) (lf 3178809) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 11363446580124630417428) (lf 123156577386536) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14832738501) (lf 128108474179749)) (node (node (lf 4228128799) (lf 3490139) (lf 4228128799) (lf 4228128799)) (node (lf 33539064504365) (lf 125359358771296) (lf 33539064504365) (lf 33539064504365)) (lf 121510330671253) (lf 8389435469))) (node (node (node (lf 630801) (lf 17249067247) (lf 630801) (lf 630801)) (node (lf 11745419427) (lf 11274616837) (lf 11745419427) (lf 11745419427)) (lf 46734412161093) (lf 68725987057741)) (node (node (lf 46732801122323) (lf 3473689) (lf 46732801122323) (lf 46732801122323)) (node (lf 846773498580123812) (lf 11274616849) (lf 846773498580123812) (lf 846773498580123812)) (lf 128107668906181) (lf 9371954918371161129118)) (node (node (lf 7969714099905612644488) (lf 3457347) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12349390998) (lf 136351522422836) (lf 12349390998) (lf 12349390998)) (lf 14966989007) (lf 131407277777063)) (node (node (lf 14966579351) (lf 3228003) (lf 14966579351) (lf 14966579351)) (node (lf 12685058205) (lf 138554169589866) (lf 12685058205) (lf 12685058205)) (lf 122610110881991) (lf 69826438324303)))) (node (node (node (node (lf 286727) (lf 811059) (lf 286727) (lf 286727)) (node (lf 6644097059) (lf 3441009) (lf 6644097059) (lf 6644097059)) (lf 12819325087) (lf 136904298930389)) (node (node (lf 647175) (lf 3195139) (lf 647175) (lf 647175)) (node (lf 10920724719606218129416) (lf 15704342533) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 8412670172896167501956) (lf 139103322218653)) (node (node (lf 7822230220957885309060) (lf 3227941) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16040452263) (lf 15704342545) (lf 16040452263) (lf 16040452263)) (lf 120410416455883) (lf 123709890961617)) (node (node (lf 837756402579759250) (lf 3244363) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16711622809) (lf 128656283091016) (lf 16711622809) (lf 16711622809)) (lf 123709085573321) (lf 1049465172316979368))) (node (node (node (lf 1089541) (lf 136904768684216) (lf 1089541) (lf 1089541)) (node (lf 88255274414894044026257412) (lf 3473785) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 17248493745) (lf 52233044189267)) (node (node (lf 139273) (lf 3227913) (lf 139273) (lf 139273)) (node (lf 32438747488291) (lf 12080021511) (lf 32438747488291) (lf 32438747488291)) (lf 118211393167559) (lf 53332690001951)) (node (node (lf 118208171532435) (lf 3260715) (lf 118208171532435) (lf 118208171532435)) (node (lf 1482805) (lf 125354526933016) (lf 1482805) (lf 1482805)) (lf 630859) (lf 7181492323)) (node (node (lf 12684861595) (lf 3473749) (lf 12684861595) (lf 12684861595)) (node (lf 33539064422427) (lf 126458199326806) (lf 33539064422427) (lf 33539064422427)) (lf 1744981) (lf 876621))) (node (node (node (lf 1368199) (lf 208915598639164) (lf 1368199) (lf 1368199)) (node (lf 56627600613411) (lf 3473791) (lf 56627600613411) (lf 56627600613411)) (lf 6644359235) (lf 53332555817045)) (node (node (lf 3422773267) (lf 3178773) (lf 3422773267) (lf 3422773267)) (node (lf 368683) (lf 15435874311) (lf 368683) (lf 368683)) (lf 1477224663142154308) (lf 140202833862871)) (node (node (lf 10330428900450345582600) (lf 3391803) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 103915996881045) (lf 136350717116456) (lf 103915996881045) (lf 103915996881045)) (lf 5436465223) (lf 15369535652)) (node (node (lf 6375596059) (lf 3342685) (lf 6375596059) (lf 6375596059)) (node (lf 68723570860061) (lf 138553498501216) (lf 68723570860061) (lf 68723570860061)) (lf 120960574849172) (lf 7449960551))) (node (node (node (lf 368669) (lf 17114718399) (lf 368669) (lf 368669)) (node (lf 8486285992611741450374) (lf 12482723845) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 97926090784102505085681668) (lf 105180088500219139439820828)) (node (node (lf 46732801187861) (lf 3195163) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449485359) (lf 12482723857) (lf 7449485359) (lf 7449485359)) (lf 7969930299079227113608) (lf 53332690051153)) (node (node (lf 7969822190145161560200) (lf 3227973) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 31339638497305) (lf 116560715481146) (lf 31339638497305) (lf 31339638497305)) (lf 16040714443) (lf 130857454854310)) (node (node (lf 53328528793625) (lf 3391845) (lf 53328528793625) (lf 53328528793625)) (node (lf 139100905971885) (lf 139654889193596) (lf 139100905971885) (lf 139100905971885)) (lf 122060287959238) (lf 140203773485287)))) (node (node (node (node (lf 548899) (lf 3080313) (lf 548899) (lf 548899)) (node (lf 11476967587) (lf 3539313) (lf 11476967587) (lf 11476967587)) (lf 12819341497) (lf 136903762026649)) (node (node (lf 9961593105864873607174) (lf 3260675) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128105521160359) (lf 16912449541) (lf 128105521160359) (lf 128105521160359)) (lf 56629748359235) (lf 8265136760400524181660)) (node (node (lf 47830836387863) (lf 3260711) (lf 47830836387863) (lf 47830836387863)) (node (lf 3288719401) (lf 16912449553) (lf 3288719401) (lf 3288719401)) (lf 129207314784459) (lf 141302345441489)) (node (node (lf 1946378261) (lf 3440975) (lf 1946378261) (lf 1946378261)) (node (lf 101716973658265) (lf 117661971955796) (lf 101716973658265) (lf 101716973658265)) (lf 1008921229322158224) (lf 7449960523))) (node (node (node (lf 565253) (lf 2072811) (lf 565253) (lf 565253)) (node (lf 99517413499043) (lf 3219847) (lf 99517413499043) (lf 99517413499043)) (lf 1153025970829459632) (lf 52232909905995)) (node (node (lf 1187977) (lf 3260685) (lf 1187977) (lf 1187977)) (node (lf 10994736874783114616866) (lf 13422362631) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 127007486173379) (lf 69825364451415)) (node (node (lf 1253401) (lf 3211569) (lf 1253401) (lf 1253401)) (node (lf 33538661834773) (lf 138548666662936) (lf 33538661834773) (lf 33538661834773)) (lf 6241755205) (lf 7181459491)) (node (node (lf 14832378013) (lf 3408215) (lf 14832378013) (lf 14832378013)) (node (lf 32439015923739) (lf 139652339056726) (lf 32439015923739) (lf 32439015923739)) (lf 1531274456545771588) (lf 7181475885))) (node (node (node (lf 79791760533807327459983364) (lf 2089087) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10847144907794660253702) (lf 1105925) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 13624713411) (lf 51133398294605)) (node (node (lf 10403094675) (lf 3162391) (lf 10403094675) (lf 10403094675)) (node (lf 368677) (lf 16643981319) (lf 368677) (lf 368677)) (lf 1477224663142154248) (lf 122610245099727)) (node (node (lf 119307280507029) (lf 3277117) (lf 119307280507029) (lf 119307280507029)) (node (lf 103366241058964) (lf 109963242962996) (lf 103366241058964) (lf 103366241058964)) (lf 6375989323) (lf 61029808365607)) (node (node (lf 86441664369572614550798358) (lf 3342687) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 11658900734477227884572) (lf 136354743648356) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 47834326425623) (lf 8523735143))) (node (node (node (lf 1286289) (lf 141304359002361) (lf 1286289) (lf 1286289)) (node (lf 22542605918217) (lf 14227767301) (lf 22542605918217) (lf 22542605918217)) (lf 117111478853827) (lf 105181121531399715324264476)) (node (node (lf 99516071190675) (lf 3522847) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228243495) (lf 14227767313) (lf 4228243495) (lf 4228243495)) (lf 8560262142083443753096) (lf 1585320401457348688)) (node (node (lf 50029725442067) (lf 3211591) (lf 50029725442067) (lf 50029725442067)) (node (lf 1405154423310975000) (lf 125356808634426) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 8781650092566125297862) (lf 136904835916005)) (node (node (lf 10805829785) (lf 3359079) (lf 10805829785) (lf 10805829785)) (lf 69823216705583) (lf 122060220711062) (lf 140203773452463)))) (node (node (node (node (lf 1597573) (lf 25233924152) (lf 1597573) (lf 1597573)) (node (lf 29139809902627) (lf 3473779) (lf 29139809902627) (lf 29139809902627)) (lf 17248542897) (lf 136903761928345)) (node (node (lf 1302663) (lf 3416479) (lf 1302663) (lf 1302663)) (node (lf 128105521225897) (lf 139271) (lf 128105521225897) (lf 128105521225897)) (lf 56630687883331) (lf 9298167940976408625308)) (node (node (lf 10256777031044682629126) (lf 3408169) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11879702697) (lf 92369177608216) (lf 11879702697) (lf 11879702697)) (lf 129207314768067) (lf 9445746397716005191840)) (node (node (lf 4093911069) (lf 3211601) (lf 4093911069) (lf 4093911069)) (node (lf 16711622825) (lf 126458065109076) (lf 16711622825) (lf 16711622825)) (lf 5704933443) (lf 7181262891))) (node (node (node (lf 1613957) (lf 2089179) (lf 1613957) (lf 1613957)) (node (lf 125905692598437) (lf 3441021) (lf 125905692598437) (lf 125905692598437)) (lf 1153024871049330848) (lf 12765561280206010400794)) (node (node (lf 1204243) (lf 3211535) (lf 1204243) (lf 1204243)) (node (lf 102816082649251) (lf 14362001415) (lf 102816082649251) (lf 102816082649251)) (lf 8486430125394151096454) (lf 69825364418639)) (node (node (lf 18143619768329) (lf 3424565) (lf 18143619768329) (lf 18143619768329)) (node (lf 33538661720085) (lf 109962437656616) (lf 33538661720085) (lf 33538661720085)) (lf 13758980293) (lf 6778806309)) (node (node (lf 8117414157133615939732) (lf 3539287) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11584825526706189451290) (lf 128657491050586) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 1531274456545656852) (lf 827469))) (node (node (node (lf 7379382255801213173892) (lf 210015244501054) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127004935774371) (lf 1089553) (lf 127004935774371) (lf 127004935774371)) (lf 46734143692867) (lf 68725718605853)) (node (node (lf 29138736029715) (lf 3326231) (lf 29138736029715) (lf 29138736029715)) (node (lf 12684992683) (lf 17046683655) (lf 12684992683) (lf 12684992683)) (lf 119311039013063) (lf 140202699579551)) (node (node (lf 119307817394325) (lf 3309887) (lf 119307817394325) (lf 119307817394325)) (node (lf 12416508055) (lf 123157382692916) (lf 12416508055) (lf 12416508055)) (lf 7449862223) (lf 1612345298024710182)) (node (node (lf 14966595743) (lf 3473761) (lf 14966595743) (lf 14966595743)) (node (lf 16980091067) (lf 136354877866086) (lf 16980091067) (lf 16980091067)) (lf 1540282755446358038) (lf 8523735087))) (node (node (node (lf 1679517) (lf 17249067233) (lf 1679517) (lf 1679517)) (node (lf 31339370061861) (lf 14630469637) (lf 31339370061861) (lf 31339370061861)) (lf 125908377182403) (lf 123709890977949)) (node (node (lf 117110136283283) (lf 3277089) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702699) (lf 14630469649) (lf 11879702699) (lf 11879702699)) (lf 50033081278531) (lf 1585320401457250336)) (node (node (lf 50031738707987) (lf 3375433) (lf 50031738707987) (lf 50031738707987)) (node (lf 12416622761) (lf 138550948364346) (lf 12416622761) (lf 12416622761)) (lf 6510223439) (lf 136904835915945)) (node (node (lf 15100813465) (lf 3506535) (lf 15100813465) (lf 15100813465)) (lf 1432213954964602910) (lf 119311441764505) (lf 1144045712696787118))))) (node (node (node (node (node (lf 286725) (lf 663601) (lf 286725) (lf 286725)) (node (lf 6644080675) (lf 3285391) (lf 6644080675) (lf 6644080675)) (lf 2089151) (lf 119311441666201)) (node (node (lf 647185) (lf 1157564759124410592) (lf 647185) (lf 647185)) (node (lf 10920688686960707141640) (lf 15301910628) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 7822338331541218279556) (lf 139103322218709)) (node (node (lf 6641530511650192507012) (lf 3457315) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819226795) (lf 15302008932) (lf 12819226795) (lf 12819226795)) (lf 12175328519692063703115) (lf 123710025179297)) (node (node (lf 120407060603027) (lf 3539273) (lf 120407060603027) (lf 120407060603027)) (node (lf 2039993) (lf 123158724870216) (lf 2039993) (lf 2039993)) (lf 101553310987325458780586000) (lf 136904835670185))) (node (node (node (lf 1597587) (lf 140754200363224) (lf 1597587) (lf 1597587)) (node (lf 55528894308389) (lf 3408249) (lf 55528894308389) (lf 55528894308389)) (lf 17248526513) (lf 9150593986187843141784)) (node (node (lf 1695919) (lf 3383707) (lf 1695919) (lf 1695919)) (node (lf 1400875) (lf 10201653272) (lf 1400875) (lf 1400875)) (lf 113812943986883) (lf 53332690034719)) (node (node (lf 118208171548823) (lf 3162411) (lf 118208171548823) (lf 118208171548823)) (node (lf 3557187603) (lf 117657945423896) (lf 3557187603) (lf 3557187603)) (lf 5436448843) (lf 7181475939)) (node (node (lf 85837127663781805736280084) (lf 3375445) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 34638710399019) (lf 119861129461846) (lf 34638710399019) (lf 34638710399019)) (lf 6107586627) (lf 130857655943338))) (node (node (node (lf 581639) (lf 1144052859522465978) (lf 581639) (lf 581639)) (node (lf 8412526040113556504708) (lf 3383707) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 6644342851) (lf 14967070923)) (node (node (lf 1812127763) (lf 3391763) (lf 1812127763) (lf 1812127763)) (node (lf 1053944579064422562) (lf 15033491552) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 40136939708425) (lf 140202833862875)) (node (node (lf 10330428900450345598996) (lf 3211577) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11363464594523139899412) (lf 125355600674856) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 990906280989769924) (lf 15571132612)) (node (node (lf 6375612447) (lf 3178845) (lf 6375612447) (lf 6375612447)) (node (lf 33539064504349) (lf 126458870415456) (lf 33539064504349) (lf 33539064504349)) (lf 120960776315076) (lf 8389435437))) (node (node (node (lf 237573) (lf 17249067231) (lf 237573) (lf 237573)) (node (lf 127005338427555) (lf 11275378728) (lf 127005338427555) (lf 127005338427555)) (lf 55530505183301) (lf 68725987057693)) (node (node (lf 29139004497941) (lf 3490073) (lf 29139004497941) (lf 29139004497941)) (node (lf 1433647) (lf 11275477032) (lf 1433647) (lf 1433647)) (lf 128106595131529) (lf 9371954918370892693662)) (node (node (lf 7969822190145161576596) (lf 3490115) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 104465954029718) (lf 138550545711156) (lf 104465954029718) (lf 104465954029718)) (lf 16040730831) (lf 128108608413863)) (node (node (lf 14966841503) (lf 3309923) (lf 14966841503) (lf 14966841503)) (node (lf 16980091061) (lf 139653681234026) (lf 16980091061) (lf 16980091061)) (lf 122610110881943) (lf 69826438324271)))) (node (node (node (node (lf 548871) (lf 679987) (lf 548871) (lf 548871)) (node (lf 6644129827) (lf 3457393) (lf 6644129827) (lf 6644129827)) (lf 17114325179) (lf 123709622493337)) (node (node (lf 385055) (lf 3219847) (lf 385055) (lf 385055)) (node (lf 97318121824421) (lf 15704563818) (lf 97318121824421) (lf 97318121824421)) (lf 1630279) (lf 139103053717709)) (node (node (lf 1237015) (lf 3309861) (lf 1237015) (lf 1237015)) (node (lf 16040583343) (lf 15704662122) (lf 16040583343) (lf 16040583343)) (lf 129206509478091) (lf 141302345474265)) (node (node (lf 981871590655615122) (lf 3260747) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12416622761) (lf 136352864600136) (lf 12416622761) (lf 12416622761)) (lf 123709085556937) (lf 1117020816129196200))) (node (node (node (lf 73733) (lf 1153058409375531192) (lf 73733) (lf 73733)) (node (lf 95119098552483) (lf 3506553) (lf 95119098552483) (lf 95119098552483)) (lf 17248493729) (lf 52233044189211)) (node (node (lf 270353) (lf 3178765) (lf 270353) (lf 270353)) (node (lf 58827831894059) (lf 12080701492) (lf 58827831894059) (lf 58827831894059)) (lf 127007486189767) (lf 69825498701903)) (node (node (lf 14429642899) (lf 3309867) (lf 14429642899) (lf 14429642899)) (node (lf 33538930286643) (lf 126454038577176) (lf 33538930286643) (lf 33538930286643)) (lf 5436448837) (lf 6913024067)) (node (node (lf 14832345243) (lf 3490133) (lf 14832345243) (lf 14832345243)) (node (lf 34638576115755) (lf 128657222615126) (lf 34638576115755) (lf 34638576115755)) (lf 51132995625029) (lf 876589))) (node (node (node (lf 1630343) (lf 17249050845) (lf 1630343) (lf 1630343)) (node (lf 56628003282983) (lf 3506559) (lf 56628003282983) (lf 56628003282983)) (lf 6644392003) (lf 53332555817037)) (node (node (lf 5570256915) (lf 3195157) (lf 5570256915) (lf 5570256915)) (node (lf 3288703013) (lf 15436144742) (lf 3288703013) (lf 3288703013)) (lf 12101424440460528091144) (lf 123710025162911)) (node (node (lf 88520954929301) (lf 3440955) (lf 88520954929301) (lf 88520954929301)) (node (lf 103366442524836) (lf 138549740404776) (lf 103366442524836) (lf 103366442524836)) (lf 6376005711) (lf 127558718357668)) (node (node (lf 4228112407) (lf 3211615) (lf 4228112407) (lf 4228112407)) (node (lf 68723570810925) (lf 139653010145376) (lf 68723570810925) (lf 68723570810925)) (lf 990910679573102740) (lf 8523735147))) (node (node (node (lf 630813) (lf 17114587327) (lf 630813) (lf 630813)) (node (lf 1384489) (lf 12483338298) (lf 1384489) (lf 1384489)) (lf 97926681079912863791333380) (lf 105181121531399715726983196)) (node (node (lf 83417800140907063963435012) (lf 3244315) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3154468903) (lf 12483436602) (lf 3154468903) (lf 3154468903)) (lf 8560226109437932765320) (lf 53332690051105)) (node (node (lf 1269787) (lf 3260741) (lf 1269787) (lf 1269787)) (node (lf 66524279119913) (lf 117660227125306) (lf 66524279119913) (lf 66524279119913)) (lf 14966972615) (lf 127558852591782)) (node (node (lf 53328528777241) (lf 3424613) (lf 53328528777241) (lf 53328528777241)) (lf 139100905971869) (lf 122060287959190) (lf 131407411994831)))) (node (node (node (node (lf 9518817198302440767492) (lf 25233924152) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11476983971) (lf 3359091) (lf 11476983971) (lf 11476983971)) (lf 12819341473) (lf 136904298930377)) (node (node (lf 1302673) (lf 3285391) (lf 1302673) (lf 1302673)) (node (lf 128104984289445) (lf 16912523388) (lf 128104984289445) (lf 128104984289445)) (lf 47834058006599) (lf 9298167940976811344028)) (node (node (lf 47830836371475) (lf 3309863) (lf 47830836371475) (lf 47830836371475)) (node (lf 3288703017) (lf 16912621692) (lf 3288703017) (lf 3288703017)) (lf 120410416439491) (lf 123709622460577)) (node (node (lf 4093878299) (lf 3457359) (lf 4093878299) (lf 4093878299)) (node (lf 136901614280873) (lf 119860995244116) (lf 136901614280873) (lf 136901614280873)) (lf 1008921229187940496) (lf 7449960491))) (node (node (node (lf 1122437) (lf 2072795) (lf 1122437) (lf 1122437)) (node (lf 125905692565667) (lf 3375485) (lf 125905692565667) (lf 125905692565667)) (lf 1153025970829459616) (lf 12765570287955625001034)) (node (node (lf 1319057) (lf 3293453) (lf 1319057) (lf 1319057)) (node (lf 10994736881380184383522) (lf 13422878792) (lf 10994736881380184383522) (lf 10994736881380184383522)) (lf 127008023044291) (lf 52232909938719)) (node (node (lf 18143619768341) (lf 3309873) (lf 18143619768341) (lf 18143619768341)) (node (lf 29140480991253) (lf 139648178307096) (lf 29140480991253) (lf 29140480991253)) (lf 630853) (lf 106993846205060452603936802)) (node (node (lf 12684861589) (lf 3424599) (lf 12684861589) (lf 12684861589)) (node (lf 11584834534455804051498) (lf 123159932829786) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 1531274456545771540) (lf 8389484621))) (node (node (node (lf 79791760605864921497911300) (lf 69826438225983) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 10847144907794593103878) (lf 1089543) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 13624729795) (lf 68725718605909)) (node (node (lf 10403111059) (lf 3211543) (lf 10403111059) (lf 10403111059)) (node (lf 499757) (lf 16644104312) (lf 499757) (lf 499757)) (lf 1477224663142137864) (lf 140202699612375)) (node (node (lf 88520954929289) (lf 3162431) (lf 88520954929289) (lf 88520954929289)) (node (lf 846777897163456660) (lf 116560312827956) (lf 846777897163456660) (lf 846777897163456660)) (lf 7449731147) (lf 61029808136231)) (node (node (lf 10805829787) (lf 3375457) (lf 10805829787) (lf 10805829787)) (node (lf 12685107381) (lf 138553766936676) (lf 12685107381) (lf 12685107381)) (lf 52232641372183) (lf 7449927759))) (node (node (node (lf 1417361) (lf 17249067261) (lf 1417361) (lf 1417361)) (node (lf 31339370061863) (lf 14228168788) (lf 31339370061863) (lf 31339370061863)) (lf 125907571876035) (lf 123709890978005)) (node (node (lf 117108257235091) (lf 3178785) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449468967) (lf 14228267092) (lf 7449468967) (lf 7449468967)) (lf 1663051) (lf 12986944728738600452128)) (node (node (lf 50031738724379) (lf 3227975) (lf 50031738724379) (lf 50031738724379)) (node (lf 1405189058262892568) (lf 126456320278586) (lf 1405189058262892568) (lf 1405189058262892568)) (lf 1712209) (lf 128108608659657)) (node (node (lf 15100813471) (lf 3408231) (lf 15100813471) (lf 15100813471)) (lf 69823216705567) (lf 123709622509781) (lf 1144045712696983758)))) (node (node (node (node (lf 1204359) (lf 141303956185305) (lf 1204359) (lf 1204359)) (node (lf 55528088969251) (lf 3506547) (lf 55528088969251) (lf 55528088969251)) (lf 17248542881) (lf 9150593986187843240136)) (node (node (lf 1433735) (lf 3449251) (lf 1433735) (lf 1433735)) (node (lf 6789194545579406164104) (lf 1187847) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 56630687948871) (lf 1826911)) (node (node (lf 87421443301523) (lf 3424553) (lf 87421443301523) (lf 87421443301523)) (node (lf 11879686313) (lf 98966247473176) (lf 11879686313) (lf 11879686313)) (lf 981897982156300482) (lf 9445746397716005126304)) (node (node (lf 6241394717) (lf 3342673) (lf 6241394717) (lf 6241394717)) (node (lf 16711622809) (lf 128657088397396) (lf 16711622809) (lf 16711622809)) (lf 5704933395) (lf 61030076801099))) (node (node (node (lf 1105927) (lf 2089147) (lf 1105927) (lf 1105927)) (node (lf 125906229469349) (lf 3473789) (lf 125906229469349) (lf 125906229469349)) (lf 1597507) (lf 12765570287405265141786)) (node (node (lf 1543675923) (lf 3244303) (lf 1543675923) (lf 1543675923)) (node (lf 837765199746654370) (lf 14362402902) (lf 837765199746654370) (lf 837765199746654370)) (lf 8486466157489772093574) (lf 69825364418591)) (node (node (lf 31338296188951) (lf 3473717) (lf 31338296188951) (lf 31338296188951)) (node (lf 93089501971846011145191444) (lf 116559507521576) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 14832738507) (lf 55531981545509)) (node (node (lf 1302559) (lf 3359067) (lf 1302559) (lf 1302559)) (node (lf 11584834533905444192282) (lf 136354072559706) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 121510599237829) (lf 827437))) (node (node (node (lf 7379454313395251101828) (lf 1720444884026638398) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11745435815) (lf 1187973) (lf 11745435815) (lf 11745435815)) (lf 55530236715075) (lf 53332555767885)) (node (node (lf 46730922074131) (lf 3375385) (lf 46730922074131) (lf 46730922074131)) (node (lf 11879686309) (lf 17046757502) (lf 11879686309) (lf 11879686309)) (lf 128107668906183) (lf 9371954918371161194702)) (node (node (lf 119309428007061) (lf 3350935) (lf 119309428007061) (lf 119309428007061)) (node (lf 12819161239) (lf 125356405981236) (lf 12819161239) (lf 12819161239)) (lf 100949364644900102929465414) (lf 1612349146650951718)) (node (node (lf 10671579287) (lf 3490145) (lf 10671579287) (lf 10671579287)) (node (lf 103916399665325) (lf 138553901154406) (lf 103916399665325) (lf 103916399665325)) (lf 1540278906820018198) (lf 69826438324327))) (node (node (node (lf 1679533) (lf 141304224751841) (lf 1679533) (lf 1679533)) (node (lf 26940786647049) (lf 14630821978) (lf 26940786647049) (lf 26940786647049)) (lf 117111747322053) (lf 121510733455565)) (node (node (lf 99516339658901) (lf 3293473) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702695) (lf 14630920282) (lf 11879702695) (lf 11879702695)) (lf 58829979639883) (lf 1585320401323032608)) (node (node (lf 10404224882845128286226) (lf 3408201) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12416622745) (lf 139650460008506) (lf 12416622745) (lf 12416622745)) (lf 53331750395977) (lf 128108608430249)) (node (node (lf 8264866511433774596240) (lf 3539303) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1564859) (lf 123709622509769) (lf 1144045712428351662))))) (node (node (node (node (node (lf 548869) (lf 202317522141232) (lf 548869) (lf 548869)) (node (lf 2886000675) (lf 3375473) (lf 2886000675) (lf 2886000675)) (lf 17114325167) (lf 136903762043033)) (node (node (lf 253959) (lf 3162371) (lf 253959) (lf 253959)) (node (lf 10920724715757726105608) (lf 15435874309) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 8412634141899923931268) (lf 123709890928797)) (node (node (lf 7822122132367603810436) (lf 3178789) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040452267) (lf 15435874321) (lf 16040452267) (lf 16040452267)) (lf 12175328519691929477186) (lf 141302345490641)) (node (node (lf 102815008776339) (lf 3162443) (lf 102815008776339) (lf 102815008776339)) (node (lf 12416524441) (lf 125357748158536) (lf 12416524441) (lf 12416524441)) (lf 114912858317001) (lf 1117020816129425608))) (node (node (node (lf 1597603) (lf 140754200363192) (lf 1597603) (lf 1597603)) (node (lf 55528894341157) (lf 3424633) (lf 55528894341157) (lf 55528894341157)) (lf 17248526497) (lf 9150593986187708924056)) (node (node (lf 927837191354318982) (lf 3178761) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 32438613270563) (lf 11274616839) (lf 32438613270563) (lf 32438613270563)) (lf 118210990497987) (lf 53332690001999)) (node (node (lf 14429659287) (lf 3195179) (lf 14429659287) (lf 14429659287)) (node (lf 3959840803) (lf 119856968712216) (lf 3959840803) (lf 3959840803)) (lf 5167996997) (lf 6778806339)) (node (node (lf 10805813403) (lf 3391829) (lf 10805813403) (lf 10805813403)) (node (lf 34638710399003) (lf 123159664394326) (lf 34638710399003) (lf 34638710399003)) (lf 6107586579) (lf 876645))) (node (node (node (lf 1122439) (lf 2072701) (lf 1122439) (lf 1122439)) (node (lf 1368103) (lf 3408255) (lf 1368103) (lf 1368103)) (lf 5033746499) (lf 999920078253801626)) (node (node (lf 3422740499) (lf 3490067) (lf 3422740499) (lf 3422740499)) (node (lf 1417261) (lf 15301640199) (lf 1417261) (lf 1417261)) (lf 44535120453641) (lf 123710025195679)) (node (node (lf 10330428896601853558792) (lf 3309881) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11363464596172608667668) (lf 126455112319016) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 1695823) (lf 15571132580)) (node (node (lf 2080595991) (lf 3195229) (lf 2080595991) (lf 2080595991)) (node (lf 68723570860085) (lf 128657893703776) (lf 68723570860085) (lf 68723570860085)) (lf 120960776315028) (lf 13429788190295175299116))) (node (node (node (lf 368645) (lf 17249067199) (lf 368645) (lf 368645)) (node (lf 15503515811) (lf 12080021509) (lf 15503515811) (lf 15503515811)) (lf 55531042054213) (lf 68725718556749)) (node (node (lf 46731190542357) (lf 3522841) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288719399) (lf 12080021521) (lf 3288719399) (lf 3288719399)) (lf 128107668971721) (lf 9371950412022486253726)) (node (node (lf 7969822186296669536392) (lf 3178821) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12752044182) (lf 139650057355316) (lf 12752044182) (lf 12752044182)) (lf 13893198023) (lf 131407143297191)) (node (node (lf 8191210140627843104918) (lf 3342691) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 16980091053) (lf 138555109113976) (lf 16980091053) (lf 16980091053)) (lf 119311441649815) (lf 69826438291535)))) (node (node (node (node (lf 286739) (lf 203416228479026) (lf 286739) (lf 286739)) (node (lf 87650737709102135901454371) (lf 3482023) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 17114325167) (lf 136903762026697)) (node (node (lf 647199) (lf 3227907) (lf 647199) (lf 647199)) (node (lf 128104447402149) (lf 16643981317) (lf 128104447402149) (lf 128104447402149)) (lf 43435608825923) (lf 139103053717661)) (node (node (lf 17044108140563) (lf 3211559) (lf 17044108140563) (lf 17044108140563)) (node (lf 8781505959783715651750) (lf 16643981329) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 120410282221763) (lf 123709890961569)) (node (node (lf 1286173) (lf 3342667) (lf 1286173) (lf 1286173)) (node (lf 12416622745) (lf 138551887888456) (lf 12416622745) (lf 12416622745)) (lf 941365585509941392) (lf 1117020815994978472))) (node (node (node (lf 172037) (lf 1153058409375531192) (lf 172037) (lf 172037)) (node (lf 99517145063587) (lf 3539321) (lf 99517145063587) (lf 99517145063587)) (lf 17248428193) (lf 51133398278171)) (node (node (lf 401425) (lf 3195149) (lf 401425) (lf 401425)) (node (lf 58827831861283) (lf 12482723847) (lf 58827831861283) (lf 58827831861283)) (lf 127008023060679) (lf 69825498701855)) (node (node (lf 14429708439) (lf 3457327) (lf 14429708439) (lf 14429708439)) (node (lf 31339638579237) (lf 128653061865496) (lf 31339638579237) (lf 31339638579237)) (lf 6241787981) (lf 6913024035)) (node (node (lf 10805813397) (lf 3539285) (lf 10805813397) (lf 10805813397)) (node (lf 34638576115739) (lf 136353804124246) (lf 34638576115739) (lf 34638576115739)) (lf 51132995624981) (lf 8389484645))) (node (node (node (lf 40134926082057) (lf 16980353213) (lf 40134926082057) (lf 40134926082057)) (node (lf 56628003266595) (lf 3539327) (lf 56628003266595) (lf 56628003266595)) (lf 97322144410151951708749891) (lf 68725987057755)) (node (node (lf 82814444134824463330082835) (lf 3227925) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4094042157) (lf 15704342535) (lf 4094042157) (lf 4094042157)) (lf 12101424440460528091144) (lf 140202833862863)) (node (node (lf 84122774184073) (lf 3506491) (lf 84122774184073) (lf 84122774184073)) (node (lf 103366442524820) (lf 139649252048936) (lf 103366442524820) (lf 103366442524820)) (lf 7449747535) (lf 1892455)) (node (node (lf 6375596055) (lf 3277151) (lf 6375596055) (lf 6375596055)) (node (lf 68723570810909) (lf 126459138850916) (lf 68723570810909) (lf 68723570810909)) (lf 1761367) (lf 7449960527))) (node (node (node (lf 630829) (lf 140203773386943) (lf 630829) (lf 630829)) (node (lf 26940786663461) (lf 13422362629) (lf 26940786663461) (lf 26940786663461)) (lf 97926681115943859833552900) (lf 105181121531399715726917660)) (node (node (lf 83418980732527781374738436) (lf 3277083) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228243499) (lf 13422362641) (lf 4228243499) (lf 4228243499)) (lf 8560262138234951729288) (lf 53332689952801)) (node (node (lf 50029859676187) (lf 3342661) (lf 50029859676187) (lf 50029859676187)) (node (lf 66524279119897) (lf 119859250413626) (lf 66524279119897) (lf 66524279119897)) (lf 16040714439) (lf 1071984270166769830)) (node (node (lf 10625473221738958618640) (lf 3457381) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 9298010295745849426076) (lf 118761685827734) (lf 131407411994799)))) (node (node (node (node (lf 1204357) (lf 25233924152) (lf 1204357) (lf 1204357)) (node (lf 93469629776035) (lf 3391859) (lf 93469629776035) (lf 93469629776035)) (lf 17248542909) (lf 123709622395033)) (node (node (lf 1433745) (lf 3326211) (lf 1433745) (lf 1433745)) (node (lf 128105521160357) (lf 17046683653) (lf 128105521160357) (lf 128105521160357)) (lf 56630151028807) (lf 9298167940976811278492)) (node (node (lf 10256524826167014998022) (lf 3326247) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11215841098488869093392) (lf 17046683665) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 129206509461699) (lf 9445746397716005191888)) (node (node (lf 6241361947) (lf 3539279) (lf 6241361947) (lf 6241361947)) (node (lf 136901614280857) (lf 123159530176596) (lf 136901614280857) (lf 136901614280857)) (lf 5839167571) (lf 7181459531))) (node (node (node (lf 1220741) (lf 2072763) (lf 1220741) (lf 1220741)) (node (lf 125906229436579) (lf 3391869) (lf 125906229436579) (lf 125906229436579)) (lf 1153025970829394080) (lf 12765570287955625000986)) (node (node (lf 1450129) (lf 3326221) (lf 1450129) (lf 1450129)) (node (lf 102816082665643) (lf 14227767303) (lf 102816082665643) (lf 102816082665643)) (lf 127008023109831) (lf 69825364451407)) (node (node (lf 13745439023113) (lf 3375413) (lf 13745439023113) (lf 13745439023113)) (node (lf 33538930286613) (lf 98967321215016) (lf 33538930286613) (lf 33538930286613)) (lf 761933) (lf 1876069)) (node (node (lf 14832345237) (lf 3473751) (lf 14832345237) (lf 14832345237)) (node (lf 11584834534455804051482) (lf 125358956118106) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 1531270608053633044) (lf 8389484589))) (node (node (node (lf 110512261243017) (lf 210015244632158) (lf 110512261243017) (lf 110512261243017)) (node (lf 96218610196643) (lf 139269) (lf 96218610196643) (lf 96218610196643)) (lf 111063963566275) (lf 51133398294557)) (node (node (lf 84672462880915) (lf 3227927) (lf 84672462880915) (lf 84672462880915)) (node (lf 11879686315) (lf 16912449543) (lf 11879686315) (lf 11879686315)) (lf 119310502125765) (lf 122610245099679)) (node (node (lf 119307817394327) (lf 3211583) (lf 119307817394327) (lf 119307817394327)) (node (lf 12819308711) (lf 117659824472116) (lf 12819308711) (lf 12819308711)) (lf 6375989319) (lf 1612349146651181126)) (node (node (lf 10805829783) (lf 3408225) (lf 10805829783) (lf 10805829783)) (node (lf 12685107373) (lf 139653278580836) (lf 12685107373) (lf 12685107373)) (lf 1540282755446358086) (lf 7449927727))) (node (node (node (lf 1679505) (lf 141304358969569) (lf 1679505) (lf 1679505)) (node (lf 26940786663433) (lf 14362001413) (lf 26940786663433) (lf 26940786663433)) (lf 117111747289283) (lf 123709890977997)) (node (node (lf 99516339626131) (lf 3211553) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449600047) (lf 14362001425) (lf 7449600047) (lf 7449600047)) (lf 50032947060803) (lf 1585320401457348640)) (node (node (lf 50029859659795) (lf 3260743) (lf 50029859659795) (lf 50029859659795)) (node (lf 1405189058262794264) (lf 128655343566906) (lf 1405189058262794264) (lf 1405189058262794264)) (lf 53331750412361) (lf 128108608659625)) (node (node (lf 10805813401) (lf 3424615) (lf 10805813401) (lf 10805813401)) (lf 1432179320012783646) (lf 119311441764553) (lf 1144045712696983726)))) (node (node (node (node (lf 1335431) (lf 141303956185273) (lf 1335431) (lf 1335431)) (node (lf 55528894275619) (lf 3539315) (lf 55528894275619) (lf 55528894275619)) (lf 12685090977) (lf 8265118743802991411352)) (node (node (lf 1695879) (lf 3482023) (lf 1695879) (lf 1695879)) (node (lf 8560118005452542083208) (lf 1105937) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 98530627489893313900199942) (lf 53332690034775)) (node (node (lf 10268893331) (lf 3457321) (lf 10268893331) (lf 10268893331)) (node (lf 797232803100295312) (lf 102264782405656) (lf 797232803100295312) (lf 797232803100295312)) (lf 1053955576194228418) (lf 9445746397715736690848)) (node (node (lf 4093878293) (lf 3162451) (lf 4093878293) (lf 4093878293)) (node (lf 136901614182553) (lf 136353669906516) (lf 136901614182553) (lf 136901614182553)) (lf 6107619411) (lf 61030076801067))) (node (node (node (lf 73735) (lf 1925339) (lf 73735) (lf 73735)) (node (lf 125906229502117) (lf 3506557) (lf 125906229502117) (lf 125906229502117)) (lf 4765294659) (lf 122610379350219)) (node (node (lf 1812111379) (lf 3260687) (lf 1812111379) (lf 1812111379)) (node (lf 1053937981860438178) (lf 14630469639) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 8486466157489704943750) (lf 105784551419033653416149022)) (node (node (lf 31337759301641) (lf 3506485) (lf 31337759301641) (lf 31337759301641)) (node (lf 11363464596172608782372) (lf 117659019165736) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14027432133) (lf 6778560549)) (node (node (lf 2214846491) (lf 3391835) (lf 2214846491) (lf 2214846491)) (node (lf 855787295844155546) (lf 138553095848026) (lf 855787295844155546) (lf 855787295844155546)) (lf 121510599237781) (lf 1024077))) (node (node (node (lf 237585) (lf 1720444884026638398) (lf 237585) (lf 237585)) (node (lf 127005338443943) (lf 10200743941) (lf 127005338443943) (lf 127005338443943)) (lf 46734412128323) (lf 68725987057749)) (node (node (lf 29139004465171) (lf 3408153) (lf 29139004465171) (lf 29139004465171)) (node (lf 12685025453) (lf 10200743953) (lf 12685025453) (lf 12685025453)) (lf 119311039013061) (lf 8265145767599913156766)) (node (node (lf 119309428072601) (lf 3547567) (lf 119309428072601) (lf 119309428072601)) (node (lf 12752191654) (lf 126455917625396) (lf 12752191654) (lf 12752191654)) (lf 14027448523) (lf 13208364209366475784230)) (node (node (lf 12819095707) (lf 3514795) (lf 12819095707) (lf 12819095707)) (node (lf 103916399665309) (lf 139653412798566) (lf 103916399665309) (lf 103916399665309)) (lf 1540282755446259734) (lf 61030076833871))) (node (node (node (lf 918828892453732484) (lf 17249050873) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 31338833158153) (lf 15033171973) (lf 31338833158153) (lf 31338833158153)) (lf 125907840344261) (lf 139103053766869)) (node (node (lf 117108525703317) (lf 3359011) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819243183) (lf 15033171985) (lf 12819243183) (lf 12819243183)) (lf 58829979607107) (lf 123710025212121)) (node (node (lf 10404368998033204142098) (lf 3424585) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 16711622837) (lf 116561655005256) (lf 16711622837) (lf 16711622837)) (lf 5436448841) (lf 136904835899593)) (node (node (lf 1335331) (lf 3391851) (lf 1335331) (lf 1335331)) (lf 12819325103) (lf 136904298930391) (lf 909393))))) (node (node (node (node (node (lf 155655) (lf 811091) (lf 155655) (lf 155655)) (node (lf 3422871587) (lf 3408241) (lf 3422871587) (lf 3422871587)) (lf 12819325103) (lf 123709622493385)) (node (node (lf 385031) (lf 3187075) (lf 385031) (lf 385031)) (node (lf 10920724719606218145800) (lf 15436128358) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 8412670172895966150788) (lf 139103322218701)) (node (node (lf 7822230220957683957892) (lf 3195173) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819226791) (lf 15436226662) (lf 12819226791) (lf 12819226791)) (lf 113813212455107) (lf 123710025113761)) (node (node (lf 120407194820755) (lf 3195211) (lf 120407194820755) (lf 120407194820755)) (node (lf 16711622825) (lf 126457259802696) (lf 16711622825) (lf 16711622825)) (lf 123709085573325) (lf 1117020816129425576))) (node (node (node (lf 873787397950718084) (lf 140754200232120) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88255274378863047984037892) (lf 3449251) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12416589985) (lf 1794139)) (node (node (lf 1187857) (lf 3211529) (lf 1187857) (lf 1187857)) (node (lf 58827831877675) (lf 11275395112) (lf 58827831877675) (lf 58827831877675)) (lf 127007083520195) (lf 69825498701911)) (node (node (lf 10671546515) (lf 3244331) (lf 10671546515) (lf 10671546515)) (node (lf 3959840787) (lf 123155503644696) (lf 3959840787) (lf 3959840787)) (lf 6241755211) (lf 6778806307)) (node (node (lf 10537361557) (lf 3424597) (lf 10537361557) (lf 10537361557)) (node (lf 33539064487963) (lf 125358687682646) (lf 33539064487963) (lf 33539064487963)) (lf 102157552558725185994768402) (lf 1024107))) (node (node (node (lf 1237127) (lf 8389369917) (lf 1237127) (lf 1237127)) (node (lf 25841275035683) (lf 3441023) (lf 25841275035683) (lf 25841275035683)) (lf 5570617411) (lf 1810525)) (node (node (lf 5570224147) (lf 3522835) (lf 5570224147) (lf 5570224147)) (node (lf 3020251173) (lf 15301927012) (lf 3020251173) (lf 3020251173)) (lf 44535120437257) (lf 123710025162959)) (node (node (lf 10330428900450345598984) (lf 3359035) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 101716973625493) (lf 128654135607336) (lf 101716973625493) (lf 101716973625493)) (lf 5436465227) (lf 127558718357668)) (node (node (lf 4228112411) (lf 3277149) (lf 4228112411) (lf 4228112411)) (node (lf 68723570860077) (lf 136354475212896) (lf 68723570860077) (lf 68723570860077)) (lf 118761551593620) (lf 1957999))) (node (node (node (lf 630789) (lf 17114718431) (lf 630789) (lf 630789)) (node (lf 15503581351) (lf 12080685108) (lf 15503581351) (lf 15503581351)) (lf 55531042086981) (lf 68725718556701)) (node (node (lf 46732801155093) (lf 3162395) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228259887) (lf 12080783412) (lf 4228259887) (lf 4228259887)) (lf 8560262142083443769540) (lf 1843297)) (node (node (lf 7969822190145161576584) (lf 3195205) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1515577) (lf 109963645616186) (lf 1515577) (lf 1515577)) (lf 14966972619) (lf 130857454854342)) (node (node (lf 1318945) (lf 3375461) (lf 1318945) (lf 1318945)) (node (lf 16980091037) (lf 139654620758136) (lf 16980091037) (lf 16980091037)) (lf 122609976533143) (lf 69826438291503)))) (node (node (node (node (lf 548883) (lf 2039929) (lf 548883) (lf 548883)) (node (lf 11208532131) (lf 3506545) (lf 11208532131) (lf 11208532131)) (lf 17114325151) (lf 119311307448473)) (node (node (lf 647215) (lf 3252619) (lf 647215) (lf 647215)) (node (lf 128104984289447) (lf 16644087928) (lf 128104984289447) (lf 128104984289447)) (lf 47833655337027) (lf 9298167940976811344076)) (node (node (lf 47830433718291) (lf 3227943) (lf 47830433718291) (lf 47830433718291)) (node (lf 1450033) (lf 16644186232) (lf 1450033) (lf 1450033)) (lf 129206375243971) (lf 141302345474257)) (node (node (lf 2214830107) (lf 3359055) (lf 2214830107) (lf 2214830107)) (node (lf 16711622837) (lf 139651399532616) (lf 16711622837) (lf 16711622837)) (lf 1008921229322190992) (lf 1925227))) (node (node (node (lf 303109) (lf 2089213) (lf 303109) (lf 303109)) (node (lf 125905424130211) (lf 3187075) (lf 125905424130211) (lf 125905424130211)) (lf 855787295642878112) (lf 51133398212635)) (node (node (lf 663569) (lf 3244301) (lf 663569) (lf 663569)) (node (lf 10994520702001000833058) (lf 12483354682) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 118211393151171) (lf 52232909938767)) (node (node (lf 7895918115861830975622) (lf 3178801) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 31339638579221) (lf 136349643374616) (lf 31339638579221) (lf 31339638579221)) (lf 663629) (lf 7181459523)) (node (node (lf 12684894365) (lf 3359063) (lf 12684894365) (lf 12684894365)) (node (lf 34638576050203) (lf 138552827412566) (lf 34638576050203) (lf 34638576050203)) (lf 46734814781461) (lf 7181475917))) (node (node (node (lf 79790579942186610048679940) (lf 140754468700348) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10846892702916925472774) (lf 57349) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 13356277955) (lf 53332555816989)) (node (node (lf 10134659219) (lf 3277077) (lf 10134659219) (lf 10134659219)) (node (lf 401453) (lf 15704580202) (lf 401453) (lf 401453)) (lf 1477220814650114056) (lf 140202833862815)) (node (node (lf 101715094462613) (lf 3522875) (lf 101715094462613) (lf 101715094462613)) (node (lf 101167217803412) (lf 102266661453876) (lf 101167217803412) (lf 101167217803412)) (lf 5302214727) (lf 61029808365639)) (node (node (lf 6375858207) (lf 3318163) (lf 6375858207) (lf 6375858207)) (node (lf 11658617006051033448476) (lf 128658162139236) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 52232641470535) (lf 7449960495))) (node (node (node (lf 9887797121271134814212) (lf 1153061708313116862) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 31338833174565) (lf 13422862408) (lf 31338833174565) (lf 31338833174565)) (lf 112713432342723) (lf 105181121517887267174711324)) (node (node (lf 83418980840616371454885892) (lf 3522845) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 7449468971) (lf 13422960712) (lf 7449468971) (lf 7449468971)) (lf 8560262142083443769480) (lf 53332555735073)) (node (node (lf 32437539397651) (lf 3162439) (lf 32437539397651) (lf 32437539397651)) (node (lf 66524279021593) (lf 123157785346106) (lf 66524279021593) (lf 66524279021593)) (lf 16040845519) (lf 130857387475110)) (node (node (lf 10625756950164884652048) (lf 3506533) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 1564735) (lf 999917878962077846) (lf 140203773452495)))) (node (node (node (node (lf 1335429) (lf 25233924152) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 3424627) (lf 1351717) (lf 1351717)) (lf 12819308705) (lf 136904298930329)) (node (node (lf 1695889) (lf 3350935) (lf 1695889) (lf 1695889)) (node (lf 128104447385737) (lf 17046741118) (lf 128104447385737) (lf 128104447385737)) (lf 56630687899719) (lf 9298154428528259072156)) (node (node (lf 10256777027746147745798) (lf 3375401) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 11879702701) (lf 17046839422) (lf 11879702701) (lf 11879702701)) (lf 129207314800843) (lf 8302034753247350751392)) (node (node (lf 2214830101) (lf 3178833) (lf 2214830101) (lf 2214830101)) (node (lf 12416524441) (lf 125358553464916) (lf 12416524441) (lf 12416524441)) (lf 6107603027) (lf 7181459499))) (node (node (node (lf 1351813) (lf 2089195) (lf 1351813) (lf 1351813)) (node (lf 99517413531813) (lf 3416479) (lf 99517413531813) (lf 99517413531813)) (lf 1153025970560958624) (lf 12765570287955624935450)) (node (node (lf 1712273) (lf 3162383) (lf 1712273) (lf 1712273)) (node (lf 129204227498147) (lf 14228185172) (lf 129204227498147) (lf 129204227498147)) (lf 7896134315035445444742) (lf 69825364451359)) (node (node (lf 31337759301653) (lf 3391797) (lf 31337759301653) (lf 31337759301653)) (node (lf 31339638464533) (lf 102265856147496) (lf 31339638464533) (lf 31339638464533)) (lf 14027432139) (lf 6778806341)) (node (node (lf 14832607389) (lf 3490135) (lf 14832607389) (lf 14832607389)) (node (lf 11584834534455803985946) (lf 126458467762266) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 12544200348022960848916) (lf 1024101))) (node (node (node (lf 6198790635083801870468) (lf 210015244632126) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11342766243) (lf 1187845) (lf 11342766243) (lf 11342766243)) (lf 1613893) (lf 68725718605901)) (node (node (lf 1220629) (lf 3277079) (lf 1220629) (lf 1220629)) (node (lf 11611234469) (lf 16912539772) (lf 11611234469) (lf 11611234469)) (lf 128106595147973) (lf 140202699579599)) (node (node (lf 119307280507017) (lf 3277119) (lf 119307280507017) (lf 119307280507017)) (node (lf 12819308695) (lf 119858847760436) (lf 12819308695) (lf 12819308695)) (lf 7449731143) (lf 1612349146651181094)) (node (node (lf 12819112095) (lf 3440993) (lf 12819112095) (lf 12819112095)) (node (lf 12685107357) (lf 128658296356966) (lf 12685107357) (lf 12685107357)) (lf 12617996332616565440534) (lf 8523735119))) (node (node (node (lf 1417373) (lf 17249067257) (lf 1417373) (lf 1417373)) (node (lf 31338833174537) (lf 14362386518) (lf 31338833174537) (lf 31338833174537)) (lf 125907840311491) (lf 139103322218715)) (node (node (lf 117108525670547) (lf 3244321) (lf 117108525670547) (lf 117108525670547)) (node (lf 91277957943850287122169894) (lf 14362484822) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 58829979623499) (lf 12986944728738600452128)) (node (node (lf 50031738740763) (lf 3342663) (lf 50031738740763) (lf 50031738740763)) (node (lf 1515701) (lf 136351925076026) (lf 1515701) (lf 1515701)) (lf 5436465225) (lf 136904835915977)) (node (node (lf 15100813469) (lf 3457383) (lf 15100813469) (lf 15100813469)) (lf 1432213954964701214) (lf 136903762043093) (lf 1076488969238724782)))) (node (node (node (node (lf 1597575) (lf 141303956054201) (lf 1597575) (lf 1597575)) (node (lf 29140078370853) (lf 3252619) (lf 29140078370853) (lf 29140078370853)) (lf 17248526521) (lf 9150593986187843240088)) (node (node (lf 1433759) (lf 3514795) (lf 1433759) (lf 1433759)) (node (lf 8560118009301034123400) (lf 1187975) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 98531217785703672605851654) (lf 53332690034767)) (node (node (lf 118207768879251) (lf 3506473) (lf 118207768879251) (lf 118207768879251)) (node (lf 3959857203) (lf 109961363914776) (lf 3959857203) (lf 3959857203)) (lf 1053962173398221003) (lf 9445746396616225063072)) (node (node (lf 6241361941) (lf 3227987) (lf 6241361941) (lf 6241361941)) (node (lf 1531963) (lf 138552693194836) (lf 1531963) (lf 1531963)) (lf 5839151171) (lf 58830516477995))) (node (node (node (lf 188423) (lf 1925307) (lf 188423) (lf 188423)) (node (lf 6641602578041397330052) (lf 3539325) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 5033730115) (lf 14967087323)) (node (node (lf 3422724115) (lf 3293455) (lf 3422724115) (lf 3422724115)) (node (lf 1053944579064430763) (lf 14630838362) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1646665) (lf 123710025195735)) (node (node (lf 18143619751945) (lf 3522869) (lf 18143619751945) (lf 18143619751945)) (node (lf 11363464596172608782356) (lf 119858042454056) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 14832771277) (lf 1603336999258325028)) (node (node (lf 2214846487) (lf 3440987) (lf 2214846487) (lf 2214846487)) (node (lf 1548349) (lf 139652607492186) (lf 1548349) (lf 1548349)) (lf 119311307415701) (lf 1024045))) (node (node (node (lf 368657) (lf 1720444884026638398) (lf 368657) (lf 368657)) (node (lf 15503532199) (lf 10201636888) (lf 15503532199) (lf 15503532199)) (lf 55531042021443) (lf 53332555767837)) (node (node (lf 46731190509587) (lf 3424537) (lf 46731190509587) (lf 46731190509587)) (node (lf 12684992677) (lf 10201735192) (lf 12684992677) (lf 12684992677)) (lf 128107132035269) (lf 9371954918371161194654)) (node (node (lf 6789122479188201341064) (lf 3424579) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12752191638) (lf 128654940913716) (lf 12752191638) (lf 12752191638)) (lf 14027448519) (lf 131407277777095)) (node (node (lf 12819095703) (lf 3195235) (lf 12819095703) (lf 12819095703)) (node (lf 12685058221) (lf 136355146301546) (lf 12685058221) (lf 12685058221)) (lf 12617996332616565440534) (lf 61030076833839))) (node (node (node (lf 253969) (lf 17249050849) (lf 253969) (lf 253969)) (node (lf 89462576903014139050622984) (lf 15033475168) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 125908377215173) (lf 121510733455517)) (node (node (lf 117110136316053) (lf 3391779) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040468655) (lf 15033573472) (lf 16040468655) (lf 16040468655)) (lf 12175256455500821782594) (lf 141302345490653)) (node (node (lf 87421711769747) (lf 3457353) (lf 87421711769747) (lf 87421711769747)) (node (lf 1515689) (lf 117661166649416) (lf 1515689) (lf 1515689)) (lf 6510223437) (lf 136904835899561)) (node (node (lf 2617548835) (lf 3457387) (lf 2617548835) (lf 2617548835)) (lf 1564847) (lf 123709622509721) (lf 909361))))))
set_option maxRecDepth 524288 in
private def p2471399 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xbc4127890d111623a40bd83ad074a0d8c1c38a8d005e33345328c630679244608582af14c2091466f810b038a04ec1578a6119c209140318a550002293c666836514ca0c7c534817b1222102c4748545152a222c45c8815012228841798cd899c304ec1578a61048a042c017802d19af333466b4cdf951a0e1c1b04cdd8fce024249fc8a1127d336e66a89a499b3228c520885699af333c5324cd59132334e511881499a30f9403e4ccf902e288c51b8937068133361bc8360999716d4664c89f1355331e4f4873e998b21f44134cc38e7e33062da8cbf93da28344d44cbd8b6a32ee1a08cb9935632de4ee893c996b25ec659ca37134932c66528978995f0e4c4144cad86821cfc616893a995711fc3a54ca990ae329e5108ca594862902651c23b069532863db8a80993f1d5464ecc4f1441326e4028a25144e282264cc64d1091325e24a8754992b1c8439f4c8d92fe32265068a2898ff215c633cc671481315650f890e875321f419dc38310490abe157824502760714085806314aa00bc0158001149e0ea4546833b0512245c48c88a31132290449b8c5514d205ec48888e906ca151444583ef081622e454a809105e6215a62acc5d17d7324c5324893863e0d0219dc245191a0b9462e8a6500c629540008a4f1126024445c888b11d205ec18f8c8b0676263e1d989759146251a488c40906c9224e2a2850594ae29441c1836308020ffc05243a9827600bc01583a91911102652b8a510812101c05243a985ca0ea409d81c50216018c52a80030002293c2828091116e22e445d88871116223c47988e9121e20640be82531442228c4d78a410b3a09140318a5503de1a742ea8753122114160e2810b12ea319c17281c500ce018c52a80050002263c4d789f118c205f447388e911da221c445889311e6234c486898b03de31543e9850517d525d6172824500c6000c0008a4f04a6243444588e9103205f4510859d0d5e228c4d78a410baa155c488c855152a100c1b243a9855e091409d81c50216018c017802b0002293c08c88d111a6235446b88871116223c44988e9117624444ba817b02fa0ea45468c5d14ca324c49b8899123231fc1444c93863e3246017802d0681323e1c1882698ff091462e8a65063e295452782e50122322c19d88a318fe32361f7838306c5322e18781e7077e0f14548838310fa10e263fc30f03ce251c52083b3077e0e0c63f843898b312b463543a994ea295452783a9049631640484c89851231a6634891c98b323cc40c8a21144a28a4451889b113a263c4eb897f18b229b40318a5503de1a7c3e985790de218bc324855b14e2122c6354c8788fe13c21d4ca75048a00c4017802b000a000c5278a8504a60ea404782e514da12841448c85899e320e632891e99031dc44114c7f90ee2a5463ec7d710ad31ee2678c65913e26021d4c031005e00b41d484ad144631ac44c8a71134a27a42da88070e7e319263cc60d104531c62018a9498df26cc5138a4698bf12b43b54c57917624a650f89728753315c62f42af838a0bac15783a907620ebc122813b021601940318a5500060004527892902fa31c453a859d18de0cec45189af1426318404888b9111624941588c778e52203263aca6d092e133a630c59d0d5e126c2ea433b805e00b449a8a21067631845324c7386ee316a637c59d05d6091452a802f005a000c5278a8504a6243c44788bb012215143578c6f151a3174532833b126a24dc4518899135e25ec63a87770baa122c3b54c6f94ae294440c8a2106ca228c520885918dd31c617582450216019452a802f005a000c0008a4f0b9a046446988d511ae222c4478893124a22ec48882b10122094c2a287290fba31c45468c5d14ca0cec49a8937114622644f8897b18e631d662c8a6c98e718042f6848b0ea931c652b8a51103228841b288a31482215c637ca95081e10340524c6d8b2e16d2635c5f50bd931a644e8a29102d319e4518a21102d319654087730ed5318e40b8c35986a24da62cc0310056316262dc3e3087124a617582450276042c0328a550006293c47488ed1116224c45c88d3121a24a404882b118b6299462a89f111462884630cc5d18bf20645464c5d86fa0d8262dc13b005e00b419d8935114627c462a4c59899e15242694c57895a1ddc3b54c5580060004527811904a6126c39487dd0ea90abe0328063000600040bd82af11da314e501892898a30c7c1e2833c989f290c4f84c4d88ca1cfa625c8750c2e209a624c7bd0f7e01ba623c4810b7e0d441f08c4587be01f2621c5f70bd531064c28a2f12c930f62b68c3c987f1fc42b680a4987b0c2c0524c3b8f922f0a61cca43122d30de4f48c35946e288a619cb2701ce2d62618ca0d13ed30be06b85b2984f22ac6134c2d913a27b2615c4650b6130a661089ae984f1eec0374c259112004a611c0e10b65308645189a2983f228c4d785d4983b180c2f64c1b946223d260cc8b9182f01bc60ac88b1159304e3e4875698231e945e24c0f910e0384606c8850025302e009806f110a28bc4554c09945e2212603c4ad0bd130162328b829807144c22a4c01802602444448a3111712ffe45c809097fb226c51c4bfb9426290c5104bf9824a17b25fbc25f0ed52fd610b874897e711e43a44bf188fe1d225f7c47f0e852fb607f85c697d7126c35285790ab5) (ReplayFast.packedGroup 6 0x293c6b0836f06da29845328ccd04be096c6788a850806100454a80a50a8a02443f38d8b90ae36265208d87914628844084d85899629b26c0c3ef1b02360e1b3835e9b03000403181c5149e0464469888b11d205ec1d283ef055e042c6748cf114c935fe25687669ac300b40158d6099bb097c666489391262992002c063038a0004527811911a6222c474817d02f629d4157810b006200ac546800507de0e946938a6519d20d9c1b48a6119ba2a146bf8825104e1e0c2fe85f714da29f4538858118da32d42694d7f910221f443b8a7d15222a54350864d0fa21bd46bbc8551ae732944e94ce9805e00b40158149068a019e6b288dc800b2a3403181c50002293c08c88d3111623a40be817b11aa223c45d898714ea0abc0858031005a35cc1b38d77104e17f42fb8a7d14e219242cb85b9134626944518899137629044ea8ce900ce29540028a4f0d4218cc3798547012214043f1885e9afb0c1c0524d7b8b7216044d386fb1af3226c4eb4d7794aa293c440887d10ee29f45488a950d42193437a89d31146290442d87d70fb202426bac9ab1092227c51e4c21984229026b9c031005a00ac0a488dd11be226444d8937134a275c6498a651a4e35cc6b485fd0bee29f453886490b7135ce201888110fa2a5453e8a910d42193437a4d67913e359a6b8c6ab1adf1be46b6c54d10a935ae017802b0f0634da6b4c38f104d359e51588149acb28dc49b4d638d7e17aa4f4ca3713d1358640a81491abf28ac6aec9dd11c5356e4098d598fa232a26abc44f0b85355625685ee9aa71f6c3ae4d5188f6170a6a7c89b1449239e51788e69a931e0c6574d33906629e261cc09102fa22e41d0ca3111d10abe0e2810b02760abc61c81e71a6629f41d083ef08060ffc1fd8a9514d21a9c6a28a8d0706352454888591482228c48b893512f2268c6a58d4d806200bc0158d35104e29c4306828514da298426784971a3a2a126a5c38307f629a420a802f00563144532834b1a6e08ec6504d49805e00b46a48a65063e352c1a04c839906134a6a5cd41126935261c1887d104a295c1f18c5d069610e414682db063935163538d4a9a7f11e4695c50708a90e861d08d2115190e8653e83a1102a28844518a4100c600046a28a6902f623a4445895510762a54353885910aa0bd41fa43a1874234f45328d2b1a7300bc0168cce8743018c52a802f005a00045278873102a2a545108a230d4e228c44c8a41126e216442a82f50fae024445c8cf1111629944748341068a0e840bd4d3383ce018c52a80010dce07bc479888711ce05ec0be8d3f08062a543588d4d151a22046a48a91005e34e46998c5114c93526440802f005a3524532831f1a720d026a6c403152a0fbc6a5c815194e21626a4c87f14ae0ffc1f1837708720d2c1b082db05160c7269fc02f005a34fc54683831102349c2198a65077e34e41a24d3f9a7e35166a28a909a8f17542ab88549a8b00bc6788a6518c631426a1c7d710a935064518a4110b134fe017802d10fe34f4532831f199d34f61f18377086534ee13f8a609a7300bc0158937127a226444f8919135634d45388609104e0e1c69bc28514c134d6018802d1a5134ae18f8d2a9a6700c4017802d005631741be88270c12184c5388a6d0b2a16d44d28899123225ec1428d31899e298424b825f150934be11d87810e8934b6240807c9a5720d45344d298b2a16d2693c37d06bd349644e891c9a47203449a8a431425345623a85c2987330e41f7810b1a2a34861c1835e9a3f19742dc4d1d8ef2346e1cc88249a33228c52088549a2f084415e4d1598720fbc09d81c50216018c017802d0002293c546811919e2234c532888b11d205ec1d68cce9a271a6c42a4d11902e343e4248d0d9446342e51b8a349a13226451a88489a0f17f4682c8811045335e3fe84d2987329d466b8a8d055e04ec0e2810b00c60004527811911a2234c46a88871116223c47988e9117605ec61c817c99ff17dc4144cdd870e33e261cc06314aa00bc016802b19ba298461c8a8503de33f454a86a119fe33f454a8a5714a22954017802b149e31746788267080202942a284b5012217b42fb8a7118da268c4d288a31132290448c885f05d209fa61cca6119fa30e454a4d03870629440148c5d19e20c1c1348021041e0d2c1a783e1082a0414680c5f7104d33fe532831f068233ee49b889912320a1261cc02f005633ec1428c39148133f61c18ce699bb0e1c66e8a8519f3097c1b04cdd80c62954017802d149e33e454a81ef0d4233f4532831f068224d44518a4110be1f9466e4cfd94ae294452a8a4f18ba33c412d8401014a151404887e710be290445189a318da29c462185f70ad617b2636c031005a31b267dc7d110ad33e61c381e710ee100c1b18437051e209267bc69b10b133ae1c7882499af0abc09d81c50216018c0008a4f0232234c46a888b111e23a445d817b19d6335c5424cf58d422162679c69b0bd5335e66b8cec99e30ddc1af4cd784be3334532831f19ad33be2f986c90bd5335e017802d04be335a675cceb19db33945304ceb86fe337c674ca9519cf100c1af4ce5805e00ac634cc6905093226644891c99c7245c1424ce18daa17c266fca55149e205451088a31482216442b855919b9244611d8744855f04ec0e2810b055e2444530824500c6000c0008a4f07de)) (q (ReplayFast.packedGroup 6 0xbc4128d9b1a3a1dfc4bd8a85150222643908cc6990b042c282800506ce04ec48b8da11146209c5208c8514fa184c536860914e2349c2018a9507de00c40158d35134a22644bd8d32990b349c2018a9507de363a63ac3c50769245e1b3802f005a245c63a8a65110221f443b8d9514fa2a4454a8a690d4e0c7c1e28dab068629c449b860d113229b44ea8c7b8b021be263ac9171a4e0fbc440887d10ee29f45488a950d4e363c52088a313a61be437a85810cba29b43068a70922f0d9c414891714ca0da4530888110ee1de43bf8a7d152a2a1454086a7128f1f446d68c8510a9245e1b3882914a200c40158d2718ba0fbc1838893110221dc20a8a7d152a0d2c6c7820f148209a4451877712f23692449c031005635243bc8a6d18f62a1240fc9f1148625e2002c02b005a042c2828005103e0e0c6ca8a691126052448b894714c926062ca8cbc928f0e0c6ca8a69063e00bc016802b068224d449b893d1146226444f8947123225ec4d58d4d1b3e0914530836305120fbc64583b4922f14140858005103e323c1c18825005604c40178cf118ba36741f7840307fe09144518a9513e236a45308285123e227c4c08c75150a1ddc48b8a6c912700bc01688dd11c2226444e8937123a25fc69888929a97167434e8634922f00c40158917123e228c44f8a41130234ce42c85d3099d207e40f8ce3910229f240fcd33103e21f443b8d9515222a545348ce314ca33c462e83ef048a363c52088a3122e24d46a54d3390fa21dc1c18a91152a36543538a6919c629945f5cbeb1051338e017831f078a314449a88a3128e226c1da4beb90ee2a541c1802f005633c462e83ef082a091442c834b14820a344518ce314c1141653a810b0a0a04ec5f58d7b0c0229b42fb8a710bfa29f4018802d005634cc2dc8d83934a22644bd8d829af70d9c4134beb97d617f42fb860114fa29c46bd8a6c9b630fbc6934d7b806200b443e8a910cba35ea679c9a5146e27525f5c031005a220443e8a7d15222fac538865d0b72269444c89d519e61bd25f5c367006200ac62185ed0d3620a42458beb14da160426786f91a0735e44be4beb82621ddc3c18a6106d2340c532450594ea042c28285fd0bee29f45388db107de36cc4d5889f127a0e0c6ca8d2717d629a26d9c031005a36ca6ddc937134a0d046dcc80b0b6936c66d88cfd152936c62fe8a7d0bee29c43008a6d006200b40158db91a6616e44d189a511462264520897b10b21a6c3768db1099536e6018802d005636e2282c505191d36e60a488dd113226946d9c5b91a6719743248d331521358622784b88a0b042c6d98505103e226e1f7835e8a0b36cc1f78a75021600c4017802d0056220443e8a7d15221414538865d0b7226944d388991136237448c8a39029221240f383bf0f6e2a041c18829085e1dfc187828914c1141643b8a9510fa2a444408a7d14ae2944018802b188617b434d848b0ad635845368581099625f444d89d70de2191c32685c314f2113c36a84b9014a099c2824d61988617b42b5869b095a35845424db78fca21526d9ca75021600c4016802b110221f443b8a7d15222a546a085f70c0229c4536865d0b0216e44d2889912f627542658db30de13506018802d005636dc53685811a8229c432e85b9134a22644bd89d509961bc4245869b0bdd35062c080310056310c2f6869b0916132c6a089789b6f1edc540877d1b6b0e0c4144db38d3636c624585f09b4b29b46c1c58109a536061be882899ef228c5208cf70bd524866c08dac914322844904d618fa2215452088a3122e0e0c2828829048a35aa48dca271235321665289e6855f33046264005855e042c0028c85151a36941f78d831ac136be24087489b5b00c40178c949b4b35841b7836d14c229946788ccd0806097c54a8a85102228844518a4110ae21643ed86b1151220f453c4d91880633c2642c10b190a0fbc6904bfd97fa24e2642c005055e042c6c88367190a2a5443b84031b42349c1b188a314ca27c41b488251b4a298263dcda5092e31ec4fc4dab8cba35d469a4ca197fa269a642c10b055e00146c88367026232846d088a313e229046428a6506d229846d4c8251a3a1e0c3bf8a8514da2a0424b8da78fa236363908754990b07140858c5d1a4e35a412283ff104a36945308da7150a1ddc53681c5006200bc01588591b1a174c64282829b4f2984122802f005631d44c0889f123e36341414da5848a097c3c1877f150a29b454084971b471c843ac4da186ce04c44bc8d9d14ca0da45308d9f9b3620926cec979122e00c4017802b18ba349c6b4824507fe20946cd8a61050631d4542877714da200c2694c7594a200c401580290e9a09a4010820f06960d3c1f081050c1a31d26cdc031005634743c18c75150932866c88367110221f453e8a910d4e216452088a313a61be437a85810cba29b4538860d10521df46504d999a6a29c26cbc7210fa21d5a6c8c02b005a0524470889d123a25fc46d88a3148236446988a6519d2237444c8937005e0e0c6ca8a69074e0d026cac3fb06bd364e12f87689a6300c4017802b18ba0df412288251ad60a146988a6c9b23220443b8a7d152a363e35388589b1b018c52a8001149e216442b86b90d620ba461c4d8193d22462002c2af038a042c0008a4f0232235444788bb000a360452b8a5114aa) (ReplayFast.packedGroup 6 0x24f444fc89f135638b2723c5950efa1dc45778b07092e347e68f8e2c9c8b088c64a4e43935e228c4e986f49c830dbc40b4e3f99ca288271ec0d701ce0d345734e3b8e862c0a6b3cd67136d38e62ca85b09c6f160471ac69d0de138ce3e588549c6320bc5894db39b663132717c393104938b62ca85b29c5702d405883671bc12fee4068bfb102d38a6132876e9c4f09943b54e2580ea01c42de86909c471f6c3aa4e218d4e215270fc37d069538763ed87569c370ddc21c4e198c8e172270bc82f162d385634e86a715f620e458b4e1390661b92708c0ff069d383e2cc859b1815383606b834e9c172a6c52b80a701b603946054c25877e0d2a60cc5db09860512444ca311111222e445845f1849243e60c8090911f024445d888f121e093a27fc7a10a5213fa704c393054127c66c389f09c0f038c19f4d2981ce34a2702c77b0ecd380e455806e9c030fec2174dff9a1a20526fec5951bf7039c2d94c0d86da2052443c887181937e624b85d49bef20440738df5945633242d94df3880610da6f8c0e7067d0a9e15382ad0c6a18cc0b9817909fa13dc6054c1d824a30726f7c0e704460da41a04ded945e26126f5c4510a72121a6f4c20f06b20d3a6f3c34106860d9c6f2c3bf0871378e1bf8de184be0a7a668c3e719a1377e1bf835c9bbb07dc34487189bb715042414dd9978217f45d34dd79baa2e0c2fe8b7e9bab18043098ba49ba702cc05b8af715fe17f438e4dd186d2373e02681489b9b2ec42fb8ba09b9720bc4198be70d422eea6e4c5eb09b217c26e3c1d503be10d26e2c39703f2059a6e1c3e3069924de25587668813102449b4dc18bf217b26dfc47f1b7b183c5f64dbb895a17b26d9cc37102136c612e829f05fe1da26d6c22f0e8936ae44c89d50de936a612b83609b4b29c469a89a51132368651188109b3f353c4084d9d941a25fa6cdc7c71b153666267889d92fe227451488109b0b1b1c6c1c4a90bdd35ee122876e9adb336c69a4d6b84ca0d826acc69d0de9353623c87429a8308d43a24d3788fe172a671ccb3144531c623f85c698371f4466a49ed8712209a08bc395104d018e5468063022e001452e8d7b006200ac30886190c2e18145388a6d14fa29d46c18d3491270d9c412411780c62a3408b8367021600c4017802d0056224c440887d14fa2a446ca8a69063e0f141a189371276226444e897b13da306c6d2489386ce001452e888110fa21dc53e8a91152a224c53a86a718e220a2449c3671125251e6528a329127001452e85058c0a20a208bca6500c60d9c546800514ba042c52b8a510052141440d8117110221dc53e8a950d4e349c62e89471126106c02d8166822f018c0028001149e045c1b988d1145e250260dc77d0eee2482282c00514ba20a43028c1b14e9018e5468063000a29742828a75071200c401588270c32185c6718a6d1b0629f2671c6111b3114160028a5d0c0a34dc4134063951a018c6718d370a0a29940028a5d021621f443b8a91152a1a9c63886a7006200bc0158829128e29b42c084d31b2a25ec5348899126e31424a3c77d0eee2a044a38a84881328dc48c4063951a1414532800514ba042c53a86051a6e338c2048a711a8222644bd8031005620a40318da49a8300c4017802d1b751026018802b188617b4414848b0ad6018c53684cf12f6226449b840880c7018c69dc24506c110266498a6908120d7a69bc005071229725f5cc6f0ba9255e51389b28a0b255c5f58d69000a297408585049a3f30a42ea4ce5948626ba5f5c957000a29741ca810b110221f443b8a7d15222a543538c7117d5331e610885498e3184430c8a7114da34d432e8581134e312e6bc86f08a0b18445388d35135222742824c1b800a29741ca80310056306c54a8c4b10e229f454888290c2218645388a6d1a6a19742c089a5113225ec4ea84cb0ba61bc260dc00514ba0e540858db11052184430b8a7114fa34d46108d8e92af29d40028a5d072a1814413810b110221f443b8a7d15222a546d88d4080c71df43bb80631ad524864ab8a84923b079c0b34063950a2484540400582160014546806306de0db45308a6519e2247463849579b5a2a0248ecccd19e2097c1f78d1e922f02441fa88bd1406255a031c917000a2a34088810b00c62a5440a8403005e00ac514889d123a0d7c1b2837f048a34da471cc1b1389018e016802b102a288c5158899113e24dc471814900c633945324063902a28a444e891d1442228c520806314aa00bc0158a4f19e20ddc1f7836110b2215c6c782450d7207bc4798887116e331c0488a8505d2097c69d4d338e52335624b8754922f042c0028a8d122e0db466a893719cb324c5348d9507f60dfc1b28a61048a3392698c4af08ee34aa48bc005151a042c5328cf108062a541bb836107de245c1b78a6104be347e5428d591021245e0028a8d0216299453a8cf108062a541f7806314aa00b40158001149e20545108a23145228ac4518899113a227c52089a512fe238c42c8149039a245c08c81ef19db234451788f299bf152c6b64cc799be0fbc1b2835f048a0de46764cbd863210ba645c031005a347a642c3d30695245e018802d00561a6c37686eb0b7229c42f585f10bea122c6c248c193a2225e04888971181141648e897f1a610016282810b000a0d9c09d8917190a29941b48a610062))) (q (q (ReplayFast.packedGroup 6 0x291c424863510b220fc1d28aea9daf289c4d985d49dab1df452049db9096276a737c59d1bf1321e22b8eba93b73b4c587884d15f61b4c05b80b300e201d4323871d15fe1a444ed8a4115de20bc58b86a11d01290605b80b1190d276e5208b070ee62bbc05b80b30e3a2bfc05a882f162e1a8472c89d713b6289c4ee8a251496206442c83671d49290605b80b30e3a2bfc4178b170fa202dc05886a110aa291c5208a27148627d44e98e5915de11fc274848b0eaa1ca47374ed3909a3b4643e8c8e9d9f2924766c8051d9728345054ec9892e3b162c084c89d8305a456f4ebb9022338c2d84eb98ee62fba739c4971c4b396437e85d49ba71a847504cb78e8611fc5774885891617a2426cafb0da601c403a8e250dce1c2c4268af71ba617cc2ff8af3110a1a5a639c23b0eea1d1a4d5c9ab196e0cfa442cb0f15be22ac2cb86471cce31ca426ce2500e201d44428b0f0c121a5c4268e729c8f1f4424b8c9f97d62152426c885161e01d40388e250c121a5c3098aef0c2e2b7c5798afb0b3a1c2c3238c9f162e1ac475c8ae715be191c1be88251c8e213471e4eb981ce38b472389a3148626bc52085d50916125c5838e839d061d9a62dc0b501660e3c62d4c9f9c4a01d40388885161e182475c488595f601c403a88850d622c5c64f8eb9905e1a5a753c8bb0121327e57d88850d622c5c712868318932c4c3d38e84934b125c2ed4985993e2042474cd0d102122167128afb0b3a2a6c0538a570c8e221458b8985102a288c5128a21146e289c52189a5146a26f450a8a47135e18cc31a885510b217542ec82f50aae072c22280c3012222e451888e9115a261c7538af30d062c4c424819318913a9e71685b1032214940bd8501075a1e6c4064985910a2c5c712870b06ce02d40598ec5144e291c75348ab86da31ca442ce250e16393440a882f15f616745108a43135e17642ea8a23146e28544de8a351536029c52b86471626212431986350a52064c169854f088a030c03788ab107628bc5758885130a0e9c00985010e622032712cafb016602c4038807515fe1a4434a8e251d763ae40af83671c2e184458785f915ee04c47648ec09d6b3ad472c4ec98c8e167434e8c671b1e072c42a82f51536029c40c8a23144228dc52189bd135e18cc31a85d50a9e030c763c091117a280c46b81149d7b289c51288189d732bfc3238eb9161e18342fb8aef15ee20bc58b869d0b021bc44ed89dd149638cc7374eb99c2e2bfc3238ebd0bea2bbc3508eb89d7b2bfc56f8af71d8a289c4eb8a471d793b1651288109d7b363c350885505ea167454d80a70dea1bc40f48cdf012222e451889871d7a288c5108a37148626f44d786330baa148c2228ec39c66140275dc10b105e2c5c75d8ec18d422a6c0538647026217e457b859d0bb226c44d789b7146e290c4ee89bd13a6292c31a86f50de2363c42a818f037a337c17a8ebf812222f450188f903d93aee4178b170d42042c56f8ebb15ee16742ec89af136e290c4ee8a2114963af458780b50166363c1f7887d1d513af605a80b31b1e30341f78ae707c60ddc2174ebb8bea17dc5778eb9161d31ce6398ae69d73191c7404eb793ae1bea75acd79103138ae1b78e2b15c53ace4ee89da9d6313a45774e9f82161772625c581189626ca369ce9f0da63ab45874eaf8ee21d12756c877016a02cc2018ea9870610da369ce9f016a02cc369840306ee226643184368da73a7c32386d31022288c44c8a3516262b9c7548eab878a2122754c83b15d51bf667289d28da71b4c37e8097012619f434186dc9813004c60488f29d3f1b4c37e809701261b8c33986e49d3b1f4442a4e9b9482290c5024e8f81fe05a26f2c9471091228e4a388548da71b4c7478b131d3e2c3c58b869b0c8e3a7437f8de506ce0ddc57388131442288c4518899148228d44248e9b078a2baa6f2c0b501663aa452088a3146637944244ea9816a02cc753c8591d4b0fbc21b4e9d8da6025c0498e9c9d471f44750cd8910a93a7e36986fd012e024c2fb8383104e1bfc74ec63f0dc13a6e7198e99907e2c2a74bc6f510923a5668589d49d2702cc05881251d230e240b34e8f8dfa025c049867d0d061b82746c7c91d171ca43aa4e898ffa1bc2743c0d71ca13a1641b8b0a8da701c403a86c90da620bc34a4dc1824a3702728c4570b8d1bf603a80711ca21bf436486d30d211bf603a80710dfa18fc34841178c0a045a741c7c710a9315e62b80909d03396473fcd79102139f625687770c0213ba73ac6011051398607383409cb3160437846fd962e39647288af30d36191c37e86ff0d7e2bec7308b0f104e39d45838d6915ce165c3e8838915be39ee0738cc70b6539e65238e77944e27d273ac8230ee239ce5818e718f4a39be4188b0a9cc3394435f8afb15e6165c37e8e6115ce191c72f8e6d1cce2b7a736c0b3016239ae0928e698702059a733c0e71ccb37d440b4e5f816602c41b3836d1cbd398e41a8aea9cc31bfc6398e589cbf2b7c72ec12502cd396e0388a5b024a04ac0824c73816a02cc6394e599ca201d403886990d7e1a5a72bc48b183d395643980b5016637ca729c9b1146e28526d5cdab134930a62ca849708ca175461485b09ca3025c049807500e218fc34b882f0dc9393e0b38ade9c9b02d405983671be535e66bc8a249c970efc4244e498682) (ReplayFast.packedGroup 6 0x104127425180820942129c04104a51276021849c8943010c250449f8086127a235c03108d511a6018846888db00c42364583815e160a028c02b00a1013e015804e80a700ac02940eb805a03aa749c77d1ce9316e43e8c5a9bb718147494d61809635822c8c0391bb512f605b85908977012c25e44b7809612da25cc04b0975016e02584b8808b011402d4593816e164a2c7c0b70b1d163605b858c820700d40814105806a0412083c035020d0c7605a831c80af011402b4059808a01620fdc0b303f530f60258c3c825f011c09744838072120a084c035021109a60248268890f00e4243448580721212244c0390911090e01b8242848300dc120423f806e08fa79bc0b31ee13c7629c8f1c9e6b3cdc79a4deb807237aa7dcc77f10513ede02a81669f6b16142744c77896a1dba50aca37142a31da4fac3fb13e927fe50689fe9f6717ec2f44fb180aa05a27d7cc671c413eb651089fd994a38ca49cca27127122e651b89fc915b3e843f08091117228c445687b50f6601ba7d5c47308a93ea62ce8b909f4f03640a148b7916e02427b0c4971ec13e96366886e9f471344269843d08d93e863318f9f879a21227cec6ad10b13e6e07183cd067d3e660cf833e916701bc4e788b29f2f1ac47cac59d0ba93e4e3268b929f231d0c22b84c89417282c50689d89f1f342c4d84f8d8f4e2e7a444c88900253e2e085848b0bdd305618a806f182a24c24b4ca1f12d13e2610b874a92cf28c44b349b3944e26cc2ec4f878f0620ae30c882a9f0b01540af4f838f8e3e0624587669eff015430c81669efb1e0c300882a9ef71f6c42a4f7988e61d0a7bbc69b0bd13dd625285e89ee3074c0d281fa9ed71e945cd4f619ec21d524fbc4570ae613a24facf6b17220dfc6ca89f7173a0d7441d8ba104be2e64122810b13ea3dc47b9c77f10493dc61bf8d9502160d74122825f173227dc5ce883b17423dac5c889f5104a2e5c1bf835d051e10c41ec8f4d8f6e2e7a4fac37f11023d345ca8a470fa21a9c51389b313ea17647b6c8070ead3dae55b8af314e60dfc6ca812506ba091412f8b9913ee2e7412d883b1742095c09680a50256009c2578f6b0bfa3db4412887d173e20fc7b7c7a717353db640d828f086e10c40d781fa9ed717a434d88290efe2e5c3e88ee71b2d3da63c18e749ecf1e0c4144f5f9e9e2e7a4fbc811145228344fb837f06ba091412f8b9910762e847af87570e523d727afc37f1ebe0d727b2c51508a93d8e2ce8b929ec3201c2ed4f5f84be2e643ed8f5d907e2e6a7adc47309d93d661bf83d319453d5e23e87429eab091408583629ea70f4c2174f51862a024445b892e92df28bc4b74f4f8f6e2e5a7a6c88110ee2e545d08e211b1e1f441f78b991e97097c1ae4f4990622e6a7a3c26506c93d0e24b8f4310213d1640a8f439c7e1772781ca3913ae198c78188489e83202478088568d1b1a34345807c9e7f1a1c344807c9e7b1a9437c85490ba9107e20f841506b93cee1a7834b0366041279cc40102420d7a79bc83910822dea79acbbf1e6720ec5b64f3180721d1a797ca15101932d665a84ce9afb01246be4f2d806a00e42e34f2b96d22d9c5b68f298b2e30aa793c22308ca32fa792c067067d3c8e2fb85c49e432b4c0524f1f8e421c8c5eb48b7945e22da78ec4510a39394e5dd860d1701361e4068e530ba926be6c389ae9e370c7c19e4f1986ce395265fc5b1197e1cfa78bc10b0bb53c5620583649e2732d42d84f11826638b2758c0b70162122c24b8eb0913f039c44f8a3c9dab183476a49a7944e269a787c5d309a13c363d38b1293d7289c4f548df944e237a780cf0114913c2e43b88269e13202c2d94f078e5228924beca2712f93c162fa8c069e07066437a4f0198621d5277fc8390d2d3bf611d8748909b1a5c4268efb96263b4e3d38a25907a2c2a4edc04d15c525ce23285b891770e5c217484d90661a5e36980b7016601c403a884d11761a4434b884b0e3922ee4ed86470da62bec426868315fe3b4c5878e170d4222ec7518b0691771a847408aef0e9a301c57b859d0d423a0454d80a71d4220443ec87d7144628945108a37144e290c4de89d7148e26bc37a88590382024445d8a1f12e617543198445093d3be611183409def125c77ac5d50eaa3bce61889b49de3329c42a4ed39da6276a776c0b501660fbc7544ee99b4e39e442c4ee79cf22152772c16115bd276e4ed8b03146b1edc58949db909a1b4c05b80b300e201d44ed86950e3a3b7442689db00e201d434a8697162628d436986471dca2c3c7738ee915cd3b9e32386d31dce2c3c4288b130bd2025403980970ff63bb401284530f4e2c2c777c83f05761e8a776ca5b153e025c25c847f1482171c3c080f901fe2b8c0138adf06ee08d41b7834b10263bae1df8d0e9dcf2c3c05b80b30e3a2c4c2f485eb09663ba47738ae69dd33ba451c8a27144a397c40a4ee99d563b62773ca5b153e0ddc095802704ca08d41ae8415069525fe506897f099d3b9605b80b311021c72771c7c710ad3b861f7835c9d331e9c74c4edf8ee21da251ac6d3016e2134059807100ea276c34a871d146a3b7643c8b16946b1b4c05b884d016601c403a89db0d2a1c7451a8881161d3b6e41f8aea9db31e9c74c8aea946b2bdc4ed8afb1626167435886470f4e20445858a23144a28dc5138a35137a)) (q (ReplayFast.packedGroup 6 0x2eb45b086490b2e0c7c7ea8a47148a292c4d38991133e3acc2d98fd98e4a1c9c31a86f5017a0644073888702ee3f5e47981ec9fab0c7c2cb86490446216442a83f307e23f041b48fd313ae27544d389571322267c2d985d50e4a1c9c31a80bd0aae30027e9c5970c921bc437a8cdf116223e40f6818f032e18d42d989a7137d3f0642c8fd313ae275449c899f1f823c6a7e9c85907e20fcc18f86f10dea337c0f38bff0866261c1df8cd11e36148449a895d12c618cc39287230a013f167e28b6f16d22ab45748b6d16d619242cb88111ba6288c5108a2b1966267c6728ca51d6616cc31a86330bb2216437886f5032e02f47e8c1c502f6151c17a8fcf87422ffa7e2cfc51f962d045a18b3b166a2cf459f831f0b3a36245528a6115c221641f983f110223f363248a23145632cc4cf89a11d6616cc31a86330e4a1c9c37880bd0a8e30027e5c36b16a62d645ab86490b2e20446e98a23144228ac659899f19ca3294759863510b205dc1f880ea9f8b20545118a21145632cc6b2899f19ca3294759885910aa0fcc1f880eb063e324c7e28b4116862cec5708aa5167a2cfc2ce85d50c9218cc2ec89a10aae16c42d9843f01763f263938c0081d72d4c5ac8aa915ca2d5c5aa86490b2e17542d986f50c6a17642ab8197017a04cc5ff88cb01d53f1640a8a21194a21641f883f310aa28ac7598ce51446267c18f8fc5172e2b145808bc1174e2ed42ce85d50c92268431985570de2112c3cd852317fe261c2804fc5902a288c6b28c93063e2884652885907e20fcc5158eb319ca28a46928223067a0efc1e183c1086610c40f3830f05020a24122804101520d8c0858fc517262e447e3c59d0bb13f167e18bb3174a165c2ec4fc38dea35c432d890e9f830e9431a4fbf9f7e3f045d986b117493f0635086a717453efe5e58bb10d3a2efa6e5cdcb178d3cc65e3864d17753cbe2b0856b09dd38765468bc715a22c3459786f50de207ac0f48c3b8afe15e44874adb82020f841a64ad786de01341444ad3979619345df4acf83b207ea182c30506120852565c2630edd2b1e2b5856708a92b0e02580470bd92afe3948e1c95772f143268bb8956f2f8c3d68bd4956700dc7984aaf96662f2c5a68b8f0ebf160402684d08dbf1b6c2b786e1013e07843fd875f0bd91b6e36f80a10db52aae0f0812e954f11ec2744aa388e213a254fcc3b17892a760588032950f05a4271803294ff1e9c3db8bce94f71edc5e84a6f94a61edc5e0864d176929ae5d1864d1749297e52d86950b85296e2e381b50b852966095835e945f00845174a539d5629463db8b5a9487011c0248362946f012c024876e9463088c6284a2f81f2289e1a7834d05be090250fc60d143b1ddc4144a1b8a32115250cc60d142f1df4414402794ee009a509ca73143528365498a18940729fc50b49e5951e284a4f1ca97141927865458a0293bf29bc4f249dd94ce278a4e7ca5f13c1271654389de93832a0c4ee49bd94c6273a4ddca6b1389256e53d89c0814b296c4de404594b226ea01dca53007500a6014895a806700cc02240578066015a02cc03300b101460548050809f02a402740538152014a028c03d00a1013e01e804e80a700f4029401f803e029200ec01d0149006e00d80a4804f2aec0134a1b956e009a50ccad7004d285e561802694272b4c0134a0d95b6009a501cacf004d2796559802693c72aac01349e19546009a4efcacb004d27765638026939f2a9c01349c5955e009a4e0cabf004d26f654f802693772a74013409b8136009a04cc099004d012e025802680930124013403b8076009a4adca51004d027604e8026808f011c013406f92b601ba009c95b002523664ad88d8922b256c48a4091939e024247dc9cf11f522c650188b0912b280c44a4891940622424c5ca03131525ae501896a925b287c49648ff943e23fa446ca1f1119242650f890891ab287c46a48cd943e2332454ca1f11511cce5188732936f28c44e249879462261a492ca311249241e5188906919728c44654901945e24024a9ca2f12a5248e517892291a328bc4684991944e2642477ca2711dd230e51388c2934328dc79748c5946e2312066ca370199267e51b89bc929328dc4a449639486258a45fca43117d257652189ba83a325740e841a392ba068a45ec95d1179253e4ae894e91cb257447248c793ba231a45ac9dd116926764ee89c0932b27744db48fd941a23f2226ca0d08990bde50682f6841b2834106480d943a20324c9ca1b1019264650b880c92c7284c406496194322032399c9df0e65257e4f28732925b2784399490393c61cca2d3c9a10b4d24064ce85a691ff267c2d3455b932a156a47ec9930ab523c64c8855a889b258422648ef92be1132463c96308990bde49682f6841b240c10648c591fe0832461c901041922fe47e820c83a323c40e841a391de068a066c8c3019922f646380cc916b23140664091917e0242458c8bd012101be45a806e915f22bc0374895916201ba009c895002522464488012911b22340094c478072311a7dec815178d3eee3e48d329aa71ca46a94f87873a3e1a7bfc77f1a353dc61ce8f7e9e730e0479c4ddd90fe377261fc04b187d07b605581ec83df02ac0f740ed805a03b2077c02d01dd0c560568314845300bc1144227805e089a08cc03f0231045601f8114849f) (q (ReplayFast.packedGroup 6 0x20067df880117422e5c5c98b9116a62e7c42c859d063e291c80b899090033efc4008ba717622cf45d18b55174a216411185970c923fe452248018b2a20045df8bb516ae2ef442c831f148e3fdc4c848018b2a20045408ac517822d6c5ea8649063e21645238a451496269c4ab8991133e3acc2d88e2d0baa112431986f10a4a13040709014900316544008b6516b229945548ae510b219245238a451496269c4ab899f1d6616c471685d50bb218cc37a846508ce117c0cb80bb20352006407880110b22f2c4068b4c90030c7c2ca8a47148a269c4ab8991133e31b42ea88010c9218cc2a78ffa9003401c5e440eb81d6203c400882f173e2de45de8bc916c62ebc5a58bd30d3a2032400cfbf10022dbc5b48b7b14d22ab45748b71169e2db45b586490b2e4024659899f1e5616c471686350c6612fc22f80e901c2402c4ca8ce51496274c42c88550dea07042a982f51f9f3f3c0bd500b8baa176480581c5134205ec190888d11d540265b48b6f16da165c3248ae9155a26c44ea8a450baa176437886f510b221542a481bf05ea225c458897711da407431a89bf134e1f44804501d837e030c0c7817aa0132da45b6859716de192479585b1097e117c24f48019f7e20045b28b5316b22d6c5328aa915ca2d5c5aa86490b2e4024659899f0b6218d4319846508ce117c0bb817302f2406c2ea89951496216442a83f1075a154c5ff89a10e4e222280dc54f20162684192888d1312406645787b10a01402e39087271ff940265a9900b16a9200618f8fbf10022e5c5c88b9f1726167480489a1202f1c8c7a450118a9e14a428050099726224e2ce900890030c7c7df880115022d0c5628b0117822f545d38bb50c9216744498cb3133e26842d88e2d0c6a18cc22180e701c205dc29290110baa403480ac54f202711ac4b2896f110e1cb424f5011932a339452589d310b2403e1f88fd2a01b17542ec854f09821bc44e98ca510b23f061f88ec6912716743248b01158a24644d889d5148a176437a88590216079c0df83f11fa60e0c21b836902720d8c1878245050d200618f8fbf1002165c7e08b4115c229845528649201a32cc4d085b10e42119439d8b4516723fcc3bb8892a01b2cf4805c59720113f062cb8fbf101e3f044068bc9200e40264d88d218bb2042c6905007863e2684802c7231fff20c45e2480d8b2e0c7c3248fff136227542ea85d90de21bd42a48063037e20341b48ced0c6a26fc4d38ffb132133b60df817302f207b46768114901b02bc2a480430446165c40687250e4e3fec4d189ad12ba24fc31a86331e3605cc0bc85231fb53fee39387250e42010c2d88e2d08ca03847fd480d815e088c2cb831f1322264c40689bf199224fc31a86331c5a3c6c0b9852301ce0f04801c1ed2003225447c4fff8c92165c18f8cb3133e268463685b11c5a18d431987210e4a1c9c391846508ce03a407380e102ee3ff42ea8ce513a61bc437a8547131707b4280898b11f13ff6021854f1ff7127c00989769f83088c2cb8a7717622ebc57b8af515722e943248ff913aa291442c83f307e20e0c7e983691f813fe655c8af514ea0c7c65989a11fe616c4390836708ca2ea45bf87771049200618f8fbf177e2ecc55e8af9167e2ef45d1859510020d9c1b48b25104e18645c08ff91362275452285d510b2124c1f983f1116223e42c08e590df2197c0f64ff993423fde3918ff590622ee2400c59504462be455e8a791fe624644d889d5148a176442a810b07060d8c1228281061e10dc0f388010df13fce18f8cb31aca26841a08f1b0e4a1c9c07480e10782221c7018fe38cb63f1623385b081d703ac7e2882f17c93f160758fc51fc63fc64178b789fc73f8c7f7c82f173d3f8e7f18fed905e2d8a7f1ce491fc23f8c7f5c82f17913f8e2cb86491fc63fa64178bd29fcf14047f2c88d13113f8e7ea8d6d863e0dac11188151ada3aec5118a211456119c22f8cb31aca26846728eb31c5a0cf439385d50de203a407083c1008602bc6054fe1905e2eba7e2c0eb1fa23f145b78b6d0d3a2daa7e2cfc516b23f665ab869d16a93f1618f8fc5144620541b58fd5905e2d2a7e8cb951f9b2e4c34e8b909f8b21bc724859713423f145e0869d174d3f1639087231f8a1a745e187e917893f165d587e9175139264178bbc81d73efc7ee80eb173a2a345e38b4915a22f445dd8b7717ca2eb45b086490b2e0c7c7248a47148a292c4d38991133e3acc7ec8e2c9c932ddc18f864904462c345688b0f151e2a347ea836707022cbc0738e4881d73f747df80eb16de2da45568ae9169e2db45b586490b2e20446e98a23144228ac659899f19ca32947598e2d0c6a18cc2ec88590de203a40708fd081d73f747df8fc506ce0e0440a8a23144228ac6598d65133e33946528eb310b221541f983f101d60c7c6498fe116822d0c59d8ae1154a2cf459f859d1f993f8642a8d6519663f845cb8af1156a2e4c5c88b21044616742ea83411342155c06c8fc98e4a3f227f0cfdf01ce0d041118bc1174e2ed43248e2c9fbf2a8456e8b271fa62c927eecfbf17ce2f545e58a9515b22c545a68b7b17622e845df8b6504461674408864906d60c7c5118ebb196635944cf89a108ce117c2d9833d0c6a1c9c05e81911fb70f046054fc59f8a2e745468a8f161e2f1c5a48ad1161a2f445dd8b7717ca) (ReplayFast.packedGroup 6 0x2c045628a8110622f3c394872f0e622f348158b290baa176408781110706223450f8b8509263a9c3e590418b0240fe1888804a07b20c47198bcea0632e9c2ce831f17822c045628b43150216a48238a23144228ac6b2899f134233946528eb30baa176442c88550aae11240e583f11d4e406c4188219179e405e446879b202d224e36d839f01d616a47df889320622ef45e48b6317ca2a445d78b4b17d216748238223208940c67df9031175a2ec459e8a7515ea2ae45aa836b208e088c18f8a23144235946528831067a216442a904d175540c67df903d16ca2d645328aa915ca2d845ab859d206220446e98a231442267c4d08ce5194a0c9419385d50bb221642ab81cb07e20eb4753863b088a223281ecfbf063e40f4820903f177e29e455e8af9167e2eec111836b208e288c51088311aca32945dc833d209f216442a904d8fc21ebc3d883c320970fcc824c3f1121d40fe18f859d12c6288481f8be7208e2d3281fc31f0b3a258c510903f10222d2281fc31f0b3a258c51085a90446411c546831f0b3a26845228859132626744ca8963126a274c81f8d86a08f0dac40a5041a07a3efc39190091fea1c8c8208d20a08b288c5108a2b1aca267c6728ca51d6617542ec901b10b14106391904306d620546539040a08720c45ef504184461c8c40385a9106221645ef8a8906d620545118a21145635944cf8ce51d66175481fd01b0bb140f618f8b4117662f1c2ce836b102a20c45118bc50e462682449cfbf11262ebc81dc83120731e945d5503782661bd2449c89320332ef47f5c8311fcb1e945dc48938b3a203c7f5889307de40645b18ad516222a445a58be9063e088c6c78a471272255c4c885d90e4a1c9c7f2864f0c963f6c816d02b166140661f7859d205a2d945328aa915ca363c8188a47148a292c4ab8991133e3acc2ea8325064e40dc4468989207218cc37886350a9e148c0b99018a07329945549037111a2b94327864b115e1ec481750378932123c5ae901516a140b61f7859d101e0c7c8168963132626844b08d8713a624d44ca899d148a010c80585d910b2018c54b8b17169a088c80490370c8e1a3431986f50c6a0a9c16284fb088a13dc0df817302f2305c457888d17fe091c1065037844640ac59983691e3640d61df884ea05b40b4391900904461c9c39283ef0b3a203c6c78a4714963f9449c89571d66193c32585d50bb2402c02180631fb61c8c8159028912716744498b6516c60e0c4188b5f1c66291c4ab85d92067042c1af50318e4640be4188b5ea04f05e460548938b3a0c7c4498b4b204e40b63918d2190622d1a449c31f0b3a203c449902d1a422fa46c78a471fca2642690c31f0b3a203c6908963132626844c88d8713a626544ce8a451296010c80586f50bb221640f3806320120a9c1d983bf070610ca7f2c7230e4e1c942ce8a47148a255c4cf85d50bb218d4319804300c605e47f29010a05b0c7c2ce90270c96193c111859d0e4a1c9c6908ad516222a445f48d8f148e40ac49c8957166217647edc369021e3f6c78d4d218e4640242ce8d8f148e255c690502b8c2227b2814c8311659224e18f859d1126409e4c989951a41409646688aea037072c805804307e221542ab88b1116e233c47c90230c6a1bd40b9901aa0470c7c327864b1c060f041a18f1b01760da4076489384460c7c2ce87210e4a1c9c4498ad516222a445ed8383104e287c3088b8d166216041b4804d204235944cf8f1b06820f041d280d9110e0f0c31a85351c05408648c89d505121be480ec30f03ce10da449c7230e4e1c94111831f0b3a16a44498d65133e402480e863502e605e41d283431e3600b41b38369104e03b430888c91542221a80ec7230b3a40742ea89b51b3a0e0c41386110c1a20c45c4875f1659407e2c084d0a03b1c8c392872104461674690804307e20fcc325864f132a339452589d310aa402c2ab8c57112e22c44c688f90a02160431d86f920370e940f683691e35405e061863aa02b1834809c7771045315e02183f110aa155c62b849ea01702bc05586f8a01320c45f14feb97962f245ac880d863e20c45e28723134220065228e3281d703ac1f788011fe220347f08feb0d3a39227e5cafb003e006c00e895a901b3f2c4068b9717a22a045a18ac517822d6c5d38bb51ff70dac18f85950c9220545118a21145632cc4d08ce51fdf3acc2ea8fe99fba1bc2406cfef101a2eb459e8a7515ea2ae45d18b55174a0dac11185971fd120362ca8feb101a2d845ab8811144628845158cb319ca3acc2ea90090bb120362ca8ffb101a3f527fdca79157a2be459f8bbb04460dac7f4c8151fe6288a6b6cced0c69203632485951ada20327e5cfcb1fd13fe62358fed802625b27eec4490a9216cc2d880e1098214ac8094fcb9fde3f847248feb1fda203c4068fd49e5718644f648019f7e3cac4008fdd10b2291c5228a4b134e255c6a78eb31ff23fec80590150b3a17542ec900916763f2c5ce5009933e31b432485b30c6616c437886f5032e02ec222852508ca02bc8045015975a3f2c59e500b97a23f2c5a150098086406a803c31f13413fee59f8bbb1f973f2c40a4ff996822f1c7e58fbc9e573efc5b78b6916f629a45568b71169e2db45b5864910b240242cb8a471966267c4ab8f2b1c7238b431a8633097e117c07480e12015))))) (q (q (q (ReplayFast.packedGroup 6 0xc7c5c98b3f17762ee42ca836b20fa20545db8f839442339465285d51f06215272bc31f0e6a16747f488591cae0fcc1f8874d20fa42345668b0917be3ff484e4fe98b3a291c52589a712ae353c4c88eb30baa010c84f881506d62cec5308fe8a13f010c5ce8a8d1fd142765a3904717bd395e2ce8e331cad41fe67985b0983f307c51050679d661bc272bc8550f8e2d1c5ef8bd706d620543b38e5714414116833904520fe2f1c4088a21194a42664188e33178941165dd9045102141fe18f87350b3a427442c909907e60fc43a6907d106242345668b0920fe2f7a84ec59d148e292c4d389571a9e264475985d50bb220440218063173a3fa63248fe8a1330c7c42c885507e60fc44189099213619243b987cb17be3a045c4509b9c662e6a84cc59d17b242345828ac920ff20447fec649145637dc7598fd29c4b3efc7128bcb17622e845df8b650c92165418f907f10622f8c7fe87291b0e26844b1848b092e26c44ea89a3171e176437886f50b6616c42b9813308ae139c30c8b329ffb0c7c5d88ba10b2a2f2c3248a95104620941c48b330c3a039c25f8e2d134633944ae89630baa1764319872f0e62043c7fe4e259f7e38945c88ba316aa2e942cb831f0c9220c45d58e33148e29144c8899f0f2a18ca84bc7710efa2ea484acb7f21271f44848cd771cb138967df8e25067542365c98b991736167483e4f8988ae3e22840c82507121872712c77d211a2d4c5ac8b5721022d442ca86491c4942363be8771211a2e4c5c08bb70b2a391a847cc6f10a942363be87710b3a40345e190179c8e2e0a806c59d063e1df44078735201a42342ea85d900c6405a846c99514963a72845c0e70c9216ca80bc59d0086125c5be86490fa221545238a4b134e26447598fe8a01b16743b88b9920da2c1456486491cb2275c4ea89a712ae267c2d985b10c6a18cc07380e102ee403257dc0eb1f7e405c57d8bbd175e2fa42ce90898676421e3b8877d17b642167238b8c95f73efc57d8bb1177e2d942ce831f20fe0cea841c2170e8941fe3b8877d17ba2e3c24b8d870e52402257dcfbf15f62d5c5aa859d20fd42063b8877d16ba125c5a8507f90622d7c19d87710efa2d745a887cb20eb1ca477b4afb9f7e0c7c57d8bb3174a16744188bc520fa41bc5e1506d8ee21df45c3505b873620b257dcfbf15f62cf45d1905b148e29245258eb31d9639dc4be831f0b5220c45d590750b4a168c836833b0fb62ae453a87350efa2afc5bf82490b02004c378880512da192c13a8fa2a0eb41f4836d06f17512bee18f906d10622ee47198a471cee4204403907f0fb6420c3aa8afb101e122c24b8b811ca641d2841c77d0eaa125c5c05081a0fa41fe8378bb6a0db0c7c2ce906d10622d1c83e906f168941f639487db134241c65228854a0db41c4837906ca0f715b425b506da0da1ca4583859d0b5238cc5238a45149624e44ab899f1d6617542ec848b20fa41ec5c3860d20eb11fc83a507b8e522a145648b050e621cbc2ce907aa0fb1ca45428ac9160a1cc4397859d0efa2e1c83dc49320ba1e540bc863aa0ef334442750718b3a203c8388a471492292c4ab8ecb1d6617542ec900b0086122c03190770b02124c24b8e590df241a4327864b037e40c43e3880506220c4c487507988fe1df43a15077a0e6183476a847f0efa41d641684ed0736015a839c831171141c642a87d120d241be3b8833aa0db167418f8d871342122c52288550f8e40c4835ce330fa241a64188bd6a0631dc43b350178b5203ac39a8fbf20622ef45e48b6317ca2ebc5a58be90b3a0c7c1b58815144628846b2899f1342329480b5031a0622d94833cb5920cb2d845ab883120c72d7c830c7cb1ba540c67df903117ce2ec45df859d063e2d341b58bcb102a288c4d08a2119ca175422485d914563acc5148ecb133e3594804883120bf1ca4398901b17ba122c58a8ad9152a16a43b3876b06121fe42a2856920aa417405c826513c54176009888712ee232424f8e590c9e192c811821f1c05406e3948bdd0892167458a8ad9152a1dcc5c784931cb21604327864b0df206fc80d88050f560c44487501b8e621e6c3e7901aa0633efc8188bad167a0dac633905b906238cc5d550319f7e40c4829cb491b1241364188e33168d40c67df904d2062291c6a7905920a6411c5dd5059a08e2f1a829ca471a9e411c40390430e521cbc3989052a0af1dcc3a1505397b2410c5258eb3148e255c2ea85d90f96414c2458bd91c4e122c5ec876b0ece0c248218831161a2b4454687f90a8a15a482a89e5017222244438971093e3964327864b0f56380a829ca4b1d66292476587731716160437c8805037e0c44829505588f21152829cb0d15a22a345258eb30ee62e2c72c84930c9e192c5ff87ab182d40c6818899f1aca1cd4449903d06d6324c42c83f107e6215440385a9202e2b0457e8831178a1cbc398879b0fc2406e31d8ea702f2223280bc36b192621641f883f310aa201c40a8a211456339475985d50bb2402c02184490e9e155c80d8ea70432405c496504d863e41345a48b3f0b3a41464d08da0a09b0c7c81889a10b3a2eec1b58815208b2884652903d906238cc5dc50319446291482388939c66410a075cfbf0db60e7c075889317a62d0c5e08b5b17aa2e9c5da831f0b3a40c45e8903d148e29244ab89911d96) (ReplayFast.packedGroup 6 0x4192106cab301d62fa45df8b65041a1a7c3519009208a2f54391831f169a088c58a8ad9152a0dac4098a23145235947438d25067a17e42fa87af0f620f0c5998b8f1c06013456b88b705ca0a12106cb6517d20834822cffb17cd3a1e4f48d650e7e3a1c1a0420d863e2f545a68223162a2b6454a85a906d6204c5118a29145627a46b28eb306820cf480483bf07860f0439190b113421cfc3d785a5109e22bc701888d0c8e23344b482ad0de21bd40768469041a15d40f48247116d2ace075904515661a6c8598bcb15822f2453e8afd16822ecc5e38b5910620dac35a86b7178a429478290b51785429618f8bc706d62bf453e8ac10e6a204c5118a29144235948588ecb1b3a403c6528bc717062bf453e8ac10b5217343e5885707e222dc44b896512ee128485c8b27009a4294267857d08d942e62fc90b7824a17aa859cab30d36411407590b30d421ab43558b3f16ae2ef45dd836b10622ee485b8f050bea2edc3ed8729102628a461888850ea942de4188bb906d62be455e8a790e6a16a45c08815144628a46b28ecb1b3a16043e590a4a1672acc34d904501d62f9c54a8ad9162a2d345f48bbf16ca20c41b5869f0d462f8c8598f0517ba42d64098a23201e28a2859c31f169a0dac58a8ad9152a20545118a291aca3b2c6ce900f21621f3e5a68b8f162a2b6454a87350b5217342c090a50f9e22dc44b896512ee128426487a908d942c639790af8b462682854c1ed0df5429618f836b100a0c4c18887a9116e25947018fa3078609ec19e500f98620c7c39489a10b4a168c72b87570fbe3a9c44682ad0432083272bc24b04923002559d04501d62acc5f38bcb169a2fa45df8b6510620dac18f8be31cae2f743948813144626842d285a3214a403c5f78b8ea01f2d9458a836b102628a46188ecb144635943948e810b021f2432588050eae0c4c80750a597ce2d341b588131446359418f878b214711fc2fa8ffd8b8e035c5fa83409caf20c45f18b4d06d62efc5e58e571ffa205c5158eb3145236747658bcb169a2f8c72b8b1515b22a545c78e810b02191c327864b0df2428c245876b0ece0c243e387f9100a15142b78313062217a470185f9116e07a459950a397962e3c2c084c9155e115c84ec5f90b85395e18f836b162a2a5439a85a90ee6204c5c78a23145228ac74085811aca367475986470c9e192c72b85f916660134851909c956741145598bc916822f1c5ac883106d641945e2508d9de2204a832cfad10252ace82280eb15662d8c5a58be506d641945ed881320ef28846528e9ca0cb2ef42d4906518ce2c4c42a87c71afe1d9c3b48b8d091612d4259826704ca2834408801b14523ce46ce875f166141965488b1115aa1cd43b98813171a28a45108a2b1d0216046ce8ca51d66193c37c8dd310b21f643eb83f3116e23cc4b281ed009a4272559cab320c940d63ed8dd29f23168c2d287290fb60c7c55f87550496092424a888d206a221c75383f3076a0f0c1e08e0315f7192c72f4ab395662bec5258eb3148a25245238d4f1cee0c7c4088b491776410c3ed872920fa2afc3aa824b0492122c7c8847f0bea31ac52d85c7025604940814f918b462a3456885a5111a221c805831f17161254753903507e60ed41df83c30782213c70186471cbf15ec3784afb8e9a2bea559ce5f1f22291c5258d4f1d6641dc5598ffd9e0a31646bf856f03c21b82559cab310222c3c5c585810de2191c7fe8742a0ef2f648238b449f23397c42a88930f8e2bec6bf8767091638cc8398581102228a46ce8f909e5b115c3a14e5fa11a429483487731cbe291c6a788112085397e796831f112620445118d652152170c72b84811cbe41da854c6471d0241ca72bce570b894296854908d1e5a42bc3b990a52162291c5258d4f1d6620445878b8b0b021bc4323900ca16321641f78125070217b43b18362a15f41845ec50ad870242ae092835ea11b17342fc85f5211a4294854cbbb214f3eb440850a5a14a41845a450a58e6a16a47198a47149625f46a78eb31022402c5468b2f171601342c086f1213a193c32590a392da1eac03750a18782087c19e50239196193c3778c17028e087c811509f85120a1c0ff8252a13b1bc43258fa2a11b1cd42d4883117be2a245dc8b4717123fbc59688111ba63a040268a290fae192c6ce84d109a63e8c21e84a120d725bc4b250459ff603aa81ac5a50b4605dc600500f80820c7c648824904da223478d83c3115d40362e18ffd890241da7fdc5f7191d3fbe2c08b889fd32644319863520fa1cac291854702e614046f68e029f0716048364e5781ae33b681a833e95f741ac42a40eb9f7e03ac39a8afb19da2e7c5de8bc916c62b545888a91175e2d2c5f485950c920c7c712885907e60fc472b8be506d620545118a2b19663acc2d980e71fa5395e806833a9c4b16545238a4b134e255c7f7899099db1cd47df8e2519da2f9c5e58a9515b22d345d88ba1177e3fec5b24ced9c4a3efc6768b91175a2cf457a8ab917462d545d285970c920dac40a8a23144228ac659899f194a3acc2d9863510b2039c0bb900e99db38947df88311cae2d4c59a8b5916c22d5c5af85950c9238cc5238a451496255c6a7899f1d66176440a86350dea0dbc6764e579f7e38948228831063e3fa42ce8e5716822f1c5e2836b20fa3ef47c18bc29fd3)) (q (ReplayFast.packedGroup 6 0x1ab43558b9314f22af457c8bbd102a288c5108a2b196635946528eb321922ffc75388b711e6432c86790d11bf616c42d980e9182e434e29590a8a1a3197c32d8c16a19f0dac850c31f2141432e5c98af9157a29e41b5831f0b32166c446821906823c6c07480e70b5a0f040f68c17217715fc37d4fdf84a20dac7ef8815144628845158ca51d6642ec81e8bbca18f0d042d7c8070b5e1cfa85dc85907e20fcc8058855133e32cc18f85970c9243047e989a10c6616c42d986f5001602243cd852501d2262a7efc25106d62e7c40a8a21194a42ea615c64b182d16ae2d58b9f177a2f943508fdf10b243046154fdf8c92165c52389a71bf630ae5598b308b570c7c6158fdf0d421ab43558b9314f22af457c8bbb0b562ed48648bff1d4e22dc4b388d515662c941b480e7218e432c85e8dfb043e26a44d68d9d127e0cfc1e18e03191e18045c0804d08c243362bd84d2a197039c1b4831f0dd6197c32d8e030782087c1a28935127a258c6648d5d0b6a3744221846aa18f1aac35686a10d36201c2cc859b157a29e44448219063e17341b480e70682431c49e86011aba2e040268119028943261f888570fc63fd2863caf9157a29e441185eb0bd21df43b8810b09162e045db804d1cae1d64862c14511ca27ea861c219043e383a656cd9d11c116ae350831f044616ac65690bd218532b62d586a10dd6430c1118af9157a29e418f836901ce3fcc1a088dd126a37444b18b810e4218048098bb68b571a8434d831f0b5632b4861cab3164932b6111836901ce0d0449d893d186233242dc84651702180480985e9176e122c6d345ab900e088c2d685ab21862c94302882706ce32b2861c22306d232b27efd03d10b20fbc7ef8b9d218242b45974fdf90aa21641f883f3063e42ec2cb86492182323c3028fdf1062275c4ea8b2d1322267c3cd8632a18319242cb831f06d2039c6fd89a3135a257449f8635074a0cfa85ec3691977039c65d8dfaa17738cc7a44c2b948a267c523831f18562e745dd85970c921a844c88ff78c661e548214f9188961c8c3938889002623d44c681ed0dee148c2a385009857291c18f8c2b0d421ab43558b931f222ed485d8ff71fe942ee57c8abd14f224e446f89a7063e208c41286050c020d9c5928b8101ce0d0419f8dd10432087c1e186eb1bf616e481a84611c053fde57c8abd14f2291c73b8a450ee21df45db8b810e52388c55f89a10922166c72b4c2b98562e4c7c88bb51fea2be455e8a7914963acc5238939134e0c7c7fb86050c022c945c0836901ce0d0419f82170432087c1e190291c0640d483e85b5176e115c827c7710e8d40d62cc859b110d40a632d8e5e9fef292c7598a4712fa0c7c41188270ee21df41c48bb717022c9483e85811cb201342d584d29f230c7c7fb8223148e27ac52289a11f2218046268b809f2324e44f5882706ce1cfc2d783409857291c4d38c2b1f223d242cb86491bf6323c30290289f23292c7598c8f0c0a18047c8836916422c7c3248e589f23291c4d38a45063e42c45258eb3133e24e46488f910b2e19244c886351bf61bd4398817302f205dc5508c09981207b27c8ca4712720c7c6488b9716fa3e4483e90349f232ad45258eb3201629144a48a471cee3e4481ad06f173130ae52389a70f4a40d41b38369104e18143008b21163e165c3248c2aa06b088c18f9035148e24e418f83411922292c7598a45100e42ec302900b1e92039c82750bb900e291c49c831f0682324452288271e92039c1cd8add209f2a847f95035948a26842cb8f4884a309445a54d21824a058a128cb3f0d422cec324859704a234826b8c0e716312ace30289ec84a32a945308ae1063e38cc5238a45132225244cf90b10e620a9c31a863302e605e40bb84f709f622344578ea707820fc41d9420d81d62acc1068bcb15822f2453e8afd16822ecc5e08b5904460c7c7fd8bc706d6204c5118a291aca349478d83c3078220c45e28723209e3a1c35a86b70bf217d43d78b27170622bc7018ad7217a0b9445b420d81d608341288b6316ae40bc3508ffb214e2d82480c5a5111909461068ab301d609444809035218242ec111836b063e204c5118d65067a28ac7598d5d144232945148d2510b20fbc1f983f1074a430c5de8d712189408e2998c169ae32c4456a836b063e0cf41df8c930b5217e42fa8b31171a013456b830f086a079c6b886f90dea2ffc45b857b204543166b2834101ae267c2e28e870c8e201c31a50c384460dac6b2833d077e0d042e690c30bf217d480590732052013456b80d9050a0c3c020843503ce35c40a38ea711aa0462861cd650682035c4cf85c51d0e191c40386351fe943065e990bf90622f3a85dc6a11fea2ef2859c43d094140d68598ffb208524061288d21169509461068ab301d624045a18b3f04a23fec5a44251954a298457090351ba6204485d87e318aa094451190bd8e460c7c4d090b10b4a223410e82ad118942ee3508dd310221f8c3f08a211d4e329485ac3f310b124061068ab3120203aa859cffb17c9413e111836b1026288c5108d65194a413c78d50a58f4a2ed2822c5f71045240648087a5208941965828ac9121d41167fd8bd092030c7c2d485cd06d641143508bb514f22be439182231026288c4f48d6513421cfc19e834101821ebc3d8844107862404701504586d6) (q (ReplayFast.packedGroup 6 0x448622189a0a23f224444688ed1d4e05f488ec2ef0775444e10e8815144635948738949063e445c88e83392225447640a8a23196639942dc903508ce380a88dc815144635948738a21194a32cc42a88570d5a1aac1f89119916e3a9c5ff8e0321a2117488b888c9fe735944f4831f0446431c7f951178b360384732445d8b3211742d8511581860ed2889c3b504a20eca888c4570e91443e47988f5116e4344886ccdf0de1442e4ea8e58a2132b7c6ed8af6a20f2eac5598b2ca1e30f0c1e090f0a20b180480951038f962f3a880c723175543fe3be8822a1fb2ca45598ba6a1f7186480950f98b321cbc4c850f78b2a176287ac5951321439e18f83c301d20cfa09fc0eb027e20cc8738be8a1e7007c00d8048a1e32ffc877c7b9182d439e87380cd8d4e1aac356869b21d60332876c33f03220ed2875c7cb204140160268286819b2ebc5a58be5173e0dac40a8a231aca433c5108ca51292189c5488b1115aa0c7c42b83f117fe42e459880cd067a0cfc10c80e321ca1ea460b40cd975e2e7c85c8b3116222b5442b83f117fe0fbc5a58be51aca433c45c836b15220c7c1e183a50746305c066834101b24084874872f2009033618f8339204222e45488a9316222b5487488070e5e1ca48028bdb0172033408585f11e8e12cc02550e98a521e826bdcd7b0509439e5f28b4b06d620545108ca521b943961d0892505620ee4871c0bd02f943767199020a05b01342695021907a2f8260dc1ed0ded247e1118c631e3504fe075862710662e7c5f4813f0d4e3fec5d7413f827e2f4c48f8a8790aa0cec3b887d117b5247e5cf8a471cee3fec5d79089100e0cec3be8771171a306c5ed413f973e2d2c09f8369205904fe5a58b9f1ff62ebc111831f027e363c1f783832056209c598860d171a013448f8341127624f46928d5d050a3d540a2491f973e3fec5d7902b16620e0c413860d171a01346c783ef0446038c48f83bf1e3635942c09020923f10cc21881e7061e0a2448c891f1aca3acc78d83c121b904fe5a58b9f04460c7c5238a4b123624e47598f1b06820efc1e183c121ba035c5a58b1303ce04fc59886110736171c543882ca1bb2a4458886f50df214b42d5c06f139219ba09fc1e7027e0e0c21c830f051109461778c38841b435c1da40eb81d608341288b6516c616ac5b090dd102143862568c1ca1bb2d4c5ac8b570c92165c3508a231442267c65286350c66216442a83ad134220c43cd8b5e8b572d4c5ac8b570c921a842d58b5b21ba292c75990d9a1b20cea86ecb5916ae1a84817ce33205d43663be8fe79cb22d422d5c6490b2e1a845728aa90b5616cc4d18cb312ba32944ea86350c6638cc42c88550de205dc2a983f1075a148c44b8963131a1c9428045ab8c92165c3508ae5155229942d58fe710b20eb431a8383137e209c4d386010b6211945a84fe7864e0c943248597148e29144d3899f0b6218d422f846702e633b64438c268b5719242cb86a115ca2aa453285ab10b221541f983f10706209c302860116362d4406d84650b62268c4ae89630c661c943938553180116ae3248597148e291452589a71322267c75985b10e4a1c9c39186350c661bc423381790a8e3f9a128c20d04a22f245a085ab178e0dac6318b9516822ecc1b58597179633b486c8e6517661adc35a8b9516820dac2cb80e121b9437e35b86b52162401286ecafd14fa2b0418f88151446288465989a1194a16c42218fff200b1cc4444900517fd43665ca8bb3168233b4867836b15fa29f45608bcb063e436419f83c3209143665ca8bb3168233b4867836b15fa29f45608bcb01d241262cb881514462884659899f194a16c431a863310b221540bb85250aa64122676cb41219e2bf453e8ac11796194432a8c17208e28846768ca50d6a1adc4188bff178a40161f887e310ad33b657e8ac117962884652885910aa20c41f983f1178a1f845ff45ab841a09445ca8bb30b2e2d045e48bcb063e03ac67685ab200a2f045598b2701ce436449a893d12c633242da845710622f143948bc321b71dc43a150d98b2e0c7c1a0821710622f1486c85b31346258c3948eaf1785436618f833f07861adc35a86510c562bf453e8ac1063e0d0410f8c1710622ffc5e283f105561f8c1dd885721af253c526500596820c7c86b8935200a258a86bc22319da0c7c1a090d581ce434e5598b2699db0d9c1b488270c0a2c9a2d5cbc9063e16ac5e08ab3164e039c8658a47134e24e42d9864719d9432e19d885521931dc4406c7d117851bb622b85b48b5720345e44251863e08340758251152a2b6458a8b4d17d22e845df85970c9216ac5f3836b102a288c5158cb31aca267c4d08eb31bf616cc2d890cf01d2038422186ed0d4620c45f187311122221c47c90d31c053f7e22b8bf49f17088c7f946ed888618cc37885250a8e380c6f688870e6214022d5cba10c92165c5a68b1515b22a5418f85ab17aa2acc599836901ce32ec6fd8fdf042e268c4d489ad0d36258c7658d9d11ca24fc19f83bf1f1618045c7804d1ba2079c376874510421dc4268843917ba1d3c18788049f172ccc5a688230efa2e3c0268aaf1f1605127efc6490b2e0c7c65d8dfb0432087c4d18cb312ba258c4ea86350c661bc40b981790896148c60545ab863e088c85e8ab31665094610680eb04a216ac1b58fdf0d42) (ReplayFast.packedGroup 6 0x27ac1f883f307de0c7c1e28c8b08ba43f456e8aa117fe40745948223068603848b5501d86761df43b88b1f165616043e8901ca1fb28cc6528a3d1d66117451d8ecb1472255c49c89a713d60c7c84b822322520d0c07090fd0d4e16542ec900b007e3f028b5d1430b5e264287ecab3191e18645bf5097a12e1a9c2ca85d90de217544b1803f1fb9425e1f78c8f0676181430c90fd212e2dfc4298581203b201480e86faa2d319747558a3d1d6628cc6528a3912ae24e44d383f107e60c7c1e28c911e36439c850833f0432038407391690d4e16542ec900b007e44328b4d1651566459e55c8af52219459656e8aa12219457e1f883f307de21141cf915f16822b845528b490cba3aac51c8a33147a353c6528eb3102a30341b38b190a9a1a9c8b1d0ab1679457e1f883f30c4e457c5608a7d15fa2f1c1b5881506d60c7c1e28a231442342c6b289491d56433c78d90e7067e14d410c80e10b5a380c457888d12c6239c491872f02fa458615883b8a2bf0fc41f983ef108a0e7c32e8eab146628f46528eb322b60d9c1b5836915a22c34597915d0a9b1bd442a86f103ce15342198437116e0b7447983ed031a07b28aec3ef0d4e42ac5d6515b8cba3aac51e8eb31466329451c8d4f1272269c1f883f3063e0f1478d90e72142324419f821901c220545688b0d221b04fc22ec6ab221904fe45b845d17fd03ae075813f10662d8a8accc3b0de1455e3e88b5ca2ab1f2c5af515388ca133a8a8c7211899453e30190b6a29b22dc5ff90d1229a4524732514d81ca036c22ece0308ba2222445d14312c61cfc192888aa2871c9c3928888a27b1a9c87b413f81d604fc7c5c83317913b367168a878a6216d213fc7cb178904fe075813f227a2d2c5f4827f16623e2c5f280e706d22a445888ad5063e3b3419f8935127a25d46528cc92286088c10c821f17a62a1c35686ab22962ffc1f883b305de215a8a5d0d11bf645262cc859b1111450e073831f06d2189c7c58be51d9a0cfc49e8d5d126a32944ba893b1a4a2c4456a9143076a0ecc6c7885910ae07241778baf0d361aac5ff83a1229237440a18b8d021618042f55149839207ac375817d0b3642f28a3c0c30231450e1f7838306d20cec4139143171a01346e8901d051145161878436a28718043bb8baf17b6446e3538e9ca1e324f46ae8cc91276367461680e7009a119489490879ba21bbc2694ecd81ce0efc843822317a63b341c1833b0efa1dc45c68bdb0b021f4442b8a471492237c7658dd121e22012766c3ef07060cec21884330efa1dc418781e7171a2f6c6e885810fa23b34470508786d2039c18f8341127a357449a8ca5127634941df90871b1e2ebc1b48383104e18045c6804d1ba20a24878c1e7061e10e2843c3ef070610c4219830f03ce0a047aa81429f17039c1b48a9116222b5418f8627181a288c6b290e721420d0410c911f22360fcc1f891190fc24082676c213057509fe5a5827f06ce0dac5f290f102622c4456a831f15663e2c413833b175e18643538595171a421c5e98223068603a40708ced136229142ea85d90926363c7e0c3f31f8133b65488b1115aa27a465989a122521c9c392865b19d943c65a5827f06d62f941b3833515222c4456a8ab3104e0cec5d786190d4e16545c6908717a611942da89a319ca32942ea85d91b1e124c0e583f121e1450634d88bf8c0a42da13fc627169609fc5f288bf04462f4c5598baf0d4e42262ca9088917f450445f8f1aa283189c5a5827f17ca3e2e49e8cc9126a3294672813116222b5418f8ab3175e1a9c2ca8d8f0baa1764543885512c60fcc1f8844917a6155c3a7910e917f189c5a5827f17ca0efc5488b1115aa2acc5d786a70b2a22fc42c8a451f1642245e948bf95662ebc2ca86a707362a445888ad507de10c4219830f191e0cec0aa908706c62f4c1228f8b12320a0213fc815144635940988a9116222b5489f8f1b15222c4440a8a231aca428456a8131227e44cc1f883f3144232945158eb321ce3f0c3558bff21a222dc70188a522320e041f78a291a4a32cc18f83bf117e26842188209061e09fc2d8846100a144fe40a8a231aca42848738a2b1d6628846528219223e446c1f983f110a63f0a45fc595175e201c40a8a231aca42848738a2b1d662884652813115222c4456a831f22660fbc1f983f107463f0c3558381024a44641b18245117d44f641980eaa277186487f51398b2a2ec2138c9a112f627cc26882710eb10cde5a1836d16321a6c3538b3d024a17c42f5848b0c062ce42328811144628a44f48cb31b3a132437485b10b72201c19b8c4ca26f44d413285f10da243ca88ac31f182e22241e091149b77180c6dd513584ca12d4879510f912e3a9c4bb88d5022a038424f84650b693f0e88781ed1f8544ce18f8815144635941a080e72142439c6488a2b1d6628846528a291a4a215c42c86ad0d56449c45b8bff11e6380c86890bb83da42ea898c8a900a144be01e8041050944b605480ad051144ae16483b8a25311942d888071899449e17482f305014496177890ea24726842da84431205446640a8a231966446288fc8151442329442c86ab0d5a215c5118d6521ce25246598219005e0c7c88f89491966087c10c8223005e0c7c32d90d1218622cc5ff89a10fc61f9c177890308860ecc19c85b4a23f445c88f85990b62)))) (q (q (ReplayFast.packedGroup 6 0xcfc06b8c1714620fc41f98815173a2b445e88bff0d5617142e4845708fe2e2c2ba919301b201348c1848d0995464e5ce80ed165e030405d85f90bb22eb28c8c31f078a2c34578891f1602463e05480af102a288c5148d651b3a0cfc06b85c908ae11fc8c3c4d315d934e618f8d39230e00b401580051922463649e8d5d0289461e69c8a4712963aac33083c51f420fc41f98627063e461c01f8009007a2b4440a8a23145635946ae90a122e6051c45983b90dd624ac42a87930561461e313917b127e28b45238eab0cc23e841f883f3102a461c8c5c855231322b48af518787e20fcc3558bff182e1ed48af517b948e252c75586611f420fc41f9831f078a3c6c85091730432305c45983b917fe24ac35582b1115a215269cceab0cc23e8469c917b165e2a8452e917987e20fcc8bc4d39863e1a9c7a291871a722a327a2c043007e3d1456851879d5619841e28fa10c4e45fa8c2c47f0b85460e78d90a123030864605517f8d4e252c1f883f3063e23ec3548c1721420b2449a83b919ca05f48bec5a1018617628bdceab0cc23e841f883f322ee2eb453a8ab922f320545118d652142305c5ff86ab0d5145de1f790aca2eb11e42e15173863e428419f8895017a23b40be515f907a2f7a2d3c00d0022169a354ca4713ae23d43548bfea1ab318c86748fb948e275c47688e7116223cc35586a999be07b437c43378c4e0c7c07583c5066e2f2c54a8ad9162a2d3432e8eab147228cc51e89a712ae25d47598fbd06d60da45f38b3315662ec42ca8e391c5a308c4c8844301d20fe41da83b304162234475817d0d5206f437a43f987f2073c0e086f487f338b40748e390886308c2ca831f07f20bb41dc817d11d6239c46a888d11e6045439381ed0bb63f7437d43f987f2256447d809103da3cf27dec65d1d5628e46a78939134e2c5456c8a95063e0f1440a8f1b21ce428419f8a3117ce085c10c80e101ce2f545998ab31762165471c899108ae110c3a388870efa380c39bc461171d0cde18f80eb078a1cdc19b8a7d15fa2d047de915f011643541b48b2715662e942ca86bb22ea216286ac31f078a435442c8a47148a24e44ab8d0b12920cfc75583b501ce16b40e28b270bb22acc5d250d5863e0f140e486bb076a2e944a5893921aa0cfa8afcfbd1682189c18f83c522e6457c1b48b2715662e942ca87d910ae291c522899112920ecc3cb8904a2bf2bf453e831f078a1f648af8856a2e73ef45a08afd14fa2b04313831f078a459c1b48b2715662e942ca917322eb291c52289911a16252475583b30cca199c3cb820b059222cc49582b0a2e72b0453e8afd078a215c63e88b1012222dc476892b22e23aac33286671c061f0c5e090c9067545c618f8a39146624e44c88975076a0ecc105879d056201a410f817d22df03841a15167863e0f148008c7d22bf291c52289391a16252487390a11d560ed4332916d11ce380a800c31f078a22c445b88ed20023aac33286671c06263e85082c9131e24d2800c31f147228cc49c897522da0ed27decb41063e0f145e3836b1f7a288c5108949194a0ecc42b8793120b20f45e24337863e0f1432e8eab146625d465283b50766215c42c82ef066e19747558a33194a216435586ad10ae0f1418f897507660bbc1da8a3d1d6628e449c89a70c4e322c611890515c22a944588bff11da05f407483430b6608048a44905934e308c42c86ab0d5a1a6c42b82ef1b1e24e4313831f120a0da48008add1542457a8b2c0e9068540066118627200222fc57a915f91622ffc476915ea0032acc55c4905934e308c42c86ad0d36215c1778d8f12720c7c78d90e721420cfc10c80e722ca22fc8b343378d561ab432e8eab1472353c49c89a70c4e0c7c1e2900115c22a945a488b717fe205448283a1184605f419b806901d21cd41a18201044d40063139000a2db0c7c873833f01c205f2800c65d1d5628e449c89a7063e0f14645900106d62b445868bff0742308c8afc17d01d240761a185b304324522611c59b1845400632e8eab1472269c6458a3d1d6628cc6528d4f12720c7c1e288151e36439c850833f15a22c3410c80e122191cde07583f307e2457c80e8b410e6e0da4800516998622582800cb27212e45aa39bc383168216a418f83c522d22c9c073833f126a24f449f8cc9147e3aac3328667200217342ca89630b6a115c39b8bc10e86209c3be861ca0030f1418f833f127a35745d2900122d71edc5e0500187062bf453e8e93170637440f787bf200145a65a08afd14fa2b0484b8bc1146224d449f8ce5194a28fc75586650cce1f0c70188b715662e942ca8d478d72351a89dc5570ba9425e57e8a7d158244ec559833b17062e9486487710b2a2f0c24b90970cca199c5f588b70f7e380a5f5c6b917d636da84bc595063e3aac51c89a712ae39dc4c88e2d0b6217543ad844301c21ae472b501d87e20fcc31383c50cba3aac51c8a3b146628f44d388df1272255c7658975194a3acc80e909721fb0e0c5528a6115c2203c18f845d116e2ffc7538941074223541ba80e71bf60d0c2dc8e2d0b36452459e8119040208741dc8b4302fa3a4c0f58b390df6131c0a0509787062a945308ae107e20fcc18f8f1b21ce0cfc07080e71632329484b821d044a443280ed16906d20d9c32e8eab147a3acc5198ca514763b2c51c8939134e) (ReplayFast.packedGroup 6 0x22b65788a710c4e2e741b588150ea30c7c1e28a231442342c6b28949194a3aac7d083b510b219843569172827b0cdc31380eb07e60fc43a88b3b115a2d241c18827205617dc3068b19167a2ce435388c9027a198c7d081eb231728f475986f4827b2a94570813d17fe1a9c53091bd147a3acc8c58e5f8cc2397a09ec6a7092615d43eb8855148e25f44ab84d1027a1772464c6a7154a2b8418f83c5119222c40488bff11da242c49591bf1f3624e478151bf863e0f148de8a39146624e44ba8f1b067e03640be83b904020b1c11387ad056146f65308ae11d5619848c5c7bf182d232635384930aea1f5c42a8a47127225f44ab833f09a204d42ee48ad8c4e23241b3836d07e20fcc1f788e916762c647aa8aa514c22b8418f83c51d563e8433088ad10aa291c525893912ae3acc8558b3d1e7a232c60b82d123753cf646988f517fe07b479e48ad954a298457088ad1f4f20f45a346a991a61aa45ff89570aae031e2ee85d5018e04527aac69b0d4e42e459e48c9954a298457083f107e60f144648815144628845158d0b1aca25246528d5d1d563e8478d866105a23e9c60b918b10a923265528a6115c20f1440a8a23144228ac6858d65194a3acc7558fa11e36198416891928ea30cdc07587511eaa23241b48367237345fc1f883f307de0c7c1e28845073e323c308860d235e2b7452e8b1f0d4e46e451c8a33147a24e44ab8ca51d6615343308663232646d410f88cb23770d0c8d680eca3731a9c52e8add07e20fcc7558fa10cc21efc60b91b91aee46d28dccc1723171f5c5ff48c98ea20da41b38b2115662e443538af114e245fc1f883f307de0c7c1e28845073e462c51c8a33147a24e44ab8ca51d6621542a686610cc6464c10f8343235a03b446488d1116e04542ab85dca35b02ec2d085d8a327305c8d68bfea3171a9c5788a7122fe0fc41f98eab1f4219843df8c1711a623d43548bff03da255c8c58a4b1d663cf637c8f3d0a92168408a85dca3172bc45388855115a468a8c4c0d70b893d56075839f066e1d441b58b9d06d22cbc69c8b0d15a20d9c1f883f307de0c7c1e288451eaa24e44be8957231228cc51e8ca51d66153432386610cc6462a8c4c36b06d22e747aa895712fa24e45978d3907e20fcc1f7831f078a3aac7d086470cc2462c4e98ca5231221528c5c36906d62cbc5868ad1151a2e748c5860f171646d44658c17232646de10f8342a36b23d45ff81ed0aea1be28c5c36b06d22cbc5868ad1151a0d9c8558bad2316088c3e18343182e225447a8bff119e07b407685a11e79462e1b58b9d161a2b445468bd1232e461406b85c317160d0c22b821f04fa305c269857517fd46265868ad1151a0fc41f991889eab2cbc69c8b0d15a22a341f883f31472291c8c54d398d361a9c85c8bac8ea31d4469c4d6f956241e4562475187de1d4405580a9015a2bc41c18827205617dc56e8af50d4e402c4eb88df1236051c7aa82868ea30fbc313875111be246c6b7919d007e00f402081470706079c21b830f050d46761e2831f12720cfc7cd8f1b0432428464883f107e646d45198a3d12ea3294759919910aa46dc8b98e030772248c8ce88b6a36f0fc41f9866122b146661f883f3063e0f143559198a36b0f1418f89391f36428478d8c9107e20fcc755866122e6380c45b86ab236a0ee44a78a4d1a8546d649c8c911f3619847018923043246ce3d382b0a3570e0c7494d6f92720f1418f833f0c4e35bc51e8eb322fe46ac33181970dea1a6c35391a12363323c8d7c5f70c222c8a8d5cd6f147a3acc5198ca51272428418f8c9107e20fcc8d591ad8d56117466f866120061be28d5c939063e428464888b117fe23e460b81ed0cc246a661d86fa9adf0f1449c8f1b04320c7c19f90a119220fc41f98eab1f4219848b98e03182e225449188f5119e07b40768007018222dc4c886ab11f60ee44a6894f1d6629346b748fb8f2e0ac23a8c627129628e45238eab0c8e465449d8935127a34946728d5d11f61d44021803f007a2ad40a2814701ae1bac79185dd15711d468d38eab0cc20f147d086271f4e1d428d3c02d005600140a2475190aa189c3eb8750a34720f45cd475187e20fcc4588bff11da1d427d3c3f107e60c7c35586a70dd622c45ff8ce911da235c60b82c9077205f48a38fa691f723ec8bfcab520562a8247dc627232a24ec692893514723aac33083c51f42291c4a583f107e623ec8d186a910aa45fc3a8902b14b91d467558661078a3e841f883f3063e305c456821f05921f0c16783b902fa032c006800f12c61ccc3a88280a2ff189c5388b2122fe46965598b90a3470fc41f986ab0d4e2ffc8d18c170f6a20f488351a394ba2acc53a51a1964222fc5c8519594723aac3308647078a3e84523894b07e20fcc18f8c911e36428419f917b22e6086470180d7156a0ee44918f2305622ae43c98e209a7334e451c8d4f232a205458651959a7228e449c8a3d1d6628cc65289751a9e255c4be9194a33f04940b2519d8fc20ac28cac3c5063e0cfc40a91950cc63e6c0cb8b2f0dea466e1c0915ca32b20541e28f1b04320c7c19f90a11922189c8cd86470cc246528cdcad107e20fcc18f83c508ba46665ff8c170f66439269cceab1f42191c33091911a7224e44be89571a9e46528cbc5c5173946568c8831f1922428444a88cf078a)) (q (ReplayFast.packedGroup 6 0x2ec4308860d08ae2ccc5c780d9009a460c2cf848f239e4284459892b1e36086418f83b5076645cc04581c911f6361a0decc63037a47866ff8eaa837b0f1418f833f01ae42845d0891f17aa43b458a8a950c8e198475e85c9115e252c23f88cd076a20545c79173017a28ac0e281bd01da35748efc04d028d476619b813d17422d345e58627063e03ac1e2879d17ce476451c8a33127225f44ba8f1b067e28c45ea902b166643348df831f12720cfc59980d9169a3c6c10c90a112fa2c5456c8a95239222cc8c183b912560bb4158872f1322167c2238bb1208a1df455750cd81ae085c5d090cd1b9a18345c7804d0af6413c8eec45709a5413e2688497209e2f72866c5c708ae11fc5c7804d219947665d08b4d0f3a2f9c31383c51d563e8433088c7127624f46168d251b3a35748ec87b523b720f45f151d997422c5456c8a95182e40ac59990871b9a18345c7804d23a2475417891d785ce0a1a8eacbff23a715d424984d0a3a3072c0e08146a10f191c2e285c323a2035c22b8b8f009a421a8e8c5c308ae46148098bd51c8a2f72463c647162a2b6454a831f1e36428419f82191166035c4958f230b8a17245d886110c1a115c5998b8f01b201348c1859f091e231c8e483b9239f252c4be895709961ba42ea51c9838e45ca463c2ed056223ec3cc88c713251e766ff8eab1f42191c3308c63078a2e8448f8bd5063e3af44a58b1515b22a5478d90a1067e086445788b301ae233449585c908ae11fc40a8b8f144628a46ce80c101da460c02684cf0892111c4d040c1817a03041dc89a105da23ea09ec3370c4e03ac09e8b41172a1e748e48c3995fa29f4560831f078a263c51c8a33127225d4652833f076a215c42c8c7d032202f43ec81c91871263e18f83c51d5614d44c79125032a067c1da91cd867e24e44a551cb832a0ed23cecb950f3a47261b58369178e40ac593479d87e20fcc5ca8afd14fa2b0418f879d178e0e0c19d8827205617dc3068b27174a2e0c02691c5147228cc49c897d194a42845188f9b1782432c3b886b917862ffc24b8c17238f15f426851c5863e3aac8e1c535081244940cd819f1f36019c0a451258cd222544e34409843e4284167840905111e766ff83c515fa29f418f8eab0f3a3c860cf88ad98c60cfa3cec5350cd2272486a806e827b0cdc313831f01d60f1409e879d16762b8453088ad06ce3c8442c8a47148a292c4ab8d4f1a1625247598eab1f420ed41d986610592225447688111692209c2fb860d167a2ce48be817d037a31ea4dec01d13793c861b386a7167a3c846808b489e430db47aa8b18915b2984570831f078a43b44568859148e291449c8d0b12923c6c19f8eab076a0ecc1638201017a198445788b3112a242449588ed044e05f43d6808b056122b68768aa515c20c7c1e286ad0d5622b451c8a33127225d4652833f076a0ecc42b80bd04a122b63538b3d0d561ab434d90ed154a2984570831f078a3aac32386610dd222b440a8b490bee3c8c82285c30bd2035c22b848b09ae0cfc59c893b1b3a1322456c31f144628846b28949194a3c6c1d9885705a244923cec31f078a22b43ce836706d60da447f8859148e2914525893912ae252475983b50766342c313831f078a3aac7d0866105923c848bf8c8f236318448d7900b14ba470a790c627151a2b445868b2f115e225446688ed1e4247045d64f21961e42e485586d50da20ffc7904d39803a279247fc6a72362232669c8b2e8f3b22b4313831f078a43b446491a5147228cc49c8975194a324478d90a1067e28c41da83b31b1e215c42c8219017a0bbc356817d11d623b44668c5301da0ac43ed879d132223fc00591bd15ea2c04582877120894696876831f078a3aac330898f000e21645238a45149624e44a48eb319223c6c1da83b30432402c8c8c8b323213c964a483b4800f3aac37586a70d36191c18f83c5238a001c0548af521723c8c6218add01ae042c7928146800f3aac37586a70d5a1a6c1e2898f0cc243b418f91a5112a001c01f803d157223b485c817d15420ed40a388df129543b618f83c521d946468b9892b238d2326313831f078a232451c8a3311be24e44ba8ca519223c6c850833f076a0ecc6c7885710b2086405e82ef0d5a05f447588ed119a235462980ed02320ac43ce899111fe002c8de80ab0152051a464c627063e0f1475586470cc2263c8c888c910b2291c52289391292324478d83b50766380c10c91731246471e04591b291933aac1e2869b0d4e1bac46491c599d229d485c8a5c91931d448d2881515a122b6313831f078a29c45788ab5115a23241b48b2115662e443538d8f148e291449c89571a1625247558fa1076a19843df91c39c06225445788e7119e47068be80ed02fa0d0c0e282190bba1764223888ca1db3e8451c8a33127225d487648c9956a2bc45388627063e0f1446491bf237a21645238a4511be24e4685894914623aac1da8383172e19848b98825038a06f40a3877d009a2df28dfcfa117fa3e6a8dec6ab0d5a0c7c1e291a5147228cc49c8975194a0cfc1da83b310ae036412851a58d561ab418f83c51d5619844c78c1717fe1f6442b8a47148a24e44a491730769263e18f898e91932bc4538831f078a23243538d8f148e291449c89571a16428419f8eab1f4246b43309025a04a03b2464d1a51641) (q (ReplayFast.packedGroup 6 0x42ee1c183f107e60fbc32e8ae51552299442483bf078e0f2421981e70f7a305c5ff86ab0dea274c652909790aa1f8409e498b96b219745728aa914ca20545118a211456342c6528eb3109211741e383c91316215c42c86ad210f318c5ff8fbd8f7a305a7c9cc2d18c71f8c09e4c2d88ba22dc8c988f32175262e5728aa914ca0fcc47fc3f1066f2ffc60b87b3027b20f45af413b81d604f409d83368f3713d43194337969a0cdc5d08c2d169a0cdc5d08ad31d5628f47598a391a9e25f449c8bcb14622f5440a8be70f360cec3be8e59171d1e6e34d8fbf156617dc82285e90efa122c557433795a63aac51e8eb31466257451c89a7177e2b6454a8bcb063e3ef42cb836b06d226445f38b3318c618cc31a817302f205dc0e2c44b0dea1bc40f6854711e6262c3988886827704f41cf80eb108a07141b3833716822b845528b3f0c9a1a848ad8eab07de0fcc1f88a39146628f44d38957194a3acc3cd8b3b11fe2d248158b19104e17dc37a8b3d02763f1a47fcb41167e1a845528ae106ce0db42a6479b8d420d9c2cb8dfb0a990cde0e2813d01d60dac1b4833711fe2ecc5e38b272056318c5ca88590ca61e6a4a3cd0b1d5523fe8ad8bbb164a23fc6318523210d1e6e4a38eaa866f07141b4836b027a0c7c07583f307e20cdc5608a7d15fa2ecc5e38b272056318c5ca86530b2e3aac51c8a331322257465286330c6a21542a9817917fe450c8658bc0866f07141b4836b06ce04f407583370f3616a48dc48ffa0562c923cdc1c506ce0dac1b480eb027a0cdc47f83f107e60fbc1cf88451e622b445868eab146628f46528eb30a990cde1f883f307de0e7c42283370a463aac51c8a33147a25746528eb31f261a8442a879b15e22ad42a6479b8d42269c1f9831f0b2e264431986350aa61e6c2258173131716c437a86f10a56262a7c9cabd15f22c942a68c6395663efa291c65d1f250cde1f883f3063e2e745dd8f3115a22c342cb86a11d5628e45198a3d132225746528eb30c6618d442a85530f36112c0b988971162263447c850103da148c37b41c5827a0c7c07583c5066e2d045708a61154a2cfc32686a122b63aac1f983f1147228cc51e893912ae353c4ae8ca51d663c6c19f8855102a2d241c181c5167640ac4138b190bee1bd459e81331f8d07162cb80e1132218cc10181c4866f04f418f80eb078a0cdc5d98c63212e24d449f8975194a28fc1da88590c563aaa84bcc63212e434c5ca831f078a3c6c850833f1462085c10c80d7178243b45198ca510ae216486490451f7d43b65d98afd14fa2b0418f83c51d5614d43238659115e3c8c7df8ba510b216745238a45132225241da874502f21dc4446872b1785434e5d9831f078a194c7558a39146624e4652833f10b2039c8698fbea12f2ecc5e38dff078a0c7c75588151daf288c5108949194a0ed4315885898c72ecc1f983f118c60e0c84b8b950676209c2fb860d1f7e2e945c1859d22d61dc48658bc3148e125c76b5097863e0f143298eab147224e419f8a3101ce2f0484b8b2698c72f1c6318bc71bfe42845e38bb307e20fcc57e8a7d15823aac29a8659182e2ffc729c6b50fae42323a8c94901810cde09e80eb1ca6456c53c8af90ea220545dd915b15f22af453c90ed066e45ec59291bd10b2291468591a4a2f7456c8bd8a33194a363c5598ba2a2f7456c8d24e53866e0fcc1f8917b101e45fc49d893f1b3a28fc7558fa10a6a193453c8abd15f240ac1c18b25104e17dc7298ba3009a102460b91d4a2ff0cdc8bd83f107e60c7c1e28c911e36428419f8219233a19343508eab147228cc51e895712ba3294759917f237e0364350900b0dea479c09980430bba47967fd8ab8a2ff3aac51e8eb3146632942d4917f1faf402c22e86f5116e065c7eb519d8b522af457c919520564674592517b87e20fcc1f7831f078a21141cf917b0c9a3aac51c8a33147a24e46a7895d194a3acc6488f1b21420cfc10c881515a22c348f291bf01b2479e350845d0de22ffc60b88890a46168c31951e5961a2b443508b2f23c70e042a651d996522e9c5c290e1179945ee5dd8dff15f22af453c8c631d7a45ea19bc31f078a0cdc8ad8a79157a2be45c9865d1d5628cc4ba8ca50766215c42c8c7d05de1ab4800515b8c9a1a84843ceab128e216219bc337210e2e4c32686a11d5628e45198939194a28c442a8b9706761dc4866c7d11731421e18f83c50cba3aac51c8a33147a24e44ae8ca51d66324478d90e721420cfc10c80e1210e1a842cb88550c6626442a9879b08964334871c501131a01bc54c8012a19b148c378508781c219747558a3d1d6628cc6528a39134e0fc41f98abd15f2443219bd15b17262e7432691e0838b154c2258c00827b0cdc09e8b4d17420714616c36b06d2478c5f341c5866e04f45d08b4d162a2a545e58627063e03ac1e291d921da06f45f390cd127624d449e893f185a36744ba8d5d147e0ed41d98eab0592198444a88ed018640ac59990870c1a2e3c0268147028a07a487140c3838a030c0be50cd974206f45f390ed162a2b6454a831f078a3c6c850833f146208645ea91cf147228cc4be8975076a0ecc05e91e5219a22cc8b991831256022c158872f13220e0c2cf8dcd104d47965d091e3a0562cca8e7c3c5063e0cfc06b90ed162a2b6454a8eab0c8e198479185c50b92) (ReplayFast.packedGroup 6 0x2cbc52e8aa1029d0ebe4eb81a38d4e189c0d18bad14ea2ae40a741a38d561ab434d8627024a17ac2f8860309160eb45688b8b0fb2160445b81a2875b0dac8238a23145235946ce8c93029e0cde01e901f1561053e1b5913f22650196174814f00c90ba66a7904723362cba0a7c6a702762cbc8bb8bac82770dac40a8c3521cd01964eb86a702760194036814f175a2ae41b59178829f1a6c13b8ad1165e04942f583810c06053a13bc36b21a9053e4eb83f10d561ab445b88f303da1bec0a7836b0b022e2a0a7c06d00ca45e48ae413b87e21a9c35586ad029e29d455c813a829f053c018802d151a16e41b58cb91925053e1f886ab0d5a053c1c08aa10275068e47990a8829f0fbc0a790ab1541053e1f886ab0d5a04ee45b88f301df07b48d440eb81d604ec5b28b5903462d4c0778b570c9a053c13b8a4b1d660eba13bcb5916ae1a8413b414f966a2d846c48b6116b22d5c350864d108a0e7c42c83f307e2053c51c8a3d1a9e3acc720885907de2b945548b5923c62c6a0a7cb5916ae1a8442c83f107e62d843268ae51552299442482d30792053c1b788131af20bca0a7cb6115ca2aa453283ad16b103be09d80eb16ca068c5a98b59166a0ba419b8a471492292c52688df12fa255c7658eb3075e1984331814f01dd07461e382c9076503be5a98ae5155229948158b1b0706209c2fb860d16aa2d4402691d30f7e305c45788cd0a9a230c5ff811103d207440a0917d01dd230e2c086a98fb240fa2a6c3f307e22ffa1d7c3af0706209c3068fe6866f04ec0758b6503462d4c1748b59066e053c13bc27710a90ede66f855709a1053e323869b0d4e1bac3748b550bee310c8228f230bd2209c2e1810b01ae122c1b3814f08ae135c58d8b51028632b4264433783462d4c5728aa914ca2d6419b8b1b076e28f475983af10b221541f983f1070646744138b5b0c1a117437a86f116a22ffc0f5857b0f86305a1dbc1a316a60edc42a919d14a50ede5ac83af8d4e3fec5aa4337834640ac5a942e982760ba45238d4f066d0dce1ff917e866f20445b042e982762d840758b6503462d4c5728aa914ca2d6459a837306de20545118a2b1a9e342c75982e910b23c0c1f983f105e6198419b909716c90bce42c83f107e62124378845d078e14bc48742e9966a0dbc40a8a291a4a288c4a4862715ca2aa4532869b0d5a1aac3538b5505e6198433183af10ae0ba45ff83a1182e0f1c16483b3076e0c9c0be42e986de0ba21d7cae5155229941f88337875e2ffa179c6a716aa1aac356869b166a0dbc40a8a291a4a288c6858ae51552299442483c70792153442b833705d30ba43f382f316ba0a1c782804d16a1153635586ad15ca2aa453288fe86e72d844748b1b03462d4c5728aa914ca2d641b986610cc6071442c885507de0fcc1f8838121562d5435483af982e1ed409e437396c2068c5a98ae5155229945ac8849078e0f241b9885907e60fc41d6ce7f18590dce58d81c58d361a9c85c8b5483472b945328b59166a19740d18b570d42165c0e28b6106e6291c5228a4b1a16267c75988490c6a18cc169852907920e9c0378991131a112c3ca85010a8e1bc21b9cb570b2e2d64350865d15ca2aa4532885910aa0fcc1f8919d16b60dcc42482d30f7a0f241d28c170c6a2ffc4ae89d308b90dce51c8a3312ba18d43198179075a154c7e48990838b165c350865d15ca2aa453283af06e6291c5228a4b134e342c4cf8eb3109218d431983c902f205dc1d381c513210ebe2cb86a10cba0dbc40a8e65144603946859049078e21221b9c6a110b20fc41f98ae515523f4c4ea8d0b2081068e5ac8b351f262d840d18a451496342c75990bb18c643620d1cf9316c22cd44c5837316b2153451c8a3b147a28fc75981a310ae09de8ce8a508347197422e8ecb07e60fc47de8aa907e62b941f88ea711aa2ffc46f89a70cba2994353885316aa434c86583c901ca07ac2d981a3100e202c8a483af228e050413e82771185153659a8b591f262d8485d8c6310b10dce7c9898b16b22c6c5b0865d15ca29942a69087148a342c42483c707920dcc3de8c171285421e6c7885922822d522a6c65d108a0e7c1f783f307e242ec5198a3d194a3acc2a64f9393162d6459a836f210e36245ac865d15ca2aa4532885710b21ab44088a231456342c7598849078e0f247c9508791d241061f883f30cba2b945548a6510920f1c1e48d9f13ae291c616498b96b2262c5b0917b210e28e45198a3f11be32946c7885710b231f45aa869b117e2c6c5ac86ad0cba2b9455487d91d4e23548ce8b5b0f8643b4820519d86761dc48ab508796b2262c5b0917b210e21645258eb321b3197486c8a52a2ff2b9c00d801f003a2772843cb59166a262c5b0917b18c541065ac86ab0d5a2b945548a65210d318e5ac86a716aa1aac356865d10920f241e38ae5155229941c187bd182e2ffc631885714923b2c5298e9320822d428bdc65d166a21141cf83ef07e60fc485d8a39147628cc51e8a3f11be3b2c6528eb30a9a11748bd8fbd9f7a1f0c86c8b5a9f7b197437a81eb15522b9422e8fbca2f72aa41f883f315ca3a9c46a865d0d4e214c5aa90d3219643b61e480e503d6068c8a38142a1a70e0c3e18b5b1d262d442c083131009432e5548ae51f7b2ffc5328fbc8a9b0e0c5728aa916362acc5aa86a70a99)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33635080650b5209440668bbc84a31a8412888ff90662cfa128c8ff06da20545118d651c0e324c5148d9d0d4e1aac35686a10d36019413b825110ae20cc7df8abd15f21f443ec8c3b176e3a9c78289291702270e02684d12166134a128c27706da20545118d651c0e324c35386ab0d5a1a842d4825110662af42a68c170f523fd2128c36d102a28ac6ae80ab00c202a41288149028e19bc06c89c311a2046219bc043066d23fe47f80649f270c7c7cc48ff8d421a6c47f8fbf185742e459248ff8d4e1a6c4198b3121722eba128c0af015623fc570406580ca2f245e3825121310ba6887800d0e6509465ca8b4115fa29f4560831f10662ecc35a86b7027609dc8238251144619443158949182e15345ff911d10ad0a963b98d7e84a3165c5a0836b15fa29f4560831f208e445c51189a121be3ffa0d1c31f067e0ed41d980e103920942044c3f107e632cc2a68fc1027e3a9c4588c17002224a44e686bd0b2a176c4d085b10e5a118424f4065863e01940a7885910aa0fcc1f8808915c22a9459f8b491676165c3248e330fae15344c38df705d1022642c83f107e621540d18369011229c45788ab5173a2e4c6068277144628ac6b28eb30fae381c2a68c171876192c378408990b243041528bbb0cbe196c04441a390b221540d18a7115e22ad45ce8b9306d61f5c409854d144628ac6b28eb3219e3e4c3278c2a9f272ad45788a7118c721641f883f310aa1f5c45888f9063e43547eb83c3067d068e42c81a30c92197c32d8a79157a2be45dd836b208e353c8bc41a390b20fc41f98855063e068c5dd8ad1161a38cc3eb854d185b261c174c5971fa6275c4ea89a71322267c2d886330886149428041a3a08e30b45158eb32015053e35086ad0d5629e455e8af9167e2e4c5dd8f9304ee411c09d814f14560fc42a68eb31162434447c80ee80cb0c7c31380650346216442a83f307e20ba45708a61154a2d2459d865f0fae2ffc1d090d11f860db46068c3518c53f0e42a8ae110b20fc41f98aa50fae22c447c83ef163207b41c090ab167a165440888550fa221641f98a23144228ac4d08ce52175318e1e0831f102a3c6c8b68a23058e25241dc42e990b20fc41f988551f860da41748a7115e22ad45ce8c0d04ee288c6b287d71c0e42f45ff42e98cbe196c631808981ce0da442c83f107e6215418f8c0d04ee288c5158cb31aca3acc64983412016088c10c82e9116602246db87e12186448a7e1c85907e20fcc42a831f1f8629c45788ab5173a0dac3eb88131162288c51588f91aca3acc86790d51f330f0c7cc50d583da30ec37c4fc38cbe3f0c63150d390aa1f4442c83f3126a24f4672896321773acc2ea86f90892160462b4fc390b20fc41f983ef06d609dc8238a23145635947598c9320163f0c1d6cf45154242b455c41a3834620cc5a541a3875a42ec0d150cb8a9a42f629a8c16a1770da437580e7217602a458681491abe411a85dc6271f26230a1d6c3ad034542a649282b0a12f122c26843ad8dd21a9c34d88c3208e0eb451480a915ba2bd46ce81250bd617c4301848b210f134457643ad8d4e1aac34d862706d609dc8238a231aca324c8689087029e010c5508ab9024a17ac30183aca10f1534811c83315a93f2615883ba9f271aac35682e907e23f220a7c36b208e288c6b28c93029d0196313831f00ca3e4c42c83f307e2408c5708a61154a2d2459d836d181a039c5118a2b1aca3acc873833f0de20f0461d502390b20fc41f98369054a29c45788ab5173a303413b8a23145635947598e0722b10a961b4885907e20fcc42a831f01ce3ef48118a8d15a21f5c2a683a1210e0f0410f90a1217a24d42cd914912ea0a941dc806902f9421e5688a8d06d2039c7de81311c3a275c4d389392296412610c8340a0470da40738fbd181a0ba45158eb308b93e4e313831f0d5a1aac7c98ae114c22a945a48b3b06da30340738a23196635942dc90e7067e0d0422b83c1042e408c42b91130e922d0a811c6ab204615327c9cf930345381e18f83c31c0d3e4e1b480e71f7a3e4c42b862706d2039c7de8fc90f96457a822c92507420c7c1118219056245248a583bb134605f44b19041801e1cca7e4c0e706d21aac356831f181a0ba451180871aca447c1a04fbd815e02ac05486fb0292237c4eb4f9387e21aac35682e911853ade18f8cb31aca308c850834104324432174c0e706d20c7c6068277144628ac6598d651aba324c1a08219229a00fc01e814480cb01945a482e91c663e9a174cb19154a2b8434d86ad0d561a9c59e81250bd617c4301848b16720ba442b85810fb2204445b8a29114a367402784d085d31a9c8bb8b3c80cb0194174883d21350ba675b8b0d05d2402a75bcc2d18c738cc8af4c2d90b20fcc1b582770276411c5118a2b1aca3acc64986f50de2262e0f688f50afe305a032c065034720cc5cf406580ca215c0d180af01562c3447fc6fb05d335e4823406580ca0ba405780ab1d6d0ebe85b8b2e83471a9c34d831f075e24e44be8d4f208e2cbc5d681250bd617c4301848b1716068c1e180e921ce0d0c13e901e83470ebc6a790470d4e2eb4597869b024a17ac3018b8b0be2122c5688a8d134e308c4be86ab0d5a189c18f81a313aa25243ec858117fe13241d0846102fa305c1e083b4875f0ebc09d88c390662f921d7c627075e) (ReplayFast.packedGroup 6 0x2cc43088a9116222b541b38c3b1836201437b88f5061e09e40f38c17085e1ee41df8bd30686286406b8a9d02d115ee31385a90c8e16ac2e280d7225501b65488b1115aa189c2d488530fae1f442bd854d17b601a403689b7143e19bc72c8b8ca2570c7c1e091b6a13303ac0328ff714963acc5248ecb148a2524523893907de20cc1c1912b0d361a9c4298baf213242e4598512b96222b54850831f19220fc41f983ef0c4e16a4895857b2282451c1e1833f1e36065c11186f722472f4c2c09122a28f428418f8c911876306c40286f711ea0c3c0f38c17085e1ea41df833f1e3608648725141a1420c7c64891339f2616aa2bdcb1115aa0fc41f987d70fa2153445b8bdb11e6287c5c68ebd0af544ae5888ad521420c7c64883f107e616a47038c3b0b561bc2891ca191719444e30691849fef444c7fb869b0d4e21f45989115917e2eba889c3ef1fee1a6c3538853213143762fb8c430bd241660959058a13304c443e8383175e17dc62185e9105204ac24590590cf619fc08185c7089e135c2428b8d0ee201342c084d106ba2f6c4bc8245189e1d6a82cc5f71e46170c7e18103089e191403c883d0a3b159428e4ff790fa4372032c0651f3303ac42288829c8b19748f0414f9a1a3aaa032c065148e353c0a790591681279632f80e91c59053e4f280651b122e745f28a45133e0c7c84c814f1776165c3248ff7134134de8888a018b7216d432d90c293cb27945008f98981316048164a0180ca291c6a7912b13ca1a8488988fe93cb01945248ecb148e24e418f909922462d245f28a8f161e2eec4f28b2f1c8a2f6450087d1058a0f0410f83130d1a0d0c40280d70b021eec5c58bd10c1e34da500cb2f161a2b445468a45133e291c73b87d1222a41f44d08f6d18121c8432588b30f8b28043e25115900e16743aa8bad1fd3122c6e04c0994963acc522899f148e26847b686351fd21cb4395817902ee302437b4e4593ca2cbc0758e45175a4384869ca9d20bb17e41c081252156106c0b34e459c8a2eea7b6c64f21a513e660b8e0317fe221c3eb84f911f93916522831f0b3a26845978b0d15a22c3c5478a8d14963acc4a48a4712ae17642ea84491eda39145c5858115f63af424986f9037e07b447988f511a222dc08a83f1001a4452722c60f1c893db65258eb3148a267c32390d30c8e1a34162898a9c8b461470ecbd110621e945ef498b8dea1bc40df898a93cb2eec5a489e517b20c7c523893906d2381c85087d120ba04c45868a8d14963acc522899f1cee27ac89f8b8b0bea39143238e1d0de2092c7b68fe8a0bb2c345688a8d14923b2c5238957148a2eb42ce85d91342043c088872d0e5644cc44383111c0615fc40249e59692291c49c836921422c3c09880571c0e2eec5868a8d0b520c7c3a6905d13ca2e2c89fc3690b52292c7598a4712fa24e4026858115f640b437888af08ae191c4b485c91f46035c77c49e598b212b478285f503c204ac37085610ade2a8c71489e4a0bb291c49c83692142381c5868ad1151a292c75989571236291418f8bad0b3a17644d085d5021e04442249133011e0c4482e8219048e0a02899c36902622c345688a8d14963acc52389391c3a30ec32586f91c0604cc8248886a257411c5a551239b120192889c0cd00c942660328a471a9e20cc5a58f8ba08e2f92722c5c3230a115c7228bd09d7b160472c819b0df116ae29a85aa819b291c1b58ebc80cb01940668bc91682426434d9113164e3e2c85c8fbea22720cc7df869b10662ecc35886b70d6a2f1c1b58afd14fa2b048898bc31026288c514900f1ffd447e0268dd1028e036408c5113978e0dac18f874d1e0a2e0c0268c0d04ee288c5148d651b3a381c4188bc52162444c88ec7cb10ad444e57e8a7d15820fc42a68ea7182e24a425091c6a21f42cc4d050d382e618d2859c3f307e23a9c49488d50a9a031c2ec848b08923f043b3849f001a12fc39987350f1909ee26890b320590336066827b11262f9285ec31f1aca267c1a180ed001e05e485dc5010c75413642c83f307e221543eb88b111f207b42ce854d130e232c719831f209a434c03683c1043e0d0c076800f02f246b428089b1133e18ea826c59d07e60fc445888f90a9a435460b89d713aa192c4ab899f0c6a17640bc8fc084f709ec44180ea875b0134267427b819a413403280cd217a09ec1d64c1b9876306a631d0ad15410eb61b58813144635948678c9314563acc42c83ef075a318a7e9c2230e423a1a1dbc04d076d3d16133876e84f70dac6068a231aca381c6498a2b1d6635745148d9d1a4a09dc42a87c710b21f5c3e8827b0db642ec01e8041066e2b241428223054a2b1213dcd65063e19f47e9803d00820cdc7a28287050a088c13d4fd3a01635947038fd284f717d42e2918501ae2f341a08c5904f6042c0a2510d821e22242cf89a121db11242ea50bd819a019485e836b21da204c5118a2b1aca3acc64990cf18c7402c63150ed954242e47a250d984c20d7285ec36b181a288c6b28e07192628ac7598a291b3a09dc42a88590fae1f4485d83371e8a3c1456450bba0163f4e1f883f31876153485e86f09f87069c06881029e8b3d1455c4c6390aa1f5c42c83f107e6318a2bdcc1703da15ec37c4c6398c622c47c988f921a903360668f999b962f92128c31f0782428449a89752255)) (q (ReplayFast.packedGroup 6 0x45344ab89390f8e0fc41f9916d0c22206c56e8b2b1162235c3b391958916031a8b6d1411052466c8b686631f4228f47598e592329466e58287710f6e2c028b6c3c5063e1534465916ca32b41b48bdc7b7170945b62d4916d044646ea8b6d16d22f320f45e7516d90521dc48aec83d17ad453642a87d710b20fc41f989d714723e843fe914ba0163afc37c51418c1a287c50b91338f6e2f3248ec62700ca01b41e2831f06d246fc48e8a47148a292c49c8d0b12923acc6288c9121423aac8d282190cc20fcc1f8900b22e6380c1dc892323652476313806500da215448e913315721edc3e883830bee2b147c88ac8a26701940368627123a21543e887d71c660da43db88590b520e0c61688df1272469c7748b0515ea2c04875c5f71f231dc4414491d90aa0e0c48e8f91008600fc84bc5dd20cf26d46ce83369f230da442c8855123a1f1c2d487b71c661f5c3e88c2d11be24e44be91a71dd202bc0548b0515da2c0484b90309dd30da4628821921420f1418f833f07e20fcc8df854d1876451c872866120ce2532616c3f107e60c7c1b491bf13ae28e48058eab116e465433087bf127a380c6ae91a6923b183450f8a1705d31edc3e88bcc80db0194075806d10fa2d2a036c06501d601b443e82e9173d10261c4850485d32a4456a831f05d22ef435085970c9224745238a45149610244c8899f1d662cc47b686330c6a39641cd817902ee2e347c88bd31c4a3a4c5d7491d8c921a845888ad518590ba65488b1115aa0ba452389a711be24e44be8e771dd21a6c3538baf21d62e342c0891d063e0da40738e07205a37441a084610dd6430c6fd50eb8c0217a424584ad17b6369c8d58bd29dd3292c7598a491d962914523895715222c4456a840916620e6c8758ee9153a2e342c08e592052201437c865f06220c4c0f38c17236a06fc87b904d175d3ba61cd831f0c3244cc8228bdb142e2f4c7748721091626842ca8bf9175d44ce30c8e7707de28745ed914122662eba8a0ce93024a2f4c1b1913f848a365a899c59513221c8450b8bd2a22b122c500c5950ba910265238939134e2a445888ad5063e0da40738e070682085c1118a0122222f4a174c62705d2102448ed115166110263538baf0d561ab45488b1115aa102442b87c70fb21f2c3e88bff112e2f6c4bb857b171a1604743897b1aca252448e4e87809a3a1a2bdc7771afd102607383690d4e2ebc35586ad0d362a445888ad5063e0fc4429854d070610245c685810af51026749860117a617a4111848b095a0d045ed893b1862369a174ca9116222b5418f885910aa38cc1f783f307e20e0c3e387d70fa22ffc4588bdb11f244cc5c68409166242ac5d785951d6e275c4d38957132243dc2ea8fc108920ba2899cb1315261ddc3b38769094e12ac1328267141a4306879812706bd30b618f885910aa38cc1f983f121821f5c6168bfea09b04943028166943b186450e4e91824a181474850458c321ddc7e9c38910513ade2c086f91d7a07b2743d02d09a21164250491d81ce0da418f90e7214241141a0457b923a1604073836913ae2824402831321a21bec0f58eb7182e25ec2bd44098b0201341b488550fae1534204891d927225f48a3857b88c240b2204c9d71cb2102486842738c02301a036c06d1fa62ef4350806501d615ec5988611073641345238a4b12ae3acc1398a9d171a160448e905d175d24762ce85d90df2042c48e4273a09a29247658a471cee27ac522806500da3f4c5de857b16620e6c30886a1063e44cc50f8bdb14322f4c11187210fa209cc7435133977a0fbc8558a1f14322ebc5ed913317a54136032806d1fa62ef42bd8b3107361a845488b1115aa16a442c885507de1f448558bdb175e287c2ce8b8d209a3db475e909992ba274a2bdc6a115222c4418f83690af6291c5228a4b12723acc70390a1213244fc5c65099863e18344be8939070642622bdc3690d422a445888ad50b52216442a838307e60fc43e387d70fa2225c2a68bdb12da287c5c6804d0b0245048a3893b1a4a3674268857b1f45451e1b48e072142305a8a0c04d15f6275c4be902d09a2118c245903117a544ce2ce872113213f4e075887d00c935ee37c8afb0cdf07a448745ab8abe163a2bdc48b044635ea036c06500da20cc7fb8a47148a292452589eb127225f473b8ecb1d6615ec598839b12922a4458886270b520c7c88a8fd321d645043378273171a39642d583c3239509ce5488ad50b5212fc50f8a1917b62f4c3908ee90f72365c4d0873f087a09cc1248469100a25942bc896f110e168424e4fd3a22a18445488b110c4e16a418f90a11fa62e348998e588af7189c18f83691c0e42845488b110b520e0c84c85f70c1a2ebc2bd8b8ca1330da441490990c8e3f4c5c6804d0b023964268869b0d4e122c2f48bae9fa7287c50c8bdb1fa62f4a84cc3690b8a170c06b84570682088c5e9877d18122e327fbd0eb10ad15ee35385ab1cb101b603280eb07de0fcc1f88ff7148e292452589eb12723b2c759909906ce0da44198b3100da15ec88ac69b0d4e44522bdc66f06d22cc43088367063e15ec1e1834301ae067c0cb85c70dee115c2c08b8d143e28645ed9123992a2f4a337c36704f2088c89188048af70d9c8a08369166218445488b11063e15ec3375141862620142c087bb171a28645e9466f86d2) (q (ReplayFast.packedGroup 6 0x214c59f88b7167a24bc2fb85e9188620a40cb812b0c8e19ec33f8eab00fa040c51d82c50b8e3b2c18a84d7100a160459c4f3d8706063c7558a33147a329475988551cb21f4459c8a1f1689063e3268069967e1e9c7d3400780da0194003806922b60f140c78fd70d361ab435586a7203e19747558a33194a215c7de8f3d05df0c7c519897507660bbc1da8a391272314c04888b117fe24ac47691710b3645240be821922c9407e0c78fd70d4e1a6c8d04fd790b229146858eab0cba148c6f8c7a7234528763a287490efa120a0c7d15b078a0c7c0c78859143a19740778c1b97fa3aaa50ec369143a0c7c8df915b14e22ad48de418f86d2287418f91bf078a291c52289391a1625246298c5121423aac1da83b3043219848c840ef86d237c2034c0690d361a9c0c78c1b23423cf40778fbd954222fc55c4f3d95ba22fc57a40ef863e0f147558a391272269c355854d1e7a1efc18f8eab078a0fcc07486ab07e222c447c8a391272314c51e8eb301dd3cf6629901c983719748d0418f878a0c7c1b48a1d031e2ad432e80e71d5629ae5fe833e943b2bc432e80e71f79063e18f8369237e1a841e2818f1d5628e4519893912ea314c628833f214229aa0c7c31f06d246fc35586610cba29c463140699e7a0e0c80f8a33194a215451e8eb3143a407c51e8eb321da28cc65288551472255c49c83f107e6063c034912b1fae0fbc32e8b210fae153446590ab01da46b45c8418fa03e28f475990ed1466329442a831f078a28e449c8c5312ea435442a831f18a60fc41f98e330fae1534458892511f2306c0c787fd0ded435633190d4943b2ad4550865d0fa239645648a1d156143b6578865d21d9435633090598fae412a80fc3f107e63aac7d086610cba29c45788ab50f7e412c44a87d711f221545258eb321a93cf61f883f3078a0c7c1b491bf1e7a28e45198a3d127225d44ae8ca51d66314c628833f2142215410c80e701b22bc455a8e330fae153482590e50cae479a79ec31f06d246fc1f883c51d56198432e864d14e22bc455a87a70f7e412c45987d7125621545238a4512722524780cc51239246ca615c7e5092a3c046db400b8b3e1752003c06500da002c34d86a1000e3efc61586a115f22af453c86ab063e0da48df91bd1e7a153451c89391d6f1ef48a34007800e1a9c34d87a71d6e310c092883d16593ade41e8baa9adf1edc5944c53805a00bc1a14a6f8f7a412a003c6ad0d420f1418f8369237e29bc0038a39146624e44ba833f18a242841da83b301b208640be88ed18a6329442b87d90f960ac2537c3690f6e0c7c8df83c514de3aac51c8a3b146624e44be8ecb12ea324419f8c512142086475b8043007a407c6b74eb790a60fc435686a118764664674c0ad100929be18f8369237e04c435386ab0d360f1432386610dd633a45378c6321ba2ae2631c7bf209529be86e8af494d708648cc4197a0b2310a005c06d078a019418f80eb0016065c1c18c63148e291452589571a1625247598eab1f4229bc330864d0f7e29e457c8b251c06239c75b83b5018618443268a1910522a745c0877120ba2edc53584970bb93ade330864d15f229e460b88f5157a0fcc1f890d498c70194036800b032e21641f78eb7008600fc55e8c630c9a2ae4755859d1472255c2ef4eb790aa1f443eb885907e20fcc719806500da002c0cb8383078a3cf451c8a33147a24e44ba8eb31d6e43b42a689250dea063c75f50ed815e02ac37b4f8390b20fcc62b8fc10bbd3ade79e8a3d1d660fc41f9864d15f245044588b8111f23ada79eceab1f42198432687bf14f22be48254197878a0c7c1b491bf032e291c522893912ae342c19f8c911d56035c06c86470cc219347918abd15f229ac8c1859f21da26420cbc7b70b52216442a8e330fae065c55e8d6f0c9a247672c8e951d55065e1f883f3063e0da48df819711be24e48d390a1187624743268ee99d5630b674a86f0923b2be47744197947230b43268eaa8017019407585a900da24740cb8a47148a2924525893912fa255c73b8d0b12923b2c7598eab1f42191c33087bf0f6e0e0c79e8043149e2a64005803d15422b144578611230a25a4558846d0b02133279ec3c50f6e1efc3d38eab0cc2191c7d086270b520c7c79e91a5076a0ecc8d885c501ae0d0c017826f04f208647c187d10eb61d5c402872b015e15e42c088af125222348be849c9f07191c2e280d70686086401786270b5220a48b68805015e22bc44a88cd11da47047c1516d8fb20ac449588b3229b20f45844f3d878a1efc3d38eab0c8e19847d0831f07de0fcc1f88f3d235e466c2e28c3b01ae0cfc1a18279100a1f5c3e8919c9e7b0fc41f983c5063e3cf42e280d7067e0d0c0178279187620143eb87d122d930ee0578c3a9e7b18448058f3d14ba305a0cbc85910aa0fbc1c18197008600fc01e8aa10fa22b2450e90ab15622ae42c084d10bba33944bc4197870621641f883f307de215471987d70fa245348d7919d147228cc51e893912ea3acc0cb8add21562bd20cbc3f107e60fbc1e2854d124a46a433186f5031f01a418f8197031e0d0c8d9c3b904320ac28d4cebf0dea191c33085c52336035c8958c169f0716047c191d8a33b46bc4148eab1f4219843df87b7233641943b88b2921562e9a8cdca75215629728a6c38310b238cc42a87d70fa2) (ReplayFast.packedGroup 6 0x2c5456c8a951cb21bd43788b8f03ce15fc3018381024a058c06b8341218616ca85ec65b0b5a22bc4b1872f1119406e23e87489ffb20cc7df4fdb891e002a3e7c06517d23f6c0e8806517ce01945e5869b10622f8c4198fbf177e1a7c35187ce9fb701945f38be91fb607440328b4d06d6204c5118bcb2036191c7408b8f08fe2ccc3078d65063e3ff280dc065169a20cc1b58813144635945158eb314523b2c4cf901b1441417e23f9114a03701945df8b33169a2f2c075901b176217e48c290d2a037339418f859d12c617642ea88310892417c5f14fdb80ca2fa40e8806517962d345f3836b10262c5c0988057144635948678be9217a2a5458a85a9145236745158eb314463594703873521fa2e3c82e831f1fb6191c37885790afe01bc4c6901b21462ec280dca2b1d661bc42b98a2119ca28a47658a23133e16742ea89630bb218cc245844909d6406c2804fdb952a2c542d48a291b3a28ac759873521fa2e3c82e8a2119ca288c6b28ad9063e20c45f190b1222a2ec42ce90d512c6176410b87310f523f6a88ac5f50b8543f62c08afb009a22bc4b48fa2a1ab28ac7598a2119ca28a47658a23133e16742ea89630bb2406c3a350bd97d242a64198bbea0bb115c23f8c09171d407e8a38bfe8f9f2d341b58813145236747658a231aca2c5456c8a9517960c7c85887ce9f4f17e42e247cfa01e1f3c7828bdc987319f42e248fb8cfa46120e8cbd50f4a402206ec8b9133e18ec40387a080cb001c075806510fa2f241e28b4115fa29f4560831f01ba07445ca88fb10b231f442b87d918722c9c1cd8fa7147228cc49c8975076a07245ff82ef0c4e165c7df89910c0a41745e090c910513e9e3e58bc51d56194c780c83d176530e61e2831f06d203bc49a893f12ea28fc1da8eab0392194c80048fb972a29146858eab0ca61e9c4828bb2919b082c47d41d183a21a6c4668369164e42e47d348cd83a216a41e287b718722f043138fbf0bee23347558a33194a215c8648db4919b0c7c323862b1e460ed406b91cc83a316a41e28afd14fa2b0418f8859148e291449c8d0b12923aac0e883b507661ef43d387b7032a449445788b300de2f0470181790c5a2334495898d1322082c1588887011e1cac5e187710e8a085c6288369217903760758065000e21f45e48b41070603745ca8f010d36407c59390d5147242a445f8939174a2b0453e8afd172a063c2a689a7078a0c7c2ca899120ba2f0453787bf172a165457e8ac10a9a29f418f8b83203a16c4876c0e908c2412a854c69b2151435634d8afd14fa2b0475586650cce1efc82590a9917e1ae45d2501f87e60f1457e8a7d15820c7c1b480ef0f6e24f449f8bc11aba28fc75586650cce1efc45788952096235447c86b903de2e94749911f17053c060038b9500ca0fc41f983ef01d621f45e483c516822bf453e8ac1063e09440778b271e0228e45198ca510aa1f1c3eb87d10a9a3a9c5e188d5203e42ac5d2501f92ae2e540778a7d158216544c8901f17824176111916f2285407e8ca90309faf0c7c1e280ef0cca199c825912b01c23f0487b4f01863e0f145a08b95158229f457e825101de2c9c1f883f31d56194c33286670f7e1e9c3db88af20962f0446a87d710aa291c5228a4912ae2524765826f14de2a745c185771e0220145d28279024a18141a180d702c93c0624980c694df186450b426f916624ac1e2831f1e01094649a893f194a28fc42a8eab0fae063e332866718c503760758065000e21f41c183f117920f145a08afd1582063c34d885304a23aac51c8a33127225f473b897514de2c9c30890b710523efc5d287bf0c4e1ae42a680dd22d6249453e8ac1063e28643b88b831786125c3aa875b0e561cb4394826f11120ac41a180bd077103763df83f3078a2bf453e8ac1063e1edc19f8c511782086450c877117062f0c7de84970eaa1d6c06e8e518e56395a537c3c515fa29f4560831f06d23e6c3db833f21422f0406b8a191706013453786b90aaa152c5d284cd0bee39427dec3f107e6153482587a921c9094634d8251164e184485b8fa79f7e3a7e3d3890484a32bf453e8ac106d21edc5e08a1917063a7c35a862b0cb2195c2a68251182d3a7e02683690b522bf453e831f2385063e03285a901d6001c43e838307e22f241e28b4115fa29f4560831f031e291c5228a491272342c4a48eab0f7a1efc3d387b7178a2f0450c8a9d1706065c5938611105243243b88bc3107a2ecc82e8659174a412c70184930aee30ac49188fd0e5a18bc8b0419787e20fcc1e2831f06d2451c7cd8c51067e153489288af043203642bb888d091a13e20c7c3ef10aa063c5938611105243248b5418f968221543e88bc3143e2e0c3e3804d0f6e2f0486490311052122c2fb8743174a115c267897919ca3a7c1af406d97fe1f2c854400780ca01b41e28007031e2cec32e8eab147228cc51e89a711be24e44ab8975194a3acc7d3915b10ae065c59f4fa7863e0fcc1f88fa70d361a843538b3d117e2c6407390fd067d3e9e42a8e590f8e1f4459c8b450af61ddc59e8f55a22a1d9a0c7c00700da063c8ad8068832f1f2c7d3418f80ca001c0368383032e2c643088f551052063c7558a33194a21543e88b450ee23cf63db8b42832f001c032838307e20fcc5528a6315c62b8403681311e7a1a6c35086ab0d4e)))) (q (q (ReplayFast.packedGroup 6 0x2abe2c0804d205a3964268843d0cc6197454bc46d12d222ba231c3f107e63af48258c1723a601348da427b837a2d941f883f307de2cd45ac81c507f223ec2c08ae515521f443eb889712ee2abc5aa8a9716360134231827b14712a5e1c190aa88c71efc1f88aa915ca0fcc3eb88b714ca118c4be8a96955f1f5c5728aa914ca2abc51e8eb31d7a397c6314aaf87e20fcc5548ae50fae3a9c46a88b70fa22d743e38a650f7e2a5c4be895708c6031c245903114a6198455744638f7e1f445ae87d70f8e16045728aa914ca013481684d1091640c45ad8a5308c62abe331904a952f275c7818e5f1c0523ee5a888fb10b2291c5258eb307061edc5ad8a1914de2d4c58d865d0dea299c7498b5494cf255c4d38f1121ed23ee5728aa914ca0fbc1f983f1070623ec42a8a451496342c75987bf14ce19745a987b714322d6a533c8490792456247dcae714ce1f1c3e88b5d0eee1da43b3826504ce129c25590c10091231e5238a4b134e255c7598e2d206e43da1fccf99038b06f40758b6310fa07121b9cecf10ad09ee4be827a84ef04542ec41c5837a2d8c5b281c504ee2d845ac8b53166a20445108ca5145236745728aa914ca0fe434d86a716aa231c58d917710ae1f445ae812506e612d42f84373870242ac2008372918f2d642c084bf02620134312888509a10fe62c0881114563acc5108ca5145234948148e5910b2215432f8a970fae412c18982d115ad09de0de8b6116b22d8c0e28b53166a2d945a8827706ce0dbc58d88111442339465283f916362b94554885910aa0fbc1f983f10fa21f5c75390ab11aa2d5487b80c7022a003c62b43f98d361a9c8a78b5484ef06f45b08b5916ca2d8c1fc827684fb1cb4124875684ef20545108ca5205d07160de8b61102206f45ac8b65038a0fe45158eb3144232947448854838b06f45ac8b6507f2288465281bd038a2d6c5b28ae5155229945ac885910aa0fcc1f887d717fe20cc5ab864f0c961eec60b41c5837a2d845ac8b3516ca09dc1b78b1b04fa2d442c088c7038a3a02463c1bd102228ac7598a21194a2c6c5548b5916ca2abc54b427d96c22d6430788fb16ae3ae48ab8dd284ef06f45b08b65118e09dc5a88b5916ca0fe4740427796c22d6413e867d16ae1a844098a21194a09da463c1bd16c22d945548b59166a191c4638b1b04fa2d4440a8a21145632947598aaf0b022a5a557c1bd16b207145b24a9790b2215437c83f307e21f5c0cd914a84fb2d845ac8c6704f9231e32387350b522d945728aa916b220545148a21145636746528d5d04fa2d44026858109a240b421e84570a6211b44b385c901ae0524375885910aa0edc2a643f990661a845ab427d88fe44545aa86a704ef21543e88eb916b906f6075806504ee06f40fec7b717a906f65a681bd17ce07f41b48b3306ce29bc54e8b8f07f22e8413e893f147e231c75543f99796160459981bd17ce0f1458a8ad9152a0c7c32e8eab1dd228e451d8a33147a269c4ab8ecb12ea3acc37d81e7038641347df8bb10c4e16543528e2d132203a41fc8ebf05de40fa13ec36706d22ccc30888290ee22f745378b8f179616041e2831f118e3aac7748a390d3625f485c916f1762035c24b834304fa1342463cad30f3b20f439bc7a717c507f65a681fd17aa28c449f8a3f1d562adc41e8ad283fb2d340de8be717961cdc49d8935127a24fc6ce89751aba3acc51f8eab1f42191c5e5865d1742444c5c783c5169a2c5c54b831f0f3a2ccc3088ff30b8603cc07e845708f212044f1807d04661d143b88bdd0b0207f4264869b0916125c2f48bb08f3b2f2c32e83c5169a0c7c3ce8dcd0c8e2f2c32e8ba122262e3c5a6804d026207f437581470ba62aba3cec647179619743ce8ba083fb2f2c32e8ba10cc2191c58a8a950f7e1e9c44a88b311f224ac4638b330c223fcc2e1918501e611e45c789e30b0207f437c81ed0116070415883b2918f1e7440d905d0e851e7682e85c28e6f2d340de8be717961e745d0865d1d5628e418f83c5169a03bc5998c51042e231c34d8ee1134e0c7c19f80e121ce2c5456c8a950b62264422b84430e8e460c3be8736918f2d3432e8eab1472269c87390a1078a0c7c51e8eb312ae03bc58a8a9521a6262c87b8bb08f3b43f45a681bd17ce314410b879d153a06f45f38c51042e0f1418f833f01ae1e745c785a9179616048b786111b9a2ccc34e804d118e3aac51c897d20ba413a463c31f1f360f1419f80d70c8e19842e4905d12f6342c46391cea2df2f2c7f985c71d5628e451e897d1d66417437d8b3303ce0e6c0b450fda1fa2d328a0d18b1d5543f60de8be718a2085c1e2831f067e035c3ce8b8f179616042d48b1515b22a5477486470cc2198c7f986111b9a1724599905d01b225e48c18ce51fb542f624785d49fe7191c2e2479d8efa32aa0dec36b23c22f2c1b58e450c9a1e740de427780ca03ac5f4887d04ed3b862ca88bf17611f3e1228ee084ef01945a68b1515b22a545e58be706d61f3c5d09047144609dc7f98bd49a6f1bc40e186fa84ef01943e78bcb169a2f9c8238a21144635946598ba117d22d3409d827706d62c5456c8a95063e20c45f18d3701c242f487e89630b621cc4397872908ae22345ee8743115e1dcc39b50fd8b2e42a269bc341042e34da85ec5ad217a1cc44b150d588ae165c2d850d39666) (ReplayFast.packedGroup 6 0x221c02880e11bce0d0c18783bf050610cc12983ef011e160c1b94915863e0f0c8b248c5863e42848738341181e380a400d0431d122002445c4bf063e0dac4098a23145228844f48d651a4a33946528c9110b2215471987c70fa21f5c7cc8f49118a2a1c8ec8223225a0d042d780e1225e222c2a648c590b20fc41f9859513421754224849f18ae25dc05480ad122a427a293c31f01d604c41b488c5161e015c2938859148e29144d3893912ae42847038fc9175a17ec8148b9d01ce0d041118bd1106620c45dd8bdf0b2e41f45ec82a5095a1dcc3b584ef061216243fc4527918a2c345688a8d06d20c7c4af8855148e29144d3893912ae267c8508e071f922eb48148b9d01de0e941d1883310622eec5ef859701ba18d429384fb209540a67708e1ca03f1e945e84fc9961a2b4454683691d122e740738dfd0b2a43dc1a085b51342043c10c84430a62302a744d04310662eec2ce89a120fa1c8c5ec8eb917a1257e3e59042918b0da418f86e71026288c5148a21145635946928ce5194a35746488e0710b2215471983f307e21f1c3e887d71f3223144af8a87158a2e5c580854d1d4e22dc07388d511e60d040f782190286452408c904113412a1e74482a520d1257e1b48d651c0e0c7c64890a11966257c54348c586d2381c18f8c912142088c896834101ce2ad44624a87958a2e5c58080e71bfa1654543904a92bf0da46b28c9119661cd47a480e70b2a43dc1a085b5134200fc08782190886004c4af4f99863e181c34190691d7242fc787c22323120d02549ca23208d0336066885488c703ac2318a92939b22c45ff89cd0d7a165c60b84610ca216c2631c5ff216d2a4e54e887f0cd72f947c58b8d144628a45108a2b1aca3b2c6ce8ce5194a35743358a93166207e46318baf1cd717fc7354c6386d6359485086b1177a3fdc3588bbd166207e434d8d6515222c4456a831f0dce0fbc4298089173e0e04305867302d21c5c06b857318c60cfa549c36b21422a445888ad50dce01347038e5d175e3be454988570fb23c3c5cf80e71ba2070c4588f1191f207ba787c04d0d3617cc2f485eb0916042c26881470afa070c80f4ef999be15542684e5d9c0e013485086bb0d722a4c42b87d911622ffc47c914703de15f478781469527412c2be8533205919ae7c58a2b1aba28846528ce5145236746928a23171a2f945488b1115aa2a7418f86e710b2215471983f307e21f1c3e887d711622ffc46b88f90ba22cc40fc83810cd62ebc2ff8e5c8cd72cc45ed8b1107e22b541f988b111ae2f8454e80c709161dbc3b3826704ca1e343358b9f0b2a443a335cb131526182c0b4816701e6048450690f308f23d922e8cd6506d60c7c0268e07228e07bc2be8147223e134488685d104322684104828488c703ac335846283473a9c89881a29dc317ec766c68323093a264188baa939320cc7fa466b8d3621fc5f28f8b144628a45108cb31aca3394652826d84da31f442b87c70f961f443ec8bdb0cd62cc430a89c9175e12b409285ee93932f843588339907a2ef20d1cbff124a0e84867836b063e165487381a312c6305c766831f06720384142817d04123f22335c36b0d360c7c3358baf1e0a0a945cf8bd301ce3be2335c36b1c0e2a445888ad50dce1aec358889717fe27248a387b917a63b842988d290cd509b6765869b04da2cc430a8e89216e2eba744cb31070218540fc885307de3594867836b15222c4456a869b0dce1ac45de8089173e19cc744871717a615cc48f8c63900a0efc187842e81131ac435c8d6519660c7c87390cb18460222136c8531aca433c6188ecb19660dac5488b1115aa0c7c7038c6317b609f4136854d2196412c3dc8bd31dc22ebc8518b9f229237da770c6b1177a37f45cf8e5f8c0e3a22136c6b519be1ae42aa8bbd100a2ebc6d3875b0bf62f4c1368e890682039c5cf4c6386d6381c8678a9116222b5434d8e5f2196412c3dc8bd318c61ac45de8ee10c0e37f45cf4ee18a6638e45cf8e898ce6461272fc69b0d72318e5d78c078bf6301a231c46318c62162231c46318c7291c6a7887f1f1523163dc904a88c721543e383f107e60fbc25f831f10fe2b545888be506d61f443eb881317b615347538a23145228844548c551aca3494672827b166201440fc86150702427c187842f077e247c19f8bd301ae1dcc0b187690ece047413284a7141909ee6b28a9116222b548a387b917a61dcc3b48767048a122c13d82a5175d09ee6b2836b063e17542ee8807221a086446283a30679071624b813d8eaa201c2ea40eb87f207140de8b6515ca2aa45328b59166a03ac13d869b0d421ab435586a716ae2d542318b510b02318c1b988b7155e28cc65288570f9604f21b9c7d906220dca631c5810d4e2d5435586ad0d362b945548a6507e222dc45f8b1b009a2abc51c897d205a134422b848b0f6e17a45ad881b0e852abe3df89dd0f7a380a4eec66311f70f2442444638c0217a42f5848b095a12a42528b5d0fa2118c42b8a471cee369c8d58b5a88c70fbc1c1812d025645fc86c89dc84f707140de83f916ca2d6447d827b10b2292c75987a708c62d7a337c5811cb2397c37c86630cdd118e72c864d107a2d5a13dc1bd16ca2cd45ac81c507f223ec5728aa914ca0fbc1c1827b10aa291c525897d1d661efc3de87b708c62d5455790ab1635)) (q (ReplayFast.packedGroup 6 0x29dc7a44a8b86d6204c5118d6514ee28a46928de711fa28846528e51219e0c7c6488cb30dce15644e486b71cd62a2a6f3c03d00822b14111828495170dac4098a291a4a23f45118d65219e0c7c6488b97156a247c5ff83c321dd224e0738dd08b5f0c7c6b28c9113d22ac45c28b7d04461ee41a085af1126268253bc36b063e1a0c85f82230682035c41885c50be62eaa01ac36b102628846528e51144635948678a291b3a3b2c6598a8b0f96215c1f9803519d229dc3d48de710663a2253bc83314ed33a60578ce89bcf1ad41b58813144232947288a231aca433c18f8c911456357465986e71d16439c2cb89cd182e379c46988f504f607bc88f8aa09d172e4455a8bff04f6451c5904e89a19e0dac18f8c910dce222c4af8abd172609ec8738b25139a013477c4a77863e32445588aed16fe2e045be86b521ce165c13d90cb1bee2c7a01ac5a91d1229dc2f980349d131a0c34d8e89063e324441988c515ea2ae45d187a90d6a412c1e18e07067e2c8c06b860b0b893a2605980b7109a1c6a545c69b15160c7c64886e7106227245c48acd16122e6c35a86b71cd7439c4e64a8b8d062a2c05980b70e352a2e4188bab15162312728c3f11c3b1f6442b48c58be6231247ed12d04462c02369c1f9070210ca09dc83306d6204c5108ca50d621a6c4e487cb10ae257c35c8a231aca433c18f8c91145635745148d9d0dce2e0455e87a92096397409d8b25172607e430586830e31174607585d117161b4c5d688fd17a21e9407585d120852a1e1b4827b165d29ce632893c91fb2c3454686e710622f7c7198a4711be24e43d587a911fa17fc2f98b2f173a0da4703804d01ce451c6e8814511ea25ae0df81ee91fb20c45ef8e330f5220cc5dd831f148a42c44cf8949148e2c345688a8d12d629cc5ce859713221cc447e8c0f1c06412c3cf888702f20eea539cb0f151e23124b5cb0f151e20cc5dd883117be2c345688a8d09f623145ce8597181e1cc44c848c58d064032369c0eb0ba22e2c5868ad1151a0c7c418883317be2eec71987cb0b3a291c5228a49132225244cf90b10f561cc43d486d311fa412c701888702f223141dd48fd863e0f0c0b983b9118b1e7c31d46d38aee124c27d88fc8ba32a74462883106d6204c5108ca510aa1f5c42c83f107e638cc18f8a231aca32445158d5d19ca28a46ce8d250dce2e245d58acd161209ec5ff88b71d4e2cb447988d50ba100e6369896a806b00d401c8a730d06172a369c0b3016e1b4c38f48c586d6204c5108ca510aa1f5c3e887c710b20fc41f98e33063e288c6b28c91145635746728a291b3a3494373883110662e245dc8acd16122f5c2ce8bff116e3a9c4d088f311aa174485948938e4a1c9c462427b83f239aa044c31f01d609ec34d808917ca09b470e8bad0bf6149c4188833173a2f7c5dd85e90b2e122c2568bd90f2b1ca44b08c311c4509b635888331775022634d80eb06d6204c5118a29144232cc6b28ce5194a09b41b5881314463594867831f192228a469289e9097e03ac044879521ce224c54382230f7244b41a08c1701ce16bc45389a100a21c94393828500822312543c36b1026288c6b2879521ce433c18f8c911442329425f8ac5160220cc5da86b50b2e26844188bcf0f961ca442b90cb1bee476201bc03700721d22449c0eb0d360c7c1b58813144628a45108ca51aca3244867879521ce30c444985971bce17ec4d086b70d6a28ac41885eb0bd2042c24584ad09521fcc45a8a870e522c1456490de950f2a1c5668b090fa239443ad48b58b2e0c7c07081791169379e4d086b5133e2bd455c883117561f2c86f885702f2432c82584f70c71224e44585fb112525ae05980b70e39224e418883317721f2c2f4848b095a3a2c5db488b90662e8a3cac36b102628a45118d65063e1e54111834101ae222c4188f6a9117181c400c6830b891e563ca831f1aca324434d8b97158a2c045d38f05111642fc5e686b50d6e403a3cac31f1aca324434d88010d6a1adc2938b91106217ec5cd85e915e212b45cc8ab5201d02261b5831f1026288c6b28c91144233945148d25097e1b9c35887950b2a268404482230f721c94393912d118a068e021803f0bb502261b5881314460c7c2ca89a11aca439c3588cb31126257c0448833157902261b5881314463594867831f192228846528ce5011244740d1495f90662be20d1c6b10d721aec1b5881314463594867831f192228846528ce5145234944a48cb30112215c3ec81a2912716540738dfd0b6a110c298846b0cda25ac4e3479586d6204c5118d65063e20043ca888b8c0e1a0c4198f0f17692006293879590662e4a293c6071d9909ee25f846301d6149c56a8b1117ca3e2c1b58a23145228846928ce5194a216442a83ef07e60fc43e387d10fae3a9c5ff8bdb1152315413d8b3100a207e41c09145213d149e25f831f01d6149c4458b2f03f218544498a47148a246c49c8795175a40a45ce88011776165c4c8895f10622f7c83e8bd9054a12b43b9876b06121fe436385890e39200633b86bf0e311e56075888b063e20045ce8595161a2b44546899f1342224c523883110662f7c5dd90f90e621eac3ca8c0f8c7618cc0bc81730ca2302a4afcb2f03f22c345688a8d063e1b9c5e882230e4a1c8439387b9118a0d9c48a87bb182e380c453890d1332) (q (ReplayFast.packedGroup 6 0x32442a689811362288c4098b9d21ce3f5c8728eab129e28fa4c0c31f078a0cfc68589491d563e4c87248cb926a24fc6528a3f145a216442a8e331d561efc40987d717be1ef45468ad1161a412c32c879b907a2eea0cbc3c5063e1b9c19f80d71116065c42c8a450cdb342c4c04197863e0f1419f80d718a208648508c910b5219b45238a451492353c68588131d562b445868a7b1776191c7c986570b96380c44a847f1246233c5c58751032e03b2336c3f118a20864850831f078a0cfc2d487b710aa38cc3e887d70f3619b42ce88cb121a094c4a6854d008600fc5688d670bbd253605480ad161a204c64482869197232c49282b113920ee44a5894d13222674399844b0c7527260bc817301d919b6628821921420c7c1e2833f177619b44098f93029d1e6e42a87d71c660fc41f98c510432428418f83c5067e32447cd80d90cda16744e48a391466353c4ae881315a22c34753904b111a195c3cd49c9863e0f1419f80d713033fcc755466d87e20fcc5dd8abd15f2204c2a68a2312924392335c1f904e30e04690403581d600d41388b4b0cda26042fe866b167926de0fc87188cdb21ec18f8831168e38cc52389810c1217f459d8b3d0b2a41f44c88b450e4619b419d498190f6323a336c771168509c601a80eb130209c43368e6a91fb135c2278484911719cc2e2466d95222c4456a86e70c2e18242fe861316622e7c5d78b8d1bde039c35d86b9148e39445ff88b111f216bc49e8cc91aba37f46e8819b03dd16be073836921ce451c0f7857d08c23744656902c84e31b9c73585fd04e216bc81d8dd88b5f09c473586130c12185c35d86b90d6216bc1b4888a8b5f1b9c4e487cb0b5e24ec49a893d1d9634946528cc91aba1e946748de71ca22ca45cb8b8517fe039c6fe87a9136e37440cd866c8b5f0c7c64885af148e246c3d28de711fa2ca45cb8def170916be18f8c911ca21e945628b010b5e2ca2138ce6b0bfa185c737836904e139be59186b1111720cc5924271906239ac2fe86090c2e220418f827116462e4453a8af51572222c5d5859706761ad435b877117521ca44b18991126a291c72885ae84e339ac30986090c2e220435c86b113921f2c19d87711cde27cc6188d65149209c442b4e6f90662e046998bb684e3257c4e48833063e32448508b2517022e4c55e8bb71c0e16540738729092e412c1a0857d04e1230646086bc9bdf01342ca80e706d20c7c4d388df127226442da81450682381c85084610886043c8c04a638e321c7c2b0858c838b39dc4ab81c4930300d418f80eb14c637bc5e982231cd6185c30485fd0c262cc45cf8baf13022e326f7c881191e18242fe8b9f21122eba531c31f0276298c4188e6f148e292449c8ecb1cd6185c30485fd1bde1f2c3d587a519d22a045628b29172e1ea41b48e07115e2e9c744d0f912ae165487b8991021e1cc44464def979e2cb46f78b9a9cdf220418f8e33179e2e2464782230c2e18242fe8b2d213626045d54e6b9102323a4c0c36901ce11944c04a8b997216d2531c8811062298c4188881063e2a3c5458c8f0c1217f45c8888b17562ea462bc59720f92a2e5238a8f1cee255c418813b11020c7c3738c8f0c2e182462b87cb151641f43948e230b2a125c5be4a8b94923b2c6748a4712ae24e446f8b87150a2cac5cc87a906d22a2a6eec8f503dd315e5c489c91cde2f5a547c88120dd2a2e0738e07228e43dc6e888f5022207ba531d06f139b215471988ff8fa22f5a3cac8810c2643fa2e8c5fd191d04ee44080898c26323a01ac0351692298c5718b4b01d621fc0448a9d20a61a6c47f8b3d02762cec4088a21194a288c6b28cb3154a2984570831f106220cc5a38b3f0f961ad42cb88571342437c13d80e118462c6432a90cb06da0f0419f4089806a2d2c0758b49063e022434d88ff167a20cc59f85d10bf63b844188b3b168e165c2f4848b095a1e545a248ff969619ae35888fe81130c7c0758089167a19ac59d89cd0ba129de36586c721e527362fd883110662d1c59f859720fa2d1415284ad0ee61dac18487f9118b1b1c2f4466b9dc217464188b4304db1e945a34089897e2b8418f8089167616541368b4310622d1c719907d148e2d144d389571a9e1dcc87b8815181a042c1b38b1903f218543a1816308c7115c06b85b484db20445118a211342339465287210e4a175442c83f318ad02264198831167e2d1c2ce8e3320fa291c5a289910e463ae45a1403581122a7423180eb0cd62a7407585d10d3600d45478b0f171609b45d6813b173a2eb45438b0d15a22a3418f883110662f7c5dd86b50d6e165c4628a47148a24e487c899112921eac87387310f52412c60b88af111a2ffc0bc82ab077523162cb86b70d6a2eb45868ad1151a1b9c72888b711e609ec59780e70b5e24f46648d5d0b66374432a81ee8b5f2ffc3d4914682771a0c2f988c51bba1c6438a88010b8607e4081853d0046121201ac69b153a0dac4098a23145228846598d651a4a3674652813b1ca200d447e8de70b5e1f2c42b83f30f4a2e9c13d8a77170a27345cb4a778be6377440085eb0256040a2d7c36b102628a469280351bce23f45108ca51ca236745118d65196629dc2d78a8b10ae0fcc73589cda19e0dac18f8c910dce439c4e68cdf0aaa3be4264804d08ca2ca413d8ba69cd70dac4098a231aca) (ReplayFast.packedGroup 6 0x428410c82eb173a03bc8738b2f0bfe2eb435c8fbc85d717cc1b986b9175903061f98b0d15a22a341e2831f0dce3aac3df87bd01821d4433386b9112a2eb447c85fb0bfe07bc5c58b2f00cf039c07780671ba103065868a8d0dce2e74303860b17162cbc02691c480db09dc34d82eb018209dc5868ad1151a0f1418f84f90d6a1adc3158a39146624e44ba8ca518a242841d98e5110ae0864036462b8d6e1ad41e2831f1d561efc31586570cb20ed460b894f17fe293472844f984ee2c345688a8d078a0c7c5dd84f9147228cc49c83af067e2e7406b888a89f309dc5868ad1151a0f1418f86e71d56263c3de8667075e24d419f80ef01ae2cbc0fc820d0d7609c45d6420d878a0c7c8b39173041a39421d7c3c5063e25d465283b51ca231f40e49000818309dc34d80c105d70da459790b7175a1ac413b84f9177509e63d38bde818309dc5868ad1151a030449f8a3f1d561efc3d3915f17761ad44a640c184ee2c34568869b078a0c7c3738c51067e086406b827914660bac35a86b10a9a2eb41d78b9d01de03021d7cb0d151a42e43cd42eb92ea0c7c19f80d721420fc41f98b0d15a22a345dd888b173a03bc87380e1165e07e41388bad0d7216542a6896321ca1cbc4444279a1422c345688a8d0d360f1418f8eab1f261ef444a904b138e1ad435c8669175a03bc1d74277878a0c7c1b58813144628a45108d0b1aca25247658ca51d561efc629833d1ca23e4c3de87a7043209dc1d983b510ae3b5c0e4917322da2be213bcf93063e0f14629885319d2380c13789230c5645820a7c3b30f26215a019c035078a0c7c07586e70066053c5468ad1161a09e442c8a47148a246c49c89571a9e342c4a48eab0f7e0ecc1da87bd0f4e065460b8e0311a6239c1758369165e17fc3058bad173a09dc336c0c321ed09e60a78b0d15a22a3413c8369165e18542ff860b17162eb45ce866b8b2a13d45238a4512ae342c2ea84930ea113d6128859510aa38cc3e887d70e661d440708a391f8226ca13cc14f119609e430385f30c162e2c5d68b2f009a0dcc3eb85770926215465884d086e72c3456882530a9909e61e2831f173a13d40778bad0bfe2cba129cb0d151a182c3cd414f878a0c7c1b58813123e232c5118a211a163294755885910aa38cc728864707e61f4413c8b0104a6463c0a740c18cd62cba019c035078a0c7c07586e7018219b442c8a47148a246c49c8d4f1a16252475587bf07660ed43de87b70f4e0bac1b58369161e2eb45e88b2f150e07e4092803304e2358c06b8bbb0686194c10b8bf117390bae0ca831f078a314c628833f102608645868c171c0622544cc8923119e0ac4045808f06220dcc17591730b060a1c329804d139119b61f7866d06ce0dac1b48bad21562cba336c3f1078a0c7c4658c91067e428406b866d148e29146a78d0b1292204c7558b0d0c8e3e4c3de87a704de194c8cb466d863e0f14465833f01ae0fc41f988551c661f4446b8b0d04a6204c0a7866d144526063238eaa91af1f5c3e887c7063e324413c8ad114f62eb45ec854d054a2a7413d879b9d6e2cba13cc7d70fa2428418f8c9107e2204c5118a291a1634947558f930f7a1ffc457904b032f315401e909e818303ac01a83c5063e065c1b58369151a2b445868b2f03f2030442c8a47148a342c4a48eab0f7e0ecc1da87bd0f4e065460b8e0317be234c3cd827792ae16740bb81791322045410585df0892221a060c19706d62c345688a8d018224d449f8ca5147e21547198eab0f7e1f5c5ef894d0f3503061f883f3032e0dac1b48b2f161a2b445878a8d06ce0f1418f80c1173a16544c08a47148a29244ab8d0b12923b2c75587bf0ea2199c33287a70fae225445988ed11ae24ac13b865304f20d0a13bc59501c209da13cc31f043209e415888050772152406185de9303165418f88551c661f443eb873301ae03840b48fc1006612fc3a88a3912ae26442ef84491f051d460c78eaa8e6715341e2831f22560d0c10c822308963aac51c89a7132216dc22187328897199c332904a8183065c1b58369165e2c345688a8d06ce0f1418f85a90ea22eec2258a451492342c4a48ecb1d561efc32b86590f6e2534701889517a21f5c49188cf13020d0c076800d0181260610b82790e92201423f85771715112e2ce88551c661f443eb844b01ae058c08585d91362342c75587bf1299112e2a683c5063e44ac1a18219044625347558a39146626444ae8733089618ca4a6c6570cb2412a3a8c36b09f31e9c8af4197878a0c7c4658c91067e42840cb84f510b2291c52289571a9e342c4a488131d560ed45868b9d0cce19942d686531c06176447380c289eb25344c0859d029e13d45238a451a9e342c4098eab0ca62e720a7cb0d15e2204c329814e89eb21543eb8c510432428418f83c5067e32443db854d09f2204c5ce90e701c2194c82588891d5613d4519895d0c6513e642a87d70a9a24943e88e3307e20fcc18f83c5067e32445118a291a162684755873308923e4c32b87fd0ea213e24c0c3f121420c7c6488981148e29146a78d0b1292204c7558b0d173a199c33287a704dd26061f883f3129a2154719899d0fa2094a4a6c04315a22ad4486c8130b2a307a129cc5104324284586894d1026094c51189811219267642a87d71c660fc41f98c510432428418f83c5067e))))) (q (q (q (ReplayFast.packedGroup 6 0x182458c8b49181a053c51182eb10b1030e5528a6115c20f1418f818f01862d2403488591ca2215c63e87cb0fa22d1c5a28251147228cc49c897507660ed40e488b101222ffc476892b04a631441a1891506ce03840be85971322450c7c88b4280d329146858eab0ca601a2061c18f154a2b841e2831f01860b1c51c8a331272353c4ba8ca507660ed4728885718fa07243e58bff07422494409825306da0d0c48a8b1901ae03840fc827102fa1ac459e42c7954a298457083c5063e3aac3df86650cce305c6cf820d9296291c1da8e5118fa07245ff420b81ce303461a833e8187063c5308ae1078a0c7c42c8a47148a255c6a78d0b12923aac3df83b50ca619943338b3f112a23b4061881306da2c6487b820c831f2a945308ae1078a0c7c373818f1692082c1758a451ca2215c63e87cb168e094451c8a33127225d41d983b503920244495825318a20d9c440882684a7080416382b084a32a945308ae10c56021a105cb3b154a298457083c5063e21645238a451272255c68589491d561efc1d983b50c8e06543de87b7224a225445988af0c5a05e4467890b1322082c113888d18a20d0c22480d713923c8c09b85dd1679063e5528a6115c21b9c0a7885905d636820a7c3c5063e291c52289391a16252475587bf07660ed43de87b7032a22544599125119e242c31689910416089c19e834306da2722019caa514c22b840198e6b0c2e18242fe861316322cec59e8b39029e1ae43a88a39134e063c6fe414f8b2a039c1f883f3078a0c7c1288343027e3a9c04887511472269c4ab8e89132216d42ea820308ca110c24b8902827f1f5c2498c9e80672a945308ae1169204fc019814f1676094c1b68b190bfe204459e8a230d72342c3a84253829e2cec5528a6115c20f1418f88151446342c6b28751067e1ae40738b3d0bfe2c620a7caa514c22b8418f85f30c162cf458c86b906da30345118d0b1aca3aac3df8f9b219500ce34d803306da2c6485b8b3d0d6201a2019c6e7006637fc34d83f3154a29845708eab0f7e1d4433286670d72305c59e88f5216e17ac0f78b190216039c6068d5f028500ce6ff8aa514c22b843738eab0f7e1ef4019814e841b2cf435f90b6832f080c113413f969223a45a48eab0f7e1e9c5a38ea1154a298457087d7129a021e41e8b3e80cf16546b385d88067204c61a8f92801300d418f80eb0dce00cc4078087027e39ac30b86090bfa184c0048a5d06d2018a004c31f078a019c004836915422c845918b1f04a61aec35884f880130c7c1e28067032e094c0048a39146624e44ba8ca501de0ed442b8aa11646072435882ee80130f1418f8eab0012194c3328667126a03bc5508b230d760832175c3c5063e342c4a48eab0f7e18ac1da87bd032a4492004ceab0cce1efc33288b312560f143d38653063e25d465283af0766394400482b0827f021c1e2831f0dce39ac30b86090bfa184c033813f06d22c845508a5d04a61d442a68a39134e24e40c787bf203a1ef41b9413f863e0f14033880f00c6065c129813f127a24fc6ae8a3f0ea200fc01e8aa104ef039c0a2413f87e20fcc1e2831f01de439c628833f21422a8410c80e108961d44650813e84a71ae42aa854b1bae2c8c02680ef14e613420cbc31f078a019c5908ab517222df4358804d238a28e451988df127225f46528e5c829f449435a904a8183252c523814e810f0f1418f8e6b0c2e18242fe861300ce030442c8a47148a24e44ab8d0b1292314c75587bf07660ed43de87a7032a2254476808706d22c8459186530cd9021e18f83c518a60654459892b115e314419f8219017a0ac4045808722e62234329862d172242f45be40c1863e0f1403380c106d22a8452e8b21164619ac58f40c1863e0f14033880f0dce1edc03180c1147228cc49c8ca510aa1f440cb80ef154213d45914197972e2a3c5cc406781562b74578806715d903061e287a70f7a1efc75587b70182065c1294063805a00ac0318c91231a29720cbceab0ca60f143d387bf01821ef41f98895032e23e401f803d15422ae40f790f7028e09be47289b884a72c8455a8a7116fa22bc825804d12d21f5c2bb885519623e8a0cbc3c51d561efc3d380c10f7a0fc422582510fae09bc86b885481830fc41f9831f1f26065449d89351a4a25d465283b910aa1f443eb87ff01820ac44958927032e0242060c219040a0a02036c2dd063900ce01a83c501d600cc13b8a8d15a22c3403680c105d6094c1b48b2f0c2a17fc3058b8b175a2e7435d86b909f30aa451982ef19b10aa62ca83c5063e3aac3df86670cca1edc3d38895115e305c4768bff1ca2291c5228957132225241d983b5055205f4061800f0bb6125c49642eb84ee03045868ad1151a0f1418f86b10c562eb451c85ff0be624e459780ef1739094e13b80c1161a2b4454683c5063e0bac51c8a33127225d465283af076a394463e8b9d0392094c5ff42eb84ee03045868ad1151a0f1418f86e71d56263c3338665075e24d4077820d165e1aec2ff8bac81832c345688a8d05d603041b48b2f0c2a17fc3058b8b175a2e7435c87511472269c3df818f1c7243b4716437381d2412a175c3f107e62c345688a8d0dce1ad4358854d116e2eb447985fb0bfe17cc5c58b2f173a16bc5fe875081832c345688a8d078a0c7c0608a39146624e44ba8c51067e) (ReplayFast.packedGroup 6 0x17628e0c6470d2e19cc57f86a71d0128967198a24a37f02540498097109a38ac4088ef1144233948278fcb0f962892520ca41237b20445108ca52379393e1b3836f1c9d46f64268e2b160638cc58587b71d8320c45894e2b816e02cc34d86a70e2e2bfa520ceb1160e02dc05980b10ee6290427784f115e6122c22b8595237626c44ca8cb3145616d440a80d706ce38ac76051bb8b2a3ac458380b7016602c42ea85db0d361a9c0858aff0e2e191c2d88cb3144620548dcc36702ce38ac56f4eb19d623a8a8dbc4970fa204f2758c8111442313c65286a715fe024c04a80970d623f2c059869b016e1c5c3398af30b2a19dc58986470d721aec54d80a714ae204475d8a2308ae32cc6858eb10b6621240ce853305a6305c5ff87e723671d6c1788856a36320cc7e551a981fe17128d2c73f10120d027a9c0b501663d4a68bc3fb06ee01dc8d181a7035a0ef4217883f05f2345c1a551a386ee0d328d0c3611fae0d7a8cec1b50b22466e011810487b70d2c1ed83dd00f9466635388550baa155c24f4e1d85ce3872657c779195d465e42487bd0792380a53dcc4f19ca04f42ea85dd0fca201c2cf85a114f504f66278ce5027946561c9839500ad46462fb85c29203168c480518f8c8a21040e981a5031146364cf8633029e21642a981c7017a064417a88b11d4e2ffc476888d228605ec19289a09f9f18ec31981c7032a3f3a8c5c59717f5462612e8768a30f21dc68e51818ed21d9c25382650095273e56f801d003e006c4e751778afe196c8a5517396a22d5424b8ef522e31f245af44f989c21642005c43d0015005600a84f8931f00544c74a77802a29da1d0c015074116be00a85aea26b005489a50f3802a43ca89bc015226d026e00a809a8133005404c4047802a011a521c0151485027600a809c809300540244ac3802a2b0a025c015009528de00a8a368d1b00543464f3f802a3cfa79dc0151e75334600a8cd080fb005403e516f8d6221528b6c1a90311459e3e3876ea2cb0b5c15d514f802a453a8b0c4651d75456600a8049008e0ddc1b0441787c6105c0d6834c836306c40fd47338a961cca8a7c7c70fa228dc4e2514b8d4e1bc28a2c97117fe127c08885daa263092c89387568437088410d8c0aa25f16542da8223223e117c1a08345064632e444682d3115d44ae1bf83fb1e95447e10e83210681443e201910d86fe0d8a809c613202543fe40b90fd99c616d2660c0e7198143c6096835e858f22041634c1b98363142877c1db025d43b63588e32998311946608a8aa1cb21ec86fc6131045435e24b90d38b3a1a742ea50cb8cb22122860c6b710b142fe0968364a0830c7c82050bd8d7236da859c3ef10b1428e17d8436a137220c219504f8b3a413a844c401025d2a2e1118a8b10123132834c1d5086d41763ed885688b7116c392873ea0a715cc2754d3b821634ea827c6b10bb1413681f889b8216226a821c82f1419410641d89baa07f1ac442c503b8b3a1a742ec4a838cba38e201bc87d1049006630984ec802f21dc4124015806e2a0c00c8015002e1edc50687a510622782335c7790cd540de2018f4aa05f0efc814c65d109140762ca85daa01f1cac396888ca01b07040e18858a0030e047f9c1251b29358e09285ff1ac53f5e18382689f930c241344fc1870207e42174fbd83e61c5a7cec379069d3e6622c8c0a9f17194c4244f838b2e194c2d94f498b022012787c65d1d553bce2fc85c69dc324241134ed78aaa1d52766c21f23013ade35c84930ba93a2e3bc88289833216463e88c09297039c2ca894b067e24d449e8ce51aba30624adc83312b5307e0738c1e9517088c5454e898c8e21223f0c7e1116d39ce05e817a9cdf20544a8ce3f0bb50f461e8889512a110461a7841106a139762cb8e5c879f22544a883ce9cbb039c3cd4dff87c60d426f7c2ff0639359e1f98f9c9a5b165c2d94d218a5614b471c4cb983420674716413f8d7204fa656c25b07fe0d8a64fc1eb0df5314e2fe8c45910235a261ac7250e4e221a60fc22321e20d02545c465189a0d044038a8a935726ac2dc426f84de0512609c71b10361c5a5fed18d06812fc62ca8e728b5713b42d584f0950f0bd44874a7b8eb2044472b4a7388ce117c6054a4d92c628ca51fc5f30b89280e1ca89c981fe0d324cec5db1de61d6240fc81f09a1266624c849b1801263e1f483eb00f9253e2cb908a9297165407389ab0b6924ee404833c924b1494234491f95fe007400d8a02922b365c3e7885692071c9c19089a091af0df41ae48cb8bee17a23cdc3c50ca60cfc65c85b28f2721dc55947518aaa1cce0e78bfe8cdb167c24785da8cd7097c1c3829c8c570364191833e8b5f17142e381b71a5913e656d8c4489eb1ca4609444b8e82150a1d7c47b22290e8600e801f008d0dce35a8db685df20f478e864485d717b42b58d60858f182464742a988ae170a138c4cf1561094605780a9230d083635a8854831f1ac45d3414f8b2e18d2061c0cf020501a67828bae806b035c4564033863e03ac01a83c500122b845308aa50066030c0a7818f10222d2403486170bfa184c42c8e5110ae31f458c8b3d16721aec35887cb01ce0244154892b147228cc49c89750686094c1d9418f878a0c7c5118a211a9e342c6528eab0f7e21643328667182e08320a7caa514c22b843738b3b0c16)) (q (ReplayFast.packedGroup 6 0x2c4c10491bf0c2a2bbc2ff8af704362c5c30b8b0f237a2a6c0538a57102204fc5118a211a163294672884910aa21642ec82d319721f640e5890ea37f086c58b8209016200e44408b0f02c209ec57b51bd91561ef458951bb8b2a3aea77fc66710913b4e33284610b61393610d8b170412025404980970d761adc57b884d1f9617fc772421b91563122104ced3162e086c1048eff161e393440a4eff9da63ab458b4e2b86fa2b9e3b888248413086c7698b1704121a6c05b80b31c5508265108ce514463b4c58b821b0412165405b80b30bb2042c5738e2b9dfe1c6a573ccb31da62c5c56f820911562c4c7158dfd1b222b9a77dc7731e593b4e4558b130412086c05b80b3109a1c6c2e68851012e024c76986e4843722ac5898093012a025c10d86531df63f2a8a2c1110d76176289dc37f1e9515662ac913a9a8f33946528d46a09320e47e54f55846a0d4210dc093012a025c10d8edd9f9622ac77d421b9dba189c34b88ab1626082456f85cd0b5202dc0598093012e2144372871711022c3c31084bf10221ac42ca8a9b014e295c5118a211966342c4cf8ca519ca3e0c2d88f8b0c662154072800b0a4a0b4c3eb87d90fa2305c8a2420995ee082458788810435328e52389a7238d2a1e6508f828413082451acb03115628d2104cadf1eaa328c4268af711562c4c54d80b70166029c04a809314ae025c10485fb0e2e1a6c36486bf162e3f2c3298597102a39945118a2101ca32cc685899f194a16c47c5814f0c66215442c8525150d082656f8f5519462bbc10488ab1626024c04a8097209108264558b130b2e194c40a8e65144628a451080e71966342c6928ae70b623e2c22b846108b20b4c3a48e0b042e08ec571804d050a08241038962950f0b4c0e38553150d3d564268af711562c4c05b80b3012a024c04b83bf1eaa1c6c35f8fcb237323a47c54f55877e2bdc4558b130b52025404980971eaa20545118d0b1f1641267698fca9eab2b7c1b3836d06de2b9c571823b082a296479d4ca395be0d9c1b6836f15ce328c57148ab90fe22aa709c7d917fd2fde3ba8bf6915702dc0598f550e3600e4049809711562c3c2fe882f1c2522ae4178f55109e0efc05b80b30e3600e40498097237620cc37285ff0be62b7c57988ab102a288c6598d65209246e28ddcb03106600e44088a2319663d5442783bf016e02cc38d8093012e1b942ff85f30bf62b7c5798aef08ca36e48dcc3e315cd427e3aa875b0e5a093a772c0b701663b9438b504981ce36e47ef83449eab19dc34b4ee58d7e058457b4eb1869e033c79d4db986da082c0738db89cc707a437a4e4f81e2057a148c36505220d7a61bc811186e1cfa4f8c9f11f7538f67108b169c57025404980970cba194c57f86c31f95290608591de925b165477b421b8bfa00e20b0ceb1160e290457791bf0216086c8de877515c6393c40c8a23145632cc4ca81611fb638ac71e8ee482c3086c8df810b1d622c1c8de877515c6393c40c8d4f148e28845148d9d1a4a29045778a9b016602c405380950126295c04b892d01ae02ec0b08adf0222013471e8e831eaa3154731888d22fe091c07180e7116e427c57983132382172c70184570afa40b27aaceb1160e086c8de91bf02161dd45718e4f1032288449691b91c7b46fc08580b10166035c0b08adf04363ac458391bd0eea2b8c72788191446342c6598a4115de025404980970d621a9c7158fcb15fe191c8e0867715e62c4c6fe884915ce0efc1bb8e3c925b086c8df810b1d622c1c8de877515c6393c40c8a21144632cc5208aef1eaa086c8df810b1d622c1c8de877515c6393c40c8a231aca1cd454d80950126295c04b8ca51c6646e4731917f2092223449685a1018a258a123c311048e0a1a824c321209146e68df810b1d622c1c10d91bd0eea2b8c8dc8e4f816602c472751b994822bbc7588b07043646f47418ca50eea2b8c8df8a9b014e20645148d25237204440268ea70fb20c4442e82f1050d46e608580b3016239a456f4f559c563b9632391c11c5a2bca741cca51a85398e42c8d5787de30e60858cf08a5b21641f78cf0843729045778eb1160e46fc08591b9102a28846528ce5145236746928a231966173404b8c3916062134715821b15e621543e387671aae12da10dc10b153602cc05880a714ae165423285d50b6216d4245848f01ae067c8d6816115be04d4269852d0ed6091412f8ae304360a1261cca411d622c1c8df810b237220545108ca519ca30e471588550f8e38ac2e680971cc61d0c23c84b70ecd398e7aa8af2987330e45898a4115de3ac458391bf021646e440a8a21194a288c6858cb31536029c52b864710920b4c731885910aa072c17a87d723821ef45ff8af31972305a731ceb1160e46fc08591b9102a288434b8ce50d4e174c57f867315e63cb48dd4c3994823ac458391bf021646e440a8a21194a28a46928a231aca32cc2e680950126025c3a1874508ae085c8e4917f1dca2bcc23c84b71872035c1a0831f1cc530e604a8093012e30e47e586b11d053b9605980b10b2a16d406b80e71dc947263a282170e86115c08591b915de02cc0588075122208d457191c915e6120c2ca85b5089e035c0b08adf009a0a14122876aa39311e405280f90b8a30e434b51b9816602c48dc51c79e5a16c2778cef1238b1f1c3b351c3935e) (q (ReplayFast.packedGroup 6 0x27748254a578d421934378461b961e00e457f80950126025c2c088111442353c65292051c25102e6598e3884eb03641a042099c3a08220dec097004a083c25b876a800f001c053ce711c75001e7388b03012a024c04b81bd15ee001c587877f0ee22b8c5838497014e2c5c20582750baa16748244275936a30c413a440b80722bfc04a8093012e382a13ac0a7162e3eec74240a7892e00e457f85811536029c52b86a70fa204f44e98a0512f23af437c880509a2132418883130a66013413a8c170eb646d461881c114922172003c03915fe06f457b84bf1ce22c0c04a8093012e203c20587751c2e2c2c41b8b1702c2186c31191c123d245fc0038eda9c631e9c7184e1780722bfc57b87a7162620445108ca51bb6385a705c69d2091376e3538e32881739c4581874900722bfc40784bf0f162c1c0de8af71ce22c0c11d828d052a20445108ddb08162c5c35391b6881702d4059807300e23c64201840b23f9376e0de8af7160e025c04a80931ce22c0c40784bf0f1608ec8bf88111446359414a828d042e376c58b840b15d6314472a8b128817102c1ae4ddb80722bfc3538819236e288267dc12506f60d82470c021020506f64268e7116064724587877f0ee246445838af31c1628245238ddb037923460268cfb1cc106f62e68ae3012e0254049917f00722bfc2c09109037a01344708d9d09a212547568b170fa2001c42a8857100a073c17388d09bb721348c88af3160e39c4581809506fa376c904823504d2468472d834d06fa00e457f8c5b1d5a107c5898b170cba1f448de4e0b909a472458791911ce22c0c3b8877f237e482c705520d900e16ca905c36715e62c1c7388b0300722bfc04a8ddb241208d462d8ead04d246845898b171cb619743e8834d083e46f2705d1c9161e39c4581877f0ee217344269191237e25f448d88df00722bfc5798b0715c61604884837d1bb60134816846108b2482410b823505120a148d083130492042c7058144a4133cec7588021234146fe46f8af30b9a06f65718097012a024c8bf91bf00724424073804d028a042c75683831b2a06f457551c99b3e4822709cb130f4e1ef43df8b0b2392384a904ca4700722bfc2c080950126025c9028b130f4e1ef43df8b0b106e20f458b8fcb0d42384e01c8aff148e481c4eb8a9b014e295c78186f910aa305c8068e12a40f1aac6a15205906247664178b1700722bfc04a8093012e2c2c8ec8e32a407328c7105201821644f28ffce71160602d405887751bc547f61f6842e9c1339c4581877f016a02c470451fb8d5636da8fcc0ff07220d3a704c23b1c1147de11d91f587160d2a8f9cf23019e310a8f8c39d105147be43b902aa3db042c81d51eb8c1e17128f4c0ff0b91479e12b835ca3c700841078f3aa3c3100c6ef51df81ae0efc1a651d98d4246c28eac7e710ae0bc451a4e01816a02cc1bf8e009dd73bac40851c98d4220f47e551c78046040a8dfc369221139c63db8e71162546f605a80b3086e10e41f783bf1ea7379442b4ee5906a2c4a76ec4671d7539361bd834a946b1c843ab4a25841e0902455ca4712ae43da10dc45300b508263ec880480730824579803915de181c10d9185146907160e28a4690db182c74746978b3a1ac46fc40b78cb2195c60b4039807221e458b8881161e20445108ca50166086c05b820915e61a5c57b85f30e2e1a6c42a87d1160e21641f787d90fae024c04a80971dca3f2c5158d5d1446342c058827b15be21b489d8ae306de01348e8486d91562c4c01c8879162e2a6c0538a57116e21b446846978126025404b803910f22c5c34b86b11db9234654d80a7122d1a5e1048af3007221e458b8881161e05843058adf11562c4c4088a2119ca32945118d0b1536029c04a809314ae025c42a88591d061f6434b8fcb0b3a451445b809112b20fd4436c7bf129a465a34bc03910f221b458b4039816e02cc10d871b0d2e1b0c58b820915e600e43048b0f0d362044436ca21194a289234bc20915e600e42f98af70c122c3c3038aef0c162b7c05b80b304361c6c34d8a9b014e02540498a57012e3f2c372859d102228a45108d2519ca17646fc85d51fb6042c088810f160e124c34b824504be2b8c1b7804d050a0a1c1888d9117fe45fc10c88888d2f082457980390be602dc059821b0e36025c04986e515ee02547e5859d0d3618245878811144233942ea848b0c0e2bbc6fc8b070bb2042c3b7886d06c9086e1048af30ce61a5a104c21b041202dc05980950126025c2ca859715ee21347e585ff0d7e1c5a10dc209237e185c5878811144632cc726821b162e08248df8617161e17fc57b88ab1626185457788111442351c6728ca51452349476591bd0b522a6c05380950126295c04b91c70cce0e043df8e0311a2472457583fb1ea645fc45b87d91c3a215c40282f123aa176c24b84c5160e3d2c571836b050d475609880b3016201c4085811502be02e40834e4d841246fc30b8b0f04362c5c4088a2119ca32942ff8af71c9a473e42c91cd839617628e4ca57014e305c54d904b1ca2216435d8bfe9ea70fec7a951c784362c5c10491bf0bfe2bdc8e386b90d7647228e5c3ef10ad472610d8b170412185c58785ff15ee46f44558b13153602d40538a571022288c5108d0b194a212416983bf1972380c45b8e5115d60fec7e051c79156) (ReplayFast.packedGroup 6 0x17a272ec7db16bd396e7058b5a9c03078c7004e578f4e2d7a0e4c6390c6607247394e558f4a2d7a094c1290131393e0758b4e9c7b096c6ef4e3b94ce1bd2718c19121c5388e0268cb49c2f096414e4e158bfa17a2709c2670ed138464d08a4510bd382e3db8b629c1315ac0524e018d8245fa6bec0770d3135ce3db8b7099db034c0c44cb7970e119476243a1800e006c1d04cada2e22d72291c523172a194c5d94c5b8aba14dc2c74c49a2d23a3260fc25b06b9303e003801d003e006c506448789da13bc29e8486962f077c61e4b1388ae13b2587c7b7174d2c1e02a82a096070c2404b4aff825a17aa04bc007012d0fe61fc8bd28feb201c7ee400984d600223f9c369183d1e6e2cb879a84170db4105403390a200ca032c32900c91a4e3f980a30fe91a3e34780790d252bde2cb8c0e9317402c4c54af3888a4042004c8510011266602189988f370c7c3cd4033865200ca577c02f21850196428806495d7010472b4ae38f9241d256fc31f1cb9276e0558ebe938b2a1483249378e52388a399c0af0e651d4602187508fd31fa43b7492586fe32b2400c5f31001233621f892485930b244664747860233b210dc5650435084610891648a5b1e9c5eb451b89da157c2784463800e007400d801f13890fe63d28be082c324dc05340b581a643ba053c0070036007c00e8a36814b001c6be4097803a43ca04acb9f17d244f45d74093847e1d22038c8e5135900e61c48a6e800f00e40538b0f1ce22c0c0038aef15c6025c04a8093014a45fc3be833b1d5a21f458b80091db22c4a01cce711606001c57780a7161e3b54579877d00722bfc1cc8e9315ee16540388b17067647fc43e8b0716261f44058c65d2405029e0038aef1ce22c0c0538ae30f0202c44ed8af28167329471040b1814e2b8c01c8aff01622c4c04b8095012647fc1bf8b071caa2c5c3e88dd3236102c601c8aff0cba20445118d0b012e025404980a522fe3aac5758e4b1c01029e052826b101e00e403883f915d63a6477240a588c62c3c0b080b515c60dbc56f83671ce22c0c2968af70a36029411a8e111c162bcc05985950216470a052c0b102c202d41b3800715de39c45818095014a11cc053877304d21d1c6248b168e8f118c5878e711606001c5778773160e02d4571852d15ee146c75140b39ce22c0c0038aef0ee62c1c2318b0f016a2b8c2968af70a3636447518b168163118c5878161016a2b8c1b78adf06ce02cc058811d1c9d02d60b08367000e2bbc7388b03016a02c411d8781054114b62318b0f02c2001c577836f15be180c736446382c20d9c7388b03000e2bbc3be8e9315ee316c58987471346339428d8e711606001c5778ed515e605841b38e9315ee16543be803915fe209462d8877162643dc58b865d0216328c29641619ce22c0c0038aef00722bfc0b08ed518b61df41c78af316263a4c57b87470b2a268c6528ce508c6175465b848b0ece20943e388771c7932de7388b03000e2bbc0b0838f1d262bdc62d8b130efa1d1c4d18ce51daa2bcc23190f702161d1411a8e09012a09a462e44639ce22c0c0038aef02c20e3c749851b15ed05860b08b0f1032288c5148c31144232942318d0b196e2bcc01c8aff016a02cc1bb84031caa10bc8178b12996f05845878e711606001c5778819145230c45108ca508c61dcc3c0809508fe1d2411a826919630ddc624c40306b9118e7388b03000e2bbc3b98b0f0126025404b803915fe2c1c58b87d11ba63f2c2318757161709141bb861fa3960d72231cf07160d0586587800715de39c4581803916162bdc6588b1702c2029c23f847315e6312430f8595014a0e3440a823519c6118a658cb0f16162bdc4178b1319b61d1a624cb0f15e62bdc01c8aff016602c40b088150c3e28841c680f119ca48040af4b0b9ce22c0c3a28235000e2bbc3a18473014a24440038aef1ce22c0c1bb812b14b236448d083ef162e12b415285f10f8e206434d8ca710b5276e7388b03000e32da3a3c00715de39c4581874313b611fc57944639ce22c0c3a38463069d276e7388b0300722bfc426c65d1e5a38e230dc021046a3cea28dc0391c2a2bfa0dec0d700eb0df41a640719c623a12003c00700ea12fc4ed848318922c5c30d84571ce22c0c01c8aff012a024c04b858100e22c2c3e587a7162621f477688331efe40ac7e58ae315be1a8442d8cb1205901c66248097012a01c458b8b070fa200e457f8581012620f44188fcb162601ce350885514963acc52b4071800e01d425f89db090639c4581861b012a01cc04b87710e8a01c4010883f037a0aec41e87c70a361e8a0decd731d8101c67388b030ee2213403880a5046a06f42fb8f2310520e6c0814d7380722bfc2c08c49000e01d425f89db09062c5c30d884d012a024c04b883d1f961b8432691f315ee38846b9914a93b700e457f8e711606001c23c8af318922c5c30d8457012a024c04b89db10fa2c4c2c0865d0f4e2c2c41e8fcb0b2e41fc52b49db804a31247388b030c36001c04a8073012e276c70987fb0ee220943a2838f1a3a08fa709c451004a02540398eee93b700e457f861b0b0239c45818007089e312422b8095012e1fe48188b071c261324269849715ee2acc7bf89db15bd384e5858979194a47647864e0b9ce21d145814c499d5a186e30d8c49105e186e30d8b169537)))) (q (q (ReplayFast.packedGroup 6 0x20e496d92e3143a0e0c03d92e10d361b44360883d057e085412288330efa1dfc959834b01d62d9c5b58b7316ea4b9457152b3a56e0fbc1f6921101ae4acc42c8a47134e4bac2da92ef8f4e4bb62ca8baaa5d72e6c8db8b98a5674acc5d852e390824b4c41c92db07de115c97186d10d8220f441992a6a5d347f4973c37706954b965b5859516d14b66012848322ca4b62971d2db25c302840128021107a1914349818900f2120c26b84df0ae14b7e01280210c8a062403c848325bb138426b85e8a5b71d040518025107a1dcc132848325b3085403d82bea5af2fa45f091b717b54b5643e9290a5a720f4968c83325214a6e94d8b96a59f2f3c5d38bcd170a125c49b52cd871a2722965cbdf17a21eb45f252c9979e1f6c5e652c7956e2fa2962c34b06a24b0e1bd8104a58329fc95bd2b717194afe5f48baf0d4e2f2295ec7b7253b4a745d352bb97861a9c5d452b98eb62e2424b8baaa56f2fa45d78be117922f6c95ac8bd1f754ace5e58b8f17422f7432e8bf0a5631e9c59652af979e46dc5e652ad8f4a2f5a78fcf1f179e1ca45e652a5a54a2ec2955c81104f14a9e9538be917ca2ebc5f08bc910224aa66538ddaa54f44dc13c8811144628846598ca5254a215c6c78a9ea54b2f2c5418ba0a5472eb43538bc6a5430c6c170529f9b12216294ec6a717814a6e32e8bc0a5330d2c1a8839102094a5e3918c36a52b3dac5cb52939cae2d8a948ca7f07f14a3e5e887b717c927063db89c087db01e403d83eca5074a0c51a528d84760e2c1a947df84961f7c3ab528b907a2efa4f1c01d13c54a2629e85410e3d31263948c48a50f0c641ff8436806b00d42e452859c7216c42cb8ba28a6f11bc275853708a9480603e91fd2401385e1168e16a507327440b52818a8247f293fc32712c549f611d87750e8949ee11b8352a4f317a42f584b502460e82453c8a7009d3bce07f8ef2a4ef1dd43b4502782e6409a6f5cdeb09d5497636c86d7012d4946437925d06ca48c4913486b8db21b5c435886724a2029a93acb310ebe2f22939c7a716e94946133836524a2179c565527186b61dba937c8e702f549b6092838106c549ae2fa8e6c8207171c52d8102a4d317240a885c2a4cf40e45d34869a17e49442068869245a1dba932c3190535317e12f8c5ea4c704841b15261a1de2e9a92fc4b300954976096920ea4a342fc1b28ebf241e494402350bf881e42fa92dc12d08020d9291cc4b508020ffc91c5259809a3e8a92bc7a717d149565ea92538f6e2fa2928c4b30edd493e38f86c70b1949361bf8cf8a4972c5c89d52499e0a17d42b08aa2a48f41543a08eb0a48b05ac06a49e38036007c4f1524384ca389c3b7856f24863d1c0f083a1060a08d43c652438ade078c185801ca48348f45f1523f86360afa91ec7a517a948ee20080a506ee0ffc1d08360a473007491652378fda1fac1d05235921222ba919c7a7168d48c636c812d0eca17c2917c3791e9548b625984b50036012a915c265003a1fbc63b4027803e006c00e8026a45317c425a80a69f4b099c04b87ef1f49489e13390650be1489628385710a7a1152911c52d17b53dd61d0812b04c23dd402349078f6e2f6a114c9070f7e08a260fc379183d488603e84810b85487e03c81ad0b1a1c5a90ecf3b020a01dc1204d5f86de013440c8d5f0289486e1b7804d18d148663b4826702c1485e16d831ca42b44dc5d752138c163b642e25211846a0d3a907c7ef0fe20e82905c23d0e9135de6bb86f6a40b16546c347e385f60c723f0c7e30fc1480e1c08d9492a316544a88810a40303ec1a64d858c2a33ec09290ab1e72361405251ff8ca618e28fec3e107be01f28f9c0fd00f947663c1860d23930e1c41451c384ae012283fc64908ca41fc71a51c184be478216cc2d9057d46fe20691bd84ce0d728dbc7db1dce2afa83dc22d069525363b4907b0ed5083611a8748816f288c5108d0b194a394405b894d0fae08324a6c3f30f7e253445b9196816f28846528e511446342c3df885918fa1adc45b8bff016e465a8dac05709d146c61f48350a32b1ca45fd51718ede1da43b984b6a2cb099412b878aa26f1e9c5d5513587ae0f5403e51098ee60582879c4f7121d43be3db8baea1870fec1ae50a9892e1ac45c05075978e19245dd4007800e46521edc00707b500560038014931f001c4c74a77800e29da2d7c0070b5d41960039134a093001c89b401d800e007200dc0070035007e003801e8d1b001c3464f3f800e3cfa668c00719a1311e0038c46987f001c61f4057800e015a02cc00700b130f60038c3c80fb001c03e502f85a60f3a808c59517f53f765de903f17d13c66003867f0cf601f2786c1af13913c1e41790a89ddf0e148554d39800e007c69c4eed8ad615bc714471d8e321c7429f858c9dcb319c81f4edb902228ac7598a21194a288c68586a70b2a19747108fa10dea37dc22e8859201a0bd44ed44e7800e1ddc27584e70c32015a4dec007003e26f258bc00706c21dac58b87688aeb12542ba84d09db3001c340868500f93b5642e8e7914693b16003801d0036007c4dd430386060aea760c2d3182d22f66188a49223505be3538e4681bf305c44480df02de22f262fc77b18bd3afe09583649d5b08bc1824e99813e028c25b8e85804604ba676c1db19d939ce23284c89ce31dcc3b44e6d8952) (ReplayFast.packedGroup 6 0x4a3633e86730b76170423f87410c8e0fbc946878b1f3a4c049a490b726464aaa9a4c64126014a363ba867d0ce61d042a083ef002a4bc2734cbe1171a2ebc7dd8bda89c747f49464107a5a61d040ee859109f2138c26b84df0ee61e0441c8833020d10465b492e51d75041e2a08411036a1a6497481070212033c0fc8e6888231a4c1ff840108214d0e5b48ba100662d4a320d34b1022288c99b8d0b195a3aac9a487368823190420885711d8a45fc01989e2a67b06dc1a84cdb99b638e298ec37b069d27863d389e0a61f35cc5bc530990224a3a979d1fd06a54a4e8fe834ca48b45ac5e44eed90fa2aca47fc811173a38e45d642ef973e2ebc8dd8be483bb20f442081dc845739e482e41dd90663bb496887410456100c177847f090223fc0ee49df8c124ad247fc77107fe005416392b50bee4c4c98841dda5a20bbc1158403090211fc23c8eed0e820fbc1ff801503ba1a6c47f9293264e4aac99188590d82291c00d8463004e39dc4f08fbb13bd23fe1ff83ef0eea4cac36092f083bb1d04240801507fe11fc23c8eed07de4bcc922932725564c8c0ee860b269620445108d4f266e329465680c111fd4aae5f18b8f17ba27c45d852458c4e42e49889343269616fc04e92ab02564912979c741090200541ff84791dda0fbc31387752656027497881dd0b7e4cf40b5864501aa15a42b29270a5e34ce44fe80eb10222dd45bc87cb266d00561bb80150695030682e8b73063e0f1406052a7909219747b74e01948e353c408930093fb1cdc5f442ef87fe100c77692d10e8208ac17787710efe1df4134853913fa4a9c9788e0125694bc61c18c5d069648241a7841502a227b2953c3ff0d7e1b44607923b263927f63b8877f04d21a4c1c1877d0e82191497a834f13fa4ad44408c8f0c2e4c224fec64526864c3c2fe91a119da179403c855d8b2615c2177c3ff08063bb4968874107de115c177869b25264bc497992a70f024c9c408855d14422f844fe8be8a54f0fbc9538e018d8238044f1933f80663b12979c77526724cac36080eb10224bcc5bc532b8ff2029a979ca2314424cdc6598ca50f8e4cfc36080a6a5e31a6c1f78377069e035c980855d173e2ebc2ca90fca5271a6c1ff83ef0da2006c6078d390abb4cac40842ef88063bb4968874107de189c9a09293269e1574322816b25e21e0499392ab05dd4bc61f784570f164a9c27084df25e115761f784571e3a157429c84e125e54d3e31387730eea14e4322816b26794cc69988b78a67b4ccc13c933d1022288c4a4915518ea3cd49a6c7cb16e945568aa8b64a67f4a94075932f1b1e2dba949d2d10e823bb4115934107fe100c1f7933f25ba1e2c1bf929302d6191429cc53908a2120a949c6272526358c955934b97d22f6c5f28b6316620db46ad52aba6964aaa987c5eb261e17a29a5ca23266e25246568c751e6a4d263e88b72a527189c94993470be20d84245824526922f845ed8be51022327427a5349a556288c5148949186231d479a8b75126e2dca9a3c1250256011c312844f0bd14d166768644a6870e846b085f0a6834ba41bb8539069e4bd4322533f9dda1d041f78775245a17c41ad8357024a1dbc99487c726664cf699b933b90224ce65bb8be700662d8299bca21194a215c39b5335a3fa0d42999cb7917d24cc60198b62a65f2dac0198b54a65b2f8c5c78bb117ba125c2ca87290f923bd2995ca21194a216439b53299d620d82993cbe717be2e2c5d68bd920ba125c73c8936a64b469c52e4eed81423c7477653239b1248fa990c5fd263f4bdc98ed3192637395c0199272a63303ac5bd4c93992629a20eec1dd262e3c742ae92f0a62f4c5c3224e5d9cba2d7298bd2f50b894c561bb8a26a6271b4400f801b15854c462f585e907424c3e09584af00954c3626b84b6a6170e1c41341dd8142077225bc44f096d4c261b080d3025d4c1e5f087db17b527064e08a0ca60b2dd4981c7a516e14bd606892f4a60309e45f252ff89be14f424450dd8d364a7a118c23105c108ae11581dd21b90bbe5c68be117b627c45d741dd83c6077417742b98572085291fc85910ae1f4495d50dd87fe0072776c1e303ba191228bc40f081a0072115c8410a2e20e486e84e109c6135c23f847b107a028c05080211066171497a8eed25fa48fc36886c1045647ca91fc5c525fa20cc2f4822b0f0e0b1c8f9d2f701d635ca115c02104ae0dfc1b0923f045647cc09752fda5d20404118807c9ddb38a477685690c894bd60d38188a1bb210405188390a2e4bd43a0848125d20afc86e86d10d8220f40a692b58efe4ad286ec83d01460afc86e814d0efe0b1c95ac0eb16ce2dec5b58b7316ea4ad45b752fb96ba2d545ac8b65117a2b8a0a6c78b22ca4be41bf836100b205340ab85c4a1bb028c15f90b900b2437497cc78b22ca0dfc91fc215247e0a6a97bc0eb16f10afe05180a1004220f413282151dda0afc03b81890c8a15942b48e28a5eb02844208839004a008424280790a720624322883d10661b443608eed258131d618f8c7495c72d745aa8b5f1f762d4228bc02507de115c969874115c614242b285170aba159c50e848309c21dcc41c85e910664bce95392f18e2a106c38b4f8d9f1a2e6a971c7a717c943f687e8810a5c31ca43ab52db97361ca45cc52b38f4e2f12571d2d30e822104051802508ae)) (q (ReplayFast.packedGroup 6 0x16442e0867310720afc41c92d3019a00543b985910ce617043ba84f90a82191c3a08457266a03ac98c8b67166e2dbc5a790470b023a04514869b0d4e36745b5888509910afe5bb933501d50a662458936819b0334083c83d2601033641c801509f2191c96980c108ae03342c8878b0cfe3c64339826b058a220c083831b05320efc0ee8b7915aa2c445f48bdb17922e343e88e810b021aac3568811145228847658ca5100a39447a84299853210c41cb81fb159e02846e3805b0bdd041e4418811144628a418d8d0b1b3a0afc725837f0861033627c85410c8e1d0422b84d708fe1e0418281070bd21a6c35f80eb26322cdc5b98b4f0fa20332083c4d709f2150408385e8860b4ba47a09342857f2f6c5d78bc91d922e3200ac83300290626855920882bb1f6c64e8cd482af2f845d58bc515062e6a0a6c56b00b504264088c8d2059029e98d9332802b042441e883925a61d04060801502ae029c3c5815d06fe296452190d90299057629c848300f21e2c4fe9301264e3f02053c741018205740958047057e3c749958305014e179c2f2931725bd05769aa904906c9055e27084d70ee64b749a983670d3627f4993908d2601005641c883d25a61d04060818902ba1dd489c8e0109020dfc00a92d92386171495588830c46055408e8157250e4be452152ab88ae189c6ef8245260220445148c311cd22b8c92183c50f7e4aaa96cc0c105220572955c5a90dce182c4088a23145228ac6858d651b3a30c46ae82511cd22b8c424853524864aac1b692b0a5574c949bf524396ea2afc5b951bb86ce4232700d139264e14e42418079052233b4322869b1c0221527e0cea10d364cf20aec1891072042441e92d30e8203040ae8481002a10aa216cb7500662d7a069c0d3008d10ae99982e1a63627f2161cc65141d05763c5845702ba06941bb8cf126820d3c371856b24864da20d2d3432666459c075865d16dd0576241853d00f214e43c5815d19da191434d86c1261a4cac133876f0f8e0d741b38377267242344fe415d80f64d540ae8cf126560c741f686c11f820d7c310842b0e2d05769aa932b0d821c5438d835f02ba18820c4c839021220f4969874108ae11fc3b9878108fa1a4c974934326664ce499d8d0f144246ec652865d0e6e4c9c42a869b031203ac5b7418989be135c27080c105864d4432287170ae206240d2842b084a10b400d80d300fa0d8c18082e08587137c2708f1d0146159c9a8871703ee07e42158425085a01f417082c30042084c0978362a1372de45b7865d16d1042641e80a11e3a061c06082910211061e0f0909a821320f406092d31072042423f84810e821e2c00a818724b61b5409687630be1061e3c580a1013e1fe478e930d26724d7c4fe8187024e19141af869b0d8a0d9c84680eb26994a8e9518be6a2734aac5f3509b83b619127ded1391741042604f874102121e0496c8099024e0a42084c09f0e823ef424192d900f2026479c8187024e035467881089f7b1d0427084df08fa3ef4974931e8533426c14c8434a7032dbc3538b6aa6ff3e4c8924fbd8d8a3ef29bec3b3038e05f29bdc2cf10090ac61dc83b505da0ac29bccb6b15963aaa9bbc4970eb54dd66488a6494870dfc5215373851e10ba0c4c18900f20694241937189c2137c38b536f97322e446fc8b7ca6db2f1427a8bc29c7f204471f90f6a6d7402c57e4acb974a19745c84a37a1fa067c75d40a7814e2b2c51b5369819e011a9b3c83d25214d9632e8bc2a6c72ebc5cf8b631a522cc29b0c2370695470e1488ddf019e470a9afce29146d4d761e283b8958717b40678ac2a6b74bd41a85359975e2f6c6fc8b8c84c30d7c1ae804704c20e829abc3a106bd4d561338364a6a71b4436a85ed14b20e8486c8ac2a5934b2c78f8811145228846a78d9d194a094442c8855259230dc01782d1260e1eb45668b7517562f5c5e290bd1e06412a9a8c4e109be1c529a5d2fd01f2011a99ec64519da0a4299bc22316c54c9e3e887cb17ad4c865c4902d16594c4e5d586a7178944068808ba6a5e3007498940c1908220f40604f41a376343e9978bb089f316ec27c49ab96ee3aac5b041dd9a1e2042060c1dd0c7e030247fcb4d16ca03bc59948e98c8249ca1abcb9f0b2a2eba083c6bf251a1a62060d2d30e82077432383ef08ae041c011802508a2113c2398479107220cc1ab87710efe23a447f933326861cdc9978e391346269c6528c4f14722b8c32080c116e923fe99085e891d3191c1f7928d06fa4b14904834f077e22fc06b88e910922f845cf8b8d175e2f6c5f487db092e16547a08c4891d328e451989a7194a16e45cd933d17410d5e41988390e82150432383ef08ae23fc4d5878b06ae4c9c4748411269619067558e5686af20e434988330c8e0fbc2f485f103be4d1c1ab835b024a1c2402c86410ae20a6c17e8d3893571dd422b864722ce4ccc1f789ab25e1459e99c89fd08224cbc01991bb16a526ae1f784571ac617c41ad9167266e2ddc5b083c513554cde99b88109e774d1c2f848ff8c8e4a3434c92c511fe358c2f883571e7523fe1778e4b1472269c6a788fea69f393408249ab973a2ddc5a48b2f16c2039c1b4831f13554d2e5cf91bb175d4cf682e8b98a51b06d499e4107a5a607742a081070ce619f441c928d0e8200549a4c77f263d4c8e5ba87a716f1) (q (ReplayFast.packedGroup 6 0x4d9619990fca6bf0dfc9add1e714b2290a9aacb6b063e2d529a9cb6f063e2d629a8cb7f0d4e2e0a9a7c0af01561bea9a6c10b048a44329a4c0af01522bd424b84d0a68f0ccc2da4a9b8f862a6a47dc66711f5383e2dc85b101d2383a208c6ab0d5a277454d8e030822215a9a0c23723e94cf65b78eab16b14cee1cb81f908714cde80686f6a65b1f9424d8754856f09141ae4231856e08c269cc5191a714cae8008b4e937b006c4de51278e9e1752173d1fd08650a06893885705ce0bc4140531b8216050a98bc3770952129491d8a5904c14c4e02180410eb13bfe1e68efea61b181c2c852ff8cce32e442452f990662f6a223c5550b9e111c24e52cb906a2dd2921c96d08d1029e41e8833014e27f2516c10b028d029e419883d260220440538015107a28846528ec907de377c14687488ea332944e640a7802a20cc420883d014e0ddc905878b0ea2397c6de8f191106445494688111442329476483ef19e20d7409787e320d11d464198841107a029c4088377264e28a45108c31194a3b244e683ef19e20d7408582452486488c5148ecb19d20fc46188a2d09ea1d5c3ad8acd15122f845cd880710121cac39687510f7e1ef406f52c9a4760d7a963c36f16594b0e02681cca5830fbc6c48ec8a51b03e42e452698cce19947015201823a011a8ebc72b0ea93eb66b28bf518a107360e68fac87670f1418f83b2a2db0dac1b78b1aa2cf092c8eb4fad8386051a79dc6bb10bd3bd61b481449d934c9c42b4e15971a125c5d74d7d89e61e8269cc4a508a933862458e8c98233a345f0470b871a480234cc01b1a71164633985c282b7056c93483608913170c2e480ff0c4510463f388b687db1f6c77a42ef8a26007a0c0c07b1af903060c08541002a03043b884890cfa4d9a0c3c7712521030641c8833002a061c0c0883d1082164494880230a82191c22b87410eea11e40609167251a47f49a793348183113c2f484790eea1d042a089fd014e030494685ff0d31030623c87730e8215048ce9334802b20cc9b3883310720bbc3bf81810a82005442083ed004a1d04060883d08221a644408383191e0d7438690a304d1104633c928d26910bbe419884107da11cc22780250e8200540c381810a82191c0608457107a1e2c385930105de30442084c139e724d5a608c81125d2288c68586408e1717c42f493470a8219e4386870b00fa0c6c1bf843691fb2e542c08b7c8c7f4b843ad84971711005641c8015030219cc33e81870a8218fc47e88cb107a21042c8847125812b2e1be8a268cff1c8466a4015907206042dd81870a82005431f88fd0bd1057602580470bdd00560c086730cfa115c31f883d10824b1c00a8471259605744088a2918624b3c3e087ad26264b2231fc4791d9112263b887770911137e5b38b6f16d22fc45b941a5886a2074217418998222f020c3c63f030303047648023004a11442278181107a20cc0c48645108220e40d284df25221144011874126924c340c38d2689bf463c6098e1509be14f42c692ff01461dc43bf826906ca0d741c4867e831320e44208ec9107a06040608acb0146027c0d28ce10dc64a443a087710efe4d241be818899c34a440d2874108e611dc35f869b19c247f470f4ce18ee213844e68a471cee1dfc9978ae3268600cc2ca8b671c8e2dca565cacb1e7633849484f3b8da21b5400f4ce1804a1dfc3b8826908e6235c95a4acf8ade1fe2565c6c10d8a007a310cacf1789069623c929083033b240608fad107a20cc0c0847325210606419883d2522188422888391066009441e88410c8a008c22784570e8211e423b8f3b030206943ba8aca830347f49868351069606049614621804611448c79371107a4b44228883d10821914011918f089e11e423b916d25f202840c3858d19c21c5c79c8620a5f31dd4419874110724c34215516d8c8a463c3c592f922da1e2c1bf93731bbd4c368b6935aa5f3061c1484fad90662104764883d252220f441c869b0e8211dc97c87750d363eb297cc9fd260236244e64fad93fa4ba499d8fad08594bce5a9822316754bae62a824ea5bf16546fc4ecf9d9e215245ecba717aa4b3c45e8bc0a5b32f5c5f18b8917562f1499392ab917a33528e1c56b0ade1dba131c2b904c60072823cb8902de2f127e1c69b21193f0699b8b4a9e831f2c5f44ec990821642700c3d32599371e1a8815b069505765f28be917b62ebc5f08b8d10221ca40ae4acf8cba2e6a15cc2b900392b2e98092b71022288c65987a702ad287687e8b9e8b2320cc2c849df81d622ae981842c8cff061c0974591a6ce0fb641983ec89c34cb45d043ed802a1d0441c83ed090213842e085910cfd22163e8875a8cff19cc41e93488b230e3c97944e187da005441c80c109c220f433f85c50efa1dc41638383256a0d7c52c90ab0b2204b47e186450da2098233fc77d0ee217dc4ef45918436190c46544e187da12043a092e887db00543be87411072030450e85910a7201e403d883d09c20fb43be877f0ee20e0c1ae835f0fc633b421784310c8a220495a90ab159d13863be85910efe1dc43a0838f0312138490444f98c2e3112270c38f069e349c46b8f39021605441229341188a1a6c4fe92b725d644dc45589cc89af0e0c7854305819a2e6215fcacb175d03369b28bda802b20cc00a854125a61d0406687730eea) (ReplayFast.packedGroup 6 0xafc5b58af515722e945aa937917620c7c1e287d1147228cc51e8009134e24e473b8ca51d6648fc6b388551ca211742a688b71d4e25044948305026200e41ba8b7f21ce16044ed86fa860b2ae453a8b910c3a2c8c25f80e71bf60d0c4038447229207fc3ae416f81be4d9c19d887711024f7c01c830516ba2d4c5ac8b6516a216540b7430581be4d9c19d888110ee4f7c01c93f1060a2dbc84d93c2860b411c1828bc3257624745c35047a7d620f482353f7863e16547558ca3147248fc71090bd134e264453e8ac115fa1534611872b0e5a2222823c5950f4e411a9f8d3ed16f54fae9f88b68a7bf037c19d887711024fac5a98b5916ca2c6c8ab865d0d4e4f7a9f5c0df067621dc44093eb16e62da45b7909b25ca2dec58e86a71bf61f4466353eb81be4d9c19d887711024fc49f6883d27d54fd620c829ea7d74fac9f9c305113e2caa9f5c595063e4fac44f86218f4e188244fc89f1d554fae59393eb16594fc61e28b99172a2e8435387d110aa291468593ef907a4a9a9f6cbcb17422d9432e8eab1472269c79692a4a7d71a9c83e53e99e3a1d0a508c8a114214f9e1ce8a6ea7cb220486f53e391020cea82dc8810c2e416a660c36919814f865f48baf257e4b729efc8c71c414f763e38e20a7b703440d38104a7b318148f853d7907a2dd29eac80b185e0d3206fc83301bd4f4e09591a0a7a303ac5b953cf80662f529e6c7a508594f2e3bf803281bf037c9e4cbdb107a14b2170ca091009037e41c939926ce1dfc06f933301be4e649b3877f107a0b829e3c83d13f94f16394916885870b0c2685169a2d233529e1c6a709bd4e6e3db92d980662d6a946c7d117d13c2e3e88bd49b7b4e6c5984a2f871e3c2a208d3270f922f8a06fc0df2732104400a877f24163c642e18611251a4644106837d234222f40974411a732037c41c837d0182104430691d91b7a170c2e38a2f0cf64bf48d088bd025e4c5c46548bd813e100413488d6882320f406088bf0f12104445e92b6917f19cc30485c28823104445ed3892321104678f88bd0f5a4b6206fc839107a10445f0872917d21f449cc93670efe2d2c3be8b8d01be00541be88bf276a2cc430d823d009a46840958a0d18a62f242c0881f09164f0a208d39901be20f462989fd107a4e649b3877d13724e649b3877d0efe20f41be80df264e22fc30d91a10256011c9da823d002a1e9c45f8b7515122b345848b47178a2cb47f7804d0f7e1ef49e1848b09a225ec4bc8d0b194a104442a53c386fa17a422a881b0a26143491d807d23fa06bc219481f903e1d5206fc83d27324d9c3be80df173e2ebc5c68be917c239a42ca849713f226542ed810b2781037e41e939926ce1dfc3be80150e6e037c4dcc7a71711037e1be93270f7e1e9c3de874916ea2a245668b09168e2e6c5d5823525de125c09f91a10216176c4da89b912ae30c4523827d19aa215c404872b01be15329dfc9fd0f4e4efa9e0cc5d1a4e09141f7822b09e94efe96c8bab100e411a9dac37d27694ef69b48a26a77711945c74e0d842e38329dcc83d14fd27b630b89ec855f11941a6834b01ae085c15753b7841e0122130d23b04c14ed645f9208a76719cc30480c10b8526760858d2716c50ade81982b71339397672e8b64a7630b6c16f8434a75f125c62453ad863e31229d5c72b111943d687a8baca7532dcc5b38b751f762daa7cec23b1f394e9e09683a0a74b15b42b4845501391fde050809f0fed4e8e5b98b6716d627c45ba53a18e5611aa9cfd37916a90a469ab812105214a4e1c59292a73b0c6c217539b973e2ebc6fe8b62a73320e40295397880a21ba9cad17f078a3b129c9cb0526922bb29c7d38f17094e463108be0a71f2f345cb92df174d047e08f8046a69b0efc1ec833f063e2dea986c7b91c06447c1a090350e7a16d24c5c98b21ed34de3ea87fd1a6e2ffa707c7b91c1d4b762ca8f4ca4cb1e945965077969e0db458e4f4da00e41c248ac10b02cd223e3d28b7485370b7c16e829a8f0f03f444540539066014a053c23725d1014e0539255014e4a3c4478053179a1f443c3929d1d411e1e0538053251e1e143c3881117a62f343e88a21194a215442b869b07de1e9c1bf9265179e4b7469c4053911e029c947805310221edc5ed92bf20ed22a67a6885c80a7223c053928f0f0a1e1c98688110b9a24540298a21194a38cc3db902080a712fc48387210fa21edc5e48b3116c61aac356836d181a4a0c5118a29144228ac6188ca51aba369c4f48b1115aa09ac42b82f11e9a3a9c454892900a612742238145087a2684199873ea61b029c3c387850c061edc85b81250da21b544928c0e922b241c6c4838b0fa220445148c3112294a06779938725024b32447c88f014e2f4c8bcc7a722f1499652c91e71381223e48380a7251e223c7514f4d87de4d32447c0a70f0a4c34053928f111e204212ac25524c9223e7a687b70fa22c4456a8721014e1e143c3826b144628a45108c31194a369c6cb848b0aaa223c34d8fb2911f43bc2ca86bb10ae26841788207111d4c3600a930ca71b241c5e641af835a06bc1a6538b89e6150a71ec3ff1c794e261c58f1907be4d829c3c60f235149fe81a927f110d4e162458da2a7070c7c4b151b58e0607e48da537f87ca213a48fc01f123d4dce89a83fd0869431e4f48d65218e26829b8c0210209))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x392e01c8b8e8cbf197c71dc1eb0de9361e30c878323e1230e46189d693670e3c4408e6b24760d7438190a326ad1b0e0b786c30d362d745aa8b5316ca455c42a8a4712ae4b7c09d8b50909b184c50b42b78efe2442058c0b1173a2eb45ec8bc70b2a20e45f3805325460adc3908bd110662f9432e82bf194626c48938854856f02c441c8be7175a0adc5b08bc710662e742ca8bd917ca19741bb87b3148a411c8af42bf99662132058c83327920adc15f88330e52408441c80b0857f0afc3cec83327910afe15f8833107205bc34d80b117922fa49468855148e255c73b80950216317412287568163392c41993b90f3a26cc3be80b09a47159c537c2110f450afe0b7869b169e2d545ac883916ca1f4442a8a47148a292c6858eb31066255c4d38b5316c60afc32e8e3a936720f49df92b693171edc5bc4905948e230e4ab913c8f6732cc685898b1341137e11d8eb0856f1ecc34d80cd173a2eb45ec8b770b2a0adc36286c10d861a645f387d1006621544928a47021626ca15bc0cd17b24f4c46180cd8f66033415b84df16e61ca49eb44df8d861a6c41993c909be241453788811efe00ca537c721100e2e9c7238b84920b220430988ff8066228e1cc87831059137e39491da856f1ecc06686c30d360adc97c8b99175216545b983c517ba0c7c4b18a33200e29145828a8515923d344248eff0f7e216429a9058856f1ecc06686c10d8a137c76292e516d604ec5b3849707060ffc15b44df90660c7c3d980cd0d861a6c19484df11462ebc2ca8993132a4b7c09d8b8c91470ca436286c10d861a6c26f88810f6e24144518a6f11fe2e9c3bf8d0e94df3e1c3be93ce91471edc451877f0f0623fc5d3490591021a6c82d88a3073220b4381861300b223fc0138319086e029414f48ff863e16546c38497248e2e3a451c3c5063e0ca40198fbd1a4623fa26fc88109833d7c7bf9342819b1ecc26f883311462ea45cc8bc316e6201c34d8329019a2f6c41c93d127e63ba47558f7114722e1c4d38957150613042ea48a390121a6c39088391066228c5568b6b14d22da45b78b7b2136389474e48a390721a6c4828bb1175e1f444519378920b201c41c87210e520ca4075938f0e5a1cac404869b120a3dc4537877f149a4fb49cf9016949b201c8428be8920b241419480eb149a1dfc9cf8a9115aa2fa49468b311c8e21545238e25134e255c32d9363227a11ac0878feca73f0ca49f6865d0fa24fda9c7c69b172a2e843e88855148a342c9fd4a6f97a64a6c9c783c51f1e2122526cbd32536227c59444df89be2ea45cc8b731786293497c44df8f661a6c194883909be2ec43e88855148a342c9cf8833175d137e41c869b27fa4f849fc839b10662de484d8d7314de137a9fccb7b163a20cc5b7859521364fe29f0d3fd10721a6c419859527c229349238bcaa7c34a349f053fd90721a6c5b48b9517421f4442a8a451a1620cc9fdcb9f27df0f149f753f99bf6268c6528ce50706363c44d90f6949b16545264f718c3201543c18f2f0dc607840ec8f70a7e320dc5964d1b8f06346a9f5c59f0932361a3d9c16f17b24f4c419816f0f662f929efc31b04722c1a3d9c83d02de2e745bb831f175a16544c88a4712c628cc5ec8ad1161a2a345ef883917ce3bfc82e90bd0f6a1ecc82553d38e52457a461cb9d11862dda986c0e90cbe16ca923c7d11e9947fe07485b291872f1c5d68595149a230a8c6c5972319277e42889dea36b21448f951978ee2491a7bac7bf232d307e0968f7488a311448da4291983e0a42805c02127a5345e2cb91fe87bb0f7468b42f3a0160bca95ac7bb26194636016918ca25f34d489752478efa4ad283fc59520fd46d622792468feb010c3fa42a186ee0a82148c391052123461b488d09d071ae47414beb89362faa383c707236909861bb8260a43f06d490f400986520022126c72d0499492625492488fbf1ca43ef4d8586f6361271ac6491c69412613390488f0f182c3c344118e9a10429aec31f26b94a1e1bf9286a0cb099c83253c386ee370a8cec5c12339293618f865d149a3aaa583c397160d4ed6299846a849b1f541268756a0a71f4c5ff50478d4e3dea7a8c0bd056105be419816e8857122c8294305867e4e0c49a416f81be05bc18285fd10520df40b780df060a17f44148839070e20f42154305870605bc9b380df104a0c146a088290c0a3a4c02c82a1276a46849e9823d008e1d0c29c847723fa01f41a681a7084706d432242a1847647d421182a0860b05bc9b380df104a20a43028e9300b2005c41e89fd264e0c145bc8bdb15aa2c445e48b63171a4bdc5f0858100123d449708245053e3e2620c835c9ea34c9c6188e77149228244e68d671ca220149bd86ab1ea10c160b7936701be20f441486051be24acc939865d1cae23a41e2831f1472269c49c92b101ce0d0c7c485b882df037c0b783050ebb2204675430581be4d9c0b7838f1a82005c3ae8bdb17922fa495f928d10aa291c4ab809502160cec1828d268ebb1d74725c83d226d1d7606f93670eba02c66f8883d264e4acc2ca80b09317392c9ea475d81be05bc1c78017278d0c168d0841523ed0afe3df865d0d4e322c4ee898a82df037c19d8877110205bc5bc8bdb173e2ebc5b18be9257e0c7c2ca907d204105be06f9367067621dc1c188291102203c0b78ba91722) (ReplayFast.packedGroup 6 0x3fc148927b22b2371427680a700f913b623784e918b6115208dc12502350a461cb80fb02a307d47d8411b823613b43c193990f0205441cb805502420474877929301ae03ec0a58e3f05224adc7da84571ebe4a3c94c90fca56f16242c583a107fe51627dac055072e0544276811d21de4a4c07d814b1c7e1e0c3c0810b09d2122ca294e3f87c649ec9629369046e0a4c03e842f08de48ec2518fb485234a4c0a580fb01ae43bc08e811b09da1e0c9cc878102a2042c1cb80551c7e4adc201857323ce290c148945908de128c2745293a1de046c276878327321e040a8810b072e01547d893c303ce07e443950ef82a203fc2e392930a824e1a439d24510e62e445ce8b9313ef26bc81d4873a48a21cc5dd8bad20ea1a74721903a90e720445108ce510e643bc4088a2b1d6628846728a231966254481d848b177a148c54189f70df538fe7af928f24c23efc71f54539ebe4a3c4a89260a56f491495b8811144628846598ce5289e2e4481d8b92a89f4a64a2a85b2a56f2e745dd8bad20761bf471a52998b2e16545d1527b845a0f8c94c44ed824205441cb805509da49ec95b83a109460474a2752b7872e015495b44ed82a20e5c02a80f101f6052ca2e936928a613b425183a1256f0c6495b545d804a513aa29d36908de47f403e831b28a5046e0a8839700aa1dec6d8811b074212ac27785631b25046e3bd839700aa385c0a8811b03be07c404c8fb1094e03ec27784ed0a7a51668fe939d00f9515e25593098b0a13aa271c4e308fa31ca439cbb5178240ec5d34151a8ae0e5c0a881551f3a4c24a2c887328b720dc948442b8c921a742155459880610ca984d457107205447ce86030c1e185430c810b077e0f8c9848a231442342c6729459175e2f2481d8bbca8b3148c4245457872e05447ce86030c1e185430c810b28ae0d4c1df83e31ebe49149478811144628846858ce520520252a2bc10b0c3218540a8860f0c0608ec9e192611ebe491494788111442339404a913d03f9515629186491779514e14f835b085d5146051809f06320a7c052842ea4f70e5c02a8fb109de13b40fa853d23fa49ec03e544f808e513611682570539512e3f59290a893046c0f88f84a88f129c29b54459e96097c58b427586da0c8c13a442b944628845158cb319ca3acc71c90d30de2115c21554438dfa1762786c38f15b505a608083950c223c340b454418dce2ec47df8bf0a87f165c5df543d8f062442a1dcba1176237348c888291f220052a1cc83916d9014e41c80530182464406645e190721b442f093bea86f14c454b53bb97424eec5ea54358ef238ba978c2651c4e20741ae4cb7996e2f32934c01b25e13dd63df92691ee950ce9708be0a8631c8c82849e1803e2782a17c17d077150b611d874a85af0b5c15e542b84760e441a546a589361a927f6c2171fd949de12f9276a81b0484a06501d808600fc80e8ab88d4b1a945005429808600fc4a88ab8a84f119487e542588c2243aa11c7a5171130165ca8c05178137ae62d8dea93c3006c00e89e08a9300fc76341338cba16545118a211456353c6598ce51d663c0c7168a0121ee068c37886f50a9206fc09989daa84312dc3a1541f97222df47dd8b98a83b2f0c5ca8b8325be2e92a0dcbd31b1a2f6a7dbc3971f6d50660f48c3a8a6314c429586f0a82f129c22a541596ce2dc433f8b6aa827191c24454119ac21d0aa07c8b7155d4fae39593eaa81b0dec1af49b78c1626da516c48b098a28b2a05ca9d02bd502607f8352a63f47f498f540784661d129f4c40f014915962b293e89807300c00f4def9bde10ba45dc1f11175097612e9276a80b184432154038c220e545f680c11051228e30688a298f31df463c540190ee0cea9ffc7450e8608fc03d8482a497097c1c3924a904721ec41153fd8aca114c4d9521da43a289a9fdc743252137966f28854a7f3340c72c53f78ad615bc3b353f58f962e229f9d10317a94fb64d980a5187a1da29f0c04900961daa9e9c4ab09cd300e2588c02a79f21f468e53c996fe2e0c6ed8b889eaf3d5c03e52f1803e007497853bf8ed61d9c18487f8a73f1f2c5cd427f84fe2f2a9b9cb97174e2f5494e8a0093671dac58187668acb15a42b2876682df1da42b6876a819b178c06686bf108205ba362cd6f16611b0e3099126819b178c4078841019a05bc36086c513661b0a18bc31726e54d5e1a6807d035a10e298fc23d06a1190e1ce8fb88bc720e4058c83d25a202c48d5883d25a220cc41e80b1108205bc36a86d107064d5c805931f04c2457c2f185e71052190c00a8454a6af0e0c7dc8f7f0efe18142f18059124a4d5c04b93f4a71f039c1a1537995122b34584890ea5f32a045628b01121d4bc602580470be14166092838920b242aa95bc25b053d45465ed915117a534261df8d08a48f202c66051f181ce05222c7c4ef09da14f42c751db872a14128afd15f18b9475e3009126a2bf02946935127870e3d9a516ca2d0be1428e36886d525e108ae11589369b5304946d450858c02228a82cc0a506c1411e023804906c129ae5358848a0432f547858e20a02f269c6fe4d1f8b2a347a7fcc23d0e8920ae3be882a9fdb1d2406087448163203c42080b09ee30c847fc4f15812e0e8478a4499870e3ee210fc49923ad01464528e0300a2087c144475f892e1d7a762c457099d)) (q (ReplayFast.packedGroup 6 0x275c27b84fb11be25f4743897112ee23643d58c1703d605c4072816d0232050242dc6490b2e045c88294350e9a173442d8b8517aa2ca45a185810d42013472c89d713aa274c4be899f194a40b4268863308c211642a784a112e2261c761485b8c92165c08b885b08ca4a642d88b3319661a84885485ba20a19242cb8117171e1a8498486f1071e4c2c1f7885b148e29144d38d0b0b66035c962485b8ffa216a985c38f11ae33c41328f62a6131a845588aed0c92165c4eb89d513a6269c65285b10b66117c8c6d18d10a94b169e1834d171a4ade1df8f8aa53319242cb84650b0216c44d48cb31b3a27548168c27169905a643e8168a5271edc5de457b895a39f42bd8563277d3afe405836d067d3ab65fb84b304be1dd40b792771d7e4f847a38ead274d154657c8839162902f600780bd1a2e053c2a88500a4f7174c3af521d8fa24aac35388071c8d05a6308816928063bcc8d485410d294786304888aa31f0efc6f2515997d21a845de50ef96f621045df5075907e2eaa205c40b13612c5e1328b1706b93f3641f8bc49f7b2b4c5f44f85974a2ebc3268ba29ec7289c067921c9d8f23940a34e3b92fa40b2602cb95180a16c270dc6b11401385e7de88391b8b371494c8b909bd73e0c2da8dc7971a11945e94dc5a5323d8a6d5c0710291360e5f4928d10a935663e48ccd906e2f8262dc25b23c1310e4248529032640ba613c6a11cb122ee43e88ba9627191c8c84b07a6c201f2175c5f705d522ee2fb930a85d70bac621414d9ac2232a081c5c70206033c0118c43029a17b2454c7b9184d21ce5ea81d124a51b8e43d89ec88373a4420d90aa8ba725e467290d68a6f08f403e44ef8e86206c42744ed8efa07f2275c64f1c75138e21e849c89bb41d45ce44db972e2ed43248bc0890f148c5de8bc90c922e7a237c48b16250a463bc924a84ab38342da41f583c21b7208dc89712ee165487b85d51d8e003c24f40f19b262fdc2008c3c816311f482b4095973a41d494c85b28093012430782550162046c04a8055072e1dec6d8861503ea03c4a24801b09c63e142558deb05220a7c23783d30e8e121c3d19290890f015404a877b072e36c40fa80f12892006c2718255289511be1cb81f501e20d32148c421069907d612a81f5016201f404a839700aa1dec70b829108fa11bc4e0429184aa02541cb80550ef6385c63989c103ea02c403e8055012a1deca23425583ea02c403e8095072e01543bd8e170092095424380f122b2129c23784ea816302543bd90ee812b07d4024860f0236025405883971b8603c41f192c5051a3332058c09507c607d4024860f02360e5c02a829106360c6403e848701e249ec8ac80b11b8e0a2c2008362890f0e5c6e14291812a4f0c0fa8b07046e01f41cb8055053e02541f1804901e205649db9451052202c212ac3e30c2a137426c8c5b069a1154053c0f122b102561cb809501ae029c1a6415d973e2ebc5de86491ab102c6237801f09464c22053c09501ae046c1cb8f85082633c204acd2f014e012430786190c0618540588f5f251e4984922859510224e345118a29144232cc6188ca519ca16cc32e86eb17a62fa494680951152365a058c11b1b21029e02486030c1e185430c815d091602c47ce80a6845b204464e8da2814f029c41c8f5f251e498492288110b2a288c5108cb319ca16cc500865d257d02c6024815d09aa136c24586030c1e185430c839701e20564058942d04aa08b41a4804b0946007c053883911061004219429185160a4212ac6190c06183c30a839700aa0a7412280a710724a3c408938d145228846188ce51b464dca0aecd2f0092121c0ac86030c1e185430c811b00aa057412a8b071b220d244418e1a890f046c1cb8f8519e2104c1a641f582360e5c07d81f51f090a4620088ba84ab057418780a710723d7c9479261248a20442ca938d144628a487e8cb31d96115c2d984eb0cba15cc946880482bb4e6405340b1823601541cb815f063251441a48b06814f49146d5881114464a4c659944f1f99012608d839700aa05946e28fb701ae03fc07881e703e2029c371804904aa0574148848709da20e405893990b1d121e148804902363edc0f88055072e059407f877b24fa36c400f848689db163c3c087830ba50a4608d8fb700aa0e5c0b280f1009207c412a84ed009505762f784a502b90126371811b1b0613bc3718055072e046c0b280f101fe3edc1488dc510e620e4058939900920c6c03e85850a1213c42a0918e809313bc08d80551b8a0e5c0b280ff107202c49cc80f105220a7c583820f009208dc251853700f913be14880550ef612ac277858500fa43be11b831b160d21ce89380a702363edc0f38055072e059407f80d71b8a21cc48885d290e71e042e9c873248a36ac4088a2314424a4c6598ce5289e2e445c985d321a536ae5ce8bbb175a41d4a27869d1b551b8e053811b00aa0e5c0b280ff01ae1b8c797856b0ac21e043bd8783273213a422b90eea527288c5158cb31d66513c37a8523173d43be9478f5f21fa165c7dacbbd1c7f1edc5da46e380aa0e5c08d8fb703e209546e286dd09da1b8a12ac22d04aa0072371c055072e046c0b280f1009233ea36ec6dd10721b8a053c055072e046c0b280f101fe0a4493d91591f6e07c405384a309db249400f40a780aa0e5c08d816501e2) (ReplayFast.packedGroup 6 0x48ce41c80eb10822cda819d03320750b5659a836706da51ac43f8b4b10f22d340198b37107e48ca08ec42f28da01dc16a83bd10823ce4901811d031551ae58c81f9166a51ac21b843328d651be16e946d8fc60d72a35c40307f62d340198b36a8d33cfc367546783f2185438f54658e5a26841038758a8331bd4a0c86f0a8c71dcc9df4fd996aa3f64353883916c924164828ddaa8bb122ca2e4bf18d3a2fc2a30ca4712fa40b473ec45727f5163e08b83950835158e300877d1cfa12b415285630b1d517e3509092a8bb1f1c81844e19f7e1382717c77f1c5d03ee07d837b069951663508e3281eb03d404c46cf87c62702366c6cd0d9d5156085908ea89721f47bf54498a6e0d2aa23c43308720bf418e4a6f8efa3d5a367c6cf003512f63478543097a028c2b18a6e9c7738ec4eb52638ad6078400d518186f2511288fc38524c54206012894c990305bca10876a89df20cc5df859710fa32045e588310f2a20d45f18b8f16f60cec3b88bdd092e4eb45b2838f07c631141a58741047a3cfc2774c8190662efc34e86e70b9a16a443e8831223e13843b890811901447e43e8db98efa0cea679c0211c4e46042b687f88e7b30345118d651966039c1b687bb0e7a43f46dc880b19e51cf6073836d223e1cf413a8345034229ca63bc7eb18ed50ee1bf8d949fa718447e94ad38c8e50ec569544187363312a11c0cd288250763248bbe9897312c86b540f90fa346a233c72108be119c0188e770b2e365c3e88da713224c4c42a8207148a267c0a786330192153c44689890f4a14029f0c83516dd2c1e30b881b0b9a0e4c1f193c306960a4c1468431160e31729dbc9d713aa269c6858deb23be3e2a949c6a12526410a9d5d17b1719009e5c3802717994e8e3e8916ea72b1b6400d40f781ee02629b9c6ad281d09be13790f6a6df20fc4e64d839b062f6a99dc957134e3714a0e944f26dd402e5d08b95172623f452b4a1b943609ac410c605104217dc30d8771019a206c8059209117a468404c823d0e82179422a933f26e6100c99d537391ae4d5e3f18436a67f06bc0fd533b87f648ec1ff85150a0e485c421898f26ad286e25f826b153a39dc517838f1ad2106c50d824506c20d7420f923b06960d3411a874126d212bc56385e894371dc41c7900b17862f2c864936d0eb6122c99d82350e8222f404c8455143617a428a86e0a67748246d7cdaf25d13e662cb8f830b623b4c07280db1f314b163f383f110ad42be39590aea56b4e8c5bb52698bd21b1c0b6c5ed02da17a2910ced92441159e2b3851ea2ff1d143a1823d090201f28a7c1010d0a17127e5c02508f23f2a8a4cb330f962cb2887c77321134fdc4d9504797061a845c7504397aa2f043508bb4994332842db50418fd61fb400d50258d622eba7e5d25f0ece4e949df4f3b97ce2eb48478bba9e2b0a4c21c469180fa1a4418d933a9a271da40b787f8960f033c844438b90fa33aa04dd23b245d026604c809a813b0e2c56d91fd160d026e04e809b003531e60fc8c7899e7068495a4c798c2a3eda637c39b0c0a20b261ecb9d0ca62eea607ca770be12bae3588bbc9487153479d8bfe942721fc6688432941b0b5418e49e386f642aa4e7c607230926f681f8c6f209d26ee10e800d223e0cf40ce9024925b22248a4843d0b69247e93b8ead04be2fdc61e81df06c10bd642a82f510b122b63bf80168fd31e045f7470f8b3a45a234cc6b112590fb635883ec8caf0e3c440882c800f1df450c847f18f2001c278870f2225118e56e8ae1161a3e1c57643d1881e006a1d0c38f198909861f790aa809717dc25687771e0a3cbc2c740298c92009e72c801f99e63ca200ed4231709006e00e801f0036009c50680291485009e0138463003e00a44f1801b003a012c3f4421986820cf40ce82d307a1025e29885b08053007c00d802904c20862014c3a1012e00a210cd17f12b64cfa022cdb70fca15543ad403b90120c84191888d15d63a9c3f38756804f007c00d801d12b626f401389e30742025c130917f005200244dd402987f60d92013c01d003e006c821801d003e006c0138a1310723f2c3298f15221d009e4178c0f1e2a20e47e583a1123e33bc013859d10723f2c88786590cae007c00d801d1376411c34c8811144635944ad89bd008a00a401d83a1012e344c6c892c522fe4e541c090412142314445689cf134222bc10c80d92755443e00f801b003a26ec82386991022288c68583a11d5636448bf491fa08e1a644088a231a1620e47e583a1123e32646c893949a270d9c9624a43905e278a4f0c45d13b61bd24adc95b004e411c34c801f003a006c4f08811229e28846528d1324d127861d0809713c1256e1d0809712b6278688789e28fd3025c3f489e0938321fc427495b803a007c00d89c1141a290c4ad49c1803a007c00d884513822784823869926e6118c41e8fcb270f1ac47515373803a007c00d804b17ed290e8238699003a007c00d881114423294521903ea6c326bc34b4a4387de290a847d04f0d62423a984c59d0d62391a3ffc7ff050d4b162018362a08f007c00e801b0706411a767c6b10fa23b3a2cfc59f0e5e268231ec5c30c7a115294cc5c7221715047914d558bf63552761c53d0a821c6a46cc60b22e905c65d0865d17d105b62f381e11365050602685810c92165c72c8633029e))) (q (q (ReplayFast.packedGroup 6 0x1f446b98b7910fa3bb47c39414a99b2d9c86b8b6aa99703344198b79280a35caa64c77d21c9531e10e8e5d120553160fc8381086d530e39a93029dbb14d476e54c19ae62de4418930494ef33ec631825b14ed52fe53485970c9216cc424819d0b6214cc57482d31c0637b44738633087e1e9ca5ec5970c6a18cc05e817b011a1402a27c667288b0394732540784ca011a9f4c6650a66336a487c7c123aa243a92ec6ad201a1bd2731c6ad1cc5493e3ba80f122753f2e19180e106813976403880b218d05fe07e8743090211e40bf807c9b5711cca0b4c0b994645ba462c23d08fa1c2a380ce9906c91bfe910817fa80e03ca06ac04702fe03522c6c37f2889159e30585c522ea03ca18bc58d0abe231215ac48b1eed04a62f984b322ea41542f486810acd03de2f981290d8e1b2c00d83170b86171424080f701a244d403e82b507790c5e3408ed90dfe1c0418b41298be617a42f584b501a64da409485c500361a0476c82b5226a0ef2581c82f28b529666d585b2949b16045e44899805a302a42dce5d16b920862d4885a8db329345f4418b98a6208207cc5a9289d026607c809882ff05fc04c4185830a0262095c12b013103ce079809881a3034404c40b981720262011c02303150086010818a825f00840974105a49e041436486d90dae497499f80a505f62262082cfcb27d20d7c096801b160646fc17d886f020a296260fcb4b24362e3252cd24f06be20dc417812d14b220bc41b88772601296641c880f1022288c5148d0b186221e499f8625090e10bc2f483bf0916488c4248c10820b3f2c9f4835f025a296441b882f003646fc927861b0132091441c8e93094a307c23985fb08aa121c28f8079020a0d341df93011022288c5148d0b1862488c42484f517c13f2e05180a1249e186c6c8812b1d62026411d84af04d2483c8188fcaa9772cc45a58d5f17192a1e5438f8aa49f100c4f145ef8952180c2f746858b2e19442308eba835b1a1451f81ad249d52e62cb86510a563aeaa5bc6510b6552b6a568b329b0745646c154b5977e2edc5c0921d174552ce5f48bdb177a2e349848baea963165ca57c83f16d952b658f8b2729463962a55c0d71f05521624380eb27a252145b754a981ae042c0b24215846a0852a53c6a1176d52965a086a1167d528e59386a116490bf621c82fd086534e62398d3882e305c45e54d8b97d24a346c554a18cba37eaa4fc8111d46288c51086ab1a1632947289372a55730345954a4d8fa22f2495f8baf171a293495553a596f62d9c5b7921d16d5060e0c180989d87350407a834c8e2f16546a3442183f2185438b416180361fac0b040cfa93e47f41ef835d1b22108417d87e30d9a48bc8f3828b10de3b0c41b87f716064e94067834ea93f0d7421882fb06960a2c90b549d868216d40058ecc85fb0bf490b4133944204cc65282f4a9370b4c80154998332068437a53c58b3a4f12a4bc4970b3a0fb639483eca92b03fc98e54418c225102605c6350c66064421f8c0aa92720fc53f51978712181485b8bf9292629648cb54938c0a2fe425a90b703c641629f6d3ed02de4fdca495089a47210043b5908929270d6c913525f87c210ba8cbd25f0bce3d1a139c77704e5428e302864325a51d46419883913fa033441480c10b86191c419883927662864a49884101be465c34d90a302060ffc93682450ea223a496b47518ea228caa49c0cd105203042e19491a4163c62a46c5f7239110666f08419245d3a2e6bf948b0c1a01642fb87792919090e3bc8387048535fe308839d1d1509ce1398d7ea91f0a4406642438cd6090c6f0548d870e097c3358de12102090e16d8242836310e421881d70361522e1c38e8aa91312cc3b354878f4e2ee2a42c6e701d64c645b3945f16d9509643e906e9d0f0c44a12902c997716046fd8cb313aa1bec0f586f10d561ab44d48d9d1d96268c6278af9157a29e41b48cc1009a13448168bb5087a115c230948512ee3a1c01d8bf519755216037889729071f649bd54818d4200a22e8c8810ba151ee5988b9f28f62e32a3fc0a103e61b2c38e547d96362ccc0198b1ca8f72d8c5a58cc117a53a5674a8f8aa8eb51d45e245178a2e12d47145475a8ea2e6aa0ed41d1741493e9278718a8f31924a2f54778d423deaa3acb2d1772253c5af508b96562edc5e1908b16b951c6796902ca1e713ec8794e5d96aa397477b4993863e264a555c35f06ba51c45555473825e0c24a38c02104d151b65c0859716f951ae5da8597172d50fe59f85971675502e5d491b7175548ce5d8859d177d458e59c8b3d1bf22d128a0cb37063e2cd206ac0d50131049e5bd831f16c9011e0938046a09350fc5d04fd5a81618720c7c18f176909ce3008777095a09cc2b7816c9f9704b4092812b06b6099c1329065003602647e5876708a2482c22a87e30a0e47f403e81af085d3f2e7ea80990036483c3b087eb274a15bc3a28fcb08ee17a490b823d23fa01f431281f7085d3f5604c801b221211cc9d24d6d99f6049479c90489a7b0d7c69e81d5267d0b5616a8b3506da2c641b39233167e51ac59b80eb0806458c5a08fd50b3a1a7432691411d5628e4519895712ba35b481d416b9a16267c4248635077e05ac1de546b85aa2d041fd8367166a0db458c90ab167a48cc59f9203021627da919c2d5246535e64088d7918f5) (ReplayFast.packedGroup 6 0x1b2c57f526f8bee0e241be8102a3bb17dc4148d81239f0e24081416581d6210403940f381e60592062c69d0c9a288c5108a2b1a163394759884905a6031236bc6d7272903164cf859d0bb2526437a934f134218d40df80c51c060e9c9374f9f8cb23e7a8c3ced9136d2fee2ce8bfa98730fbc61c904ea28b066c0a4476d9c525224095876d04ce303a885cca722dd426604e8e3d06fe33c48f3812d0256006c25784751a553b5e36a86d1003537ce0268a589bc303ac0394cf9870a049467c4db780b237826dac6bb239d34661ff840100350c0691d89e285af1b3443741db87a60f741bb83fb1b2a0d740ed83bd0602084c16b8c8483b734640ed80209a33034c0ed80229a1b21e46f94d058be612d42f44ce7a0762daa452cdb70fca3b5a027c465100e30dc1118225043a40d44528e030a6a14bc2dc84d301ce013a657d00d03dd2fb63ba9398940720446868efe828317fc5fc40b38fca325a039c07301664c3a039c073016721f4657407380e605043bb8a0316f2050401c8b1d00e61ddc0598b691a322ba45568d0516de262c3008b6b25ca0afc3538ca3136227546c782f5228a117448b498b8eee36d20a0c07322160504a6087711a0d0506039829101662da45b3814116e22fb45bd8b6f166e4c144c594cb296105065f68b7b16de2d9c0598b6900e6442c8cb8b1d0b9a34643a68a6915d2457c59b8ce716f220c45ba883316da1a840a090991cb1339e6738b6ea2bf0e1c48f4ce79f122fb45bd8b6701662da43508ce6a2172fb45bd8b6701662da468c807316d634145b786a71cb2275c4e989a712ae329471c8a0108ca122c5b893dd206134164408caf80e634145bc883116ea530c6574d0580e61edc657d06f16e12fb6039882f16f21edc4ef8b70940750045bd49df8ee250024c5c0b316d2346403984650b0216c44d48cb31b3a2754816914b163a465c5b545639d26158c1cc805690970afc4ea41b7857e27548a540b3816620c45ba930300e65094059cd1900e64c3c3b881df16de06dc1cc9187143e33fc5bd8b6716d616048a5927713a61f1c05941b780e64c3c3b881df16de06dc58e8d19166e12145b3804d0b020e0ca008cff16f62dac8a589d70e8625f48ee44858ee22fba0efc6091a0906de0db80731afe18441c4902b1f222dc44c5887b10e2277c5bd41b780e60df40db81df0b7e3e445b88d69143e32bc59b8d810376115c68c80c116da4ea424294d116f5121658e8b6716de160435093f92059077e039837d143e06ec02c81b7069a0d3c0ef85f70b7a12143bc84192869121616f8241090247f20efc37d069e0d3416f8a1f195e3e4412080250b7a442c24241bb86fa287c6bf86112056280c54e84251d1d06de0db861117d906de039837d143e2d9c68c8ae9155a212c30485f716de2dac0db85bd0b9202640ef915f1a4e3a140dd93a516f620dc4179322a74b1a9c72c89d3194a3a0c6c782f5122d457e1ad840100e6457c258845521b6145498241df86fa0d7462e81df1d0916f61be8265274906de039837d0b7a0d341a781b705be1a345bc8de31ae5212e039837d1ad23e442e1884b261d4e961ae8c5d2137077c0974ff1a46e1e8a68cd09b16d20b1c68c4de38ee245fa68ccb6f1bc62dec68c86630c9e4e926f1cb6f10722db43268ff09a33426c5b4807327ae2de443e901521362da49eb8b7910fa40ac58e8b6f10662db4350864710622dd46f18b3714d22ba45b38581009a346481684d108ae10f48c88b6b1bb61e943d58a4b1d6650da68cc7cb16da1a8468c8978a7af2dbc3268f8996da1e9c9eb4de3a1362da403983990ef234746bf8a1f00b2378c12f8f8893bf20c44ef50e5841e08fa84dc5a921ca1b9c32494152135532e41e888ea97f53545ba54398ee23cb29d4c87b261d4e96a0a8b7880e316d40388144a1cb01cc8728771298143969f18b6e9a872204809482b8d72350a039d4c100e62da40668b6d10561df49d286530c922de48728b6e984337f461093a2a74b20ac09d838300e62da49d28b1d16de5304415877d019a2db45b980171d262dec5b58fbf118e4e8a9d2c82b00725302673c6491cb2275c4ea89a71a16267ca5f4bf18c922fc2415cb7316ce20ac5b5849700e62da40668b6d0b2e0e0c9d28e1b0bb62dec0858ce6a74b2dcc4158b6b00e603345b689b512ae30c452393a9106e4e8c5bd482b96ce20ac2e88b6e90572dcc0398b69019a2db4a3c8b7b106e2dd45b9807316d21e9c5bc80cd16da51e4a654073a9822dcc9d28b37058e0e0c5b78a1910562d9c58e8581287217dc26b8cc516f62de43e894cf00e62db2a1cd43916cd532e4178b7aa8732daca65927b28714e96a60849923b2536c30485f7274a2dcaa6ec64d1c85536ea6094d9870e22b237ec6fd21ad534641794d09c871a7472190d6a9af115c08154d5907a2db2a69c6a10c92165c9d18a47134e119c2d854d196f21eb441b8b749f0f21f4795482b96e63e1c5b480cd16da19244158b7b0f2600e45b58bf116cd20ae5b6864907361f44350909310aa2d9c5238a451056269c685899f10fa52fc5bc4f8787362dcc8f786111f0e28645bd8b67153a532c3e885811dda2de4a678b6d0d4219346bb81e71d21533e41e8750a9971b9c9d2541590662db27c3cb7323de2dec308839b29962db435087d110aa291c73b8fb916f6)) (q (ReplayFast.packedGroup 6 0x2ee4380883b153e2aec039896517362fc45d587931cd2062c517496588221c0454f883b00e61f245a38e3b23de2cb493d8bab0bee28bc65681031d56115c51c897d12c938ee5c387c9171132ee3be929083eb1c0426b8383080621dc300886f15560d7c05181f495df2f6c3e48be0952f076c421496f8c124ecc414479ba51a2f6a320c07310920efc03a86408d1f20e43108605019a09cc8af879b0ad228e44be868e92cb2d1c7f793208d1f21143d39291168e3fbc5c48b2d0ee251c22b4c5f7108201cc2fe88450c0a180442483bf107a1904948856900ea062c8ce874282f717dc0bd8b930f4e1a3c5dc89d715dd1a3e0bd860117022cfc3cd85810c0a2c94026897d09a6115c2fe88450bee3ed455e8af9177e2e4c31087a717722bbc3a189d913a61dc47658ca5176e1aa43e891fb1e02424c07588570d5a245a0bdc79b0c4217dc2fe86050c0205ec3478b3329462c8472c89d713aa1e9c4d38d0b165a3e0c42480d7077e01d441f947c8d1f17dc30086050bfa18843cd817b1812115c2e685810d1e4eec4b289d714721bec42481e707060efc3a4874310360bf24b2c5f71742269c4a78f0116c914c672c89d713aa269c4be8d0b133e21243d382d30a611a3e2c086a114ae275c4ea89d3134e25f4685899f194a21243d387b705a61ef429885a3287e165c42a846d0fa21f5c4b2896f138514c61df80310c6a18cc0c9843f0a622bc454b45318b02253c7c180d700ea2b9459a806f009a2634268854f0a0105ee422868f208e2e3ca368b7d163e05ec29889d713aa269c685894f1f0621245a8854781ae4f5a0bdc7a702f514c6378857308ae14c44d3894f1f062d4406b8075077e47f47c58a3312ba4e2c3194531937e1e9c3db853082f73024558904714da2bb45c7946d16fa2c7c2d889a31966269c652895d13aa28e4781814f0c661bc473188490f7a151c3fe82d31c0621744738ded20961404007817a9813302459088fd167638ec8054c098b2e16c44d48cb31b3a2754a568c2718122d32577c6210c0a17f430094ad0f364d3c59f8bbf14f22af45c085811cb21aac577902d12f625f46598d0b141216c4354937329612bbe3cd86210c0a17f430094ad1702160437d81eb108a3ed455e8bbf167e4d3c2e6845708c23c045ab883f19760da45778c1b00e53c060c587428a631a843198a571cb214c421f854708d6310662085008f3717f43d38bc51e0217f43d38bc51682181459385f7172a3fc45ac8c33107e0da43cd80729fe317dc2fe8b950b2e1e9c5e285cd0f6e37643de87bf158229f457e8bcb0c421814300837d0c3620fc03990c91fe22f0c8d09209025608f40c58743194611dc1b9885700fa06348254ff1907e1dc43a28743047a14e484488d71a4e1d1c0968ff0a1930df45e587c70fa243245e194890ece04ac25a92c88c4317dc2fe93dd0c4115a61c18569014204b496445698706178c99f85691a3246f400d45698706210405186d1096a17c47589217268a49c42b4864527b633b41f08074a68b0e0c420930b24be1dc42b29344a7bb17f42fb883d0a454f5e1df8074a73b26bc6fc429b9a32006c9ce825b0535471e0928aff21722494363801a9ea3100c1c081f9298a51bc219466d87c60bf41a545af869e08f42d7834c81db03b40068f50826b123c221866d026a133a73cd3a31cf2365a887c77b1b250fa61be8d81299e1e221a8c68d07d20d42829cd5f1a76486a1a8c68d047a0d447f0c68d047a17043a4409380f6024a6ddcdbb0c06048c88785e89587471c4708ac28f9b01cc3e692549f3336a453b4e2b8bfa2bfc63186c720b11f360198e5a8ab715dc3e6849309f61abc2ad47018e02135a665c7d520a52b8e41b8a7e933b29fc5e949938e42119443acccb13251c3e5cc8b7d17264b6c5a9831f0e1d1c0620187008f6b507c5cd470190763f8441b88510bfa182470b86130c2e21d441c8073133a38ac3808f990f6a2d74595836914fe3dfc5a247b5a7ae4f745548b5f15c629945728b5316361ed45a853dd863e26e424b8c491cd23dfc53f53d796ae4f5c5c04f999f324f7424b941527f22d5c9ebc31f27ad50565cd93ad16a54fe69fc8aa916be2b8c5328ae516361ed63da89f2a7f34eb456f8b2ca7bb2d745db8b9915be2caa9ebcbb7275e2ee27cccb8116a22df456f8b1e9cd32ee45cd8b2d16be2d1c1b48ade9c5739a44ce8fe1106e1824309887510723e643d389b119662f5c5dc8b891736194c71c84651c562f3a7cccfe110a217f43048e170c2e21d47cc431d83e610cc21b83df06393e6646b8ceb06fa349c0858eb10bb20a34107869b1ec621bc5738fc89f1b194c7cc4e699fc21d344ce8845106e21442fe86091c2e185c43a883911ae33ac1be8d27048a042c758828d041e22f41348e8506124da4437834d0d360efc2ec8f8d136226d46858c3109ea3e2c5dc499d80e63f8441b88510bfa182470b86130e024f5c4178e6917c22e344f989f9142a125c4ca831f133a176a8b9cb5f0e5245ca9ebc701105e2f6a380c8750e0221bc1c188250ec20d72380c5fd0c261b34433870123791ed632987b4a7532c940738b928f6b32cc50a83250f6a3e627f0c5fd106e44dc2fe8fe08e030e2413387011e894e96039885127364cca9cace9b22dd2c4e22b8b12a60b167435981110bb14c0e3318d1095ff) (q (ReplayFast.packedGroup 6 0x2e845d88b8f179613842c084ef17d205c492a8f171a122e8236fc3e9171e13b45e586df174234245d08bb1171e2f2c270858109de2fa40b892551e2f1dc415f89d51cb2348e41e8fbe89df13bc4198bd520fe2efa684d42317b92b4e41f93188dbf3f4c3088ed117d21b7c3b881fc8dbf3f4c3c484e10c220e24276883f263212f607f85ae87d32a741f48605097a2e842c7cdc11d2242dc0ec85318ad6416225ec3e9153a163c29883e90c0a0e6c7c885a909c213b425e80cd107e5212298cb4d17aa16a427684bd02e22fa45c783e90a622f740668721177e41247938f2916ca269c1ca8a3910920efc1574531a32e0fa225eceed07d33e041f484ed02e22fa45d08bcb171e2ccc5a6838315a6115c9dd846508c213846848b650dbe186c5df904902f614c47c8883f0d36482445e91a10bd24cfc095821b095e12f400d8d1923fa235c17d842e9a132fa4599832906d2039c41f8073024e30261e28a6a8fe7491c3f94ad387d213b40b88be917962e3c36f8c09177d1b7e41e84e087d32ccc68488cb0bee17b409685a9191e0e0c43e8cff17d20fa47c881fc87d313b45e58b8f0b02138434d85cd169a1e24569883f0de201cc4eb8ee912fa2d9481683e908ae1b8436f87490146348a684c5f70b522d345c78b33009a13b42e6848b1a12115c78b84cf12f6342c647838310fa33fc2708be90f1220fc56984810e8201cc9748fe19d562d9278bc5f709c220c45f487b717aa0e0c7c84d099a1213844188be90f6e436c5ea4d098bee2ccc8ee81030f1217dc9378b8f169a46443238a5b0b8e122c02684ed17962c5454a8ad91fc2482c1f48be900fa16045df852109a21d246ce823513b222f48d08e590df61efc2f386a30d3e07ac60b931105c62ffa276c88109d92b7e9eb88488f2b20fc03944ed858e174470b8bb109da2e3c5d089ed16662d342708ff117aa20c45f4833b07061dc45ee80cd092e2efc329879516ca186c45e91a11d0a042c9b485db00ea34244d847958ca60e0c1b48adf1bfa01cc4d18d9519ca3c5a276c4ed0f2a2f5443d92529fe3138441892529f6b49547c0c83109c113b686f84e1106213b45f44edf910203aa73ec6530d623792725d395100937ee7858bcc9977028c04f86e493fb22047bf44e189c22e8465d89fd0c123b4266bc3931f7132ee2708be324ae32ec66b8be317ba1ca441985691dda2ec49198fbf1bf63bdc5c74dfb97c612fc3d28e4b17a9335e65d8bdd1742335c2b4883317c61ca45998dfb169a2efc5e5927b171e2f8c83c923c9bf7503c45d8b8f176248cc7df8ef699af37347684cbb97c60ea43b8923c887304440878c00882f21f41c783e3086210e40eb841703f513865f184e10752495a3ffc4570916102a270cbe30ffe48f45e585a90ee21dfc3be89fd019a2d345c79049283a13842c08cbb16ca21f45598383166601341b48dfb01ce26a44d68a591b3a24fc0f384d3269a0bf48884cbb8ee21df406684e113fa1dfc0c583a08fff1cdc5f48be3247a13bc2e88bb089cf0e0c27393d3094e34648de835d06be501c00d440b881628022b4c3831976055c01b801713f9158e1c78016890b0e0c67f41579976055c2428fd3273d12163e58cd7264e158c5d584850ad23e4494845698712055a2b1c157232e4c9a242c5a902ae1f2c66b8be110a232ec30c861727ea09fc9c885810f6e452c425910282af1f2c0ab8bc5110232ec19d41578f96335c3738157090a275c4ea89a712fa342c2b187cb19ae2f8499387c714fe1ff486d90311d72115c24584c927e9158e5f0939128ea21044744485a64e0a449938cbb0f8e1f2c66b8be1090a055c37393911c762eaca448a7f0ac63abc76f820f27fd121642881572292335c2b4929110a245543e58b4706d24c9c3e39031090a122c76f93f51fde091402684d1130622843ff456990a245243e58cd717c22c245448acd0fae1f649938cbb0732523450f8bab27ea1a9c3df866e82af1f2c9938cbb02ae0164675838f0ad210645a3415799760e3c41486e70f96335c300860d17564e4471d89d7134e39f40ab4e3b8ffa452a2b4c26b197621448a4838f10521f2c66b8be116122a2456687d70fb24fd47f7804d1c7625ec6ce8d0b0f7e27643378a570d4e2ee45d58cff0dce1f2c66b8be1272215a430e4e3b8f963fbc9fa8cbb264e1f1c7c084d099af0ea465dccbb264e38ec66b818710fa40ac3bc87cb07060b1c41a852d08593c061f789bc9c77061c4198cbb1af6165c2ce939f1e022eac2fb8ed09af71f2c5dc4cd799764e7c66b818710a238ec8aa8809264e1dc49f987771af64fd212ac9e91966095439f4d7b86fa0f8c1574cd799764e7c42893270ee24fcc3bb8187106638ec8aa8d7b1e022b345448b0917722e24596846519ae32cc4d087bb0b6a1c9439380db111a16c40728651115d335e65d93270ef22d1c3bb8b891af62cb402688510ee24fcc232897b19ad3c063e58cba9af732ec99387770f962e240c38833177204c4428877127e621f427c8d7b220d38ee1948e3b19761f2c9938779085938ee41a81869af709fc7f7907e997732ec41781869a7b42945dc4cbb97c625943b887a527e514b669e866d08024cfa0c3c1870a5932b634e8ebd1af52a7e3048c448a5b4c9c4b288390a5925962088bdc8a5b4a4465d8aef0a5a1dfc71d87c90822) (ReplayFast.packedGroup 6 0x2b743f4860b249e271439c8879162a1f4472591c715e91ce6576860b03f226dc943871f0d3615849ce895b28fe2bd2376cd0b1d56359432e865315fa2be42a886ed161a1ce40738add0c2e1edc580864300651ce62d480cd0106020403f806100ba017c1e2831f067e0d0c1b388eb15ba185c7c892f904461ce2475c5a9019a0da439cc29115c11bb63298af90cba2bf41e2831f04162b7437685951ac62bd2376c90915c20c7c1e28653101e2be46b28cb3134223ac0708343042e1ce45808bed0dda1d2a475c31f1342020403f805d12922954475892702fa0b249ae4a55863e26845708a9914aa34e4446872d12062b4a69cc7250e562b4e580924f1609065e39c81969213194c00485508eab11fc30385c68cbf20e455e44418882448224fc46b20d6127a31cccfb1fae42aa2e0c811144632cc6118ebb261a29ca2ddc83927320fa43bf93988af30fa45a6836b17cd110e2e085bb0b5d0ac61988f08838715e434f86f0823f0f0c15840c597d21edc5f48be717aa1cdc0e1811f1b3e2fbc7188fbd1d722f7423f87490fd22fa451c80c50bea445452d869500f604ec11a843c818b3ef45df8be917ce2f2c54a8bb11f7e48cc7818811137e18d44eb87bf0f4e1ef45108ce5018a1cac396917d15a510f62fa8ef3222a171c52d8057013201f42528f16823f070c5ea8be90e6e1efc3de8be717962c5454a8ad9174205c46cf89d71472047c4088a23145232cc61884430ee638c45ee8bbf20922b2c7c186a30b6206744578c1712d2332c21e444397421d0c22b84431d75047e5e58be7174205c46d08cb317d21cdc0e187bf0f7a2c5454a86f10dea1ff40f38811145230c431c8b65023e2ccc32f88af12d210f42d88443907a412221ec4bf17aa115c9da9057088610f43aa8bdc823f342c6598be90e6e070c0b88bd5110601241c6811f08ae1d0c3a48e3105fa0efc565411f97424a942d885b90c06412406b81631a72484408f46399a160ca409d41c397ce2f2c5c78811145236742c0888317d21cdc73a845709a613245158eb31862288c4cf8d6517aa1efc3d387bd162a2a5456c8e87108e3a0437d85550386066470188af112a37b445b890911f207b40268b4d107a2efc78a87450eea2f741268491044e2404443850104ea18e40bc83ce9e2b342c11d813b907e04ea743cbe90e6e2f9c4088a231a1620f45654e7597d21efc3de8f2717962f9c5c7881114563acc5148d9d1a4a288c685858117aa2fa458a8a951d021bec0f381c310920efc0cc88af112a25a447c81ed1e2a2e8458a8a9515b21d0c3a482171cea2d340268ad709a215547434f1597aa2a542d48fa30e861d240268b4d1ceb0a5478a4e318ee64e62712c35123d1383e24e854f0aaa18ca6dec7271a470c944b14c139966383a569c6f10af2438c3194acb9f7a21245f44991824a0d94133864100351b7e8de8c128c8317fc57f43eb833206740a44221967e2d5c0048b6c82773f845bd40bf827600641f483eb0eee03343208f5f248a121c32b86df0f1e02fc06683290f6e2c045da8bcd16862b14540946b0fa2379442a83bf148e291403a89a71cee342c4cf80d704fa1ef431a86330f7e16dc621843f204d02fe5488b4b17a62ef45ed879b1b06165c3908a47148a27ac4d38e771322119c4cf9123283609f42db86350c661ee411084450a9e02fc71846df803219049484657a5264912320c38f10fa3e1c2ecc4170af70f8c336834b267e139e04f921689ab3efc9c684d91d390fae00c838f1cea20a430c83eb0dbe235c5698d2687d70e3c41486190af600641f58a47134e255c26a87eb1a324c2a26cc4871b8a291c4d385b31ebd13561c788290c3239d41c587670ed2122c8f18acb107a035c6e28fbf090e17542d98b9087d70e3c4148e7507d61f1c3b384d509b2139a1f5cd2307d515ee00c838b25210fae42a83e880330fa43be83eb1b7a00e400c838f1d2635042bd8dc51c4a195c2438fbf139a291c52289571a1622f40ed91a11d0a042c9b485d90c822eba32bc6130cad389679480188af7006479480cc803338941f58dbd0072015c3be83e9202615ec00c8d4302ae3efc7b88854a0270fac6de803900ae1df41f4901323560062809cdb9110236f401c83e923563efc4e68f71948e269c3d394749c4b03344208e2500e536f66de84ed8efa35043a28743047a13b2794c77d0e8a08f482b877d1a8213b623e847323fa13b403e4e2581d63b7c8094dbd907e01cc3be8edf067500665de8baf17c243b452389a712ae36f49b18f97090e115c24580188af71df42bd4c1b9772194c5cd4adf8b1611f42784a6f94963acc5238957134e38e469a91770016308c7b88e2487d720d41f58073299203aa1f5c77d0e8a1df47bc877d1ff208d453783eb09db03d403a43e989c220c47da83e90efa13843a2821709da41e45a68be902e22b7c5b2803916660da460d879495bf138441e84ed07d23ed483c8ba10efa1d0c239847d0e8a08f403e823501ea2fa40b88457209216c44d38a3915bd3c9e41e8fbc9e2f14fc2744ad3a3c63d8a36fc38f08022b4c74286de95a70e3c1b091a123c6083c3068e1f082a35a236fc12f27790fa65698b65169a13b41f486df1f6a0e3c5998b8f17963c5c3b88f911a12187278bcbb117ba138493d928a9a133c348bf4ad389c20ca42768ad289df))))) (q (q (q (ReplayFast.packedGroup 6 0x4ec5ea83e9281e494a09dc3e902e2503c5f4813b287a2d920b8c1710c0a13ba0b8cf8100b20fa41cc8be924aa1dfc09d8f7305422d9209dc84502e22e840be83290efe0e1c2778505123e2ccc06680e7209216cc4d38a39027613820bec8450c1a180430c8ba102e22ec4599889f02c72dec0afc83f0e6d04de8328768820f1ca440f40ef82be058c30a8a9c81db011c00d40cb8c5603bc37689491aca342c1e2831f10921e9c3df85350f6e032c2d481070c4e19640be8f1b068600b406b8c17112a22cc467892b01da0db409b836915a22f9c5e88f3116921fa43c38b8b175a167409f854d137905f608389491a160f14077862b0f4e1efc42485350dda196401788b31256094c0bc862d1216225446780cb0b521edc6b2831f06520e7c4d0819704d6002499c80eb15b215e45ea9183067e204c224844101ae03b451487551b3a0eb45c74107819616a468583c50c56212429a87bf0dda359419481070cd600bc0be826b06d603ac7c986e7224905f6083866b1a161edc1e288490f7e1e9c4a48194820f211407781071775032e68586ed01de0804546862b173a3dd449188e71dfe2f9c17683c5109225246b2831f0012032c1a185ad01c205f44d082c9076908061768d0b0c561edc3df83c50f4e21244a4866b12122e840048195819606549ae825304023b8449340cb805e342c3db83c5109214d43df87a70dda252418f889511660b44476890b12562684113825301960eca484c66b005e342c3db83c5109214d43df87a70dda25246b2831f1dfe3dd445988e71246242c129817d067e0dac113800d076708049be417d9a163bfc1e2884912920c7c2d680e1134205f40e383b28cd7342c1e2862b109214d43df87a70dda25246b2831f06523c6c1a1836706d60db4016819f05aa225445988af11da233c49580ed0b5a03844d083b307de0b2456c8f4b201e2f72164c3f107e60b24a1743b3876631d433582c885db342c1e280ef0c56212429a87bf0f4e1bb44a48d65063e189c7c58659187a2e845388ab5112a22cc45788cf125600241768f1b06860db407642ed9a160f1442486590a6a1bb44a4831f12122602129c3c5063e0ed49ae82ed04a5260616889a08f0f191c51f8c3c8c571e9c1dc80ef106e2f7a1dcc8370f0e0ee43668d65078a0c7c68587a7136e0cfc06b8c51192221e441c86ed12922ee45668a7f10921efc29a86471f26306c4c088af0eaa18ac4848a3f171226845d58815040628a4510888d1b3a339409a43b99aca0f1418f8d0b0f0e1e9c4db833f01ae314464888390dda2524171883717722b3453f88490f7e3e2c29a8f931836225445988af0eaa233c49589091712094c07689a10772080c1688815204e01345148449088225fa4dbc87906520d9c1b5836d05aa21244db86cd080a0c6421b81f927e126de1b68879107220dc4c0c647183626dc5964947972e194c5da486995a22a346004517881a103c28b922906b621a2484c62d120208049ae4787878a342c3c3884891d71e9c41b8bb881df021c0778ae285a30b4491a819691b320e4043c0ef010e07f2077c087108a03bc41c93c681df23640438d0b078a21140778bbf15963e2c3048ba081df342c1e2870101de212246ccd0b078a021c24c83e910921c043c3c83901df1e9c41b8aba810f021c16380ee810f1edc043466b811605f2043cd0b078a212429a80ef0b521bb46b2831f010e19ac5e18a7d178241e43df806517061dfca468745174a085c1a1819f26124492335c0870cd60f146858c9901de1e9c3c3915d176d1e1e428907900ca1dfca4694b5107a2e2490e8baa8cd7342c1e28c990f0d021e68583c501de19ac64c80870f0f4ee45da408781de0f146b28d0b0ee21d1410b8f1b06ce43ac18f8343005a41e44248663193214d42d486ed12921e9c3df8aaf112a248c46780ed06d2021c9258b46810f1dc486d8479129a097c043466b9aca0f145e087710e8a3f4c10b8b271e360da41488b4081df342c37f80ef0cd63c3c74f466b81de1bfc5ca8d0b27dd03be37f80cd110203bc3db906f172d03be3db88810dfe03346b2878715ce0ca40778779273503be4408ae7078a0c7c82d882d1652184c9c780ef00b2085c3358b428f0f0f1418f836707320e6c628833f0f0e085c0738eaf16511e1e1e2831f067e31441948a311ae24bca37fcd651a160f1418f87b70dfe2e4c5da87871102222c59280ef1efe2cfa445c88113d91e1e42284871d551bfe3db8d0b078a0ca41cf86ff172e21444228849268627f424346ff9a160f147c546ed8dfe2c343768af11a160f141638afd19321e9c8a68af88dff018402e80810106017c03f86ff0e731edc97c46ff8dda2bc46b28d0b078a0c7c39c8af90aa2212432386ff15fa01943c3888b1fda3142445c5c50106020403f806101560174057805f06da2b748f585f915da2bd492786a7138a1be468193488f0f035c7f683428dff342c1e287391092191c3768af115f2203c475836b06da2b8456e8bed0c1623643c386ff1115207e24b87db103d1ce668583c519322bf439c859d15ea1bb45788d651a160f1418f890901ae260451f49098be60cfc75f836b15ba471c57047398dda2bc44a386470c9a2bf439c88eb8dda2bc47d6845708fe204c5148d9d04a11ce60568083010201fc030805d015e017c1b5836d15c2) (ReplayFast.packedGroup 6 0x138456e836905d513860ec8aed00fe020402f808300ba018416189c509c22bd42e9939289c3076457680a9015e13847f484d089c302ac0578d9d13b21be4266c69b21710bae0ec8aed00fe020402f808300ba018416189c5015202ac56e927b15ea17dc08185ad05d6260c0858ec683b3001c58881d9089320bc58a41d984d621440ec8b01057f41e400c42838d4227320ecc07f0102017c041805d00c20b0c4e2800716221f446748a05194a282473b826b1b2e09140ec8ae5006611220ecd1cb11ad001e161826b03b22b941418af5099a0afc3808613017e1edc0038b00857f2bf415f8af9019a1edc83c8b00857f02ac057864d0d3a1bdc3db89d516021df483c82bf15e113361418af500fe020402f808300ba018416189c501562bb42668afd243a53742a844cd80fe020402f808300ba01844e28497015a02a40578701162a1f446748e4b14122be44be80cd117e115c266428383b22b9462984e10b1e25f403f808100be020c02e80610586271405480af15fa0a0c58a87d10f6e33a45808a05141e3a4c6528eb315da215452b84d10d362be424588cb01990a0e57e80ad015e21442a8864d269e276476582831009163e0ec837d15c90a0e270897d123601fc040805f0106017403082c3138a02b405480af0f6e2c042c78aed04a2134422b875305061d222c7c4e112363a4c3be83670e8a085c89644e180fe020402f808300ba018416189c5015a02bc27041d980fe020402f808300ba018416189c5015a02bc0ec84e1941220142b487d1106e2c520ecc26b09c22a74576807f0102017c041805d00c20b0c4e2897d0aae18b42c780cd269242dc7158e9117f215ac0ec84d70dc1163e03f808100be020c02e806105862714270897d15da4d2431684e10aae09ac54e858e8c5b0b0c270855712fa237c576832901562b744498af10b5b0944a6b93928aaf25f446f82c3015202ac9c986050bee2b74578836923e1138642282c30aae180430686190c26138457a8af1019a2b74243901713ad155e3db8b010efa420c3db8b010efa02b405785571232246c0658a0915d2201441f85688aaf44b41b388288507085c14144ef8b2e4eda270cafd108a02ac05786210c1a1bec41c848685db11c42e142c380be020c030808100ba01fc17693790586155a1a1c8110c92165c6fa42c38686085c17680ad015202bc2708aed09de2c343b885690b5a0a0c122876b09160b0c67444ef8686085c277862d162a0d0c1b3836b06de2b9456e823d046a36448df8f390e16480400d850708ee12c422a462d8686085c02f808300c2020402e807f05da4de405680a90f9633a45048a05123632948968283223a0d9c3e744e189c218b41a1466ba76208fa316c2170ee602b4054876b0ece09143e382830b5b284467444e18686085c13584ab095a3ae42d68b0d102228a469284e08b5b2bc457a80ab015e006442888390e02154457e86490d3a1bcc4eb89a71df64a12270c0ad015244b41418367048a34641ae434386862b942708b0d06d6017c04180610102017403f82ed26f216b43168773102628a46ce911104a116b61b5805f01060184040805d00fe0bb49bc85ad0c5b020c040807f00c2017402f85578f4a4be2270c05f01060184040805d00fe0bb4270434385da0d0c586805f01060184040805d00fe13869bc87a51d5e2c021a1c4e106862c42276c351109d138627684e101ae02a40558811145635740a48add07c63932276c36707c60d2a270c3431bfe2c421a1c2ed00be020c030808100ba01fc3d3937885db20c458882ed0aae13b458680a9015e20dc58a8811145228847658d9d19ca0d0c24584d115da12b457a8f9709c10d0e1a1876689db0e3c2b1875d105218844eb897d0f6e2c0427690db08ae0942310cafd162a4dac9a786a70c422bd22d6d08309dd155e4188b110106020403f806100ba017c39c855705da1d122abcae5042e155c586826b106e20fc09d803315d1155e1b584ef9026322489644e1907a2be2224c83515d10d0e3e38ce885db017c030807f0102020c02e82ed06864be21f4c12d246d0d0e3db883116210bb63b98aed0ee22c341768ae506d60d0a176c7710ee62bb41a18771161a0dbc1768adc86872c3405480af102e28a46928d9d225a3f7c26942ed85da0d9c79c83b30ec20994133834300360d3c1a6823d07a647f41dac2bb0a161e8a1d9c76f246e0d821a1c76104ca099c053801b0a2a1e8c41f8747042201ec97442ed8ec6122c3b98aed0ee22c3441b883d05da2c5457c836706de0dac56e8ae506c233ec1ae810b1e022bd2176cb0d015202bc40b8a291a4a36748968fdf09990b4642b8855039e0b441768bff15f245bc57a42ed957a45bc55c42d18d721ad45d142c99c3a0c52145cbbd1f2e2eba129c0cb152508060658da0832f09f41248da30aae12720cac145037e05220bec31b00f905c603e8ed91aa104ee09d88811f6a3dfc1f4413b82e204ec8e483e882e304ec1f4877f17aa1edc1cc8cc517d104ee0b883e907321de401b8be903fa05f40b8813b07d21de430685f721b61d1423c828b129905f60b8813b07d20e643bc860d0c2236da0b8c4e110622fa41f4817116ca0adc0fe4171827613844188be917ba18345c78bcb0b0216a46e6849707d23fc45ea877f0e86115c264883f12f6032c5bd413b82e2)) (q (ReplayFast.packedGroup 6 0x17d4638468d84765252316c8371599177e02080431109014e029858f90222b422a8c83f1559014e0298ac50f6e163a029c68d00a61544020804310a2220476f8ac100e61f443ad8c311492215435088411579014e029858f90fa2b52029c58f0c5a191c0578ab90e9a193432e8abd156a014c2ef458f8b1e1a3643b8ad88b1f163c316c881158118864f18aa08b1f02bc55c874d0b1e2af406685df00a60304a4845df815e2ae42fb8d808b1f1a841be80af15723a4c2c745d392222aa22a8c0af1572512c56a887715b21dfc3a68551156a033455e86531a0e0e645608e930d42163e8498ab08aa317dc24c44cb995608e4346422d866a2122057c22d157a1674020803f008602bc56882710bbe26d461887590eb61ca4566846f906e1f4456c42718d621a7409d8701158102be057822d88de09c4568803f0086132c558822d12a22ad2265c041007e010c4088a29144230c46728759100e2692116c27115a201040218e5f045a2b12138c83915b21d34020803d008603342378609117e19cc22b87d10eb627e4632883315aa1edc562918504e111be41c8ad90082010c23789b51862354c41e8acc88df20e456c8ac10d4e00fc02185dc88c72b54170c7b7158909462e6901c820f2b143a68aa50f12379c1b487b715423e1c56a40af957a16744d781a2815b10fc4b389870a021eb423540ab8c6a0e9442c40a9800e175468f89b10ca232cc6b2912e81073f645ac408195d62eba03fc98d0a01018672c917a80bf1b5c93c405d800e3e5c4d88cb31a163e2c3de8cb91d8100563328fc4800f017c02e806100fe02040418107161a174c2c78b11000e2be406682e1002a2bb472f8738802b001c57c8107161a174c06682e1117e115c8f080d70c1202b41288af500fe020402f808300ba01844e280a9015602bc24b84cb130623940a48367002a20a2170c5d3000e15441288af500fe020402f808300ba01844e28afd05c24dac4e98ca52235001e056858f1622094457a807f0102017c041805d00c2174c4e28107161a001c57080ab015e189c3168afd05c2193437b89d713aa390c4d38d0b15da47645788849129e03e41df81bd15c902b62c78b11020e2c340038ae115ba0e740568afd0c2e1edc7dc8b00815b094457a8107161a174c56e80ad019a2be42318b150d622bc42c78b110ca601fc040805f0106017403089c5000e2b8405580af1c6a390c4eb8aed134e255c3c1861900aa2a0c2378a0088c72b740568af10b1e2c440838b0d0ba6033457c8653000e01fc040805f0106017403089c504a22bd4055870115fa390c43b8462815b163c588825115ea01fc040805f0106017403085d3138a041c586800715c202ac31080ad162a1c046c38afd29ba2bb2056c0ad0c43041c5868611000e2b841ce858f162201fc040805f010601740308621105a1dfc39c46218aa2041c586800715c20e742c78b1104a22bd403f808100be020c02e80610ba627144408afd0f6e48745808a1915d9163e4af862104a22bd403f808100be020c02e80610ba627140838b0d000e2b843768b150e0221c457e88a315da1bf42c746ed8c42041c586825115ea01fc040805f0106017403085d3138a001c570930923b22bb2056c25115ea01fc040805f0106017403085d3138a02b40578ece8c43041c586887d0ba6033457c825115e22bd403f808100be020c02e8061138a001c570862d15fa2fc4310462d84a22bd403f808100be020c02e80610ba627140838b0d000e2b8438086c3162a4c2457646219a362bb2128c07f0102017c041805d00c2041c586800715c20e643108b150aa21c04456887715fa4be47be8aed1a022bc423286490b2e3c4c1284621820e2c3403f808100be020c02e8061000e2b843168b110c4227f439c46218c5a2c440038ae1020e2c341cc8afd10a2041c586807f0102017c041805d00c2174c4e2800715c202b43db87d116023a4c7dc8aed0c42282c7a4462d800e2b840838b0d0732020c040807f00c2017402f944b117620cc6628f6925f22bc457c85fd15da520457e45d3800e2b840838291161916b62568dba8b1f2bf434e936a8aaf194c71c44e183f20dfc30a878118f201547d893df02422b7c03e81b3036a514400d85891e5e1082224c0cb19a50b8634e86a70aa1041e170810716210bae11d81d885c30bac57e8449102215445148ecb1b3a0b82083c2eb020e2bf2170c2e119d1041e083882f162a1a844af4107815602bc08344498c9a39fc9a742eb85d602b405788051b3e2822175c00715c21f1c1758b15113a0b82175c8790806316c16b42e18f8e001c57080a9015e1f44582825f0ede364c245877b210d0b0e3c0942c846f03fc8fc82372425041e73f86f8800f001c586881114523b2c083807f0102017c041805d00c20b0c4e280ad015e1f4440241d987c64b9a083c44916222c543d388371611001e03f808100be020c02e8061058627140038b150fa2041a003c007105e2c42083c1d9015a02bc270810715ca155c170410780fe020402f808300ba018416189c505d6033457c8af103b22bb40038b11015202bca3c8afd1062314c9bc810715e913860038ed116210bae17582c715f90bae0038b1112be0764576807f0102017c041805d00c20b0c4e2800716220bac2708add24f62bd42fb83a089c318441d042eb95ca) (q (ReplayFast.packedGroup 6 0x102083c1b71582014c564810700be3ae41388ab0836f017c43f8683109e041c02f882f15b220c45668833157a00fc1f283e7244217cc3e5908f1571041e56288310f4a2b32020c03715a2010401e8c6881cb017c0298eb91591017e02f8aa500a62b240728ac50eea041a072cab5006e2b4402f8aa500a62b2440894291452367407281b6820f017c5528ab500a62b240838a2119ca40740d1c37f123d041e01b8ad1020e2a8402f8aa5181a174a083c10700be2a9455a8053159228846728cf92039039601e804322a5017e55a803715a250a402f8ad9006e2b440298ac901ca0dbc1b58aa1155204946b6830119f6278c55e80a3096a09941f78c0f1582362467a40e5806e2b44409826b156a28ac6ae80e51552068c5509001155a017c0198ad8834700f401f827681cb001c01e8041145234941428217050e0b2c5158d5d1446342c55a803715a2014c5648085007e293c1bb81d915aa068c55e8d6d154205140a380e501ae0d4c1df91fd1a22148432e8251912a3c420d1cab5184a3e2a02fc3371552017c55281a3157200dc568840f1026010401b8ad100be2a9401e81a315720cdc554840f156a014c56483931562118c5628c69042e094441c8abd0b2e288c65985b301ae1edc6ff8ad488c712b415287730fde1dac91889b28727068c55c805f154a0cdc5548393081f00dc56884030c410e4e55a825100be2a9441c8abd0b2e00dc5688041007a205c5118c691966085c2d8845708ca1d24562433780be2a9401b8ad106d620bc41d8ad5155a18ac66941b798be2ac202fc05f15822ad441c8abd0c9200dc56881b71552068c55c859700a62b246fb8cf9154109c601b86fd15a1017e0d18ab9156a00dc5688053159200f402186c9180e2ac402f8775158a11946cc405f956a068c55c81b71552014c56486c9180e2ac401b8ad100be2a841b6827080bf17fc02f87f1231109c641c8abd0b2e014c564803d007e039c0388465158a3ab420793ec836f068c55c80531592317c55a825110722af42cb803d00862ac40db8cb50b61094641c8abd0ca620bc56a41b780a62b2422b846518e62b120d1c5cd156a40744ca8a2b020f00dc2c740af90f23d4201bc0371582068c67280af020e2ae201bc053159200dc55887770c26208c56a82e100a62b2401b8ab11d7202bc0d18ce5203a2ad20d1c053159200dc558877727ca268c0298ac9006e2ac43bb8ac1034620e42b18877157a2aa480a8ab5129e43ec55041a39582014c564803715621ddc56c81a315520e3c6758a1f036e2ad20d1cac100a62b2401b8ab10eee068c1d48007156a268c0578ab90b2a4c3456c86a713a628cc0428a4f15aa197454194a12296212437a852b293506de0578ab90d4e010c5008957148e274c43e8ad50cba38ec71041a380a62b2401b8ab10c1a262a083c03f0086177481d86a7034500de0578ab9020e2b6425f803f008600dc56086a7212d00de0298ac9006e2a840db877120b506de23180370dc62a8201bc10715b200dc0578ab9007a00fc02181b70d621a9c55e8ac1117e478422b80d7099e260c472814506ce25ba0dbc037036e0b1c56041b7808602bc55c803f0bba26d46ce84bf066d041e25f80af157200fc02188390e022af4560859d04e2419c2eb4037815e2ae401e8043156a00dc562846504a225fc4da4037820e2a840298ac90ee20e6c82d8ac10b0200da0d1c65f15b100de0298ac90ee22ad40578ab9006e005c56a8ad90cba06da083c4bf015e014c564813103460d9c0838f9115ce220430e4107958a2ad423280af1572165401e8043020d068e0578ab9156a165425f803d0086068c5628465020f133c0838978834704c455a80af1572014c564877103462aa41c7875d0c3a3e420d1c595007a00fc073814511b6041e67281a2815f014c56481071a3a0e4c55080531592041c8828ab1015e2b14552846f0bfa17dc5608ab50fe62aa43d28acd106e20f44108abc88df014c5648107220a2ac40578ac507262a846b48aa906d2379c48c89e90706340455a80e715150e4e02991971591041e43e8463015f0e0c0298ac90ee233fc0578abd1f2220f43479022815f014c5648e93156200f402180af2872133a057c0531592457c3b88cff156a3e442fe8ac10c92165c3138505154225ec659894f0b662aa406b85631b8605ec56a40538082010c02987290e422b34562873908de1d6a029c5df00a602bc55c931313f6228439c83930ea62a940838de706d231bc5504753a6261ce456289f918ca177c02980af15720e1c7be8ab1015e2ae42ef8053007a010c3aa4393a6261ce456289f918ca02bc55c85df00a600f40218aa90ea642141c98ab10eab34048a98ab48ea7177c55493130e722b144f989e900a602bc55c874d06fa35a43aa8d010c02085c55a8c4d15611ce64fd88a1015e2ae42ef80530e9a010401e8739155238bc5528753050a085c3aac11706fa3404904475380a602bc55c85df1c5e0d9c412818b104d1ce64fc8d5d0e722ad42ef8053015e2ae401e803f15663dfc5508aa501ce3bd239cc5df00a602bc8f2462d8702100c85545df95a2177c56c8811008628a46188e8d0c591bf625f8811191a0cda37bc6c718c51bce1c28da88ddb1a0c36745df902228a461885de8c430dbc31040538086014c5148c310bbe3a343168ad88daf) (ReplayFast.packedGroup 6 0x18441ca84bc8f8b0ae43e2414d8dc205324c0c1c70c6925fe172878689971e04265422b87de08aa4afc0990b8925363a98634925b12cc82a492b8f8e49da48dc5eb243e030a48cd4050732286402c82a11efd096612c90808a6f03fc1bd85f90b5d103629b92e887a310341e849178ea60eea487c101241601f2484d31b0bd5233e41a8b6c8c5f2ebc2f98bc888db149423644238ad2108a2a7c7c724ee4c9a26ec0a306fe346465e44238f962f7a177c36106be091446742079ada0ddc678835d237a04b483282651dae17a409582ef18060d3497a85bf0846466a0cccbc7175a4a8c34e883917750256103882f17ce20d45bb86e71b962eec5468949133e22e404a90e90f422e2c3d584fd09f6066442a832514963acc72c864f0c5e163c1dd4207905e2f9c3738dcb0e5e1cc47198a45133e02540cc8b8a812b1e945e88cb30dce20bc6e58be7012a2f645dd86e71d72415c5ce84dd21a906665dd8bc70b021e9c5f287ab0f522a3441a882f16ee2f9c3a980c909f6081c3278f6d101616947198d7708c629140cc854d1e49081e131858f081e21741938a4512920eea064c63b0c6e1b9432782a6812b407c7bd8a471cee3a348db80c9175a02545a487810e6a12fc4888b6117de2f1c5ce84dd115d02565e38f7b148e39dc3e58bad043e1ca49968bbb0b3a292c7598a45133e255c4d3885104fa1f7c3d582070a9e2e7426e80951c7245dc0a7917d1129153e7bd8a45133e2a3430791850c8e18d431984f70ea62ddc41a92e2840f2eb45468b2f08723cea064c4bf091621442e680c908fe2fbc2fa8c6b0f0217a40f086e10ac213a46e0805681933dec522899f17762a345ce84dd029e165c319907d09fa03241038e0f002625da021c9d7008501fe4cf8d0b090e1e9c42486350c661efc3de8193088a153c037807e9203110c1fe48df96aa16745ab48cf87de3b52460c77f275522fe2078262916f0e4c1314869967a2cfc5a29309167102a65ed80810f363854773941a806f00dc0544007800e21a22e0c037000e1702459c007200522c600380371825013e01b8007009d22be01b8a6e887300dc0038438915b00dc0038c18915300dc0038cac914700dc0038cca914300dc003949e913b001c01b90f2913300dc0038916912f001c01b890e912b00dc0038898912300dc003949c911b00dc496473d806e001c39e4889800e22a2443c0071375221601b941890e3001c01b8a42905b00dc0039372904b001c01b8ecc904700dc0038f8c903f00dc003918c8077001c01b803a823700dc003811a8fe700dc0038a728fc3001c6214219800e08623e7c0071ee9152600385488f0f001c60a4051800e01423b5c03724fd1da6003803715351d9601b80071a6d0f3e00383ce8eab001c01b88c08ea700dc00390268e7300dc61a4733806e001c3f040b7800e00dc05b4719800e40ba37ec0371db51bd601b80071f9d1b9601b89008d97001c01b8a7a8cdf00dc399465f806e001c57b462b800e2662310c037000e19ba2efc0372069177600390d08baf001c8a345d3806e450a2c8c037000e44622a6c037000e15322c7c007006e412a2a8c007224914ae01b80072325141601b89da899f00dc61d42f3806e0bca009c037002511be01b889088c700dc4444443806e2232207c037110d101601b800717fd0ff601b80071d4d0e4e0038037116d0be601b8007112d0b8601b80071161024601b800701210b2e00388948573001c459406f800e01ba153c007115d09c60038c1684c7001c701425d806e001c15342518f8e463a0dbc56f0dc904a61b0909b06b9041e5de8bd3173e165c6e38cbe81ef3b6451f40e5a3364da2042c0a70699017e17c8a0c80a7001c42487bd079d010e01b82f51e062782020c0071a6a32e4817403f90f21b2438c403d8d8e1b2c00d4037820e2b5417080e5156200dc568810715aa017c0298ac9007a00fc02182711582010455c8811144628a45108a2b1aca36746728d5d099e13442ed84570afa202c2ce8abd0ce603dc3058aa1010a2aa42e480d71abe2a94639883d05962b12042c007020e2b5401b8ad1007a021401f8a4f0f7e0db47cd8251028d03de1388ac10b22017a020c03715a22ac41388ac100be17cc020889d02510106558840515b203dc1b3805f020e2b541388ac100822aa476c82e1047a110c3a440f780be00dc568810715aa09c456085f300822aa44098a291b3a1edc07b8ac48253017c01e80431d8a170a07bc05f229e014c564804324fa4884552823d07be1d249668457075a2a82020c03715a209c4560839300be17cc0298ac9081e2b1402087c70252423434d85eb0bd212cc3b28aff01ee04aa094c03715a20dac2318aa481ef014c56481b705721d145568775006501062078ac504e22b041c980531592017c07b86bf0d96006c020825d025200cc2a840f784e22b0402f85f300a62b242f484b315fe010602f840f158a014c564827115820e4c00d825d154a00cc0208aad042e098c1fe80f6880b2ac41388ac10726017c2f98053159221e467786c928fe483c43784050035103e01b8ad1020e2b541388ac100a62b242078aa508c6204c51180cb22562ab2231c05f0be600dc568836d238e2a82207c22300810e4e02f805315920cde3638d0485971eb456641b7842e08bc11a8aa51552010601b8ad106d6)))) (q (q (ReplayFast.packedGroup 6 0x2ac48af820695632f240da8be917b6033424391592125081e3b8840902ba2e345a585d1149a2cc402682071b3a50e4269420793b206d40ae8b8d137617442f0820714923fdc5f445e19792121c8ac8e58840f0fbc2e88771036a210441e85650bc2436c2a0933323fa081a2f0c771070620a441e85e10c8a3cdc1af85e519da40c403b81a91bdd299e71185b493770b1c0ae8b8d0bee12645a58a9d036a2fa45e48a4d14ce2f6c2428ab1166226ec8c886472126456434d8a989377115c06089bb010d2ac6559839b08352abe04389bb1626424a533c38321d505760da815d0c020afa0aec1b502ba1fde1c1924f143e00620aec1b517d22ebc3be803916620e0c9f28a190f362f2495f80cd173e21543fb8a471496299c759815c857f126415f47f78c8e444c24341b5836a50020fac1f5106e100c43b87f694b3083c13441b5836a1df4a2d49df8bee135a2f1ca7b1ded06d62f181b528b501b60368432850b2d2c5b18fc106d20a122f1c8770736277c5ed8ae70bc5277e41c808723de2e7c5c68701179221dc5598bf1175d178e5e984258f4a333216ec459117d06d659894d916962e343808bc91072021c16e8b630ac606d45178bdb24f6062c5d742dd90ee1c045e48b8d166253645a5804d1072021c4ef8bdb24f62ebc7fd8b4b06d221dc3808bc91072021c2438b9f0b2e253c07389ad14b2100c1c188e503ce051421b843302160b743f18362836b1dc42b1418180fa47f40da834c81a3178c3b8838f10521874675884101a206042a0870a81a318746a086450e8a08f4385807908ee33b40688085084a3f52556cf7f01d52aa66848a998ee22a62552c7bf04e122fe07080e9117d2a8655287a715422f12552c7a715362eac550c83d106e3efa54dc6a70d3a04ec41c80869533210406f4a93906e44da541c7a71f9929ce3d38a6f906e2f123fbcf2b0706346c1ae835f0fee51ca52ac7fd1ce516161c694088a37146c406453f8396226201ac4810069146e3e894a689e312bc7b2415181fa0542009c80906420c8c39f801324850a761b5829c82a30e5c0a8429f91aa0ff214ec223199d03ce02a838501e6006c12d829d00fa11ec278853f0b8504860908fb681e701541c2858500fa146c238829d04ae4804079429d853a0b6c14f458588f61614278484d870a3ec2416c08710222eea40ec7d70809206e1c988888a8f151c42446ff82763654150c0bf2749021e0438bb505424062365ce5114210a8671f80878d96021c43e8a4f1779021e36586ff1036021c0f5c38f1d261dfc9ec80590541021e3658881176621dc09d881d0d5a1aac04386ff071e206c7498b810b0201cc43e8487177a29e459f8a9d109620b41c98a3d1d661bec3de87bf03ce098c0f58e911649212e3548e9b1ca1207604386cb11022ecc37f838f10363a4c5c0887d090e2ef443b813b1cb227546858849077e387c11d817b1f22424c5db481b8d96021c43b881b287a02fa40dc6cb10ee22047df8ba310fa021c2438b9317662ef45c094b51cb21dc442546ff80e61b2c43e8881010e121c5c98bb3177a21dc09d8b571d561bfc51c8a33136229144d3881b17463efc6e28dfd227a0bd46a38db51846152240dc81d22be206a40ec6cb10ee295240dc81b0d9621f45de80731102021c2438b571d5628e449c887702761bfc522831f078a2e4c5db87d10e8a00cc42a821727b24e3ca51481b8d9621dc09d877f0441021e36588770276021c3bf881d107e01cc40d803316ad2076365887d1099206e3658881176621f443b9079010e1dc4a5a881d103616bc080813b176e1dfc5c0840d0bd6210c03d8481025a1d248c882350c8e14ec8498a0d0d36235c1ff9310810f34243658881176621dc83c8a6f0bee52d47df8b5714e6021c8958072810f1b2c43b813b10fa2ef40438a4512562152539c6cb10fa21dc5398bbc94df1b2c43e8877177a04ec24c8829071e29ba53dc8370ad129ce09d8a6f8442293e3d38a43907e2ee2426d48717791b2e365875f906e2ee441787a717791b2e5218bb702763dfc59f880f14f236e45c08a4f20562c94426838f153e34045d98ba31f7e125c3af86cb12f12136537880f07060b1c4268a4e94df290c09d8f7f176628c45de8c8f067605ec3be94b49487203c5214a4f949e290c5db4a4f97022eec7bf8a6f149e33ac6b4818b02761f441c7861b17261d3453c8dc51746125c45e91a11d0a042c9b485db069a370c4d8895707a647f45de8cb31a16291c039852125fe1efc728827105a129be09d839b1566209c6e28ba30c2e3efc7234a4f96ae2e045dd8f7f167e04ec59293a906d201345278ba3092e0e0c3e88a5521863654122810b218a1d6a527cbbb1efe293c52ac2210275293e5dd8f7f106a2ef40bd8c8e948741bc5dd4a31906a088236ec0a3013e1b72508d2eb07f91c4e97092b88e231c4438982fc941f3bf4240809c941b1d1c3d187611f91282e03c8481012623842e44a09833e45124e0ccd11381281666892a087db125c1f649fb855a103a4f0cadb22fd11b621f8525188211b2296c37d03b221f420b82930a59276e1078128938b0e3c87549bd938624a649483fc937740b44bc8d9d194a276452b8d8292db01bc4b645eb8bd6317469385ed03c638224d9ce771d96365c9bd897f1e91266609591a09307026445e8e84872b) (ReplayFast.packedGroup 6 0xa8201bc1b517d22ebc025801f173e03445e98087006e1b0c5e494d305222f6a040c9b112ae32cc5238e390b66117c40f4037836a2fa4040801f00962e7c06880bf16c6057459880e7006e1e6c26a8191011100de025801f036a02fc5b18b9f02ba2cc40738b4b01a22f4c0438baf06ae2fa40408369006e122c3bb91c5009606d45f48081003e034442a93e509b1064644084d910a905760ae81b501a22fa40438baf17a6064473c8bda8323411400f415d8736012c00f81b5017e09148619332820f29144cf8a47134e19542d981910c69007e0da804b01a22f4c5c6815d010e041c12184f9003d095617a840484872d8c0688bd304863f040688bd3171a2a74083838900962e7c0da815d010e165c6e38be91522007c30b8255232e2ebc14287b90e7e116c3dd8727117e16d44d18ce503f2245482742858b2e279c14289ee84ab041c0da80d117a6012c5c6815d010e007c3c4905a8487041c0da815d010e2e340258b9f01a22f4c5f4829117b61c843cd801f0d3238ac5d7410780962e7c0da815d010e165c0688dc7171a2f4c5f48b31020e2d8ca3d80e70b6a268c627829117b6264c5bc913f070e430a083cb8d009606d40ae808701a22f4c00f85d104aa090c0838291169603441be8b8d00962e7c598878f036a057404385971b8e2f4c5f48a91175e02042de8a27048220fc06b8349058a01dc03985b514ce0abc8cd89a3091e1c9c05c895d0886197c4c48af284ab041c1488b4b01a206d45e9804b171a0574043801f06fa2e7c59885971b8e387c1a793291d62035c0d9937104ce349c2da8a6707de268c2458ca5181e3f745d7410786fa012c5cf81b502ba021c2cb80d11b8e2f4c5f48bdb0e4209544f98107227e4ca2083c313036a05740438be9171a012c5cf8bdb01a22f4c1be8dc70b2e1c8412a89b10d2e2ebc5228217020e121c2fe8d81051a1e6c30f4313836a05740438be9171a012c5cf8bdb01a22f4c1be8dc70b2e1c8412a89b10d2e2ebc9048217020e1744243428599ca332482794a90b69090e0689290803f2e7c243801f0bc1081e2e9840481531ce4444404b840e090c2fb948b0486081c1c18cff009648e43b1835c809706d406880a9040e090c0d2838319fe17dc6478b3100ae012c5c685d1149a2f4c2f485ed03c20a2c978812b050a1b84060863c850b2d2c02691c3158e091422b8c8305090a2e1ff9271062634620d2c3830ba217dc2f5812d267e0a2c2f481a507fe49c491d83138fd62b3a0d2c5f7025a0a2c2f48f0d070633fc64791bd25e2006c0958ac708ea4ba48fe807d05b60692145d23920ca235a025cd430095090e163824284b307bc17088f88487081c05480d105162d2c3bc8d1d0732061c02c825907321de420c8242851706d45d78be9101e0c4c211883d040e203c0da8be9175e0c4c21187d70fb21f1c13580a916622f240688bd31522021c36d8383143e2e345268339051640ec245810b1c5236549d29315259202641cec515244a157219cc95713ae1eec454431381a202a45988bc9036a2fa41038a910706287c5c68a4d26ce0926043916f0b3a392c09f8a4b06260c4475988a8840f02a459880d117a606d45f48a9117b61e6c390815d010e081c5a5839d175e4e8c73c8a470496092473b8338873b0b1c0da8be901a20e749d5860d0152081c02b815d17a62f6c3cd8bc91b06291c73b8d8d1b2e122c1228c6b0bd2323c1c190c3025a47cc3708561083e2a8c553807525fa04aa1cec207169606d40ae8bdb01522cc40688be9097e52cc2e88bc9149a195c5574339a65a087c21c908e85df160c037899a840f09ac0da815d010e03445e98bdb0f362fa45488399030e2e34a5985d11792293432b8d832126291c524864f0c9626ca0c3c60d1ecd0576068936681e3523406085f723224e2408140a981e235fc5ed8d870c2206d405486d91e7242dc2988bf8815306d40788d7f073a361c0688be91c5625bc05440a58ad60d840f180a481e30e247e980d1036a2fa40789197175e06ec9d28d950216210441f8087030e423a078c2c7179240ac1c480d117a606d45f48bdb0f3603c48f9940301fe27248ac8a27083e37a417740f197b60b1c1c480d117a606d45f490c3200209145d792bf1cf20ce496b40d1840e05740da80f117b61b6406882c7173d034607881b50f3605745c68bdb13fa2d2c44082071c2a03445f48081175e4b7c4da89571862291c42f875b07de09141c189ed11ae0d8c5988b63009a039c1b4810b04dd15264eb89d312ae32947cb945d22dd03c63b881b501a2021c1038baf17d20e0c19d88810a9203c46c9825f0f8e51541b14549979206d43b8882902ba2e341038baf010e16745f4813f149a2d2c48281310c222e7c24385e113ae27644e989a712ae3b2c65285b3207636d435480bb0a9124160ae8b8d16962f2452681b517d2081c5d78b31009a436c22b84d312f23294672903f113640ea068c207175e05745c681b517d203440ef8bc9120a3f4c5988ab117b629349258b4b107a2f84a308dda956303440ef820702ba06d436c4905840e05740da87710db22f6a0efd3b303bd0346066877127c603343b8815d15622d8c1c7820717922e7c5d781b517d220f44888be10aca241408593fb25924fdc0684ab1819a06d4420807317d226ee1488032840f05745c689bb0ba2)) (q (ReplayFast.packedGroup 6 0x36c1be815d019a021c350817b1ed20adc9d59093004d090e3e1826282f703341be8845017e05ec54e8d811ad21e2420d861b241208f43a08a9702cb0df44cc88bd1b0220fc2788d190dc2235c2f4821b1419057606d8053027616a4148919704e60574142805d21664c2a0aec5a90522014c09d86a1010e20f41428a7e81b7014c32e825901b628e451e89a71d66090c8cb827302ca057409d424381b628cc6528a39134e0964029813b0b52033404385970d42090c74e908a81b70964136824301b509b612c80530b5219741428a7f107e294c03940db827621142d480db003229fc41f91b481b716a4066808700a6036c09d425980a604ec2d483871ed2096414880cd010e1a841368b8716a22c7c3e88cc7129d09b6029813b0b52033404386a10b2e197472c89d7134e424c84542598276014c32e91970c0a428c3db8643170a410c0c8d0931799057604394ad0d42253c7f3406185a618d40c986330a52216442a82f50156071c3c8855300e620fc9bc405d8cba292c759806080a745ac02985a914e600649f3924f02b9014e8b592b300ba09b409d8053107a021a02ed16b0b52064404380cd00ba2d641c782a0832301745ac85a900a62f2c517861d106e09640c4405d94e604ec029826f010e21044dd807280a7194c2cb85a903220e3c0298a39134e01741378c0505433e4412c861c80bb06440298a39170645ac02e877f0ee22d045e18a1b0541064642292450322214402e877f0ee22f0c150824381d64004039405d8ca6165c5c18a7d08122e9455082a1027e2f0c651916f207e0bd43e390310916386c02e89b1080a267c4c041918ca6165c61985b3134e1e9c51c8bc5107e4cf2029c7b71782214431385a9056e0e3c029815d1f2205ec30e4053871e194c3db8bc110920efc029860505422f0c3b890db1a823fe404284770e15014e5c188291f22014c1508bc280a716a406680870b2e2f0c291880d14fa0b1435a8243135228ec5248f831da616c442488570f7e06740c88053079e0c843968960848716a406680870a46165c16e82430b650b765e1877f16822034618827d0f7e16a406680870a46165c16286b514fa02f4522885700a616c4121c9a70485014e3bf8b4114fa116423088bf16b2286c51c8849033a064402940bd8b2e32cc685899f1da616c442487a708b206741538263088637b405e42c58efe2d040438a7d0b52211442a8a47148a269c73b8a1b00fe3e0c76985b128ca2d643df82dc85432e0c9848ba484db00e45c1839b0b5220e443b879315ce37145d28aa1178637e44da8c311f7629ba0aec26d164e2f0c2d480cd010e194c428880d04de006415f877d02ba37545508c211bca2d641df91f684df2e0c2d482a082bb17342d480cd010e4f64a6c8499027605746eb4259970616a4593826f168209648af813b054303340ae808684df16a4135826f050b1dc41c194011f2205ec41e868e84df16a40668bb317060574136ca731795096641c87b717820964a6c8bc684b32ecc2cb85a90a461edc5e08ebb08ae37dc77e8b5882bb165c32987b717822f0c313885126122e9412189a702ba16cc619838f03d62d0450d817b1051090e5e1880d14fa28e45238f8b0f4e1ef41b988570f7e2f140dac79503230f242c7415d9efe2acc3298597134e16cc6198d69031633aa083ca47134e39dc06ec27d0f7e208a06dc65301ba16a42cb8627108a1a8406d8b2b170e2d142c08e59009a275c4ea897d00fe134206dc6a10ca6165c3e8909310aa2c7c59c8a47148a269c73b899f0b6216cc13e87bd0f7e036c44a40dd94fa2a14a2f8a6c80c720d400f404b803e20d42e8801f1066012c1638dc48097007c0258073032206d4380883310621b8c43d86e707060cec163815d13fa1dc40318b7f16aa2eac9aa8b2317222cf45d4804d01ce0da43948c49142a258c24a88dd13e624d444981450fbe439c0df825880c71dc4043856902761ac438780dd063e018c5368b8920da2c7c59c8729189228549f58e11093626c44f983f121ee09f421c4063820e018c59683ed165503768b98b5c80c7203c18f836900c60372083cb4707da2d1206ec6b101ba217c5258107021e22d206ec0e70d620fbc1f883f306be042c827826f129626c402683c107860e8c1d28b47113a0372083c0e7148e041c4d3893912ae34a48b1846111210576163801f10f6012c0da87011066021c418856902761b8c5ad8b29170a2a045d3818f179e2e5c18f80e707da2f3468e8b43009a0da4137810f04860d0485090e702ba1cbc3d48824848724d449e893f194a33949c18cc90ab6217c2ea8731111a15320dac87b188a1d74629838f036a09b45d341b5871e311443d89fd048506460c88a9f1066314c6e2875d188a0f8c1c7883110f606d4136cb07048719b438686ce836b1cd45bf9101055e2e420c8c2c70e6a20c4039929510621b8c93287351062007441980870b2e1cd4418887b08ca064468e8f1f1caa039c43a41919066021c41885971caa3304136415d8d620c7c9c192051c22268c24994b70b1d03469e5813a8097184c01bced1003f007c0258b9f01a22f4c0da8be9006e18040ae8bc913162f6c0668d830cae06440438487148e02fc7e089eb08ce32520c8c01f23ae00da0aec01f006e18047354037809600dc0da8be9003e0344044c841291e) (q (ReplayFast.packedGroup 6 0x21c5dd836d10160d0410b8ebf07963e6c2cd8599100e32cc53c8289176a20443de8a2914560a844128271054e30c46ae8457167e110c0ff874b0eea2edc3ac87570986065445142a19aca021c5dd8b9301ce16d42dc88471d7d0a261b68465102e288c65985b512e6199c1b6881714523674027402b805600bc144403f8bfe07e401f428586de4012137c1f906f60f4c1fd811c84db288c06580b716ad096677591f4838f2f343d28bd70f6e20c45ed41bd812224ca0dac83f17ad063e27b86510c6505865158eb31442329492e410785ea226206ec7a71eba4d0a030c701027617f434b8b9080bb2d7c0738b2c807301740e380390e0204ec2d4838f09f22204629818f1efe2b9c0668869010e37143298061147228cc4d389571cee32940b080dd209a413a06ecba916fe2c8c3e880dc80c316a402e838f007222040c78ae7019a021c380813b1efe13e462981c710d23e2c1df82d3069608f417e81f700fa14840308ba916fe29d459187a70fa2041c1b98bab036a215a030c3bf0b52017401c838f1102063c57380cd010e1c0409d86b100c2269c0de8f82831f1edc8bc805d0072314c5d3859509f2071c5c28a8111020ca442285a90e0204ec043818f128e4c245e68d1d04b226fc51c8a47029e18cc7c5903f074a1f8212cc087174e16544d38deb01ae16f498a42518f4e41d20fac83f1659034641f8b4680bb034401c870102762114128805d10824e9202ec0870ca6165c12881f501a200e4380813b0dce29443db88810ba2323c59492d91bb2063c02e4251838e07d406885a9108a523c0438d6f1cb6165c32980e71bd629fc4d38a391d561e520fac0d1038e21142d480390e0204ec30b8e2b03ea523ca45808727564984984913283eb00e4068870102762114a4993a480c3194c2cb80390e0204ec4df8a4700c103460fa8087038e00e4380813b04a21dc412c80d116a22d549848b5c81a300e438082510ee209643bf81f5010e071c09d80d100e609b44458b23163e4c24595426d810e194c2cb81c700721c0409d80e710d20da41c18d95021616cc4d189ad19ca23948278145009a2dfa12cc5d1007109469f1803880bb37f402e89a283eb16a401c8a8f0199071e2d480390e02184c0e391270031071e01c8701292601cc09d81c700661b0c01c41c7807216a442287010c26396c6a480be82c300c401685b6815b25740a7405392da11aa01cc03900a6218c0b040538072014c0568389038d058602980ad071200e40b087ef07a21b7a0b0c0ad0712014c01c8161038f2b9c571416182c2219401c4161838e00e2056c053007202b443581610a2e071e43b886e82c31fbc3f8801b246242fa06dc4b524e217c2056c053007216a41c184d70c3a1ddc00b405382c200e406d80530b52062c30e405382c200e41c48053077e100c43b843302aa33f203fc7a7106e2e22029c0db02c2186403f8b7f170e04c455080391072021c2cb80530cba16a44228f8b1d2e28e451989a712ae4cec4ae85b121ee1a948d686330a4a06fc08a80ad11a501fe06d8aa1007220e4043805300fe02f632e8e951cb101fe0b0861901b62a8401c8839010e165c029865d0b52211472c89d713aa269c4ab8e772676322c03f82d3140202f4a328ba8831721dc68d81f482c3135c01c4157940234d43fa8e3481b700e457180390f2600e441b803929b216a401c8839280220ec26b818b00e602263d38e6880bb32944ae885900ba2152040c6a1194a257442c82f523f618d40e3889880bb0bd43198635038e154c44c403980a604ec2d4865d01b62a840408089019a017439a8161148e055c4d387a702ba00e441f947482c3014c06d8aa10102022402e85a9019a371409d865d139a21548ab82510b52033451c8a3d134e3acc72c87d1170e00e4845405d8b5203346e280870276211472d926100ba29fc25f816105ea094451c8a33134e255c6a3894f1b6a4e8c08d42519e1e1e520b0c13b0cba1edc457415d94963acc72c8b7f115e2d420abc5a901b602240668dc50102014c32e807301d61dfc65140898102036c2d482910112055c00c877119020d541ad8d951bc1055e044813b01020a4442283fb2749022609d80db01020a4442280890ee24e9442080870706365408581570ad2423c93341578112211409d808105221dc441f93a4811321142d4813b01b60a441c1835d04ca099c0ab801901121bfc043810b02ba011c25387670f8e423c587415d82c229fa0abc5a900a604ec06d80810cba2a84148838306ba0994414861d01d601cc90186df24020554258811d04a21d9a040c08102ae1de48c0415781b6014c422865d02ae291c52289a71a1621241df807501ae16cc07c883d25dd055e06d85a9108a02fc040837d1542014c09d815d10b221541f787c702ae349c46b86df04ca20f490080870db614542588571206215cc2778a5682bb0df42de861d1f223d8c69383ef1b1e4982040c0db1542014c09d85a90cba020405f815d0b5203345508053108a19745238a452676342c2a3415da47e21541f787d11a4e2e1c5d4810b11863962040c2b70b52033404380db1542014c32e884524c201746c386c5118e014c42292610b5203346e28087154204ec32e923f1c420fbc693810b227a02046fd405d8cba21149d5805d004e30a481040db80a604ec42285a90cba) (ReplayFast.packedGroup 6 0x28846858ca504b21514415801b025a2e8a022c41f08de2efc0438bbb010a1b9c53c88130f6e356c3e88a2314422ed48468d0b194a073c1bb814916da0fc402282591726283c07b4045810a021c5dd8813144232945148c310d720112237c8eb083f2ef42048feb176910260ec82cf847a51a20eec5cd0dce2144042808717760ddc0ee8bb702922db44098d5b145228841f88c31194a0112145c5550ea9011604280871776356c3e883ef07e621541ae8755048a01120eec3770bf612b460385ed007a0a2c8de4149907e076a07cc377010a021c5dd8adb01ee052459280f9259a12f429b840d077e183c24094131a21052607b8bb3167e0b3c5c08149042e10248fe91a301ae0772204c0871776021407b8bb3167e0b3c5c0804d0292085c634824519620edc5df88151452349456b82e514423294098837714f2148471f84091a22191c24085c901ae414a204c30f06520efc1668111079e09c42a28d6708090ede40a8a2b1aba0fac9814149809a021c5dd8085102a28ac6ae8a21194a28a46ce8a231a160ddc53c834b190a0d3c97483bf16da035c29088491abe052408586ef0dd636448168bbf08ae216442a83b70ed21d245da42cf859e4ba423d87491c7d0b3e0438bbb010a20545118d0b059e468c1df91fd109211ec70c42cf810e2eec04280f7176620545108ca506ee0b3c1078cb1177e0d741f78d191b1e21645d1869b24d50b3e1a4813101ee0ddc56d809908e20b3c206823d087a0b7c68c8111242e1f8c04f8e8506c50b7e2518d3e859f11c407b8131176a09043d682db177204442518f6482230ddc68c842f267e075496440f786ee2b6c59f80f71392468c1a580d70222103471f41dd810e2eec1bb90528223085c59286e7010a021c5dd8a790a4207743038111170201347208a29145634946ae8ad7028a0fac0a482cd037e07bc16588f883bb1a0410b8b2506ee021c5dd90531aa22e0207bc377167e0efc1ef91fd1db214840ee8b2501ee035c08885c308f62e0429086e70b5202140438bbb14f239040268a2b1aba05243df8d1103361542088c6e70b5202140438bbb0be6181c5d18b811c8201345158d5d029205140888d11033619a447181ee81ef2c942908ed90dce16a41bb8085010e2eec53c834f01ee085c16f8607170239040268a29145634946ae8ad71a220b3c504855085bf0d3c4ed82a083bb0f7c76c91fd03f203fc3058e8f0b9611ec54e4085810e2eec1b38151010a07745c98409167e0dbc59281f901fe182c25e94951d1e468c16f8a25153a47f476c841f0b16519a204c15103ba10245c942a19a2a257a0eec5a9010a05441b3808717761edc5da81dd02620dbc59f823b249e3ac45db8d91177e20443e88a23145232cc61882a083bb02140a88367164a130c0ee8f9905a32a7413d41dd964a05443db8bb506520d9c0438bbb14f20774135846f06e219943338aa5128507762d48dc5174602140ee8b6d14f202bc16844c382a202143db8bb503ba2db42d48a7909c236140578ba31b8a0b464168bbf144628846858ca519ca1c5c6da82599ca20e4c3e741dd810a05440ee87b71eb22ed20eec08717762cfc1b7826f164902160428e3e81f3021c5dd8bb5164a2ecc53c8e0101fe4b34a4a931516da47f41078521196233ec5df8fbf102228845158d4f194a3acc78187c31ace0bd42954085810e2eec12c8b3f06de2c945d98151010a0efc8fe80f9172620b407f84811446342c16840f98cba0772042c151010e2eec12c8b3f06de2c945d98367108a0d341a580fb259a035c11a840d1726021423b849b01f2338c416449b8c72049418089e324722b1c2f8446f84763bac1a5425982a21edc5da823b010e2eec2378845090e0962237c15108131edc5078bb485a33a242e4422d8e42229444b415186ce021c5dd8b5706d60db459f8b25045a10245ab82d101e61e0471f40f38c1e0544079812183e20482168c08717760b445d9808717762e044088a231442032c6528b6d1fe62e8c41d8bbf1f7e363c8fd8f4305ea14fa204c22d010e2eec1b68b2506d62cfc1b3845d174610240658b6d07f63d2c5db846f1702125c40889f1145228845dc8c31194a20dc5df882b0fa23a8c42b8cd50eb61aec396849585e22842237c08717760dac59f836d164a138471f446b8d361b345df885510b20fbc3e8913b176d117630591c6845b021c5dd836d164a0d9c1168ff308372db40658409944620b21f6c03d18c508b65c9822d07d90b465db912b081108b60438bbb1b420d9c0438bbb06d62cfc1b68b25174629e46598d0b01964bfc3df87bd045a2db413883fb1e962edc4088a29144230c465288470f4e26dc3db8bbf176a3a8c3e882d109c242a48d9441985e21d6a116c22d1c5910261008b6c87db21142439487010e2eec6cf8a391d5652ba0cec19d079d07fe0ff8a10873711bc47c4389905e2efa1c3c72d08850df6043881517750d6e5da883917a90d5640a8a211a8e4fa445b433b8ee612b4096812b08e64ff422a41ad80f217cc0d6433994563acc0b0845d11310c4e6a7816100850bf63df862082ff05fc2e242f393ae28e45238f030de22124179852f0e310b762408e24858b12bc9124001801e000402942a184761d2422b823b06f23e7406b85b5100e37143ab8f99048a4ca2144c96b1abd06566b28b9301ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21c01a8221177a2eec0428815144232945df82f501ee2d5c5118d0b0f7e2ecc7d08a2b1d6629e412a84cf04e21984378425584422ef404380351776021440a8a21194a2ecc5df920704a908860438bbb01ee2d5c4178bbf088e2e8c110836b167e36240598bb7006a2ecc6c7846b87de44ea110c087177620545108ca5105e2efc110903c888f03dc4178035088e02cc5db837f123e11ac5da4221806a20bc7df80f704422ed4223846b81662edc18c8fe4844302cc5db8035105e3efc5df80f7106a068c110444781d6233a18cc25f18ee346489d40b386322ef441a80b2886b1d5c3ad872b09390896703804e8447119439088110b0236cc5118a290446089410e8d9d1162134c39e85dd114d02ce18c8bbd105e02ca20dc7a904c502ce18c8bbd01ee2d5c5b6831f010e2eec01a8bb3177e02cc4188bb90fb61ca44089051130a28846528f7b258a359c8fd8929088d02ce07b8b6d063202cc5de4315a6f60c52059c8311772021c5dd8035176620445108ca5145230c451188b90e522efc07580b30fb62afc49b905d258a359c135854d14220814248898709fd0ce641780ea863303dc5ab841b10762efc01a8bb30632288465291fb145230c41cf83390d5a20fc5dc905d157e10ce1788898867320ec18c8a21194a2efc7bd8a4283b70bd419c40f98fa61d9207bc46b177a03dc3af8bbf03b603e412f922f086a0fbc21941db88d61d7c5df80351766021c5dd8bbd010a204c5108ca5240e288c68581db177229e45c9848702c20964a5740f783b62ee407b8837177d03de5db846b177a021c5dd8035176629e445080f688d7076c7fa42d98176118a0edc1db0ebe2efa0edc1db006a2ecc5d192a91059085611a82150696321416c41db886a1e3c0ed8035010e2eec235875f04be099c5df846f03b20f8c90b84a307de362488e44a386ee278c678842f025a4cfa237c75f108511ae5db8435048a13d46188a29105910d61bb8cb1177e00d41dc8d1907de496c4168a21194a447442b88591772146c25a83b28867021401a8bb3010e2eec6a28ba287ff08d46d743b986ee0d7217fc3270885078e5108ca5145230c40f142ed8f621ebc131426d8be648820f1c7d11056125c66a81b78eb61cb450841518c160dec25e404585da257a01ac26d0f8e00d434d8151177e078c022887f177a02142618854808b021c5dd8151177e09b401a856f0d361f1c0228b5705fe32ec0db87fb10aa291c6a78815010e2eec1b5836d167e0ffc59242ff8772021c5dd8151177e00d434d826d0f8e00f417f91bb086d0ee60438bbb02a22efc13680350d361f1c0228b5703f22c941b6908c82a300d4433826c806b011401a8bbf07720544724441f8b4226821dcc087177601145ab8813144600d45df882f177a032c799419587021b7a01ac045006a0ee45de4053964a02140438bbb14f22e4c9d48c0d1cca288c2cc81951966342c2dc8eff00a500d60438bbb008a2d5c43f841f03f22c941b68433109e27041df83d916da0c7c1058b93106200d469e4433810e2eec0228b57083e07e4592836d03ce191c341870d17264ea46068a2b1cca35744848dc4883f0114518887f010e2eec13687c7008a2d5c20f8f3f08de0f9418d8b25086a30341f78ca8883f107c43f8087177609b43e3871b0ae620545148a211d9632941bf880510ae0c3c752441f90fe2144136804516ae021c5dd836b06da2cfc592928708de270438d858712b634643fd83ff84be447a1c4c3ef2239078e18581e30ade006a1bec2f10ea90b5e3ef8729114a41747bd81cf113109b61368bbd106a0df41368bbd10fe0b5c0228b57010e2eec1b5836d167e2c940fc846f250e11aa1becb6d04da2ef40228b5706fa00cc1c4437d86fa107c69e837d17720ffc0438bbb24ee377c5db82451026327455f441f84da3c1c5de437d894609b64758bbf290e011453c831904da52ba16bc04505ae2ef41be8bbf077329e418c826d149e2db21bec08717760b5c5de804516ae0c6451183b91e650c66042837c85af011416b882f14622efa16bc319164a21fc1ff837f02fa38f416b841f177d05f643f8cd1142610c40fb817c883f021c5dd804516ae0db443f857307fe161c00d81f3106210dc40c8d7b061e326a18cc87f07fe021c5dd804516ae0e040fc94c50866284c41783d90b0e162c5df8b6d170200cc18c801b1062447c5dc825f176e19044f88ba287ff021c5dd804516ae107c0a8836b06da2ef459f8b2510fe0ffc68c846f08d6161c4e0446f90fe1a0c3448f3f0d0e0f94348446b810e2eec0fc871b1b1211aa20fc40308de2efc1be8bbd008a29e4136841e88df100c5df83ef08dd13463de88b6894720c45de446f810e2eec4098a21194a44747fa441f87f62db2181c7c104e107765c08eb91c7d011602280f782922db2022c0871776107c2378bbf010a01145db8813145635745108ca50946215c42c87c71af603dc35d8ba303ba2e04181922f13c62cfc9618b2486070ffc68c923918ee38a49388c0e81ef11bc5df841f010e2eec0228bb7094602144098a21194a215c6bd87c71ca213441cf8a231a161b9c53c8259115a2e4c2e680f7245e026c66e809d046e1004285812f00f60c0c3d144d1810a31f4261ca471a9e0df2251c377010e2eec0428a7907de0fcc91791bd19e203e44098b931446) (ReplayFast.packedGroup 6 0x1d6014880f00ea02fc5ca85f70322135c0ee41918bee018c03988511da2323c92284991dbd02fe01482c700962114380888100c6130203ac035002e01d40c88701027602fc5aa8b5d16be237c358872910b5064601a8075002e018c5e19353174a2f142ce93ae80eb00a403a80bf058e2d4a05fc029017e0b1c5cc40bf806a1c0409d8029017e018c039804b019626c434b8016817f0b1c5c84075806a005c031807316b22f0c5d288310b3a007c55080cb136237e2014c035002e018c03980390b2e007c025802916b22f0c03a8ba5092e4eb47ff4075802e00e4025801f00522f0c031935316b221f401a859700e62acc5938c3313262f047bf883116822f14026836907061ca49c18a1511b627cc0a28d3b26d900a601c801f105e00d43248039003e21f4025806300e604ec3508029155a0062014c13b0d4200a400b40198322005e031807300ea005c5be8039003e012c419803528da006409d9047017e2d440fd8b870fa203ac7a6944b092107ee0318073002e02fc03a8b7d0072012c00f801903174f3c07540bf803201d400b8b7d0072007c419803500962e0c43e838f071635a41f180bf170e41b43bc88210cda18740b5c159069902fe03a801716fa00e400f83e3071e012c5c18019027620cc01a90470c9251b43e88855148e291452589a7133e3acc2d893d50c66070c23384410a4a4ed483e8c40803301d400b825516f9005e00c88771e560e0c00b84d70eee18040c5401980ea02fc3be813b00c601cc1c187f707523a4c0668019003e00d401c8b9117324e8c522891101962d4a05fc07502d602fc031807300fe211428d418787060d7c0fd8ea8817f02fc0b5c783075201fe00f80391ebd01d603f816b0c1a061c09d851704e60afc54f83a120f24914291853123b24a0402b860d1ad2346420a926b0952158403a8c6b154e2a8c9a545318c1a0e8400f87b715021f448ec8f3d11ae349c122812d262e232c34d8855255e291c522883d1cee00d413e87bd083d14a61d0824e8a4709cc30682bf0742007c83c9132857f47643068523057e396c09d852900c63b7c039452980c623fc039452380c601cc42288bb0a37012c0754517830e183476882bf24c1061e30684d682d701fc5bf85f709ae01fc5bf85f714da04ec1638b8302d60e3c1d08cff003e061c5c393ab0fa2126459c82e910aa291c5228e7704fa1ef41cc8035083f19344cf8d0b00c601cc3df89dd054e32643728635074e42bc3a943998bee0e3ca6742e98d361a8454c8034830f01fc5bf813b02d617dc1d0801f138a45ea0b5c2c700fe2dfc5a8816b10fa0e0c67f806300e62304032416b80c601cc5a882c700fe2dfc680839900c901fe03f816b058e2e0a0b5c60d0706285c4138cc51102491203fc5cd0dce0e0c03f81870c1a285c50f8ed109ae007c09d82e9006a05ac79e42e98c1a0e0c50b806300e6061c50f84d7191e03ac414940301be107c36e8aab0252083c20a8e1e82d7007c1748e21148e29143db87bf0f7a39dc4cf8a81179a087c13e851a80ff0e0c54d86e700c601cc03f88331062510483983a9006a14b42ce8b51063e145c5c3882f02d5145e43e8ae7003901fe00f807f0a4604ec14885168a4750043b88ae28a2f01fc00f806300e600cc5a8917b09ef0e0c56d8de280ff018c039851700fe47bc09d803327560e545a8407f89ee007c03f801f0a2e2ce42e68b8714da0e0c373806300e604ec3e880331c422d445238a451cee267c56d821f04fa1ef43df840d00f6120428d80351e3220f42e48aa917121c4c36e93c1048a08544c1451b9536018c039859d0c9a253228bcb87003e018c03984f729b20adc09d8b510fa213e60658a451c4113de8bd801e89df085c78d44d98ea6032226ac833003d133e41c8034898720f401a44918e422e12064c0c90c9618da237c649184d111e5508ffd003d107e51389832341095601c81aa849f1edc00f4221906600d2109c0631bc106ae417801e834f20c400f416ba0fa04ea0a6cde314fd052629d87a2820717dc94c4063908220ec03180350442093c12a838307f6430c6ca8149048a524c50c883f029a084c20f816b0bee04b40818481226a0ef401081a703563c8a0b5c16b0275107e1c190c3048a0fec09d900102d72a844e6940b148e29142ce8e7702d619349b6414d87060884a498a1904aa093c6ca810b218620fc2b4841f048a052442282690146027c0a686112002480425c847922ea115429d8a5e829b04ec01a84470bee0534081444782162a84847940a883f2864422803502763ee42fb908f15422e945d48f85212907ee0ea81fa84ab00d4a498221107e04ec1c18d950ad243ac085908f226d093e1638221907e20d400f80391edd08160398b7683bb04ec5f340fb8c560c8c20f40f7849e081400884fe81670dec4c780fb2891021e403873b21f90216254801a80a70c8c2214035810e2eec07b8b5704422ef404288151446032c79a885104422ef43de80b3176e00d40ee8fbf17662efc3568221177a03dc5ab80871776021440a8a231a161efc5108ca5240e3e840658b6d145234947658a7904e210143ec8e1d10ae0bc48959001167e2c9435487b7050a1ba45da8b811d72014a0eec221177a021c01a8bbb010a02cc5db881517662efc5158eb31442329412a900d02c231ec0ee848684ab)) (q (ReplayFast.packedGroup 6 0x6454f838f0ac60e2c67f813b003e2a8401c8061101a01fe0e2885480c3005c01c80290ac6487409d40398052006454f838b003e0e3c67f8aa10ac604ec0138017006f00dc026806300e629d45d287d10b0221544258a47149625f4759857505f900de030802900322a7c1c78017006e04ec593803900fe48748d788288073018401c407f802e12fc013826b0e9a1e2401b813b0052006454f8061164e29743e8801f243a2c8c04482e9006a030442a4061804e09ac3a680190052005c25f8fd3072a1e22013c02900322a7c1c78017097e009c03f91af1ad20e844148061019a03fc0b48103153a0a5c8fe8584819b00640148b1900961b12044c0190052500c1cc86c480ff009c01b813b0052006454f801700fe00d4a01921d164d01fe013803702764c2400b4037802e00a400c8a9f071e20e401a887723de28bc4178d01164e46bc00f8aa10c9a312a013c01900520e3c013807f006e20e401a88770b3a340459e4037802e00a400c8a9f00fe2d042c08a61004e201c098874d027600dc3e888551856291c5248a4b1cee3b2c7598757007220149bd801f05ca188203fc02702621d340148019153e005c0258089027600dc0b58039019a007c922807f00321d3400b84bf01e105ae01480190096167408bd2d30069033601c9260811300a400c838f107200d443b882f0b3a34049304027826200a400c8a9f071e009c04488770ac6340459e8cb108060a3c78681868113009c098874d0052006454f838f002e12fc09d80370072007c0308cff01121e245a0839900fd0226014838f00321d340138131027600e40308d01153e007c01b8017097e07ac92280f100ff00d403ac64d2125018600c8029167a4984025c77f123100de0148019153e0e3c01b883310fa34047df40378d3604ec0148019153e0e3c031801f154217dc67f80df0cae335ca524027806e009c09d40398052006454f8060806f20e401a882f003e00dc326802900322a7c2e68aa11896005a01bc02900322a7c2e6882f003e2a8400b8b4129b22f0439085e2804f005c2e6802900322a7c9848e47006a2a8426a4019809600dc014838f002e12fc01c807f10660e2c1f18eed006a371404480cd1f7e01d43bc8019055e1c845e18649004d0066014807f071601d43bc80371066012c77680891f7e04ec01c84db00322f0203ac02900fe0f8c1d0887d00960e3c03a40cd80fe00e40d34089905e01fe03f8039809600dc0148089003e033443b803923b607ac3b8817a8183291c52287bd1cee09f420f40398096022400f8039006e033443b813b002e12fc47e8b95172248745cc80c11be200d2066c037003e00e45ca804b00520e3c00b811715ce2a845c880cd173200d42438c4a811300a41c7887d07420f8ca25807582d619b2025c03700520e3c0258039003e21f420b8075289615ea03ac04b0072007c4178037002e12fc014804b0072007c1d0861d106600d443e813b00ea136c5e090431042006203ac029006e012c01c801f027620cc01a8597002e12fc1d0861d07c621f41c782af0e421c8c03a86a10c9220840134075806e3ffa025c80f0096077441b80751735012e01b80290096007c030c52d0715012e01b8851002e12fc47e8b21172a29c4014806300e637c480589d713aa1edc3df87bd12fa342c5cb89dd054e0adc4b49259167500de0258039005222041c7803715ce3d3a01bc029009600e46298b910e0204ec6228017019a2e6401a806112ae291c9d1402980c60224025803700721c0444080291a3a4d0a044c02900c601cc044818b00520a4401b801f00720954044c87700520e0c573883714fe06aa01bc08900523a2c01b406d80da10da01bc1910112005c0318073101e00dc30481df003e4e9455081dd107200d48b585810c9a30b452941df806e18244178212806f3b44127808900c600dc5e7883109ae1f3201bc7a7006d064603180730ba2064400f88bb067106460448ae30052018c03985d101d61de4a464089811221dc014806300e60a4476f40c18a92295a044d06f005300a441e8029107204ec066808903be064406041df83be0332060c02910720224419801f0276018c0398b591542236405fca45139902260148833003e20e409d8017097e018c03986e7011202fc4e692fb11b2291205fc029019a005c25f85f7017e4b443a880c1239d02fe0148485019902260148833003e1b9c06680630d362a8406f848480eb1e9c0d54029805202fc04481a7003e2b8c01480bf16a6007c0fd8074834f20c494a4089805201d437380bf16a6069c044801f289620bc01480bf04ab018c9a1408996a6018c03981fb106e1e4ca6c808883f7018c03980cb13aa1b9c00b84bf2015069e0318073063e2e6400b8dc517223f446fc89b1142a032c0d38b9a817f203c13981dd105e00d403a801f0c9a02fc3738aa1002e018c03981fb0b02312c12a427384e6005c25f80750dce214405f883125f615a401a86a100c601cc4e68a471cee0afca2592cf1e3e3d342ce9038857f01d442886e7042509ce05f801f00ea00d432686a1002e018c03981fb0b02487412acee916a907ee01a80750c9a005c031807316ba2ea406589d51c6d02fe03a8035002e018c03985f713be04ec3508ed1003e193405f891d16b902fe2fb8ed113be04ec01a8075003e19343509093002d) (q (ReplayFast.packedGroup 6 0x122c5108ce521a621e45e440d5906e20bc9488513080603543f8801b10c20ee43f8922f0ec21d1490b837720d2364206ac513080648bc41b882f034e03547148f450ede1d9c3b988111446342c6c8801b281a091441784cf06b2011c0f081d508a2115443787490306085c90b853b0a3e14a41a4842e8a53133c1a685c9077e32647c588791729035606a801b1c26099c8de877306ca0dec74c40d581aa12dc9fd8763077103563b990571ce2129c23e874504ca08f403e80f501a9036e1e887ef10d6036a292c14d0f4a012a291cb2720762c8a28fc38f1661127624e897112ee118c12682f88a37160463d86290df5146639487dd192d145e2ce939c8a2720bc5b188371cad1446194836d04f2032c59840a5824a2fe405290b6860b0c7c182450d9022288c659854b1a4252e43aa45098a5e201227bc5fb007a39b400d430799f60c1c4f144ed8b2a22420abc69d02ad0e660128398819f0ddc06740038642000a099c6a7026504761fd811c89b7165c6f544d78c4e1a5226ac6271085130631386e08043189c01040238c4e008a0c1c6270a3d00d60c180348937144c01a44998cf600d2248c67d006912262868034890f1b5401a44858d8200d2236c6bf0069119e33c8034888f19dc01a44398cea00d220fc6730069105e36880348753142401a43a18a3200d21cec5110069055e324815680a3194ca5e402b805601421ccc37b093502564198094832f00440cb43959b16040a001c003110d0c7604f831c823b0e0408e429b86fe0a6a18bc3170b250e3e60f8102871752ec081438590d649420b8c60702e1063e2cb818e87070dbc6e7433980f6281217ec02d117d0ba61bd8638800b001421c42e5a556018a16ac02f10490b1e01887f2857f204410241959a32065215bc77b0b190abe1bb92c8853f0de4a2642978de629da148c68b075d0a3e6d2816484f341dc102427385aa05aa12dc69b02163f1a12ac8111d0235e45108a2b0cc619846528eb30f7e0bd4806852a827b191401a40c79022125c5108ce5027a031c3f287e7053d0926631803d04b60922127c5f10abe372402d4249824a0e141b0421382d23d2407841fb82063a8c5ed419986ba0ddc1bf80ea802f005c0cc4095802e0252062c0170189001e00b800683d7005c95a41df802e514a0e2c01721e906ee00b84888357005c94741a7802e4c020d2c0171355064600b93388317005c89c4187802e45920c0c017119105ee00b8dca82d7005c5a44169802e2f1a0b2c0171519053600b8bde8277005c4414103802e2f92078c0171715037e00b8622819b005c5d640c1802e1892055c0171739022600b8b6080eb005c5974073802e1e2a031c01717b1018600b87848097005c5e84039802e1e3201bc12d1ad500a64208034803300645e44027802e09e200fc01710222f9200cd03b175d005e00c80611062007c0138029007213dc587804b006a0184418801f011219340318837027600dc039859d002e26c44ab8d0b133e291c0558c98802f00a400c8027037600e400b84bf00ea1f1c2de838f00c20a4454f84f7144e026402588370db604ec01a8f97209e122c085839d259102260148019153e0184418801f004e13dc8b54075803200a40138061153e13dc418801f22d601840138019005206ec01c883702760a4400b84f71062007c02585810f6e2d0c5d38b2915020922030c027005201d4a1a807500c24a440148019004e06ec54f838f0bb101d696a80618052006427b8026809720cc00f80190052009c41e8f0d0299009e01380610069009e013804b179a01d400f8831255901d601391330097009c01c8ba90b3a00a400c8a9f1786005c2c080370b521cd41ca804b01122cac5a2801f009a193471b89d713aa25f44cf902d23a618cc3d3846c80c3009c3ce4039804e00a400c85f70742007c01c8061073244ca030c027007200a400c8a9f0bee0e8400f8a2f002e12fc3d38bd700ea01843db8bcd00961d2411a816480eb00e40148019071e33fc00b84bf00f601dc1ef840d26821e22030c029071e01842a0818080c300a400c85f70742007c01380391e46040403e8481226500e601480190bee28bc0dd81a4806f0064014838f00c61a6c01b80390bee33fc517813b0d4200d4a0181a501bd00e60148019153e2a840d58060806f00a400c8a9f071e203c01c81dd10ee20bc680803680730064428806100522a7c0138bc3007217dc2948bc080c300a400c8a9f088d00e60148019153e0e3c8758089006f2a8400f40278052006454f838f002e12fc031874d004e09ac01c87890112007c0608851006e1a6c55082e91196037c2fb880d1436086c2d78a470202215c1f7840d11ae210c03d8481041a283201bc019002e12fc013826b0e9a00e43c48029006e0e6401a8089153e030400f87d110aa291c03a8a1a806f005c25f802704d61d3401c8789011200a400c8a9f0182018401b801e8183018400b84bf004e09ac3a680390f12022400f802900320e3c40781dd10ee34045494061802e12fc013826b0e9a00e43c48089003e00a400c8a9f101e1734550806103ba16ec01a859d1bf226d465888371862091453d871280c3005c25f802704d61d3401c87890112007c90e806081130064014887d00ff0f8c27640618e9a00a400c8a9f101a173400b8aa100fd00e600b874d0052) (ReplayFast.packedGroup 6 0x1d24117823902563cfc91289c08283009c08180110d2615c42c387091381024e2fd844e80e305340088525004e040c02d80db0d8e3ecc0b5814d00221494013810300b6036c36387a901e220bc049814108ae0ec436780890526042c0928075009a0a34073807085271b1c2f8428d86d209720a0c0f102d61d2410b85f10216049403a804d02820976367808882830da4073853117f9024e078816b0d8e3cfc0498749042e08f40448141106a17c403a8205021601341b480e7063e2ff2049c4470b2e1a1c79f864701e21b1c2a285cd0b52059422b8539090610ec0a088350bd201d48ce82050e1216c42b889a9135a1a4c6ce893f0e9a0eb425089710bae022411e91b0804b00943678093138108ae3238d2d088d036e24584b5095212bc031882f03ba08ac078806303ba24dc4fc8c6526be05ac03986f700ea3cb41d6405b8a4a009c0818011105e346406d825d06720d64349805b1ac201cc0128749052a0a4c1468239106a0d8c160812d061a006a1accead0ec605ac1b2835d1322179c2f282210b2e01d41b385a910fe0ddc38e808903ce1074073884f0c8e075219cc0f109165044756874302d6115c4c880750442165c1518a6701ce0ce2151d1bd05450976417814d095a018c39485fb0916077449b89f3044220d42cb820515fe401c98b808881b7009c081882f0a4a1234a318525004e123400885fb089e05ac68c8103105e0774211814d0f5605940318729044220d460e8597040a17a403a869b007a0b8c1ac83b901120c7c12e8e1112c20f0c1d183f313fe036a1acc5fb0bd200f42f6887f06b20bec2488707086d132e0ee8191236e09141dc448d9a32004401381030a4a123454e816b01e221fc110827b106a165c03a8205009a132c26c810b025a006c13391bd07720d9c04480e7063e01c47ef8bfc89b317c41b282670079132e0b580f1009a08842cb80730e8a1d0c10b84cb055e0d940448245063e2342265c457021604b400d849106ce0ddc03880e70111124686c835d13320bec23b8cd1086112361bf8e3d0545121e11d83792651114e3b792711c523d14607444f8f0236b42f68f7902550f9e8b7802887cb348c3b543d18be6132a19cc37701110c1621c846700f90a8e878801a84bb039c1b4830483cb097c886415b8e5e056a0c2c18503c9075603a80ab1be603c20bdc4530a39056e39882fc819325d49c1872f0e621e5c48b40959a820ba2008c01109ae0772025c7751b5a49dc12f8bf70e861fbc2278c3f07a2011c1b24011890e053400880ab02b60754044852f040a0a8c0258169012a01ec11e87490e8a009c2118773020603c4241817b1cb210ec4ea80c904410256243814d002202ac0ad852f040a0a8c025816902ca009c21181030f561ea40bd82210b2e02544ea8a451cb2070c42e80f10b1e1dcc0c68f56812b08840b2899f04ba0252151c1690cba1924110810283ab0754297820483ab0754032409388ee024a0eac48702ee056a0d3c77502ff097c6894177a49e012a0adc14d03aa004405581a700c605ec62b822081fb11f423991fd1d861032008c1a7106a05340b4820508460884350801120e203263d487ab012a1e640bf4011890e012c0a6849101fa018c21187ab0f52056c22b820504420044927816a802305a475c80f102ca13f439785a300221a842c087ab10aa212c5238a4511de267c24680c91eda05dc1c9841a82b7012c428816904421a84102815b0e861dd40c8804b0e861dd40b585c902d23ae407885810b520594966820d037601d404c804d087624b4279817f12f627547d184eb12d905fe0b2899f09b202520adc3e307ca33441f384810b861d0c3a485c90eea08fc872815b11c103f61108491040a121c02581d502d2053407e80750d421f6ca3b907d148a292c2d185a51d6613ac0b2809513f6106a07ec1690d421f6c428947720fa29142ce80cd0bf23e9c84e817f235203f4240874101d601f419c82a30129132ea4b80cc89230814243804b0a8e018c0b484910d42012c1a8864710a203ac265909301e1151e0b484910d42191c75c8423212203c226cc2ad09b114fe014820489af009c29f443d8bea11fc88a820d14b60d4421e807b09ad0b7616e80b28a7f20bc0814531863e078220dc7ab083514be41a81a685e71a8417941d5834e202c0b4814d106a081441781dd02f608842118e33148a267c04a879903a902b605689a28a5b1ccc42b4529818217a2243c7350a491146243841700350ec62cb822084b70da403a41e1906a08120eac3b10c75060e4cf818309fa18ca0c1c99f1342053c192875281b722743d040d58a2620dc41780d501b60e14430929101b6060c1dc8267003604b46c8418381b6278c43580a1014612d4915876f0ece17c41ac812b020a1144912920b15b601f206ac82f106e144c2678403245e069c06a80a101461fbc9489109030638a43b78767242a16740ea81e106f60d7c900825b047a1d0456392250e15096e98e8749292a035c22b8a1c83c320bc5c68b4b048a2cc44088a291a4a07820eac82f242a09144088a2119ca28a469284cf0f4e2d1c5c481e1165a0dec0ea835f04b621ba0f0d21b050a085c401874908ae04220eac4cf06f60d7c085903b10f22f120c1c7ef0ad621bc0c19137099e16742458811144233942ed810b1b21060e5d78811099e)))) (q (q (ReplayFast.packedGroup 6 0x2fec5118a2114561cbc3988d6519ca357470390cf260a043c06b80d90b92110c22b82a70afa0422087c04d070605140f7810f07350a4e21688110f962884652840f22de00cc5b540c390fe1a0c149880101861bb420e85f30b8606b418b87150e3e1b1c0fc8d611585030e34180c3083b0a444e040c3866e34642f98aff0036099c93683b9100221fc0d680c306c90a4e11088310526113c0e842938dda0884418883505260adc0e885591022329c207429390221bb41108683106227041498a21194a103c672841d1445156601988aa893f0cdc2f98f0512350e1e5cc91951735025e85783871341002e32481c30b621a748698e370016025c24f45538c921eec2e0408785fa021c1a043598d3e0d622a8c42b1761025e32d809685db0bb43d88cb30e46531c2ef89a106460b1c2da8333252d152e67d8125048a4e142f840318d5a1aac42b818305e20c7c44c402f8a663aea016c031005a00bc8d28a648a9334d453a45479c661a84110445996be51645ac43e588c211641f282628a871ebc3d890e70bbe098a1bdc323058e4d1c39f40a58bfe278c1bd80a48a7b165c32a91fe8a7312242a1453196e600cc5ae452f88da318a292d32718fd13ee2fd877309f5101e777840707d90bbe69082ee87570eac27f439d8b1611f41ce451d966e092458e44fd839e10ca26cc46d0bd10fa626c83e90fda00f21f4c4d907d2355226cc4ad1e8a136227dc4ad24d1128628484a089e736d444c439d873a150a07dc5cf01f5136601e8c0688bf117c48044d78e4a0bf2265d10b1021130693386b1253d12f64f48cb313424d1c62644b78cfe125c52a42d999ca16547ed90f7284e36f416c44a185de2012185c77524ee3ab4185817e893b165c35a858f0caa511200ecdb30039124e828801d1b660ccca134491973643b45c8448fa99a2dca07bc0f7157d014e1908052823f0c7c3728753124e047c153448d8c9e327a241c4eb1111111662c8f05095a43840968e291c0a13040958057249103ee48180fa801f003c22286f488e32d7c5a88b55292e2d72227d327088f36248b79266884740fc6ad8ba8883b490493386b122de413c7cb859d05ea4fcc9fa8559091e240c0029264881f2d545b290ed16bd102e40c8a2119ca394c5c78bb109261abc7ca43d998ce0f5e8b788550d422e9218bc53d062d095e15080990b7e1794695412984ae04a21eac83100210f4639087d3192d0eb60e791cc86d3099409443638d4242321acc6a308090176596805d06da43fa19cc81102d10a4e345887f03f20a4a18accf504410c4e2389416861b44745d542cf8596271a160c83f002100861e983bd004200a214ad07b0131048e0f8812283db23dc0f642938c164a242e1428d811e1af212ececb194a06f211fc7d9103908e66e9822080e31a0c3058070845f0f6411742338b020c547a4422f90fe111c42741e1819a05a400b94430df1048e09186031f6d07561ea83d7244106f635686ab10a620149bd8e1d037a0b220d3ca21194a1a84326831283071f44408898520a23a8c51485990b2a166c2aa86ad186212720b9d1770d4e20442c08ebd1af228a4510828f1d96339474190f7037e22cca41850482df16748b782f51b6a46642ac89288283183c25e412f906a4c6206dc41f139d02fe194836b04e502b602d836d16662cac593809f8d4e3a8a049c44916e9016e066836d1645009641d8b788023004429280270206016c01280aa809705bc09740258d06024c01280a3009601c4341860b0dda282c4e04025905e027c2938683025e270403d8481004a1d2204fc6830be601c2049c52701e2088441781dd029a1a0c03183d100e3170c24089c080b7053429280270206016c066859500e2024c031882f03ba20d411086b11a3208140ee87c90e52132c7a682eb0111024e0138103105e009c08182210022009c08180db0d0e01ec0ee842300b614940388093025e05ac06680f10b2a053405f809f0e92115c056412f97ee1dd4a10409f84d6009668c802528d2439411f917106ba0d943fc8381013e04ba06dc05b019a00442928027020601c4049859502821d243a1877510fe34644e08cd10c8e3cfc11e82db0466036a0a0c1dd0846016c06680110a4a009c0818071012603c42ca814d08ae12dc9df8741044202fc056c835015a081205fc6b109f6124c2bb8eb712ae23c2049c82f0ee6415c9df845708fa122c110882f03ba033435889c10c8e102a038c525004e040c00880a300e2135c049877320ae012c23e81e1073e06447fc8f3f1381024e013810303c2053403184d703ba108c02d8011019a009c08180930e52088405f825c8193103c20d40bf83ba1ac496e4093829a018c39484d703ba016c06685950f521eac01381030022059432384470d62060c05f4071804e040c4178525004e028c008810300b601c402580cd029a07742118093106a03243a482cf0321036e044816b0b5219aca62843103ce01d41b380e703a9032610281dd0a8a115c3a080ad8b2a1ea43d5816504421ac4056858f0192076404440ad8caa05cc05685b081930c7c0648e111346056c2da4093814601c4025883503223fe4a34404b8096069a038c0cd01e20534031882f03ba3eec4fc89950d2e088202dc5a90a4a009c0818011029a016c36380db00e22fdc04985e90be220bc34981410a72) (ReplayFast.packedGroup 6 0x40346bc420f83121a84418801d0a9e3a820bfc37f0eea36c40bf41899062007402d8b59031200cc9f0418984fe2c9c5ac836d07b22f14135837f061620545e18a231452394c84687291ab622e461881cf07de4db4746935b05e22844245905511320ab46be41138e2e00de16c854c803b016c0898377106200dc00e8bcf102228846528e33223a098494e409fa786035c1a18220803b044c1f18037259a04c441881d9042e4f0c06b805b003a12fc0248835013e1e944088bc517362dd45d58a210d4e1c5c6528ce51d46042617a8d670235027e8708178803b1e9400e8b9a806f20c4089837703b20f8c02d8109006e2ca45e78b4306de20645108ca51c66447494e83ef09460d7417d9216806f20c402d8037013e016c08981d9106220d401b92c1111e06241078198806f016c08981d9042e20c40848835111e4f0c06b837707c600dc3d2881115122f145968bab168e288451586a720a63294759929f2792481c17a8d6707de0e4c8de819906be120c90b82651ec64ef4088849b062500de089810906ee06241328b17006e0ee41b08039262e0fbc6cd92708313016c08983e303b2042412082db09460fbc41887a510222f145108ca50629027e3d28bc517ae027c5d54179860e296467d41239a321b7a089c05b02f220c4091811327e62f3c1178b7101d606245e68239253a3a8a11cc125124a20446e98a2908a230c414c85f0845f400494e90a6831f049449288111ba628a422890b9031d062667c8811144232942358d8f0619048e418805b031102160928c1d02462494042418f824a30c46ce90b70be2180c245818e80631f44018885484570db4596422596420db45a9418f9b4e32dc5cc417d88d621620bcc05b02262f045948b5b181a288465288310a8e2f3a089c83510624f34084c10900b620c40c493270471042602d8831031220445108ca508d60c5205cc581037900765c4801d100e509a038d305113101768b6827280b721fc02d805d106220d411080b902122e845f18b7b17ba25942cb872908122d940939383134228844f9881700e202fc1b68bb1166634cc2708b8e8213017441880b90d26088441a805b264e10240898531268610b43948ea31022165c149898520a21a6c35a86b7144628a45108c63091645046598c31194a17a463687df1d9217ec44c80330211044e2048831264e088441a826b06fe38f406181450b2e20445108ca519ca27340898ec90d360fbc1af817d031e2eac9aa8178831f4d6c09682c5003505e65118a21142a32946728113175105169938b9b17324b6c5a988111d460c7c5118a2914421ad435b9051117230c4652863109ea39443d082ad1421044e358904f1136217a061cb4f16ea2dcc5b487291d46165c40890510d6a1adc5148a21064230c465284f5092a3b2205cc05d044221fc41a805b0dce030c54a8ba116f6165c05c811316ca493c27d8071169a2a745c7881704f6288c5158b331aca35740738df7009a381c44981450ca206fc2eb8ddc8227102402e40b980ba088402d80c31742165c41a8b7b10622f8c54a8bb1249e2d342048b65024e15e440b8a23144232cc6b2899f0b3e2684672853d219e1cc40898179171e02e444e822481731dcc1718cf301921d0c23980b882271acc0c78fc702b6044c27641798b2e205c51189a10e6235948678cb30a7a167c4cf8a9502f21e7c15582258cbe1abc11241798b2e205c51189a10e623594659853d145635742cf8949152a21fc37380c901c205e49a6810f07762ccc1f786d2844b0ff4202844304e2194461140c380ba088441a883100b6030c92784fb08122a7413d8811085a4d0c5118a2914421f2c6598d25194a215c42a8c6d039e1ad4084803316ce226459b8b1d035b3874178828482132cd45a78b51163645b43d586850939030e02e8221106a20c4927840905250176418805c80e315e41b6822f1665017692080710b9a016c373805d172e4fcc5e780c316b6042478f8bcd102226147518a29144215546188ca509ea447417881cf11321d542cb93828213017408480c380ba016c5cb93c301ae20445118cb304550176038805b1022288c18b929500ba3c7c1d887a516be401c965405d862e4a544088a291b3a288c6b28cb300ba165c0d6846d0f4a318c6038a8916be2dd45968b8906da089202ec7a516be01740618b8880bb2d7c232942700ba035c0fc8381024a33e407743179022288c65993c301ae1e941158b9a845f07e494383ec845708ac36741ad9ed6165c1174071906249040389327088e0882038c07103a102a63588db5207e0bd41f78899227600ca038c071106202a4084cd89035902a6038805b1caa04244088a2319664a542a480a8835b2d6c9f9885707de20d489d855882131e949768b9a815302a4061c2b7106a1562054c0c3286241445c48465284e28dc07080a881872024249407f8b2e3ea2038c83107c621fc0ec837704421b3c79f82db08620fbc260924080b721fc34180c30a4e016c2f981ad26fe488202dc0c300e221fc03f8527044220c441a8109249e016c804812717622f744b293c5171d016e238932703d620445118a211aca32948b789cd1ca229d45d58b2300b61ad435b83931c0e106a084c0c300e221fc03f8527044220c434188350dce0a4c54a900916f6049c5d88b65171e2ccc5a685791c82)) (q (ReplayFast.packedGroup 6 0x76600e8813144627a44908a21194a28a46188d650f362fa45ed8857283621548ea81cf0aaa206c8738898821b0074373810d17aa2f4c14c8291170a280c4088a21194a288c3df8a810f7a09c447a8caf01962dc45158d5d03b244ac8008b4311262ca20ecc01d17a6280c4088a230f7e2a043de827101962dc45108ce5194a2e9c2ca8db5047e0f9a086c2990522076405f912b058a0c6467c810c858b20445118207053b032c6b94207803a20445118b8d1b8e0d5ca1384bd12061ee43dd84d683b30a6414881d1805a005400e88131446531c6b28cb313d20fe45c6831903a100b600e8813144627a46b2802d144233946528cb3002a2e346e38be903b20d5c5d782390b6a12f438b8db51ca20384103429985220aac14e8bd5003a2f4c54084bf0dce20545118d0b01963bfc3df8b7122562d0c15f8299174d0afe40a8a291d96288c6598a210b2a1c5c17786a903110aae15b80be853b0a4c148429987d24a42149c015003a2fa43d28be1056e20fc9984291803a396a145c4c3002103a6593900116dd005640a8a23196635943e1801513d200b4074401590120052141c01d174e2f0437e8bd2841f1974197832b1aea3c22074c20f1029005640387270029021e2618a7e802b1c9400a80868057007440a8a231aca4dd45148d2519662f245a58fc1298e0a7419e90c71cc239747e580e90e4a3f8c39c802b059a0bf211cc01d22562de2061c01d1016202440a8a231aca32cc4f4802d04722f240618be084ff0c7c800820484f7202c196832f198509ce1e6866701d229aa121c937157e4174178862a847327a46598d0b298e26843e18eff06f508ae35d929f03963d0a110c3cd1e423442105ca2127060092027c22104561c844088a03144628a44f48cb31b3a248410589030b2a013c5bf422b97522a145c3859508ca20445019161284e288c33280e1097a1ce41214221803a0d5c5c68dc717b61c8425e8a23003d083e51194c704171f0c50187c104c6177c8288323058e4d9461b4203a3a24a7a0f6c83f16e1076600e8d65196627a45e98b8d298e074600e8b4b1f822a2c626912908b624ec29a82d305f9062640a8a2119ca32946da8354828b11b4603410d94fe00745488be116620db40738817021a288c5bc8cb309b600a2097c2c104090436391881714463594a638543200d000618f80e70b2e37dc40b86550ca2288c5158cb31aca42c46ae85b5219e0d042eb82d511ea22d4000810d03de224a061d30d05d902ce353890d102a122c778409f84562d7a02dc1f3080210da00ec3d5105e016c00e8bcb018602cc04f8ba0816702cc061805b003a2f2c16e822116660bac5a6836f1032288467293c303b20ddc06b8101042e08d4829840d01322e3c14882df176247b41574127a3362662061c0c3003a016c09740c38442007402d8bcb16ca02cc0618b8f0f021fa45d085970c9220446fb8b3300aa02142a840c3803a016c5e58b650166493c5ee8a95102216045118a29144228ac6598ecb1862339475990d71762030c5999001024e05145d085970c9214f46118e590df6025c35181ec828b20c46e08ce117c5030e2c08bdd04d62a54246883117c6259427a937b100a1ea44bf403588f200d2059c1d1003b016c00e80c3028a0b7417593c303b202cc06b8235014e11dc1cc8831044220445108ca509220f5c1a1827e82ff2d640198b6e828b088402d814502fe030c00e805b106206242a78dd28313153c1cb8bc5172a165c9278bc31022288c5108a15194a4d4c7f983d682ff016c0618203106206240bf80bf20c5062613f8b59031202fc633417f818604c400e82390d4205fc1b142038186007402d88310a9e06245238d4f1ba60ce20c4c855099a0f5a0bfc7d90fae4fd46bc8eb5253e07040cd8504818708840c480c3278620d400e80d705d6016c418817f1ba60d0c9cf417f94fa2f14593827f172a2d045b7859706de3904732908d1442194465287ab093a4472061c22100b6030c0a2c0eb106220d4216906116dd030e418805b03120074135854f018605fc25f924f106a083c0188a6516a62d7c5ae8b4f10221ca47518a291442060c35686ab1862329419286cb25c100c6018831f04e605141b68c0d041614945118a2107820f0c1d183f307e2359445c8ca51cc2324c90385910b1e080c0c190e917ad051652e8b2d028a2caa13bc36d04ed09ce18f8b21044a2e6c5cc8c0d0a4a0e1c7518a2907e60fc435386ab18620b8497082618b4e2842018cb7514d22da45b982bf0e5228a45108c31194a00c4970420f978a2c9c5ac8b9517864d4c5b7836d0e523a8c6ad901107e60fc4145898482ff030c00e88310a9e09ac02d818900b205fc408820f145228847658ca5106a3b244e681bd0b023fbc47e8a6d16a22d9c5c3831f028b1ca40c140c3803a20c42a7826b00b606249278835018605142cb8dd3178a2c9c5ac8bc326a60db48ca4189803a016c0c483e305d64f0c0ec837706a22b6c11a822122fe103404c82a104824684039843d05be3a14273811084833ae406f892d0a0e08be68c82a283130624110420f978a2c9c5ac8b8317860db440b8d5b13e2423451481cf18624db428c837c831320c400e8189041e017411782399d72319c141422f841e01740c486a11062016c40a8a21194a0c54719920708b20bd45c480331132) (q (ReplayFast.packedGroup 6 0xce600e84d4865f0074288432d803a48520fdc01d03f5006600e80188657007436c4325803a3852062c01d01890c8e00e8f40864300743cd4317803a2bba18ac01d071d0c4e00e86c4861700741c54307803a0e52181c01d14990bf600e84da85f700746ac42ef803a0d5a176c01d18210bae00e943285c3007491142df803a506a16ec01d26450b6e00e9260859f00748a842cd803a3d7a163c01d24890b1600e92be85630074983401f803a007a0d5c01d03550a6e00e9358853300749994293803a49d2141c01d152109ee00e8be08277007409d4103803a040a130c01d16c508b600e8b30844700745cf421d803a2f6a10cc01d1791082e00e8be883db00745c641df803a2eba0ecc01d17a5047e00e8b4a81f700745bc406b8f860c0a012c3c5063e198c0718a6a800700740018bd314fe334c00e800317a62d6c06581ec8007003c0ef81d9003a1edc07d8bc9001e077c2898015003a16a426781610f1e204c51189e90f7624844a48d650e420094035883b16f20c7c70389a1215e000c08f40259026288c4f48921099e16a40b0878f004a1ee44098a23063e42bc39089a113d21eec5158eb3145230c44a48d65054e09c408f8969043a0934001873f08d20f4428d81e90809009600e802483bf00740078907003a03ec062800f102628846528a291862475439088a51cb64914105928d211a215c35681df073e22620efc01d01f6003c4098a291862288465280c50e4222948ea9245002a16a472d820b251a423435682e10d4e0d8c3ab92f704d609840ef420b803a03144098a21194a28a46188a2313d22484685924501961f0c7d0930f045a204c5108ca50d5a4dba103d00116650206326808081ef00745ed88a507fa315417c898d17c24c1ca3b80f683bf00745ed881314461c848038b7906fe430c1229283107e4c1a07dcb0301f5076e00e831f0049076600e8ae317b503ee3db80fa836b06d45b941d18f861c8445287c1112e163c86041a18be638f40d040fb803a003c5b18015003a2f6c4098be9145230c407d85f30f36369c15a908c81f700745ed8721102628846528be9145230c48ea8a2315222ebc3cd8da71ab642340e780fa826f20fc5a7407180e240fa027c80b064e36d431582f9080a3e5c4c684630a061132007c00f106e00744ce87b7009e003a090c01d0415013e00e8424801f007492a800f022d004e261816c801f0a44009800f1026288c6858f9f0f7e1edc4098a2b1d66288465287bd15022f04138864d0d420d8c11f87fd266d003e00e8013002a2a445e98bc910260d8c72986a1144628a451087c70fb236746528ce5001e443c5c68e811af2193c806881a801f00744cf8bc90d421d340758b4b001e2e347408a4d1af2193c806850500d226f2007c01d17921d3425f804f19ea1a842ce800f21a5004e1488813144604dc0658013024244ac5b841218f6e04da083d12b16d5004e09b87b7002600e409b87bd0522204c5118d0b0f7e3e7c510801502c204845d383370be6041a090cca50b3a1ac417a8120826f0074409816d026e28846728ca502de0c645d741a1807a17a20b7d03f209e0fbc08581e482db00741fc4137803a004c5e98813144233946528e530522005401c80330f4a2f8400e86e700d22ebc3178337020f05b457f9041026d01a62ce86b1207e0eb40834013856e004a015c01d1c6643b434d806880270a4401980130f6e2dc441f8160802700745e98813144627a414887a517c23f044cf8d65006600542d4801d152212fc37387b90f76086401588091016004c39f843f07d240943194161803a4a42090cce5194a36d46a392f8801f003c0b7404f888a2eba015c01d1522013c01540c383b633d2027c19f03420d12015c2cf0ce1005600e81ab003a3d7c00e8015009e00ac5408bd325362f045ad8bcd10221efc5018a231966342c0658c2310921ef498782b1054e03e4267835b01860a0c1b69001165103e62cb8096818728ac7598a8104e203e44b88a21194a28a46188ecb17aa40840b08d5b240e4be41788e1d005b3d2421a402b8f6e00740278121002a2a445e4801f17b6088c5118721171a32cc3dd802b017e0db4598808524c20d5c4f2890313420c8c163827a805700745e48a91005a133c0ec4015803a3d7c00e804f002a2f4c5ad80c3003a2f4c5e08e4529264c3a00ac01d024200ac00a80c3817e44ac100930e802b00ac00a812080570074090802b017e0db45988cf9056e081a015c01d009e007c5118bc91522048401684cf005500b6a6385970aa500ae00e802d009e048406281d1097e317c0159331107e030a016c121052600b2090c01d1c15013e00e8f5f003a516c027410d86ce40dc05f404f803a1b9c148810d0242013c5408bd3170a2f545e688111e163a8c5018a231452288465980cb1d9630c465287bf0f7a215c03782b9039e27444ac83f5011f215c0e7808f1c3a0bc440287570eb6125c3fa86530d79013e00e8121021a0a440278299017e0db412486c48243007408682910dce12fc09088130532288c5148a2115022f4c5ea8bcd1a163b2c65280cb1dfe1efc3de8f0b1ab609c442a81cf12aa0fd40d9c08f1c3a1282090c01d052202fc1b686c50c2a07e4042812118f2015442692610216035c2ca81df21fa122c22b84e90b12162c00d829b00fa06cc26e4299802a) (ReplayFast.packedGroup 6 0x3acc5148ecb1aca4d6c41d843b08f203ec18f8e07036a060c1e08bf51e3506d6267857f0c961bec0f382fb0a120c3c2178bf3077e13ba0c1c219045a20445158eb3144632cc4a7822301161cd45148c311aca0a0c13882b9054e24c448588a30306191c0e18405049a055a0c1c735102228a46188ecb14463594116836d0432417c2e481ed01ae08cc1a0824d044d022e141808b0d4607a44428c7b0c8e417c0f6403184d600b41308055045a0db4001821d04320314190830704ba3a8c1b183ef03da0b149af80f9081e0f8c1d0803082af089c13a8442805b00b40ab851300aa20ec1fc417f94461e9c06581b482af00b4056c83b0a2600ee3d38837012500b6062802d14ca2d645ae87a7114204dc5af402d818a0154056805d01d6055c40a8a29144228ac7658d25186232946ae87bf247e4c94016880d17862d045938ba5211a1ae410f86bb007622641108182805b015402e881514423294016829d0a6100b602e87d11f5e00b20abc0ad018a055c541817e8307387417882850365055e2e680ad00aa03ac062802d0a620e1c172402d80ba204c3e88d5b144628a45108a2b211a342c7658c31194a357435686ab0f7e3e843de9325005a2262056c0c500aa055c056836d1ade2cac5938a5d0fa2060c450827883072c9c6e980f882af09ac062805502ae112440a8a29144228ac7658c31194a35743df923f264a060c4068bc3174a423422e86b90d7612fc44c82f103661d5c40482208307015440a8a2b1aba4c945108ca5247e288c68587bf08923e840c192bb26de2dca0c1c815144232949038a2918623b2c3e88ea30f7a3ebc35680b904e222644b882f10869055e062815710261e9c5118bc5019620fc5b74157800601540ab82e50892030c07c8b7282af000c13588130f4e1f446ad8a23145228841b1908d07de032c7658ca501f202e49af809316ce0e841f140f987f60d0c9af8417093612bc1f190550a51015602a80f904c202fc4098a2119ca08641c08157099e100c856903303bd055e02a80f904c202fc06283210532423480082c4805b01bc70e82f112ee00b207cc05501f2144c41d815716de094c5a0415780aa03e428980bf0806133c1c0862d102a288c51080cb19ca40cc5b540f980aa03ac06280f9017e2d745a79001030503e6062805501d604c407c8b5914fa20345e180e9168242344098d5b174a1aec5148a210d7222647658d2518623294354824b22ce1efc10f875b098a00ec11081b281f3031407c900102ae020c7518b5c82af400440a8a231a163e845108ca5026201543df8157053b4aec9b74157902a2884652920714563acc5148c311d961f447518faf0f7a1ab453a8b3d0a5601bc354824b12ee160421a40f9818a01549e887d11ab63ebc1f790ad1a1d03de329911701f103ce220850080ab03cc267851301ee20ec02a8219043a03ec0ef831f10221a742ce90511446288451585170e4232cc6728eb303da07640ab87e904450156107829d00aa0b761008b6e853b0f6440840558f0201543f4881114460e54065842b16d5083e408829d144503de2018eee81e703141be80f316b22d7407b818381063a8a07bca65200222845a740f386fa031413580f705ba0e7c80080f314fa20345d28bc310223a8c5148a2108ba1aec35c8ecb194a12fc3f487bf247e27d444c8a03036503ce1be82dd200203dc07980c504d6060c408845d107e4c9a0c1c4bf0fd227d4408820f0cba288c0998cb31a1629d45d4884903060cd4906437d818a09ac12e81ed010a0b140fd425d843a0864062881106060c1c0fd8a2904ba288216ec37d1022288c06582dc86fb03144088a230196130c0c7c0c316dd03de06282c71022288c07b80cb018600a4a6040f7818a0b1c19081d903f6063c16240f3818a0d1422c854f01e6400440a8a21194a0df43d38bc51f5e2eaa079c26b01e6086410e827b01f6204c3948d5b144628a451083f107e622e46188ca501ed11661a280c508b6116222eca21194a48fc5148c311d96215495d81cf26a202e45d281e30833125c20c445b907e03ca22cc0c5064208641b184c281e709ac0798813144628a451080cb1d9632945b78b7316ce356c05c8ea281e71e040798085088e205212dd16d04b60222227c1a7010d11362ce8028888f288c065843f871e2dba212c20116f5031e16281df043a07b411580c6883b0f24865441b88ba02fa032c13102d2040c800820500ca456c065826b07e20fcc522837523f60e4c4a0440f881217d42f48e3d08a10ab63ed872921f213fc1568442881312942548d1926bd0fe61978da08243133c0ef827b043a1674394812087db19345ca43e3894a3eaa1ecca231442032c67283d5891e2dba1e8c07f019a077c5aa8b2317220f0e3298e66877740fc0ef4395872a2d4a0c2c12d1e8e06121d8d0cf023d0eb65b98b6b26c22d9a1d1c30502790e6e41f8b5e87172cec1c58b9a85af288c5148a21019630c46528b73166e0b5c5ba42b1843a07b40ef82b11a6609ea1ccc4c304f50e5611180cb16d10e3e5b480fb02662daa1abc83f06ae09ea1c5c813145228846188ca505ad0e1e01480c394423294350864d01850df610e82c51ef609ea1bdc4c316bd0d5e82e8f7b09fa2afa0d0c1a107f60d0c257935e86a320fc0a64345800606aa1a1d43b1c7a4e9a00ec01d0a3d))))) (q (q (q (ReplayFast.packedGroup 6 0x13140f64003801a098401d822d06da204c07d831f0006027e0da84cf001a0874130803b045a0db44098a29186200b4364883704f60bb48ca848b0b2e17a42f9822280070034130803b045a0db410e88131446359407d8e0704d628ac6ae8a21194a28a46188d9d1d96000c39a802d0dce0c84105908d10ae4b140e7809f03be20ac029839303da24bc4cb87e9012e088c2868582813f215c0e7869b04d61b9c04581ed013e0e4c04888f3125e244c6578097145a427a04fc28319be155428c84c926f614cc3e2408b8bf610242f4403b811620ec045839f001a098401d80bf102628846528a2918620874105900103be20ac1ab408b801a00ec01680af053100ee006803b03be027c045821d005a13840f689f1107e09ea07bc55505d9027e0068015005a0984001841b03be022c0ec821d102220ec1058a210f4a329413d93a30985022e00682610076022c105883702422042045c00d01f6022c01d81df043a00b413584e100a607b2045c00d0076077c1cb802d03f2005404f88791a1a4a1c18d808a813f08740ec872104c20c7c190820b20a2023e4088a29144230c465282df0b9e215201dc249005900360068b5d02fe2042006c00d0f4e2d7c41f800d00762d3a029c811144208ac65292c503c500ee006851316ca299401d80b7102100ee00687a706f50036006802d017e0db401d8053011e027c41d8b33176216743db8bd5102213845108b8f19ca2694085943a813f20ec103408f801a014c01d80bf0f4e023c9c38250811f00341fd802d20020d0c0d0935f013e12bc28a822508aa165c3298c8680a700340168053011e083c6d080bf005a032c1978b7b09c220dc0f5408f817e09241fc4053807600341b6836b005a083c029808f1b41025e9bd82c91009023e05f80cb065e13841d640538402147201dc00d06da02fc01684cf0076023c599840700a620fc270818a80a7014c047c00d00760db405f802d0f4e1edc04b80f710221f44510808f19b103de2618bce812f40040fa403b899e00ec21240538f6e0d6a01dc00d005a1f4401d820f00a63a8c35d86b9102202fc5118a291442032c1978c31194a138442b8b6708322262029c20116d500ee016846d18c60fe2006c00d007600c63d3839a801b00ec006803110762f72018c22101ee00345d486b1211a003407b822100760e7c3eb87d9175216744088a21194a33942798422801b03dc01d802d04421b9c0018735073e07544098a231a163e7c3de87bf144233945148c311d96267c41d8bb1152a16741388263054e25544918ded001a2d34119821f04fa014c2219195056600c41fb80970d5e1014188824b05ed025e54a851718c202362028311094100c62ce808d0d6605d485d400d9026288c6858f9f0f7e1ef4001883b152a0ae448582a70b3a28846728a291862359439a826b0466087c0298097001a089c0188341166602ec27089a5171d08ce41f841083ab204c5118d0b1f3e1ef43df8a21194a28a46188d251d96267c6b287a70fa2356c9d18e5310aa073c53a827104c60ae41538955080a239c6f6890b049a0bc40ea86e50eae089c404872b067a0d042808847039106ce3e88855039e25540e183f505e24ddc0d9408f944232943e88855039e1e9c1358a231a161efc5148c311d9632cc1cf87350dce08cc4fa854903d224c44aa89cb03860b241fa86b9011e4bfc2504233944232943e88855039e28a4618841f107e273c5d58b890c7e0bc40f140f7807603dc41f82e082bf165c1e140f780764004016800310760e7c39a86e71026288c68587bf01ee08847cf87bd02be204c5108ca5145230c46928ecb144635943e88d5b06e6423435b8899049a0bc43ab88090e563244131895303aa00c458c4221805200ea0f4c7bf0f7a3bfc13841c3839e25544e5828d07e903de4098a231a161efc5158d5d20020fec9af81a1087627d43de8eff264a0a9c02980f7005100ee01d851316ca1e9c5af881314ca2d3c049c0b7098500ee01680931026288c0658b730dce00ec4098a23145228846b280cb1d9630c465287bf19262dac5bd882b0fa2356c84686bb1132387417887570eb6202424b82210941024e01680931026288c5148a211a1635940658ecb1a4a30c465287bf19262dcc59b81c31f3e1ef413889550dce07a40eac7d11ab6423435b83f50412092c0d99167098a1d6a0e1c813099e288c0658b7b09860b5a049c093005a070c40987bd1446342c0658f9f03aa07a601d8b7a83ab204c5118d6519261efc1388931144232945148c311d96032c13580030e6a1f446ad82c9211a0fbc402851d26be19bc21d824d0061070e2248b7281271e9c26180928307182c0fc815783aa0472045c6cd230d015635d90b480630ae4153890b02ad00b6016826100aa08b41b68003043a204410c8031023e060c04581b5906e0482045c811144635941b6883b01f642844088a231966133c4a782230e6a28ac7598a29186235941b68e07011606d43d4883704f506d61b68e07063e0a0c2eb82a7114609f437291950f89060e018802d00aa0984116836d04320314190829906c600a2018c02d00aa20445108ce5144632cc130822d06da000c10c8031099e253c111818303be1a742ce87e90535060e016826100aa08b41b68003043208744088a23196600c4267894f04460dfc201826b1456) (ReplayFast.packedGroup 6 0x43ba074d32f26864b940c440bb816600cc0988003001e003400586e7070200a49978b3714d2204c5118a29144232cc6858ecb1a4a329467287bf01ba2d9c06f934325ca07a45018db511a608fc0c488571c3a08241788287098e13142da8e6f0176045206fc41f0ace0994261835d071210b206ec033166e1efc534800f097e3ae49a18a03057d030e26187368167000c927800e80971dd412f804a801b002c001800d06ce01c405f805d00760a42038c0030016068c00a8031866e08ba006c003001e002c0d1803b001a29945b28b35102601c405b8031169d01c64098a2b1aba28846528a291b3a34945118d0b14ca2c6c00787350b9a1b9c0a280b316a22d4c0268071039a3be435e875513960a04123822880e30bd4846929f0fae474412c8898801b000c005800f0076068c2e686e700e20034061815f174229c459d88130116288c5108a2b0f7a2df46858ca51aba01343df8f9f054e0b2c46a88f9195e0e0c0a380d90232034635b82028187068c52e8b1916662c8440982531ca6165c3298a230f7a3444659899f079a0f2c3d3806f059626344768f831d76072419880f2801b01c4001800b001e00ec0d18eb90be60cdc57f88130036288c51582e31a16032c6ae87bf1f3e030c06e932502c6003435b8813145635745108ca5001a4a7c71991d1009a034459b40dd971e29b45b3800d107e1adc9fa908c818729745998b1d001a20fc35b9149211901c6001800b001e00ec0d185cd0dce05144098a23144228ac68580cb194a35740389325018603740738a0303d223d40748b37169a037c41f81c3223a2d1a074c0e70512224a06fc8f5102628ac6ae8a21194a32bc846929f0286072c11f40dd8006003c0d1800b007602cc06e40c396ce20fc4dc40b388da107c24f8a3e80e300ec58e883f256100ee0d185ad05a1002e01d821904c2000c005822d06da30340078a23145228845158cb31b3a33947598071099e253c1118eb903da0c0c05981df01be1a7481d8e3718f604e432382a909a502ce75c81ed080608b443581a3023e0e14149886109161dbc71485f1048a04ac18a821717e501c601d821904c2002c1168c0d144233946528003018a481c05981df058a0bd40be829901d601c401440b380760864130800b045a30345108ca5018a481c5158d5d14523674765800306da003c3a685cd0346047c04581ed0606013410489c312ee0be435691d110b1022e15280e90f8e3f0a005c0030076086413082830262002c0f68811144628845158d6519ca3acc04584cf080618b40ef869d207631ec57d8ebd021606fc459920301f607941d8408b8076086400581ed102228ac7598a21194a28a476583030262000c06292070412022c0ef82c51d7a363c63d81c10a09022e67c90010531002e01d826100060aac001803b04321d3400787350b5a3ae43b981df102a088c1778a23144228ac0598cb319ca3acc105800b099d00ee01d84030a26133c0018837107644ec05f88151446342c06588e90c9a2dba041cc8b14e100ee062808b0076030c04180f700ba000c89d83ef253d03de04580c301062d6453280c5026203dc12a8b5081ef204404580c316aa2d640628003144232947109155056e20fc72740c38076000c05f912b05ba2044001803b017e44ac1b682ab0116031451180cb01ed00ee04580c50006003c40a8a211456353c6528eb3007629945ac808316aa3c0c17a813316a63ae45a88c7b201a1efc016403b8116205451180cb14423294062803b16de2e9441580a98052027e6728ca500061674054403b820e000c062808b001e205451180cb013e28ac6ae93251d6628846528a291d96342c061803b1d7200a422341078116205451180cb144233940628381020e2dbc5d28d950216413c01441078006031409d808b001e205408381210262288c065817501ef29a407b4175818a205409881a7005104861c08eb90ee6111c1fd8d95032a46f458b920100da11cc0aa815328ae16aa083c08b102a288c0658003001e027c06240f7a70209545b3409fa25649dc0838b6f0f8e3eba045c08b01d6027c05f932b00b9027e04580eb018a000c04f8a6516b22d3c59a8813145228845158ecb194a3acc9039001163603dc5a88581009a1efc35483b70c421ab401640f79026288465280f7001d027e40a808b01d6027c5418b6e813f027c5108ca5024228ac6ae932501163acc5148ecb1446342c07580c5018600ee01492070f7e2c7459b8b670b021aa401d86ad0c410486001800f018a03de15287c710aa1a6c074c4ad0ee6389c19d85f0813f022c07580c5102a000c0078a21194a28a47658a231a1604c4001900101d22cdc53485ad16ce160412a86a90d5a00ea045c00301160d9c18c891f02c1022e00181a3001d00ee3df8fa1005b481c268400d9ca61342001c003107600341058261007608b41b68813064242340018a291862087441f80f70115000e006800304c200ec116836d102603ec14c831f013d000e001883b001a00ec116802d03be000c130836d10262884652820b1056022e105839f144232945148c3106ae0872016c003001a0874130803b045a0db44098a2b1aba28846528a2918623b2c016883b0642082c84688570d36073c41d820b10ae0fbc1cf837f068606841af8ddf0a8a088c0858245113209dc3ad808b0412)) (q (ReplayFast.packedGroup 6 0x81407880cb078a00242c09093140e29140de8f5280cb05a4081865d00ca1a842cb8e7b00e901a600081690206002c055865d03ba1f4400183670112059402e82050322069418f80cb078a021451c8a3b13aa29147a98075134e27fc7318e5123f60fbc2a68c2307fa4d6c4c383e3055a0e840a6405d80060004800825b01f205aa005c00103ba1f440b480890206002c1028191019600243f48a07148a03c442a80b910ad000e0008103000600363d388370299000e00082c1001a001c001800103ba02240818191040a032c52281a3019a24ac8b7400d80020a2a003c0010355000e00081dd0112040c02e80ab001a001c0018204802b10e41ce4007819a018c0b28103063e032c1e28a4500aa39444158259147224e40e2833f0e561cb40708006801b002c000805d01560034044810303220814124807501ce005432984c3004d0176000810300ba03340138001107e01a2038c001019a01a40d581dd00c61fa40789309005101a60ee80630fa206ac04481030322081413587e9019603c44f98a45092e335402a8e51105606da02ec001001a040c00180518be600040d581dd00c61f440448103032208143f480cb148a215442b824906fe1a6c1f785e926b612bc23c891b0b8d003e06681030cba0774044800f097e0572025c7a7029a20fc0c8400d800200cc0008169068a00340ee80890346033401fc103225649dc10287c709f10036000800d0067002c0c84025a0020642006c00103ba018c3e883450e6a05a40448103001a033400b921d1c4203c400787e90155003e32e88ae801b0004031834502d207740448103001a02ac32e800f00ea039c00a820501f2253c2cb80811345005618f8c08801f00040b48103001a02ac32e826b03ba018c3e8808902ca04c413f8273010a03c42c090930d5a1ef43df88b304e21bec49889d913a63b2c6528096801b00040ee8063068a05a408187e901e20034326945e801b000403183450fd203c40b4858104d607743e8808902ca040c0068075001e081401280cb140e2914109937b0f7a39443c3400f868a03e4006c00103ba018c3e881690112040c098800b040a032c522818110a9002e00082c080071e9c1a8400180060034289810d0006003c39a800d001620ec2898837099e1b9c019828304f603ec00a8223249e02bc08f800104590056019801503be00340058003107603ec28981db106e09ec141800f099e1b9c75c81ed10222fec5118a2114561cbc3988d6519ca3574059811f015e08b49828e07021e03640644015801a002c001883b006603ec28981db106e09ec141800f0e6a133c37386c9180e07b400a82231026462c2cb868514463594059811f219e00040ad822d1cca191c01f4033815a003200ac8790d9217cc19b85e928fe006c61f9396801b000c0068261041600541b380bf00e2493c0ef881114423294672816f0025005600680b30532082c4098a21194a00540ef882b0152098200ac003001a02cc08f8813145635745108ca5041609840198299001e002c01d83fb045a022c0f6804d002a088c449827703ce042c7a3836504ce303c01e84b3030a419200ac20b0be60cdc41f802915fe09ec729801b0646423488e82e3039a2262006c00300a200345b280bf22561092006c051001a012c5328b5500d2017403f801516a620445118a211966342c65287bd01e63e2c05b804080ff017453283670016000c5288183169e204405b8a21194a037a034c003249e2942025c051001a000c15580bf00962c3c0b084c30b3a20445118a211a8e032c6528ce500d101be1f990c080a302cc028806f16ca2ccc5a6825316f601fc5d0815f005101fe0378b65001a2ec40288b33102a288c68587bf145635745108ce51452367469280b3169a2a54001800f00161b9c75c8b8f0f7a030c2058f9f260a09c447a840503de0c446e88ad701b20ccc16a813517f501be02880b30006003c006800b0dce01fc5328b5516362cd440a8a231966342c03780eb16a101be40a8a2b1aba288c68587bf009a01bc1f588490336067c1c1407f80a2000c007800d01ba02ec75c83d100fe20545108d47013d02ee06e800d0166014440a8a23144228ac6858d5d1f3e4c9420587bd0f7e09c404f8b23167a2dfc02680d101750376001800b0dce0034059805100520372037ca21194a20ac02687bd00de09c405d40dda65e037440a8a2b1aba4c945108ca51446342c019932f166e2c745b387bf1056013403787bd017609c41e680e31092066c1c140bb944232945148d25047e10140d6885680df20545158d5d0d76080a028c00d017601445328b6516aa1ac4409908d016e04dc8aa4051817602cc00680e9152a2ec45a6859d1026094c51187bd1966342c4cf87bf1f3e01bc165898d11da03dc5d086531f063e2c3d38cdb03920cc422085010d5e014207bc0e901662d341298b7b0006003c0c1800a81d302cc05d800b03f2003407b8815144628846858ca50f7e03a408e83bf1f1620fc24840e9902a288c6858f9f14423294019932f14d21ac417a80e881ef0e0400581f90006003c75c860b153a059c409810b144233940ab904f265d02ee0598003001e003405d8b6516aa204c5118a211a163294079c82b14ca002c001838100522d3c02a825901be2d4a075ceb916a64bfc3df82be817702cc05d8b4d04a6) (q (ReplayFast.packedGroup 6 0x2b6c056c40d013f120403d8171013d02a623e80ac802b00040488005002a07dc1f091f7102a288465284c3000201dc1bb8ec907de497c3f183b8802b0004002802f00660244054840d0a4200544098a23145228846598d0b186201fc26180b3994a1ed476487bf11f6163c38b832c802b00540548c67139a3b241f98815144632cc685807f065a1ae43d38259173502b616180008153000406d8035081a0296240809f800245fc3a4823b00e502460198815144228ac6a78ca51aba02441eb880d034e469c0074091800200cc40a8a21194a288c659813b005e0014036840d012201fc2618097939a4aec3d388a1178902460008481093206ec047c001090212642e485c317de08342728539013101fe2a48a708097000424084790e82012a01ac001083e07dc1f08101037217247aa8034809b45fc0004033800a00bc4098a21194a00cc026807f010a204c5158d5d01134c9405b4057800202141bb85fb1a5e2bfc02b8999262e11cc1f185e909d213c428787070e0a34641734085814a000203fc13b00fe0fbc040c00106ee01b4206807b077242b4678812d1d624cfc11d935680ff215c67a880c80e33e2c1df804e809b00cc4098a21194a00140268069800211b41bb852f0016186c03483e108ce468c8fb93db01ea01cc09e84c30e86126c78e4069800214bc1bb861b08da103421c84c31d920fbc1af812b19da122409e404d8066204c5108ca5145230c4002813b00020ddc026861b00da01a426180c11d924c9c4e683ef0d360ee42f4824509161d6c170406d80020ddc03b83e1035e47dca23406980020ddc20684c31d920fbc1af812b09120f8a026c00113c60fbc2618ec8806700040028033009a0014032c00106ee2b6c020805d00e645fa02ec43d0001003e001800e806700140198041008b01cc000837715b635042068999234212648ba84890bca4152020ca0f000100be0018005102600bc5118b6b1966342c0228b6927d201740208f8a80bb2dac4098a21194a01145b48a231a1632cc97f93e9071e28a46188ecb14d22dcc6ad87bf04e206ca022cb6b16e6288465290bd145230c402293a316d62dcc06d8b67092e08ac3e88d5b08661d6a022cb7327023a8a017ca691026288c6598d0b008a2da47c486531f16165c169802f00190146000804fa956468a022c001000a01145b7804d8be6453c910807b0819012e04c9334808b000c4098d4f14d2003c5b98813144232940198b67008a4174a5f4045807e2c744098a21194a28a47658a6916e6160475180b90f7e1aa4356804d076e00b201fc537000100ce000847f0dae002448740179b7a1c84618932d064e36d476e92c50486117c0274005800a005c0ec821d102628841058ca50e4228a461888a501f64b140ef805507fa0a0c190821f011e41446de82fe804b00043038044802f00143db808717aa2f345d386b11e164232006c0031f1606747c14005800a00040ec821d10262884652820b06422c2c9414005800a1edc5ea8b71172e2f344098a21194a4b145118d0b19662f340438f8b06e6165c037865307920f1c2d8853325f1002e00085fb15fe4c5c26c4005800a002c0ec85f3102628846528a291862082c10e83211b1a0ad442a400b83fa00140058813144627a449080b72981002e2f9841f0b8a170c2368aff09b24bd409e84c31e3a0ea40bd400989320eba002c00501f6082c10e81d90fa2204c5108ca52506215c12283ef0331001600080090016204c51189e91242353c1bb8087000e00141df83c9078e0d2c1a6821701ae005c05b8b33169a00348298b8e801b16a425f800c802f000c5ea8bc1001f1934179400d945230c46928a23133e27a42e680b717ba2f2c5a68721226219343e08c9500d60a9c4b8835912d2065c46686e50c65002e000817929290026000881306f2021c0038005077e0d3414a8a7f0002027423a84f11a324262003c18f16f500164098d11145228843268659186232945e18a7d179607445e040038652000600080030012001400391c102d602bc12d4007800e0004002924f006500160008103001a000403180030112040c0ee800b00ea096c0b5800f019a01c40558595002e03c4984853f17d61f4418f80cb22d226c44f98a450e561cb47b08e510009005e000800b00ea0224001825b02d6003c03880ab03ba001c39a84bf025e018c066859517d61f440b28103063e032c44f89b1148a19946da885704b2153451c8967134e07149d08d28801f00041608001001601d400480890206081402883c50156039c543828a80170004081804b0002018c00580f1001e033424b813103ba1f44001808902ca040c135807106ea02ac4a189450b2a07a45f58e47147228cc35d8e77194a46cc048400f801200041248024801700240fc800100c607743e88007020613840c89001023a03340c183bf226a02ac73e80090002001c0818015004d0026000800b000e000c004800102d20d9c04481dd0276003c066803f02d6064412d83fb218636540ca91bd04ca042c900806d0962079c0aa8153002e03c42c0844d03c1005e3b98f5a801f000400380090006068c0b5802504b5002600480010017003408140098002018c0b4810303ba06ac3e887b7001602ac00480cd002e003c7104009800205a4081800b015619740ee87d100060224032805d00d2) (ReplayFast.packedGroup 6 0x3294105802b04f603240ef8c39207d004e003801280e3086465281d904160a0c0ef82c50226363a027c00107de44ec1bb83b919e2099408580c3144e035c185404384c6163c2964007800a03740008071000a49f440980070112130c02780070086204c04480050e6e49cc3de8813145635745108ca51446342c37387a70f7e39445c48a89168e2e6c47d82cb11f232bc06d846d010a038c5208b2c81b70cb4977805506a902265118d0b1966014406d40438006001406a8071000a001c40a807d144232945118d0b1a9e000409d806d081a01ec261837724fa010c959861b254e0efc8d1944723364cfc0eb936919e101f65118cb301b631b4044404380020ddc09180a31e7204c409d806d081a01ec93e80c509864acc93992a71ace0efc423804323460d2ca2386a7046a052c0ac832d245a17b201ac00110f203a2003c003000a03540008071000e03f4002804f24fa205c5158d5d264a00d403e8737016e49ca03ec00101fa03cc240807d1db2467498f407d800212048fe91a3000212048fe8479020216fc04c807d046a08c41a58429084e298a079c001041a1d0c3a4920b1db217242e18099121e0d1c1a4850f01e503f60a88000806b0004003841f00e200d48bf80fd020f00042e485c50e82311a07ec001000a01c4003803522fe49f407e820d09024bf207ec001083e02640258bf322ea243c1a38349091203ce388844a800f000c00380d50009001e0798813000e04c407cc0c50112069c53e40f380e2001400080f307fe012c07bc001099e04ec1bb806d081a126415085c901fe090404c40f38002133c09d80eb80da45fa038c07114fd03a61bb840319620c747d240e380020ddc1b08cf10be2100483240db94e2036a038c83701c6013c0388813098603ac6b94071906e000402780e9007200144098a2b1aba130c1bb8b17262a03fc03840e981c6013c40984c301d235cc41b80eb944632cc03f80b701c103a6071800501a3000404d8e3d013a1fac03d850b0f46084415d949501a1038e027800501c600e4073c00106ee2c5c8448cf1054604ac3f5948881c70c6400240e197424eec2ab8bb081bf194c1f64071a64a01c2027c005009e037600180d481b72e8405b8b68809f0004002837701b6013c53f40899a9e031400780b716dd013e0008005009e0ddc40a8a2b1aba4c94261808901b71dcc07e9056811301c440a4007945635740628089000d032662c83e9025a4104222404f800200141c68f390246013c0648a7f00021dcc82b88c50e890326051800521c2410440a9109144632cc03f84c300e335cc3db80b717a9013e000838d024612ac79c80491d724b34a4a83df144a0ecc53f4005800a013a019c00116d22dac3298f8b23be38b2002c0c900e200cc00280db102e288c5148d0b186203740008879099e0ddc2018837019e1ed495b843081bb00041bb81051961036e06d80c900e200cc002805b800221e41bb84031962364403680cf020a3ac42068d0d00b608ec52c847d1d0a028c18484bb0e0e21ba06dc033000a036600081f9071a21e420180cf1a1903460008379025102b6000887900da103403d817080e303240198005000221e403680ac806700cc027c005103228a46188001043a32c441b8245062e0baa019c033000a133c0388813144628845158cb31aba4c94068804f17862dbc5938b83172a1efc3298597289e3aec1f2872d1045013e4098a231a1600140688a2119ca32cc02780c881a3204c5148c31000a034403888131446342c0648005099e32641df80cb800247dc97391a300e608d46a6809880e300040648005099e032c40a8a23144232cc6858ce501b201c45ca40d99a1632cc027c001099e0ddc6588d91020a042c02740cb800a20545148c31019603460008cb1048a20dc9b640cb8192001400084cf1b2234bc085805d102a2884672903b106e0cb2064cb03000900ce0198005003e288467280010432133c6c8862d021640ec0ef40bf9b7e0002019c0051026288c5148a211966342c6188ce50066019e00084cf196236443168245021620dc027936c8067019c05f807300660236000838d13c1019e000838d006602fc00284cf10a212fc6c8862d021620545118a29144232cc6858ecb19ca032403f8e170196013c5e18b9516822e943de87bf0ca623ec4a880670f663184138874f0d660232027c001193240ec1df804f1721032e6738b6e8193050400040c3800203fc6f49314817f00041c88005006608ec3a484031b224ba48f38477240100ce5718004802b34bc00040058002001400a821d041600cc19080bf1026356c1b1908d14520fbc10c86b118620ddc0ef8085077233c430d82451d620bac10b823b00ae007205fc005002a082c0198321017702e41b182188067005410580fb043a00141908033102642346ad8a2914420fbc1f88c31194a024403481df05de351c438821f130e0e644098a2311721ca41d59194812304ec04082c48067001405c8015000a00be000813b0642082c036840d103228846528855058a01040048044802b001400a802f1026288c6598d0b00662e84028cf8b077e0142019c0b9018900be00a80c2801700041bb852f0c3611b4005823b1f3a38f424392e91d624f6c6078439043604f200ac015012200cc0178005017220545118cb300fe02da05cc00106ee)))) (q (q (ReplayFast.packedGroup 6 0x2c01c80c5000a0d9c85583ef253e215c34d87c7008648e43b3404380020314002836721560fbc42b81c70a963c2a007c001018a00141b390ab024a0c041f790dd0bdd0026000800b000a0d9c0078adb00c2103403d848100121a04136809f008603cc19c404380020da456d840d0902172404c848920aa12c468c82af237a02d4931813c80130004030800506ce002c0078adb081a1204064804f006a00240228811008612640dd40459022000403080050016003c027803506ce2b6c20680c90086023a004c001006a0d9c56d840d0902032400488110086130c02280f7045e09940518214801301740044061801600140078053819235bc1b78f3c801f0004005800506ce03fc0078a9d00b2014c01f834f242208f4030832b043a1c2c03281230672022e05187eb07690186000800506ce002c0078a9d00b2014c07f834f047a4844098881101f20184032c00101ee120438540618002002c0028367001e2a7402c8053027601cc0754059800207e443640538002002c0028367001e00e407f805300b20cac10e8001162e4c5202cc131102203e404340538002002c0028367001e2a7407f85f9233d003e00080ff0c1e4b348fe847b0b8d002e000800b24fa48bc1f782b710222884652800f041605b404583bb0985003e000800f001649f415b8811144232945118cb300a6016455b80e109850166000800b001e49f44088a23144232940298cb300fe036c6b94053800248bc1f7924d24fa0c640328ee3156d003e000800b013649f4007833701a20582005c00104d601640058061043a03ec10581df00a634bc0f640618002002c030805923ee47f4054803d8a4220445118a29144202246598d0b1862130c03f818b016607aa005c00100c201648fb83df23fa0f847ce823b001e00141b38297001638f4994937123363ac401e80130e8e4d6c1278c0f082a104c245856d0e3620440a48a29011230c4176821c80c3000402c91f723fa0f843f480a480b3003ca608059059a20445118a29144227a46528ce51242018416d85950142087410581d9002f1c8400b40a19022288c51081fd005727a44908ca51a1600aa030c2cd102228846528a291862288c4f4826b1c7a004c050854509ee018410e820b03b207b419081fb059e0c1c9628a35039e07fa030c0e903f901660008005001e5304063836715b6027403d868102e2018402c829f054217cc4088a291862039c000809d001e1a04002836715b601ec0b880612982031c02c829f0542204451189e9124228846728a291862342c2f982db0a420c4c0768bdd03162f545c784c30cfe1efc3ea87d3083a4c1445b40eda98203a64088a2313d2248406dc09302c1031e0008049010a08dc16d82cd10220a3c5118a291442342c6ce8c3101b6031c073c21d06420c9416f40db97ba2f5425b8b8e818f3294015c71700aa0962007c001001e031493e922f249a0fbc408929f1442329442b87c70056019691c927080574af4162400f800204ec062826b018e003c8fb806d23fa00ac052881108ba0c84993807d098500ae000800f23ee47f47ce823b0056031c09d80c5000a0d9c71e801301424bd403280c1102202047588a2107de33da032c01300ca12641d484510279003e06282c71022353c51189e91242003c08b40c7800234bc06282c71022288c5108d4f13d23294490800f018e0b6c35384c31399031e06282c71022353c51189e91242003ca608a21194a359c5148c311a1612fc13585cd1c7a004c2a2840f059a071c96282f912ee031c0ec832105be1c846cb84e303fe30da063cd6704b1003e350800f03f500ae000804902620314135802b01b647dc34683bf1022031c511845d1a16203481490cc81b700040158049026203141638811089e031a015c001018a00141b383012156049437983ef0056204494f8a210d3632942f88857095e0c84053807d1f3a021a01bc811253e00dc51040d3800242ac79c8cfb024a0fbc94f869b244d032608f836f0459030e9638b46802f005c82840258002107c30380250b86171423d92fc809f2d341b78b328087353c0d3800f06de298201acb4106de2c9a015c0010bf202748d485411de5004e00093a7055d001e8e08034800b001c06e8004800f004c003802b000a010c00ec001041600740ef86b1103228846528ce51872216200ec00124fa082c00e923918ce0fbc42b8cf50f8e114c10c40438026001c015820b000a013c0ef881914423294741804307de44741cc4043800203ec105805506ee0a0c67883b9237a0994261827b1bb61eac3d48e330432010c34d818d081a33b421c813d09120ea4076404f800249f4261827b003a0fbc633911c803b00041bb8cf10772278c08582450616383400e4013800e082c07d802b03da204c5108ca51ca2004c729806f080a05b40ec8283000a022c0ef86b1207e0b6402782228117039c18c80388057030c002802b000e082c4098a2119ca000404580c881870004002802b1d721dcc003820b098609ec2b28813064628848468ca50d3644741f7809119e20ee413287451b5608f406983a28057004c00381d9041603ec002802b02da00041118813144232947288a2b1d663394511899f018603260ef8c391dc9030e2cb828307d2438410c822d0d4219247b687bb110900ae00080050026001c4098a2119ca) (ReplayFast.packedGroup 6 0x1c489b93270995008600280170016007c01b805f007a03946ca4019801200640028007001b01c49278017003e0fec01b805f00b600d46ca91bd001a485c9b482bd085e0ef40e98022803301c439b801900e244dc4098a21194a001499383e68033006400485a90016001400b802b003e00dc02f803d024d00660388737001201c44098a21194a3b241f7800180e2002c00280170056007c01b805f0042019c00c8039006a018413687e3001a0194000813b036100d603d800f00690026004807102d900e60058005073e00e45d0838b173101c641f80048003095c000406b841a0002034d1f70001019e1dc800080cb04440004061881a000202fd1a30001016e973800080ab0abc000405381ea0002028cf9d0001000e00183ce809306ec00040459dfa0002021d2e9000100fe8fe8000807b186c000403b9d62000201bc3dd000100d61ed800080673504000402d95b60002015cf59000100866788000803f0ddc00040198696000200bc3d30001003e11e8000801b08d4000400b800a20ec000800507a6002ca15826f000200141e9800b28560032005c001000a002c1378005001620ec006c13b00020e341e983fb07ba047421881f100be0ef40108029069a008c053400b8002001470089f50092002c0f6838d07a60e7c4088a2313d232cc01482fd01ae0d4c10b8239059d002e0008049000a38044fa80070ca6165c002839f10221edc75d8a2315022e142308cb31a161efc0064009a9260012003c029000b000400484cf000a0d9c00580170192100c658800f003221e400380cf00da10dc21883bf07be007c0398d4104d20c244378703244246e401c401f815a016a00cc001001e00240058005002e32c420180c9099e0d9c01a801f15b6103403d88110fc6288c5108d0b19ca326400c83bf0945007e000800506ce00240078cb1020a26bc00cc001000a002c00b80350012364408584cf2076148c1b78b3c802f00040058009099e005c6c880af0c5a042c10c81df20762654515801e802f000c00b800b001202bc40880d5144628a45108cb31a1630c46728066802f000400b800b001200141b380ff2422000401f80bf01fe3644658802b011a480424081070a7611543b18269014612e200bc0010016002426780171b2202bc0858125043227dc0ef401795c60022005c001001200141b38d910016005c26f800e802f0004004800506ce470456d809d001e34bc052400f96060022005c001000600240028d910216470413584cf026201240928371128603640058811144628846598d0b19ca01fc1ea801901be1efc42487bd079209c2005c0010d1a2c0a004c0050016002400b804f006e003c40880c9144632cc03f80b709861e9c061400f8002002c00280170066003c016800906ce186c064822f096a1b1c2f888111d6204ac044823d09360c1409e93db19da06a48d14033802e00240198005001600e401b80c9009e20445118a211966342c652807f0f7e23ec3de80b709863b242c7882b065900e659d836f164100de0028b1d06de2cda019c811001e00140058017001200b4064804f144232940448068805b001400580170192013c007800906ce04ec01a8033006e20445118a21087e32cc6858ca5010627743df8d671ca200b201bc22f010212d41f790890ee64a7c0608f7680672044000800506ce002c004800f002e186c09d8033006a03240278a23144201f421f8cb3194a130c041809680670004036840d010226646988d18802f00040078009001600141b3802b00f2005c07d820b044600cc0918f39006e07e401d803903be007c01e8a210d62339494f8d5721ed00de1b381230a8a1d34111820b0262086400f80d3144228ac0ef82c5194a3394759817305ea015408d4033802e082c007802b001200cc04281df003e07ec5148a210d6230c465284c3006e0ac2019c21d041607ec18383ef0121005e007802b00f20024005800506ce005c0918f39006607e401c803d0112204201ec439090a0ea409e4039a5ea33b40774033800a0d9c00b81230a8a003c0158131018a034c0628521001220445118a2101f210fc6598d0b194a01fc3df84c3006623ec12c858f00aa0c32019cb9517224e7c71040178012002c00b808500662a545bd8b4d17622e844088a23145228846598d0b18621f3c01c8051098500e654a8bdd12ca2f8c13e821f0e521daa019c00f0056005c0048085007a00141b38811144628846598d0b194a01fc01b80b7006500de2c584c30872273434d84208057000420680770e15005e000800f0012002c062813b00da103400b8811144628846598ca500fe10fc0498096802f000467d82e902f2025480d8186801f002c002805310e6005c00283670246151400780850e9a04c4004802b050603ec0ec8223003e077c5108ca519ca05b4728805509861ac401b811a8057005c0028367024615140078085001220445118a211966342c652807f010e35cc20e8e5100de0964202806b172d005e00780092982005c04282da802f0b341478873102228846728ca51452288c2ca802b03b2005c10e400f8016001402980092982031400283670262003c4088a21194a339401c874d02461514021821904460b14038810903bd010e004881100fa021a01cc0c5058e0b6c16686a7026607ea007c00f102228846528a291862)) (q (ReplayFast.packedGroup 4 0x19c29d8a0c802f000c03d808a802b04ec001800d00da02c40304013800a000c00087b702ed000e0028001004e20dc001400d800206aa005c12b09e2004a001c0050002009c000801f0016000c07881ab03ba018c00680730022005498480cc802b0004002800700c61f4405586530f7a165c039803302d61e3c4cc883f08760814651837310ae01bc2a68259130e28e451985011cee257468b827d0f7e1d4a008c01f005a0132006c001000a01040288069008a02ac06b83bf08ae165c3298ca11f15000e0028001004e0004002800b001a018c0ee87d1035602e400a80ab02d6194c00880cd0d6245bc6f28a47148a1efc3de8e77133e09f400140118172007c042803d00ad00360028001000e018c0ee87d1035605a400586a10c9a21543d387bf0f7a291c5228a4b12ae39dc4cf8eb3002a05ac6f2827d000602ac05f805d00ea03342ce8c61043e352c275863322fa438a001c0070fa2165c0a7819300060e943a983a70e563842005c001051500260008010800f00040b2400582060006002883b00120084000800b000e002492780c9000a00a475c801c800f0024000820b0642002c002802b019202ec00080090016001401580c9002e00bc01280ca800300240108009000a001c0068019000e16a4004800b000a00ac02783fb0002) (q (ReplayFast.packedGroup 3 0x46f401d801b001e485c0f98047141a10bc287803e802f0034051801700c2010c01f821100be1e8c28a8052800f000c00280070ca616540068ca30ece01bc24582591f1e3e5a005c003003e0034042822f007a028c3f586c7096a038c3b6800b0e8200ea008c003003e00340098059002200c41b4804b01e5006600080050006077400687731d72130c1f480ab0b2e194c066803300321f1c605401980061d9c90c84ab094e011c02a40158002077409d8015000200140788169001a01b4261864d0d420064055859708de02f44eb83bf134e30bc02f401980060034030807b003e004c026848100d6005c1178d190092) (ReplayFast.packedGroup 2 0x2441f800301ba00040018013002a006454e80f103ba0044055800b019a165409f84c3000a1f1c3f5908f02160152002c0050002000c00580cd09861ac40558653040a0034003800f00d61ffc714400f8006007c0068013002e3464091805500ce))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471399 : (runProg 6 (evenMask 217) (s2471399,get4 s2471399 0) p2471399).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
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
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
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
  intro h32 h44 h52 h54 h56 h58 h59 h64 h91 h96 h120 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471399 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u56 Z2869 56),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z798 1),Z3816,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u96 (R u91 Z1566 91) 96),Z2257⟩,⟨⟨(R u7 Z286 7),(R u96 Z3309 96),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z973 u52 52),Z3925,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1736,Z2366⟩,⟨⟨Z466,Z3481,Z466,Z466⟩,⟨(R u71 Z1148 71),Z4001,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1875 u5 5),Z2465⟩,⟨⟨Z610,Z3658,Z610,Z610⟩,⟨(R u96 (R u91 Z1407 91) 96),Z4104,(R u96 (R u91 Z1407 91) 96),(R u96 (R u91 Z1407 91) 96)⟩,(R u56 Z2028 56),Z2689⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3098,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z858,Z3858,Z858,Z858⟩,(R u96 Z1627 96),Z2273⟩,⟨⟨(R u71 Z312 71),Z3339,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1003,Z3943,Z1003,Z1003⟩,Z1772,Z2385⟩,⟨⟨(R u91 Z506 91),Z3515,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R u57 Z1225 57),Z4021,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1905,(R u57 Z2490 57)⟩,⟨⟨(R u6 Z653 6),Z3703,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1429,Z4122,Z1429,Z1429⟩,(R u57 Z2080 57),(R Z2726 u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u125 (R u121 Z3150 121) 125),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z894,Z3880,Z894,Z894⟩,(R u1 Z1649 1),(R u125 Z2310 125)⟩,⟨⟨(R u1 Z377 1),Z3390,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1055 u69 69),Z3963,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1800,Z2410⟩,⟨⟨(R Z549 u44 44),Z3581,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R Z1293 u58 58),Z4040,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1949 70),Z2583⟩,⟨⟨(R u7 Z694 7),Z3739,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1486,Z4140,Z1486,Z1486⟩,Z2161,(R u54 Z2770 54)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u125 Z3239 125),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u91 Z935 91),Z3905,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1704,Z2343⟩,⟨⟨Z431,Z3436,Z431,Z431⟩,⟨(R Z1105 u118 118),Z3981,(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1839,Z2432⟩,⟨⟨Z575,Z3627,Z575,Z575⟩,⟨(R (R u91 (R Z1372 u89 89) 91) u123 123),Z4060,(R (R u91 (R Z1372 u89 89) 91) u123 123),(R (R u91 (R Z1372 u89 89) 91) u123 123)⟩,(R u71 Z1993 71),Z2627⟩,⟨⟨(R u71 Z730 71),Z3769,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R u96 Z1519 96),Z4160,(R u96 Z1519 96),(R u96 Z1519 96)⟩,Z2201,Z2820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u57 Z2927 57),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z808 1),Z3828,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u91 Z1572 91),Z2261⟩,⟨⟨(R u7 Z294 7),Z3319,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R Z977 u52 52),Z3929,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1745,Z2371⟩,⟨⟨Z473,Z3491,Z473,Z473⟩,⟨(R u71 Z1155 71),Z4005,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1880,Z2472⟩,⟨⟨(R Z627 u69 69),Z3665,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u91 Z1411 91),Z4108,(R u91 Z1411 91),(R u91 Z1411 91)⟩,Z2042,(R Z2696 u120 120)⟩⟩,⟨⟨⟨Z35,(R (R Z3102 u122 122) u123 123),Z35,Z35⟩,⟨Z870,Z3862,Z870,Z870⟩,(R u96 Z1631 96),Z2277⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3353,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1015,Z3947,Z1015,Z1015⟩,Z1777,Z2389⟩,⟨⟨Z513,Z3522,Z513,Z513⟩,⟨Z1269,Z4025,Z1269,Z1269⟩,(R u54 (R u6 Z1915 6) 54),(R u57 Z2499 57)⟩,⟨⟨(R u70 Z667 70),Z3712,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1436,Z4126,Z1436,Z1436⟩,Z2117,(R u56 (R u54 Z2756 54) 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z902,Z3884,Z902,Z902⟩,(R u1 Z1656 1),Z2330⟩,⟨⟨(R u1 Z385 1),Z3412,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z3967,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,(R (R Z1820 u44 44) u52 52),Z2414⟩,⟨⟨(R Z553 u44 44),Z3591,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1312,Z4045,Z1312,Z1312⟩,(R u7 Z1965 7),(R (R (R Z2592 u113 113) u118 118) u122 122)⟩,⟨⟨(R u7 Z701 7),Z3749,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1491,Z4145,Z1491,Z1491⟩,(R (R Z2168 u105 105) u122 122),(R u56 Z2807 56)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u125 Z3252 125),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z947,Z3911,Z947,Z947⟩,Z1715,Z2351⟩,⟨⟨Z440,Z3443,Z440,Z440⟩,⟨(R u7 Z1120 7),Z3987,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1847,Z2437⟩,⟨⟨Z579,Z3635,Z579,Z579⟩,⟨Z1389,Z4079,Z1389,Z1389⟩,(R u71 Z2000 71),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z746,Z3776,Z746,Z746⟩,⟨Z1525,Z4167,Z1525,Z1525⟩,(R (R Z2217 u105 105) u123 123),Z2843⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z824 65),Z3832,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u96 Z1614 96),Z2265⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3323,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z986,Z3935,Z986,Z986⟩,Z1749,Z2377⟩,⟨⟨Z481,Z3503,Z481,Z481⟩,⟨(R u56 Z1170 56),Z4011,(R u56 Z1170 56),(R u56 Z1170 56)⟩,Z1886,Z2478⟩,⟨⟨(R u6 Z638 6),Z3683,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1415,Z4113,Z1415,Z1415⟩,(R Z2062 u120 120),(R u54 Z2703 54)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u125 (R u121 Z3136 121) 125),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z876,Z3868,Z876,Z876⟩,(R u96 Z1635 96),Z2287⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3376,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1027 u5 5),Z3955,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1784,Z2394⟩,⟨⟨Z527,Z3546,Z527,Z527⟩,⟨Z1275,Z4030,Z1275,Z1275⟩,(R u6 Z1923 6),(R u57 Z2506 57)⟩,⟨⟨(R u70 Z674 70),Z3718,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1445,Z4131,Z1445,Z1445⟩,(R (R Z2138 u44 44) u58 58),(R u54 Z2760 54)⟩⟩,⟨⟨⟨Z163,Z3211,Z163,Z163⟩,⟨(R Z923 u27 27),Z3896,(R Z923 u27 27),(R Z923 u27 27)⟩,(R u65 Z1673 65),Z2334⟩,⟨⟨(R u65 Z399 65),Z3422,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u54 (R u6 Z1076 6) 54),Z3973,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,(R (R Z1824 u44 44) u52 52),Z2419⟩,⟨⟨Z557,Z3602,Z557,Z557⟩,⟨(R (R Z1320 u89 89) u122 122),Z4051,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u7 Z1973 7),Z2607⟩,⟨⟨Z709,Z3757,Z709,Z709⟩,⟨(R Z1505 u32 32),Z4150,(R Z1505 u32 32),(R Z1505 u32 32)⟩,Z2185,(R u56 Z2811 56)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3291,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z954,Z3917,Z954,Z954⟩,Z1721,Z2355⟩,⟨⟨Z450,Z3467,Z450,Z450⟩,⟨(R u7 Z1127 7),Z3993,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1851,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z587,Z3644,Z587,Z587⟩,⟨(R (R Z1396 u27 27) u32 32),Z4083,(R (R Z1396 u27 27) u32 32),(R (R Z1396 u27 27) u32 32)⟩,Z2005,Z2675⟩,⟨⟨(R u96 Z771 96),Z3784,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1549,(R (R Z2222 u105 105) u123 123),Z2850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z847,Z3839,Z847,Z847⟩,(R u96 Z1622 96),Z2269⟩,⟨⟨(R u71 Z308 71),Z3331,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z995,Z3939,Z995,Z995⟩,Z1760,Z2381⟩,⟨⟨(R Z500 u27 27),Z3509,(R Z500 u27 27),(R Z500 u27 27)⟩,⟨(R u96 Z1194 96),Z4015,(R u96 Z1194 96),(R u96 Z1194 96)⟩,Z1895,Z2484⟩,⟨⟨(R u6 Z647 6),Z3690,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u96 Z1419 96),Z4117,(R u96 Z1419 96),(R u96 Z1419 96)⟩,(R u57 Z2072 57),(R u54 Z2710 54)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u125 (R u121 Z3143 121) 125),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z884,Z3876,Z884,Z884⟩,(R u96 Z1639 96),(R Z2301 u61 61)⟩,⟨⟨Z368,Z3384,Z368,Z368⟩,⟨Z1041,Z3959,Z1041,Z1041⟩,Z1795,Z2399⟩,⟨⟨Z532,Z3566,Z532,Z532⟩,⟨Z1286,Z4036,Z1286,Z1286⟩,(R u70 Z1938 70),(R u54 Z2548 54)⟩,⟨⟨Z682,Z3724,Z682,Z682⟩,⟨(R Z1453 u61 61),Z4135,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R (R Z2143 u44 44) u58 58),(R u56 (R u54 Z2765 54) 56)⟩⟩,⟨⟨⟨Z189,(R (R (R Z3234 u59 59) u61 61) u64 64),Z189,Z189⟩,⟨Z928,Z3901,Z928,Z928⟩,Z1695,Z2339⟩,⟨⟨Z424,Z3430,Z424,Z424⟩,⟨(R u70 Z1091 70),Z3977,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1830,Z2427⟩,⟨⟨Z566,Z3611,Z566,Z566⟩,⟨(R u91 Z1356 91),Z4055,(R u91 Z1356 91),(R u91 Z1356 91)⟩,(R u7 Z1978 7),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u71 Z721 71),Z3761,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R u96 Z1511 96),Z4155,(R u96 Z1511 96),(R u96 Z1511 96)⟩,(R (R Z2193 u44 44) u59 59),(R u56 Z2815 56)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u96 Z3300 96),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z962,Z3921,Z962,Z962⟩,Z1727,Z2359⟩,⟨⟨Z457,Z3472,Z457,Z457⟩,⟨(R u71 Z1139 71),Z3997,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1863,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z599,Z3652,Z599,Z599⟩,⟨(R u91 Z1403 91),Z4088,(R u91 Z1403 91),(R u91 Z1403 91)⟩,(R u56 Z2019 56),Z2682⟩,⟨⟨(R u96 Z784 96),Z3791,(R u96 Z784 96),(R u96 Z784 96)⟩,(R (R Z1559 u27 27) u32 32),Z2253,(R Z2856 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u56 (R u54 Z2875 54) 56),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z802 1),Z3823,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u96 (R u91 Z1567 91) 96),Z2258⟩,⟨⟨(R u7 Z287 7),(R Z3311 u120 120),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z974 u52 52),Z3926,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1741,Z2367⟩,⟨⟨Z468,Z3483,Z468,Z468⟩,⟨(R u71 Z1150 71),Z4002,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1876 u5 5),Z2468⟩,⟨⟨Z613,Z3660,Z613,Z613⟩,⟨(R u96 (R u91 Z1408 91) 96),Z4105,(R u96 (R u91 Z1408 91) 96),(R u96 (R u91 Z1408 91) 96)⟩,Z2033,Z2693⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3099 u122 122) u123 123),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z860,Z3859,Z860,Z860⟩,(R u96 Z1628 96),Z2274⟩,⟨⟨(R u71 Z313 71),Z3341,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1004,Z3944,Z1004,Z1004⟩,Z1773,Z2386⟩,⟨⟨Z507,Z3517,Z507,Z507⟩,⟨(R u57 Z1226 57),Z4022,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1909 6),(R u57 Z2493 57)⟩,⟨⟨Z656,Z3707,Z656,Z656⟩,⟨Z1430,Z4123,Z1430,Z1430⟩,(R u57 Z2081 57),(R (R Z2749 u113 113) u118 118)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u125 Z3155 125),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z896,Z3881,Z896,Z896⟩,(R u1 Z1650 1),(R u125 Z2316 125)⟩,⟨⟨(R u1 Z379 1),Z3403,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1056 u69 69),Z3964,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1803,Z2411⟩,⟨⟨(R Z550 u44 44),Z3582,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R Z1294 u58 58),Z4041,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R Z1952 u118 118),(R (R (R Z2588 u113 113) u118 118) u122 122)⟩,⟨⟨(R u7 Z695 7),Z3742,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1487,Z4141,Z1487,Z1487⟩,(R (R Z2164 u105 105) u122 122),(R u54 Z2771 54)⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u125 Z3240 125),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z937,Z3906,Z937,Z937⟩,Z1705,Z2345⟩,⟨⟨Z433,Z3437,Z433,Z433⟩,⟨Z1110,Z3982,Z1110,Z1110⟩,Z1841,Z2433⟩,⟨⟨Z576,Z3629,Z576,Z576⟩,⟨(R (R u91 Z1373 91) u123 123),Z4061,(R (R u91 Z1373 91) u123 123),(R (R u91 Z1373 91) u123 123)⟩,(R u71 Z1994 71),Z2630⟩,⟨⟨(R u71 Z732 71),Z3773,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R u96 Z1520 96),Z4161,(R u96 Z1520 96),(R u96 Z1520 96)⟩,Z2203,Z2821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u57 Z2928 57),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z811 1),Z3829,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u91 Z1573 91),Z2262⟩,⟨⟨(R u7 Z295 7),Z3320,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z978,Z3930,Z978,Z978⟩,Z1746,Z2372⟩,⟨⟨Z474,Z3495,Z474,Z474⟩,⟨(R u71 Z1156 71),Z4006,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1881,Z2473⟩,⟨⟨(R Z628 u69 69),Z3666,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u96 Z1412 96),Z4110,(R u96 Z1412 96),(R u96 Z1412 96)⟩,Z2048,(R Z2698 u120 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3103 u123 123),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z872,Z3863,Z872,Z872⟩,(R u96 Z1632 96),Z2280⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3372,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1019,Z3948,Z1019,Z1019⟩,Z1778,Z2390⟩,⟨⟨(R u91 Z516 91),Z3524,(R u91 Z516 91),(R u91 Z516 91)⟩,⟨Z1270,Z4026,Z1270,Z1270⟩,(R u6 Z1918 6),(R u57 Z2502 57)⟩,⟨⟨(R u70 Z668 70),Z3713,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1439,Z4127,Z1439,Z1439⟩,Z2122,(R u56 (R u54 Z2757 54) 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u125 Z3187 125),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z905,Z3885,Z905,Z905⟩,(R u1 Z1659 1),Z2331⟩,⟨⟨(R u1 Z386 1),Z3413,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1069 6),Z3968,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1821 u44 44),Z2415⟩,⟨⟨Z554,Z3593,Z554,Z554⟩,⟨(R (R Z1317 u89 89) u122 122),Z4046,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u7 Z1967 7),(R (R Z2593 u118 118) u122 122)⟩,⟨⟨(R u7 Z703 7),Z3752,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1499,Z4146,Z1499,Z1499⟩,(R Z2169 u122 122),(R u56 Z2808 56)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u125 Z3253 125),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z951,Z3912,Z951,Z951⟩,Z1716,Z2352⟩,⟨⟨Z442,Z3445,Z442,Z442⟩,⟨(R u7 Z1122 7),Z3988,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1848,Z2439⟩,⟨⟨Z580,Z3637,Z580,Z580⟩,⟨Z1390,Z4080,Z1390,Z1390⟩,(R u71 Z2002 71),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z752,Z3778,Z752,Z752⟩,Z1526,(R (R Z2219 u105 105) u123 123),Z2844⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z830 65),Z3833,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 Z1616 96),Z2266⟩,⟨⟨(R u71 Z301 71),Z3324,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z990,Z3936,Z990,Z990⟩,Z1751,Z2378⟩,⟨⟨Z487,Z3505,Z487,Z487⟩,⟨(R u56 Z1176 56),Z4012,(R u56 Z1176 56),(R u56 Z1176 56)⟩,Z1889,Z2479⟩,⟨⟨(R u6 Z641 6),Z3684,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1416,Z4114,Z1416,Z1416⟩,(R Z2063 u120 120),(R u54 Z2704 54)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u125 (R u121 Z3137 121) 125),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z878,Z3873,Z878,Z878⟩,(R u96 Z1636 96),(R Z2297 u61 61)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3378,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1029 u5 5),Z3956,(R Z1029 u5 5),(R Z1029 u5 5)⟩,Z1786,Z2395⟩,⟨⟨Z528,Z3550,Z528,Z528⟩,⟨Z1277,Z4031,Z1277,Z1277⟩,(R u54 (R u6 Z1924 6) 54),Z2511⟩,⟨⟨(R u70 Z676 70),Z3719,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1450 u61 61),Z4132,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R (R Z2140 u44 44) u58 58),(R u54 Z2761 54)⟩⟩,⟨⟨⟨Z164,Z3231,Z164,Z164⟩,⟨(R Z924 u27 27),Z3897,(R Z924 u27 27),(R Z924 u27 27)⟩,(R u65 Z1679 65),Z2335⟩,⟨⟨(R u65 Z405 65),Z3424,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z3974,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,(R (R Z1825 u44 44) u52 52),Z2420⟩,⟨⟨Z558,Z3606,Z558,Z558⟩,⟨(R Z1321 u122 122),Z4052,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1974 7),Z2613⟩,⟨⟨(R u71 Z714 71),Z3758,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R u96 Z1508 96),Z4151,(R u96 Z1508 96),(R u96 Z1508 96)⟩,Z2188,(R u56 Z2812 56)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u96 Z3294 96),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z956,Z3918,Z956,Z956⟩,Z1722,Z2356⟩,⟨⟨Z451,Z3469,Z451,Z451⟩,⟨(R u7 Z1129 7),Z3994,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1852,(R Z2457 u44 44)⟩,⟨⟨Z590,Z3645,Z590,Z590⟩,⟨(R (R Z1398 u27 27) u32 32),Z4084,(R (R Z1398 u27 27) u32 32),(R (R Z1398 u27 27) u32 32)⟩,Z2011,Z2676⟩,⟨⟨(R u96 Z775 96),Z3786,(R u96 Z775 96),(R u96 Z775 96)⟩,Z1550,Z2250,(R Z2853 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3095,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z849,Z3840,Z849,Z849⟩,(R u96 Z1623 96),Z2270⟩,⟨⟨(R u71 Z309 71),Z3333,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z998,Z3940,Z998,Z998⟩,Z1763,Z2382⟩,⟨⟨Z501,Z3510,Z501,Z501⟩,⟨(R u96 Z1200 96),Z4016,(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R Z1900 u69 69),Z2485⟩,⟨⟨(R u6 Z648 6),Z3696,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u96 Z1420 96),Z4118,(R u96 Z1420 96),(R u96 Z1420 96)⟩,(R u57 Z2074 57),Z2712⟩⟩,⟨⟨⟨Z88,(R u125 (R u121 Z3144 121) 125),Z88,Z88⟩,⟨Z886,Z3877,Z886,Z886⟩,Z1640,(R Z2302 u61 61)⟩,⟨⟨(R u1 Z370 1),Z3385,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1051 u69 69),Z3960,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1797,Z2401⟩,⟨⟨Z533,Z3568,Z533,Z533⟩,⟨Z1290,Z4037,Z1290,Z1290⟩,(R u70 Z1940 70),Z2551⟩,⟨⟨Z686,Z3733,Z686,Z686⟩,⟨(R Z1454 u61 61),Z4137,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2154,(R u56 (R u54 Z2766 54) 56)⟩⟩,⟨⟨⟨Z190,(R (R Z3235 u61 61) u64 64),Z190,Z190⟩,⟨(R u91 Z929 91),Z3902,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1696,Z2340⟩,⟨⟨Z425,Z3432,Z425,Z425⟩,⟨(R u70 Z1095 70),Z3978,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1833,Z2429⟩,⟨⟨Z569,Z3613,Z569,Z569⟩,⟨(R u91 Z1365 91),Z4056,(R u91 Z1365 91),(R u91 Z1365 91)⟩,Z1979,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u71 Z723 71),Z3762,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1512,Z4156,Z1512,Z1512⟩,(R (R Z2194 u44 44) u59 59),Z2817⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3302,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z963,Z3922,Z963,Z963⟩,Z1730,Z2360⟩,⟨⟨Z459,Z3473,Z459,Z459⟩,⟨(R u71 Z1142 71),Z3998,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1866,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R Z601 u5 5),Z3653,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u91 Z1404 91),Z4089,(R u91 Z1404 91),(R u91 Z1404 91)⟩,Z2022,Z2683⟩,⟨⟨Z787,Z3792,Z787,Z787⟩,(R u96 (R u91 Z1561 91) 96),Z2254,(R Z2857 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R u56 (R Z2884 u52 52) 56) u64 64),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z804 1),Z3826,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u96 Z1569 96),Z2259⟩,⟨⟨(R u7 Z292 7),Z3317,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R Z975 u52 52),Z3927,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1742,Z2368⟩,⟨⟨Z469,Z3488,Z469,Z469⟩,⟨(R u71 Z1152 71),Z4003,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1877 u5 5),Z2469⟩,⟨⟨Z618,Z3661,Z618,Z618⟩,⟨(R u91 Z1409 91),Z4106,(R u91 Z1409 91),(R u91 Z1409 91)⟩,Z2038,(R Z2694 u120 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3100 u122 122) u123 123),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z863,Z3860,Z863,Z863⟩,(R u96 Z1629 96),Z2275⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3351,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1009,Z3945,Z1009,Z1009⟩,Z1774,Z2387⟩,⟨⟨(R u91 Z510 91),Z3519,(R u91 Z510 91),(R u91 Z510 91)⟩,⟨(R u57 Z1234 57),Z4023,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1912 6),(R u57 Z2496 57)⟩,⟨⟨(R u70 Z661 70),Z3708,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1431,Z4124,Z1431,Z1431⟩,(R u57 Z2083 57),(R u56 (R u54 Z2754 54) 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3158,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z898,Z3882,Z898,Z898⟩,(R u1 Z1653 1),(R Z2324 u105 105)⟩,⟨⟨(R u1 Z382 1),Z3408,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1057,Z3965,Z1057,Z1057⟩,Z1806,Z2412⟩,⟨⟨(R Z551 u44 44),Z3586,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R Z1295 u58 58),Z4042,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1958,(R (R (R Z2589 u113 113) u118 118) u122 122)⟩,⟨⟨(R u7 Z697 7),Z3743,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1488,Z4142,Z1488,Z1488⟩,(R (R Z2166 u105 105) u122 122),(R u54 Z2778 54)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u125 Z3241 125),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u91 Z939 91),Z3907,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1707,Z2346⟩,⟨⟨Z434,Z3439,Z434,Z434⟩,⟨(R u7 Z1116 7),Z3983,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1842,Z2434⟩,⟨⟨Z577,Z3632,Z577,Z577⟩,⟨(R (R u91 (R Z1374 u89 89) 91) u123 123),Z4062,(R (R u91 (R Z1374 u89 89) 91) u123 123),(R (R u91 (R Z1374 u89 89) 91) u123 123)⟩,(R u71 Z1997 71),Z2639⟩,⟨⟨Z735,Z3774,Z735,Z735⟩,⟨(R u96 Z1522 96),Z4165,(R u96 Z1522 96),(R u96 Z1522 96)⟩,Z2205,Z2823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z814,Z3830,Z814,Z814⟩,(R u91 Z1578 91),Z2263⟩,⟨⟨(R u7 Z296 7),Z3321,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z981,Z3933,Z981,Z981⟩,Z1747,Z2374⟩,⟨⟨Z475,Z3500,Z475,Z475⟩,⟨Z1158,Z4009,Z1158,Z1158⟩,Z1883,Z2474⟩,⟨⟨Z633,Z3670,Z633,Z633⟩,⟨(R u96 Z1413 96),Z4111,(R u96 Z1413 96),(R u96 Z1413 96)⟩,(R Z2060 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3104 u122 122),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z873,Z3864,Z873,Z873⟩,(R u96 Z1633 96),Z2283⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3373,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1022,Z3951,Z1022,Z1022⟩,Z1780,Z2392⟩,⟨⟨(R u91 Z519 91),Z3540,(R u91 Z519 91),(R u91 Z519 91)⟩,⟨Z1271,Z4027,Z1271,Z1271⟩,(R u6 Z1920 6),(R u57 Z2503 57)⟩,⟨⟨(R u70 Z670 70),Z3715,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1440,Z4129,Z1440,Z1440⟩,Z2124,(R u54 Z2758 54)⟩⟩,⟨⟨⟨Z161,(R u125 Z3194 125),Z161,Z161⟩,⟨Z911,Z3886,Z911,Z911⟩,Z1661,Z2332⟩,⟨⟨Z391,Z3415,Z391,Z391⟩,⟨(R u6 Z1071 6),Z3969,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1822 u52 52),Z2416⟩,⟨⟨Z555,Z3595,Z555,Z555⟩,⟨(R (R Z1318 u89 89) u122 122),Z4047,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u7 Z1968 7),Z2594⟩,⟨⟨(R u7 Z704 7),Z3754,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1500,Z4147,Z1500,Z1500⟩,Z2170,(R u56 Z2809 56)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3257,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z952,Z3915,Z952,Z952⟩,Z1718,Z2353⟩,⟨⟨Z443,Z3446,Z443,Z443⟩,⟨(R u7 Z1124 7),Z3991,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1849,Z2444⟩,⟨⟨Z584,Z3641,Z584,Z584⟩,⟨Z1391,Z4081,Z1391,Z1391⟩,(R u71 Z2003 71),(R Z2645 u123 123)⟩,⟨⟨(R Z760 u32 32),Z3780,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1532,(R (R Z2220 u105 105) u123 123),Z2845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z840 u89 89) u113 113),Z3835,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u96 Z1617 96),Z2267⟩,⟨⟨(R u71 Z302 71),Z3327,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z992,Z3937,Z992,Z992⟩,Z1752,Z2379⟩,⟨⟨(R Z495 u27 27),Z3506,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨(R Z1184 u32 32),Z4013,(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1890,Z2482⟩,⟨⟨(R u6 Z642 6),Z3688,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1417,Z4115,Z1417,Z1417⟩,(R u57 Z2067 57),(R u54 Z2706 54)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u125 (R u121 Z3138 121) 125),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z880,Z3874,Z880,Z880⟩,(R u96 Z1637 96),(R Z2299 u61 61)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3380,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1032,Z3957,Z1032,Z1032⟩,Z1789,Z2396⟩,⟨⟨Z529,Z3563,Z529,Z529⟩,⟨Z1281,Z4032,Z1281,Z1281⟩,(R u54 (R u6 Z1925 6) 54),Z2541⟩,⟨⟨(R u70 Z677 70),Z3721,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1451 u61 61),Z4133,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R (R Z2141 u44 44) u58 58),(R u54 Z2762 54)⟩⟩,⟨⟨⟨Z187,(R (R (R Z3232 u59 59) u61 61) u64 64),Z187,Z187⟩,⟨Z925,Z3899,Z925,Z925⟩,(R (R Z1687 u105 105) u113 113),Z2336⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3425,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1086 70),Z3975,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1827,Z2421⟩,⟨⟨Z560,Z3608,Z560,Z560⟩,⟨(R u91 Z1353 91),Z4053,(R u91 Z1353 91),(R u91 Z1353 91)⟩,(R u7 Z1976 7),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u71 Z717 71),Z3759,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R u96 Z1509 96),Z4152,(R u96 Z1509 96),(R u96 Z1509 96)⟩,(R (R Z2191 u44 44) u59 59),(R u56 Z2813 56)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3296,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z957,Z3919,Z957,Z957⟩,Z1724,Z2357⟩,⟨⟨Z453,Z3470,Z453,Z453⟩,⟨(R u7 Z1130 7),Z3995,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1857,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z593,Z3647,Z593,Z593⟩,⟨(R (R Z1400 u27 27) u32 32),Z4085,(R (R Z1400 u27 27) u32 32),(R (R Z1400 u27 27) u32 32)⟩,Z2016,Z2677⟩,⟨⟨(R u96 Z777 96),Z3787,(R u96 Z777 96),(R u96 Z777 96)⟩,(R (R Z1555 u27 27) u32 32),Z2251,(R Z2854 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3096,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z854,Z3841,Z854,Z854⟩,(R u96 Z1625 96),Z2271⟩,⟨⟨(R u71 Z310 71),Z3335,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1001,Z3941,Z1001,Z1001⟩,Z1768,Z2383⟩,⟨⟨(R u91 Z503 91),Z3512,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R Z1212 u120 120),Z4018,(R Z1212 u120 120),(R Z1212 u120 120)⟩,(R Z1901 u69 69),Z2486⟩,⟨⟨(R u6 Z650 6),Z3697,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1421,Z4120,Z1421,Z1421⟩,(R u57 Z2076 57),Z2713⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u125 (R u121 Z3148 121) 125),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z889,Z3878,Z889,Z889⟩,(R u1 Z1644 1),Z2304⟩,⟨⟨(R u1 Z373 1),Z3386,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1053 u69 69),Z3961,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1798,Z2404⟩,⟨⟨Z535,Z3569,Z535,Z535⟩,⟨(R Z1291 u58 58),Z4038,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u70 Z1944 70),(R u54 Z2560 54)⟩,⟨⟨(R u7 Z688 7),Z3735,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1475 u89 89),Z4138,(R Z1475 u89 89),(R Z1475 u89 89)⟩,Z2156,(R u56 (R u54 Z2767 54) 56)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R Z3236 u59 59) u64 64),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z931,Z3903,Z931,Z931⟩,Z1698,Z2341⟩,⟨⟨Z427,Z3433,Z427,Z427⟩,⟨(R u70 Z1097 70),Z3979,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1836,Z2430⟩,⟨⟨Z572,Z3620,Z572,Z572⟩,⟨(R (R u91 (R Z1370 u89 89) 91) u123 123),Z4057,(R (R u91 (R Z1370 u89 89) 91) u123 123),(R (R u91 (R Z1370 u89 89) 91) u123 123)⟩,(R u71 Z1988 71),(R Z2620 u59 59)⟩,⟨⟨(R u71 Z726 71),Z3763,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1513,Z4157,Z1513,Z1513⟩,(R (R Z2195 u44 44) u59 59),Z2818⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u96 Z3303 96),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z965,Z3923,Z965,Z965⟩,Z1731,Z2361⟩,⟨⟨Z460,Z3477,Z460,Z460⟩,⟨(R u71 Z1144 71),Z3999,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1869,Z2462⟩,⟨⟨(R Z602 u5 5),Z3654,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u91 Z1405 91),Z4102,(R u91 Z1405 91),(R u91 Z1405 91)⟩,(R u56 Z2023 56),Z2687⟩,⟨⟨Z792,Z3803,Z792,Z792⟩,(R u96 Z1562 96),Z2255,(R u56 (R u54 Z2862 54) 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u57 Z2926 57),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z806 1),Z3827,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u91 Z1571 91),Z2260⟩,⟨⟨(R u7 Z293 7),Z3318,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R Z976 u52 52),Z3928,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1744,Z2369⟩,⟨⟨Z472,Z3489,Z472,Z472⟩,⟨(R u71 Z1153 71),Z4004,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1879,Z2470⟩,⟨⟨Z619,Z3663,Z619,Z619⟩,⟨(R u91 Z1410 91),Z4107,(R u91 Z1410 91),(R u91 Z1410 91)⟩,Z2039,(R Z2695 u120 120)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3101 u122 122) u123 123),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z868,Z3861,Z868,Z868⟩,(R u96 Z1630 96),Z2276⟩,⟨⟨Z315,Z3352,Z315,Z315⟩,⟨Z1013,Z3946,Z1013,Z1013⟩,Z1775,Z2388⟩,⟨⟨(R u91 Z512 91),Z3521,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R u57 Z1235 57),Z4024,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1914 6),(R u57 Z2497 57)⟩,⟨⟨(R u70 Z664 70),Z3710,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1434,Z4125,Z1434,Z1434⟩,Z2086,(R u56 (R u54 Z2755 54) 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u54 Z3178 54),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z899,Z3883,Z899,Z899⟩,(R u1 Z1655 1),Z2329⟩,⟨⟨(R u1 Z383 1),Z3410,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1063 6),Z3966,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1812,Z2413⟩,⟨⟨(R Z552 u44 44),Z3589,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1309,Z4043,Z1309,Z1309⟩,(R u7 Z1962 7),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u7 Z700 7),Z3746,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1490,Z4144,Z1490,Z1490⟩,(R (R Z2167 u105 105) u122 122),Z2806⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u125 Z3251 125),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u91 Z942 91),Z3908,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1710,Z2348⟩,⟨⟨Z437,Z3441,Z437,Z437⟩,⟨(R u7 Z1118 7),Z3984,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1846,Z2435⟩,⟨⟨Z578,Z3633,Z578,Z578⟩,⟨Z1375,Z4078,Z1375,Z1375⟩,(R u71 Z1999 71),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z739,Z3775,Z739,Z739⟩,⟨(R u96 Z1523 96),Z4166,(R u96 Z1523 96),(R u96 Z1523 96)⟩,Z2214,Z2824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3052,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z821 65),Z3831,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u91 Z1579 91),Z2264⟩,⟨⟨(R u7 Z297 7),Z3322,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z984,Z3934,Z984,Z984⟩,Z1748,Z2376⟩,⟨⟨Z478,Z3501,Z478,Z478⟩,⟨Z1163,Z4010,Z1163,Z1163⟩,Z1884,Z2475⟩,⟨⟨(R u6 Z635 6),Z3680,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u96 Z1414 96),Z4112,(R u96 Z1414 96),(R u96 Z1414 96)⟩,(R Z2061 u120 120),Z2700⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u125 (R u121 Z3132 121) 125),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z875,Z3866,Z875,Z875⟩,(R u96 Z1634 96),Z2285⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3375,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1025 u5 5),Z3952,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1783,Z2393⟩,⟨⟨Z522,Z3545,Z522,Z522⟩,⟨Z1272,Z4029,Z1272,Z1272⟩,(R u54 (R u6 Z1921 6) 54),(R u57 Z2505 57)⟩,⟨⟨(R u70 Z673 70),Z3716,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1442,Z4130,Z1442,Z1442⟩,Z2126,(R u54 Z2759 54)⟩⟩,⟨⟨⟨Z162,(R (R Z3210 u118 118) u122 122),Z162,Z162⟩,⟨(R Z919 u27 27),Z3895,(R Z919 u27 27),(R Z919 u27 27)⟩,(R u65 Z1670 65),Z2333⟩,⟨⟨(R u65 Z396 65),Z3417,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z3970,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,(R (R Z1823 u44 44) u52 52),Z2418⟩,⟨⟨Z556,Z3596,Z556,Z556⟩,⟨(R (R Z1319 u89 89) u122 122),Z4049,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u7 Z1971 7),Z2606⟩,⟨⟨(R u7 Z706 7),Z3756,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R Z1502 u32 32),Z4148,(R Z1502 u32 32),(R Z1502 u32 32)⟩,Z2181,(R u56 Z2810 56)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3262 u123 123),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z953,Z3916,Z953,Z953⟩,Z1720,Z2354⟩,⟨⟨Z446,Z3458,Z446,Z446⟩,⟨(R u7 Z1126 7),Z3992,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1850,Z2450⟩,⟨⟨Z586,Z3642,Z586,Z586⟩,⟨Z1395,Z4082,Z1395,Z1395⟩,(R u71 Z2004 71),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R Z763 u32 32),Z3782,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1534,(R Z2221 u123 123),Z2849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z845,Z3837,Z845,Z845⟩,(R u96 Z1619 96),Z2268⟩,⟨⟨(R u71 Z303 71),Z3328,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z993,Z3938,Z993,Z993⟩,Z1754,Z2380⟩,⟨⟨(R Z498 u27 27),Z3508,(R Z498 u27 27),(R Z498 u27 27)⟩,⟨(R u96 Z1191 96),Z4014,(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1892,Z2483⟩,⟨⟨(R u6 Z644 6),Z3689,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u96 Z1418 96),Z4116,(R u96 Z1418 96),(R u96 Z1418 96)⟩,(R u57 Z2070 57),(R u54 Z2707 54)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u125 (R u121 Z3142 121) 125),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z882,Z3875,Z882,Z882⟩,(R u96 Z1638 96),(R Z2300 u61 61)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3382,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1037,Z3958,Z1037,Z1037⟩,Z1794,Z2398⟩,⟨⟨Z530,Z3564,Z530,Z530⟩,⟨Z1283,Z4034,Z1283,Z1283⟩,(R u70 Z1935 70),(R u54 Z2547 54)⟩,⟨⟨(R u70 Z679 70),Z3722,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1452 u61 61),Z4134,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R Z2142 u58 58),(R u56 (R u54 Z2764 54) 56)⟩⟩,⟨⟨⟨Z188,(R (R (R Z3233 u59 59) u61 61) u64 64),Z188,Z188⟩,⟨(R u91 Z926 91),Z3900,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1693,Z2337⟩,⟨⟨Z421,Z3427,Z421,Z421⟩,⟨(R u70 Z1089 70),Z3976,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1828,Z2425⟩,⟨⟨Z562,Z3610,Z562,Z562⟩,⟨(R u91 Z1354 91),Z4054,(R u91 Z1354 91),(R u91 Z1354 91)⟩,(R u7 Z1977 7),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u71 Z720 71),Z3760,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R u96 Z1510 96),Z4153,(R u96 Z1510 96),(R u96 Z1510 96)⟩,(R Z2192 u44 44),(R u56 Z2814 56)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u96 Z3297 96),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z959,Z3920,Z959,Z959⟩,Z1725,Z2358⟩,⟨⟨Z454,Z3471,Z454,Z454⟩,⟨Z1132,Z3996,Z1132,Z1132⟩,Z1860,(R Z2459 u64 64)⟩,⟨⟨Z596,Z3651,Z596,Z596⟩,⟨(R u96 (R u91 Z1402 91) 96),Z4087,(R u96 (R u91 Z1402 91) 96),(R u96 (R u91 Z1402 91) 96)⟩,(R u56 Z2017 56),Z2681⟩,⟨⟨(R u96 Z781 96),Z3789,(R u96 Z781 96),(R u96 Z781 96)⟩,(R (R Z1557 u27 27) u32 32),Z2252,(R Z2855 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3097,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z856,Z3854,Z856,Z856⟩,(R u96 Z1626 96),Z2272⟩,⟨⟨(R u71 Z311 71),Z3337,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1002,Z3942,Z1002,Z1002⟩,Z1769,Z2384⟩,⟨⟨Z504,Z3514,Z504,Z504⟩,⟨(R u57 Z1223 57),Z4020,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1902 u69 69),Z2487⟩,⟨⟨(R u6 Z651 6),Z3701,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1428,Z4121,Z1428,Z1428⟩,(R u57 Z2078 57),Z2719⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u125 (R u121 Z3149 121) 125),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z892,Z3879,Z892,Z892⟩,(R u1 Z1647 1),(R u125 Z2305 125)⟩,⟨⟨(R u1 Z376 1),Z3388,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1054 u69 69),Z3962,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1799,Z2409⟩,⟨⟨Z538,Z3570,Z538,Z538⟩,⟨(R Z1292 u58 58),Z4039,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1946 70),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u7 Z691 7),Z3737,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1481,Z4139,Z1481,Z1481⟩,Z2158,(R u56 (R u54 Z2768 54) 56)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z3237 u59 59) u61 61),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u91 Z933 91),Z3904,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1701,Z2342⟩,⟨⟨Z428,Z3434,Z428,Z428⟩,⟨(R u70 Z1100 70),Z3980,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1837,Z2431⟩,⟨⟨Z574,Z3625,Z574,Z574⟩,⟨(R (R u91 (R Z1371 u89 89) 91) u123 123),Z4058,(R (R u91 (R Z1371 u89 89) 91) u123 123),(R (R u91 (R Z1371 u89 89) 91) u123 123)⟩,(R u71 Z1991 71),Z2626⟩,⟨⟨(R u71 Z729 71),Z3767,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R u96 Z1518 96),Z4159,(R u96 Z1518 96),(R u96 Z1518 96)⟩,(R Z2196 u59 59),Z2819⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u96 Z3306 96),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z972,Z3924,Z972,Z972⟩,Z1733,Z2362⟩,⟨⟨Z463,Z3479,Z463,Z463⟩,⟨(R u71 Z1146 71),Z4000,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1874 u5 5),Z2464⟩,⟨⟨Z607,Z3656,Z607,Z607⟩,⟨(R u96 (R u91 Z1406 91) 96),Z4103,(R u96 (R u91 Z1406 91) 96),(R u96 (R u91 Z1406 91) 96)⟩,(R u56 Z2025 56),Z2688⟩,⟨⟨(R u1 Z795 1),Z3806,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u96 (R u91 Z1565 91) 96),Z2256,(R u56 (R u54 Z2863 54) 56)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471399 ok2471399)

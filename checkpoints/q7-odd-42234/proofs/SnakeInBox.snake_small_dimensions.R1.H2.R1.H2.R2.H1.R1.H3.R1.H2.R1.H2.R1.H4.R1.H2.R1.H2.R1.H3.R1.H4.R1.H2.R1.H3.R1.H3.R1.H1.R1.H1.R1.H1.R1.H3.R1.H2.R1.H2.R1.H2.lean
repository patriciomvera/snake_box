import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2474300 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 3309947) (lf 1204357) (lf 1204357)) (lf 129204227498147) (lf 16040845519) (lf 16175194287)) (node (node (lf 14161207443) (lf 16107044881) (lf 14161207443) (lf 14161207443)) (lf 483379) (lf 999919527894007962) (lf 1153058410315186392)) (node (node (lf 120407060603027) (lf 139652204838996) (lf 120407060603027) (lf 120407060603027)) (lf 94905178124558541550665770) (lf 195720049893412) (lf 1157564759124410608)) (node (lf 12013887651) (lf 12819341473) (lf 131407546245291) (lf 3178833))) (node (node (node (lf 6198790635083801870468) (lf 1089553) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7315365933) (lf 1744981) (lf 13577312605488510992432)) (node (node (lf 99516339658901) (lf 131951596797976) (lf 99516339658901) (lf 99516339658901)) (lf 11363446580124630417428) (lf 105181121517887267174711324) (lf 114248139091603012690067514)) (node (node (lf 6241361941) (lf 136355548954736) (lf 6241361941) (lf 6241361941)) (lf 855786745484361882) (lf 15638225063) (lf 3162383)) (node (lf 125905692598437) (lf 1153025970829459616) (lf 59930565189709) (lf 3490139))) (node (node (node (lf 1679517) (lf 1187975) (lf 1679517) (lf 1679517)) (lf 3154468903) (lf 990909030104334484) (lf 9445818464107210014896)) (node (node (lf 86871620378758) (lf 13423247412) (lf 86871620378758) (lf 86871620378758)) (lf 1396149973103820838) (lf 6376087583) (lf 139104060407996)) (node (lf 6375612447) (lf 16980091067) (lf 66528037642281) (lf 3277089)) (node (lf 57728185999399) (lf 1044953874766045380) (lf 132507057873069) (lf 3359083))) (node (node (node (lf 927837191354318982) (lf 11274616849) (lf 927837191354318982) (lf 927837191354318982)) (lf 1450033) (lf 12765696389844770185242) (lf 2089207)) (node (node (lf 119309428007061) (lf 138550948364346) (lf 119309428007061) (lf 119309428007061)) (lf 12416622745) (lf 6241787937) (lf 140203773386943)) (node (lf 8191210140627843104918) (lf 4228341791) (lf 136904835899593) (lf 3424565)) (node (lf 101716705222821) (lf 14027432139) (lf 9298240007368015970476) (lf 3359091)))) (node (node (node (node (lf 1335443) (lf 3441021) (lf 1335443) (lf 1335443)) (lf 129205167055019) (lf 1513271052884082704) (lf 16040943823)) (node (node (lf 1220629) (lf 16912449553) (lf 1220629) (lf 1220629)) (lf 12550824099) (lf 8389369947) (lf 9445854497302006923448)) (node (node (lf 120409073901723) (lf 136354072559706) (lf 120409073901723) (lf 120409073901723)) (lf 105016045559963) (lf 130307497681093) (lf 3449251)) (node (lf 29140078370853) (lf 12819243169) (lf 131407411765419) (lf 3424597))) (node (node (node (lf 368657) (lf 12080685108) (lf 368657) (lf 368657)) (lf 15906218155) (lf 22817710100) (lf 13577312604388730732592)) (node (node (lf 6641530511650192507012) (lf 98967321215016) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 103915996995733) (lf 139103053766861) (lf 1711436586065690684)) (node (node (lf 12684861595) (lf 139654620758136) (lf 12684861595) (lf 12684861595)) (lf 68723570860085) (lf 16040878247) (lf 3293455)) (node (lf 8412490009117514285188) (lf 117111747322053) (lf 68727060930661) (lf 3408225))) (node (node (node (lf 385041) (lf 12483354682) (lf 385041) (lf 385041)) (lf 7449600047) (lf 119311307448473) (lf 9445818463007429755056)) (node (node (lf 18143619768329) (lf 128654940913716) (lf 18143619768329) (lf 18143619768329)) (lf 1515577) (lf 8523604059) (lf 69826438225983)) (node (lf 6375596055) (lf 139100906021037) (lf 16712016101) (lf 3211559)) (node (lf 89464347826477860678582308) (lf 1044953874766045320) (lf 139104127639757) (lf 3342701))) (node (node (node (lf 401425) (lf 12482723857) (lf 401425) (lf 401425)) (lf 11216124826914795126800) (lf 122610379350219) (lf 25233924152)) (node (node (lf 7969822190145161576596) (lf 15302459492) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136901614280857) (lf 193520355377184) (lf 1153061708313116862)) (node (lf 10625473221738958618640) (lf 8523341871) (lf 136905372803241) (lf 3359031)) (node (lf 6789194545579406164104) (lf 14027432133) (lf 69826572574827) (lf 3506547)))) (node (node (node (node (lf 1351813) (lf 3359103) (lf 1351813) (lf 1351813)) (lf 1053944579064430763) (lf 132505178579145) (lf 17114718415)) (node (node (lf 1243022086335823893) (lf 92369177608216) (lf 1243022086335823893) (lf 1243022086335823893)) (lf 33538661834789) (lf 68725718605853) (lf 8389615707)) (node (node (lf 981886983818403986) (lf 131956697071716) (lf 981886983818403986) (lf 981886983818403986)) (lf 105015911276715) (lf 128108474179749) (lf 3383707)) (node (lf 1315106070263595045) (lf 17248526521) (lf 1071986469458493610) (lf 3359063))) (node (node (node (lf 1207006484530167824) (lf 14630821978) (lf 1207006484530167824) (lf 1207006484530167824)) (lf 12684992677) (lf 121510330785941) (lf 132507192107185)) (node (node (lf 1237015) (lf 119858042454056) (lf 1237015) (lf 1237015)) (lf 846777897163571364) (lf 1135028616763703500) (lf 141304224653533)) (node (lf 14832378013) (lf 68723570810909) (lf 130857454813350) (lf 3375385)) (node (lf 1368103) (lf 954875284611965060) (lf 68727060930605) (lf 3514795))) (node (node (node (lf 1433745) (lf 15301927012) (lf 1433745) (lf 1433745)) (lf 16040468655) (lf 119311240331416) (lf 2023635)) (node (node (lf 10330428900450345598984) (lf 139650057355316) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 3825541145) (lf 140202699612367) (lf 1720444884026638398)) (node (lf 12819112095) (lf 16980091061) (lf 16175145161) (lf 3457321)) (node (lf 89464347826477860678565896) (lf 129207314784459) (lf 132507057823917) (lf 3309935))) (node (node (node (lf 1450129) (lf 14227767313) (lf 1450129) (lf 1450129)) (lf 16174686383) (lf 121510733373595) (lf 141303956299993)) (node (node (lf 1269787) (lf 16913072252) (lf 1269787) (lf 1269787)) (lf 136901614182553) (lf 15369789603) (lf 17249067261)) (node (lf 725166411895472272) (lf 17114325179) (lf 1925227) (lf 3506487)) (node (lf 8560118009301034123400) (lf 15906480325) (lf 1648379043718709294) (lf 3408249)))) (node (node (node (node (lf 1368199) (lf 3473791) (lf 1368199) (lf 1368199)) (lf 4094009387) (lf 14698586323) (lf 62129856946281)) (node (node (lf 117108257235091) (lf 116558433779736) (lf 117108257235091) (lf 117108257235091)) (lf 33538930286613) (lf 8389369933) (lf 8523833403)) (node (node (lf 6241361947) (lf 131957099724906) (lf 6241361947) (lf 6241361947)) (lf 855787295844221098) (lf 1044961022799544484) (lf 3244301)) (node (lf 99517413499043) (lf 17248493729) (lf 62129722712165) (lf 3539287))) (node (node (node (lf 1286277) (lf 16644087928) (lf 1286277) (lf 1286277)) (lf 1433647) (lf 121510330671253) (lf 132507057856689)) (node (node (lf 253975) (lf 136350717116456) (lf 253975) (lf 253975)) (lf 846777897163456660) (lf 1135028616360984732) (lf 140754468831452)) (node (lf 8117414157133615939732) (lf 11658900734477227884572) (lf 1908841) (lf 3162395)) (node (lf 11745419427) (lf 119311039013061) (lf 110016824868412175078228012) (lf 3457381))) (node (node (node (lf 1695879) (lf 16912539772) (lf 1695879) (lf 1695879)) (lf 12819226791) (lf 1117012018828214424) (lf 1728691)) (node (node (lf 119309428007063) (lf 125356808634426) (lf 119309428007063) (lf 119309428007063)) (lf 66524279119913) (lf 139652943790238) (lf 141304358887647)) (node (lf 14966579355) (lf 139100905971869) (lf 15638012073) (lf 3211569)) (node (lf 128104447402149) (lf 1679437) (lf 139104127590573) (lf 3441009))) (node (node (node (lf 12013707411) (lf 15301640209) (lf 12013707411) (lf 12013707411)) (lf 8855234388183685070992) (lf 999920078253867210) (lf 141303956185305)) (node (node (lf 87421711769747) (lf 128657088397396) (lf 87421711769747) (lf 87421711769747)) (lf 34638710399003) (lf 1876069) (lf 141304224751857)) (node (lf 15235063971) (lf 140200551866527) (lf 1630363545496281130) (lf 3522875)) (node (lf 1342104577880981547) (lf 14966989007) (lf 132507192090831) (lf 3506553))))) (node (node (node (node (node (lf 1335429) (lf 3375485) (lf 1335429) (lf 1335429)) (lf 129205167038635) (lf 1071978771065200842) (lf 140203907735759)) (node (node (lf 12013756563) (lf 16107315312) (lf 12013756563) (lf 12013756563)) (lf 12550840499) (lf 1810525) (lf 1153058410315186360)) (node (node (lf 120409073885339) (lf 125358956118106) (lf 120409073885339) (lf 120409073885339)) (lf 94905178124558541550665754) (lf 195720318328868) (lf 3219847)) (node (lf 15235113123) (lf 17248542909) (lf 130307900334283) (lf 3342673))) (node (node (node (lf 7379382255801213173892) (lf 1187973) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11879686315) (lf 22817767509) (lf 111225344864161882050265136)) (node (node (lf 117108525703317) (lf 136349643374616) (lf 117108525703317) (lf 117108525703317)) (lf 11363464594523139899412) (lf 121510733455565) (lf 2072701)) (node (node (lf 6241624093) (lf 138554572243056) (lf 6241624093) (lf 6241624093)) (lf 1548349) (lf 16577847529) (lf 3211535)) (node (lf 125906229469349) (lf 1153025970829394080) (lf 59930565189677) (lf 3342685))) (node (node (node (lf 1679533) (lf 10201653272) (lf 1679533) (lf 1679533)) (lf 4228243499) (lf 990910679573102740) (lf 8892402629997261095088)) (node (node (lf 86871553228934) (lf 116560312827956) (lf 86871553228934) (lf 86871553228934)) (lf 1396149973103820822) (lf 1040479) (lf 1153060608667254972)) (node (lf 2080595991) (lf 103916399665325) (lf 1621357445551783976) (lf 3326241)) (node (lf 57727112241161) (lf 972891882211803272) (lf 139104127639781) (lf 3391851))) (node (node (node (lf 1187857) (lf 11275477032) (lf 1187857) (lf 1187857)) (lf 62125695688745) (lf 1558312547454246938) (lf 2039929)) (node (node (lf 119309428072601) (lf 139650460008506) (lf 119309428072601) (lf 119309428072601)) (lf 16711622837) (lf 193520355475536) (lf 1153061708850118878)) (node (lf 1318945) (lf 8523341883) (lf 136904835899561) (lf 3473717)) (node (lf 97318121808009) (lf 13758980293) (lf 9298226494919463764140) (lf 3391859)))) (node (node (node (node (lf 89070240841860) (lf 3473789) (lf 89070240841860) (lf 89070240841860)) (lf 129205167022243) (lf 114912858317001) (lf 16040943791)) (node (node (lf 46731190542357) (lf 16912621692) (lf 46731190542357) (lf 46731190542357)) (lf 12550824083) (lf 6241869853) (lf 1153058409375531192)) (node (node (lf 120409073868947) (lf 138553095848026) (lf 120409073868947) (lf 120409073868947)) (lf 103916399648939) (lf 130307497681061) (lf 3482023)) (node (lf 55528357437477) (lf 17248542897) (lf 129207851638955) (lf 3473749))) (node (node (node (lf 630801) (lf 12483338298) (lf 630801) (lf 630801)) (lf 11879686309) (lf 121510599237843) (lf 132507192107241)) (node (node (lf 7822122132367603810436) (lf 102265856147496) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 103916265447573) (lf 139103053766813) (lf 1711436586065559612)) (node (node (lf 14832345243) (lf 139654889193596) (lf 14832345243) (lf 14832345243)) (lf 68723570860077) (lf 16577847463) (lf 3326223)) (node (lf 8412526037914533249156) (lf 125907840344261) (lf 62129722662989) (lf 3440993))) (node (node (node (lf 385055) (lf 1638535) (lf 385055) (lf 385055)) (lf 11879702699) (lf 136903762026649) (lf 1007667)) (node (node (lf 31338296188949) (lf 131953475846196) (lf 31338296188949) (lf 31338296188949)) (lf 3825639465) (lf 6376087583) (lf 1720444884832075870)) (node (lf 6375858207) (lf 139100906021021) (lf 15638241481) (lf 3227943)) (node (lf 89464347790445215167578120) (lf 8560262142083443753096) (lf 139104127639725) (lf 3162479))) (node (node (node (lf 663569) (lf 12483436602) (lf 663569) (lf 663569)) (lf 11216124826914660876304) (lf 122610379350171) (lf 206716307046456)) (node (node (lf 7969822186296669536392) (lf 15705112682) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12416524441) (lf 193520221159456) (lf 1148553160883421374)) (node (lf 10805829789) (lf 8523341855) (lf 132506789159081) (lf 3408183)) (node (lf 8560118009301034123428) (lf 14832771277) (lf 62129856929839) (lf 3539315)))) (node (node (node (node (lf 1613957) (lf 3383707) (lf 1613957) (lf 1613957)) (lf 1053944578930204834) (lf 941365585509941392) (lf 17114718383)) (node (node (lf 1243039678521868309) (lf 98966247473176) (lf 1243039678521868309) (lf 1243039678521868309)) (lf 33538661834773) (lf 6241820749) (lf 8389615675)) (node (node (lf 1286173) (lf 136354743648356) (lf 1286173) (lf 1286173)) (lf 105015911276699) (lf 130307497435301) (lf 3178761)) (node (lf 95119098552483) (lf 12685025441) (lf 1062978719843958954) (lf 3408215))) (node (node (node (lf 1286289) (lf 15301910628) (lf 1286289) (lf 1286289)) (lf 15906218149) (lf 121510599237829) (lf 141303419363537)) (node (node (lf 2080579607) (lf 125355600674856) (lf 2080579607) (lf 2080579607)) (lf 846777897163571348) (lf 995415378645057692) (lf 141304224653501)) (node (lf 12684861589) (lf 11658617006051033448476) (lf 135255501324454) (lf 3424537)) (node (lf 161631296618535) (lf 1026932878649892996) (lf 68726792429645) (lf 3375461))) (node (node (node (lf 1695889) (lf 15704580202) (lf 1695889) (lf 1695889)) (lf 11745452199) (lf 136354006204568) (lf 2023603)) (node (node (lf 10330428900450345582600) (lf 13423296570) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 8120639529) (lf 140202699612319) (lf 14093884496544365527102)) (node (lf 14966595743) (lf 16980091053) (lf 16175145129) (lf 3506473)) (node (lf 97318121824421) (lf 129207314800843) (lf 139104396091597) (lf 3342703))) (node (node (node (lf 1712273) (lf 14228267092) (lf 1712273) (lf 1712273)) (lf 11879686313) (lf 122610245066907) (lf 141303956299961)) (node (node (lf 50031738740763) (lf 17047289982) (lf 50031738740763) (lf 50031738740763)) (lf 1116994424494424216) (lf 1925347) (lf 141304358969585)) (node (lf 11208532131) (lf 17114325167) (lf 61030211084331) (lf 3522871)) (node (lf 8560118009301034107016) (lf 15906611405) (lf 1648386740300103726) (lf 3424633)))) (node (node (node (node (lf 1122313) (lf 3506559) (lf 1122313) (lf 1122313)) (lf 7315234859) (lf 14295916691) (lf 62129856946257)) (node (node (lf 99516339626131) (lf 119856968712216) (lf 99516339626131) (lf 99516339626131)) (lf 31339638464533) (lf 8389369885) (lf 8255266907)) (node (node (lf 2214830101) (lf 136355146301546) (lf 2214830101) (lf 2214830101)) (lf 855787295844221082) (lf 1062975421309026468) (lf 3260685)) (node (lf 125905692565667) (lf 17248428193) (lf 68727060930667) (lf 3359067))) (node (node (node (lf 1417349) (lf 16912523388) (lf 1417349) (lf 1417349)) (lf 3288719399) (lf 990910679573217476) (lf 141303419347153)) (node (node (lf 87421443301523) (lf 138549740404776) (lf 87421443301523) (lf 87421443301523)) (lf 3825623063) (lf 1826911) (lf 140754468831420)) (node (lf 1302559) (lf 12685107381) (lf 66528037642341) (lf 3195163)) (node (lf 783718705347707014) (lf 128107132035269) (lf 132507057873125) (lf 3506533))) (node (node (node (lf 1433759) (lf 17046757502) (lf 1433759) (lf 1433759)) (lf 16040452263) (lf 1794139) (lf 135255098540210)) (node (node (lf 88520954912905) (lf 128655343566906) (lf 88520954912905) (lf 88520954912905)) (lf 66524279119897) (lf 139652943691934) (lf 141304358887615)) (node (lf 12819095703) (lf 9298010295745849426076) (lf 136905372803301) (lf 3309873)) (node (lf 101716705222823) (lf 6241787981) (lf 9298240007368016167116) (lf 3457393))) (node (node (node (lf 14161191059) (lf 15302008932) (lf 14161191059) (lf 14161191059)) (lf 1466419) (lf 999920078253867162) (lf 141303956185273)) (node (node (lf 102815008792731) (lf 131955623329876) (lf 102815008792731) (lf 102815008792731)) (lf 33539064487979) (lf 195720318353509) (lf 17249050873)) (node (lf 11476983971) (lf 1144019321196232862) (lf 1630370142566047786) (lf 3277117)) (node (lf 102816082665643) (lf 16040730831) (lf 132507192090799) (lf 3539321))))) (node (node (node (node (node (lf 1204359) (lf 3391869) (lf 1204359) (lf 1204359)) (lf 102816082649251) (lf 1712209) (lf 140203907735727)) (node (node (lf 14161240211) (lf 16643981329) (lf 14161240211) (lf 14161240211)) (lf 12148170915) (lf 6241869909) (lf 1153058410315055288)) (node (node (lf 102815008776339) (lf 128657491050586) (lf 102815008776339) (lf 102815008776339)) (lf 105016045559987) (lf 130307766132963) (lf 3350935)) (node (lf 8338730055520019054755) (lf 12819308721) (lf 130307900334251) (lf 3375445))) (node (node (node (lf 7379454313395251101828) (lf 10201636888) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11611234469) (lf 186923151433748) (lf 13577312605488510795824)) (node (node (lf 117110136316053) (lf 138548666662936) (lf 117110136316053) (lf 117110136316053)) (lf 11363464596172608667668) (lf 139103053766869) (lf 68726792364093)) (node (node (lf 10805813403) (lf 139654083887216) (lf 10805813403) (lf 10805813403)) (lf 33539064504365) (lf 16040927399) (lf 3244303)) (node (lf 125906229502117) (lf 1153025970560958624) (lf 68726792478797) (lf 3318163))) (node (node (node (lf 918828892453732484) (lf 11275395112) (lf 918828892453732484) (lf 918828892453732484)) (lf 4228243495) (lf 22952001558) (lf 9445818464107209818288)) (node (node (lf 1253401) (lf 119858847760436) (lf 1253401) (lf 1253401)) (lf 1396146674166186006) (lf 778271) (lf 2089087)) (node (lf 4228112411) (lf 103916399665309) (lf 1621361843598295080) (lf 3227941)) (node (lf 26940786647049) (lf 1044949476249731208) (lf 130307900350669) (lf 3457387))) (node (node (node (lf 139273) (lf 12080021521) (lf 139273) (lf 139273)) (lf 62125695672361) (lf 1558312547588464666) (lf 25233924200)) (node (node (lf 6789122479188201341064) (lf 14228717652) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101716973658265) (lf 193520355475488) (lf 1153061708850118846)) (node (lf 2214846489) (lf 69823216705583) (lf 128108474212521) (lf 3506485)) (node (lf 128104984289445) (lf 14832738507) (lf 9298240007367613317292) (lf 3424627)))) (node (node (node (node (lf 1122437) (lf 3506557) (lf 1122437) (lf 1122437)) (lf 837765199746654370) (lf 132505178595533) (lf 140203773485263)) (node (node (lf 46732801155093) (lf 17046683665) (lf 46732801155093) (lf 46732801155093)) (lf 837768498751226002) (lf 68725718605909) (lf 8523849851)) (node (node (lf 837756402579759250) (lf 139652607492186) (lf 837756402579759250) (lf 837756402579759250)) (lf 103916399648923) (lf 130307766132933) (lf 3514795)) (node (lf 55528894308389) (lf 17248542881) (lf 1071986469458690250) (lf 3490133))) (node (node (node (lf 368669) (lf 1638533) (lf 368669) (lf 368669)) (lf 12685025453) (lf 119311307530437) (lf 141303419363565)) (node (node (lf 7822230218758660702340) (lf 13423149096) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 101716973625493) (lf 139103053717709) (lf 14020088513050138345532)) (node (lf 10805813397) (lf 68723570860061) (lf 135255904026850) (lf 3195157)) (node (lf 8412526040113556504708) (lf 125908377215173) (lf 62129722662957) (lf 3473761))) (node (node (node (lf 148437157003280) (lf 14228185172) (lf 148437157003280) (lf 148437157003280)) (lf 11879702695) (lf 136903761928345) (lf 24831279154)) (node (node (lf 10330428900450345598996) (lf 136351522422836) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 3825639449) (lf 69825364451359) (lf 1720444884832075838)) (node (lf 10805829787) (lf 12685058221) (lf 15638241449) (lf 3408169)) (node (lf 89464347826474012186542088) (lf 120410416455883) (lf 139104396091621) (lf 3211631))) (node (node (node (lf 1187977) (lf 1638417) (lf 1187977) (lf 1187977)) (lf 11879702701) (lf 121510733439179) (lf 206716307046456)) (node (node (lf 7969822190145161576584) (lf 16107765872) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 16711622825) (lf 1876195) (lf 141304359002361)) (node (lf 10805829785) (lf 12819325103) (lf 136904835670185) (lf 3424567)) (node (lf 8560081976655523119240) (lf 15906513101) (lf 69826572574767) (lf 3252619)))) (node (node (node (node (lf 1122439) (lf 3408255) (lf 1122439) (lf 1122439)) (lf 1053944579064422562) (lf 1080978823360118928) (lf 9372026984762365821102)) (node (node (lf 86321931657363) (lf 102264782405656) (lf 86321931657363) (lf 86321931657363)) (lf 29140480991253) (lf 8389369941) (lf 8523833451)) (node (node (lf 2214830107) (lf 138553766936676) (lf 2214830107) (lf 2214830107)) (lf 105015911211163) (lf 1062977070778040516) (lf 3178765)) (node (lf 99517145063587) (lf 17248526513) (lf 1071985919098699946) (lf 3424599))) (node (node (node (lf 1417361) (lf 15704563818) (lf 1417361) (lf 1417361)) (lf 15906349229) (lf 121510599237781) (lf 132507191877809)) (node (node (lf 2080579607) (lf 128654135607336) (lf 2080579607) (lf 2080579607)) (lf 828761849185206420) (lf 1135028616763703452) (lf 141304224522429)) (node (lf 14832345237) (lf 11658900734477227950124) (lf 135255904026790) (lf 3490073)) (node (lf 11342766243) (lf 1026937276696404100) (lf 68726792429613) (lf 3391845))) (node (node (node (lf 1302663) (lf 16107233392) (lf 1302663) (lf 1302663)) (lf 12819226795) (lf 1117012018828214424) (lf 1859795)) (node (node (lf 119307280507029) (lf 116560715481146) (lf 119307280507029) (lf 119307280507029)) (lf 8120639513) (lf 139652943790286) (lf 141304358953183)) (node (lf 10671579287) (lf 16980091037) (lf 16712016073) (lf 3195179)) (node (lf 101716168335525) (lf 119860593524939) (lf 139104396091565) (lf 3375473))) (node (node (node (lf 10134659219) (lf 14630469649) (lf 10134659219) (lf 10134659219)) (lf 16174686381) (lf 122610245001371) (lf 136905775456473)) (node (node (lf 1270046982769180699) (lf 119860995244116) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 1531963) (lf 1859747) (lf 17249067257)) (node (lf 11476967587) (lf 17114325151) (lf 1630370142700273771) (lf 3391803)) (node (lf 1400875) (lf 8707854109071898132676) (lf 16175194347) (lf 3449251)))) (node (node (node (node (lf 145138219352073) (lf 3539327) (lf 145138219352073) (lf 145138219352073)) (lf 4094042157) (lf 14698569875) (lf 62129856913489)) (node (node (lf 117108525670547) (lf 125354526933016) (lf 117108525670547) (lf 117108525670547)) (lf 11363464596172608782372) (lf 68725718556749) (lf 8255266875)) (node (node (lf 4093911069) (lf 138554169589866) (lf 4093911069) (lf 4093911069)) (lf 855787295844155546) (lf 1062977070777794724) (lf 3293453)) (node (lf 125906229436579) (lf 855787295642878112) (lf 62129722712109) (lf 3391835))) (node (node (node (lf 1679493) (lf 17046741118) (lf 1679493) (lf 1679493)) (lf 4228259887) (lf 990910679573217428) (lf 141303419314353)) (node (node (lf 711652314142883974) (lf 139649252048936) (lf 711652314142883974) (lf 711652314142883974)) (lf 4228325399) (lf 778331) (lf 140754468700348)) (node (lf 2214846487) (lf 12685107373) (lf 62129454227497) (lf 3277083)) (node (lf 1384489) (lf 128107668906181) (lf 139104396091627) (lf 3539301))) (node (node (node (lf 1695903) (lf 10200743953) (lf 1695903) (lf 1695903)) (lf 16040583343) (lf 1558312547588472923) (lf 17114800375)) (node (node (lf 119307817394325) (lf 131953878499386) (lf 119307817394325) (lf 119307817394325)) (lf 66524279021593) (lf 6376104017) (lf 141304358756543)) (node (lf 14966579351) (lf 1564735) (lf 132506789388489) (lf 3375413)) (node (lf 128104984289447) (lf 7315529805) (lf 9298240007368016167084) (lf 3482023))) (node (node (node (lf 10403111059) (lf 15704342545) (lf 10403111059) (lf 10403111059)) (lf 434227) (lf 999920078253801626) (lf 141303956054201)) (node (node (lf 120407194837147) (lf 136353669906516) (lf 120407194837147) (lf 120407194837147)) (lf 33539064487963) (lf 1603340847951945764) (lf 17249050865)) (node (lf 12013854883) (lf 12819341497) (lf 1630370142700265514) (lf 3350935)) (node (lf 129204361732267) (lf 14966972619) (lf 17114734831) (lf 3187075))))) (node (node (node (node (node (lf 1335431) (lf 3416479) (lf 1335431) (lf 1335431)) (lf 129204361715875) (lf 7583965261) (lf 17114718443)) (node (node (lf 7748434236364146507923) (lf 16644186232) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12148170899) (lf 6241869901) (lf 1121531562716496056)) (node (node (lf 120407194820755) (lf 131956025983066) (lf 120407194820755) (lf 120407194820755)) (lf 105016045559979) (lf 128108474425541) (lf 3416479)) (node (lf 1351717) (lf 17248542905) (lf 130307900137643) (lf 3391829))) (node (node (node (lf 237585) (lf 11275378728) (lf 237585) (lf 237585)) (lf 12684992683) (lf 186923151433748) (lf 13577312605488242360368)) (node (node (lf 117110136348821) (lf 139648178307096) (lf 117110136348821) (lf 117110136348821)) (lf 101716973740181) (lf 121510733455517) (lf 1711436586065690716)) (node (node (lf 10537361557) (lf 138555109113976) (lf 10537361557) (lf 10537361557)) (lf 33539064504349) (lf 16577798311) (lf 3260687)) (node (lf 6641602578041397330052) (lf 1153024871049330848) (lf 68726792478765) (lf 3375457))) (node (node (node (lf 253969) (lf 12080701492) (lf 253969) (lf 253969)) (lf 7449468967) (lf 136903762026697) (lf 9445818464106941382832)) (node (node (lf 18143619768341) (lf 125356405981236) (lf 18143619768341) (lf 18143619768341)) (lf 1396149973103722518) (lf 8523603999) (lf 69827243532351)) (node (lf 4228112407) (lf 139100906021045) (lf 16175145189) (lf 3162407)) (node (lf 89462576903014139050622984) (lf 1044953874296242312) (lf 130307900350637) (lf 3309933))) (node (node (node (lf 270353) (lf 12080783412) (lf 270353) (lf 270353)) (lf 11215841098488869093392) (lf 122610379350227) (lf 206716307046456)) (node (node (lf 7969714099905612644488) (lf 14631370842) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136901614280873) (lf 1585318752055590944) (lf 1153061708849987774)) (node (lf 2214830105) (lf 69823216705567) (lf 136905372803273) (lf 3522869)) (node (lf 128105521225897) (lf 15906480331) (lf 1957999) (lf 3473779)))) (node (node (node (node (lf 1220741) (lf 3539325) (lf 1220741) (lf 1220741)) (lf 1053937981860438178) (lf 132505178595529) (lf 140203773485231)) (node (node (lf 46732801187861) (lf 17046839422) (lf 46732801187861) (lf 46732801187861)) (lf 1482805) (lf 68725718605901) (lf 8389615723)) (node (node (lf 981871590655615122) (lf 128658162139236) (lf 981871590655615122) (lf 981871590655615122)) (lf 103916399583387) (lf 130307766132901) (lf 3547567)) (node (lf 55528894341157) (lf 12685090993) (lf 1071986469458690218) (lf 3539285))) (node (node (node (lf 630813) (lf 14228168788) (lf 630813) (lf 630813)) (lf 15906250925) (lf 121510330785989) (lf 132507192107217)) (node (node (lf 7822230220957683957892) (lf 116559507521576) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 103915996881045) (lf 139103053717661) (lf 1711436585126035516)) (node (lf 12684894365) (lf 68723570810925) (lf 1108016365787955366) (lf 3227925)) (node (lf 8412526040113757855876) (lf 125908377247941) (lf 68727060930637) (lf 3490145))) (node (node (node (lf 1302673) (lf 14630838362) (lf 1302673) (lf 1302673)) (lf 12819243183) (lf 136354006204616) (lf 2023651)) (node (node (lf 10330428896601853558792) (lf 138550545711156) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 8120639541) (lf 8523603999) (lf 1720444884831944766)) (node (lf 10805829783) (lf 12685058205) (lf 16712081641) (lf 3424553)) (node (lf 89464347826477860678582280) (lf 129206509478091) (lf 132507057823949) (lf 3285391))) (node (node (node (lf 1319057) (lf 1638545) (lf 1319057) (lf 1319057)) (lf 11879702697) (lf 121510733439131) (lf 141303956300009)) (node (node (lf 7969822190145161560200) (lf 16644636792) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 16711622809) (lf 15772459235) (lf 141304359002353)) (node (lf 10805813401) (lf 12819325087) (lf 9150666052578913616040) (lf 3473719)) (node (lf 8560118005452542083208) (lf 14832738501) (lf 69826438324271) (lf 3375481)))) (node (node (node (node (lf 1237127) (lf 3441023) (lf 1237127) (lf 1237127)) (lf 1417261) (lf 1080978823360086160) (lf 1974385)) (node (node (lf 99516071190675) (lf 13423018008) (lf 99516071190675) (lf 99516071190675)) (lf 33538930286629) (lf 6241820701) (lf 8523833435)) (node (node (lf 1946378261) (lf 139653278580836) (lf 1946378261) (lf 1946378261)) (lf 102816351084699) (lf 1062977070778040484) (lf 3195149)) (node (lf 125905424130211) (lf 17248526497) (lf 1941613) (lf 3490135))) (node (node (node (lf 1679505) (lf 16107217008) (lf 1679505) (lf 1679505)) (lf 8707709976289488486564) (lf 119311307415701) (lf 141303419347177)) (node (node (lf 204823) (lf 131952670539816) (lf 204823) (lf 204823)) (lf 846776247694688404) (lf 1135028616763637916) (lf 139104127525053)) (node (lf 14832607389) (lf 11658900734477227950108) (lf 135255903977638) (lf 3522841)) (node (lf 11745435815) (lf 1026937276964839556) (lf 110016382146554406048989228) (lf 3424613))) (node (node (node (lf 1433735) (lf 16644104312) (lf 1433735) (lf 1433735)) (lf 16040452267) (lf 136354006106264) (lf 1859763)) (node (node (lf 119307817394327) (lf 119859250413626) (lf 119307817394327) (lf 119307817394327)) (lf 31339638497305) (lf 122610177917086) (lf 141304358953151)) (node (lf 12819095707) (lf 139100905971885) (lf 16712016041) (lf 3178801)) (node (lf 92919941079177) (lf 128656686547147) (lf 139104127590605) (lf 3408241))) (node (node (node (lf 10403094675) (lf 14630920282) (lf 10403094675) (lf 10403094675)) (lf 16174686377) (lf 120410684874907) (lf 136905775456441)) (node (node (lf 1270064574955225115) (lf 125358553464916) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 34638710399019) (lf 15772442787) (lf 17249067249)) (node (lf 12013838499) (lf 140200551866543) (lf 13355992209000642732074) (lf 3440955)) (node (lf 58827831894059) (lf 14027448523) (lf 140203907735787) (lf 3473785)))) (node (node (node (node (lf 110512261243017) (lf 1106053) (lf 110512261243017) (lf 110512261243017)) (lf 4094009381) (lf 119860996235410) (lf 13577312605488510992464)) (node (node (lf 117110136283283) (lf 128653061865496) (lf 117110136283283) (lf 117110136283283)) (lf 11363464596172608782356) (lf 68725718556701) (lf 8255135803)) (node (node (lf 4093878293) (lf 139653681234026) (lf 4093878293) (lf 4093878293)) (lf 846779546229620890) (lf 16040927459) (lf 3326221)) (node (lf 99517413531813) (lf 1153025970829459632) (lf 68726792478821) (lf 3440987))) (node (node (node (lf 1417373) (lf 1105937) (lf 1417373) (lf 1417373)) (lf 7449485359) (lf 972894631594852500) (lf 9445818464107210014928)) (node (node (lf 83573018345606) (lf 102266661453876) (lf 83573018345606) (lf 83573018345606)) (lf 4228276247) (lf 8523604059) (lf 1153060608667254972)) (node (lf 4228128799) (lf 12685107357) (lf 66527500738601) (lf 3178785)) (node (lf 22542605918217) (lf 128106595131529) (lf 132507057873101) (lf 3178857))) (node (node (node (lf 1695919) (lf 10201735192) (lf 1695919) (lf 1695919)) (lf 8781505959783715651750) (lf 12765696389844770185242) (lf 2040055)) (node (node (lf 119307280490633) (lf 136351925076026) (lf 119307280490633) (lf 119307280490633)) (lf 12416622761) (lf 6376103969) (lf 140204310257855)) (node (lf 14966841503) (lf 4228341807) (lf 132506789388457) (lf 3391797)) (node (lf 128105521160359) (lf 7315628109) (lf 8855504637150434525356) (lf 3506545))) (node (node (node (lf 12013723795) (lf 15704662122) (lf 12013723795) (lf 12013723795)) (lf 3959857203) (lf 990912328639266970) (lf 136904835801273)) (node (node (lf 102814874558611) (lf 138552693194836) (lf 102814874558611) (lf 102814874558611)) (lf 94902964506261946789871642) (lf 1603340847951945764) (lf 17249018097)) (node (lf 15235080355) (lf 12819341489) (lf 131407546245323) (lf 3547567)) (node (lf 102815948431523) (lf 16040714443) (lf 16175194319) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p2474300 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x63443388050fc61e1c0c38b3696832ca459fc42901120ad256bc07300e2165c2cc8ad6966f2cdc59ec8731677111c4374b39963a220a59bc87f08522ca404482b706462cac4358347166b222c599c68f0b3e1aa2598c54f16392cbe1a38b2d90d62cae34e82810c992ca613d82830c9a1a744354b278dda1ae2584c18700e201b458488870aae07cc17382f110ce217c3c3886f088e2b9c4394b098f6a061c43f807100da2c240f681b103e60b2433487ef0e221da458a82eb164b02dc42f4b2380e601c42cb859f0c921bf44454b1585920b1413e8b149643166458fc53b09f52c2629c8553161125564aa804c963b01cc0388037006a17f458885e30c852c6e05b82c4963309f41614b1785ce07ca58ac2df10cd2c4e26186ca962301cc03886ef13a12c3e18c886a961b12142114b0b87ae11fa584c883160f166427d4b058cd62c0e3f787e18e221f843264b018e2a00c257fcae710bd2bf6167866895f715444374af98fe219a257bca130cd12bd6347807100de0e8c1ce86f70592220c334859b127724ec3f94af386e20e8a578c44d15df217c576c08d084d2bae16d86688f8319a43f787110f8226b2574c59f09f52b9e046842895cb0d7418c4ae38cd22b863f887070f0e10a256fc59f0d4d2b762118adb8f0e1c1c56cc7f10cc92b4e56987f895af19244414ad58a76220a569c9fb084d2b46046829e959f1a3c2cd8acd8d4e2b2e4048ac98e121e242114ac7878a21ba562c9f508452b0e02685f10e521e943e84ac187c60eda55fc41908f5285e37e8abd1402174c50b4abd8d7a1aec2578a50957701fc05e4a0186aa280255cc3ed07d2145255bc601037214ba55ac99707a92ace1f783b095630fbc1db4aaf91da22b429e88e8955b18043234aab806a00dc03985e30c912a8654e85d70bb22a82554c82d10de2a8a553c833154b13b428c4aa3953a17542e98aa192c6011454fc3550d792a7635c86bb06a6258e255896295370ffc1fb86469533180c2078646952f0d441594a958caa10fa4d9c60113652a4e2a8852e8e1f1c3c3b34a3582620fcc51a4a9184ee0e7a547c98f0cc92a3640b8a8b94521992544c1b10a6d2a1e25e84e4950b0d8c5254a8393da1fc2540c231008929fe35e86bb056604d44a24a7d85d21a1253dc4f30a5929e63538a7793d2200a53ac7111022292a539c7f50f2929c64098790941313bc32d47fb85be2822387c66d0e1e1fea537c28306760ac2536c2df04ee0e72395c4ed0a5d1c1602687050e5529ae52c86ca94d312f422f4a678cae163a532c10b0901298e3c388070f512986085832094bf173c0224a5d86a21af252dc5bb0c851d3e3fa874e94b327a43d94a57949e1aaa52ac3ad0a29294e2e9864894a3174c51a4a4f92721d82526c9390f11292e26186ce949328dc3a64a478c221b8a522c6cb148727a43d34a4184b2018251fc78d0d561c34406496792ce204251ec54f0d0128ee17186849473201c3af4a37900e1ed251ac5d5008928ce0698a318ff228be3d88734945b159c3404a2b875210ea514c7090fe51ce63fe87388e771ffc39d4a278cd227ac3674a25868e0c6a511c2af0a351d463858750944319343ae88130fc1287e2ec8044943b155c50dc2ed0d0528662fe86e4942f12b435c4a158d56284e3f88a11900e2012507c2e30d0528364a7875c94170dc44a049e393c61d42504c277074d281e2f3852e940b1c3c3b34a0385da09dc0f84a0186a601124ffc9eb0cd127f63f888070ebe0a824fdc70d0f1927e637d868493ef10a44fac7b90fba1e2a4f9c2a113e31e344f7c7b10ec927b640387868ec725f43b149eb8fde27a6409881093cf1fcc3fa87d893cb122435549e38fba1fda4f0c7ed0e95277e37886b893bb0eb41e549db8b861aea4ecc4470d01275e3ca87f5102d275617186ff0d05274e276854b0a6527462fe8646931b26343af49cf86a20e9a4e6c6f113970d4435d49c984fe0ca414e49c787de01124e2c137096e0f941f9859293870ebc21b82b7069e27061a68044932f0f944cb49bf818e0b0a4dec5190a2e0fc42e880449377146428b83f1076126e61058594936f16642bb49b5836a155c29949b38bfe01824d8c5f50b2926be32f865a935b167c2ba49ab8aea200c4d4c8130f81269e32e86f30dc5269627a800a9347082c00549a187ce08a4022499f8cc21baa4cec6610dc9266e102832093330f9c23f499787ce1ae24cac659061a11ea4c9c4f50cb52646278865a931f1ed44c6c8070fe1262e04484269313120c211498781120a824c2c31b02be11ea4c1c10b08f526061b7831a92ff2524335497d8e161ee24bdc0b7058525e64b3879092ef198437149758fe225ce3838787084525c6279858c92df160436c86ba92db134c268806092d71984279865a92d3181c2c649678e221e124b2c41d0015258e254804492c30d2c4a2495f85120a2c005495d8b1e165411a83e70089256e279858e92b3061c0c249578c1e183403049558e46254e01887038e061c5a4a8c7ef129f204c3b4494d8a7613f24a5c65d0dda1b8a4a4c7f1128f1c1c3da84fa928b172c2e4804492870f4c268847892830a0c19d831a927f0d8c366493d8e46013249dc6a712731c244044937836a14ca49ac53b0ccd24ce143800a9263065415a492f814a10fa496c00f00ee049c086804f0089) (q (ReplayFast.packedGroup 6 0xdc01a8b1d1106177c35d83510682219c435827f0d3a2e54443853b059e2c125cac2a30d060234177885e8e1714e43854b5580e601b401b882316a92696420882313491c1e4ba86688a0b21cc2828887172a12ec241870710be2d2616a87878cd22d243f7470780e601bc03680ed01ce0b2404484270f0e1c1c3f8866b0a722dd2282c053009e00dc019850509b61bb425c45058a0a2e843424ba386ba1b3a5d0c053009e197426d4b9f86461aaa5cec33b06f52e6e2b0886e97332d045cbc65f0d0114165ca8b910976120c029804f006e00cc26d84b90cba1bb4282870d85c6219a282c68110e60b24037806d0066208c1478b7110be039c1788089015e01e443184270cb609f43c6870d0eca0a8414f818d064621ec28286ba972b02c443984bb09062de42224b93879621ba5c8c0370066119c2594b8f888a2e3653887ee97171c443c88b8989762b825c2c427055f0abc3c34b81811202345bdc2b310cd2de63c887110f0a108a5bac3c910dd2dce019882300f602ba5b8c08d084e2d4e3c28b49816e2cf6388879108892ce65a9829e95af11a41ea47c1911e21fc34a870b15ea13e40398071098629ac44187c109fa1ecc388881115ae191c2f38b7a95af21fc34a807300e200dc01a86f90d96178c4fbc5e70c851c2e57a887f0e16222c347859f16e51ee624a86a68e172bd443f870b09fa16645a4470b8e16159c437470b8cf200d427c80370bbe1ae459e848315890a8e57a887f09f200dc01a886f088e21cc15189f70cf2159c44185df0b3213f43dc870b0f16109c24184950d72222a4fbc2a310fe2e144fb86ed1116167c5ba49f7854621bc223887315ea21fc56b89f709f90a8e27c8539170a2c7429c8b8510de0a8c25d865d089a217c57a88830a7a218c05b8b390d061b9c16482e706ba219c13e82a1141a0b0a59cc87f110616643768b7111150a8e29c8b8509f20a8c59c4b5394e21d72151c86f088e21cc29c8b81170a113442f8af510fe13e401b80350c2e177c5a9864b0d1e1a74445886b0dda1aec35c83470646120c433842713e20a8a5a9cb790e221e142138483092a222c5a986b8970b21bc223887310fe223c34a84c317022e144418b878bd21b2a5c2c86f15ea21fc3e08b850f161c2c3dc8502970b111c2148872970710740864b8190221c445bfc785085129ae2cc85e914d613f25beca5909f92d3e34a8b4e96f71a545894b798f222b8605b84448f83167c56b86f911150aae155885f1696221c155885f1652022407084f900e201b4420803510461f0429c853f16b6218c0f88173035a025c00547c190e61c26570866488ab1c243c4842685572bd422a82ab11161f045b8888696ef0b9c3414b7190fe2bd43478b710d4e202438487b70a052dd643f8af511161a3c5b9c4fd0f6e1c2440486a716e3125459e4b6f82ca13a23e0c88b006e00d427c85e310fe2d64347807300e214e429d88830c86179c16a87c096b32a3c27e42ab96b21bc41554b6d8a762cc63368459931e13f2155c4f9018a0aac5ac8b31006e00d435d86bd0bbe10d422c4b698cc2196a22ccb1d0aa21162598c037006a1bb435d8b310bbd2d8659d888696b32d641558b6916c21af25b5c07300da14e45634b61806e00cc5b04b69818a0aac5ac8053009e00dc01988230d7a10d4055807b00ee0f5c26d848096cf1e145b2c71116c71e6c22e4b61886a12ca5accb590df6221a5accb590f6a1c1c3f88b5f85aa19a25acc45515ea140a22ac2ab018a21fc2cb859f0b32222c44184550df21b0421a84528d870f5c24044558556165c43f859f1116166444180c515ae1b0c21a85510a9e1152591c6ef0d750aae43f82ab0b3e222c1a882ab16b2221c191808915ea219c16d82a50ebe1c1c3f8866d10fe1664441853916450aae5ac88870646022457a82ab10ce0b6c5aec2a5166b1d7c157c70715f10aae19182af05562d6c27e87b70e12202459a4b5b80e201b429c853f03e6218a5accb4109f201cc036803716af208c437844716ab0edc1e24b538df21bb44418b4f111d2d4642f8b4b889a21ba5a4c54f11052cb613e8b1a95eb2cb44438af505da0b8c431818d10cd2bd643f818715ea1c1c59688871692218c0c6886714de21ac34e881516962d3437a888f169e1bfc4414b4f8bd22c4a5a6c07100de01440278683074a19741bd4b4b965a2d044434b4980e201b42ab81f2927324e43db4b418aaa21ba596caf50e0e1fc45964b3786ba0d8c1d1834110d52cbe29c8664965b061c038806d1612218c332853903e60b243344b098a7e199257ac87f0fc62c24431818d10ce2bd419d8b2c95eb2cbc57a885f165311244374af59612218c0c688670fc6061c43f8af516520ada57acb37110e2c24431853f16820b2433587f90e1a1cd43f787110f221da443f8089016e0b24038806f019e03340df82c706ba11141d184c309be223c3788af511152d065978b37110e2c24431853f031a219c0c38b4110be0b7433587ef0ff21c4438687690e6a2d2415882b904f6022405b82c5037e033a5a4c3231612218c0c68867100a2cd61a88b34968301bc036804f1082029415a80e5050e030a59acb3510fd2cbe43f87871612218c0c68867166e1f8c439818708a6108c594849511162d040708b2f056d2d1e2cb86c0968b25441614b43850a24ca59bcb0910c6) (ReplayFast.packedGroup 6 0x1fc43f988070fea20143d588170d561a9c2728b511496047411085a90b3e16cc12480310be21c543fe87ca9773222c346888700de01b402788410a7214ec441886f181e1a9c40487f50fe619a416482d510be11245dc4bad8546221c43d8b2f0622120c252887317f214e429d888312ee2eb444785e70bea130c43f869515a61b2a5fcc2a3110e2cbc252887317eb120c56e4bf384fe0a724fac42313ea14025dcc0ed01de01d40614b8190121ab25bac27d12f52b7e3478ade96a31a34589467d8d1a1a9a151cb2f0546129433e8b41104600dc1db886f00e601b41e24b43904621045a142a396820a8c2798b2f0cbe00cc4118841006e222c25c84190cb609ec4af886b0d2621bc223868716a2223c5428363182919f61518b4109e62cbc32f8051006a208c420848316ea222c25285c310e6145c21187851026204433e85e70c0e223c26186cb0d3214cc435817312be2fca33ec4f30a5e19f46004b75806600dc35184b913ba21ba52dc07300e217d452d4b518546197c1888b3b8c0e1bd437149dd888e27723c4c7f50f111c2e30386e285472d041518b748cfb05cc4b242a3965e0c4438586550cae307c276887b05562cec252887305462d4459784a510e601bc03686b50cfa03945c0885e96d71a9c49c84fc8e171c2c59dc033006e2cec25c4b1d8fea1eda385cb2f104600dc252870b17722fe458e887b0f820edc5b54bb98e16197c028805317721bb430a852c9773197c385868305922fd41748bb897e7259432d4bb990be02dc59784a510e60144019882300a6120c211852d17721e1430a841d10263044055876917e52fd624183110cbe2cbc25288730e161a0c164805100a6219c5a5885f0a5a1854373835d17e92d4615189cf10ce02345a8470b8a921c2c43d4c1f80a600dc4d284f3183d1cce3fa8732984f1bd43424bd986ba2f62612c09f0565308e3bf8772984313bc28a4c018cb6163c0c08c00983f01f43614c1d86ba0e8a60dc6950d9930461ae831101b31bc437340bd86ba01c4037836310d60d041ce80d901792ffe041810c9773208c4208b430cb52aee175839c817b013c42080bd15762e6603e831a965f00cc01b84b317fe21ec597887700e601bc0368b99110e3044441853b097a19945f6886f0fde217c4098791088a02c45dc4c1195f630424bbc6ef0bfa25da60bc697182d2dd60398b74983301cc03683c8982f1994609c9eb0d952e666098b2f173128f632f8a3c982b205c3fa876d16492cde038806f166d304e37d8033006e12da608c073165e2dd60368b74981f01cc03885970b3e190c2fa887e981b28a43364c0b836a14ba604c5490a5d27762b089dc980f2f9c40a4c0593d6199a282c7ef102614124eec07300da2772601c7dd0fb530064af820c97ff2cbc039806d16ea2ff62a5886e97f70a1c32d4bf98b9a01cc03886f90ab619224f7c4ed0346153428c478d8f1a27bc14f4bf7972a0b0a4e7c07100de0b8c4e7441f8012107a5fac0b7011a09f421382c3129e1e125f9c035006e0b1c16181b104f609f4140886710d60d1c35d82b70bbe143c285853297e3153428a4bef8e4a013249dc93b0cc92d862a38514965f21dc0198037096612dc5948b2f16c12f962e68b2293a301cc038853913a12cbe5f2888f10be01c40378b2f11062fb457588670de20b541a8866d074e150416f8862965f2f94447885f165e2fb63f788130f222fae25e8ae0965f17f45974be58866120c5f24b2f965e2eb25f2c66310be115c5f587f50f56205c5f24beb80e601b43f98b2f07892f9634b84bf17ca2fa63f88be7900e1e7422e4be589c6292c1ae86cb00e201bc575886706a20b541d1866d0dfa18744414a43948613923d7c7b10f5d2f8e347859b0d4d2f8608586c297bf166427e4bdd9082208c4af4bdb94261aba5ecc0b105852f5e276887a97ab16a427d4711816e0332188c3110e22221c5e9c07300da2d04437844707912e2e0c384fc964b0b241778b2505851c46388885f16be2e2c3f747118e220c44037806d014a0b8459480ee8e23219c57e87ef0e221e444378311097601cc037806d088a2b84058885f08922ee65dc80e697a31a4c19486aa979f15ac4314bcd90fe17dc3224bcb96ca200a5e4c053009e136a5e3c9350b5224ea3eac81110261f525e2c28306352f0e05280ee978329dc3554bbf94ee1b2a5c9c07300da14e45c94bbd89ca1aac5ddca110f512ee621c83c2976f03c422f4bb58c42179c3724bb3813e0ada5d8c18d0a012ebe0d181f2975b01cc03886470d62190a5c3c695170d2eae2f386ca9753165c27d4ba7811a0a825c8c81716c71fd43b64ad3903624ce4fd84228e1b0234569866a8a0b1a5c5b1431180a6013c26d8037006612e4330804f00a6135c23488730a0a12ec420882317220c443868933110e219c1678af189061c1a386c873110e120c1428867059e1c1a188c873090601bc036804f108200cc411870d0622002414280af10ce030c072885f15e21142188c6ed0d062e6c43d870b0c0e195c02880350dca1654188820c8e1b2d2c439885f08a21c34578cb5315e12e563cb87b10ee12e465c8804f00a6135c235850509762e525d2c0e101b2021a5cac6f10cb625ac27689a510fe21ec155808701622e5428f86e506e221ac2228b2b17431e4c40387e2972b21ec43f86f110e6))) (q (q (ReplayFast.packedGroup 6 0x321e1078318803b09dc47d81d3003a165c2cd851709de23e24b6c56518951f56398827711f609bc1308b990ab21f5447e8665190e226405b896d1911321e5cc87310ab21f5413b88fb072a0e6c1378261109a20bc00f80e5190e06d463cc95f18f2002a64cc5e70a59321e47e86650fe61fd440b896d1202130c5c388f909e614ca3eac27711f60e6c13086f50df6240447f85a91906226400e876f0bce17a4643852e8edf2d44270c7d50c41007605b868d04ee23ec13081bd10e206c40e98a6f118609f416682c50ed61dbc00e88070fba20143ed86a709c218a2641c01f089a03b24b6c7f70fba1f6c3f88807100a213443986f111fe16a431085e70dd625b447a8c6f8d221d9e24486a68e6321cc4178c830aca31c4461827d194a0c8c1a0833f072e0cf447f8045075631bc13e85650dea1a1c480844d0d1a226405b82cd141a1cc40d881d7058a14743b5859719311cc613e81eb030e0a743b3877f103a1cc2506c27d03e607c40c381b1053a28341624ca5990631c4461827d0aca21c4439882f073a058c00d88fd059e19943f887f30fde1fe440387f510261ec43af87ab0ed21cd463381f303e2061c0d081b1053a0a84162811f016e2264049816f0e5e01143f683d90e3200c419788ff0de2175c48086c109861dce24184e4803709f42b281bd10e21bd437f86fb0d0e240447d88ff089a226405b82cd003a0b140d881f10036034439a87b110361cc65a887138bce14d200ec0b70d1a1da43b988130efe1cc440e80d116a2311c00e85ed0e25320e2ac8c8306460cec1a08397118623fc13e8ca118df23f461486650fe21fbc40388130ebe1da414e8c6f030e06c40f982c5003e328e05b8898994309f447b86f50dfe324448088fb11321a342d480b7059a1aa440487f50ec21db414e82c5030e06c40f54c8391ee15641ce8163190623f433287f90f621cd463381f3030e327e3328c9d8fe21ed640387b50a01326e426887302da01842618b8711f213cc64bc6090a5932362d484fc990715644268873105e32446414c8b93ae2b82641c95f18f5319e00d801f113202dc16a80d0973321346418c670ca632341ca8b99191532363278c71118609f42b2884d10e620bc64b88ff192a0c8c19f833d008a0eac55c85150a32165c2e2818711f21a3c35488090fea1d8414e82cf059a23f444c8671003e0f2a633cc8318e2230c13e8565016221344178c8d072a2e6405f801f192223f416786670fde204c3b482c50362319c0f74c8d990631c4461827d0aca02c44268c8d11fa0b3c33387f10fde201c409875f0ed20b140d881f118de007c1ce814f018132364268c9711fe1bd437f8687120223ec226868d098602fc060828b0102053c504839d11f20c8c2cd8b8714ee1aa2641c84d191a0e545cc80c302aa320c649c6530635320e646826f04e60e544268b99017e15640588c91190632266448900990721345cc80c302ba0554375831b063a181c6414c8d8ab232344808c9b0cbe324a64dc9010162322264cc807100a1aa264bc341192b0e745cc814f0185324e47b80b1109a20bc37f86fb11f623fc34685a91922226405f80c1001201f40a78941073a230c191833d04fa0b3435481ad101207ac3fa81b10eda0b12648c44d0d0d323e1128318991b23dc2ac80b1109a1bd437b86f111fa23ec47f85a90cca1fc43f7880710261ed43b484fd030e07ac0f981b1003e226405f82d500fa0b144a0827d1185322e06181550635322647e84c3171e1992642c5e70bd23212643c4f311f1321653d88f899070a241074c8190e620bc1918341067e0cf414e88ff008a061c34683ab0d52165c28e4c7f98d60c6a60bc4bf182d31f6105831898f70c6c635839c98f301dc18d4c77864631d60c3829c98df0c8c1ca8c6e98e7166c47c4c71834629ba637c29d030e07aa5ccc28b173131b60d881e898d70534092817098d3120c5f14c67832e002a632c5630d05318e37286e7080205740304c618986111262fc873105e0e941ce86fd06460cfc19e88ff0d5201142cb84110c85317607f831a98b718843548a110fad31661d5851498af0c8418c812912b930a616482cf11860cec1ce4713809a30a43894a5f8b2e18a22eec5d114bd176e2ed80430bb9315634789b692af2134439882f0d521abc34886930d1e120c47a88d511f23154084895698ab11ec32c841d13460c825bec5990a762df45c34c5385020d8c1814c51808200fc2ef4c4f8832129435e8abf189b11e411a8129132e0112625c4ed0a65312640487ab09361aac08e84e4988f0dac622c4cf0d9d310e32586691883263414e4c3f895e12b40224c3d8cba1bcc3404c3b856a0ac409980aa937726ec61cc0130a3130de1f684128fc71f8c3264c35832e145a520c019148130ce30283770dc930c60078013087d30be2ad851c985b215c0304c2b92da2e861eb847c96572cac5d08ae098531ff43904c1f9212305622388e69803003c0998a509773003c00984408e2b2ee438a888f175a222c151887b0622120c60088830b52220c330888b110e19943f88807100a2f8c353887f0d26181c4358c1186e21baa600c715111e19841888bf98bfa1bdc3714bb98e2a223c43d82a3110e1f2e03980710a7214ec44185fd0dee191a38acbad11161a34151888710f6018c01980370906130c25c8bb90cca) (ReplayFast.packedGroup 6 0x197c00e8539037a23942a284f91941333e2f38cc5120217a447c8ccd89e6331430b801d109a21cc4178ccd11fa1c0429d88f70b861b043af858d07ca080c022895f02560c6a666c01d199714e4664c65f0a59331e0a6831a998b007429c86f511fa14ec33088f7198713b42964cc182b20c6a00ec01d11c928d635d8a350d7932fe2df85c1008932f61018318997304843554cb3879e1632652c229041d322624d8c8786621aaa640c6a90d4e0cc41978499006131fe1248247058131de23c88f48f4b05d418c471d80621e9438e4c738d52188410e826698db1a3c633c59b0d51319624488f498c719041f68646976b31c44614b8982a60e923c8ca110f251cae5c3871394ee2f8a00ec01d05920bb417588fd11321c4c39589010cd61fbc409879114cf130c5704a0d89e613d464349578d1a1aa2395c66b0fde204c3c886610e551da663f83a28e572e243734713803a0bb41758899016e322400e82c905da23f416f88c304fa199c3f788130ed20bac44c80b7058a1c4c47b86f70de223ec47f872b0cc209f433387ef10261da405b82c3058a09140d888f70aca1fdc3ee87db0fe2201c40281bd09da14bc36c860718e6255a395c1b10aca179c506872a92af21c44ab4a3189122f8a389c01d05da0bac44c8cb30e2528360d8864f0ab232b2389c01d05920bb447e82df1186199c3f788130f221da43fb87dd0fb61fc4403880504fa0bac44c81bd0ab202dc16282c3048a1c4c64488710dee1bc450688fb11fe1b642d489578c42187c4ab840706620cbc381c26700621c0c3ac471383621c4a506cb890dd51d7e53383188e6b00c438b87ff0eb2099c392c23d04760b02344c20906310076439882f0d12159463888c304fa1c9444c82cd141a09cc518864f0cbe23f433587f1100e1d7c00e8323067e0a7402281870756146200ec725113202dc3448c7111860b3413e801d0aca28341398a310cbe23f433587ef10261da416281b10ca6193c1378873105e0e8418d831902c6049439a804503de0eac0cb85150b8a083a518ca0d04ee23ec13982610d1231c4461872511320b3413e8565003a21cc4178c6511fa19ac3f887f7100e1f74402875f0fb628c40f1873502c60e8419f80450756320428e89010b2e2ed2518c72511321a2400e8c6511fa31c446182cd0cd602dc13e87f1100e1d7c2b287ef10261da416281b103de061c14e8323141a09cc1378ca4941b1a2463888c30e4a226416680b70aca0074439882f073e0e94191833f067a058c02283ab141a1cd447e8c650c9e194c28a851918d605c42e281970642016c10747358cd628c463347258d1231c4461827d0aca0074439882f003e1cd43278653193623f4167866b0fe2201c3af872504de09cc63180450756145428c85c5030e065c107829d06460c62631c33f02de0e8239ac82f003a007c3448c71118609f42b2884d10e6319447e82cf0cd61fc4403875f0e4a09bc1398c630e6a05bc0b6804500c20eac3eac40b07891cd61d08ca90646022414f4725873e31dc0f94689803a23dc34487d5113202dc65e88fd05aa19ac3f888070ebe1fbc40987690ff21ec439a8c6d04ee23ec65c82610f221fdc3ee87db037a21c43108661120217b422284cf0d92013416387250e971fb43a581b298db0e7c1d283230676058c4618c6704fa0a7463682c4997b197c34447d591ee007464d88fd0faa09dc47d8cb9197725243324cb98b2e16a447f8cb786821aea3eac01d193623f400f839f06460cec461827d0fa9326e2b68c91889a1a2a344c8f7003a1a2444c80b71936098413b88fb196e23f416a866b0fee1f743ed8c91191132de00e8c78996b1fd43ca844499371a2444c80b7003a0e7c1d283230676058c461827d059a31e447e866b0fe21fbc3fc880710261ec43af87690e6a0a741628c6718db061c6364c798ada1a0a344c8f7003a20bc63c826104ee09bc47d868911fa318c33287f70fe61f743fa87db102e156464889010986326c5c383a1195223e419d833f09e602bc145807b0cb5324637285e70c0e1884641c59911f1318e00e8689109a21cc0588c6319111a262b6844d0d1131e600f801d073e0c8c19d88c304fa2e6447e87d5859e19943f888070ebe0a740c387d4973315b464847d58ab207ca00ec01d19060e6c3ea8b9918f232a444c8cb3816e19846444cb18e7e32be3fe8721009932b62f38530995705d40d64ca9803e039263cc01d0ca6320c1ca831b109a20bc03b8127015e29bc0ca8c78994f01142e28c5899071f546418899016e3224330801c99071f5447e86650fe61fd440b87ab0fe2201c402801d0ca621cc417801f0cc22404261855903e607c40b9852b036e320c47d86fd11fe1a3462f8163072e05bc2748319080a089410786430b7e0112641c90110e620bc30b8b870e0223e41a0839d02c605bc272894509061b023eac65f00391cc663888c304fa21cc398889918f60b346404731909a20bc00f80eb190607cc1cb819718f100765cc87310faa23dc1378273072a007447e86650fde204c3b487f1100e1d7c63888c3059e09f41cd8ca7113202dc65282c48e531e94394804c994b06c465285650a65329e461827d0aca2134417801f01ca0224150818703de31e44b6c17d02f60c6200ec56507361bd437d8c83120223fc44c801d12d9329632b84ef09e2)) (q (ReplayFast.packedGroup 6 0x23f4167834111fe02b462f401b803a0cec46188fd059e0d0447f8323003617f43038cd511f500764178873109a007429c801b0a8628343b48c9511fa09dc47d853b11ee13b40f081db04e609bc62586530e6203ec18d85d70d7a2a8409584b28ed3150c64a8a0d05d62264164801b18521da447d4ccf8d1a23fa614c5fd19a624023b4c54310e6007429c8c9511fa006c426882f0a761da447b4a0d90e6213400d854307420e7c1378a0d1202007464a88fd04ee23ec29d88f7073202b46148c5f11fd30a6439882f0d761af455085d7026212ca506c6110cc201840a986e68a87006c056854306820e5c1ca88ff199e23f46148cd70dee283266cc1d70789335e47d88fd11fe0c8c380860719ab23e4347859b18572bdc3544a0d98be24022a1c01b015a007466788fd1856185c37b86fd0bea240447f88f90d1a283416486690fe61fd440b86cd06d2150a506c8fd10e6213400d89b304ee02b41ce816d11320b5462f40fb89da1cc450685c70b02171430480fb0639334e47e80b70cd2130c5c74a0d89da1cc45068aa499a3074c2994c2b999e23f400e88fb0a7623dc1cc84ed0a722134439882f0cd21fcc3fa88171856240438087310b862d3c47c4c2b999e23f400e853b11ee0e6433487f1100e2014276801b0a722134439882f0de2184430386d90c2623fc47c806117c6120c24488f502121cc461583e708f9333e37a86fb11fe2404056801d0a720bb45a888170fea1e54261865f199b1a1c2268ccb95c22262662c01f01dd329e0d885328ed30e7c17587690cae0e7c17583a318d61da418e828904ae1cc42c08ca4994306840f947318a2a145c39883ab03420112408c5810a2d006e00d80ad10220cec1a088c311fe26744808c9511fa0b3c62fc8fd12bf27fc5a848118036007429c884d10e620bc62f827704de09cc47d895f0632325447e853b11ee13b4408820f036a14c207dc06101f6011264ac65f1439317e00d884d10e620bc1cf82eb12be1da2506c3ab0bc1006e50688fd003609dc47d801d0a7623dc1cc8539198a23f448088fb0e02130c667866911f231763f789e9170d2836417884d003a14e44af801b072a09cc137865f141a14b25dac58708fd1cc628b819712be3174005401b803623921ccc2c9059e2ed200dc01b11fa007429c873112020e641a08391072e23fc614868d18be1c023b0c7f50ec1317e62f88fc984313b466843998e62240400d88fd18421bf447f80ad003a14e44268873105e0e6417582df1132230c5758c818fe61fd4390c81716a10e664af831906360e743908399024a06dc0da8643197e3292610cc2105921cc400d88fd11f624040568ccd11f219a463dc69516271fcc3fa88171625308600d88fd003a23ec29d8c2111ed31d60d08516984320bc426801d0a72257c18c8873199a31ec390801f036e06d40f981a1041d2e663f887c3900e1f0a398c6f7198a23ea00dc8e50df623fc176801d0a722134439882f0036197c4af8b9918f60c8c19d8ca11185006e37a89010dfe23ec37d88ff0d1a02b400e853910e620bc5a88817102a1fd44038761100a006c191833f067a1aa402285970b360eac61088f880370bb463888c3003a14e437a8901109a0e7464a81630036194c3388730815b007429c884d10e620bc2f380ad18ea09dc13988fb190223f429d899d11ca23dc48084ed0bd223e4408833f194d2046276895f04e60c6c40885310b8a076c0228cc7824a0e82640c5e7003a14e464989010bd223e432f8a7a98eb239400e80ad0bce14e4640833f10e620bc19e804518c623ec30c833b11860d0447f827d064632b447e82cf0a7623dc1d5899d12021a342f486a911f220242e287f50a3a1d8463a4cad85da197c63c4c938cba1b92640c82f109a02b41cf82eb12be21cc3b44545836232b2056c01d0a72151447d82770dee1bfc37e890111fa23fc34680ad07220e5c61488e511fa179c62fcaf718bd268e3fa87bf8fe619a2391c68d1912013439187ff0e2e32042d385a5006102b6472854511f61bf447f86ff11fa1bdc48082770bce007429c884d10e602b447c85ef0a860e64321872112da06dc65283190cae324a390c1f1003e31ec32b86530a5d0e6613b840f0731150e34681bd10e20b2416f88c30cd21fc43f988070fea201440b8c47009a1c8c39087ff0ffa1c5c3df8c810b3e150a1ccc39d0732195c18d8c7b029a007c03081b703e10e661cc81b70a610e6629680610ca6331a056c54511f61bdc48086fd11fe1a3437f88fd04ee179c00e8539109a21cc41789a30b2e32fc66582c905d60b7c1cc86690fe2201c40286a70906122447a8103063604e414580ac999713cc1ce816f18f6324e329852c934713cc321875f0822103c1018209008a018429680fb192515162f3801d0a722134439882f0a8a09cc1ca8cc5120217a447c84f3199623f429d88f710221714022852d0ca60c6c18c80ff134520462798810999f13cc2e188118a2e074c2984545803a18642f3853910e620bc667832306760d0419f8397067a230c47f804504fa331448085e90d1a23e435488090fea1d842a2853b18520a7447288f7030e17141d5851c8a8b333c1a088ff003a186419d88c30646179c66289010d1a1aa44018813102217b41c88871188e013439087fd0f7e1512668c5c50b1a0f8c28a454591fa) (ReplayFast.packedGroup 6 0x445604025801a0092010c00d0041008e006802280c3207c0304007800e0182002c00500c1002e42a800a90272134005480790b2002a400c85700151ffe42d800a8ffb214c00547f59096002a3f6c84700151fae421800a8fd3214400547e7908a002a3f1c84900151f3e427800a8f632104005477d907e002a02bc0570015015602a800a803300640054015802a002a02cc0590015005e00b800a80631df401847438efa1d0a026c7cf00991c6e3e7871a8e8b1fb43a2472f8fda1cba3aac7ff0ea91cb63ff872c8e8f1ff43a347278fea1c9a3cec8070fc51e6e403879c8eeb201c3ba477f90261e6a3bcc77f0ef11cde3bf87368f431ec43d047978f621e5a350c8010d4119363f5864c8fcb1fa432647278fca193238fc7e70c990136393804c80631c7c01847198e3200c238dc71b006126e627b89b898d71a7422e4a6b8d2a29aa4e1c01313852aa637e8aa8946b01bc51a470d85b61c325f0c41d17c12a8e37e8aa2955701c45554c5f8d322a1261bc2f1193530a63308a189437158c50d4a25850628924e8c6ef13a12ade27a8ab684d301a413449b189e626c2135c06904d505a60338168927f1a6449f426780d2099a4dac4f5136910260358408968b1a3436649ad8d1e26b2560c22519552ace37d8cb695630b8c5374a7f85be31c24e7c6fb139d296e0398c36944f151c52d4a1d80262aca4d9c0131561105e0398416876b004c1da4025802a0092209c0730825105603984148153003c05440ab801e02aa057c00f015d09e60388278804300540104023802a008a0b8c06f02e1030600b80c0817f005c05f41bb803206ea061c01701850ec600983b0835f00440d743b780260eda1d9c013076506b600881ac835300440d441ab802206aa0d3c011034d25960378c6a8fe70f8c1eb439980262b0214bc195033e083a0efc4bd15c22394226889881f713bc2e285168037006c1b8890106ba21cc41781df11fa0e643f982c9070e03ec47f8aa311ea1a5c25f8a2681f71fcc00d8387073209dc07d865106e22404426887306da0dbc030835d1366154c14b47f3873209dc439882f0fe623fc3b6c6fd0ed91fce1cc827701f6194400d837112022134439836d06de01841ae89b30aa61fcc14bc64115361edc2cb82968fe703ec00d837112021a340ef88fd0ca621341ae882f0706292c40b87f50fe619a416782d51186226453782b3012e065400547bf803e03b21ccc1df11fa006c1ae839905920bac16f8899118609f405b8b450cd10e6650e88fb03be23f407d864f00360dc4480884d10e60db41b78061105e0e6447f8a7f11860b3c1ae884d10e620bc2618964873323ec00d837112021a340ef88fd01f61944426887306da0dbc030835d149630a440b88f70fea0e643df4c298a7616a43328a290d1a202440b86a70d9e1b3424184bb099217a447a88f916fb0f4c23c4a1d83be23f400d838711f603ec327837112022134439836d06de01841ae882f0e02130c50e88c3059e259633487f30fea205c5258c5f170e1a5c2f388f912ca23d250ec01b06e2240407d84c303be23f4327884d10e60db41b7806106ba20bc6388a6f11ee061c29d8b7d0cca23e43f986090fea259440b88f5141b1a5c525480587a6164a3b6c341146a0e9a14bc68d1496205440388050d4e120c2448c7683bf197c07dc01b109a21cc1b6836f00c20a5c07d82771366154c323840f11c903ee47d801b06e22404426887306da0dbc030835d01f60b2417582df1132230c13e81df141a1fd440b86cd18be333a0efc5e70bd223e42798c8503be14da07dca1d11fa23ec14b801b06e22404426887306da0dbc030835d105e03ec47f8341185229fc461827d059e317c40b87f50eda1fcc16089350cce06c447b85391895317e1ae884d10e620bc3668c1b0d2e23e447a84f30c12259253fc34118e229fc35d86bd14de31441f9819f008930a64268873105e179c2f488f909e6259447a86970f8a205c3fa87f314fe230c1678c850a72199a53fc28314fd25961e9858d0b2a26e44a2831512ca12ac23f40fb91fa006c1b8890106ba0bd461480fb11ee0e6462f4c2980360dc4480835d05ea03ec47b854d1909287614b8a1c941b1db44bd47dd8b7a1aea3edc16f074d1f161ae8a4a8f6f10041fc86468f2b19041fd86488e2f27fc525429780361c5c37e88ff0aa621cc426836f13660e1c14b88fd071a0e0c1c5852d00360dc4480868d0aa621cc426836f136620bc32b84f309ea002c472801b06e22404426887306da0dbc030835d081e190c652831f021601dc03e88f5056632a425f88c311321b3c4f58aea8e2f006c1c3829711fa0dc4480884d10e60db41b7806106ba23ec38b854d09da31c41cc88c304fa321429685330c1206c447c82c11722306a38bc71711ed03ee47285a90d1a14ec0de88710ab232143668817102a20643fa88070fba1edc3b688050fb61a9c07d83db0c3d1c5e14b88fb00360dc4480835d0e2e23923b4c3d309e618242c6473189e614da38bc8fd0a7615646428a8d0a87130c368429780360dc448083870df623fc472868d0aae0d742618a4b102e1fd43ca8ccc81f716a435386a90246188410e80310e361c5c3e787ff0ef61d641998c7309fa09f414b8724815b0f4c201401b8036239200ec7dd0f89006e2a18cad0036240400e833b1186)))) (q (q (q (ReplayFast.packedGroup 6 0x340e694827f1ac2340c45c879d0fe235ee69686689a0709fc6b0879d05ea1fc440a8d771a0503ce2768514812734a46b08093118e353448b409389aa0bd404980f29af30d9c1b289549aef0b643344d759072221c6a2891a812734a46b08093121a35344624d738a9e1a0a6b6c65f1ad935c632f84869adf2b8445340939ac2024c46883631496205c14087268127358413f8093117a22ec43188270f3a20546a288b5142e2e1c45b448b9a72292a243c44b1add024e13f84211ac21f843f287a70eba1e5c3d08d6508ba063413f848b090e0b2c5708bf30542024c192872f0e3135a641e888f1a8a247a6b2c06b00ce13a26a2cd5b095e12b469dc94503bf280435d40f381e60d746b281df11aa22ac46c88bf11ae23842428d3b1a8a237a69dc8d7129634ec34d860711b5356613e879c9a7709f446a8d6311ad077e0ef8d351a7a35a469d8d590d3e22c44848c9d831a32726accd3d097a35c269dcd590d3e1a744858d3b120935a625e89029ab334f413f84bd1162242c0c68d6883bf077c34f869d120622c4462890b120a063469d8909193b0b6429f8c9d0cd134ee303894a90ef21dc00280070f9d077e0ef8d3b122622cc6a488c69a7734ec45788c31a9223f269dcd591152233469d88c49ab335646b8c8b11a9224226b6c5550d01077e0ef88f7118e35b44814d63890a24ca0efc65d1ac623d4461827f0fca1e5c570889905de077c3424d639ac622c4462890b031a09fc6b4c7e10f661e146b484229adb121413f893392661f926b4c4830d72165c2814d659ad234a46b24d699a5235846b489011ada230a6b4cd291ad135be17786849ad335846b4890d118a35b613f8d6b9a721b3a6b4cd5911a21b3c2428ad29a9f09fc69c40f381e6353c6b3c65d0dcd353e6948d4f1acb235447188d7090a25cc6b2472d8e5a03d26b2c8d511ae34ac24288690f261ea440a844509ca1b3c365813d0492013439e811508be2b243cf4115827a045407a4d63890a2d9c2114d4f9ac234a46a788d11a97230c462848512e6352a6b0c6990d3e24326a7c27f1a52353c6ae89009ab71ae435e83551289353e6ad8d4e9abf15542284d5d9a7233826adcd291ab312146abc27f1aab1c9c6a9c79f08b935460b487418e361d026a7cd29121a35366978d4b902a33826a0c493084503ce6a080f29a930b646994d47960619a26a2c53f15b9350633086e69a7b12f44624d35897a23d2079cd291a8234ac07988df119a09fc69c8d0293e327c421340f39a8234ac6948d3d1a8234ac69480f3059234d26a1c485084d35064948d0f1202243417cc48515b903ce69580f311fa22e444289131212237c466827f1a720be269fc73f02d10be613f8485031a1b3c1b3836505f20b5c69b848509ca01343a08169022a046c22f84270f121e7a17cc6cf1a7e1eac3d487610f360be45f94d3f84fe13940b183a1064628845f940f39a5603cc69ec8d51156236446b8d3b8a7e12145f486648e5b1cec49e40f39a6a03cc45d88b3115e22a4458827f0e5a34e639388168e5b121441388630d96179c58186650a7214ec45b872d1a6f1c9c3d5472d89c6139420281630c7e0e841aa8a5081e70b6446188c7118a14fc24286650fe21fbc3fc89ed0f3629c44f487af08be1b3c07983650e5934d633487f10fde1fe44f68a7113d21ebc367836706ca34cc396c8c310ca2314242842709ca111408d80c7127a1cb40484d338cd234c63f88d2f84fe1e72696c2d3059e22a217cc2f908bd34ae34c869711ad34a626184bd1219349e14082c09a4b07f42c84d2389122422690c3f90791347e1058c569a3b101c4aa4d1b87720ef43214d1994262cca68bc0a7069e0aca68ac2d505a62242689c159021d3446244890c9a1f245c29f88bc9a1b054c0b84d0b8bba0114684c3af0a35341e12b825b030934160dc85369a07237c67089289a03082c65f858e99ff32fc2c64cfd80be0ff467dc595107e083267cc5510a5933de349868f11b533d60ae80c099e7338444a4cf18d221a3c4824cef89122412676cce719d7247c2cf891699d305640864ce789f6245a672c2ab10f5338e27d87e89937326c48c859f122130e60088c3899c30d8c3674cdf8022003c15a4cdd89ee1366142865a89ab136402e84d499b7016402a84da99af1a4c34688e299ab0ea41e14cd382ba030a667c53d0a82244a666c2850cb605e41584cad85660ae414281a8804b01b40124cab81de0efc0124c9b8b3616a44874c858002000c1464c73816e226a418cc71106231cc3534c77887e04d421d484d850e106c32d43118622128c4264c738d520ca424488c498e31a4434988d6958309e411782230b1d26d605280e890b712243e7484b80120a1c425485986521a4c2d4884f149e1aa242bc04102192156008800f0571214e00c8536907705d441d48518a82199a427c18d1391213623484a7107e0112425c09f10930ad41598231035120c641888d70d221a9a423c447108b15543434843888e21062b08686907f16341148594907708940d348318912235a005c8370015204e4178812900f20ec4034801907220023ffc83d0ffd1ff641a87fc8feb20b43fa47ed90521fb23f5c8250fd51fa641987e88fcf209c3f347e390561f8a3e7c8310f9d208e32f89b480c3208c03047b190461ec23bec8210ef900560068014903f) (ReplayFast.packedGroup 6 0xf744aa4e23918e23042248df09c4314e429f88c71c1a2302065c4e50196109a70fc3e10825387606384269c37219c00280070fd9386624a836315a6292a70bc495084537b60498ded1c2634445e8880305ea335c486877f1a521172705c6670a72382c4794c65892a319270ac4e5018e1112709cded01260d8c13f82f519ae38466948d6a9c1f27a469486ce9c1b13b452a4e0b875a2a92704cd6509ca34fe657811b1a7d37f624484bf17a229dc3674ded9bfa22f41658ded1bfa024c48088bd0832380c49489011b163812703c14b127938166b688f29c072bdc5e88483166a0ca4480870f122e09fc14f80891afa11026fec09306c637f2700c2cd112137fe00387e69bfb09fc19482f519ae130c3678817102a206c53987750f5e0c0c1808a1108b60ca417a8cd717a2322435484990436359438d873d1bcd37ee00388009bcf379c07b4df98896111c44b4df7893225526fac3ad11dd37ce1d6886c9be30eb421d4d039a061c6c39e80f69bdf2cd46d04ded864a024a6f5c13f09c9379e0a1844494eb2f4453a88029bc7023c2134ddf8e4e2022192c49515962f42049c093064a377c46844a1894a1ae435e84190941377e46788a906c6377c4638de30d32130c3678817163a379a6f4c65f0a6d379e433882917522a726f2c8c90bd2232a6f1c867105214f455188ca9bc3120c6e14ddf90ce20a45504ddd8d7a1aec2ec89629bb713b428b4dd98a7e327a192c325144224aa6ebc55511e1375627785169a9f05ec1064d498a92197c3414a218d32353a192c3250126288434c869d107a223c69d891e9553245c6878bb0944309fc6a788bd1a9224a451082d7155136d62268db4944322f413f8dd5114e0234447883d1542245c0c68a210541375645e8d49125209fc0628aa88f1b1e342134aa9917a223c41e8aa1153a245c2cb818d1552374e3f087b309f9374629d8d8e9b9f11146e6c79d0f25372e2f4891a848f019403481d0847f08fc12381c89b9319a43f889ed1b89371e49e8da30849371649e8da30845370e19186bc9b831f843d94dbf889a20b26dec555105936ee13f87e09a9f353c5424db9853e1d963b289fb15d936de48885e9121d36d62b086809b6712ac54f4aa989f214f46d98aa9154620942268a3c9b672abc4508db1889a35b26c6c6210c3e098c68e47a389ee08042c7432784fe0c9c047829e864b0c9434c869d125635a4480432581260c943d18d8d125536b60a983a29b2f001400c4d8d898622ec49382d91b2e19a26a6c5190a2a05cc6a6492d89da16ec4964c4f89de171c28d4a6b89da24b62a385168f471e8c41e888f117a240449484a505b21af4191870f1542245a3d1c7a31b6120762d584070c3d1e8e20c84a517721e8c40e82d9110e35d46268aa1154612ec4898921031a333c535481d8f46129435e86b9046a0c8c20c8bb905ea20746c684bb189e2afc23c803700a6221c496870f088221ec2e187f29b1b1e8c25286bd06461ae420c8bb91b1a1c3c6d68aa10b86173443f8b87110536b620c84a5177221ec6a28aa3121e2e1c488470f831a14fc3878bf29b1b10642528bb9110e35d45518b87124132ae51b89bf831a13fa40ec4a50d7a0c8c20c8bb9102e1d844d18bf3110e2a840c689128f47129435e86b908322ee417a8863094331341aa8a01132e0fc423f8dad08810c96049845b103a23fc495841909860c9448a8d8d11fd0c9645d82cb18be22ec47f818d04fe205c40d876116c61ebc5f982a1064e0c9425083630112222c0b189bf114a112c177843f19561a2a250c88909ca13a41ed80310f4612824dfc27f137d207617a881d111e36ac480481d903a36c645784c31b61313635e86b9189a11ea6d8c82f10e636c455088f69b6320bc439818d154623ec29e8a6b11f234ee6ad84a9095634ea6d7c9450d75207613f82f5103a36ae25286bd0d7208d420c8bb9189e36ac2e185d7008a04a4099847f08822f261fe87f2903b129435e832317922afc59b80f1149620741814dab894a1af435c823508322ee46278dab026601144cb847f1b5b01dc6744dab8832129421e8441088e36a61f883b29b4f17d42964da58bd224fa40ec779103936466c88aec9b47125c24989529b430b64681c27f1a05367e3b182a09b3b02344f9c9f315d9366e0ba851a9827304c3334d9982c60e8a6cac5190a2a353611981a69a972ae42094d03864a062414e40939ac234a40498d031a96233c6a6892a9a9735846a58d95125222f46a488d09b2b352c6948d611b2a22a44668ce1102e28a416986689b2b34a46ca4d978fde27a46704d9584fe358469c8d6119c1298e2718a630845364e3fc87af09c5363e58186649b0317a44754d4b9a52352c48685491b1e247c48084851b0136463f087849b032b24635c79f18d5352e6948d611b02352a6c7c4ef0b861ae435d851507de04dc2594d8993ae1b2a681c0931b12340a6c6c54919c2205c539865f15c21a0422588a49b1336242a4865f0d02362e22388f29b1336042a4865f0d02111c4604b978a922e5a6c0cd291ac236026c3c3630585361640a86ca9b0723ac416886f1a89360613f879d102a1b2c6bfc5e7199313b42a48cc89a07358468188cf124e352445d4d039a06234445488cd118a219c4148d45119235fc46585410bd2305a6bfc82910ce285a6bec3ad11e5)) (q (ReplayFast.packedGroup 6 0xb8c42a4685898612545b888250ca60bbc3424eab8df63a8c35e4ea9890a3a9e0b184e49d4b0ff423f4ea380060004750c35106820a3274fc0b705861dc43cb8ae08d0b36fc3424e9d8b8e17140224e9b814a0aca74cc041007e178a74bc35706b201124e3c6bb0d720d5c1ac89c695031aec35c8517026e2a0274acc230c993a4e6d584a50d7a1ae41a4834b07e20112748c12b063d3a3e18d822706413a3630f89e70ccd3a2e5e2831f04aa3292744c1a30a2d397651b87d69b83370472e4e878346171c2e282b1056a04cc0224da789e6369a742c32f0b6a1aa2741c329091a1e32740c2e114dd39fe27a87fc9cfb0b0c12282c49383345c4e04cfb8cae33ea73dc483084d39e629f86669cef001c00b470f85b21c3a73ac5f50a5d39ce0078013088539c61d78b609cdf14fc27f4e6d84ea0e8a735c7f10ccd38c62f386cb1c622052734c08d15d626364c6829e9ccf14ec4594e65831e13f2730c6990eee205c7304e638b52187a730c3010ae61b32407c48f092235e23bcc779101d397e29e8e5d831a2f7a72dcae1113d39665908a59170d287e03580690c4d0d9634c836504d317b4366423b8bae287a0e8c247031a21e20e6c1d1039a08ec13442ff8a9614b2049c2ff11a2130c0494e579ca6380c58084990b5e1a9a701c49b065a1aaa049c09305fe35c470188d09ca70cac70ec5b10d51380e34c88c106c61b3c40b878916c60a0470182c905de0b0c05b88929c2b29cc3c48e1d0889380e4238e17118535ee3c48a730f5e38542134bbb97761a9a6b8c2ff11a2130c1b186990d9e205c5148d7b1199024e17f8093119e1bec6b848458cbe21126b8c2ff119a22a416982ff119a233c6b888c31182234404988cf0dfa232c26188a90a8219a43f789e90fe227b451b869910ca1b3c3658b8706ce0d942f388c91c76231c7018dc49c7713cc2e1854b1c76163a706c43b1c170f8c1d94d7185fe23344548d71118e14fc70586649c0f23443f789e90986381a705c2ff11a2130c3f789e905fe381e70c88d09c0716b46ddc18b09f935c617f88cd1152234404986fd1196150446088cd151a130c37e88cb170e23242e183258a96383217fc09314420c9417f4d3190122a5658e89be864b22f41658324950b2eec2734325917a2a144948325122e216437f8924864b22f45428929064a28144078bd10906344424a8901083239044794325952a0c944804aa98e82111254ac32904fe0a7c04489c9030e22f4542892911e6111c2b083ad152a1462542c32905b21c3c71f891712022a145e888090ec228a44e481871c152a1616c8e3f1202344420c8e0285ff2884049892b0df60bfa3e3c9531c0d16e62a4851685ff288445e89291aee1fc451b8aa9144224ac04986fd144224ac6988e53117a24a46bb87ef0fee300c3f8877513da24044c488bd124a150425d84f91ae22a14495888f111a20f413f8dbb0d3a358448f85c309de388c1918a0107b20f4438e85930b1a11f43e381f50bce03c42dc82ff02963632729ca2101261bf449288bd125224046bb87ef0fe227b451c87f90f5e2b9c5388d71150a0b64447888d107a09fc22287410906394448f85c309de388c1918a01053a061c47983ab0a35394613f869d0fc134c6510892b01261bf46984e33875a115a698ca21125222f416c89250a82199c3f8892b1a6238cc48b8e4f831a1ed2719ca21117a24944538e3305b215043338e530fdd38ce16c85410cce1fc451c888f107a09fc71984a508320c8c500829f075e02242204e33894a223c41e86c10bae176402280a31ca2393a698ca21117a24a416c89250a82199c3f88a370fde24ac69889171c66394e6b08dba9a63288449488bd05b224942a086670fe228e4495827f012635f469883230d6a1acc14e829f030e022428d8655088134c651088bd124a24a42a082d90cce34c47294e558d3e2c0a698c69f1a61394e6be80c51256243420c84a50882388c3608e2d0bae2afc23f83fd07ad394622488f29c6712947194987830e261a727c419094a10f2420c44d1081393628b851b0ac20ec2527ca4f17a12b4616b8ad09c97293c14f4e49883234a268ec06b1a3932360c68c8c9c8f359465884e89c8b2c7427e4845889a2112423c65f108d390e1d683c69c83111c6f84e2f9c5e11e271fc4950cd2284c5e84e3d8a3620ec2c94e3b9076145a6f1c4971bc538e62a384ed0b9a145a3a0c4e509c604f40b484070e8138de1b1897a9c6b13dc32d4e3385b21c3c29f89bf06462d1a718c79b08c9330e2a38cc29c5f056423f4cb1996205a2716c12700ee02a2715c6690ff21ebc6b24e238b861b02710c9fb0851386634c8ce09bdf170c28d4ded83ea163a6b8c2d90cd226341934a8585b237ba049c2f50126335c6f688d1115238644618a851c4235c47114e219c32230c45482f5119a388c40b88151452284471088309c47231425f8ce0950b37b404982f519ae234470c88c31152388c5428d71902e2d8c6b8421b86561aa410d83009ae335c41b182811c4f0b444bd4d719ae2224a6c3c2811b0d388e6f6809305ea335c4688e19118622a44668a85102e20545148a111c4e120c71188931c530b743344e23919a106445486650a7e388a713c8cd11521a9c710c5971c421992542cded01260bd466b8a8511a13896367836506ce1aac35384e30656) (ReplayFast.packedGroup 6 0x1ff430f8ea31c4620cc3608597129e194c13d865705821b3c36881b10d32179c3f187f5050614bc2ac87ed16621f9a50cc003000212ec31c800b10aa3ac43f789e90ee620f45c387fd0fe228dc30f8c391432165c2e184fb1065286630f8ea30d751dce42a87730b2e286256bc03d15ad2c2e072882495af0ff456b4a198c3e3a8c37886ba90ab187c0018001060a200416482cf10523a8c42a477396161dcc370861f190a3a8c50c88548ee72c2c00180011d621fe43d787f7180612ec30f8c390c72002c32986e50bce18841308ea31bce1af40b187729bcf187c75183a296171bc430f4aa9884620ba30fc003000218e400583051002194c410880716163b0c3f182830fda0b3c75887f10fde1fe45088a710f5e3b446f386af0d1a0cc4197883d06e2187c37584bb15c22aa230fc0010006201c6f3868d107a0c14400863900163b0c3f182830fda0b3c75887f114223b445f187fd16161abc19783310fde253c3fb8c03187209ec2f3860f0c1a188430f80610e4a04ec68e4ec584de097a761c6931bcf2c2c0018001060a200461c8ed112752a2e54588089af30ca46154c398006000431c800b060a200432b85390a7630e2585c003000218e400586570026004458546398006000431c8d790dfa201a6bcc00300020c144008d791d6219941648ec49af33b4476a883d0d1a09ec41087f10fde1fe45148a1113d2253c3d786ab0d4e3b0c1918221106616cc6f384c71db620ac1948e031052254c6bc893d10aa1b341648c7e9db73b5441e8ed114521fbc4f487f90f5e1a343f88a110d4e1aac1108ec3106616cc6f384c7129e000c0008305100209ec41082830fda0b3c6448ed992a624f476bc36918fe1b326f3c68d0d961b3c34688210d9209246f34ed58dee18e2769c2090b1d3b4632c8ecf8006000424184951772204a766c69b0f392fde1e287f49433194c00180010dc61b9425d835d190a0b845fb87ea8c73000c0008ecd107a18e43298a1905c21fac2fe86e30dca12ec1ae8bf694333b3450c883c8f9b1f342f84ecd9d9a000c00086950d1a1a643fe88070fc616f465b4ecd8c720b24764cec71d613b0e32b801300060004008851b0b2e173435388069d63000c00083050cd2200261ccc391065379e2728c49027e255250ccc850ca6286231ccde70ca618e441e8eb1190a1b9437386050c0618c45c48060990b0dc46424eb19d86195c00980110a3620cc00180011bce1fb41828801059e3b140018001060a200413d866b0fe228e414e818d1d613b0e31c883d000600046f387ed0ca60c8c35d880706521f8c1b88c330dca1b9c1d0860302a601826e9c18d1ba518e60018001060a20046f387ed0c720b64758c8271c27384c76146399d6218e4709c56b105918e600180011bce1fb476487f11472284413d8657002600443f3863906460a740c688330a36165c2dd85cd106a201c34a86a88c73000c0008de70fda3b243f88eb10fce18e41cf83a702a21b1432986571c261f8c1b681bb00c217fc29b46399472000c000827b0cae004c00886390a3620cc0c6829d06461aec403868d0f393ac676180031d613b2e25c84789d8700340088ec29d8b000c00083051002195c00680110a7230e4419853f1d893b260018001060a2004334800300020c1416788009d8f09ec5814b318a7e06345984ebf82be056418e4ebd86ba0b0a75dc0eb029e030a6f3cebb1d7a20f46f3800300020c14400885506460a0c415800d00220d444038ebf0fe219a433282d30a723b164138ec384ee07ca760cddf0d553afe00180010d32196450887750d56314c24180f1177211ec417848d0f9d379e141882b0d32000c0008855064609ec32c882109760d444038ce1102e20545398a110eea086c35586a918a6120c08c83df17722c044178739091a379a75ec6531d7a17f43714ebd9d762154329800f001a000425d8cd31d7a2fdc41280e507021b94302860300c12fde0018001060a200413d8bf69d7b12ec0018001060a200413d800f001a054c07287eb17ef2b8405b82d517ed3aee141882b0ca60d741b18a1910793ac632986570a5a14cc30081ba9673023459c8ae0860b0c1400080031d62201c41686531d731554757c6fb0d05382600180010a7215242a785571066002c6e087e6860b00040018eb1100e0c1432c8eaf105e3824241800300020bbc3f58eb905c60a3275cc00300020a0c5b887ec9d6f15543fa4eb58c261b92759c61100c138260018001098612f441e87cf0dda3822758c3050cb200e401e86a309723abe6188ead888e20b2755c3710dea1b9a704c6530cb200f425d84c3107a1b8c37386070c22184c1eb806102ae12026dec5a900151a162b68686860b19645dc882f0002000c7558807092a195c0098011060a1bd437f883d00161a3434286a71617165c2d4851b10651a16261868d092a2024401880d0f1229cc4f487af084e2b846238b510bda3822182c653060a20a41718dbd0d050c1632c8bb9105e00040018eab100e3ab424a8653051e0a3418683050d0a20f43738b0b09760bbc5b887ea961719645dc882f0ca6003c006803d00021b9c37284bb19a610045b8882501ca05b403084d70c1e2c2a756c4950ca6003c006800300023ab43f6828d0d0a20f41b886e70dca12ec669840116e2209417780e5073e05b412880609d5b))) (q (q (ReplayFast.packedGroup 6 0x7766ac87f080770dac16181490d9d003600681dd007509061978e1c81670dac05982c283bb000c000824110b500ee0068143107a00ec34682cf04fa208433487f10fde28444f4894f0d561a9c6448c47065e165c0ee88330b663b6201dc68d059e20b4001800100162f1c41986a30076004c01e80110aca14742f084ef0a31077600980110abe1472006c2cf04fa086c0a1883d000600044038341001a1fac0ee88370dfa09dc553882f011a20d42418b84906b023435f85bd106a1a5471087e4954f000c0008cd30d7a1f3c241869715d612fc3f787f913d21ebc36784e506ba36620eec0010006201c1678aa70cce1fbc53881dd1026334c3e78d13897e2b82669c013001e32162528bf788321102415c4bf0d2e1b3c1c4c45f06ba03c418d41dd859e2a9c33387f113da2b9a030c3390e361dea006c2cf000600041758e13001600345538666801b000c00082eb1c26002c10d834101b200ec01c800f001a00443fb8c03105603940b68cd3071209bc1cd831b0632083c03089db021e0f4c419853b03ba32140f741dd84c2004c00680030002077427986090b1a165c314840517ed334e006801103e632162ac882c95231bf4548482b8fde253c10d8341059e09f406c800101620b0c1ae831b02aa030a10dc1431056086c0018001100e000c0008c850fda288441e4c6b9b7e2e0261cc3630502130c74f4b81801e003400082ef1d7603ba412cdbf104929d63ce876b12f5267e2648e9e904f12743534787929e25ea10dc143107a20ac34c83630006000410d87ed1bfa1f3c53a82418006000424a8ecf0832204a10dc143107a20ac34c836305020364410800f000600040088e69056a0adc40082c9064619a43f887ef14221dd44f4894f0d56380c10d8301188e0b0424c8b01048232ba0a1c0d90076003c001800100221e1c0a18827100e267c1b8837306ea08340308b81105230c615a837d056d2e06000800309a21f3c42d83fd10561a4c14084bb065230c43fe85910b2e1c9c5c04c31850231aa5dcc7f1146e338a585c53b0cc9267e0008003104e201c0a1878701b200e44cf8801186230e437b8eb300161fb455386670fe228445dc87e316161f3c689885b0d222e7c18d4b0b828600040018827100e1e1c4cf8801186230e436a86f700163acc3f68aa70cce1fc45088bb90fc637143f78a7109760364007800d08e6334c18d8ae1072e0e445854dc5954e199c3f88a1101b2000c0008ecf17c61ff45048833178e16a434886af0f9e0c8c26984d1063208240304c398f0e26724cfc65d0dea1b92413c99f186220e43788c39104d31ae3938c6a933f1e1c0a1800119a6000c6e2899f100137160018001190a1fb413e86f1097600e401e865d0dca0d741b9837500c2134474f8825090e3a8c25983810d79267e37881430f0e267c1ae899c933f000c0008c850fda09f437886610dca0dc41b983751056018426887cf0d3e19343ce8c230fe20b0433581b10a7214d20a1c7870cc21b8c00180011b8a1fb437a86f71002002c6188aa70cce1fc43f78a1114721dd44a78143133d379e2628dea9a0702e42224bb98006000471f8bd11026120c42d84191771050e00180010de2201c13e8821001a00441ae8371070e0e2c16082c3105606c4194869317a2380c0f48303093212243f381431a05371606c800f00220ad415b8eb306fa1ba23c3cde71b8a20a400180011c1220041ba8ec90cc21b9c25d80d9001e000c000801118620ad417087870fd53b2675988289d8714ec56e43338e361dec1994eb381b2003c00882b51d630e4415b4dc5800600046f38e09100237147588aa78a72004c008853b154d3716704805b0006000440082cf0cd61fc413e803b0c0e20d41078dc50f39395e3498e569d6317f441b4e0980b61bd47048827992a209a704c003000239a43f6827d0076004c00885fd0c0e002c41a820f1b8a382455288331b8314f46e04ea3801e003417780e49d0702347414e6981b2003c0088ad69bcf184c7594dc581b2000c000868f0d3a201c3f1837119bf0d0418c4c8581b2003c0088c4586a20ada618c0d905920b3c6184c3981b20b241658c3199be20a256bc2e30569286619d831890ab094413c461f8d320d9c622430585b639a206cc61f1d46215475887f1146e30e406c84830d82165c27d8a1881b3000c000827b060a200442a8eb10fde253c06c82c3016e209461c8ad715ba20ba56bc659186211244164aa987b6108a3b9c123023e109a31cc4bd09c5036631c861f0ca60d743b980d910791dce3b988551d91286600180010cae004c00888330a32152c3fa4773800600041b187e305061fb430f8ea306d60da442a8eb10fe227b451b8c390cb2208434b86c70d2a1f3c3fe877317721b04711882f0b2e3714419477380060004182880110aa3ac43fc87af0c3e30e44108483094a20bc2728b850e1a023c658463980060004182880110aa3ac43f789e90fe227b430f8c390c72002c32b84bb0ee620f45c387fd1432321424186b115ae16342f38c170f9e12945544c85800600043b9883d190a0d8c3f182830fda0dac1b484bb0c72002c42a8eb10fde27a45c387fd0c3e3a8c71188330d82165c32c8bb9105e1fc44f68a37187220846e2c4fd031e3712642c003000212ec31c800b060a200442a8eb10fde27a43b9883d170e) (ReplayFast.packedGroup 6 0x2c1a8805500ae016457287e306f62fa436084831dbe3b9477387fd0c2a17a449f88170f1229cc5148ec90f9e12fc3fa8eeb0cae0acc044842715c2204c05287ea9dd7000440080190a6214e42ac87e705a619b2774c135096610e421a83c29dcf000436087ff1002002c02c84f30b26163c1f285e707aa24fc4f58ec89dcb08941064ea380023a8a76fc62b0de21bec40087ff15ca1f8c1a88edb0562195c3298edf1dc71fbc770c9e918bd3b7e00080190cca39a629c85329b67000400c805700b239a25f4cedb0c561bc43ff86fb10020d445f48db3056139a630a85369b67000476d862b0de21ffc37d88011d8e0d4402b87b1156a2fa411982b31cd21fa40d1823b04f204b41ce4ae580023b6c31586f10ffe1bec4008ec700160d443d8828314de0acc57288170f1228a476f86c1156a3a2c093823b1b653b7e0008089050601543d88483026a3b24087831f044a30fc21388129d9300043d88963034a2c2c3f44ae58002022402a87b115ca1b0409a8edf06ba292c00084830f621a5c3e78963094a067c4098ec90fcd3b7e0008283144a0c64087822512c52b961418ab515ca17a43fe4edb800218ac37887ff0df62004763800b06a2015c16482df05c20e1c3f385410cda1fbc4f48c5f0fc60a0c76d83190d822ad46524edb80020a0c51280550f623b6c095810f0632258c76ec225056d3b6e0008055026a02ac25287cf021e1a5c25f8a2519c21f8a315c0011d8e0d4402b862b1db60b7c13c822f0d753b6e000862b1d8e0d4402b87b114ba1aec55a822f07e609e402285df026a068c15c4db39cd21fa2315c3510d7a00041a8862b074e120c3d88db31b5e3b1c02a8019002a1aec11d83f30bbe08cc0f482b105721f9c329808902e203740528a3b10262004764c2d3170918ae00083510f6236cc6d787fd1d923b1c00582c905c6200435d823b0c561fa43ff83710fc61a741408b03126936ce7648ec700160d446d987cf1daa0e9c17182df10021f9c2a08a5d0d7618ac55a87ff0ffa19941b8869b0fe21f8c76cc2810f393b561a88ed49d930d441cf83a305c23b2476ac1310d793b26000805502e13b1e1a886fd1d8e175435d4ec78dfa0d4435e80011d920b8c40082df0fce0b243d88aa30f9e1bf41a886bb156a29442e687fd026a1fa40d4869b0a7e0adc763866a9da304c40b84ecf8256043a764c7b10dfa0d44764827704ea1aec0008a510b9a32b409a86bc9d93000437e8351146a0e9a620c2cf04fa31043334e698016165c27c853b0bb639a44bf87fd0d2a17a43668363059e1f8c3f6828306822b92734c53b19f7205c58e84fa97d32ad432b86531cd2000431583590d7a194c32b86c5156a015c02c8cfb0002006431b862d0a5d18ae0008ab50d8a006402b805917d2195c32985370a6618ac30a4e6980021b1402b80590f62294467dc61510a52fa600086b707e6165c3d88be90476294402287e9001608cc29d82b105922ee43334be98d6e120c55a87fd0d2a12ac09a87cf056612fc1648be90cd12ad600085c30f6225141ac85bd0016172c2cb8e69000233ec2e187e90b7a002c55a88010a761ec44a28359026a0acc164866d00021ec44a287f113da3b2424184af0846204a764c0010b8616f400587b1128a0d642e585971cd13ace27986610a6d33ee0008ab510021ec44a283590b7a002c2e185cb0b2e0a0c67d8e698d7a1bc47344ea38bce214a67dc0010fc609ec2e187e90b7a002c29d87b10b96258c3e7869f1b1d2ad600087b1128a0d642e185cb00ae016475186ed0d7a258c09a8ab51d5a0a0c3038cfa9d5b0acc15b82e703513a8e00087b1128a16f400585cb0b86165c734c00106b21ffc02a80571cd2200417186fb0d7a04c409a83a105663a7e141837a9cd31fa429d86650fd214ec3f887ef146e27a47348e7398be1f8a734c359050639a416f81a9056e04d409386bd070e2892734c7e9171629ba572c00100ae1ff46528ae51835393e26184e29c7f000400c8539028313cc2fa8530819b02d42228141019938862a883c49c3b15a43454a4f949e2722709c4f30c163b4a704c6070dc937be742832f188537ae3f88dc5946e2c826dfc4c9170d36e63368e4f0fe1132e05a84cb088936661d0839d0c7a1c02669c4c9088932762aa83c498d7181c3754b818dde1b9a58fc4bd088920f623c84010b1920e630684d10dd520de09f81410d9d20962778dee8f0f16a458f4389868e0ada10dc48d0d221aaa0a1c49512e903662468426807b08241bb832080731d2c5f740138bd2306a008c5570d0d003e3c387ee801b02346dc400395da13245a9400184360004001800f100e0d0400688390df61af4241801115621fb40a1883d00722e0400987ea80730d0437d86bd0906000c000801115621fb44128013898609f406c800300020b3405b8aa71026334c3e78697088a1e4c3cc8c2305861e6c1c4400f800600040068839106e204c3518ead0072004c007803d087e39cc20c84b6906f000c00080110436003441c8ab10fda20dc3f58143107a1254553c4c316e120de0068c6b107120d637f85670d1520a672586a8801b086c006882900220364007833b056d20ce0dd852e905f06ec29b48218bce14da006c003000200343f38c9d104220ca416cc7f195d20860098011154a152c416451d8d2a15dc60d81f515c9)) (q (ReplayFast.packedGroup 6 0xc7a294c5290caa00dc56d8873087613b41d98bdf0f82221c54780370caa14a456d8873087613b41d9887b10ce014402780530a0213ec2d4859f110621fc27b87b1013e386c60c818d179d2b6e2768529092a108443380890f82221c01b83b717262b6c21348678a521f0444386570caa00dc21e8873092a2f5c42f8cb905920b6c16e886710c60acc15a833b0646061c0d1886b10f60edc3498b930d5613cc404887f163a33962cf84fc997314a432a843d10e612543e08707110d2f5e03785290caa10f4439806d01de0b2429487c1110e3cd45c686688a5313b4279852896f72d4444749a59472284419882a5188632e2294c6a30a5221ec3e088870cae21fc6728af50b3e13f44be87f7101619b459982c9064626945bd452990f61f04443807300e201b401a85390a7614fc441886309ea2f5c321852903e207b416f81ac97bf01cc036853907912f5e01a803709e613b42f14b578132115a593c5a91e7e13ea563c8870a7616a465d47c197ae1f0444184f91e8a0a8c039806d006e13cc56347c189f23d14039806d006e1f0429c8b568f833bac433861709f23d141518657006a00dc27984f510fe177c6728ead06461f045ef897d10162ccc593888a9dd73d1477584f317bf21fc57a8bde9dd713e47a282a3006e1eec4fd8f4b1dd621cc437844d15fd3d2e27c8f4509e633927a2c2a30caa01cc03680371e8a21cc21d84ed07663d262aa83c89e8b3d144374f47892a2f8a7a2c037084213b47a1c3b700e601b41e14f41821611fa5e6c07300e2165c2cf8bcc9e7f25f440586a695e701c40378af2958f153c6728eeb076e2b1a775c655088e3baa79ec3a506e20d6a79dc79315c1269601a84f509da13cc028820f0e2a21fc4d28323006e3cec44586bd0d821bf42ef4f3b8cae0c8c028804f00a61a3c194886b06320c7c085835d06e221dc447827d1e7334e45064f3792da06ea79acf31059201bc0368051009e014c24a8b850112039c0588f338186111458f808100fa12ec23d88769e6301bc036804f1e593cbe1b485ed0da12ec65d8886e9e5b03bc0768075018514d632785349763130c60c85390cca1fbc53884451e5a306429c86650fe227b451b80b10ab2218c29c887b00de01b405b885f01ce0224028804f00a610a443980a51762386a796c07300da152c1e44f2b814a10f2794c2770c811f262a687c89e4f0d544a24f25868e0a0c18c4e098cc23822791c5990ae93c864f68e169e3f082c2c94f19856a0ac40998f189e3b0a0c158834586860d140224f1b850a13c415a82b10a2e146409983f11e3308d40224e69850e39a278bc7050fa511863488489097e118278ac23d04d13c4e35386ab0b5e0cb45804f118ca60c6c1908137044e0112787c33f020604e2786c7a110353c2e12e837b00ba1852784c4f10a351cb61f9813700890516092810e8233119422e814502321cb2783c6bd0d720d2c5284f05928a0d6435e4f038882144c15b4f01836e14ba77fc65f1ae53bf6378861306e61b9277dc6f519293be637e82770c913bde14384f31deb194c778c28510a51f262a985e48b6f00c43e485b69ddf37ac49a4edf86c624fc544c2c10bce2a22752c4191d4a2afa3f5c85f000e00143f54407880e124c7274ea1826602a256ac2b500f630ea4e8c9d115a937be0c78dee9d3b13cc4e3c6070a59000600089c69d27000474949c18002270274bc0011d2d39de0008e768477000411d4e8780023a726d7c0011b5d35160008d449bbb00047434a8180022a02626c0011899365e0008ddc9a77000469d4a9d80022a726b6c0011b2d128600084a09a1700046854d5b8002356a680c0011a01347e0008d1e80af000402b4cff800233fa188c001062101560008054802f000400b40598002016200cc0010031214e0008852946b000451a476d80021db261fc001187d177600085dc98af000462b4cbf800232fa61dc00118752af60008abc94a300045284a178002285a550c001154128060008a009547000455149638002258a4d0c001134126f600089bc808b0004022495d800225724a2c0011289258600089608c7704dc095831c83bf00043298657003214cc31d8eef1ada077c32c8edf088e112c33c8da90d7a11040998ea09dd70ecc2204edf90023bbc775463b80023bbc3f48d6d03be196400a87b108760fc41d98ef114a225140058edf0ffa1af431d83c90a721bec4008ef3951e2c82778c1df0cb235b421d83f11dde0ecc21e87e90b2e005409986bd0c760f2429c8ef112fa1fdc33286fb10013bc629c84fa8c7700040ef80590c761052777c1df0bae17343fa8001002a01641d684150a960f12776c69709921b2a775ce6903be165c5dccbb90cc93ba622480a89dcf15642994edf846a19642ef8c51075210ec22084491d430aa40544d6d8002077c13d87b10d621adc25284af1b5e1f3c3fe869b1ada20047348d8e9adb077c35887f517d3111c6b641df8002077c4008be91cd23a8433287f90f5e1fbc5388059095a105425287cf0906005c00a84bd09ca1fd40b18ee91dbe2b843f54edf8892039a0efcea10f6212b400086fb03bd3a8675086c09db70eb43fa4ec987c60f52734c0010ca6195c00c8e6899b7000466d4ec7825204325f4c0010f62285a572c5410a761f9c0d187e88c57000476d862b0de21ffc37d88011d8e) (ReplayFast.packedGroup 6 0x1bc452e43c3818a21bc4168947162a01cc036845307852c960b98c3a962b13e401b83b6928f21bc2aa882d09f22d52416cbd3110e20b4230888f0cc20aac028804f00a6251c05b8b150fde253c53882c504f6196c20c8b1f10ed2c56230888f128e19a2587c27d05892a4e51b84fc905b20b443745f39e2e17ca416c1b1105a221c16a82ab08c2223c2948883105a221c49a87f1146e0aac230888f0a52220c33085370c0e2c8443f494785a20b544318efb110d20b61558461111e19842aa85328a5319842fe8a9288c313e4038806d00a2013c01a8053164a221c2308e1b105a1fc43f78a39129e251c29c853f0a52218c42f82d504fa2c3c14e8323016e0b0c162835d06c606c443581ed035a207c1448318961f251c294885f164a221c29f88630a7220b43f7894f00e201b40c38b5b03da06c405b8b14928f2c94443805300a2013c2308e1b128e218c57ac18d193d251e5928887105a1fbc4f48af5128e217c0298051009e118470d82db0c3e09fc0de894f00c60d8c49f8d2718fe00e257ac86b164a221c0298051009e118470d894710be0b6c41687f114222bd44458def0d1a32243f7894f13d2018c59485b312a60b6c0318b0e96531a3464482db00c619f424c8953161f09f4059893d18fe3cd257ac341168225244164947928e20b43f78a7113d2130c2228af514960afc5874af5964a221c261882d0fde29c422280b10d8a014c02784db00a2118470d84f900de01b4019868d0d321a5457a888b10d621fc004828904162eb41a080af059e0c6407282eb070e218c35f859716612c3e581882c95eb014402780530d1a1a6434b888b10d621dc5d68af508f6042c3d8494796522d1a416c05300a2013c2308e1b164a221c575885f0cca14a62308b25110e13e401a85390a7e218c1758f5d16b51186592888700de01b469f887308c21fc4334886f05920b5442f80a5089203ba230cd3f10e6013c02880530a52222c416848910ee10645088b25110e1b1427c82ab00e601c4037806d006a00dc230887f0bc62ccc19189470a7214fc29d886311060b7c0f88a6d0c8614ac5ce865a928f14a4445887f0b3e251a230c82d164a221c294888b0d1a1b1458788830e0214ec2d48b0b166e11843f782c90bce27a474684dd0d952c3e69f88730a52222c508868d164a221c039806d161e14e429f886310de0b7c60785f50d520c8c77b82b3176210dc1e24b0f8bea118659288871a7e21cc33287ef13d2013c02880530a52222c416848910ee1064241879b0556118458785951eb211fa587ca11164a221c294888b0d1a165c35483230cca1fbc4f48587168633841ae8363161d33863468a4a88c31a34155858f08c23da43678ce106ba2504435482d8f362844294888b0d1a19f43558adf0b5216cc2da832310fe220c6f387ef1e9e27a44a78e9f05920e1c416886b12820a0c2308318905b1a3462380631c0624fc140882d16013a7e294888b0d1a01c403787c50739379e2d48883164a221c6f386649a7f14a4445868d164a221c24a893b110634fc40b881514522844332867d1bcf14e46074d3f964a221c294888b092a01c40378d3f06760a0c6f3839d059219a43f88a110f362b7c43f8319128211860788051009e014c2308f5910ed379e34687c49a7f317c4354b9d80a2013c74f4529964a221c27c8bad0a52220c29d86650fe228dc1a88b4109f52d1e5928f44968313e45d68b46964b2c944374b3780e201bc028804f074a2e741d34b25964a21cc223807300da3d22592c063164a222c3468f65092a19f44048803101a1e244f487af0986292c5a8842709ca379c1248e151a7d2c9637d8c9510c6014c028804f139e386c59b865f164a2d047574b25831a0b24177885f04fa2e9c3ae894f16493dae24a867c9ed301440278053097612fc43b8f5908f53d767ae81ac9ecf106443b4f658b52220c2a78c0e9ec7167c59984fd0646061c1584f618b5a2c0265accb5102d3d7e10f84fc9ebb01c403681f302e607c27adc1f303e205cc0d64f59809e00cc7ac8009041604327acc051006a1ec4085820c9eaf16f435c4f558922123c4a94f538d9e3d460a384449e9f1a34039807100de1fc43f78a1113d219f43558597064619141d185e706ba2d127a6c54110c51866346878513da1e244f487f110121b2c33286190cf93d2e24f86aa9e8b2ec44434f4380de01b401980ef01da01d40574f3f8bda3cd61b48b44816b02d42678444930710744c14eeb833a0ada49dc5a90a7624ea710c48d084532e605582b6983314ec65d4bdf93fe2e1a5ebc41f13212f3e0fa857695eb10743d847c193d2253c367864b12f50aae43787c1006e13b41558f428f831f042768af5110600dc15583b700e601b4710844e95eb13cc276887b15ea21fc3e08887172714ec2cc8b588a531bf452e42ab89e621fc5e784ed10f61f04443852911162e4c5d8888f13a200dc15583b30cca15443f88dc511052f3e5c9803709da0aac60c83b2972700dc27682ab07661f04443887b0a52222c1de844910be13cc43f8af5193e0b5433487f10fde28dc4f485030b2e2e4c4e8888e97271f0444384ed10f601cc03884c30d2a396444189f70d950aae294888b09da2eb432a844110f610ec27982aa965f12945974adb80e601b41d683c48e2b108c43945298a5213b438a48678216))))) (q (q (q (ReplayFast.packedGroup 6 0x27b44f48c0f078621ec4378af31c460c942418714855f0eb42204037855e221c01b87b105a6218a3d8c037059221bc1e1887b00e201b40d1856503e50abe1e1887b10de0aac1574037878621ec43782ab006e0abe4e7856105c6222c69f878513d2197c29686830bce1bd45bd4037878621ec437854b110e21bc1e1887b006e223c5d882af075a21cc5aa845316861ec41708669033a2a0c59f42af89860f0c43d82ab0a2a35ec5948af30cda220c62e887e806f221c1e1887b10de0aac039807100de01b401a8037055e0f2c28a8b2915e617844168351165e1bc422982e1074d0abe019882d11160abc69f4033878621ec43783ad006600dc5d784b896ab221c037806d176219a422987ef05c2025c5388b5501c9370e1b18d269af70f0c43d82ab0a2a146459481a31e9a220a5fec3c317fa21ea69fc0630b2e21bc1e1887b0556145470b83ad10e52d4e5a98e16981f2d3c43f4bdd8512196a5e9c4bf0912138a5e6c6610a592ebe2418b2f0cd225d44394bad82e614ca579c3c310f6165c2e18af2973b00240544b29878621ec2cb85cd15e7018c4454ac98de20d0457949f1892a118657b867c80c7018c439849500a2013c029846113e22ca44418ac910121a9c63786af17c61a4c43b832310fe21ac5d6837106323d644a04b2980c621cc4f88495173a223c37b8b2910d61a4c5664b9d80c621cc5cdc495159619f25adcad316a12c464048d7b101927c64f88b110592014c028804f1c36018c1668b5b10bd2d560588c609623014c028804f1c360b3c4434ad1859a217a4f8c9f1110e2e6c4358b9d00a601440278e1b00c621cc24a86a30f1e1e2450288090cfa223c58886f510c62bcc5aa827d06460bbc568885e975b19f44474ba3883e196a5cdc05300a2013c5cd4b3790121e2470b49f180a601440278e1b00c621cc24a89f1166e21aa4f8c06310e612544f88af70d4d27c6230806310e61254028804f00a61a3434786910cd2223c43f88770fe22844357832306e20c6c7ac831888c311845ee886a88c3014c028804f08c2221c4f88b9b9c36018c4398495166f1a4c5658a7c93e3018c4398495078621ec038806d050621ac34986a7101228a4334866505920b4c29c8baf10c520a634983291051118613d806310e61254028804f00a611840048079051601fc143886b1c361a4c19486ad10121d844f8885f140f0234166829e93e30f0c43d82ab00de01b401a80e501ce0bc433f844d034e26ea230c3c310f62e6c0318873092a1184141886b0d261a9c40189e9166e014414281bb0ca60aac17186830dea223c503893e88c3018c439849500a2013c0298e1b1746217c04689f1166e218c5d1885f00c621cc0298051009e386c13d8ad1065211844354ba380c60bbc5b94b9d80c6385c4394b73806602bc5ce4b37878621ec2b18b370f612c4658886f505da2d5259bc3c310f601c4036819702fa07b2588c3c310f6158c038806d16212c5e05282e50569018e031886e9623068c58b4a7d86521aa2031c063078621ec2a68ada80c70f0c43d80630a722b6c4374545843e08740e4406397a6221c43183c310f60144027805305a6199c3f88a1100c6223c33085450d4e1a3c348869310fe21dc435841917ba28222a2c6a300c6223c2a286610556014459b865b144f137429b4545878621ec01a80370c0e17f42f0832510dd13760be81ba88c30a243d8406397a6221c43182d30cce1fbc4f487f718061fc450886a300e201bc03186c50d1a19f462386a90932126c191846111061c0479f893d12a6099431484dd17460e8a230c49b0932221c43182d30cce1fbc4f4868d188e1fdc3a883c310f60aac0318547144e21fc5a885ef127a254c10f821d0a8a072222cc65d0dea121a1e1c461111e116437a845908c2223c588865d0556196c1e1885f14fa2eb42438b72975b11641e1885f05de1184447845916221974155865b0786217c037806d009e039404080c29697155c3414a7d88c2223c22c865d0786217c5a58a7c96232d0c5884b9d80de01b402780c301c92c46230888f08b219741e1885f16221bb424382ef16b72d2c7a14b418ec62fca588c45908c2223c37a84590786217c230888f05de2d5257dc17503511f2e1a386c088b3118444784590de21f2a563c28903bd1f2e3e58ac711152aae224843c8f97220c3e5888a93a3082c2c747cb95f6303c4438cbb110e11843e5888e88b3221c230888f08b214e429d89d11555116644383c310be1184447807100de11644458b4116222ca4170886b074e1a4c1918a8b0d512c46230888f00a601440278e1b059e222c1e1885f16aa0bac4318b111cd52d56038806f006a00cc79e83a6962328dc5a089be88b3221c437805300a2013c5aa8e1b16b6218c588888309f22eb435c859708b12d6e1e1885f05d6014c028804f16aa386c16784f9175a2d6c044805300a2013c70d827d0cce1fc451c8dc3053d2d6e0298051009e2d5470d82cf1622220c27c8bad0786217c0378ca9016224d43f78a711e652d56230888f09f22eb44164b4785ca11240528cc488b30b3c0c6845912692c46230888f15f62c42555caab11052d06230888f0b522f344414b3780a2013c029849509123d9c4394b2986762bca592c5f70dee2c561b886e49557118444784f900e601c432385f71555251e0048b24905b) (q (ReplayFast.packedGroup 6 0xc7c18c81571d9d3e3e2a885ff09693e364858a0d12553e2e02884b49f1300cc25384a300893e1e052812f02623a6c32c843c9f0b08c40d64f8389ea20027c0c0331d2e1aec7bfc233056d37ee0198dfa985b00cc26884d318593df60198c3f0bc13dee01981a31d1214641f88f189ef3193c3288f30868b00cc1a249c18066270474d4f77846a08cc15c4f7581420b846564f738cca1fe43d787ef13d21fc450884c3092a2d443468c8909ca1c343678837049221fa7b8c49515bd3dbe0198555078a0f0422680209edb00cc4a2858e9ed300cc1a58349061201144b183d108f937fe0198dfe9ecf04ac59f4cc182be33027b2c25b03753d7600483b7008606b27acc4a308fd3d367a4841d100e1a343ff4f499e9224ac348890c9e931a3434b890a9e7b248c346892493eb00cc7828f490b861adc4a285cb025604d44fa82831e7a0c7c15b820b1e870b7c0d449f59e0a27d47a18d2b11c619840198f051e863d244a284af1e9a27d47828f431a56238c7ac805f00b6183c26b86e29eb327d47828f431a56238c7ac86e50dc6057c7a284f310d53d664fa8f051e8634ac30388e29e9f164c2c6825704193d3620f8cdc9e9327d435d83471e0a3d0c69588e31c1200cc4fa86bb068e3c147a18d2b11c60d5c74b83e50c0e35827a2c033000e00143f14d618b1a3d142c849f580663c147a18d6113ea1adc74b83e512d313cc4b44f4589ee3b0e12a820c93eb00cc34f8f051e8636bc25788f505ea1aec2de8f45026a276c4818d6109063b0c484865d05c60ae434181870a7227d27a2c8dd0d3e241a7a1c033095212ac74b8dae9e0b00cc78286b89e7b00cc1a38daf0d7a04d41594f3380661bec69d4f3180660eb46f885150a3231dc1f982330089004632f8010984f19746134e1d85da1bfc70e4f1f8cbe155c2974f1785160a243f64ef78c261baa59fc155167d3b962a3852e9dbf123433e4eb38a9614ba74fc0530a6d3a36081831e959315ac56442bb85761c9a741c15f02ae11ea73fceef119139de00f84529ce3125456e4e538c061b8a701c37506e6386a541ca830cd537f60ad80869bcf0bc46624d7b87ee387a6bcc815127d35c605d80549adb1a346a7cbbf0cf934fe70a84e49a0b06d40f74cfd86c632c63ce88150da531763478bbf15bd314e24a80bd15bd303e0b98ec5035d2ff6118831897b30a046ef4bb185022dd25d7c281117d2dee1f283d696eb377c3534b7391b206344554b55890211e4095810c969b00fc25c4b4391ba16a446c4b3f80fa043259cc033000a39da598cb2f090211e409583eb09712cbe1fb83e108292ca61cc848108f204ac1f784b895ff183c3724af38066001c002880695df0f1c1e483e9076d2b6e0c68d9c95a3007c0f94ac9803e07c253ec25b00a300cc0284a4198ca1a9a4f9c2811dbd220e13e888293bb0b345ba45358b463992298c033024e011225ac5350a6112c6258804109691d066b28740939f1a4c6bc488f8d2637f2445c27f1d05221e16c8b3091070b3459c487f80ce32c243dc6931c0521ce2e78e7090df1a4c729486b880233f2431c69314f9217e27a8d048f631a64629471589ee3c7a284c2531a9d0f0e2848da8855705d477242a389e639fa05ec80b003a26b2038c61100a614ca036c6071d65018e0198005000e214a029c033148101460038d6c809f31844954037834e146a01ac7370f1d00ce0298051009e00dc70d803515a200d4164886f0066221c2268f30806b014c028804f006e386c1e1887b10de00cc44389dd10e61584155803505de217c13e808d00da222c03184950b2e145c0c389f280db014c028804f006e386c0198887006a09f4177885f00da0f0c43d886f13ba21cc15186fb00de21ac038832306fa02f432e86e709762ce205ec037012501c601988870df60a8c35e406f86821af201ac06d078621ec4378033110e1584038806f006a222c37d8b4d06820e9a01ac05300a2013c01b8e1b04fa0f0c43d886f13ba21cc2b082ab006a018c69f85970f1e145c5028187034e2e9c0048b7310bd01b61e1887b10de00cc44389dd10e60bb4038856100da07cc0c3805300a2013c01b8e1b04fa325432f86fb1082222c42f8073892a3672019c86f078621ec01988630aca01cc56d887280e7014c028804f006e386c16783c310f621bc01988630aca1c54445805300a2013c01b8e1b00e201b43d884830cd21fc43f789ed147227a4039818703e60bac57f407380a6014402780371c3609f41e1887b10de15940398883084201bc150829d174e0224191885f0d7a388c1758f430de221fc654888f0bd202f460d47b1878621ec437856500a6014402780371c3601c403686690fe21fbc4f6894f0f62061c0f982eb15dd1ec651c805300a2013c01b8e1b04fa21bc038806f0f620a8414e885f01120c8c1758ca917b20e7238ac49512ea014c028804f006e2bf470d403397fa00cc38a888a8f6327b40298051009e00dc5768e1a8e2b1c543f889ed1a7d1c560298051009e00dc6bb8e1a80672ff403988830e2a21ac0298051009e00dc70d82d9037a01cc44187b100662bcc43f85410cda1fc40298051009e00dc70d827f0d3a1e72019c3c310f60aac28a803313bd1ec601b86631ae101ce039807116521bf432447159592223c1a0805300a2013c01b8e1b05b2150433387f10fde) (ReplayFast.packedGroup 6 0x372c1fe84010e2a152c22784bb09e20a241ae85390a9a0094825865108e614dc0bd831f07020df419d832306823cb4460902f11fe220c452502fa05e27b4815868d0d9e205c51486651f4b3e94490504b8512196c23f8527062a06126e5c78b0a96372a81dc9eb169d40ae70b89009f4b246c81988fc9b9714442788289076240ac1f1847d062a14940c2478b8dae1e2c20c8ea5062a0c2481d83cd0766040c02283d30d820a242ac90491b96248c493891d122a233c45d8599110d372e64d905306ba14e46e58fa52095414e45b89111242221c465503d84e608da81dc78b1d4a0c243608103062a106436b828906ba1c5423c84bb20760ea4022903f06ba12ec29c8c9b207a326c25d835d0a72372e6e581871f4a33b427f868d1226413e54686ce9b9708dc1308fa519da1a343678817103228a460186651b961882824c4f50332410a823c527030940f649289111e7a33ec367503b8a7215bc27a81b5030a061c823904f208e3e9464d84ff11d13e963d9897d13d21fdc332891b002624a23c5c6d707321c547d284bb0f1640b61a086c08f1740fc81d835d0a721e2a7d2c6d707320ed41db8043207a195438a82890a723e9423e902d062a179c2928185030e4124828c923209f249c826c91d17262452824c35d20921ecc82689e916a22402824d04b209141363dd89fb1c2d412e2618ceca07b1c5423c847f062a40f2822c2b1056e0b94055503d89760d7429c8559208a061c0d787cb208e40f4824d03b0f171e2c70b50479222327c490504589ea0a24821c1852083149c32d503f924640f64958927123a396448a503b91ee240447c88fb1cb223f23c5c7850f1627a44be8ced0d1a1b3a81cc49515ba2b3c48d50379cbe22ba81ac555076940ce24a8ace9f4b40c41e68fa4a06311f418486c08db7106432d46d785121b5c27886db08322da236dc6d709a2291c26886db0a9640ae1d883e320551b5e26886d7148d40be3b587f10cca27744514a478cc2291a36bc4d10db61b5c816c47908320edc815c3e908051b5e36b8289073210644c9502986960112751cea30bd20a8a813c5b304422552812c04507a233fa811c2830b1e16fc65f8e8d868a3a32810c15500fa030a1adc04100860d6a80fc1a305be0ae27f3c0071fcd407613b855303e10e261418388a037106475287f308fd40667e982b6a02f11040448b35053d405625284191b2e1ae42e1823b025204cc752847f0fe611027e1c0451f823f0a809c1951a0926ae2f389aaa023195c15a4fed89da06d47f6500f89da14b429b854d03754036276854d2017065c4dd5009833e0ae2803c537096a13b42b7500584b206ea801c3990789400627682fe9fff13b42a58f309ffb1fc43fb8a11180632241208d8c8ef30ca4431877906053fee39c80f49ff3277c35e835504753fde2428aec9feb0ca46334c77887e31dc0544ff38ab23fc630884b49fd33f947f44fef94fa14ca7f6c54d0a653fae12786449fd3057c200825d1fcf00143ff4fe58802057c12e80069fc717fc3008b389fc317f437b86e89fbf04d40554fdd845609e27edc19d05693f66308861316713f5e012844f01d53f5645e88d113de245a522ca4509cd3f4e14382850ffd3f465b88ba71106125424b8493031e01827e7c24d04f13f361f986fb1f9a0e8c1cf813105de0114114896506393f361f9822f008a04ac31d831b04960a2413c85bd041d3f2e176839f074209cc09880449f9317bc6574fc78aa63be27e2c3750dc93f0e05082b29f830d3c1a680449f7b3ef423d4fbf88322afc7dec47902060f440224fbb907e142265ec34919793ee634e869b11ad3ede223856718793ed635d86b9095a3a5a3b1ce5f0ec6213a7d9c3510ca60ac435d8a5d04660fcc2ef4eb98cbe3ae27d8c1970a313ebe37d8d449f5b06541584f558d7a1ae42e98e9685f7205c40a87c30e4e0bec2bb480f8fe21fbc50889e906ca3d541b3886f0d3e203c6578f129eab1fbc4f483650fe22844437869f0d9e1334657893d1eaa3c4a103c207000d3ea632c819906ae0ada108c17b0422341c29b4d099f520d5c1ac8d089f53196415b8fa9086208ec3604fab863e055c0874fa98cb2029c15b4fa7867e0cf40224fa58d823e8e1a5834900893e8635e86b9069608ea684c655008a08ec6844f9f869230fa7cec6510caa184429b4ac395861b327cdc8150eea1ec27ccc10f008a055c1a48f9783fe0c62761c3151d853e5616482b51a59279622d8c7113c93e4e48a853f11753c9e2428908806700cc793472d80661cb2788c0331e213c660198f189e3b00cc78e4f0780663c1a78dc0331e35000601980009d2700cc7494e9780663a5a11dc03304753a1e0198e869b5f00cc6d74d45806635126eec0331bb92a060198a80989b00cc6264d978066365a6d5c0331b5534ee0198d3a953b00cc54e44a180661282685c0331a15356e0198d5a9a0300cc6804d1f8066347a67fc03319fd001e0198006800b00cc002476d80661db261fc033187d177601985dc98af00cc62b4cbf806632fa600c03318012af60198abc94a300cc5284a178066285a550c033154128060198a00954700cc55149638066258a4e1c0331385268601989a0937b00cc4de402180660082011c03300450116019804492bb00cc4ae4945806625124b0c03312c13e4611083329d9f))) (q (q (ReplayFast.packedGroup 6 0x215e1cc885708fe0edc32a8dcb80863d3a692c25d1a4a3582562c37d158a372c86283ad2036042c3fa50c586fa2b148628dcaa1df200482787fea1db260c84c8478a18b152c86250eb800a0ff47a050e9a05624aa862d0e10fea3d0620e8f409b97372c86250a191be246c49389212142233286cc9292182199a7fac5e91fe92ece7e082871765431656285492189434e355849511f2319c47d477984fe1de2862d0d9218a0dec02f87f306fa42bc562851106ba14e4869865308f211fc25d904b1862151c873854d2115439e85987f10fde28444f486cf11c624ac46890cb10c5434e56290d9218a0dec12c825d21a5439615c904b08fd438e30a80629bcb379446850e187c60ec286ec8df12362484466827f0b361de286dc8df125228844664ff58fe21fbc50889e90d9a238c48f89251fea234286ccac506fa436c20c8661218a0dcc562850706fa436286dc373218a141c86e866121b5437e7e082b6a1bb107485e88071026152429c8e711bf5436e86290d999c613443708062a1af23844958a21119d435665a86cea1a7141c29b50d18136021a867c7ef13d21b3c47950cd91b6166c46e50cb923e166c49250c989a23a7a863cae11129431602e87f320f9338e32d847b08f2020c84c4ac586fa2b1420c8ce32036042c84c847906e2336a84cc0590fe5338e56290a719c60dec84c90a72137426c1bd4b7396e622fa861c8db11b2237c46e84c31cb1430616788d0a17f237441488caa177412c80d5099958a106402f87f308f139fe64d89cf119639fc463508d85be0acc15a8323030e13fe64d90ab10122c7451484ff0cca244a671cac50832406c0ab904b19c613441b980052132043283fc8db11b2237c77788dca0630b941594ce3958a406c0ab904b083211e41f1908c958b2b141cc8ce320621ae436e837d20fd42d60d58236a0ff0e6483f841d19b541fe23f810b19b5338e83f8ac506fa338a417c5570cbe20ba858c0050015338e81a8ce306ba420429c90bb0a72260c4038801131f1ff43f48665131e2ba2671c39920fa14e485f800515e60ed43fe87e90b3e338c4be87f70cca15546fd507f958a0e641be90af08fe41de0858056a0d7420483f90770d9e205c514866720d519be337865a958b0e6483e837d21622b141bd839920fa42fc42b90b508f92b161cc907d0a720dec1cc90bf10ae2b1285fc4d108f242f620e8058958b19140028af310261ff43f48495158a2ba242bc00510ae0eda85dc4bb20c61b3c40b88151452284433288fd1226246c7b88926a1630e641be805f00b642bc23c90b1216a136a583c91b160e2482547c929151e42da85cd0b90d321a5446d50b991c61a7448f50b7922e247c4928b21125142d636e86b8a163416485850a592524294468504b80ee412a858c3b50aaa42c2859ccf711c21a7448e50b18a723e9433287f1146e28448568c9b09f623dc24a8cf70d4d3e967d28926a15f107402b50ad922a24745838922a157326c35450a980b6426e02f84daa0ef33b4495437da1360df483b90a72125426e1be9077214e001c12a825d00a6426c2788511030a194c42f50a782be055c55f50a5922e247c49290a3859e3bba850c59b10c5424664d90911229427e48a891d1cb2248a84ec6a911b20ca4463509ba13613dc842509b80b641dc20c80092036043482590998082423683d83b2a0ef0df483b908d09e2144484c80070212057c23e87f307a2419284cc28904b2425e1028184a12b0ddc1bc8006a11b41dc1be8399211a057c849c36d000d424648e85991245423e32a86c1061211fa846c47d08f2042432880072107097442f50818dae420283bc37d20ee152c841508b812641b446f508999ae1a64470508791be23541828894a10b097412a858ea1070df41db839920fa01040048007021a097423f865110bd4206834892aa0ff1ecc4be89e90fee1b3c3338928a0ef0ed41d884f10a2201041f1907720fb057c0ab847ca0ef00240038053021a095423f86590309412e093810c86fb01741be805f06f6412c20c837d00ba002426884791d4a0f341ff810d024e41dc83dc3bd087941e648a89231642247283bc419076613c4838c6610a6e05f432d504ba09641c41e69064a0e30df402f805d20e20dea83ac09311a541ce50086c0a0e3412c1be805d00121914837c10d008241962a583b0a0b7125447b504b86fa017c02e839900120edc020810d0c8a0dea6e5c6c107061ae2322c4d108f90df61be854706fa153c3224a59831a22d2322c37d0aa6416c75283090d8241941fe87150a720df41b8906320d20fe420084bb05120d7432286cf102e28a4825818714b2372c74d906d9a5a199a835c91b12262ba449350698d1a1a5448e504b883213d48254645870e0e143224dcb9b962962833c2e11d35296648d8913124e1a546728a591495372e68a866d0fde27a4367868d1b9541961be905b083211e41e685510765418e494892b0cca263c676505b86fa151c82d50618d9e205c3c48a290cca417e70b88fca0bb24a44958e711201416e1be90598aa20ed26e5cc9f12290df6144837d1b961064796505785ce3eb282ac2e70561410e261892aa05f130c4924f2d89ea26ba6e5c37d0a9240d41be478b94b22d3a36bc68d0d1e247a1bec2890f1613c4288837d1d4a106418a904286fb1e2c28886d700ba) (ReplayFast.packedGroup 6 0x120c29c90b310ad3e56142904903323e528a1cb7d203644ac21e506b87fe1fca7cac227056d33a629c89b3076e0e64020804308f211fc8998e2f097633a45ff80090352418c8928f9520d5450604990c28a4318f42b783bd216602b429c85211cfe44fe24188569cff2df480d843d09a6412a290c6610a7226cc1db83990082010c23c847f226638bc56c8bff1f4a184c42f865b0cca1b9410981a90a421fc47ca825f146e41fc1ca90ad056e39fa89ec4f7040e163a89dc287010d44e627b82010b2544b607e8107225a011231ec63d226f154489851358986304a899c479225611fa898ce0b0bea25c2897c47b20f614c403b912d8f46015282cd04b056d2ebe13e8bae8c7b41642a8863ca2570564825463d8c7a285c1da512985923032892c8df1226246c493859f19f63862835d06b0cce448c3f89121946e448231ed11b0c7a154425d8e0b07660ed40208f5919d2154c29c912520ea449e170884aa24b23cc89288df1172228c1b182d120d544963328d150fe241ac51b912122470d8c470512186c6448275dc0ef10963aea007c8e1124e229414083630cca3454007512191b22ba446d511f88f22df41cc511d8cca23ba88dc5512233382c1d983ef08f118f631e90598832416288bc4a513652b6626884d315b143f6002810ca19f3f04833896507452df623c907b160f01743f9463d815a154433085fd1c160ecc1da86e50dd601040218f590c7a134c268810d17fe0024002821304be148432d4a6585c60aca184ca6500b102b6056854906120fbc86280ac958b2b1458388f711fa23ec59088f8960f2b145be8add160d3bd616788c69863080c2c948058ab20eca056c309186212948678f89015a0d7429c836d06de43f41d691170ed220140028fe715e62004261868d1de9445e84088f311de130c77a50fda19e02b41848c311f120dbc1b690fd094a120c29c91130ed220140028fe715e61fa4400800b222b1a3449d50ef82be43ba889d08110ad43f62a390fca20b233c4ee88a4a19f0dc4056495b8506256a618c3090dbf440c4d940ad815a0c2436f841922051b7e86786df015a141c84285110612440c1d6843906f630c42a69074986343243298c30a19f1b7c0568507210a441420c8a278a0e19842a6896b0c0e289a864c65b19ba0a1c02a4aa18df62a8284dc09311c53bd686786648dbf1b7c77a815f21351b7e0568ef502be141c37086df2191444621188fea1ef015c87b510797a243ce4658be3119143c617082b09feb04d409b82b69deb02b4184910521e2441c2a48ef49e1701748794ef5894a42cc21c85110a0e0fbc1ae85390a9a3c2c77a80932116236c47088dd1fea238a77acbb31dea30c2878d0f12209443e5f188daa21b02dc44a510b9f82407a878c41906123e2405685110a0e198432d837321e2291c1c58383046e060410a510984ba1b8a883c5470159441605683092207152c50e508f91aa240451088c2a0fb1bc45504a839506108a692c287186102b68478309015a11a4692815f13663e2440283ef0a720ecc2a8907d0ed2136a83ec4a502be120c26880051e8a2bcc3f4800b0d262c9a056d08f061243ec4d98439015a15442aa84a51f121064241853920fa056c0ab910300aa021c143855921b6024c1dd88d8a2071e8c2f385590a46337404988e111c62d0c6b6c4c31ad941f683e837aa2031ffc40087e9100e002c844893a900b080400384f710090eee5b98c9e815b0c2484790fb13663e2425283bb090643f41ba83730aaa02b43068007220102b605687a322032bcc0028f4510021fa40058693127543fe7e082b29fd709747f550fd8aa20c2487dc3ef0765423e184908f07de129424183b30aaa42cc29c855110ad43ce02f837aa18b15541d94ad995e630b44c7c007000a263a42bd0c515b2424442b50f1a1de1fcc002837d090143be02e81570fe61202862c913124e2c9c490508f93660c225bec8f715ba244a562c7bb12fa27ec3fb8665084623f242bca3714221a9c856437d8256055c086430986fa2b1442b83090a0e42145be90a7075a423c20c8fbf157e080c189858f1fd3148c5044b7d8612152c5be815f10ae2b141848507210a43ac1be87f496fb2b14184885716fa152c870495b868a0ada184c95b1fd2429c42b8309218a43ac1be805909b5423e87587f492b73fa48538309158a134487843099fd2429c20c8857158a0df44c18fbf157e11e410183091c161b04847895b0ffe015c02c8af306ba14e42f385551bf62a345a2508f86fa2b1442b8983003201b27f4c857158a0df41ae83991e822df487986e11fd243bc8478593060e1b02877c4bb0a720ed4403868d0aaa43ba879c58d0b22195418a847e96fb11e423e8655062a164a42bc85721e60df41d690a7158a141c8428b7d10d643e600287f496fb42145be87f4a1e72b1442b8507210a0df429c90f302be21ac6e583ab0ac243e48398af2a1f3057c87bc0051bf639c440950f3958a215c283908506fa14e46e583ab0ac243d45be907321e52df620e8b7d000943d60ab8055083a11ea879c813100e39c44004dcba1c2372c1d84857a18a0df45628857214e0dec1be8ac510ae429c20c894321e3014c036507b883211e423d8e0b209641ea862cac520fb13cc8424d6185aa227242bc39920fa349442b90bd08f210041db80431ac1)) (q (ReplayFast.packedGroup 6 0x3c63584a5220531ae63583bf001e152c50e84390a9a0fbc28890751766437c14287f498d70efc2a588ef015a003c1df85070a96287463585390a8e3e2421c83ef090614447ca866520bf1fc450888f1220e234a635c66118d6181c1884f958832152c5d98f950fe93f5e66b86aa84230a1c400400f877e14e4108800f0d823f5c2a3854d06a2436c85c909b012644fc84588ab117e17a416c91349faf1da41df854d0422003c35c86c10a960c8c283907306a20d4c1aa839107c60ebc7a7911f012600245d7905f117e02bc7eb9086801f0efc2a3800e99bb247470b88f88a43001c87c400f99ba1484108800f077d338e2cd8620801f003c2a6854b0a22141c29c88ef20ea0ebc47984191f82338c25d84db10720ff48724ce38832338c1d790bb21bd439640b912921c9338e329828519c5003e2a6854b0762010487090b30a2214e447788f320ea19943f887ef142227a441c84bb08fa412c5ff82b7056a0c8c00748399c3220e446d513f91ba2884465508b91b628844644cdd877e151c66e507b91c2125446a4cdd8a4201743f98211077e02b466e84191c5d417e0ae905ea0c3130c4944cdd8a9a337282fc15508f9337602e87f300b614e42a583b1008609e438088f319ba12ec0a983a3074a3e941ad866505c2372e3f789e914e238648634cdd8a7223cc23e8fa50cca1fc4508870100b6010c13c90b3029a0e8c1d2832306b6003e17090d3001d20e65c388dc8a430efc2a38211077e144428380ad0a42152c2a687691b9610641d7905f19ba196c29184db0b1e44f441c8abe99bb14e42a687690a9610643298cdd2116436c3f78d2d13d2253c830858f00c6094c80350618c163d144f98fe699bb194c5d98cdd1fa6418c3f188010fce179c1698c05127d20e68a08045107243f282fc3bf0a0e0844290854d0ed202b42a58dcb075e1064380905f0a46432483a505f80b644b45608dad157d417649f88d29b9743846e5911f0b1a44e442a87010746054c0a6847c9b3336640f383a29903028c21e483d87a620f241cc1fd04db09b411b452184220efc28380ad0a72152c2a687690a420ebc7e090748a431c0487083b1223e1634021835b0bce215482e90890a4211f425d81530d960e9440b82c905c21e2489f905f001d148682e90890e0205341d282e1001e148483088de8a4332043324211877e141c05685210d8220e4547821120de04a45ff8b68a0df11ec23f84d10fe520e61df85210d721b0428380ad0ca2107483788391d8e41ec8a4c6eb20d611f241cc4190ca20efc28380ad1072152c88f506f877e02b48374521877e02b4290906f89a642b4108c4d300ba144428387f308f2194432c8419083a1bac02a854b0a4a0ec40c280430421148654783bf0a421064056901b20de19848a44cc78252331a8a4c5070cb62b145ff808309a200fc09481250a9a418c42a86d9074541be2a383be8a430efc05685211dba107432c86510a22141c29c906f09a243dc0038d0710bd41be20e86510dd641ac837847ca187430c46a51478cb2341c85745218a420efa8a0c03f0202015c106511fa1c2372c8a28006a1ef134487b8806a1870ca44614a93873e18f61d182eb12c91486283854b0cc243841d8865b08fe01045ff43bf8a42445c31e8419083a1ae436083b7076a0c8c02083bd077e2a4c1a88391072e156405780ef175e024c84388be82431c240908adca0f7134436c906380c6217c429463d8a42445c31e805d1c5e1fcc7cdc3d120e52a3e0568edc931b2634333407580ea005a31ec63d0a42445c056876920c641ec76e84da8c7b148488b911f097618f45498a8f0d82406c19180f106a242948618f9b1c312a3e5498521222e18f429c83b50ab21b04547835122812a4e290911713bd148631e85211526195420c83990b1a179c20c85390c0e4174844914711be249c830c4c306c641828a3d0890cca1fc43f78a3713d21b2c84686cd205e2f5489151458b1a095c2c9508d927e2362549c521211a2a4a89fd089182544be46582cf053d2b9e47f88cf15ce2292892c2eb01d5448635786ab0d262d0a880c8dd17a2232a84ec10700a942362ac876909e6418c70583b3223216347ac80410c16056487e4a938a4218f40569063211a120c21c8f8915263b7684e90ac952713cc29c8a931f2a4404143884d0a46163c1138edca15b1984635508d8a4218f42b783bd20c60ea40568539211a4274549876909b613cc21e90c9013e029c2918cdb0f46011284ec4f30ed2382426986d900da19842c7825300c54236290847b0c7a15bc1de9063075214e421e907b225e01dc02a85230c0e3374549d08b21ae024c3f88b4311b22dcc549506389e61da44d983b70732010c2c98e2f040e3d3a290c63d20c6148242bd09110ad418e20c85391009412684890b30cca1fc451b8a1120f213ec84e4b7d8c2606dc29b4ac58dd641ac23c4805a1223e948248ac48a4318f485980ad0a72148489f88050a7242b45be901b228612ec0ac83bd086e0ecc0208bff211a418a873c19f0561423681f8539224a423433287f12242439a846d0b30a72423273fc1b50a6d201673f83ef100939fe856853916fa39fc1de8ad90766184c0db80430cc2217c1098ec4a15b15641da48579f4a215c824c6650fe228dc8568ce989f6416a290c63d0ade0ef42908ce92286) (ReplayFast.packedGroup 6 0x15bc36fc66116f919d61a2831884db0cf40fd826c8c8b063445c430d919623ec33b8b711141079e0f38645001e19d44ac830d21da2654796430d801e25643228675179211fc18681e71e5a1b7a655c5070cb531f632e86f318652a3e441889e92b319d40f38645001e02b44ac90ed06920a247cb4959979238bc36f828912da0c641028183000e10046f446df97923d0475b4675801e079c32286750dbe11fc32f84f30b260c5c32d46df8aaa382a33ac54903cd18f638a847506950ec61448c7c86170a2c18588010ffe201c696858f0d1a1b7a187c30f0b250d2e14483b0869311e423d83e3020601120f3c00f015a079c3b48e13069244dc1a582890416001c291c10906410d2e0f3834909e61914007835b015a14e431e834b144e19d42ac83b503be196a1a5c4f30ca6148c3608cbd0b1a0d2c1f180448ceb289c7ce463d83ce2a3c1a4800f09e619141ad85390c7a156470591191e82163425d88010fda1ffc40385e7059e42ea31ec1e7151e0d2400784f30c8a0d6c05685390ade0ef44ac84bb0cea194c291863d0b1e0f8c1cc84750406011421e8133063519d625d8675144f0a2c32d4959930632aa1a4c1e709e6191400780ad06920a247f48d1e8693003c816864503ce003c70984f3144e15342a3835b015a14e41a484bb0c7a0f8c23a89590ca62ba618d8321044e0cfc022495994120a2c33ac80100161ffc4038d2d1d4642ea31ecf410b1a20043ff88070bce34b485d4349801e152c4c187f483cf1914007835b0a720d240f385510aa60ed470583b320363d0402181af1f3a0a2427a863d0d82196c18790468c7b0d240f3855115d113fe48d890f119219d445a44e18b3e23a20f3c3490c8a003c1ad80ad0a723dcc80d81090216421c72c828909ea41042ac81b5223212ec8169091210223cc81f870109c209840f38323061e256427f41e783ce0e7a270c8eb11da2e1c2f484e083cf079c31e5097880214da820c4f50512406c081856f075201140ff83190462410488f4e59a1da12ec72c50878cc22b142688c8f09ea001c30990629ee70d24322800f06b614e41db83b50732010c2ac8f4108fe38bc23c81af1ee6421a81cc2892071421e8168856a07313d484b81b9000d396640087e900161ff472c87fe9ee714e433084d11ee6195c81c4f73991e13d484b852520c50d26322800f06b6141c28885470a9a152c7b9901b075e04240858103008a4454867865b0a4e447c84383490d81447e0ff8184a10f433c02c90ed0976421a88ac10b16d243de14487f49ee7152c00786450a0e151c1ad853921c23d0423f8e2f08f240e481684bb0a7223cc4608fa50cca1fc43f789ed13d233745c389231ee623ea867c653051236ca843d0810a72196c2939097223e200400587fd1a5a17a4609503996d20c3414486c121ed191620c8645206b152481a4f9d90021fb43f48af50fcd323e40087ed0fd2002c85187fc8c8b003c81686448ceb063462046458cea10641ad83b50ab215441cc841d001e14e43228c8f0e2a32ae40087ed0fd2201c00587e70cca16a465587f09dbb09f46e04c8f8a72106442b4b13922a22ec44388ce8c8b19d41ad8419076e010c1da8559035e15441cc841d001e02b429c8edd0c8a204c40390390015201613e87e08ceb10742a587f50cea10642a590e10a8e144400780ad0e2a191484084190a723e9433287f113da337447988050bd223ec33b8adc900b2c4c33246779f2a23ea322c6590ca21954402864512da3e7484b4675a05a003a322c6590ca219543228321030a11cc29286ea8763082c190435b801e02b4141835b07620fbc21c8f89068a323c4ad43b186b610640078283076219dc84383bd086e19fc33a8e0b056a196c7a081790fe9421e007835b08320ec4141843d013e155479687f48cef0a0c2838511075e196c33b8f1c8763003c1ad83b1077a115c6ccc2830676419a36fc5e718250ec600787cb06b610640568539087a029c04f83b10dbe36648988ae98a7223bc33287f1146e23c44758ae911d136661ad8419087a029c79580ad001e1f2c1d88539013e1b7c88c8d0d1c1638bc1d98f591b32200402b880700b2136c76e898e9b3315bc14184f5032a06d45b481850e020c3c6cc46df85060ea41a2804506322f140ff820303f60424400880700b2263a1d8c0a70506141c1d7854716d20d14022870106322f1411190ce86b71b7c1d883b50aaa0d6a65cc49511f1201608484d322910d6e1d883b5001e02b41ad8f410f9615444028cb90e2a14e442bd08110ad32e640088130fd2002c40387ff092a4452402c3b1076a154400787cb015a14e476e88048c8b0c3c10291490c8a421a1d8c00f015a0d6c2a583b11e8214440208cb8a12f425c003511f8ffe425c7f350bb8d1a304a843c4d3000d32e6141833b1d0232e21adc28307c60e641a2851106322f144ad810b0a62080c0ff9098801f003c843835b222e1bec35c4679a17640421add087001e02b488f85550a9e155c70583b30082010c1f7913506b644a433c844b0cfe0e7c1d0827900b605c289ac5551c160ecc02083ef077e155c20c9129086e19fc7968848a2531064899843ca23f003c8439034a2071064899901b0fe6439602e904aa17705e442450878a92003a7cac495124531ae15b82b105d202aa1dfc65908fe38bc5ff400f877e)))) (q (q (q (ReplayFast.packedGroup 6 0x459a389c911121e416c3898b4e9d770294174844b1d7547de0b980189ec728dc5088f62a3eb20244ab51f386c62352626c419094a31328f8c5d709521ae28f7c2cb11993d9e23c8f67090144e605b82d1058911b64b1846d0b9644e28f6c37306ea37ea8f5c49516e947a62ec819b0a35479e4b186b123cb069428d51e387fe0f5a511cbf720b208ec51186c0a3c325ec44f51df884e23528eecc510d81455e8ab9182a3b71bc469d51d98d4e165c28d819d2201443e4348332a20f129c7c48e87189e08942c75101a20e443c88051d787a620fa8eac15102b603b26dec005000e36f43f451d385be065415c51d1843e0cca87fc2df21fd473e1b9837515e54736139839ca397238414087e08ef31a4c3bc4b8380820fcc5c151c98c0a0dcc37451c78d1e1a9a8e2c37900aa45ae20e916a969b13bc5a64125829a049487e51c3834a3e24283504b87ca12025bdc47b16f6120255fcabf17ee055c82551c18516119a8c9c3d32325119e2358466a37f32e448e46c3a1fa1b0a8dec2eb074937fe1bb8d1f00ad1c3e0028f451c3637fc3f483290e1d46ee20c847b2096110282cc03f20b146e632982b2a36f194c0509030a36b1abc354869320f53b0e1ba84d30dd11b7636e8ec3090146ce0518aaaa3631d0422251a3a3461ffa8d7c4a508321af435c83471d2e0fc41f391ada2662fda8d5c9610d7946a6716843ca34f2cbc20a83fb0b19469645f82db1129468e1018866a343042c02c519f889210ea555c419155546764a286c0a3371f0c791519986a20ac415c828506a21b044a2809b0c55465e1428ab4a32b0d747925193907e3efa58cc2cf163146461058184a31f16bc24c867c825f04b409782b2a31b1bf435f83a702de2942795c4491e55447e2df91709eaf0a2488f4dad85120c7a600c15f1b59095612a831a970711e45c1847c957b129455e8f570d722944600812920362fda8c5c9a90f6546262ea83530d7d461e00480aaa30b0b7c0cf81e8a307106421d518180d6019c275517f9f4e08f28bec53512723a128bdc4990b6619f28bcc343033e0a0c15851778b6a0cac4ab517580b20f5a8b9c6a710c641ea89ec4f7169a001c2fd913c8327064c1008236a2e30f4438a4fe9892a204a6fec28b1fd237f4002516f9d1a0f442c94e8d85063a34022516d833e08da68fc4f70512347a8b5c28b1fd12dbe01889530f0624f42048b6ea2d30db41b78dfa9f7f3e247df5167800e1fa28b2c0051bfd40a611e8cbd2051458e74b86c08f0332bc27482458f02102211ec31b0632040c8b041c9847e2d1411e824503910f7e1ef84faa2c3080c0224fbd92c63ef28afc3d107e93d2e1988f4aa2bb102441b84e895f7089457d515b8b6613ea8acc3410d7d455e5fb84491c59319e0c68ce485f7205417d8c66a2ab027c5fb5153a2a606944b18e22a2a708c42e184ef033a3a5c1e88f4ea2a306944b186c0a29f1fc43e1857511d5453649f88dca1ef43dc40a514b803a20628a4c49f093a2c02497c449125d44de05082b8925f10644975135859e2302898c2cf11852fee20e8bfaa0b310640539058a237040423d511785a622b288ac2d31155444e19e8229063143de3e18574a1d73a941eb50c59f122afa85dc49511c9421e87589829ca7134472950658212001a433c28b10cd29e653c86cca0b33e24220504780ae14827f4c10b13063a3c18d84811f1204dc1f284b89f87003c28d4c679422319a7cec2e11f8537ee0028dfa9da7107402a4ec78cb20c82655c63b0971323e2fd8ed28d1342143444bfd97fa069a5a6c3d30bf216324c7c36d1d8d141e21d8441014a115a233ce8f1f110d6e0218b4c83cf2f1418f8255041d003e0f383ef1f3a003a185c809163a02b627d88e8801f079c007835b222d003e0568467061642b433086eb20d6184477b81e706b6003c1f7853917c226cc20c84810212263c579435b815a119c18590ad0cc21bac30881e7001e152c1f78be1143a106487b8caa8617079c18584a507de0d6c1db430b801e079c1f7835b08ce02b429c8507083210e47c48675191e11c47058e8f1fd2156432b830a991f141c20c846703ce0fbc1ad80ad1f1210e433a84830902042c823905909e613d464750598a7230c488950478a0e1064233835b2235141e82c835b88ce079c05685390a0e153482384191f12003c1ad906508e23fa4185c203061541960f390470a96003c20c85071f12151c2888467090230c408590cf1956149c88f87f4a08f152c82350599366079a736ce6d0089411e50e81e6a083067c15a467592b60a0c1128674931f263c6fd4fe989023fa4747828b21310c2e2528f890b2611c47f48e8f063a0a2c18584c30ffd40fe13a8fa7046d3e762a490c49db73e9c18e446788ce079c1f790c50a92119a54ec6fb153919ee1d1867b073918f61458cda88cf079c235846707de120c0568539001e3c4431e8edb222e258c2528cab1fd20a2c4098add10013b6e1f78edb20ca0eda76dc46b0a723e247f48e8f05163b6c7ce4fe9851207fc1904f9d80ae2b6466d463d83ce02b4007835b08d2120c29c863d1f3a195c1458f170b26200416782031f122a0c4094f9d87de11ac7888467064232ac1018f8913653e5e20086149ee723ec44188a09d8f09c41d14eb79d8e416275ac6611d69396658d889896fb230c0c688ae92b3) (ReplayFast.packedGroup 6 0x25b45588323256e42446b68de90e2649bc4048727163a09f427d88cb0a7a22a26f4c915124622ec76e88ce9adb24748df8d6c876b4ae42ed90712102197c47983b5256a155c95f896d063207fc02283f587ea0fec6f452bf91e24244191830b24dd4af64768b4f11d54ad6299896d1f4e0fd41fd852ca55f017c32f83ff25460f342ab8fa71e6e37a2950c9830cbe152429992a323ee25b4950851907563e9a942c9830caa13d427992af254e155c8144ec78cbe4a1495a92b9250a4af42ed8983082e3b1a95ec65f250a4aee2a49146a50b4ae44c192849fdf197c7f752b98df601ba95bc901124a247c819892a993b1da44ca92489663260c3048d1f00b12ca69538b291662005464e52b58aaa451e299852d04b61852763c65f20e236cc1da865b25521854763928f228e040c23b831907ea484a959d16b250b197c9428fefa56215547f79062a563418c3058520a55f13cc27a8655130611e487692a7165e3dba956c5e911f14aae29781b902f6148c7c552a98cbe37a4831817b0a4549462f488eca053260c23c90ed002a2cbc1e2499589523e8c4b184ab128a080c928430f932a196481485c907a21b04187847c932b196c7de89950b961b02953c4f50fe94a96145929e94fb14cc53e852ca5470ffc29652a1930611e48fb922ea44b11f45d083e324494a7e00c8532a53b092c18c5295a52a095294dcc3500b14a6602b8a618516298294bc68d0d9e29dc4ab529590ce0a2402b5293846606b2763d28f1d8e11ea948c5bb09de323a947c983040a015a946c4ef04063a1c2c9528ba50e14541f3804494f31a3453c4a0784fa281a944c72d063d4a1e28c82330a294a16084916b06960152941c3710dcd4a0649285a9122d49fe020803f0bc949f643e8954a4f721e44aa527987e6178293bc8cf04fa233c4529275859a2e9a939c2ed0dfe15a434146b78df61adc0374bdd89e22f7212ac255063d49c62cf88c8a4df1aac4ab91bf0b3e416a71ac2891c6949b61e483c707d21052902d205119549ae2558963047631d20d7c231035d49a611a89988d1308c43445251a4a230c2725ce4b0d550a5e14b8afaa4cf0dc437a834100de12a47e5cfcb0d6d2b6e45e8adb114d499613e8d389fa309f4570879314723f424b3c68d092a130c3678967084d498e1e990bd08fd4986177845090830bbc420511f850613dc1059261204617e40038109063e447c1a252618bf6082481149998bca47fc4cc525f8b9e316292ec041007e178292dc03f034a26f292cc345008a040c0f352579e821ffa78ec283068a3c7415981a50142011292ac5c51d19494e28d800f0a2d4946238831c8dbb165485e86dca49f3a3c107524d892e059c2724dff9bfe0a2c085803ca38b134c8e2520f889a15b4907524b84fa377a924c35b23fd3c1e37c8f07095212ac7d18a510d75491e36786cb06ba179c68f52458f1240aa921d081120224ac6758495248309f45ba523f8d261a644954d5d8d320a046ae42118aca3c6c1088f7aa47b205c5398c60a41b025c3f34c7985ce31e25cfc9ed14221e745cf920ca4770a046e6cdcd15c148e634987b897131bfc17682770f6e136c0af8b88a46f191c52dca5b0c812bfe1b98afe906b0bbc2268834a46b2bb445352338cba0dcc91951e7800a479a919c6f30c0a1b926f0c8831bc22dc28f3c007102530f62b3844d1879470e1f68414a36b09cc0d08ad08e3f007438f515787560112529c41114a51c8e2f7872285f7166c17d51438832450a789c86f1e25437600f90dc822300240884c0f981e06b279cc6971e71288e6cb8a22a0e30a2c83846b78d6e2aca7bac34f1ee938966b28e2496df35945b74fd1859a3f42185caaf0615363650f8d8c85f71a7417d5143a28610ea789c6931e25449620c91c29bfb042c6fe50dd8892449267bccf721b93e6635191b482233e640884c0f903e303a867c4a522ad41c632b90ce83cf0a0c0f34fcd89ea41c235bc6b71f993e060218f809eeb00fc7ba4e8b85063a2a8bec68f22f9441e27791069b2f479c6cb503f808640fa33ac0430ce9440e21c9102a1eb057c87a4639890a18e2038c66100e120a613f8828a367129c8d94dff8c1e37fa8c2c273230945060819140a0af0a1482b4eb389da3aca7bec3f31ef93d6620c8f589def198477b4ed5871a3b52680c4f71a01462637e9188a3931bdc8e451e989e247a28c1c4a52305451e32a91469fb70a147ed4efd8cc23bf2439c4ed10e5422636290889e2f0a0c78b4145829a0512396c2350e592b461758ad09bab170c6ea52318b9a1ae25a6c5bb1699486e27785c30a2a486c28b515389de170c8a98516a45f19544dd522d914240bc570522b87ce177a914c6490f2a104a913c29f1ca21d72912c3e70a293c6e0ce8f1aa4473f4c7bd52218cba1bd43414a4d97a229345764de7889a379a90fc76b13b948760ce89baa437438490cd1450556164a90bc2e9108148561788840a42708c4022521180ee049c055520f85e21a1a906c27b13160aca905c3f307d61922904c4110789481e1a78135237148164638599119147c620e91e30901365e6cb91f11d2d480e1198f77056201e40554c3b832a30ea900c2cb10b147fe1f985e4a3fb13c426c51fb80aa016402b86c2a0834554143809f20823e228fcc2e3184d42368468916a163001c8585167800a)) (q (ReplayFast.packedGroup 6 0x460e276865b0a923cb4952514b89460eca1a1c28312b60d0c112831e9ae719743798d72a1c7134c2688520a16b06dc25a508780b23e2a841c21521690c261e98308a0df001400a4fef8a7a2c9a79dc099087d3a4e5088f3a9ca70f0c0074db79d26460a63bc419094a46bc35e8e931d4211023f6c4470ada1a023b1c41920de2fda33fc6f51e023ad43b1805100da19fa3b1c4d1148d19fe37a8eb51df63fbc7298f0108b2197420c800500a2001c3f58af322ca1ff400580b705a236dc42986e5199212d432b835d06e2459c2ed85391e8a003c3b1828118ee1fb4161867f1ec61daa6dbc005000e420c6db929ea107147c34084470a413ad61b98eb493b315844ec4fef8dea499c2504c7788b247e463b4e539e021bd432e8e531f6e48cc2904cdb8a9e336a780c6f509a60dd46b34eab850e26ba746c60b1e0131f630585948c2b006402b929f096a13cc30a40e78cbe0c2c07384d31d55039e185865f01ce153c3798c7d1ca6336e2fe8f8a81cf0c2c32f86f506e2499c75586e51d6a382425d84d11fb2479c0038005001600543fe8af3092a2f8c404880d0f1229cc3d7842715c2139404487eb0fea058c22680e69713001c309885e8c7b0ba442243b589ea0a2400390950c264aaa1adc3771ded0c2e1da863d09ea13cc185810902be3b4a185c30b0a9e18f427a83b50cbe1bfc93986830d020bbc26d90a908a206ec7c7430b86b615542ab863d09da13cc27a83b52152336c843848306162a741a08ca510cd0d6e31e84f309ea195c1da865f09b642a466d84010216421c25a903503760bb464a8eaf07060d6c7464ab7a29615f2419c9971e8119ee25a805704a6298231ec3b5156e18f42a78b8902be042402d865f0cf617d41a588328cf718f455b83b50212057c2a7865f1da60a2433d4ed380b601541459034978349843414ab78cbe0ed431e854f2492136a337cab7000d18f61da8fef0212057c337834b1da60ed47f7815f021219bc1a5865f0c7a196a5d6c68d17821b2a337cfef0cde01745d64fef876a3fbc841841d19b6421426d50839fde3ccc1da90830a92490c8719085000d438e1da8fef1e66420c2a492430aaa148479985492486155c32f9294a107197c9274fef876a197c8418b3125720db423590e31f2e3fbc4179248a1070ed432f92690aae15242aa92a70cb210742398db32106425c0bd92a1063d4a9e79692690aae0ed432f84db21524a560dd9096a4d3197c1da924f94fa4926200852c8cdf197c3378db2a107197c003820521060c82921ce130c1608242ca847524d24a52825d2a50cb540d6927832084a30944126852e9e0f094c12b852e9d1b083c4334db78aaa14826c0c8d113ba229a655d2ad11f5327691a890097c3080c2e0858e975b0a24004805b06de18549544b2999ca23aa573cd8111d90fd66db8916879b2eb428b43b587ea153c78383b50caa13d42798c9d0216260c558848106b6017c1e68ae69563042c5f08982876b0fd42a7865f19560fd41da865f0a9e0dbc53e4415a48623421fac41500be0fd432a84f509e60164085898309020f94558835b15cf12e4107813710cd2ac620a83f50caa13d402c810b0902260c1f284f300be3e8c4338ca5156511be4f492bc87eb10541da835d16520a248259249210a2b9c2ab85490aaa40d42ed92a1255e2ac40cc817302ea0c7c746847708de0fd2573d0852102197c29981b502e62ac495392af0a5a179c57392b185de2112957d08111e60c2c33b91bf0bd2306c93288c0a54f420432f922f200221042f38ae7a56e1b3440b878914e62b9c70b92858986332a842c3d3210949265948f2d85123cb2849c5e91d8d0c2e848908111e20c2c35350858c1226e2825cb290512197c32d92b908de3fbe14484a912c63e8c6fec1ff063d2ca620a805f0cbe2ca41ff882f25452ca620a90bd0611105620a8dfd0caa13cc594928502162f868258be09bfb0ed46fe836f212537f61da865f06de0db453e90e31bfa107402a8fee9bfb155432f8dfd0212042c9584dfd8aaa152420a83b50cbe120423d83e5249212e484281351bfa01549584a27883a4a7a236c2551bf9105620a855508da13cc94292a709522f8220ac46d09da13cc27a9285095226cc20a8be1002a0f14953446d876a197c3378a2705123cb42368f6906de418a7b4c25d0c293b1e34a8ec69dbb17a434a85991d8f15d48a58c1a88db0a247b4846d04161b0418f81031289289e32f866f1e6636ca337c41d144d0ed61da8f0722d6153c32f8c9d0cde32ae2ff852c993b13d427682a30ffe204c00c88070fd2125426184b50bce3172337c54f0cbe19bc1448ab7000e042433dc32102f614ca337cf0722d6153c32f929e876b2cc48b58b290cbe0ed41ad8ec700ba017c6558c9d1dba0a2495785330aae155413c92a10cf60c6c768846f05de19bc1cf52af93662cc44b681b51f4e0fac7b792a1a1024afc4794edd96524a82655c05f06b6197c2a485331dba49e428b851502e60fbc1078caa9dbb18246644b298caa13d42768b289d8f2cc48b58ec721023b7495782892566155c2aa88f3257e4aa418c82570c294ace32f9146a55f3b1c598916b2543197c6d94edd8cbe4aea763d2b316631adc411c6fb19290ed632f898325724a147638b31210236cc95092af08fa040c1da85550a5a14cc41185e723ee) (ReplayFast.packedGroup 6 0x1a9c58943c386ee0f0a102c4d309a22ee410280830cfe10648a78f2b24860a1c8aa809f0752406c21e8101077a01147bf9091096a06c40db8d150cd241fc86f87f10fde061c51b894f0a0622741408b1a9eff458c74b8f7ea487453c778c4190cc2303c778865aa4032ea436051d98ab206dc02b84f50a5d464e48e88e11ca2233a8a7c2050cfe12848a1d0b3209244748a582cf22862be28a5c8cb0a76231a8a1ca1121560ca4167907e9dd300841e2420589a613441028bb9800a001c8b3800b0ffa14ec2cc8bb8840b134c2688377040a0a0c774834517120c640fd92589dd310640418283075245545b48c0f89ea015a31bc41908763ba45fb4205840a0ddc26984d10106267431b83d71f4e450a31bd0910832010c1d48c0f2072015c145810b14c20954129824b06460e448a5914f0c6e23228a7cd2d21222c4c80b864b1855081610289dea29715640f5420586ee176c8a58f25144a081483b514b89a61344041912d07ae3e8c8a1cf411712015a896c41907520f9c867847ea24f2f847df512588f211ec1e880fd197e44b2627c1a5189d446620c847b1c5a2fda883ccaf1cad42563788d44994309cc65049f7880a27da841c4f10336145a5fcc0a505712e261448007040a425418c4b5785ca3dea250c6f1094118de6968b130d1e30aa1d9c10716f5020e041860709e6198431b83b31712441a1d9c08307662d5c856860709e6198455f8b89a1f214b25abc083083225ac30384f30cc21344269831124ce418c87c807917ed18de04183b3083218dc88c90ad157e25663038661215a13cc7c491d71dee1c3e1ba80628c6f020c30384f30cc2134426991c10e1e490c30384f300da014c1298e090c6e163a387c4d109a6020c2798607238219fc330895914f9020e38780830ec719845fc40838ec619845ab84ed0832196c5c4870f07663bdc67b84790902129c0418bff224a394e26e853299ef13b495187f30a2a49749454b578e1e106488c867f16ae12941d990b30946129c2418b890e1e198420c8cf70c22184c2fe88ef0d8642448418aaf1ca5420e8f19127090133de5ab84a51f12120c5c4870f0766198437186f70cc21bac1ae86e30cfe10642ed8ef706ea0e0c1c3838b1f1633dc84192a516a9420e004884b210533de2ed8cf72546195c27a90e7042a08dc0c3914311dd33de2ed841909022d5407880092082085411b818719ee450e8269101101228a489a866896af19fc38783b30cc2106423c8e0b189a2afc37585e70bfa2d5c55783b30e1e2e2420c84791c1611ec33091bb224f041c892d007126e015288ec9230a7624520eac273073a075411b500789ea01525c4c70f0766198433f84190a722e2427685470a9a196c87c911d094e128c77b90070c221b0c47784a30832449c89291fd17660152893c4a52166128c25384830832196c5bd906d01061fc48fd8a1123b223c2803c67f1dee198426e9006a23b2e2487c8661083213b432d870f076611e423d8083157e46ec375805502ee478c1f3851aa1f314340074b898e1e19845fc867f1712129429c83b32166120c8c950e38d4e413682689229def0dcc77b50479246247479189149713106438784791c1619fc29c83b30cc21d8c5ab85e7157e1baa5abd0912166453c88e4763989a1c3e3b1870f0a8e499a387c7630bfa134c268870f15b23e2a387c763157a19fc33084d109a62e2429c870f0906452c56cc6f71d691c3e3b18553157a198426884d317120ecc33f841915b230b40028af3208e141c3874ad995b2198426884d31712015c33f83b316ae450a823c00f20363a640864abd8dde2af23b1c67f07661d8c9339047090612948599193155e438c82fc6132169411e3b1867f0cc213442698b8907661064871861300ae3bf425a9091036e2abc8239103087a115c89390532092244c49388b911be480446647638cc213442698b8921f219fc29c8763090612941d990b3232613b42a6866109a2134c5c484190cb6015c14388ef20be41b28c9d09111de394e33287f114221a9c478476389a2134c290866109a2134c5c483b30cfe1d8c2768e532286015c5abcb5717ed1d8e309866109a2134c20c865b0ec6418a67bccf7124d1d8e03c80830ec50ece33083b309e6181c6ff91c1232642b41bc8062a383198426884d300c5452e616800522ce2bcc3fe8a8b15bd19be1bb91c100ad0ece1d98661083230443088ab116f604245c487f48767134426985210cc20ecc27684190cb60a2c26984d11712015a1d9c3b30cde2b666d4800e8cdf134c26885210cfe198426984d1171210641bb83c300ae042c3b18b5708750f0e7c484a308d607ec76d43b38cc21064930904b1c16446426884d3078619bc2fe8f8b0766015c0858f5887874984330867f09a2134c5e483b514fa13b41e1914b1e82015c00587e910023e2c29d86d90d722b62956d1671bf62bcc5ccc9ad17321992955c66125494aa620c904b89da2f748254c4d8de23132952d2a309ea0162930c41924c21984608861115624a94953c10916f52aee0b68abaa54b19841da87f4a543246c489859f124d49a629f88aca4cf19842769242a4c3498433084d109a60ed4823c67f0832134c2688bf70876115c04c9046a4c30dc433084d109a60ed423386572549493e20c8ab1002a49b2921c4d109a629f2919c0790519))) (q (q (ReplayFast.packedGroup 6 0x256485684f30c0e250c8538e9e820f14fc45b40bf817a041c05f84d109a60014307808308321984279896b062201e421e83bd0a59041e08380bd083219844ac90ad09e6181c4a190a720c5041e05e84d309a21984279860720c502fe05e80bf12b202fc05e810703ae2afc85641d7817a1064141896a820f020c1a480bf817a13442698107017e02f430784f30621059e2b28fb082c30b3c16a8892820f02f42798607238202f430384f30cc210645fb896b00f2015c0be8536817f014403640bd82ce02f411b8107046e19fc0b380bf017a237c48d869d1242313449381612122075c24184a317c626ac1c141d78cfe198420c91551f06196c1428800817f08dc05e8167017e041e04183ad0752093477b86610bb6003c88184190942129c2198107165e41ac3f987350dd63fc484c83c91a4a075c0dd41078cc21064240857b020e401c26c80548af710642408b5521fa2ffc0048ff121fe06ea250c66108f22b1483587f30dc64aac7e0838707370a1c159424da2061064252847b08f22c1c12640bf846e02fc0b0c083083219842a584ed23fa213494f40bf8942176c05e90b3046e4164041892f02ce10643308ef70af6120c7c484a30706179c30886c3069a0dd437386d908e21cd440e91f1042a1fc405f866902c234541cd916c8db3120408390070cb60a148fd43838cc2416420c86e30dd60e1c1c18ccd23f64104425457b8cc202f411b905902ce106423d91552376401c32d8285021a47ea11bc67f046e233448d80bd094215ea11bc67f010608dc1d684a1017a450a250c167189908de0b38083046e12841a442378cfe08dc466891b0db2129405e857ba142200c72888de846f059c20c857b09022cbc04186d9094a3bdc33080bd2166176c2518f8909061cd410a89c123e20f5c37186eb0f7e0e2c1c18ff30ab2336411b49c182ce10642bd84810db2128c8ba481da12228443e186a7208d15ee36c84a502ce3bdc33080bd216642442ed8f89090620740048107000a08543088a470dd60e2c1c1857b046e1fc40c38a1121c5207636c84710106059c33080bd094a42cc241841916aa401c32d828d02fa3b9c3dfd09116351b660b38349010515ee33286690af30b3c8a5451f85d61efa086c04100aa04321a4c419233e446205ec6d9017906be0ce8f08817b059c33f83491236244c28f80bd083212940d7451f8cfe0d2448d89130af2059c05e867f083212943e5847922aa0f9c8f18fcd10010d262bc81670a3e20742ed800f069210cc2bd434981060ea41a28283083243b41a481ff06e20c6240ec0830a3e0ea40b38419094a11e4876873587ae0ffc7e6451f82ce15e41418083083219841ad8b6909ea1cd460891c50c22147c8b38ab115e640a4151800b0906453a39ac419094a1f2c23c915507ce45d22bcc5790db3020c330854b255115e60b3867f0af2246c48986d9017b19fc4938921083219841ad8c110bce18446fd810908f6120c05e8be28db3020c20c84a508f6433c0d7c1af08f119be1bc81091d1d18de48e8923122a428c467457b81061064330835b182241ac308848120ca493a2bcc57b094a42447c482170906059c3308c110bce15e431b914b059e19a43f88a110d4e1a3c48c853b121d18de33287f10fee1fbc5088c03129e1abc87986a706620b3c325868f10fa24644878621103a221c39a457982ce15ec2528661182218442f3835b2122128c48e911d15e619941bc81090fe21f0c76d81f50af115ee20c816708f6040c23c8983010618dc0d7d0ed20d63f320b3c08302ce0eb40d784a19f1211ae276854b250d08162248ffe835f020c0b383ad08322fdc83e81af040a44ca0d7c167083206bc1e1c283055313b45b441af82ce020c1d68bf7083237c42248e2d08fe06bc10242a79246232c19488dc840b19842a58cf6835f020c0b390150db21b5480041678cfe081448d8c2d1242244c0b3846b02ce2f2404183a9035e19fc102891b09761064795901b11460f0c59588de849b458c62885df17fe3dfa0b3c1af0cfe081461682391226248448d84bb010624bc451824d09063e242528217124e2b7c40687af09c613940b3816582ca3472126c4d3035e4164041892f02e2081433f8c2d09a210648aa8bf70cc2184c7c185370cb6014c12682a705520e72235c483094a249c2ed868f001e3fbc82f88b88787134c2688f41020620040228b89046240e20d7c67f040a244c466891b124230b40d784a12142202458e8e5f1172184c33f8c2d01060dde2ac90b4835f19fc102891b185a0f0c309867f122624842cc8c2d06ee249c235867f185a134c26881af010511ae3478a610516042c0fa831b0af60c8c00e880b166506be4008bb9171206bc81c43c381061bc41e1420589a61344041867f040a179c36c83c308d60014003916700161ff429d92ac88d7184c10243c3894a46bc35c86bd225a08d42ef420589a613441028483094a0f0c00291d8878719bc10284a508d6128c2418419078642cc57e8287013e021c67a89c105922be48488a3714221a9c83c4afd9de219be10284a509a2120c269907f0012001433790b32122412488e914b0d4e20245148afca0ff0814252848309a6134483f91d9800e459c579800b0ffa453e347893aa0ff081425280830786120c859909116362ee633091d8963734b433487f11422) (ReplayFast.packedGroup 6 0x23fc47c80bd0ec623ec33083c30f7e1fd446a8281103a184442588f720022392425c68f1ba1207604188ff11f202f43b188fb0cc20f0c8f383750dd61b9c40e88f709da212c241885319ee48947178659144e3c6c0ce82e124223ac2429c54b11c9212e276859b0d1e1a9c40488e51452152c334866505920b4c78d88af1cd23dea40ec5e70a762e623fac0bd0cc20f0c0418c1106760a0c308873523cd1efe3b188fb0b36230c8988669139e235434788710cc20dc400d8fe10dd622bc47d85e70c22166c2a091e702763ff239ac10906f20c6a36fc225041d167613e8d4687070f0c05e86610de21b9c523837106ea47b47a28007000a0a043fe869d0705022e045842684cb167413286208db313b43308005000e4a7c2a585208d8700140038f451c3639443fe467f8a8222b233dc187172623aa337c1bb096918d627a89368c2739fc42941078bc6248408389108bc7333c73388b88af723b4269c4d311dd15162768ee489b30e64597837d1cee0f02269c53b11d113463498ed888eb26f40d0804488ab131468143c3817a3bda1dec49517610df65979002846f1074279858f1eda1ac488d40bd8106134426980bd23ce01440028007046e336c036800b0ffa0df45798fe9159d0df626984d1017a001c0028237010619741a4916701ce3d14028806d0ffa1a7466d800b0c563bec70d916504fe37021a4c549069108de05e8c2d010613442698007000a0144330806d06fa2bcc7f483b5046e002a1dac005000e1ff4347805112761fd44e991668707001c002862b1c360b3c6a3437d89a61344002800700a201b43fe8c2d04ea002c83e862b22ce428c70d427580a208de126852081c7155446940bd817a08dc07186f51c11031e24a87f10fde1fe451489ed14e21ebc6248427088a031c2724237817a476c11b89271bfe237c349808311fa125411c84bb04ea1e4c3d4844515c2139405c887f1892046c22a42759bfe237c34984f30c1e284435385970b1e094c0364237817a13cc33084d309a208dc13a8664846f08dc05e84f315b2198404191db0c1e37fc11c84d309a212ec3f887f70fde1fe44f68a1114721d4453887af088a217c0368a7d0dbe42bc0d882530a72163c2ca859708ea418c1c19239088a02c449188bb15c202e445283b506fa233a1dacde31b423474723438391ba238483d911511563e6427180b90ee6151468e4237817a2b64330808323b623ec47f82370cca1fbc4a780831bfe235427986610c1e134c268828110be01b436f90af0362094c457858f0b2a0b4c2cb84751cb20b144e790630162230c1bec09722750dde2e18fc31ba909d629c8a7c846f13cc29c85411d1a22ba05ec0bd0dea3ad205ec0831dfa2b647d28237017a2b641c1837d1dfa42cc3098ad90cc2134c26880830fe228441bb83b514fa13b426c90910d4e3e548df905b04ea3bca1dacefd216614e42a59091076a1a9c7ca91bf1de6416a1dad0b309b10e0e11b8efd15b2178c1bec2750cc908de0418ad911fa23e447d88e5046e0e0c33242378106198426984d10fe228dc1be8b2111ed02f60418efd15b23e941b980bd0c262b6433084d309a20ef43348665059214e41da83c300ae298408582530496250475982371a590f0e29c905f155e0f0c69643bd8af63bf43098ad90cc20dcc42f85e30cf612ec3f78a7106ee11143f889ed0ff21ebc50885390a96424431a905316260ef44648495121e22d46f182d91bde1c343a0463590be41dc4a045e38fe227b470b88f08af70bd40418efd15b219841b984d309a212ec47e887111f223ec00d88ff115e1a3c2a086650fe228a451b8a1118922f8c636849906462e24472857b11ee13b42a58f07253115ee5c98e5f23a1031e09e80c710fd13667c9866523961fba250c0890e1111ce91d88a2886706c425a43bd892a471a13ac66109a613441de827512220df447642758c2614fc13a88ec877b14e433084d309a2150429d83bd06fa417c45643bd8c2623a41bb88b28707198426984d1010623ec29d838287670a046a3438391ee23941bec54b069313b453e427586ee22da05fc4ed0a6d02f632c8473133642ba041c0bd017e020c2a886611b4d04963308a7a81c7096403640bf817a2af404184190aa202fc07191c90dee0d241d683a907063f041d984790902129c7c4827515320c44092837d07450d2605f80bd0dee472407180830aa224bc1de8f8904ea0d241a6828306e219bc76883a2877b02fc05e86f70106038c49790590aa2106423c847b12ca0ef455f84331f8239b2219c41107ce19241e2827700410ef6041892f017a1bdc1b8833b14da1ba41d180210c6a0f12071c0bf010602f42a88abd0832038c1d683a923921bdc1c183b308f212042538f8904ea2a6487e90ef1fc10ece37b906b0fe6103c54c863f04ea178a1c1c0bd06e23f8212fc40f0791038e05f8083017a154412f80e3069317f405e86f70106106476191bb094e3e24251827515321b0a188c3b30d85038e12f80bf010602f42a886f706e21ba437386030ca60d242538f8904ea0cf433783a317120e7c837817101c60f1a12fc0bd239202fe05e84d109a602fc56c8004817f134c26880bd010602fc028824d8bfa154425a40bf817a020c60780be846f07ac40f825e83af21940e88860817f14a40dc8056817b02fc05e84190cc2)) (q (ReplayFast.packedGroup 6 0x235c43188c4903b05f432986570a6514662778e870a3606940ce8f4f07ca011215dc4c317bd08461758ca8840b0a5c10280631252248425d891b170e205c53988ef0576233425d806309da152c8548f9715c2228c25a82e104223c6c0dd42bb80c624a449084bb1336246a102c297040a248c15d87ef0cca19a429c82c9059e0b4c4658987116d0aee031892512321a5425d8abe840b0a5c25d8063040a24ac48e8b87102e28a433286690a72150416482cf05aa22ec27688cf114a2d5c78d8287100d08161028297103a150429c85190576219c1a884bb00c642a47cb8ac50cd21fbc4f4894f14e22af441c4ac589da0d4416482d51e36261c448920d037646e4297498789da0d444f78a7f203e49ac7bd8bc90cb244ca433c3510a7219fc4f78a7f0346407c2768bc9245e49ac89942bb903a14e42a085190976261c15d88c9059e09f433487ef13d2253c41c834110cd0aee34a8b87102e29cc5148669057631824c3d13517be23aa28cc063117a13b428c82df2445146603188f32182234428c8668903b20741a88987097619943f789e9129e29c441c8b8714fe23ac45a82d3157b12ec433864b1447318415f86ce930f207403188f300c6240433287ef14e20d4425d84ed0a9642a47cb8bf51ade1b04170852d047602848dc481d903a12ec33287ef13d2253c41c8b870682232447582cf04fa219e03184ed0a9642a47cb852d096a194c0d88cc10582136c1ae896d23420c6a40ec0632182234447990d90a331fbc4a7827d00c6247c276854b21523e5c29684b50ca606c4160835d0a32238c1a08cc106320c6c79b896d09b6042c652881c8a331a7469942c3811e04744c6413f827e04f41614205852e12ec0318519125624745c38817145210643328541117623c41d6866913de081228cc29710ce12ec27689870832081433487f10fde28e44f48b87119223ac13e8518840b0b3c16a9135040a224a4c3c4a508320d4451186c1075e2f2480d851304762ecc3158e2f02060a1475b486780c60a5c27688672182234413e88f3166a1462433c4a50832018c1a88a230d822f2480d823b0a26406408191328a3313b42a583ad0a32261c6424297852e246c0318929124217a4489869509762e1c8cd8814852f12ec0318297213e24aa269c91911961a543fa429789a62af44888ac50a7e22dc48c8063124a1a5425d90a91aba23741a087f511960a0c16f8cc114de136c14b819510ce0162562c91900c6249434a84bb0cca1fbc55fc9e90d9e29c422282bf0fc12af625d8063157a14ec48b890f170e205c514866914e6245c487869509760aec2224abd80c612ec33287f10fde1fe451b89ed13d229c43d790b710722e1c47c890f18c23cbc05c8e5b157a2324170828309422a5a55ec407059e378c55e85ad24f92af693e818f16d9134e2698419094a244455e88ed158a14fc45b8063124a246434a84bb215227fc55f4ac585aa0b3c4508f2b11952afe25288390d9e40b41ae8abf05be29bc14b8f24957f1294031912d0bbe41c48894abd80c6249425284bb0cca1fc43f78a3713d220e4530cba92059134e25284190976018c53084d30a76245c4878b87102e28a433482d51dea3cac44e4a618976298455e82d5059e2a3441c8b87113e36644644abd894a199c3f887ef146e27a441c8b87205a2ea44874ab186d602e458c4a6180c6247c779891685cb27fc41c421185ca08424e0c4ed0a9a0b947bd865314f926ae924914693372e1c34a926492b31a5460949438b3233ec5c3492f834a145a385c6610e15217e2a68e8890a7225450388be904f06844de47fd800a001c3fe426384c632ba40ec56525351efe2d788268e6b156447840bd82da46f2041cdb111d9018e03180bd01060f0e32e8b3a8107018c7808082821b3fd463540838e6a018c32e808301ce0f0c05e8a47000e043429086550aaa29f239ac6f500c504360028b7b16aa001408683d68c6f23fc47d893b11ed0e0e46e88d911c241ec49d40638706018c31b83d30c1a198427991d70b2a142429b470f811232a236ec86f22923c4a31bc383078602f433090ad0c0e13cc38743bd82f606ea187c995061d018e05e838307861984856860709e60de4371806307a642148eb86dc87070e0c05e83bd01061d8c7d243bd8c6e1efc05e87630cc2020c1c18735216620741de88dd0502217c27683b305a60b5445b88531141217e84891ea877b0e0c05e87630f7e18dc39a881d077a050c2768661017a020c16982d5206622d444f88538a9a27bc4298b56877b42cc24a893b017a1d8c46c90910779214e7448cf70cb249741f88eca903b02f43b18495166e440239ac6370f7e02f43b1866107060f0c1b88c1122d6184440e833b05061cd40038495076a002a40ec0bd0ec6207446482cf0287050c334481d892a2074567884b859e232a40ec68f092a19a43f88a110b3a43ca3fac2cf0b3918de0418383017a1d8c3df86370fea42cc4708281103a13b4330884b0c22473c1d982c905a622ec2a689ef1ef63a2432c925d07e212e4562484b8cc24004478481da23a363a3fac0bd0cc20f0c608833b0506184439a8af28c6f233c16786690fde464c46782cf0cd21fc44f680bd0ec619841e18371182245ac3088af30212401c31b898908f6489423e8ba10cb243e41f390351b360c823dfc3830106) (ReplayFast.packedGroup 6 0x7c175807d01ae01441b7820d02b605b4072808902ae057c1ba81b1062230dc1ae81d500321944295837d0b2a120406acd29175e429441c88170f122d8c5148297058215e43324019802e02ec0d68ad106fe007c175807d01ae01441b7815b02da03941ba8311186e075400c80d4881710a448040d58112055c0af835d008a14b42f3837d078a0fc44d986bf08fa3d24694840b13da0a5c06a8383118623d447f888f1201035e0f881ef04e606b205dc4ed017619841ba8a7c817746d400f82eb00fa10547c580550176035a20ad1b5003e0c4461b81d505d601f47b483c50756011400c81f106fe10544ed836f003645a457990b11fce125470b84c30c31006602880bb0031105600f82eb00fa0dec0b6815b01ca015404a80d781ae0112205c7f1102a1b444948399a18219a2188c1d5003e0bac03e801707160e340f88ad100a247540ad8375089a11240728701062206b427683990807011411d8c58862300fc0d080af1eba0f1214bc8fd1e4e109a0eac01f05d601f400b8277203a2b440da805102da0a5c201803f0466089411881a103aa0e9c8ea815b06de0dd437e844901ca0224057807b1eba12e45d7815f06ba0f1420286330816369c20a831121663842205c35d0c9e163c87a8415216634a4367881710361e243d7840b01aa23fa205cc6509c5100e00f801704ee0bac80e8ad1036a0a5c0228399a3ee02ee175809501750a5e0218411035a035e1d583c4802f0bac00f80171382156403e90131676011406b8277203a0a5c028816d01ca025c28f429788221f542ff83f10c85035e1cc8449089a2d5c4e08b3b008a005c00f82eb0ab201f406b8287012e02ec0028b9919520a5c577840b0faa0df40c383f1100207c45d4832306760e041cb85091766164420190b31f4a12ec372904d147e42ac53b883897672ea419d8323003e1564175807d01ae025c05d800515de061c5cc8399089a2d5c22485e70c22182451f909121023e946b6904d21561c4c4018b9313d245325d4c2eb01ae025c1cd480187260aca06bcb5713822cec02282eb003e1564809807d0732113440085590756016406b480196ae270459d804505d6007c2ac901300fa0e6422689ef0faa035e02a8019100e20043f4800b01ae3e2c0f88dbd0a76018c2f382610ede3f9a59dc55916752d5e4e0839908922d5c03ac09700e92e26378837507412d5e1a882eb152e474c143862a968f025c315485b91fe242c2428a8681af201c40087e900161f3c42d80d695df005c1758ca905720e4c56849c1802e0bac050816f1951147e175827700322b221ccc399002e147c0b6801f05d603ac052855913822bba1ccc399003e15641e4840b008a2cee0cf827315a101d603a862a89af135c03184da876f0fcc259439985d602840e9c16f1989035e348893a81ab2d5c2134075832a0a141a89044802f005c175801f0ab2404c03a8b46802f0bac00f8559202635c400f82eb0ab201f459d80d5052e035c224844d1672005c7e083990572074c299865721fd0e667e0855900fa2ce45cc80c3050e2a5c1db83a7078a103c38040178ab2007c00b87d480fb06dc13781f0802f03545cc8b3b147e1564175801f2026035c224844d07e20fbc00b82870176020403e8a9705660e642ac8323067642245c481f1036e0dec1d287011fc6346a5c4c0b104ee11fc5c44b999732442a59dc5590892035422680b105d6018c59d82b915a20c8c1a8833b1f8209dc1bf83951c1242cc5c48b99875627ba5c4cb99171224544918b0b124d2cee226855905d6007c8098449030e068c5d4832306a20cec7e08bb304de074c59d4bb380c6156405881f1036e2ecc1ba815d1fc242b48599051171331945c4880914e62ee45ef893b163e24225efcb1f120d2ee658f89029767018c59c8fd9081604941e290b307e2190c7d2904d18ca2e2456586369753156406a82eb003e404c06b8b551676074c1ce837517512cee7f88b3a92eb12144ba4ba98736030a5d0c6f70ff52e663f887ef142229c45c48b1f12152e26632912096af3194242890a96ab017c02d826f03e2014c1ce4b4785d6007c66283c9078e05bc1f488579f824024022429785d646e400f829703e20e4c0728b47072a30dc13782770ca60ad40ca833b06462a5c3278f7b0ca2198451f8857167735c459c485786fa12d42f3860908023d9c42b8fa51a5244746328bac852f0bac32982b5032a46e419d90ff152e007c0e982971bce331433081b70a562cec05d837b00a20e942058701078a0fc468d44d980c6135c374429785d6194c87f82b503a605b48dc839716aa0d3c86e8a970c9e3dec61b834d067614241918661036e14ac51f805112ba318c26c90890816424420184bb09aa0a5c7d2929706c60e0a5aac01f01ae06dc028840b07912cee175801f002e47dc654839303e128fe175801f0ab2404c51f87fe9627056c1bd4a3f8c7a0bac2ac8b13122e007c14380bb152e0acc87f892b06460cec66b8b3b036e3f9c20583c9089224048158495147d2cee49589290ab240740f8892504c216a429d8c5b166b179c25a40bb817605b4654429185221e7258dc4ed0a961452589c1a32022488a583c561088e3de257ec0a705d2112c7c380ee8f2b14543ca86490772352a562c3510df61aea55ed2451011266e2b682e72445261e75c88f290cf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb7c3678d0306ba345c0b883a114da1c02187c6151bf609347f38ee30fcd07a60a280170a41051630a8dfb1c360b3c0a286151bf619a43f78a7115c209342618fe6828b386c30a8dfb0cd209f400280070fe228e400a8b3900a21fac0a282eb06460a7414f8187011207a41c980e4828b001c00283d9100e0c3c3f582eb1c3605143e786151bf609347f386690fde27a400a80510efa2a44394893f0fc60c6418d91410ed6258c10780451c46251406b8559001e105c8af4729849a3f9c30a8dfb0cd21fbc00380050fd60bac3be8a9100161f140a287cf0bce1ca475185e906c6193c3fe87e318ae2dec8a0831a8f8b253c30a8ab11bf51df60028007028a1f3c30a8dfb049a3f9c33487ef13d20d743be84c7188e1b4434a85e70ffa2a8c5da800a8efb09341ae86151bf63f9c33487ef13d2150c394c24d1fce09f43e286950ffa18546fd86690fde253c00280070efa179c63f87290fa217c45dacd1b1d451f1630a87171bf50f6630a8dfb049a3f9c33487ef13d21a343e2824d1fce18546fd86690fde27a400380051ce60c3c3f582eb000e001400a805106320f64107876b84e608940f443d98ae2001c002830f1c3605143e7824d1fce0c6411e83d907a20a8c10186151bf6001c002876b09ae3efa3b5c27d0cd21fbc4f4894f0d1a00ec3f88a1119121df44098fe913e21aac2cb832f0b1a25542f38f34861f00140038e1b028a1f3c30a8dfb049a3f9c33487ef129e27a43f88a3914221df432b827b0ca61dac146830f02062ed43468a4b00760da426b84c316a2031c2f38ea30e46204c85891270ff92ed60038005100e2a8c0058b7b169e1ff25bdc99523391dae1268fe7000e00141ae8a4b0d1a1a5440387fd03be34ec409838b0ed61564290430f84f6196400280071c3605143e786151bf609347f386690ff21ebc3f7894f13d21fc4508828d061e2bcc3468c890076135c23d848309860ed652584e506d221fa187c31d0cb2195c3518aa3061e08144ca8bb50d810c3e32986590cae0c3c5bd41458c2a37ec1268fe70cd21fbc4a789e9000e001400a8b3908b61a5c25f8a0d0d960d74124827d007638643f183b50fd60bac6a5880706820514548831b0016194c7514145828a043c09380e49a9712fc34b87f90f5e1fc450884891912336e43f84e4876b18546fd8bed0cd1093602883b5140609348584ae5890a36721dac6151bf61994028806310ee001c00287f10cc201b43fe869b049a002c1da88070c56356470d43b58c2a37ec24483b4849b09dc12686f70aa617f491b4a2d8cb22b92501c6151bf6014429c853b22ce13b433085328ee3154c0a042bf941a0afc669476b800e001400a805103e207b416482df05d6061c70d87eb04fa2e9a361ccd30992362230ac5210c2a19742aa86f5141e3bec70d876b22c918562908007000a1b0c32f85550c291dae13e8007000a197c1a487e90d86002c028806300da21dc6a587fc8ebb123456946c399b601440038005002a1d743618aad1c351d762b48a028d8714843618fe70eba0c2c43b8007000a204c41a87eb090a000a3aec65f0a420dfe223837e8d8745941658fe70dfe001c00287e306c61b0c32f84870fd6277405b876b0ee228e43cb8cd30f9e2a8c579884f145a459a361c65f000e00144099165059609f414786ff145a153c6d387e90d06063417787eb174e1b0c3ae4d4b8d363702421cb0710852b961b8831a8fcf19a433285390592001c002801500a20b4c3f3901d03de002c57282cf1c3534ce2a584b4857f0afc3ce4d1b8c9e001c002868d0d32201c3f18d1b1a4b00fc1018f6c9a371944002800709ae1fd43468697100e3ef43e747dd8dfa1f72688cb510bce130c002800700a212d429c86651ce21fbc4098a7120ce2b843f54d038d1a0014003877d20de01444098fe9127642c468186cf188e0da4688866905920b4c80e87e69a231a343f88a29142231247b590270d55340e0038005102e20545148a110cca3dc471f87fc971f2e3c3344a5b920212544954a3f947e09443008a5a99f720b45628c51076d33de7ee839c99d7197c2768cc9199f3d942994ccd8ca6193c16f8f7a998b194c32880a71e05032e24280cb0cd132361a885cd0dfa1aea635c3ef056e3fd421c84b298bb022405284271201285650a866698b70b7c8bc4c5990ea018c4464c4d9c8a47d2616c59718dd30465f5889c981f07dc1804bdf898631725dcc4f5200e303c8434bb39a2224aa5d4c92b2086357249bc655083a24dc94f4b57902e2d8c6c34b4b83622cd259dcc8b14952bbe675892a958f240c485859f12092ab632f854f13a928fe1288aac945b197c66185ff0691270614380f921a126ce01a80d2911f122422e44b99f4612e418d48018d2a1a5c4824633851237f230cd0e7008915e61478b1d117a0bcc32f8579124a14f470286fb191a24aa2bcc37f11e514ae225841b1e75147e2d58f6089730a2c5634415831a14f42d48e4486ff1bfc516437d86a21b02188cc651216121447f41ad8cbe2d2a0adc3f52119055e95183d681ab057426b40bba36a455a00cc01f07921124188801f05d601f400b80bb01ae01440b6801904e62b4411883a68033007c175807d002e02ec06b805102b605b4072808902ae057c1ba836f03620c4461b835d03aa006432a84f316f6035200cc0170176) (q (ReplayFast.packedGroup 6 0x1bf437882bf06a2016416f859703c6194432991b9199a0ac40449211030e08cc14bc195019611fc23d83e7245642a41fe8cf5008a00144e08ab48197032c4518297121225e45f540cb9bd6032a6d3cda70cd22c2c6f7c2d5114137ae3d9897d14e21fdc6f540cb9a52032c3f78a71245a2534570889c819737bc3d58d291b4e032c4a687851be329c49164def963a29cc514922d129a369a065cda709fa253461b8907019622821e0c53b120d078e1a882df03c60f0415991d3050e2ad21e0c1e3128a026c8cb83c09bd748b46f3cb0b1b4f358433443c183c6251404d835105be0ac40ca8ab483c7078c37e86f106a2016416f83c11b66352e2768f7a96932d2445343c198a2480c2ef41e38dfa1bc42e48db300860f0402f85c90c6a083c2eb83ed07ce0fc40208059057e114c35886fd0de20d4416f8597152e0ac49088e8b1a96369c0f183ca8783016415f85d70b920fb41f383f10086010422986f10d621bf42cb83c11bcd36ce32b8285050e36ca6f3c2bf05be008c809807d041e369c32b91469b4f0d4454b82b1242202ac0c3831f00f644cc645857b16b223a215fc65f0aae36f202cc2df00b2077c1f883f31b4e0afc1a88dd980ae0ac26dec6fb141d36862f489208ee3240c4828b93120d0afe02c81df07e20fcc6d389ef07ce0b7c2cb8da106460cec02a81b5032a13d415a8b17030a07ac2ed85810ee23c7c4b59133057e156425a41eb8aa609dc0f54da7813e106c22042bf9e92322c2bd86650fe21fbc50889e914e21aa448582bf1255368602c82df05661866158809f00af065402ac05500ad077e16f8d171f82186202cc6570ca60a14143929f0a9a154c14382850ca6196432b81df0bb6432402bc05900ae00120efc287050a077a6a5c05d1e1605c41ce4c8b9252228c48488df0992322c70c4d3b9e921fc43f78a1113d21a9c7c64a9b8afe14b23b8c6510a6d0fde22b8442858f13cc49485f507ee0b1c2cb85bd0b7e32fc495877111c6335c54d8d3b0fe2284443186a90d4e23441918a5b04ee1fec16f839f1a2e05ac78586531d3d2a6e16a90c1114e05bc7e087fa8ee30b1c1fb8929153634ec3b888f29537154c2fa82770c8e10142df8fa70b7a24ac65f859709e61fc43f787f91422253c3d78c6f121a040c6a58a9b0b0e35ec0ea9023063a0d746c04d4b925631bc48689b91a96120c52d841908fd352e4958c6f121a1a9c7a684810976138a69dc669125120a657b8c6e8fff194c6d343f78dfa24a416385970b7632fc6a5865311e60fdc3f886690ee30b548608017114d0fde2a982771b3624ac4f68a1118de24341fb890114b6109c35386af0112335c19190ff02060c7c468881f15a232721fbc55304ee366c8d988a705aa02dc33487ef129e0fdc87f88d11a762c3a1fbc089014e027409988d11b021ffc414835d0762238a163c5530bea13cc2968771036209dc2fa85530c86366c27989290ca616341fb8e1f03aa229c16a80b70cd21fbc4a78a71058e0b1458f835d050224348bf88e29b3717d427985bf0c860f842c64d8981fa11fa6b6c48d12e5352e2a98da69a7706c43b84d2592a219aa68dcc9d12f235ba688c6010bfe0012681d091220212244334ce189e617fc37b86610e162c941fe90971f7626c2641c4f31ce931ee2798cfe9897240c29e88b0986f23dc29d88fa976b088c13c4b7b93fe386259cc1730375275e50689d719a52bce7c48f2a956314242ca4a919f1246b2501c6cb04921b3a4cac2e106a20e82409c5632441201e27785c30ffb1ae428a87eb87de2a023f4c85d10c2221461b886c8fcf164c2c783ff07a91f8e61f84311f511f3e1418347063e079c01f8043045212cc3e5477d887610f41f88530821b1bec1a386bd0efa043403187c5894a0c2a3bec3470d761af41f98615050600243b58daf008a3a2c03b8f808ed700fc09a8eac821b0d1c35d86bd07e618541418ecf045230fc022810d026a05d4756472985060d1c7d58f248e1b348493646d988461e14315c9e90efe20aa30ac283068e1aec35e89db047617640958ff5033a079a290c23b0a1e44da20bc5a918dd09d61ab86ba802b23a42cc88ea800f320c47b4005800a459c00a86d91fcd0016003800500a200547f3806d0ffa09d40058a030c2a37ec20b8deb0cd509d600a82751fcd0e3629f8c668547169c1978956828b169433e4015828a18546fd801515e61f9c34681dc828b386c0a2833b1e2e18546fd801515e61f9c3f789e91a21051600380050fc60d8c30a8dfb002a2bcc3f387ef13d2338200ac005000e18ac70d814522ca00543f4818d0c2a37646fd40af85420a7408f822100c1005639487fd000a0a8c290814522ca18546fd80070c56386c36280151672024c3f183410fba388c4ed800b0906150460b87cf132a12942558387071a204c05780e50e1a1faa394c521028a459430a8dfb000a001c3158e1b18f635da290c0510bce12d439487fd0bd21482394c5e7028a459430a8dfb000a001c3158e1b1aee1fc436284f320c6194413e809309ae1f8c6928fbd10ee1a5c3ce4521a16215442904417828a459430a82d31bf50f662e184ef1c790e4e330830f8a9a312a126c69b1ba107a62648118828b09347f384c3000e00140a2830f0fc629fc3f4828f1e2e0cec0f486151bf609347f3862b15e61f9c3f789e90d1a) (ReplayFast.packedGroup 6 0x5e637c81790ab62a7c52843b990a623520bcc55b0df205e431883b90cba1b941c28682877305e413b83b90ab616f42ea8963187e05e431884830df23bfc55682c91a520e1417786b7175e1dac31d891709ba240231dcbaf1b9a22541b184331cfd05fe25a852d02fe06ea0bcc65f24e605e2302c00509ae18144d34181825618ec18d8181041d137656d88d082f3197c0bc86f90d02156c52881310256175461f89630b7a1cb424184dd074611443f58cf9096a13d480247eb86ba179c2fe8d111a520dbc5d7876b1962346a26ec6810d0613743f5865509ea2e9402a47eb8cb6107c66744dd8cae14cc296825b09b905e62ad85d5187e258c1dc872d14a225e40bc476b9f72236c34f890482f33fd43b581791745156e32f86f90d721aec50086f90d060e3c90543b98df2156c2e683b90fd6193c341838f0d751fae2e6855b0df21ff2324c7eb0d710ee62e6855b0df219241dc8ab915010ee62e6855b0df2192432786810d721aec9058137245201141dc8231185d2c5632e86f516293c0e141834707120c7c03b81270e513c06373837500093bde2ae925e9de7190c1ca863e9c3f22d42cf88b298d70fcc3968e1e86ef170c277882506ee31aa667cccf0a590596272816509c503fe07f8054876f1af41db86ba9cd30d647344c798df60d446ad8ac51b5e172c63c4d3d9a7a130c03188d0972b02dc1688ae1172a361a758d23d169d39367588e4c9de313c490e4097812e0152773c41f23f93ae60af84d68f2b1e5425e89068f2b018c817452585c63ae20f2c55b0cbe13b45358b1b147a0ee43ca863f0a6607941158525034d2d862768b6098d731ac3604ebf9f3a25e614289788a33025c75f40018c2a170c78289db000204dc28c4ee581360152767c5d9125d3b2e20f8bdc9d9348441594ec38802135a75fc19d00a93ade5ca8bea80f30ae41588079050a0152127c3a1074e093c13c4c79826a0b8c9038c791959393627785c313b61ae409b804504623932758c5c90d72265c1f783d89d5715842014ea389ea14ca1ffcec907fe163a504ce3514123a7e14580548a4b00248fb85250a2d17e62fc85fb00092f062a48bc1172d346e68d88d09d3b14ec3844e9585060c7a73fc2811d2a349a606cc0d101139de2c783ff0b2539d62c7859507ce0f52619c6e30dca30cc0af800481d7112c17480a501d539ce17789f89ce31214486498785da261a736c4f3193125be4b78ebe9cd3314435d4e678aae396632f8e9c9ca319749414e4781ce208c2584e3f96e2226a71ecfa70df63f2a70fc31b222604ac0224e1b813a0152574c43b087a0ea47168ae89c2309f493a4e05898e441a6ffc98300a937f62768aa50a2e0fc478c4dfb825e05c26d6c20b1b592f2e2448bcb18dd37ae20d80550caa059e1d681669bbb145c28a81a5075e01126a5c8a70bd2227a61dd29500092d1e11981a8967715346a54ad58cb22b5254dc4f30c0e2ac40364a27a29a24921e0c3c112050a5e2798a9a80f7184c14b905700b2289c4bc85c50086010482b84f31d5a02ac03d8eaa944f0a5c82b807505be25e41588ddd046617921dfc6a712550a5e2ab865f0c2613cc03a805905be165c1a78fc10e5a0cec1f38297077e26bc20e8c3b144d0a5e32f8557141e0cec19186f51e920c446948297114a24ac8918b3a852f0a5c4048a730a5a179c5d68d6e8c2713cc03a80590b2e005c065805706463f04396833b07ce184c32f8557141e1bd45a38c99062223c46948297175a2af25a3c5570cbe13cc1df8937135d184e02b833b0646005c03a80cb1d0e165c30988f10b2e018c66b86a9101228a411b88ee8c270cec191801711de08dc3f88a1111e20a5e63886a880af0a5c04b84f305be184c30480568c270a5c04b84f305be2d1c02bc0570c26376632982b0968f0a5c04b82df0c1616040028b470ca637625a3c09709e62d1c6f58659219137ae02a81b5030933461b78318999b18241cdc60b000907960f28cd0852f0b7c1cd829683b314b40ec853681b70dbc00240cb808200fc1a780a1203e179203ac3510196036c03a85c9128a172c0508f9d23a625e206dc35105be09dc37e8a510ff604c48c6407585be0d4406d86f100ea0acc8dc8db280eb032c02c80a100e908de2bd866481b7016406d835100c620b41f984b3026a407c62840db81960d4416f82370a9a3144666828314ba0fcc42b804504e60e9c1cf80db02da3c2c0299184999b0b7c0658351152e0ac45a3c09700ad2ad632b84f510432d1c54b4237819608dc11981a31042177a11bc35105be0ae40508a5d07e6011413981f301b60e9a065c35105be032c11b8287152e0ac404d8233008a20861f98a5c846f0d4411b8297a3a6015211bc0cb00b23f7c52e41e385aa229a065c6f1057e01640f1854d0dfa0d4416f8597052e08dc69488210196061c53782b1191609ec5a48da71a562c0a410cd290a9a0ae415981d90cae0a0c6458b491b4e34ac3f789e910421b2a065c089019508de14b81e30d621bf415f83510d46016416f823705720ac4908865908f6466410242378a9a08cc0ca82371383107402a42378d621a8c4e084792456161c2bf82371569270610284f30cb625e61438054852f1bc415f81e30ab2008c2a686b10dfa0d4402c82df0b2e1944329852723720ac48c280892422061c14b41e38d62))) (q (q (ReplayFast.packedGroup 6 0x170c6ff830900aa1cb409a841d08d90d1674381030b8e17141a28c971b5a161c28789c10901143e2e38c970b023a1c08185c5068a36b41418255198200149318a7f1fea2ce428784b4992f13bc92a916e861342f4184410b8216015263cc2891d3d1ca664b8004801709f4465872904f60d441588187152e2484360859718f22d64005891098f3248400589110a7e01d445b400b833a08ec04d800a8e5309ec13e88cb06a20ac454b872905022372394c4830112248404f88fb170a109c16982d513da22dc45087f114fe005c11b409f826a30fc252809f044a1ca263bc34100de1aec613c3f307420e7c098822f0089309629f8b04953713cc41f8a9a95530d4403a86ba824b181c0924743905a0fcc35d440991da112447d80c5184e1fc43f787f913da29c43d78455184a018c48384bd090a18e421384e51552102408d81690e861e0a612c8ed089223ec61387ef14e2115461287f90f5e253c4f487f113da28dc63b80c5124a40bc70c88dd18f2232c13e8de30846124c6588781910221fc3c04cb186d231fc3684c798106248400b82e105063a0445b8a97030e02240508b8509061f2c2cb823b1cde2442613c8ed0106309c4904c7791da1124041892118ee018c4fc87f1184d31de476844901d6248c47d80831242249481780c7184f19a4612c08312420b4c16788b7002e232a063c7ef018e27a45014bdf814a20b41708fb51eee30fa5e1c4ed0a9a01d47444bb982de3c3a57ec11d02461392295c05910bd053e3e289f51c9903ae49186911e7a018c48340c3814a0ba4225802515fa2f0c075814f0a56030c75d8287075e3a6c90982b48a5703ac174844b1786053c29580c2976331e47d94b2d85de309a57fc8150d9d051e35e84af1b5d020e04182ef1761020e57f902f165a27b43d487850f12020c49280c511f6051c37d8922828f29c463089e90d1a312424a8a4b140613940a3887e965b0bbc5968bb1908e23b2025c04b0be12cb604186fb1246385c47d43b589861e144f6878913d21ea46248c4707692bfe37a8082954309f46e94a9d8cbe13cc3038aff00da1654296817b105d295e1b883a093f323ec4838d6d124526ae52b829c90670d3c1ce47b182be29f2298c4191f1210ec21e901b075214c2173c09f00a9035e05580a900c61f142ab82f105f6111c01180d7155a0b9c80990910f620c8c47988f10d5211bc40147b180aa0a1c61246718cae309441940d781560bec32f8557088e0bc401182ed01ae06c493980631b16111c4608671088e0b3444b4671888e225c5968b63102e4af206bcea301ad19be68884b48617197c29942fb85da0042178c44b05e20042055c0ab256202a40ab806306161f1447890910f6247ac472428b85f624fa0abc65f24e502ae32f92730156018c18580a90f8a055c63b88e082af2ebc337909123d6430a055c5570cbe018c556828b106626ac14580ab00c627e423e8fdf0ce102ae2ab865f00c6055c02080ab0ce127e61458063242219c6556865f1b6619c2145c0a9155a4244031830b0f8a27e45568063061602a414588db11ba2364470907b0bd22f7a145c28b00120a1c54e8ead011202a4556909100c60c2c3e28aa10f1229cc9168bb1177231de452904324752ee640a8a1106c64244353909319712ec61b1893f002632ac8df84269543202440b8839127e410c7b58caa953b02a40318aad06161f14191866fa12219bc4fcc8e31256296c5d8466f898620e440b881514e6284486390ab24762292145c2e70086067c14582871f824152145c03f008602ac42b40dd80be19ba054c0dd051612a44b1848302f202a4031830b0f8a2a8454e86fb140208bc64a893105c62ebc5dc8baf13f12ee647d88a11b22232a4fccb830126422c46c88ab1b8222fa498c3a7073e054476840dd851612a44b180a90cbe018c18592b112622a7437d89f9140208bc0d683a701ba3ddc83a4931a562018c054830b05e20ba483a47b18502234a3bbd02f1ab90a2e145841d0152018c1858a9d0df61af452e83231402265c1f883ed08fe03c464a8f6f11e62ebc46987c50e4e1ddc3d8428b8152018c18586fb192a2974145855520e90a2e0bc80a90cbe20cc145806306162a7437d86bd140224c48a34b83923e234449289171b8222f2498c05d24922e0a419c4f500a919c602a82e712610a2e54e81790cbe0f9c0ab85490bbe08d437d86bc82af478c5dc8156815302a437d8daa8133026402a40a990660434252841902f2018c658844b0ce231dc64291191c5a42a475284db1d060a2c0548ea11a3600fc18e8bdd041d0a2e25280090515346e0548ea123b931de252841918ed32c62528419087631de80d810b1e5a0152617c53d1b3e13ea4c1c8c90d2a23423e2cc2f00c642e4073841921023cb43e2805505171064031810b0516260c75290a909b63a0c81a483380c61f140738db70d7a112c7d1883318ed30be3b58adb15ca183a0d6c2f103592e9644f8eb723c12e8e7658cea8c1f33c4307891c95cb1bb40378ab306e20fcc71e4adb9002247c34d890c950324044868a81114d183e34d890a8c1b18343078004950309f457249a79ce22402429c4f120151fae39980d08df312fc47a465d808600fc25991888c7747cc48041798a9e05e231ac8db116a2e5444f455b831a2b92043c08700a9137620d863500a9) (ReplayFast.packedGroup 6 0x3e426d9c063217136ae29f85009b133a1c6ee4d6b897a2f2a69fc2e70881301e6038eec99e706941d58f9c99272f8c40189e91b7d31ee3768c9297f7043c32d49b39366109a5dcc68d1c492ec60bc8bb095e741a49374ab180c6495a54dc06323452a4620c8a90846f198c11b4a7d8c0e2a6a4e7c2811c6d01ee556807a938704147694937938243b20c2c285030921362fa8c7a906738f495c441b88322bca07ccf330151015607c8054820b041402a4095812a0152042c08500a901fe03f8054821f106c02a407780ee0152004c009021d207616f88328f9312f44854613918a288446b44eb8106228226dcc790cb5000e2468002868b03fc18d428d8ac2111c1d68021078d0a1e17186f5049d06160ce8184825f31c4353408181020152080c84d00a9027649588e111762e54452409b81360274277865f0a922fec1718f1b00a9026e1468063013a01847438597013624a446f84c31c3220545088f6b11fa37d482c409b813a018c2e185bb00c2143c2cb84ef0136249406586a7101228a433286690a72150416492231179032e031809d1d0e170c2418a5b083241640538fd30a26270c21e409b813a018c2e185bb00c2143c2e38e870b2e13bc04d80cb185627c419188d508323e2482c8cc521f2432453e40cba22a0b543098894813702742e185bb1d0e0d1416482d505a6032c04e80630b86018428784db0cca14e478d809b1dc2200a04dc09d00c6170c030850f1d0e165c35486a70646120c02a8101050e026c097813889b7165c3f887ef142227a435483651c320c8c702885d00ae21821a2c59700c6170c2dd80610a1e19a43f88a110d4e120c3f7894f13d230ac191809d1d0e13bc140836316f624fc1608c7f03620d1482c8cc521f214ca1a2c67713e221c4702428d80c602742e185bb00c224ac49388e117720b5416988a50c2622ea04ec0630b860184146809d21ad0a3627784eb0832171c0308f8900c63a1c32f85490cb62ac440e828d020243146c484da813b170c27585c700c23e240318e870b2e02740518aab11a60d1489a87c8868b24a426183448f9319a44e78e06813b018c03085c30b76143c74381130b2e027484d90db012644fc68a8869117e22ac4288c2b0fe21fbc1978a1113d21a9c6238f3f1bed02762e384eb1f1201842e285c309de1f2404e881d032e06d45528185075a161c22b9128813b171c2758f8908323a1c02a809d088238cc21e44eb8b86018c030859709d60c24287892b2086448c3678b9122090c2618488e314b624044538a4d11a10c262878937092a130c184493789861a9c40687af100627a440483091a7e33ca275c4eb00c224dc578d2b100c6436a49bc93700c22bc253eca7d15630f4c3048ab10a652bc60319074926f13ac03185c300c2143c57889371256238413f9043224635aa6c4ce871b1215fc66449378b86018c030850f0b2e45cc4048789205624dc47e865f241e239249bc5970b860184031850f22e6200c4f4893711be386403190609b233a3439449378b2e170c03080630a1e17142e387c909de197c49b865b04f647aa578c8cd0cbe483c46044eb80c6170c2dd80611d0e044c2cb8af11196234446788bf11863dac24a89f11012200c4068a2913d21ebc33283650c3e0b5449f887f0c3a13aa578c0630b86018457888e112560b3c5dcd04316f52bc603180610b2e2bc447188d5059e27c2578c597059e273a065c2d3116e0b5406588a08d5f040402a450fa47e335c4704345924e2334494834511bd0c2646a88c3120218ec184434586c60c26194929680c3018428780e680c3018c18484bb0b8a165c030850f068a24a447e8f6b0d1a200c4f4806312521b3c1ae841d98f245fa1a2c50f00c2018c2e185bb0e020d1418484bb0b8e3a1c2e2859709de2ee43578af1252e1072578c0630976165c57890c10d1a1b3c40a8a111ed52bc608183231b5a018c6c8815f15e2498c26d46af9d0e040c1ae86af1b230c8c68dcc7906351abe27785bb0b8a3a1c2e38345061212ec2e180630e0201842878bb90b2e1abc4048803101a28a44f487af1b22232c468868d092a199468d86ca8d5f255c52d86ae9b2313bc2dd85c51d0e171c1a283090976170c031870100c2143c5dc81130b2e12ec6d58957100620344f487af1b2136ae03183989b232bac34686cb1406364433b84e51b3f20dc43f4d91892a199468dc61d09c52ee608180630b2e23ec46189010d1a2ee468d835d1b22255c4048803145227a436585e70b2a08241ae8aeb11323e9c00d816f04f20e8a6c8c10306460c7418d82090cb2006c23f827902620e8a68dc06312021a3436788171452006c8368c978a8222ba5edc34b1fca26e25dcc5970b0e31e4190831f06ba0c8c94b450f86123a1c08185c70a1d01861a285c30b760c2474381030b8e248c493806111fe143e20c8f8908fe3a942c38c791d720c82030c0631256233c25d81130a1e0b3c33487f10fde1fe451c89e9129e1ebc7978bdb0906124c44482f502262ee410f80609773233c167827d24ee0a840448bb897b709f427284e3027e347410f8e1110fd143e25d80631256044c13e82cf060a19a445287f10fde1fe451c89e9129e1ebc14f8f2f01122ee424184e5027e21fa236cf4100a90c2674381030b8a0c247d38dac883b43043348a5b17b50c26743810318f2)) (q (ReplayFast.packedGroup 6 0x17d42c74b979dca021a577c4f90cc60b1c6874985930a095423d847f15930ff4002498582122612553c6950bd23c8a4dac2e1136928f6652831c929b25e415946db81ce197c36d439b8696347c842810907351c86085847e887331e41544357987e0d5c21c464189e20b9a21ccc3f034a37d461f843923d20b9a302c5ad129900de02185d7006d15a607380cc89c306840f6444b86460ca418c80cc880b0b2c168889285fb202440b8c470e4504f625e84890fe21fbc3fc8a1114e21ebc35582210f36111457e84e523021e7422f813d16020bf47fd41e58922321a055c6a3193607ec95084050dfe0794617844b0155079635181fb2542101406b8c9b0d4607ec95081e50bfa34442a7865f13aa024c39080cc880b1a8c0fd92a10cbe326c2a78ac713aa38dc13e81e50bfa2bbc2f387c50f3a205477641e599361a8c0fd92a10dfe07942028c9b0d4607ec75692a08897112c51e44058d462bbc64d81fb2542153c32f8405185e138435181fb2542326c5f48e7101560c4455341e599361a8c0fd92a10a9e165c379863f0c0a15a40f246058de6197c72883f9186515a664d86a303f64a842a7865f0ad210164ea8e3683f71a8c64d84050bfa2bbc36b85e703f60174787864102763b4435187f10fde181450889e9158e24fc5a28ed306ba0da47848e6f191238da202c1fb1e1e326c2cb86a315922bbc03186f71d422b1c794863f0976122470e84051b2619a2564c1fb0d461b145648ac71e260dbc7848eba959307ec02e8f0f0d46326c30286418cd2387416a8c2f03aa1382302c4bf0d1a1fbc51489e918923bfa0fdcf0f1936165c3518d110c822bbc75b8ed303f600147448e3709c20cec2078b731f1e190c302838b1e6d07ee64d8d110b2e3c3c351864115de07ec56382710c8610145e987ab145219a41648e1d05aa06dc6178ac909c1190637b8b970c813ade3628eb683f7018c0fd8f139da63ade3518aef09863a245bd8e3709c2387416a8017185d07ee2cb8c9b1e1e34440fd836d000a13842078eb716e507ee03181fb1d7738dc744c6a3059e1b5c5778ed1098619a43f78a2913d237dc6248eba83f7165c64d8f0f1a220a0c19d89410632040c0fd805f09c23e3c2078e891e6d07ee00284d704e207ec947864307d60112787cc9b0aa21382784c10912813bfe7688c471d753b862468adc9da7236c2cf88d89da316cc2d2890e9d77280c7374eb78716190a302cc9b04ee165c321856b09c115a630286a31d6e15a45774eb7865209fc17a86a300c62b1c4f288090ed61c9a2b4c4c30ad21a8c24480d7158d15a664d85690652165c5d685e70dfe3ca2302c60519353ab61778efe8c0b1bfc77f82e30b2e153c32f80930bfa2e5c7e286049d472e4462f47218d46326c5a18aef016e387432f854f13aa38dc1b789c31d4613d40d8852d161e179c5b18720936702344d940ab80c62ab407380ab1d4b024c0664ea186ea3f82320cd11000a09c432041eb832a07aa74fc3eb08253a2613b86429cdf387c48785b524f9387e2d3859f24f538767378e1f1c3a0b4c95044cf899e3d4a70ece6f1c3a424441a84e09ce323e42cf88f689c313844754e6f9176387484882d3254220d44784e3d8dfe3bfa71bd271118d387670e88bb05a2229270ece1f05a230be44f859f1139309614082d318492e5e37b85fd0c7e0fe43b14b738aa2103c31f4b438dee17f41b8899c906f12fc5bd478f9012200c51489e90cd21b3c25f89088ecb1fc43cd81e88e970b3c13e803a8e6f154c13b868b9af6190a0dfcbaf1ba1038e79087a8819b038c32f80cd0d16283a066cc2f11aa39bc44a910d168621a445f8baf011a0b3457687850f1e253c5388737140a2c3c73e80cf019a38445f781bf0e951a2e737910d185e235437d86f511c220dc47141e583ca153c61788d51686197c4ea86ff1c3a22fc3458b9716e60bbc44a87651c2107960f28c2f11a62d0c226889511aa153c32f89d5117e2bb43c78a0524e638da0f2cc2f11a62d0c226889511aa153c32f89d5117e2bb43c488090dfe05e46ff88e103ca165c8b94c2f985e39c471e8e6f0042234c741c549088e390a71ec65f1c7a23741bf88d29c7b39c446c8e3d11562dcc29e88e10b5237fc5a18b6a9cff15542974e6fa562234a720c2f10c7a030a71ec2e31cdd2d0e71e88d51c822d0c46e854f1ce7197c37f86809c83111c4694b439c7a23545a188e1185f1bec5f488d2968739cc71e88d50912235c20c88d31156185c71e88d50906111c4238e41087a0b2417188d91686022445f8baf16e630ba739ce3d11aa39c61768e6f908e234a726c173034d38f6210848520f603e446b4035885200d406749d9960e276271bcb731c21389625e848d1622105a703c44d1ce536ce22586868ed736cc3b54dff91c2143c0318c70990b15640924aab831e327a007cd2b2112129420c869911ba1b1485c8aab001e321489983d11bfe310e2529072801f129446e90b91bfe0df436086b9001e381c45f91a50646310c5008395030e0ea41d7802303e62dca6ffc5970136306446c4aab9a56422425286c5217237fc55588d29c0f1b041c886b89bff129420c80a3226625147cd4df794e211526fac979056d374e08f82991f213426684819d021d373610f8502906f3184790879282d320dc0b44db7898e20dc27247738ee6) (ReplayFast.packedGroup 6 0x1e3433985690ac2159c37d8ab30d6e0d0495c8807029e176411d835d090604c40018d290da6093c40b82ef0f122d8c21188c313ba22623c6c5691d4919ce2b4857981ce3a922b4c561021a15a48a980a88ad313b42b08ecf1d560d642b4897905620adc7728ff50d7a19cc77345698ac23b3c0ce8eab06b225e47728a648acf23cc4ea85610ace09642b486fb100d15a64ea88f30ac2159c12c84ef0ad2145c0c38515075613ac45e892b14b61e34468883b0af2229c16b8a4f019a039c3f3457984b213ac2b084ef0a2a0eac2bc87e68f7727044d7478d91e627542b3825909d6240427785610ad214541d58517034a01140ce8ee512f224ac3bb8a5b08461e2440486ab064629922b4c8f313aa159c12c84eb0b2e170c04d892b1e922af452045678f7605e449588f3117a159c41a84470596229c4808a5b04fa02345b8878d1a520ca42b445678ace39ca4eac8f30aaa197c45e891713aa23440c689fb106a381c57489251256296c3bb853d0b522daa4fdc65f117a245c4ea88d1031a23cc45382d713f605e41bf892b120209f403949fb917a275446888a705ae245c0c6825913f63ebc07c8a8093f7096449288bd13aa234416b891711e624ac42c80cd13f6211c5f4838707220ec412c84f311e6155432f8cce93f724040738e251219275648b88f30cbe155429282e313aa24ac42389250eee16a452d8abd0d4d26b65588c311f111dde3bb8cd69297033428783291c95210e080820b100b25746d647bb955a23423bbc0e71e9118f62468c928af3198c073863d15e1096613688d104b2200c3e2880489d72c1c420828c84db0964405801d123e249406187c504da3c8c48b426d91e6197c90b828d0cbe485c453826d04b220245398d2915c109b63bb8abd04b30964480830904da23cc146c84305da0a32136c91f124a0964136892b0b36030c48b8417121a035c45e853d09f61ecc4d489ac86134ac4479426d920230cc13642a78df60b8c1a8839f074e054476a817084db197c05487c50df62ba464a8a0f114e22f44688d2904fa35bc5c1879909da308c29981b12271096648f8c3304b209b4492891f0842269c1848917130e0a9c276865f0842426c7658cce8613197c4798987117a0a9c4688e5f0f7627ec7039234854f197c6de426d924a3d1c4954259923e24947a387768187030c00182a709d61a8c12c90cb0cbe1f14176884714b60efc48088091ad61e24486842701ce035c0448b9910820c22061c0c3054e179c03184eb00061f14136894a84b313ac12c826d8d46179c664909084b3096427586a3054e197c00180c30bce1f145938063123e2cc442384470ece2ba417185db07ea379484d857904da20246344b3180c6296c07383bf17b20332593c4eb054e000c06185e70f8a252e6b5890d162a1bd412880cd17d236c44628c6511ea293444d47678cbe1d9c759435b80be016c26b835a89d7000c275877780c602a449544eb8bce030c32f84eb0eee252c63d815f09ae017c9248ff109ea3bec0dd47779afe197c12c800301861f1448f898707ea22f42cc853d154236f446844eb8bce33242754767888e3ffc1d6810f02e62a92275c91d0f92000c49580c3054e1f1427586f517d113ae32f88ff062213ac298c251119d13ae1478b711bd2483c45242fd8b361d9a153c003054e3bec47942a78bce3324557800301861f14479825100290a1e48588cf114a3fdc47f42598006246449285e700c6241c27584bd162a2cac066425185c64882001c0c30d8a197c29884eb0006248c0548287016e1324222879918463abc6de82c91bca361c4ee88dd06ba2cc2001c2fd195614c427586c504a2379448c825901ce000c143425989d60b3413e808d0d46033415390bf185e0d8c3b08e6084a3179c32f80c30eee13b460481b10a620bf427580830f8a0b8c78d89791ef622dc0dd82d100b6094412c8dfb073a0c8c19d90d3019a2024140836316c60b023bbc53109d602dc17e8cab0d4642443bb80e7050e334c3c88ede8eef1b143bb80cc85fb0bf41718b9e85fb14c427586c50186246444087c51bca179c17e82cd016e2d8c2198b0e95d30bbc6d945318cbe030c574868705de14c2574c531089a2b9a31ac4f505cd14c636285e90c6a24742f687c5164e379429887a90f4e28444f48c8904822ba43538499188e49f2574c5e90c6a24742f38cc9015514c62f48635123a1b146a58531195646fc30d45318d8a2c9c6f28d4b0bd218d448e85ed0186179c64d88b505ae35fc2ed909107ea14f40c68859189a0334198832f11d6130c0b2848319de09b65f48847070e111c32f84191e5a06ac298826d037614bc32b8ae899370bb45cfc84715cd2c9e3628d4b15ce030c32f82e30d0e17a431a891d0f8a111c65591bf0c362e7c3d4461b8986393c272861b1c2a20247b546358bd2030c37d86c50cbe36f46f2827d1d5e0bbc1648c9501520a1c6948ba506ba1adc31a4287920e17a448240c3993615542a48557164e179c619894b0a721f14061801591da22b4474801515422302061c0a9050e030c67d4c87987e1cb464342878dda39a41a88d0d0d7a1aec14382e3190f08bc4984b27964e321c64dcc9b0aaa494264dc55511d52c9e2aa88f10a92155429c87c511da239c4748489164d321e0318c338aaa23ca49cc9390cf930be1948a0697a7)))) (q (q (q (ReplayFast.packedGroup 6 0x296c4c3898105f701ec5a6929105f63f9c63c83d106de45fa4c3c26d1252026c4c0c91715de2b724a5c2df14dd159e4798cd70dae1a8c7a484350b2e09b44948567117a209c48b8d0f110e23446cc88a705ba25fa21ac43509ee042c49b82fb1eb23e247d38a9a926f13dc08586570b160f447d3831e886b31e421a893707a20f4c7d38295000924de38a89ac904f13bc04d854b14a9159e35186d7061309b4163878685f71c54558426d8ace0bec6c5826d122e0c242b3898714b61c4c4958901124a16a4566426d8ace23cc4c3892b104e2344556826d09de266a413c8f30d46111c226890114b6229c5268c9d11c61e140738a711a5235ba322c5470aa6191448947bb9c4224023d8d2490f6113661d1827910aa017c02d84d8880b0a3c2028e008ba30b345ab8e188b5b13cc5e945ab8b522c1a2b1c5531e510e6641a886c867b1a4c697428d920235b44954259981a1a9a11cc10b063d050e7c484a7104d01ee2768063028608e403d8567133623ca11cc5ab1b2d01ee031892909da01ec49587870a8e496c7c4866915021fc20a1c06304720c244688143114e01ec241825912020234146430982ae159a146cb851251096611c854709da3e2425389bd0342096211cc063028608e42528f890f0e0a342b3856305da008c650423980c6234413e8143114e01ec2418901011a0c2407c82388613018c495878701ce252a0a1c0630286159c1848787095616ac11d8b1b11e50c260a1825980c62a8c2a384ed21360c24031856704b22342184cf89094e174419e89bd210608940858c79063d050e27680630a9a050c2528f89094e0bc40d089bd0f0d096603183988287018c12c892912021534276807b24d6050c495425980c60c2203dc06300f603ce46890c1059a24a418488a680f70b24031807b04b206940d189630ace1e1c49485470f7624dc39683ef01e5096680882b90e5a494a03dc0630b5a24a42b38aad09da217c03d82588b5b018c2d6819d034622f416e8097114d16b609a82c900c62604158865724a6026c11d85dd24f20b4c16a88bd114e15342d649818e5a13b4929493780c63f043ddc2c90572068c350c2d3117916b68da88f28b5713b487c896300c61294480848324d63b3c2b388bd11a224a416c87068a03270449b8bc908fd0e6649483990a021fc21ccc28f073114060318a9085370a4c21342958212260211cc90112520b5438342118f0e120c10883510d82165c55e4211920224a44928e9d11a2240404688a711e62af43c386a31252249414a88d11202166448f85ab0b5a165c29d86650fde29c43f889ed111a11546f187f50a3e1c742148089195e08e456e89a7090a1da43508005012605b4108429591e61eec3c38925157a166448f8597125214ec33287ef14e202c414a829b0d8240b41aa8a01167e2c7c486841907a211fa14dc0b1094a26d214ac0b111a224942d6853b0cca1fbc4a787f1146e22344808501031a25cc6d187490e120a6c14a8b0f1cfa06ca4dacb1f12191eee3c38925157a1eec4da4af1884624024dac9290a7619943f8859706a21b04241897312011eee3c38925157a165c1a886c1125214ec33287bb121a120c3fc87af0fde29c46948b1f09ca02c40b18d6f089226d255ec929183224923c3c92501962af43f8892b124a28dc3c38928957b2c2c49440cb922e032c2cb88f3064a245c49580cb219613bc4928929157a2a443f84abd8cca19a429c8541059222f491190c0952327b48744a8193da40aa21ac36d228a0f448bf40cb922e249455e80cb11e624ac49484350fe2284454044358cca19a42a088bd13de4302065c917157a120c5d98a5b08322fdc21d88f30a960c940658a9115e2178432b84f1046a08a421a8077063d2a460218a5b122e2af42418bb3083210ec47984490a962fdc1f383ed1eb22a447168a7f1dd12c9e71784d708f12c1e33289e793ce18a2578c515250e178255ecabd1afa296a55ec92b1252249455e880918de1a9c48686d7013613bc6be890108462b744f685410fe222f4334885f21812af66be9244950331bc353890d0dae152c277809b0a292996053823a93f70eac58d4147928e3e7c0a349d5a02e106456d87e0928f46ac35c49439e922ecc355892a9273270409980868f7712943604435821e10d4899807721d51e361188133008917ee2fd858f03fa4092369c5b31272456a001c555000502d673483b68007197c1718687089a000c2b486d30ace25e405a8a7b0bce130c27982e30f1a1eec4a385328f1b0c4440b8a730ace48b43c6808914ca0c8c19d8bad01391e3618888151422205c3c4842711fe23d420b88f6816b13cc3698713193202d44a147139e92039c28740b58ace34a4073893f0199000e2b380030ad21b4c95889790f1a039c06680b520861c4c6bc40b58ace424400187c51286205c40a8819103629cc60187af0e2622ec48a892311fe2474452853d016a49341328d8c8e271f0c508909100061f14171871315e61a9c19191bf0cee299462a8f6301120bdc29e8967115d250e36585668f1b159c2b4909100061f1469483111a9e22ec48a8923123a14f44a146d385c636f437d8bb08af302dc75845698d6e15e42b486b78ac20b8c78d8cea8ad3197c2b080930ad119ce53b8ede8ad32e8c06642ad89de0ab47728e870a2d0ffe1ff8592829f) (ReplayFast.packedGroup 6 0xba60e7888505d20efe422886c839f00a401580470092009c2b3927b0a7e026c2198889039e49f41df8323056202242504567886622240e78089005200ac0248027008e026c93e806500ce13b42b38dfd059219a41cc87f9110228bc4de80d3014221722b3c06900d614e42a388810b362c1a250c06500ce0b24170866914662172219c4a1039e0224014802b0092009c023806500ce10cc93d8b090ff228bc069885d06a243c22adc69b1b1d12861648351056110ce276808900ca019c33487f9145e034c42e80a104760c2428b41cf839e311444443ff89da100a0e7c3ff10ba0b7404d86690fe22844014802b0092009c023927d0d1e0adc1918c2b18da165c0e780aa87ff0b8415a43bf9a3219920e7ca6b1101034605584fa813706f40348065077e1284444809b01a20ffc44282d30cce1fdc60187510ab610cc0e7455b80d201ac2f385f50c4e22021ffc06900d60944556888101c61eb460186290b5221e435b886c81c722342618d6481a30344071888481a30efc04d84f300ca019c2a0853f110221e443685bb12f23bdc2fd8f9d10ba0b7471487f9145e02dc068439980d201ac2a0855b10a2061c3fb85171806297a071c4a11112026c55688810a7a21e443684eb10e2125407191808283197c507409b894222240348049008e00ac013806b00520504440809b24f616a429e862910ca050444080290056011c0248027013649ec0c68567110a197c29e83bf09e601a403287d90e9e329c0e5409b8136050444083ff10ca0efc279806900d6197c28b88850b2e0b642a081d793ce214204dc1d7028222041ff84a111120efc279806900d60e6428b85e70b2e026c43a86250fae2844637439987fe0efc2798517052e16520ebc3bf14f60ffc1df84f3102105061ff8141125a21e20a0c14110ca06f427c863f0cbe221429f82d90732278c0eb463f877e13cc0de8c831e0e0ef21ccc2d91cf105062fa8865094222241df84f30092011c0158027005216b493d818d07320504191863f038e06c4641865f110a14fc620463f8e9a0cf4434833f12b90e661df87fe828300a401580470092009c1df85ad24f617d443284a1111213cc0a081b1038e1d343cd833d10d20c7c4d880f10b1e32fc14b81030cc221d47a4888d099211920e3c18d00d201940e382d905ae22141cc885c82830efc0a043ff90ca0efc0de8049008e00ac0138029030e0ffc93d81ab02e618fc0a088808c7f128444483bf09e601a403585a90a7a159c442865f0a5e179c3118a950fb116b62dd85ac87ff06f441d84f307fe22042dd8bd287ff21940de883b07fe061c1df84f30ace221432f8d4d0a650ffe0c38513094222242d688810ace221432f84f3037a0ffc03180fd0b2618fc20c856921c118fe26d8a2110d10ffe27983fe8acf0b642adc5410ace2142250c3bf094221e46ea8807030e1bec37e8885110215042ad886505b216ae333856793c6091a2adc3511c46120c1ab8add10e112861df84a1110a197c7578faf01f236f416482ef10e221d4432885d04fa156a250c2d30942220429e83bf00d2019433387f718061d4450f8b4b039d12861df86fd07c313cc2fa85bd0b1a18fc1f08a010fb90efe1df843505a622121dfc3bf110a10d62aa886c877f10d43fb8751077d10d6014802b008e012401383091cf249ea1dfc0290056011c0248027061249ec1df8539037a01a403281d7039e091c0d88187086a159c440897909420ada2b3c4f30bea14da250c06900d60d442d58888886b022429c8065061206f40eb80670cd61fc43fc89ed145e034c42e80a5085221c21dfc0290056011c0248027061249ec29c81bd00d201ac329865f110a0b4c43685511102199c3f887f70ff227b46018751145e18a40eb82470b2e16a40c3888906a20adc360848301120efc2128870877f019c04480a50e222172184c54b10d90bee78a8266858f09b486c429595de14ec492426384da0b1a07ec0fd0d460c2207ec26d01fa0bea0fec2630c4103f645e8435052a238c136892909e617d42c780fd11a220ec2b385390a2e343a07ec4f3086a17d42c78769077e09b4494897901fa1e8c0fe89c1000a427489284bb02ba021c04b8b4881fb13cc21a85f50b1a0f442c783bf04da24a4812872101fa128477285391a1e05d428b40fd8bea13cc812858d07a225e43b480fd227a2704357847b01aa021a390cfc112f209b420c906720b2029c80c843d1c662bea07ec0451f8203f40b58138894309b449484a1120117ee277892e8acf0cf416c8e6a877f10d414a83bf0ace129c7c484a311c609b416384f30bea024c2c785fb0f463f0415582e72031160e4bc81de8acf01ec48b826d12520efc5778483120209b456e89288a4709b43c34435877e026c48b826d12522bbc2cb8cba877f09b417dc6a30f0d0a5663c829505f6195427b85830b0a042c944847e85f70bec104836d0c16315a17dc29505f627041df8c6b22fe0f4439043bf85f6270414a809b122e165c2b386a304da24a41b78fe707a618242ca8307062a26144c0848315de2a2c1df42fb8416261c1b78522852b31e421a86a314b609b449485670f0e0bec48b8aef0cca1fc450886ab06460a542fc897107a624dc647800480a742140294987a10a3f9a4c0c09b1332080c18f45678ace24043518f490dae335c13689290f0e)) (q (ReplayFast.packedGroup 6 0x8bc127406b802e05ac17082f1061222cc1a7838d11762a5c1588f750112061c0cc806b0cca1fc44f6830b12c62a8c8ce88b7172622d2185c017061501ae17082b10332005c7ba8045152e0224459816b0a7622dc2e98aa3164601ac1858d29117a2b6c55f8784871b0d3c00b830911660bc40b5838d0f261fc440a86650a7622dc1cc83bf11610e6600b88af092a018c1cc868d11790efe00b84f521e205cc29488bd19a60af45064399802e018c45e83990cfa200c2618abe873322cc29d88b7115e02ac88f88ab050224ca1c6c017116628441c68063117a1a341cc893b0d4e22dc055911f1db222aa1ccc495115d0e364578d6d11610d3e17882e1064b025c159430b915e350c458430985e20b84158851905650bc600b816b067622ac14082f11f820eac27c801706a222ec19d88ab0d260d3c19182e1051e0c244048803145227a433285391e3627ec2ee8e87116e22d42768da51faa19846674309861622ba178c01706a222ec19d88ab0d263f0419188af05e222d418486650fe22844185c4950d550c2645985390a7622dc2fa84110b7e3bca178c8b31bbe2cca0b5c01705c211240528d9920ce2a5c45583231f8222ec34982810752110c2418ec080ab05ac70d805502710ba63788aa884b727043578086848f2354470821b11ad07c6638869f12150746105810481c701ac0bc88ee80e715ac794406b8dfa15441f04067920e05e44844065872a07c40f981b51f09011e40f92930b1d00a64aa802780521b140138861008e22142ab865f03a22224346806510ca2ab444080e300e61e9c4f48b870d9639b443e406580521b140138861008e2214032806700d60bc442e80e3016e0b343f587aa80d707444448029008e2214438806b10ea039c43481d7867a205462f406b84fa074444480290d1a01ac69b863883a3009c4308047110a155c32f8eaf004e218402382ed110900a64468047110a1bd44368047110a197c01388610aae2ddc4328c590fda1fa41668028839f195429941cb86ae11041d78e971be9071e0d18078838302c458c41ab8682194c03780d398d61aea04dc0ff0089011e03980471c5501ce25e84c318b101a634a86ce80931bdc1a88a351741011e16782d510ca21740138861002e21b2015cb17032a043a014c06500ce21c424289b2804f071c43280d3005200ac0248027008e026c93e81bd00d222140398881038249ec1c688890ace05dc0d541c180e62204034888501a6194c32b81bd0a8e07040bb8cce8383071c43280d30942222463c88691aee0cf43f84073838e219403488850382034c32b8029005601240138047013649f42a081d106120e62034c1c101a6195c014802b0092009c023809b24fa075c42e81cf00e62204061806903961bd437d888d1112166c3b741cb80d20194033806b0396188c3ec80b70fd5073e123807390da07040e3886502f222240eb885d01a6194c13d837f039e21c40c38072848f14e40de81d70042034c3298657110214f443688791d0615a437a8eb51ca5075e958886c8397165c2cc859b10f222242a487fc838f25e406941c184b60b4c44282c9077d034e0eb81c1110a034c0c380290056011c024802724f614fc16985aa8383026c3e280290056011c024802703ae49ec069818724fa07040e3853d110221b40bc88891c3e1bfc5f4843310e1071e014802b0092009c023927d00d201ac123874d0e9e28dc3ec8ce5111205e444080c30b32188a0e0c4350592197c014802b008e012401381d724f6034c0c3809b24fa1a0c0e0874d0ea628dc3d78d65038e339444480a90dda21d425f888c838f14f437f8880838300a401580470092009c0eb927b039614f40e08881038e2ab443241cb8592075c0698187037a01a403281cb03620c2c27a81ab1092025c12dc2d110b9075e43680d304b6075c44282e90cc22234169806700d6130c27489a30f550ba60de80d304b613b42a5853319f2180459c41d782f2075c664888905d221c212dc54b09da06f419288850cbe3324299825b16710c96440854b09da0b4c1cc42e9892a179c2fe8b5b1119075e2a58be90ece18b419240d3805200ac0248027008e026c93e80d310ca0ba444285b911120e340eb8878871b0b640c6853f071a292412341d7805200ac0248027008e026c93e82e9110a034c43282d90b7222240eb88810d1e151c5358aa50b2e21b41d688710cd21fc450887b883af01a403585410b36075a2dcc0d310ca0ba444282d9005200ac0248027008e026c93e84a10a72159c440830903a1128625088810acf0b64014802b0092009c0238e3924f6063429f82470f6a1d32250c2d9005200ac0248027008e026c93e85410942074602480470056009c014927b03a2292472f44a189da0e62174c4a1111205e4440809b015221d417487df0f5e12f46b244a181a6073e21a809b0f8a2194014802b0092009c023927d039e10cc438865f00d201ac250927b0ace220406186251cba397a2b3c37f10d9128604d87c5005200ac0248027008e49f40e7843310e237cc5524433892a2eec8c041cf8092011c01580270b2e387c27685b881a7073c4428ad7039e221404d80d305d22ab444042e9805200ac0248027008e49f430b80c30865034e174885d0112019403387d90e660b44069443380d201ac3128a1f0b2e166429c8ddb10f1) (ReplayFast.packedGroup 6 0xa966d0891a83f714e420c81092036110404483230ed2018c3a9856f068213fc15288090f0219943f787a3122a245c0fd89568f472ccc467827d13a91e064938b3312250a9629c8a29054a199446646459252245c45e818d16b90a9629c876114520a9433686448ed3042402e841906de31e43b48e8f0642193c7c490c51c5e05743b983d713860f9c0ba92528ee7042418d8e8f07a20d2c49c80448ed32f7450489c28a03042c28047678b4e169429e4765a0c212f403189088ea734b48f788b88e9f10644c2474d833a3a020d5c6f106e206aa100c20100890ece3d583b28e470ed421141fd895a30fc50085d90d75009e01381fc8b6f009c2db4721804e354238ec0271ba5147e013851e8e37009c70245f3804e17ca0f4c02703d100e60138038815f009c05746dd804e1b7238cc0271fa11c0e01387028667009c1994705804e2b0a35bc0271ff91a4e0138fc88d07009c407463f804e3e4208cc027023118e60138e568c5b009c3e34627804e3722312c0271b8d188e013893c8c07009c5f745d3804e32ba2dfc0270e090136013804c8b73009c38d45ab804e1c72018c027006115f601387188acf009c4a9453d804e2c02290c0270e45146619d8cd0894349a4474443582b23b0a219c3471d220eda20dc28111bd0f862ca83fd1ce902d603183510de202d21dfc55909e636421ccc03f02e10d3616f81c683e307c46ff42f192f20c9215ac05f1e1633da13ac351049e05ac13a422386a20b84178421180d6005c170821100c6088c15a835105e31bc41f083b70d7605bc0b542b580d608441118063002e0b8406286690fe227b415a823905e20d741b98375000a0e6433487ef129e349c0d88f8e85e3018c17883230dee1fe43d7831107420e7c0b1816d04e2001430186e90976139211cc6f700c60b8419d828314160dc411c8cc702da002419242b58cd21fe43d787f113da018c18889f9056a0d341cc833b05060dc418c824b1d4e0e72125c24b17690d3603187c90cd21fc450889ed00c60c441478d35170a02241a686ab0d4e1efc1c6434d9bfe0cec14182b2856b1fc418882b512e634d215ac2f505e21fe43d787ef14e21fc45088311056a21bc19691b085e31fc45088311056a31c435542b58fe227b4188911084730cec52b422b8cc619ac2f188b71cf22442111c06305c211240528d9912f20ad41858a971f820ea421f84430caa1cb41f292190c1e0294170844912f22a5c1858fc10752110c24186690fe228443ce828105e10846111821108360d341854211844601ac17080c5042208ac33487f10fde08e4840879d210229c44f484c314450c263f887c30af90c0e05586a685e30c8c19d86ab11c108e633487f1142208e41918fc106760f4484482f10d56351c14088e085e3422433487f10eea120c83d828106c62dec18184bb01e211f211cc6690ff21ebc3f789e914520bc447f82390986317c34686cf20f60d74141924702160c6a178cae30112253211cc9e911fe37dc261868d076508ae03582230422005c1a886690fe21fbc4f689e904560a3424189630472108c62f88d484730a0c7408203033208e2146c351233a388c7ba422b80d6088c55186690fde27a41a8821105c208ac48c88f918be236c1418e81152e061c04480a1170a0bc4241890f0d82165c5b6422b80d6088c55186690ff21ebc3f789e904220314115828d06d20dac5a7902f11f6124c24b8780851b1a54009902f0d9d08ae035822304221a5455186690fde27a43f882e10456022454b824784f61e72115cb85169e23ea108c22b0cd21fc44f68aa306a20b843318ab5048e120c10886c1122e148476785d71d7d091e1708c5d12f22a5a115c90114b61c1a111c06b1a52088c1158247061224341df828d15f10efe00b83e0861334a406283090dfa0efa1f0c6fd191a3dd41db43bf877e0b843348b7b0fde1fe44f487af0d9e0d7463b899511ae3aa446a43bf93ea2002184cd291e920c4433487f10fde1fe4514879b13d21ebc3678a0306d60ecc48588ff08be0c2442d811710fd0ece5018c4919b50e6646b8b0d11a9091e191833b06a20c4433487f10fde28444f48fd71286448c7c6422b80d6005c1708449014a36644bc830b056a2a5c1918fc11e920ea421f84430caa120c1f983e51dee48641cc822b1256343c50a422b9c3223840558c2a844701ac00b83b3069a0c2c1a682e10cd20f8412387f10fde0a0c111822b13da1e6c4f482b91e060224219831108690ece694806b002e0ecc1f0824706760a0c13c836d25390ece035801705c2198c22480a51b3225e418583bf152e3e741918787075210fc2218655021e120c1f983e5228a0eca123cd2905c219a43f887ef13da28443cd89e9048e0d441f082831d022a5c04480a1086612842418434894346743608adb04761b3c57d9194886b2e1441588f48867269c62e43e18cd21fc44f68d2907c2269c57843e1804e1fbc4f48d2b16f61b3c501876511ad091e3318f490e021e1c5bd86cf06ba0e7c191833b048d0efe035801705c2198c22480a51b3225e418582b5152e3e7419182ab0f0e0ea421f84430caa043c24189c507673f6c41c8399902e20545148a110cce3f5c7c9438d804e1dca1a7c3b311c50c2e4bc9066861312145c2406b85a601aa063c68d018d0bc611d915080d725e4035416b874e))) (q (q (ReplayFast.packedGroup 6 0x6344fe8e7883a70fb466a416b85d6074a0aac56b04be07520a6c14d02aa03b207dcd2101aa135c0a980ec80cf0034484821111cd00362b6844b12161bb415f8d5b001a1cb4500899712d100362b682bf078612ec225890b0dda356c241909511ea003407d8067054e231435d83b7026205ac1778e3e857f03ec458800d120615b4033844b12160a9c462818d057e0334483865f0f8a24140618e5f0f661ef44d4894f140a26dc16587df11360b5c5f982f713b90b2e2b6844b12161bb4033800d05960c8c226c6bb18a20eda165c00d1206019c48380fb0ada112c48582a7118a22c44828e5f0f7a281415f80cd04fe0634165829c854f2b1415384050169112e2b6844b118a09442aa88e6889715b43518487062223d422580cd149a226c473844d1659112e225878b0ad9121e225856d0dea019c48380fb11620034481865f090e226c3bb88c505ae2164066878b8c0e2c523bbc3c30dea10d47048375101e135a225c0670186241400689030896314c47a444b8ada112c4628c1523f110d637a865f14164a0c21a8b148897019c06189050f8a241c00689030b5215b435180fb1162197c1478e5f0f6625f437a88e71352202c62a8d0318da290418181f506e20c8c2258447090e120c18e86592351019e55688c502f2242c2b686f30cbe1ddc44d8067120a2c942fb80cd0dca0cf41ae921e80cf2ab446280fb11621ddc44d82d7001a240c0c68179121615b40338c670f7a28144e48b430199019e07d800d1896241c0338aad1189019e00680fb1896241c2b688b11206239c61e889b1ae60b247db866300ce0c4447a818d04fa36723bbc83511cd1c2e27984da8c27126c014456d8cbe075c47a856d120e0dfc473456d801a240c309890b0b5203ec62588b10ada23143858d3110cd1c2e2b688c504da00344818613121603ec62581d711ea22c432f88e717d2211c2aa838707221c2c482878b18cd1c2e27983b1199d15b60eb88f505c615b2309c6fb03ae23d45f488e68adb211c473440582f21bec171835104ea3c1409883b683af075c202852511cd101613681d70c260afe33186fb103d075e0068903084203ec458890b0eee0afc48381d70b52312c55088c4857f34a4210890b0eee0c441368aad118a2dc439141d7884203ec00188e681f7208c0eb831101f623d40ebc2ed0cbe198c4738c1f0d0903ee07d889b0cbe483c47340fb81f623140eb82bf1215075e0eb800d1cce1f141a6cacb0605075e07d88c5001a240c1368d29155a241c2d48b110cf903ee473865f0ada03ec48582ed1d5d03ee2b68aed0cbe1e244049273001a240c48385a90cfa09b41769220801b197c00686f50df61bfc1368f491216241c38588f5062203ec0eb8a7f118a239c420889b1a522bb456986cb13da1ea430d426986d209a20ebc00d0e161bd420240fb83ae003437d870b0622242c37a826d0dfe34a447380030ac20d340d183231f822eb407d80c283af033400686fb12161bd413681d711891c2e27588e6880b15a4473434990762ff20a0c1410e15003600688e682831ec4704400d8282197c50d89d91b6a158447a889b04a22314202800d1bc212ec5238d6706ea0d22006c27d11ea197c4858311001a2dc419484bb250603320a0c6631212197c50d85490282024c066881f1e92197c13685490282352416482ef118a13b46948c730a6606c45878b631992205c5d5481f9212019c0868ae515664ae4462826d07e620cc1ae881f120a004c40b8b6311ce242432f8e0713ba226a40fd2b915660fcc419836d06de00141a0865f1f5e36bc723812b1b5a06ec47384f30c1239fa409c28314311af602f805b09ad177e37886bb0d7a3bf43b2881f0bbe08ec2ec84af026223f440986e1184e136455482eb119a378445148138cc2018c807841f1f99177e378881f0cc2204c48d86bd0d760fcc0318c510bbe0edc1178c011d861b941b888df0de2018c48487650d36120c4158bdf08e520ae34d8d571199207e3308a4723da1b9a409c6f110231c2c704837123da203e1fe8a7c86b304d41ac82b2900f280471143cd89da0f323ffcb9d08811ff622f879b0f251fb616889cf172236923f5ca0120791fa617688128fc712ec23e8d288fbf1bec24347d9897a239a153c65f0df6121c15347d78fc6043a3e3c4ef1b110a9e1538a5d045e30fa3dcc597055e42423dac28513251eb6173843c8f4713cc30485948f0f1ac464089448ee7197c26b80052212359a3b4c443087e30fc8f4810e8daf196401544dd8ca21372270c22f09c119162fe8cc28c8313b428d45a1814e19048f2804489ff277c35d84ad1401119e0518138855f13dc2c942a581860a92102c4f1012d07ee6f582ae830706241978c4082bb06544a540e192360b3c46440af8b4202ba06fc10901be431463c836f1d1d037e06f8c790832057c0ae84670ee638ba06fcc790212017420c92a702be0c844e18183135e106463c805d254e057c2338e2f07ae0f9c02081090642270c0ba817b03ea406c66084410876037c2f38f09173a11240fd84b481bf057c78480630832042480d843b0882022419184bb0ed22e74070844901be08140fd81ee840b1d4c10284a109fe256432288d0840b24a448d8695156e1b2a0fdc063064612ec3b4853903f6154c102902d0dae42ac3c38809100628a44f486650d96) (ReplayFast.packedGroup 6 0x50e3b5854b09da20cc7988449075a04b44f78a5508d6049c7be81fb1c5a059c2238aa5030e165c32d86610286011494584031eb21f8c1094143825a152c2768a55075a11ac0938f7d03f6059c70d4127825a059c1d689ef0a9613b44198f310892111c552818708d629542cb85cd0bba04bc17286530cc242043bb81431a52049c18d821385b6084c2e841278256049c0fd42138426322c0b088488287152c2768a55025a17740b381430c5d174646788a5125602dc2e847778a9613b452a85cd05ca198484085dd025a059c1d689ef10663cc422484470b2e0d74294862f9c3607ea294c483094e34a469d87bd0d4e0f5e404880316c627a43678d80861f058433442e5825a152c1d68aa509da2954661830f0c5e3362097c1330e5a07ea096c54b09da20cc7988449088e0eb4552818714aa165c09685cd10e617742dd812f033a05d40b981770a520b941eb84410e5a3a421ebce2d0f1a0c7a172c0932136130c16d412f8a9613b452a812d0b76177443985cd10663cc422484470b2e0eb46ca8979014e416422084830e5a04ac15982c90eee3a2c64587b3101204bc45280b71256091c47042b59e0e083a096c54b09da20cc1d6846b154a29543ff823b187e110470d817716d2152c27688331e62111c52a87ff04760eb42358c3f0882170c2eb8449154a029c1798e1b02ee20ec096878d1c5a30fc18f82b521361d4c1eb8b270fc60b9464547ff8a9613b44198f310892008422383ad08d62a9452a87ff12f2067442c896b1b121c0405384410e5a04c442a90051f9e0e8a42cc54b075a2a940ce883308d613b452a8f7d1a7d1ffe2a584ed10663cc42248021075a11ac5528a551c9a365442a8f7d24ba1ffa42ac54b09da0eb452a84b50c12470c1e242db91be238c45f88e111b60b6c44a4849908a348c4668a4f11bd20ce3288832908b19a461587f10646284418c8830906737ac1d6846b0a962a944198e4d13a520ce1d6810f033a2a92370c2df0dc120ae3318aa9020d059e2788166903f065c2a68d048f5b043c3d643b3945215b41d947e784ee366c2c147db84ee0e7c3fd8f2902a234423e7c5eb0c45118e24784628a8b19842a2414189e619840a047c98d1a1eac40488171892138c35386ab17720f7431f47bd924e2d7c45247b3945219a40ef8d148eef19842fe8545200a06ec35e8fe08c9f151c3d843078b7a193c2c783070d7510ce1a38283076e10cc7fa812b02ea1f3a231c6910f3e118a379c7b700091b864bc8f7a840b0814808467984fa39f216dc69515d60b6c3f887f91856257c50889a50f5e0cbc2f785e9028a2dba339c2eb0fb515b63fc87af0fde27a46db414589320512210c9cf11390d3627a80970cf10c363398a0c850f0a1c40141ad831a384208bc809189209048d84083869a020c08b8e590359020e370834d01061084225811700c6003424a86a30a9e1554186889716e215b2370c083022e10841288d5f23f10d3608b854904a20d32298c19d199d0d3608b80830896018c0068691092a14c470b87850f121dfc404845f04362f440788323019a28b421c41ad80c6003434884950699020e3708117035a1bcc041471385de48820d6c1170dea185c37081170cbe1b940d68d671d86054c11643a5955e0052116c2ef074a0e8411688548de71bcc61446e1822e1bd408b8063001a1a4424a84210cbe36c43708e51019a0f0c5e08bd906051b8608b86e102be36c4031800d0d221254210865f162a2f043b980cd07fa0a0454e80ab16e9075e3488bca822f112c210811703ae039c066826d092a2b4c70c4117892a1c4c21140f5822e03d2389c26d097e1a8c2108713092a2d9a3aac0c3177e0c0a3a7c24509cd15b671288c6838f071c4f783ab1f8114c65a9889282af12fc5218e18813b09f4766404f8a6215b404e8aad119e23c447f804f122a24ac41a88a52086055c45d8685972a1c620abc1570adb02742b680e7019a14c45d4456d813a23c4298892b0ada23fc2aa831115a61a147764105820a0c6a342c65f0bce29ec06144db9406188a1dec6930a7909162e98244813b027432f837f11e1027604e88bb05da13ac478409d8a62410c1de88a51256197c3318685054a13cc04e841905a202dc12384db11c1091e7518d86813b198c298892b20861a1415285e70a6215b47a484f3037a0ef445290431256197c05b8beb013a275c3c9835d1a3e091c5fd4685877a2294298892b016e1a142b68f490d851a161de88a5016e32d420c89230a6224ac32f8b4f18be247438588e089d7197c2238684877b375c32f8ae8850f27a4776404f91e214c427587131256197c2b49215114a02dc027879314e627b440b8a4b224629fc073828684a7094c1de45318dea23c40318be9062223fc3e4874f0a6222923a7cdb111e114c66eb8b710a610a161428eea8c67197c8c144878eaa188a225c44b098609b2225c063097a003205ec37501790e561708bf887130b9c54b409f86a235141418395071240b461f8203197a3c0c1c3809f152d0e261418d450b8625142e48d17014e077c1c3838915f63c921cac4a5233a040c63c874e86a70d4c1ca83911eb50bde0b08b5c82d7028c0b542d786a201d4360422589de170c6ea8515075e280462187e71c46089461f42cb922e247c7778924822312b461f84a51f46044431942bf85b2)) (q (ReplayFast.packedGroup 6 0x44448382f711620b4c098c8f5001a2a0c484400180ce2414088800d1212425441686f111ea120c000882b15b9019e09882f7120e0034484857104521bf421588d700ce0a0444d8c7305aa19a412387ef121a253c75e8c2884530034484890b03c219a43f888e70452032c79088f4845304c417b890700ce0034484890b03c219a43f78a710fe228442b8860f0a72240c181853f16660c44458832305be01643ed86f7044734a42144131801a24242b8828f0262240c33287f1146e2844111890b0c1e07841818b3319ca1314219849b1db20cca111c351001a242409889030cca1fbc4f485710446241c3b88b4f030e243441686f1016a1aec61f82291e0616f2111c00d121215c421588d70ed60a046c74131801a2424184890b09be235c1408131151a317a098c351001a2424486882d0de21d0c64686bb06ae12cc33285d9026a04c43f7901f04ea253c26c822305920d744bd889a89bf0c24485800d121215c430a842b14fe1bc448388b1121a2d3c1698c04861315c467881f70fe20c2453f84de861315c467881f70fe20c2426fced911ad0c26006890911ce084444d81f70fde29c45708d2906e2204c0fa825311ce07dc2b88cf10612179c69944c58b4e087c61544338932169412c44318b4e0cac615442f8d2624fa215c6fd00de285c21941f7801a24240f0866682230d443ee402b8856003448481111216078433487f10f8628440bd860f120a00ac25d84c5085e235c0fb8763120d07de31c859b0ba617ac0fb8576885f05ec48286510cb20444485860f085600ac21784bb001a24240f086690ff228bc3f88a1106e2204c6cc833b250605d444d82b70dee0224483871109be2f8a217c4bb001a24240f086690fe21f0c462833d11ae0dc494186eb0dee179c483859b179e2112015c00d121204440f086690fde29c40bd860f088a00ac2ce88c4805705ec088860f001a242432c8c73005602941708d9911623f6c46b8c25120510ae00689090222242c0f086690fde29c44f487f1142228a40bd860f0ca21954482890d1c92257c2678c49088a179c2908693118a1d9c29b895718e605cc1918394822305ec4828111121a285c483903b0a5104460bd8a170de2241c088842b0b7a240a215c613086210ac21787688c271bc47fc41118cb2044403745bd801a242446b876b05023742088c4af022114a600689090a5219921f0c1e1001a1c5c484412987620d2c0ac8129001105ee27b85bd0c0e184c85683e102f601b2309c35d0b7a181c33084f7001a2424036852d036206d429c88b105a619b43f7894f1a4e1ffc46b45bd801a2424486861306ba16f47a481e10cd2383c3f745bd801a242427b890d0c260d743c786690fde27a44a7883118be130c6fb8a4b11ae1f04368864b0416051c44d85e718fe0b042c780390362170c3c385bd096a06f4224856e906319447248a4b0da2192c544478f801a20c44844613921a0034484861312161e3c418c2d505a60b3c44d88b1118a0d440ca83948f1f2434309890b001a1e3c46b8909104f3b8c334478f8512082c66f4613801a24242b881e10d1a19a438d87f10fde235c50889e91a3e0ec462385e70bea0c8c366890712ae1aac1b485af0b62184a38dc28106c60784006890916f61e3c33484c70fde27a44a78ed70e361c123ffc6070fc70dc468f47b3801a13d448489030cc2347c5638887116206d4297855911cd1e363778c288eef01b448240d181a2240a33cc25d0c5f057c1e7c4010009074613e8ed68137082410181d1000a0f3c04d45d1801a1d2c484452983b20f02235c2091ce9036e1b680da887316bc014442995c2226a1ebc27705be0e7a187c5b30acd0bde30b800d12120f0400689090a8222c447381c785be071a172c00d121207843348a290d460c443e442db86ca174c36e4213877e239a0f0c00d1212078416988b083c3078447381ed801a242416a801711350786462800d059e24220ecc0cb11cd070e08f833282cf1dac3ce41219206018c48b40918852048404840358196240445380b711a20234136892904fa05845bf894f14e2360416286791ade052c30189e1036600d40e18708828731e47d391b501360c7a072c2eb012a0392097c1b5032e207c1c281ec825b0a248c840718a9613b4096837500e104b6276854b1799032e2a584ed14aa0eb42cb8aa510663cc42238449025a27bc0b380cb0b86209c7438e1b03f604bc1ae81430cc2181c0ec41439e9214a2097c54b09da295409680cb1d0e04bc2dd85c3075a20cc7988447154a050c38081671c3607ec09881e08287032c093c6610c0e4002065c12d02ce0eb44f7854b09da20cc7988449088e2a940c3846b14aa165c27c81271efa07ec0448e2d0286386c63c84392516100c84087e30196084c18d832305b6249c17b88ce85b71aa440189e90d960a940b08c2a8427152c27688331e62111c1d6812d13de11ac52a81271efa07ec0b38e1b0806050c945846d09f210e406584491c5a1f8c840859706ba1b3c40b881516c628a450891050d4e0c3c691414382860d7409683ad13de059c2a584ed14aa11ac0938f7d03f648cc3b588331e6211247168447154a061c2cb865b0cc2386c022928b08063d643f182db07ae20c42e84143825a0eb44f781670a9613b452a846b024e3df40fd9233028507861d081e10745) (ReplayFast.packedGroup 6 0x51415180310f061b140b385670ff21ebc3f789e90c46131c8ae404b801a2424037890b03c204ec33487ef13d215c400088c50fe20cf446b8183121a3d240b381d9142232240bd8957065e16ac3e8804b04ea07b2025c4c700961b2a0f6c13b00022314037890b001a24240f086690fe20cf446b818303b228447a48c89121a05ec4ab832f005105ee0378213062205ec00088c51216003448481e1027619a43f8833d11ae060c0b389070bea13cc5f08f491422165c2c682e51d0a240c2a380cb1af607b2172c001118a01bc485800d1212078409d86690fe20cf446b81831e9224343f789e9129e17440ec8a111912159c3118001118a01bc485800d1212078409d86690fe20cf446b81831e9224343f789e904eb34a4501421383b204ec00088c500de242c006890903c219a43f8833d11ae060c5088f49191224343f7894f13d215b435386ab0442159c0e8862283b304ec00088c500de242c006890903c219a43f8833d11ae060c7a487f90f5e284424c86a707ba34a427141679a5201bc006890903c219a47a4890d0fde27a4623800d00de242c4848f4903c219a43f789e9121a280c00088c50fe228441208c890ff21ebc0b38d1d0ace1264271418386e242b20b3c06f001a24240f086690fde27a44868f4909b504ee006806f1216078400088c51212059c02d815902be0764109890d0cc219a43f8833d11ae09d4037890b001a242400088c5042624340f081670cd21fc419e88d71686241c17288b10a82060c514813b09762414678859b0866312435b85670f9d0b96109890d00022314037890b001a24240f086690fe20cf446b8b43120e284433081d90a9a0b944828cf10b36290426e904a85cb07641098001118a01bc485800d121207840b3890d0cd21fc419e88d70cc2057c0ac805b04eb0d2c303900e83ef1fc43f78a1113d2148436541d980022314037890b03b207dc3f8833d11ae28dc4818213121a2d0c5ea890684271b1426a41d99206059c02e800d00de242c00088c5121214e429f83c11162239c0ea889b15d61fc419e88d7168613520b3c00d00de242c0f089090002231426a86bd1d86135c33486610fe228dc508833d11ae2d0c1b8890703b20f040b382131216003448481e10cd21fc451b80d083b301bc48584ed201e425c094896d120a0c8c6364167801a24245a18907116215041b8806f1216000446289030f66319c0dd8776817309dc2a987b680df01bc13a800d1212000446284d50de2198416786690fee1fbc6018a7101720d7461486e51c12241c2f38ec3120a059c0ec89030b320b941e0862085cb22c413080bd0851076603784d5001a242400088c5059e19a43f889ed03fa184c4c488f482cf01bc26a86f101720d7470489050cc21b942f38c29120e00344848001118a0b3c33487f90f5e1fbc53887f718061fc44f68a3704ea15041328e5f120607f430988f509062b840ec40b9801a242400088c500de135416786690fde253c3f8827d058206c405c837100da059a05cc0b9001a242400088c500de135416786690fde253c4ee87f90f5e29c43fb8c030fe227b451b86610de209d461486e51c12241c2f389050a82099472f890303fa184c47a848303b3378c8d840b980de135400088c5001a242416786690fde253c58c8c73017209f416087f10eea198437888b105d607643728e091d8624140b68b8906460d0446b876b181e00e20ecc4d5001a242400088c5059e19a43f7894f04fa0b040d8837509ae3fcc473406f8302243413a800d12120004462827d059e2dec33488d70fde27a44a781d90dfa01bc1ae836f14960b04688880103620c1c39841d9800223140068909059e19a413a8181121a1fc451b8b7b11ae0d0448382e503b2240c1e082f70906480217bc2cf04fa19a43f789e9129e32c43fc87af1bee1fc451c8a371c9e13942e982f71a3a147c73242f795fa046c14f42e584ea00344848001118a0b3c33487ef13d206044868b87120a09f44a78cb10ff21ebc6fb8a710fe227b45bd88d7068223d42038ae11bc60b9417b89031312388a17bc53b15550b9668e872109d101be0c0890d001a242400088c5059e09d45bd88d7142e01ba125c3a1073a1bf41254275897634a40c0c6f11dfa19845238f0080df197437e8341076e01bc3ee8a35131e0602114c6fd06820dc40d58b810dca3b0c6008631196d088e1a086f106e206ac94186e512de3b0a0fec6f103fa184a0f6c5170c8609dc0d341318d161632033c33b05060adc7a182b28003019c4828131120e17d4000866115b21bdc6708fc510ed000603389050262241c2fa84f30002242c006890903c219a43f789e914520a3c4868f490e36235c19d8d2907c20b943e4924706ba366424188131282040404d896519fe16345368041198a029c5a3895a826300040f082f703da0c4409841ed80ce24140bd810f03da25e44b541ed80ce0004485800d1212078433487ef14e224347a4871b11ae366411140018002243403389050222241c006890909e60bdc11482d700ea120c42f890316161fbc4f48c5f11ae239c04f81ed026108a603389050222241c17b8001121a003448488b105a619b43f78a7104520a346398c60845300344848067120a044448382f711620b4c33687ef13d2000448684830452027c62f88d6845300344848067120a))))) (q (q (q (ReplayFast.packedGroup 6 0x3e6031850f01f2042c23889b881f3018c2878c79025204dc09a8dad01f2096a094c0630a1e020c10584f71009020e031850f010603e44e0926308fe036c1e8841c81f3000c05889c100c6143c49380f901b60dbc1e980c1090212ec5c782cf119e084447840f98006018c2878c7901622704493894122fe233c1f2848109760b3c5c7408381062704031850f18f2021c07c8f8907823a3a07cc483019b000c47f89270112109c4f687f1170a033404b87bc819b000c49382cf119d020e4e080630a1e11fc1e88c791f4e2612027c4491c85005649886be8007000c066814f01f205d44728083009e0054411809281f305d40a788e50106013c07c81790df6197c6de83510a92155c202844c802b053c00a889702ea2394041804f0df603e432f84510fb2378451d88c0802b05d40a788e50106013c37d80f902f204a4001865f0e2614e40be83750ee62f042ab8181054e203c00a417d829e05d44728083009e1c4c37d81790cbe31ec3738ec302da155c116414f82fa069c0ba85550dea07e4128814f039e06e402741f985de32420e7c1cf04a2000c06682810dea018c094865f029e013c0bc8eaf05da396422683231ee607e444c8b2b11f107e65478883113a370444841cf84a204a400180cd1a7a1c4c91d889282fb069c0ba856102f906e625d818082fb1fa4031865f09da33ac299817d17ad053e00180cd0106112c44c88c3029e2b820d3c1a7009e05d4041826d000603342258c5f102e29cc9588cca834f000c06688230a4a024a0bac44b0252000c066865f02ea11643ef826d009e0d8c3678815067a4ac472088c082eb069c0ba8003019a2fa442386f505c6024a0bac1a700060334140844b0252198c4568897016e0b440ba8001163e2e543c9879903b21e6c61186f512f60d7470481b9111e013a0dcc12902f207f455782a7002905d600181750199069e00180cd089604a417684eb112e02dc0d3800100c623cc1b190d4834f000c0668b1f14e6205c77d8c5f04d905d6031824711e5053e19e87928253000c06686630d3e1a64000806303b1043606588c081bf018c00040dd897e3572061ca730f9102a632b834c805705d436f4011890e07e2001c65f0022000c2cb802b0a9213b41e68cce80570374001859700561f14055804f02f202a436086bb0186000424186ed04da12fc60340dd8056000c06e80ab009e165c55940dd8006165c08680110cbe13b42a4851704620f340d3400381ba152400184ed021a004432f8633021e073c0dc8d4d075e10b434086871f4e0e1c79b40dd8252053c000800301be344420c8f2d0a9e004432f837f0dfe08fc06e9236847f000c71e80df0a9e00441388385071e3cdc337414f82522d0c136812902f2013c25f814e842712fc5e54129821a0044001802b0f8a04a410986ed17d20e92109c02b025202a400080c30f8a09b469486cb102a1e6c22e821302530044001802b0f8a013c2258129088e155411f8063083209b49588f2d0eaa00841e384830a0108fe000804f0896053e01587c5179504a6086802b00221f141d2410d821a013c001828300561f1421a833b05c609b471e867101861b6c00080e7897e0c246c240d797d62242008c0030cbe0bb49398efb002209b406b84ed01ce00ac061800100561f1420340d78006197c1768efb04da00ac3e292730186004406b84070001039e63c86da80b72fac44940038006020c0278ae50006020c027817901ce00ac32f805b0df60d04226814f1781016e00180831046013a001c01b0056039c3e288e50006230c13e805b106a34d46518dce80b7006c4728003118609f407388af005623e400087c50cbe23ec6e088f7108215a444c8ae517d6013c3c882fc800710d45568002805700ac0738129009e020c3c5826d0df20004348805b248e0c2440a405b8f1600ac094804f0106006c11f805b0376039c27980010622197c13688e50aaa14bc2f383b6847f04a4027808300562394279865f0aaa1ca427982091c260a5c63e412995661bec4a3812912c2251411f812b18f2095418f8581062508fe32b823e8627197c417852c825300ac073865f083e38d2015cfaf06260f74087834b083203c4094802b07c2013c1e1826d08961a447184429828e1ad461f82030639101e36180b71bf10f861898d1f07c10c4e32f8407062610a42798bfa8853197c71a837108323ebc7a4826d080e00ac0788d2908ca1e6c40a9246880f0f846d6820b09ee036c19f860912b90f8608783dd8cbe1c2a1e0c41901b6498c1e984a31f1212047d382030cf20c7c32b91d6876f12fc34b8c06825b13dc09643098f36223a183ca73163d0bde34b848916c90b9634b86c284eb32cc022423f8b0a03fc18f421389064ae20f6c61303b212fc00087650cbe039c0548e491411078606688de83b309b449441cb830e20920bdc18d110e0afc14e811f0a3d059e11f85f2827711040e583af0a26458a068c4f713a102463978090805700ac087406f8cc2403a025c4ed0cc225dc327878c801b051c358800c80631b04006c75f040630fa000c00d121201bc48581e1027619a43f88a371422012c4828cf1000224343b189070b36290447380cb07820342000c06f1216012c678800d1212078433487ef13d21b1413a800d00de242c48481e10cd21fc45088001118a012c6788c89120a) (q (ReplayFast.packedGroup 6 0xae74a8255005512de15386ce89631bf48ac44ab8dfa0d042558fc70d7e17fc74f415f854e057c25844b38d761ae422c8a00896335740ec44ab8dfa158a045c497011512a637e89ca894f11e48958000894b2f243f990e508f50fde03583cf889228aa0afc4f9047e0bec2cb86ef12ee1e3435e815f000a0fdc03543cd8cfe23b217dc17d02ea16640754007800e23ea15ac17d0b3605d212bc6070b1e08c6129806c8357094c2c785950b920ff41ea4143890a1c1a086c10d118502f62468be680e303f40d580bd01be199429c837f09da050c464869b00e1050e33089c680e302f407e81ab1182199429c837f094a0584157801f0196230c164807d09da1984038881f078e037c15a8231117e007c0a189c307561f5400242318502358a05ec1ab01fa19a405e88c10dee03f41648161055e09dc00f856b15322b447ad8e0304620e7a05ec4ed1182157437b81ab01fa19842fe83cd1c0619a405e86e883571fe43d787ef14e21fc45088a2901be34f45f58b1f04ae232c0d5803d119e03346378c490d5608843a0425781be1fc404188c904ae233c1148baf1d99095e69e82fa804f1f3c01341ab8356129c45f80df16061a6c11188c883571bc413d84a9175e06ac66f834106361b94373825702b20f3a069c27b175e0d0406944a986e222fc5d784a79caa037a252c66901f902f607e86bd0dee05841578277017a1bca17dc3090fe109fe13f9226815313b4054426b85f609aa063c4c3018d10ae01e842a870700f41c1407b81a201ea09dcd090275128e37884fe87cb1bc41f24487807e4a3222dc45b096d120622d84b28013116c004447f88b612c220fc45b083d0f5622d83d4800311fc000447988f2000223dc47b000111f684e80008217042c00044778d5e0002234c469000111d6251800088e7129c000447189560002236c4710001040e081800082130424000446b88ee0002232c4a500011166254800087a70f4c00043d187a2000222bc9c10001106620c800088a71a8c01e8c8888a31a8c01e86aa889f1a8c01e8bc683d31a5c0f4439189861a1209ec6910279074616781d080cb0e4403240198ab20062226c05f147d112e3518af2888f44bc0ba41a992f206a2073c69101cd10d62b587e688631a3c21844338d62321a216c69d184910ae31b810487070e0c0f0441d8abe11d2184c691061104ee1ab813a8837010c3f540bb8aca02ea0eac55903a90d0e0218342880f1994094416b889205aa12fc55104bd1016276852a88030a0c28c43f78bfe2dca1f2c3510e850f863968c2687bb1bc45ef43cd8bfe33e21e3c56523690f0e16f8856878313cc74643b789e631f21d2c5fd0a890e6e2e385fa830b13c40c242638106098a1c7cc3702090e16276885e86ff452c07e434da23a04a21a5d13500d50c8677a80ea862744c40824311a22a078217ecd0f03b10bce69681b885df120400042ed812a32a2171c6990d9d06a60228ee521be43fc0d4400380061ef2070c00301c10abe0018752820f000c08342a780061d9214bc0030bbd0a5600187808513000c1fb427180062042136c0030835002e001800a84bb000c2bd425b8006178a128c00320a508fe00192a0847b000c283423580064282116c003216d07e600190da83e3000c6ba41cf8006113a0dcc0031171069e001845282fb000c48d417980060bca0bac0031241053e00187008253000c49341218006115a082c00311f903f600188cc81f3000c45140eb8006244a06ac0030add033624488ce8137043c17387ad21f610fa041c6f70bee19843b18ce11f8a135a037c00308e6237a035c00311dd018e001806300021d9401e89271a461172028c01f01f500f601e860f00c6420201ec0511e92181c01e405398f2041201ec05100d63d244b480511e9207c4035806f010631e404d80010d22014c2c583fd09ae0de406686d518f200f4296806d0e6a06ea066c99d1e91026e01e83210b220de4564408380a201ac02981f109e601ee2c7809b0b1901be028806f215a3d22037c05103e20dc47a4406b80a207c403584ef00a601bc02f846a80df01bc7a4406b800601440008691124e01ec88e89150b2e020c16782d5119e229403588f08107000c02880010d2225fc493407b80a207c45a18f4880c316fc3e9405380a207c43f18f4880a3018c287807b18f2042c10584f700a2165462b83d301b5014603d80630a1e042c63c81090206014c02880610e2a11dc041405180f6014c031850f0212042c63c810300a2020c2bf84791fca0e6a041c4f722e220f402280050d12341a028c0630a1e01ec08485f90106042c10584770f720142041c00303b21a34493405188b6020c031850f00f604242fc80eb021613dc63c853b16b2061c0968d07210a0142041c9150d1a048203dc0630a1e31e406680831b5a27044c280f900c6143c63c8083063e080c6d689c1130a3e24241868d03b201ec4808917052a2b72041c0830d1a018c07e4083819a018c2878fa707a226e404140cd80c6143c63c80cd07a6162406d8320819b018c28780cd090211f44e0820b055e1cb46d640cd80c6143c63c812908022f6c4e0846d09063e2406a8087019a1a3407e412984063a3c18f825d046a164c32a862f0901014e031850f021611c4031850f0212040c144820b09ee0abc1f9872d008a08f411980531ead) (ReplayFast.packedGroup 6 0xf469e81ed9616413c3f782bd167904be425812f01c20b3c03888d1009e0c840f68d3d170d07b640b8b1d164107561b18edc825f0d2c15782cf009e0dfc4a2803302de05ac18986650fde27a44ba812f08e203dc45f412f80e2317c46840f7820636b404a8138809f0abc07b812f02c23a1c02782c9069603962a6801f00fa207c0028d7101c904be09782af01ee0b3c0388161009e37940ea834a825f04bc2b78312825f03dc167807111a205842cb82c9025e16ec2e28e870b8605bc46781ed06ba0d8c45f8fa7029e0e820f6c07111a2125453c412f81ee0b3c03888d10b2e0384763834b01ee0abc0b0804f03aa03dc167807111a20af40708eb1109503de02782af059203f413e82cd01f2084c07980f704ee17342ee85cf007a04a40b7856901f2165c09780db03c2377c431412f82de09dc2cb839d06460a9c94b40f7842603cc07e82cd01f2013c2cb82af059205d4097814f01ee05b40b780051d0e09bc0708235100627a40f64235825200f435482350646036c1cf40f7825e084c0a78129007a03f40278597059203dc40a8a11067a1aa40f0832309b103de0978213029e04a401e817501e603f402782c9188e03dc1d084b706c6078419f8e8701c207b61538b8681ef165c1ae80db00261b3c36681e102fa12fc2f6804d0ef23a1c39e811301ed04be02781ed238601ac07e82cd01f20abc00f8565025e00620f6c21301e6170c070869501fa0b3407c823b02de0a941aa817504fa0b241d086b11a721a546d286cb03da0782109c2130b9a02ea109c5970252037c244803d248203f2027c04f00e20b3c03586610c22400205dc23b06aa0a5a027c213055e0b2407980bb02ea03f413e82cd01f201ac00f8565009e0c4c17685c301c21a5425842ed8b2e00f4094814f092a3dac40189e90a1e3a1c0b782a70d9e38641ae81e1067e0e8205dc34b0176044c109884b05aa0b3c0b080f30b2e0abc0b5831305da170c01e88cf092a3dac401880d13d21ebc79f8c4710fe34f427242ed82c202ec157801f02de084c42580f30592038440f8eb101620bb205dc161055e15341a5801f078e02ec3ea80448adf032c1a5456190a6115a2aec3550ce5084e2cb82af04ee157c2e685dd0b9e1574079803d055e09dc1098161059e233c0b780f300be01741648d3d0ac22054508867d0d523dac24183230626119c1ce837b0612040a2b0ca4b18be0d7445f8fa70739084e01e82c901fa04a416680f902de084c2b0856986ba0d8c1ce8fa703c1158615386cf252e20541918299065228444b381e10cfa0414081848308cd157603886f7059e2a6403545578ca211e22aac10308f50ece3f789e9097e12241d9454f87a211e22a4c355080515161e9858c8a5f14ac2b582770a52190a295c5ff03a914a620781d48a4b05b4688409182c2031442583130cca1fbc53887f113da17b422a80908a37040c00040918c060b3c0484519803e039405d42f3820e0b3c16a837f002e227458588a0845b15c43f88a37207608b216cc28f05b20bca287c17d02ea04a4153872a8a0f159400f804e8a03036c18d44d981b60e82211c31b0cb211ea1bec3690ba509fe16680f882bf09fc0f040c382be03ac06181d90cc219141be435b86b614521bec0c303b20ad4094815f01d613b42cb806b0a962c6c1adc6f10c9100de01b8177083e264211fc6610c89083e1ad820e8187030c0be84d9020a08fc07e84230b2e120c24a837d0251108e21185010f0912c669c8b4e847f1364082817d0d8a165c51081e109620ad40ba823f025112c651081e109b205f406181050a021e1421185970906125425881288a031a543f044ff902e1a5439344f7880603960b780e489e3153430090b4862f0c5c0858f10862f0c5c32b810b06350c5e32d85170a360c5c2b290e105dd13ae7d086bb08b23e8a274cc790a8e13b420e824306890d2643985471f4e29ac1a4836f06da2ce433743498a8e31e453587a518f213b41a4831b01fe3772121c4f1186907d60fa88128023090c00844df89da153463a44db814a04ea26cc15f01d61316065806a895311c4262445b8216000217dd211005508fe15381d9205a2e1c2418ad2818709b4061815f01d609f407e833b05c21d3417840c384f6192c0af80eb0b2e03e4136827d01fa0cec11f80c309060d5c09482b50952136c2cb815f01d609b413e80fd047e030c1ab8129056a12a413d8ff508b6165c0af80eb04da09f407e823f01860d5c09482b50952120c19d80f90c96010c1f781af05f6079a254c47508e601140d2903f03fe0b9c4ad40c3847e057c075826d04fa03f419d827b0b2e1f2c09482b501861064254831b000211ec1fe80da8953040c08584f1033a342c0ff903e818709f407e826d0b2e1f2c09480f90c9612240618a0b05f70a9c26c40c384da09f407e85970f9604a424480f903b212fc061423f820a09f407e826d0b2e0bec3e58129092a0cec07c827b0c9612a4082827d01fa165c3e58129092a08fc07c44a989520adc26dc2a70056136657080f10ff912a60828129092a03f40449211084e282c3c481d908ff12fc3e442fb81f209f407e817d0b2e0bec09489cd095207642bc817485f7120c07c86a308fe08fe06f81d904fa0a9c061c0c315c1057e2cb84f9047e0bec0af81e10dfa32da26ac12b00120664262c4590089))) (q (q (ReplayFast.packedGroup 6 0x29c1c2854d13de0ebc02282e7036a138214cc9790c3108d632c8fad021d0566000847902b22ffa0a6c059029a06e432c865305a21ed407c8b470729053616480591d3606e416880f8825f12345ba407b80f6250208bc33b012a384c06d800502122f1207dc1031a02042a026c5e703f60a92019c33d06c62054171402d855e00b4019804d025d03ce39b897081c31cdc2c6406589ea302a023c6fd07023c2c1bd86bf1d3e3faa016c01905920abc097834b005a01940ec804701be04a4189848d007a05d407e80c5054e038406c82990d562ef450881630f2608d2070c78513da1e2453887a9022d011e1a580cb005a01940ec8019008d01960168019025200f407e827d00ca0a9469c8b5080cb019401682a680cb00b400c812902ea04bc157834b003e03f413e8033059201942248507064216a42ac807d01f6074c24184890832025423d814d000901960168019025205d401e80fd025e03141898495076a109c6f18299177a1aac53b8098803300cc0328a010d8200b40198019094603cc23284bf0d2e120c0ba80fd04fa3ce439380e11aba0d743cf81e1176e10a200cc065055e04bc1a5802d01fa09f416482cf003203ca167ca0101be1bc4240816f026a0e84654837101620784153869f1b9d00661898065055e04bc1a582c9059e0abc0328471008a09cc500812f00660d2c016817505920a9c070819300310cde19a8e7705790cd632b831f82160c7a00cc01f0ab201f42798095234e001400c8aba859f120c240816f026a32a40588b79163d0196021804106960abc2ac83ff025e00b41a58335055e0a9c2ac82cf0de203cc020801f02ea01948ce80e1805a03f413e80e109fe2e1a19ac34b07d60fbc09782af003e0cd2167c2af025e0d2c00f82cf07d60fbc19ac55907890b3e01986b8859b02541e88f4f000211e40ac8206857b080c61880db08da3b6a13fc3d301b509c624b8493067216e43bd419789da2fc2096c197036a04b20fdce1309e603442c683d307a2036c0028fa700a507b62f6862282af09a4166415582aa139c52287a90f4e17b450889e9048219f4623843882ab114c24d8a84813309a46cf402d805a0d2a04ac4f30c121512048c1550b1900b6157812f006614bc42582cf00e22344016803d1a7a024418980cb06420dfc0f64091859e04bc03888d1005a233c01e80c5092a1c8a026c52f069500b604c82cf00e2234401980950fde27a40ab884b0122317c46886a3117e00b4816877b08ca1a5c1348c47009902460ab82af059e01c446880950fde29c44f483130696156469e8445073e0242016c335005a0cda0abc2af059e04bc019809906460b240ab4095855e04bc019809906460b3c164809502ae232a04ac095057a199204ac617059e0abc0978033012a0c4a0aac3d10089026613f81fb013209c415782cf006604bc1a5807111a2007c0b584490cca1fbc4f48c5f117e05542f38de509e6163c2c68203165e01141f183ca84ff0abc2ac834a83f702642f382710ade14e41678033025e0abc1bf82770c8614a41a5409984fe14e413882af059e00cc097833f007a233c1aa8a110d56120c1ce8243013207ec1a5439d859e04bc157837f0696007c224815486ab0b3c03888d1102a34f4365433f84fe09c415ec539142e0af4257839c857b14e40198a170d820d541ce427f8cca1fbc4f48271059e01c44688033127e22fc13f88cf06821b04776846484ff0b3c33287ef13d201c45a888d080e714ac0394271855e0b3c019812f062609c4425827f119e0af404ac34b067e199409782af003e0b3c03888d100660b2429c837f073a13b41e3881f0a9205bc58d8519012a02c481082e508e204e219fc0711bca1564279866506fe18741e385491a7a1b042418a62857b0b3c13f88cf04e20c4c19f82bd073f00cc1ce835512ea11c4360439d859e04bc157837f069613b41e38402867f14e415ec7ef14e227a4167807111a209c469e8c610123024415e86d085db27a4166cc470c4509fe167807111a21a341898495166e1aaa138c313055e0b3c03888d1006604bc164827704fe055c01e8271119d055e13b807111a21bf48c683a70906058c3b684b302ae22fa13fc2cf00e2234413f88cf14020d0445f83630d320b3429c8d3d209d0b3637e82af04ee294c1a5427f86260b3c157807111a209dc019868d04e3125435588091006203451489e90f5e199429c8d3d009f1b2c4fb84e2806704bc15782c9009e00cc13b8161069509be1b4836b0051084e13b8a510dfa15720b0c01f0ad63d6c11981f2825f058413f80fc806704bc019806a840f001410383b683a704a401e8b74806700cc06f821301c21a6c097804f0bb60b2415780fd04fa0a9c39387e10f3a1eac3c2879304de058c0e98313090a13920e9c01f03a509be06f801f046a04140e9c449052e074c5004235890a111421380b10e1d084e097803304261bc41384213825e013c019804781be03f413e8175064200f40948ddf082d00ce157804f025e03cc02382130d2a1a6434b817d03c2251401980f782de11c407b421381e603f413e879d0f26205452582bd18c1011e00f80fd04fa165c164803d0252176c2ac84f3054e47ac08284490f3a20543658c5f1496179c0f0835d1a3e011c0f982730bca0fb41f883ca825f013c19082cf109601c41bf88d1025e) (ReplayFast.packedGroup 6 0x35c17d80b311f5035e1418941197a484403340b3820e345433287ef13d21a5c50186cf0fe228e417d88f7118622bc1b5827d0ba605ea02dc05b012311940af405b813e0154083906d0fde29c44f487f1146e0d0434b82490b2e035c02d89bf1821015602a83051b4e1fbc4f4806480ab01543ca8055060a02cc6f387ef13d229c42648090866f06cc6e14055860a015445088dd05aa2dea02ac05501660c1419b8de70fde29c44f48091844e24fc2f38090866f0cdc1aa89751bce37ba19bc38f0c760e9c46a430581660b7c02a801b050609cc54b8089242225041ae81930d2e132436788170f1239ec16b40b3805a19a43f789e9066e019419b8055005a19a43fc87af0fde253c4f487f1147227b417a801b098600b40b288cb114209f4658808d060a02cc5d3821f0c49059601686a3170e227c464827d19620c145d3924d043e09c40b24337866e130c0168dcb0cd10d4e10f8270866f015400d82fb03250c86190847b0212001217dc02d04f71414334427386a20a0c53782fb152d024616f835109e60b5c238897921ce0242113c4c3218d07a66ad83530d81064e0c9815f8682057c8ce84af08ad064e1a0847108b22514022820304e6064c19b415f86821b048ce851b07a6161c63c80db19bd01560f484a708ca0154032881714520b5c016866880cb130c41c4055894e07a413d84c308ca0b5c01686690fde27a420c800f0d9615640af85e714021b048ce85cb00aa194c236841908ee386c1138cf5010d01562ac806500aa0efa253c4ad094d0bce1798664895b0b5c2568582894f07a40168354871312fc41c43558cd21fbc53889e9094d07a60f482df02ba0a0c1c441e984f600b433487ef13d229c41aa81e908ca1064816837f18f214d434a80690d8e396a29ac6690fde253c4f4853511421e5405b8b0f0d9606c42ac8b348a6b19a43f78a7113d2151421dca67113d07a601681e886ab0d0421d846508320d542aa919c887700b433487ef13d23bb450685e706ba0d161a08d1f001a467463c834484f715bc13d802d0cd21fbc53889e9024214d42bd8465087515ee01684a79dda28343648b7b07fd10ee20c843b087a382c25345798f2a2dec46e453582420d0429a8eed141a179c1ae8d1f001a00c40878da9087514d61a0846506aa10a213dc56f04ba0d4416f809f05ae120c2328c3f21ce09ec29a85790fde1fe44f487af1dda28341ae86c91d4e473229ac8a105aa14d22b7c56f005a11be334846f0fdd15be12e88ed0ade15e65858d610cd915be3f887ef0f8627a42b7815b154e23aa2b7cc5b02ba0b9c033455d8aba23da2b4c8fb19563bb440b8a290cca19a44728541115e071c016455d91f2230c00d90368a9f22d42cb88868a8b2e1c00984bb06ba11e4889922a8a6b249446e88a106c6267a296c71f0aed049e093806a8a571a6c294c27d1ac51306260813f09c9146676688f8868f31fc2f9412b9eaa0d1c14184eb14a23fd4095802a8a0b1214278c4bf0a090aae2d684f10555089e113847b08e2011207ac9ed01e9143e57a88bc8a13168c6dd40f58f36109c07a845e844f11642a741378b861ae44ed813709de163c2c68227132e0112283c5c30b1e163441d90e1104913fe782847108b23a5c6d744f59b7e2322275c3470d75139e7d084eb08e208ea270c91109b72d3c487437f86fe260c6f28d3d1825136676b870489730f542c944b78a8e13b43248b60869f1dac1a7414b8d2a1fc43f78a370f8627a429a814a8123251404844af820636b2029c20b00a5018603085f0884719a404e87f087c708ec35981030845052e5c380130bd2052c1f144a5a30e4844745423189de181c2c78661138e1534118424d8a1212d206aca7101be09f41268e5a80db01b430381b501aa14b224bc27d1b1d092636786cb06ba179c018411984921b243cd811883d307a433441198d2e0462249c3d1000203ee07d81090bf111b60da84b4888b048471683ed0875028e08183ed088210ec05181208887231c902837f09f510e6081823a88531064706847883d31fbc4f487f10f36283417a8eed049207a21f1c011136d0f2e256841907c60f2c21e43e388320f8c21e43ff97d622521fbc9ff1dd90fb60008bc908f50f8e20c84a7094a10ea09dca6502750a266d4828887970f4425343b7897e413a1d3c699209d05360168351029a1b021d0c14b1ea10e7e34b84bf18250e760cb84df075e30fc839438184fa0a82099c045187e10f409986c0869707841368cfc803312b400c841907ed057e0218041233a25142798341059900660af84ad008200640be919d212a0d040fc415f895a010c26d835105c2029416b8cac80331a6c50b84ad01fa01ac1d484490886022419f829706460d0400c815e867f05d40ec9265169d01a60348341001e292a034ca0d08ca1b14360859709861b3c36880690696003c19f83551232032c60c83f486f700044d0831c86ab11943608419233a1724081851b07fa036c25c433f89861b3c007834b141a1194360833f06aa46742e4810309710d5657386d08697283423284190d82165c23d86c50d9e1b44034800f020608ec8ce83f51832246219fc35d141a119420c84bb0d9e1b44007834101b60ff428d919d15cd0ce6090843c86430f4c23c431380d21b3c32591e0859f0cec14182b705660b7c57d8e94855f)) (q (ReplayFast.packedGroup 6 0x1fc08c802d02f327fc032411988ca106481680a3047501fe23281bf1c4628041d783d107b100c603f803105f623ea03fc119006201fc049802d097e19a43f789e9170e05ec47c4119806201fc0058119027713bc2e1854b1c762c6c6ea8609075620ec25c411989de0f3428385e7182d01fe03f8031001600b433489750ad101fe00584ef0b860154175802d02320f1c2b2801f0486152420184f71c4605bc6b8807f09062d5400286691cee1fbc315820c823312fc016800b09de170c01886970cd21fbc4f486cb0bce163487081968063046401680310016032c1e68ae7073d00c608c800b0b8613bc112853920da1fbc4f48eed141a179c1ae858f107620941d783ad140200c483a4119805a12fc00581bf01961a5c57389ff0d9501a6254825080ab015445082d50cd237c43f7405d811a281c191817880ab002c08c8d1500ba19a43f789e914e204ec02a806900ca07d61a8861504e60a0c1c3831b2422040c33a823b095240b202ac13b06a2002c711805502cb12a40d2897906ed0156005813b09de170c02e81191a2a19a43f789e90d2e12fc50686cb06ba179c03d80548277017408c8d150cd21fe43d787ef129e27a43f88a39012604ec2618b8702ca23e209dc05d0232024c68a86690fde29c43f88a390016170c09d81f509521164113824b89de0af41e9848683eb388c0af8323077105e673d8e22823f057c238811e8277002c277805d0232345433487ef13d21a5c25f86cb0bce38ec283405d80160174099c35706a204ec360405d8232345400580cb0cd227ac02e81191a2a19a409087ef14e201a420c8465088a10f2034ceed17d6352a02ec1190016089429c906d0fde27a42a5812100d20d7402e809108ca0f2c403405d824213bc2e181791dda179c2c7858d1076094c4128537075e194450083d50266092c02e83988233002c5e181f504ca130c08c42698d620f8a132c1f5005a002c065846e83eb00b400586690fe21fbc3cd89e9037e13bc2e1854d09be07d40c984a9243609462a48e2283eb1a5c25f8eed0bce3084500845d0906388a0dfc5c30739051e1a0847b08721b0208cc02d0cd21fe43d787ef129e27a43f88a39107238640b2801a801f0d44053846523390036500919c8017002c0078147001e00340168578801f003c0058119001e003446c802d104d003e006800f0016084411b87ef13d206fa0f4c351061506fe62f88d2801f003401689350fde27a4032800d0a76003c04983ba801f0034016893500162ebc3f8853b146e003c0de81bf0d322354469801f15ba120c27d85970ab207a20dfc53b126a1fbc4a789e904d200ec30189e1066e125c45f40558fde27a425f8a0d1c3205ec31d400f801a003c0df400d801600340a3800d09a600340058055028f08444764055801a002c07b85710d2e232c01683f70cd21fbc4f4894f1bee0744030400d801601540068119842223a2006c00d00aa00b415d890e80ab00340058055023214ec01681470d2a260c52c8c9e80ab003400580550233084433d8e8080ab0034005802d05ea24d43f88a370f861fbc4f4853b00aa046400d8add090629820a3c53b126a1fc424b8dc5119104661a08465083201a43608aa706ba31441bd88eb08921df463c911280ab24d43f887ef13d214ec1cf811914190036005814703ea01540a388b305a6041c005906d01ee0bd4006817b11ed051e0058251005a051a128c19305ea002c108809f046e05ec00d414783260bd4006801b02f619a2006c3f70cd2179c3f789e900190156005814700aa00b40fac211046e1fbc4f481f480ab051c00589350fde27a402a81f586823dd41468e81128a2bec40984011d2a0d7406d84d5141a0cd473b40558016051c02a80f781ee047e4a284f3205a025422c82bd008903de1a080f680ab24d429d87ef13d20bd434b839f02f6179c00688af023e230a006ca0d06ba1a5c25f92470682092400680551289047e49a87ef13d209a44a787f1146e14ec13e874b031a0afc2e98c41023e147c4df41478682002c0c98147005a084404f8283046e006c0a587ee828f24d43f7819305ea002c0bd8147003505ee3f789e90fe212fc02d414793d20d040a380910d2e12fc1249247128a1ac402ac16f01fe119a005c00b00aa34542bc800b00aa3454083817b11b23b8c336417b80aa345449a87ef14e227a40058c5f044d016e34b8485188e055c39d80f48017015400588a1116e244458487ef14e21e54570400b80b6015468a81070016243c81d866c8017002c02d80551a2a24d43f887ef0f8627a453880d70875052e242862a81af1a5400985e906ba07d44db400b80b60bd402a8d15020e1a8c0bc906d0fe228e406b8911123222dc46582510016063405740d780aa041c83687f1146e016c3fc87af0fde253c4f487f7180628e417a8d1501ae15740b284c702960fd448788b3183609941b4862682971fc451b810708861fc451c814b116a06b444f40d780aa041c83687f100b61fbc4f487c314720d0468a806906fe136c06b84650d822a9c2a740d786d60da425f84f5170e09f42e9817b116902ce1a083b101ad016e261805b01660c14101c341050613fc0af847108b201141018cbd1d2a0e1c764430580aa041c33287ef14e22b8444e889315ea2242059c055020e016c33287ef13d21a5c92386cf06ba) (ReplayFast.packedGroup 6 0x8bc3eb83510de23bf40c086610f6a300461d86570c6a0ada006c00b000e0f9441680df05be0034240800b000e20b437889cd05be0f841b98375000a0dc41a8920706b204d432b901f23a63144435860d0dc500364e6882d07ba10ca003c00b000e07f477e818109da00d401c8375005a003433440398cc2037c7618c3b083e3f32006c00b01be001c0fe8613001a1fc44f686f101a62c3428c40358016060400384ed0cc23bf430986f10a9a1ec4924800502a60d6c1f0872d0746076c1c9400d8de2181c09b4007801601c400682d901be08ac3f889ed006200d42cb84a3161a001a01ac2d90456041c13e87f112923b3448740318cc2060477e86f101be181c2798fc50356425c002400d801601c4006827d005a037c0c0800f0f2a246434d879d1b9e1fc405b866b114214e412e801f08121c32006c00d005a002c03880df0cd21fc44f6800f00622c341c740318cd209f42ad897511f1003e33081811dfa1bc4303814109e6088c7e28559000a01b4435400d8016060400682eb001e15642248050801f00b400580710cd21fc437880df013a360a006c02d001601c484a86690fde060425d8a7101be2fac06a889c8017002c006800f042223ca009c2e102de0284077400f801e13b401a800b006222f400989250a8219943f78a71001a229c01081a715c212ec479854b1d9e49b41e484a9165e0fec2ab9000806b002c01888bd002624942a080388063003c5e1800c8027003c099800c801f002c02e88bd05a60b2c005800d006208444538035001e240448b805d117a0b4c73c87ef14e2253c3f889ed146e249408f88e305022b8405b897b1a82022c73e862d03161812007c00b122e017445e82d31cf21fc451b89250a7600341a8801308ca1b042cb822d123e003c5c5901880d30e548338177168d0176006803505ae0b7c1a884a9033e01e201ac00b124a245c29d80390027002c492801303d20032009c917114e078c5f68934801b003400588d1124a00b4009803500ba01a445e80932136150442883410fe227b451c84ed00ee2404018854b00fa022403f86c10a2e31e4254883b03360c7a03fc4e7068208ec358816f020604e203ec27d0d460e044c6818904e2109203bc0cb023101a6016800b006a0bac02e8013001a13b42a68031078e007c20184a9103e115c072834f0a360ff40a3405d8016004c48f88d1005a108a01ac00b001a00d44794013805a003400589250b86004c45e909b10a240b43f8848313da2bc4005800d00ab032c47940138026003400588d104fa00b40df89010cd21fc451c814300620f1c0e582248063002c4794013801a002c46888a715d61fc43f789ed147229c402e890117d601fa006c00b005a0b2c0058925122e14ec468850f0016245c009800d120200c42b889250a76234416387ef14e2253c3f88a3913da09f401682eb0326238c19388f3003e11546a0855900fa015403485970a3e02543848005011205b42e98ca9016239f2034c7ef129e1fdc60183470c4101560de82610e4a3d6c10b8702801b00c400580910832119484d88f302d60f3c00640318016234401888bd124a14ec57a40318016249429d803100730be4480403185d615c400582c70ff21ebc3f78a711ad212f458f80b111e605ac224801f01da058c1cb84e509064672009c00b124a245c29d88d1058e1fc451c88a7002600c445e909b035a024448040318016234449289170a760b1c01688a70026064c47181bd0fde253c13e8d81016e0d841af80390589004e00588a7124a245c29d8bed058d002e0058055002608440188069079a19943f789e900ee019409fc2e11e3a175c22c902c80ef0b841a883890e9a0a0c740802b00ee2a5a034c0131786002a018c055002608441a8800b1c4604cc2418bc3006212a450e8c4e80630f342788664802705ec0188055018a002c01680690026232c47d89190d2a19a43f887ef0ff228e44f4894f0f5e311c0e88179027e120c3ca802f89c61394122802f10fd04fe62380c5205a04fc11d811310fe1e54272417998be237209fc8cb04fa00b435182f5068240b411d816f020604e4044844706a60a82009c02d13fe01a4032817b002601a40188179090612a410b8b4f005a19a43fc87af0fde253c46488b511f21504261827d09c61394658813f058634720bcc34102f6004c0498069005a00c402a800b0d4640b411d824b02de040c46488b511f204e413e854110a202243f8898d14720a840c482711709004e034802d02f200c402a800b00260f1c254801f0aca0bac034802d0682139c816823b0cd205bc08187f10fde2d5409c8a3913d2022412588c90702061c0f981ef071625b451e401380d200b40bd8031001619a43f789e9002620e425d81a10952176426f41a189da1534806856108f611e487084772515004e016817b0cd21fbc4f480690062002c1a084e704a212a422c86b10342106c0ff88eb08ae2e1c00984bb06ba0c5a128c02d0cd21fbc4f480690062002c81688eb0497139c5c3801309760d741344069805a00c4005820d0af2002c018820d175e00b40bd805500d2024c84788ab117e150442887f11472092c0e58bf51c45072e1918a01053a0eac0e5424b91a608362e1815f09521164125406989de08341e3856500d108962548e22841b064c2a6921a82f7002c06580310016)))) (q (q (q (ReplayFast.packedGroup 6 0x19a43f8833d11aa28dc00d88af16fa36aa020c5f503f500de01b803d8016351a01bc27d0cd2001c4678071018e2342018c27705d6058200fc49d0da500660058331093e023c7254015801624ca008c00b0f39003e00388f0801b1fd4005c03d000f001c0078a17001607a407c82a7000e003c0088015142e002c0ec809f03c2386440b8b63001a0d8c0dc826d1c4d0056003800f0266001c007801106a2003400a801908ca106400581750d82030c0be81d90bd201a434a80f9003e0a0c87b8544803f05f400681b90fda0782008ca170021005600a817d01d6076425f801f02ea01dc5c3401f942e003a00ac00f142e002a007c00706a2003c00f8e2302ca001c0078031002a076425f806d002a0414003800f0062076400f83511c46120c14186d8803f0054003800f0062076400681b9003e078403584ed0a963b3c4bc840300820a9c7ce804680630d445f28010803f00540be800f020a001c30a8031003e05d40ec803701e2012409f81f480931a5424284bf08be3c345c3403785060d44512802b070e29ba007c015054e001c00a8105001e038c1a88297006e0784006817503b2037470c881710361e2453987af0092031414684830952109c2728217023646c2024c1b9008f2e5407c4037801e001c141803702be080c25482e11d0206644104037800e0a0c00a800f01c60d4414b81d9020a12140a5878513160d44071829703b212fc34b8105090a0a0c1678a9701e20b8422f80b30f360d7457f400f802a001c006817d001e037c00889cd003e1a6c52882a71eea01ba007c01502fa030c075800703b2003c0ba803703aa078201bc00d020e0d441418035030e3a0415882b7242228941c38e69094a13aa01ac07709fa462c06b400f8d2a005408280070032003c24284bf04da355200ac00706a2003400580190222003c3b58015139a2f945288f75006a22ac44884bd247500d6006800700160064088800f002a0d445f289cd14a23dd468a876b006a0a043c6835d174a10b453a889c806b23641ff8b8d1cf100560058007191a001c005800f022200640068015117a03744554015802a245c48f842d11c500563b582d3007214fc1db827b0c75003e08886fd0255001e006802d000e06e407e800f002a1bc40fe8a17003e07c40758175052e07840c68e5f06462d0200ac015000e13140074015800e076400780fd001a06e4075801501c6041c0fc82a701221a5c1a0827d15421c9c2cb88170491005600380eb03b2003c0be8a1700f9003e003800f01be0054309800d00960a5c05d8a0107de13b433080370c81007e1a08229052d003e00a8007001a007c071800f027601aa00fc00703f2001c0be81d9002a03f400f80318dfa173465b4015801a005401880df000e03ac07e827d001a06e4061817d0d36370455081750a723bf42fe866102fd005600380eb020a03f400681b903b200540fc839101f203dc13e805c802b001c0ec80fd001a00540ec817d0d2a06e4075827d1b8205d200ac00702fa006408280fd0d2a14a2003c007006a001c50b8014807300e448b4015800e0064003802d001a00541148083175e1dac3308efd0bfa05fc29c8b04802b00b4006801505fa011a00ac007002a0bd41a087dd005a19a4024850511f1012601686690fe228e400686a304f6230c47b88af04fa2df40578886808f245c4688db9117900d637e85cd096d00560068093117e235416c805a801f002c10681f8801b003400785cd0abe3be437e827700a2294c50086ba801f003400780490029003e00686fd001e06043c680b91d71003e006800f006a098c37e891f11a212f413e869b0fca1e5c6b7821300e623ca007c00f0d8a003400a802d006a011c17a8a170036016e2648697090a19a42b689ff0fe21fbc50180f50e760bb2023c00d0d8a0054016800f006a2ebc34b8d46806b0064006401584ee1bf41a882df0ff60f5c76a876d02a2294402382770dfa15ac52980731402005200cc6fd0069003e0758019020a0034071817d0dfa0a9c00785e70ac6084c03a80f901fa2cac38c400f854e0034071817d0d2a030c37e834b0256003c109852f0955006650b800d8016003400c81d90c2602ec14b8a0107de065a00cc00d001600640be8bc301fa007e13e8695001612c40ba40198016016c006800b098900460058351052d003e07e802d0021003600582a7001a003c0be801f00fe076406f82970d3628041a0801900dd01fe00580eb001e05f403ec175169e01de40a87c3154d007e0058105003e076406f82e90a5601c200fc1750d8a1a54758833f016e03f400b80f8801f00342ac800b09e6003c0ec807700fa007c00c844902d625148d383c880fb03e405b807d08ca02440a6824703c101f617289d70bce0d741b1834503c101de007800b03b2016e00682a7020a016c57080f9002e03f413e805d032601b66ae81e080bb1a5c6b1405b8016041415381750f2629cc40b8c5f03c2016c0c940118d2a03e413e8105011a1e743268a750a5a1e4c50283a106c60a7c10c801080a31bf42e6922907d648c201cc83711b100d625985d514a212a454f400d80d6002e003800b105a27341f280df006a120402880b5007204d41a88285007e00343788efd0302198413c8c01187501460068031001500e632b850b1fe900d6006800b000e27344168c3f0466) (ReplayFast.packedGroup 6 0x1fc419e80f711b502be2a384ed0bea02ba027c75d097e125402780bd0f5104ae07d82ef07a631e4280412991aa031c05940f78fe21fbc50889e908a603da08ec473008903de151814501ed02be2dd813080fb040c23983ec80eb2f8413a4063899a0b8a02dc12b0f42018a018c05d01d6001c018817501ca037c026c41710061dfc031403180ba039400380df091203f404180c304fa04fa003c05d03b203f401882a700b601d4083820d03c209f400381e902f9001e07280eb02ea16a415381d903f2001c20c8c79009a205450880b90cfa0c8c24183211982135c66683d31372116a026cc7901ea04440b1835d0099001e07280eb02ea16a42448006809b179c2798c57021e01342c38c6b08b501d602e82a703b203f407580e50062084c0f080af011e05f403a8817102a2c74508807d037d01d602e80fd0252076415381110062039410981e101fa02bc047817d023a148202dc05d01fa03ac03a80e502ea16a415381d902722024405880300b6300c4f48181082a04742e9875704fa16a40cd86291a3a126c09f413981ca05d42d4813922f6114c29e85670e8e055c40b8819163a2d8c601827d137e1d640d986210e4a099a0d9c5ed03da06cc1b582c082af03940ba813922f6114c2b3815680eb017415381d901fa084c0f080750253200c13e812880eb03ac07e80e5006202bc047817d037e07dc40b8815163a01d467241f781ca03ac8bd80fd006202bc047817d22fa114c07bc1f70a79023e101880313d203d40b1835d021e0bdc04740af8c2e03ac072859f0082122407b879b0f42205440681810222114c05787cc8427076407e820d80660392101c67d03ff31bc241809e83fb04742e941f9836e182c1b682091d8907de08e852106fa150a005c00b1ba107d600582ec825f002c09741f380162afa04cc00b0131055e005815682ab002c0aa404f8016013a0f8c00b0765074e0058a68800f001c0e941ef8016122a0f4c00b067d079600581e4817b002c05e41dd8016413a031c00700c5076e0058dce83ab002c0fb41d1801615b2001c0070005072e003927e8393002c6a941bf800e0a520dec00b177906b600583028357002c12c41a1800e148a0cdc00b04d5065e0058ed68327002c3a5418f800e38720c6c00b099d05a600581688313002c1da41818016280a0bfc00714b505ee003842a82f3001c1c14177800e0d320b5c00724b9059600391fe82c7002c9234161800e46fa0afc00b23d5054e003867682a3001c203414f800e41ea0a6c00b21a5051e00590aa8287001c66e414180161c1209fc00b16e904f6005893a8077002c01d413b8016090209cc00b1d0904de0058c2a826b001c74c4133801634e2095c00b0fc904a600587e0823f002c624411d8016311a08cc0070bc1044600586ca81ef002c22e40f580161b3a076c007029d0396003812881c7001c46740dd800e229206ac00711fd034e0038922819b002c18040bb80161a9a05cc00b0d5102d600388ba8167001c47040af8b6a0c3a04fc41901f6023c04ec27f0001023e04780fb1f4e346a037c4bf00dd024600585b309320962047c4750925023600585b51ebe1aa2045c00b0e4d0176005805d0b3a01c203fc5fd0dee158a02ec00b0b3a0172020c597008202aa03ec50300eb002c148406f80161fe43d787ef13d21fc45088c6f0912165c0274037801629c44f484c91dda133c01b406d8016077202ec007119e231c468806d037a0174005844f0b5224d43f88a110d52048c51b853b00e90176468805d000e233c0378461000e002c4678499093619a461587f10fde28dc3e189e9188e01f42b88d3d006e257a03ec8c7119201f43498dcd0a7901f6005893f0aee0864199406f80de1fbc334407589323d7c03a4073801615d202ec00711a2233c039805d08c101d600586670fde253c4f4856706661d241408dc31dae06ca039c007118e233c2d9813d0cd101b6463806d0016001c467844f115239e43f88a110b521aa40918a370a7e12640498f5f066501b6003800b006201b420c88cb118e22a473c87ef13d21fdc3a887f1142228dc29f88d1119e01bc12c86a909060c8c0918093117e12646238333043e14240e488c90e0a17d41ae81fb197e040c28d8587063901be003800b1196253c4f488c7119e165c055859f0bea07ec45f8baf06c600ec26c406d8016001c46388a90a7e233c03680cd04b101b6003800b118e22a473c87f90f5e1fbc4f4853f11a2233c2d9805d142a024c31f84bf188e0474501874e80bb001c066404b8016113c2d489350fe2284435481230d06123c19989350fe228dc29d8f5e806f280c0304031800e002c01b80eb025200c40ba85a9020a03f402580df091a4902025c00b006200dc0ba81d9020a03f4075805d102a492c003800b02523d2c025815680bb002c6ac405b831e3912025c00b1d0a1efc2b34031805a00dc0358037020a001c0058129092a03f4075804b01be020c5a180c303c20ca444586ad01f220240188761109e06e2025c0fd009606e401880f900a3001c0948495054e2dc2018c0310a5d012e003800b02521254075818d04fa00644d5832f000e002c13e81d9025212541538391076a1e746a0881504de1b3a024c5530cc217f437b8277246e191c1fc86e2808f001c005892b20862afa01bc02d006e23dc00388ff1186)) (q (ReplayFast.packedGroup 6 0x2947ba90670882382c0ac403995ee001c00580ab01720c8c185803881ff0cac33387ef13d21fc451b812307be187c051c42f0a79024605581ad0172048c46c83df014500e6003802700460b7c80e81b10cd21fbc4a788f3004e370c469400b804e00e412e86670fe2284405e800a80d3249401d88dc8073002c01c8597105100e60418617001615c4013803901e6128433587f10fde27b401b87ba8073009c07084a10106185c33387f90f5e1fbc538894f0fe22844514800b007204e46378489097a047c04888e30b6a2b84272828109821c82018c1391201002e06f80ff004e097433387ef0fe2284451b85710326165c005800701be03fc013825d0cce1fc450881930b2e066c05c832300d200c20cdc00701be03fc013825d0cce1fc450881930b2e28dc3f7857100b2002e469800b19cd064e06f80ff004e097433387ef0fe2284451b85710326066c005892517aa245a005c94f13d2187c01d82db11ee0a04005419b804e234a0cbc979000d064e00680df01fe009c12e86670fde27a43fb8c030fe228440c981250bce4234513844f0b52398c05780b907b6048c887893f0341064e0038141828a160a07fc0df0ae2050407f8cbf0326009c25088f30cd6185c3f78a71129e27a401d822683273dd400340ff800e009c0948141094219ac3f889ed0bea185c06f84f30ae216342c783d115f6094c4bc8fc101fe14dc32882b701124844205866b0fde253c4f487f113da064c25d847b090600ec8ef41939b9619aa0a0c007004e04a427982df0aa609dc1318d9b1f8219a43f88a1101e6165c65f85c10176050401190130351050600386690fde253c4f491b713e6053a079c5f501e504a600385f501c2049465f80a708e63dd41444125800e13cc0a2858f15f625e486f80a704020b9a070c0070bea13cc02c80e080770a041b181970076050207fc0071f820b8415c809701420802036c0371249009e0038193025203fc065854b038e084409280df0cd21fc43fb87ef1422300c538819b026e02ec248848d091e235447d889911f222bc19584cb00da15042b380268337001c27686610b2e14c428b4193800e04a407f821101be064c08386670fde29c43f88a1101c631bc2d48c10832703fc6428163815620a406f413f945204fa0afcd131129055e0cf81a882ab001c22b819515a900c633387ef14e2068411386670fde27a4018810c828b1064279804308ea0b3209fc011034104ee003854b163633cc28b4131800e13b492d412f8d263bb2094c0ff01be020c414823f015504565098c6e81ff001c10886690fe21fbc53884d101fd044e7b58898821b317c45340ff844e238a07ec211000d03de51888ea81c71e5457088a0817b23a420b88ec8147003446c808d0665026600383af0a22014203cc32b0a7a16dc1b18693168901c602184ef1d0e0f447a74063800e3f0402281a500f2001a008c00d002101464bc82e721bd00c669289ce805b19a44a889ce8033003410d81c301b10046244847e801b0a3c003c02d000e037c008800d02ea0394244803102fa006456781048063001c303803109da003433082ff00d5006600684c50061001e00680e5000e041424a801103b205d407e82a704fa01440f7801902660da41b5809902aa06f41978d1c800f001c00684c480c30d9c031405d9a262282006c05d001a038a02ec06100e2017401680ff01be19a43f88a110ff21ebc3f78a71067a1e6c051405d80c201c406f8011005a017406586690fe21fbc3fc8a110f360cf405e8a710f5e028e0f28489014502f66b688fa80c300b400881a100ba19a403080c70219018600886690fde253c4f487f11422068405e80110cd21fbc4a789e90f2a09f40cb819301ee018408840bd9e7e064c05e40ff802223b205ec13b08a6188c8c78566815f16c4310821d0171028e09d8c6f0b5e14f439c81d3163e04545434011805a004411f8030812702dc0ed4073800a06dc337404f95ee1142019c7c300e50046019801103b212fc07280310126004405181050066076407e80e50062151c13b827d015e16ec02740af81ca030c09740a3802200cc01881d9097e039405180938226024a051c0cb097e039413b80af0127030c0eb403380220394019810503b200c4049811301862e6a049c0e5020a03f401880ff018609f40af4033806200440ec80330126044c05e81e08067106401880cb10e603f407284ed04ee10740578473054e00cc05181e080db1d9c29e848f0175004600880e300da19a2037c0cb001d0046018806f022604c433487f1142204a4480817f11a22e142288293002104a633481290cd203dc06388f8826301bc01886690fe228440898131017a31bc2cb8348827312243f789e9145212fc088818103a201840ea87c8817b032c20c8349017a1772098c03100de024c06588d2822716b441d892c80df01bc33487f113da2844089890102fe2344228829b0021044e3348113018e006a089c669022604a606388c282271fc419e812881ff17d42dd81fb055624b2037c2770062151c2768873083a137433487f10fde28444a7806f11a2098c19e88e31f4e044c6378597048631e470d84e901fe0d740e080868227032c05ec473014501be33481130062032c2a3806f08e602bc05186690fde27a43f88a11017a22fc464861f127e10c40a283bc817b) (ReplayFast.packedGroup 6 0x27a404388390026130c0d04087800e01640a0407385aa07c2012c013034245ec12e809110f645dc30f80a311d5004e00380730016345410880250d4201a416480a90622021c0e78013012a199429c84a102623c6c2ee80451572025c17880ef0a4a3bca04acee30d41021e003800b0592021c2a38f1b10e63f0417840878016128433287f1007e284409481ad031e120c4ab8323023d01ce0af800b0592014404a800f00e6078c09080810086125404381ad0cfa026e2cb80f2810f002c0f18809100629cc4f4822705aa0432040c00702be026a039c15f012a003c13b800b0592021c0e780a1015623cc03985e71a2202041ae8abb0646112c40189e920b9020685d8a7880e7001c059815f012a021c00582c9039e028400780ab00e60fcc1f382770aa6318c0288979012e032405890210102000463783071011032600380e9072e40c2039c0b304ee154c031809500160b240288087039e01cc0b68007012e35c407440738aa601ca059c00702be025400582c9010e073c05080510aa602cc09a8097078502ce0038fc104ee190c209805f1e160854536816f22da0112050c00704ee154c0798d9b197e3f04050816f236e207407483c11625021e003815f012a003c00582c900a209dc2a9805901c2026432185e71a22001c36b88f30156001c05289791ae2419c043832308fa0a1c05c4099800e1b5c05280990786104c0b78f0b1039026600383eb07d208f204ac00702be002c164821103c6017403880990bea025204cc00b00ba010c24a8acb0359025613b85531b3613cc028815f19f2001c7e081571bb101e65cb800680e3001c02882770aa601642c18007021e10441d486430bce039c08e406985a602d2031c5ff081a190a02ec2d501b9014600381b503d5011e33287f11ada2392021c2d5113100fe5148010807b001c16f8b3a8017002c0598281007900e602387ee805b001c014c4ed0a9a1b82013c36503f9002e014800b004e19a43f88a11005a037c4148597046203dc476402d804e00e433487f1142200b42cb90bb017500b600380290072009c334813f03421fbc4f487f10eea28440058385079a010c0d5814f02a636940b0803f005a044a021c029034200e433487ef13d21fc4508800b09f2010c04c90cd029a187c43d893f00f20b6c6554043805200e4334804303421fbc538894f13d21fc43ba8a11001613b42b8806900a216bc2d882270cd21fbc4f48365065a159c0fa4043805200e4334813f03421fbc4f487f10eea2844005803f18be433201fc00705c20e1407681a109da01441918043007e05bc1274043800e0254170838500c6010c03883d1049e05b410340519fae053c49f83630502179c6f680cc809f01744924039800e009c014800b080a0f3433387f1142200e461680070072009c014800b080a0f3433387f1142231bc003800d00a200e40138029001610141e686670ff21ebc3f7894f0fee1d443f88a1109da13e412b848913ca088404c88d3065a0a042be84c10e8a064425e804e813316bc2d28918809f08842d5875b09ca013c39088eb1cfa03242cd81cd116d0196173800680a3001c01c80270052002c20283cd027e199a027c4e31a3a23b201cc007004e00a40058405079a199c3f789e90fe2284406f8419034201940d580b90906048c01c804f0a1a11040538e871072131c24c80510656234a028c00d0fde27a409b404f800e003401c8029004e002c20283cd0cce1fbc03281ab0fe2284405c81230646120c06f81a113d2013c0ce8285154a029c1f887c70232050c41c404f800e013c1f8851300a1013e0038419047900e6003800d0052009c0058405079a199c3f7806503561fc450880b902460c8c24180df034227a40278039013206bc14283af014e20e40228143898e126410b81378a7a0ccc2e9893f0bde23aa04cc0070832026411e406593d2165c02780df00ca068208ec4751a7d00e6003841909da145c28a8ddd034a06741d78038809f001c20c81451f82013c08e809923fa0a1429380a70402061208ec0070832313c2d0811d0881013e003841909da145c6ee839b033a00e64bc82e708e63e7419c4029826e19a43f88a11005205fc05d4029800e009c09b800b0a8e3bc40ac86690fde253c4f487f10eea27b401c81432056169c2d28163009e064c6c3893f1c320cb42f781490051064e006838d11a9058e00385471de2056401c8163029d04de0038027001621cc7e0854702620114053828502b219a43f789e914e204da0acc15f0a8e13b433086f702b20e9207ac35d01ea35ba0bfc0272175058e0bf8cb90d4a0d8c49f82810ae603320afc0070a8e13b43704159889a06ea09bc007025e21cc2a3813112f23e7409b8beb021904de0af88e2825f001c4398fc10a8e04c402280a7050a043c239894d087a0b8409040398a8e04c42fa824d0b59002e0058163007103fe24481aa80c3001c02c807e807300e4005802704ba199c3f88a110fde27a41658a3701222b9c49f40398072002c01386690fe2284401dd0bb035900e60138039094203fc30b800b0156199c0d587f10fde12442478a37142227a44a7809101720cac29e88f300c204bc01d40ff8c2e00e401384a1001602ac33587f1146e1fbc4a789e9142204dc0d580910646120c08f8ced001602ac0d5803b01fe108208fc0070832))) (q (q (ReplayFast.packedGroup 6 0x11a4426400980260024006803501bd0026005800d0026002405580df001e009468a80fe804b025c63c806102de04f45b440098cc2037c279804b0c0e04040e58d1f02820de40044013801a2d0c005400d8016003401286650fde27a43f887c30026013c48088f711f2035c47d404f802619943f887f71806003450881ad028e048c00582f5093a044c10e804f00e902360d0816102a62a9c82d400d811a004c007802501fa3b8404a890111ee003447d40fd8016023401286650fe228440098097022e165c05d848301f601b448080ed01f903ee04b8457041636b41d8846b0f46036a05cc4f318f201a40da9190811b004c01286650fe228dc3fb8c031422002c17a801b1dc201b40a381ad02461274089821d011a01d648783f519c62442027c665009e1fc2036c00b022e165c24a80ba809f28dc508808c804b0094009800f02da34540d086670fde27a4055897f09c10096009800f00160bd42b8807502da01b468a804f0cce06ac45e88a7124a1fc43fb87ef0922123c5088c030ea229c401284cb0226087c0b380ae809f004c0078d150cce1fbc538804f0172003c68a800c80db004c00792810cca1fbc538806d0b5202e6689889c80eb002c009800f083201d407d8d150cce06ac3f88483142202e419180ed034203f6279800b001e31e40bd81170642072c25d8cc11d8634340ee8ac1183903ee0058059022d01d62cb8116802701d400980ab0cca1fc450881ad146e33a2068c10b01f9004e03a86650fe227b407d8012815b029412f80da80eb01d405586650fe22844637807500c6003c33287f1142206b424187ef129e27a451b80210016025c63c8d15015a0d7406d836d0162048421484bb062633b2058c5511f1e097c2078b39078a10dc05140ad8016018c33287f1015628dc052815704a602b408485510cdd018e0058097001e31e42a9812904ee016403180db01620c6a03ac00b001e13cc2fa80e11a2a199c3f88a1100ea165c0ff81aa80eb2f8403d80d101b6019c053807481c3057c07040fb8cca01267708a290091014e04b814506de014a07ac00b001e018404b815501f604ac05284bb01e905ee1b6820902ad05b60058159812e01840ac816d023f047c03340b192ca02c2025c66109e6181c0688100806b122417c817a801b00340254007806a001a06bc0d7000d05e6252800682df08d4003402b8056001a08bc117000d01ee03d800682db0a640034163855e001a054c0a9000d0406080800682bf10d4003406780ce001a0aec00d0f91056e59d800682b3057400341579026001a0a7c285000d053678e800682930c2c00341458802001a0a1c2ad000d05064218006827f282c003413d8ce2001a09bcef1000d016602c8006826b0e14003412983be001a08fcc5b000d005e00b8006823b331400341198686001a08acf2b000d044e0068332821b46e400340fd83ce001a07bc675000d03ce6cc800681df256c00340e99f82001a073d067000d03367ce8006819329fc00340bd93de001a059ca6f000d02c65368006814f029c00340a59282001a051c2b7000d028615c800681370acc00340978676001a03fc19d000d01ce0d1800680d30654003406185be001a02bc2e1000d011e457853f11ed010e00380a508323cac2398475008a256c0cc810b068500ee3348a130359003e003800b05060cec170800f0e9a0c92007c00700760844007403b800e00ec021800b1b32084488b88ed11d242ec2274043800e005c00780070016366400d80170076010c02380de8087001c01d80170016366400d8043008f123412e8adc8087001c006803b002e09740058d9900360bd411b87f10fee28dc5088c03008633b40d68147093e12741998ae7043e02bc59489108087002c003833b00ae045a01dc043008e01a4003800b008e08e46cc80fd094200ea023c007002e003c003800b0676011c6cc801700360a0c85d806100e606b4479862b100501ce003800b06760a0c13180f30c56165c4018ede80c3001c00580171b32011c85d80410176200c47984c303e500ee01d86648087010c07e800e8087001c00580430472366407e84a10cd600ee3f88a29142227b401d80131dc2012600889008087001c0058d99002e010c0074047800e09dc19d8a0b06e21bdc54940438cd21fc450890bb035a026c05d4013800e002c19d80fb128236b4815835d08ae077425d812a8017002c0098d15000e01cc009c02d000e002c0238d610026037c02e80610086123409e8def01061bdc13b80ab035a024440485390f12036403f85fd011204d463183c2808f001c00b800f000e005c00980610092002c16481a3040a025c02380de812f001c0d180170a7226ea024c007002e003c0038017012e001c00b80490025024608a866480c3001c2028013001601840508def01223582050c0070026018400b800f012f097433287f11422004c05e80de8123002c02e801301be122409e40138016004c0488d14812b22bc16e88988123001c00980738016084488b40298c120f4c41f4027804e1b72012c665142602e2009c007005201cc048800f0026097433287f1146e28443f789e9004a04fc04340918026097433287ef13d2068462f8178804b004c012815a80e7001c00981a10016084402e80730086031c6d34073800e002c108805d0026068417987ef00e6) (ReplayFast.packedGroup 6 0x3ac2d484951ed62024401880d054e1e2453989e90f5e06340c08111084e13942e9861b02361cfc0b440018016010c006841900160054279809702f6045c02980ed039633340028171158200a41e983a302ca165418a80008017000c005810503c2076413680208017000c0358003001607840ec826d06c63ce2005c00303c207640cb8017001603e200bc003002a006c0dc401580060054642806a802b00b4001801900d6000c0758017002a03e200cc00300d6000c0ec80030012006400b80f9016e008c0ac81051ed61e44630402380060784043826d00060414010c08b001e00244048817004d006600780090006165c2d4813501d500560078009082e1e445f5400f801a000c0ba400d801e08fc0018009001a041424a861703b20a9c790815d15a61e4c3d48789030206347278d410489003e0048003001a0414010848d001e2d0c1368014801f000c004800d054e003c0828021091a185c0ec830d16f20c241d0836915c21ea4017400f80060024061808303b203ac2d985b50b3e00340828021091a185c25f81c90f12003c01b82f510060062010c00300d6000c004800d020a125406f81d9004203e41538ae114e60572010c003001215440068105092a037c0ec80c500ae005c0548189084e02240078097021a02842998173199d003e00181e104da04cc62f400d80061314001800f001a2d0c136800301f20a9c049401180122c743998ce5019e061c01a400d800600240ec800f01f20034001806b0006003c07c82a71d26000c004801102b20a9c0ec8041011e05f420c82f501d645ec33e81bf0906126c089821700420114053807d088100862a8800f00420ea49044011800600440dc81e103b2003c07c801b85a230e2008c00f000600240ec806100a201c40908080801f03cc0078003001203cc0f081d9002212fc70c8309102900460018009002203cc0f081d906c6006c15392970646052200dc0030b2e030c2fa81248023000c00480e1018605f402c81d900ae03cc03882770aa6078404c8c5f0c8620542f38032801f000c136805a801b2fac539801080171064073811508ea03a2004c0e50007002c004800d0006034c0bb8541019202d2001c00b16860034007803900050036011800d001e002c63c809700360aa409f9211029e021200dc025003600240078d150cd21fbc53887f1004648b47908c96804b002c006803d1686025c01180090a72009409b813100560342012c00b16860094011800f0036345433487f10fde27b45388e2100b900ae007801b1a2a185c01184890cd21fc44b98030804b002429c800d026213b477b80450046003c00d80210016040c0d380ac8047003400d8009019601241e6400d8036002400581071686006c0048023008e003c00680ab05fa34544f840238036002417e825b0942041c0078021001631e404b8d1500de008c01281090056017c058402b8016036c81c8afb02ad009600481070016025c250800f004231e405282550162036a011c00b00ca019c0858118801b006c004800d008e003c17e825b1a2a19a4037804a801b006c004810705fa096c007800d1a2a01ba00dc00f0016006c0128073026a02f401183f11f4e015407740258076006c004825d004a018c030802a80c719840058c79077e025c6608182804b00ec012800a807700ec011800b00e604d405e83f101de003c00d8fa700ab01540b5817880ab002c0398135017a0fc40778c7902b6002429c812d0285008e0058073026a02f41f880ef001e032c01181628077006c0b6800f0076369c3f88a110f8602340d6403b80360024007803b071e369c3f889ed14223884036403b801602e4032811e8037002c064800b1686002c031801b012e003c63c8055091a01d40d6803b1006052c0f14075891a185c0058c7905ea098c037814b0f0a200c6a080d904361c7433e406f827219a202ac00b00c2018c0208055017620244018a7313d203d4015c00b012e003c63c80b30136484401540558016125400d404b8fe2284403640358112028a009c10b00550026004803501aa004c00580df027e03c40a884850fe21e6c0e9403580aa00260378035002600240058c79001e025c09f8371063248440a780f7041d00d60078009001631e400980cb0cc20aa40878fed006a345433587ef14e21fdc60187f1142228a406f82f5012e04fc1b88b4301e225b40718463017e23ac2f38be318da02bc2488112806b31e4154810f00fe012c2e280351d0d01be00980df001213bc00583710122165c03d80530c1900fe2778c79012e0ec40808e8718d60472009c03f0025015603780088093002c06480970196003c63c854710e604c402280a70692053c0518513021e048421f403f807e0b24004800f001631e40ad8d14807f00fc02a80490ccd017604a8900807f002406588f3007e015633387f100ba2a04004805500bb017400786670fde29c4063928480bb002402e86670fde27a4065812f2579017633380090fe227b403a805d00aa1eea04ac00f1a26226203ac05d007f00fc333405d8016002407d81170b2e171474381ab009e040c241809c807b31e401e85ad0a8e17d412984b4809f3e9c63c8d1b0632040c8b04035814e03ba004c00f0012037401a805d0cd61fbc5388beb01bd00d6004801380720542006c00b0832027c04b812b08e6)) (q (ReplayFast.packedGroup 4 0x37c001800f001600240ec8001000e18f4082400780061314001800f0016076400080eb00ee36fa000c00d000200140058003002231e404b81d9054a001c4058803003a27a428e400780060024005800f000e3d1c08240118006003c00581d903c209b40998da4800f000c2628003001a0024002800b001e00540f080eb03b2004408280130372041c00f80070316005c4058803003a27a406b40178006002c000800d001203ac56f8147093e044a009c003002a0784000809718f2005c0348012802f01840594011801a003c0018005001600540f0809718f203ac0ec80f301f2056405b81b9020e0b44003800d0002000c004800f000a002c07c82a5169e1dbc40b81c5002100560008009001e000c005800d03b20a94145400b8002000c0be4005800200240068003056900060018001024e000c0ec80090006001463c800109e6002c2648015020a12340e48a7315c203e402b814d0b8a04ec03540158006002c002800109e603cc07c80b713ae0b941ae85e7007e01ea005c005012e31e400080fb022e171474385c7009e040c066836f1b5a030403c400580060004093800a8003002400780030002037c02680ea8003000c03580010006003c004800b01d6105c4018009000607642448c79012e18aa000c0010006003c004810503b2) (ReplayFast.packedGroup 0 0x180050012000415381d68003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474300 : (runProg 6 (evenMask 217) (s2474300,get4 s2474300 0) p2474300).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1503 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1504 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h27 h33 h35 h43 h44 h48 h58 h64 h91 h96 h112 h115 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u3 := (R u33 (R u1 Z11 1) 33)
  have u9 := (R u33 (R u1 Z16 1) 33)
  have u17 := (R u33 (R u1 Z17 1) 33)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u32 := (R u96 Z1587 96)
  have u97 := (R u33 Z1640 33)
  have u34 := (R u35 (R u33 (R u1 Z1644 1) 33) 35)
  have u37 := (R u35 (R u33 (R u1 Z1653 1) 33) 35)
  have u41 := (R u35 (R u33 (R u1 Z1655 1) 33) 35)
  have u49 := (R u35 (R u33 (R u1 Z1656 1) 33) 35)
  have u99 := (R u35 Z1746 35)
  have u36 := (R u43 (R u35 (R u33 Z1748 33) 35) 43)
  have u39 := (R u43 (R u35 (R u33 Z1757 33) 35) 43)
  have u51 := (R u43 (R u35 (R u33 Z1760 33) 35) 43)
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u57 (R u43 (R u27 Z3015 27) 43) 57)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474300 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z3871,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1037,(R u71 Z2004 71),(R u115 Z2839 115)⟩,⟨⟨(R u65 Z409 65),Z4007,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u57 (R u27 Z1229 27) 57),(R Z2328 u125 125),(R Z3099 u122 122)⟩,⟨⟨Z613,Z4122,Z613,Z613⟩,Z1450,(R (R (R Z2565 u34 34) u49 49) u58 58),(R Z3311 u112 112)⟩,⟨(R u65 Z835 65),(R u96 Z1616 96),Z2730,Z3689⟩⟩,⟨⟨⟨Z188,Z3901,Z188,Z188⟩,(R u6 Z1077 6),Z2117,(R Z2881 u64 64)⟩,⟨⟨Z459,Z4028,Z459,Z459⟩,(R Z1293 u58 58),Z2354,Z3129⟩,⟨⟨(R u6 Z651 6),Z4162,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1480 u125 125),(R u115 Z2624 115),Z3382⟩,⟨Z884,(R u96 Z1636 96),Z2759,Z3739⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3942,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1122 7),(R Z2168 u122 122),Z2907⟩,⟨⟨(R (R Z525 u91 91) u107 107),(R Z4051 u36 36),(R (R Z525 u91 91) u107 107),(R (R Z525 u91 91) u107 107)⟩,(R (R u27 Z1344 27) u59 59),(R u48 Z2386 48),(R (R Z3209 u122 122) u125 125)⟩,⟨(R u7 Z695 7),(R u96 Z1511 96),Z2665,Z3472⟩,⟨Z960,(R Z1846 u99 99),Z2783,Z3801⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3981,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1163,(R Z2300 u37 37),(R u121 (R u115 Z3036 115) 121)⟩,⟨⟨Z569,Z4088,Z569,Z569⟩,(R u96 Z1413 96),(R u48 Z2450 48),Z3257⟩,⟨Z735,(R u27 Z1546 27),Z2687,Z3566⟩,⟨Z988,(R u70 Z1935 70),Z2803,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3876,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1045,(R (R Z2034 u36 36) u39 39),(R u115 Z2844 115)⟩,⟨⟨Z421,Z4011,Z421,Z421⟩,(R u121 Z1260 121),(R u48 Z2332 48),Z3103⟩,⟨⟨Z622,Z4137,Z622,Z622⟩,Z1457,Z2573,Z3333⟩,⟨Z856,(R u96 Z1621 96),Z2742,Z3710⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3908,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1093 70),(R (R (R (R Z2141 u34 34) u41 41) u44 44) u58 58),(R Z2885 u64 64)⟩,⟨⟨Z468,Z4032,Z468,Z468⟩,Z1301,Z2363,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u70 Z667 70),Z4166,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1488,(R u115 Z2633 115),Z3388⟩,⟨Z894,Z1730,Z2764,Z3759⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3952,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1130 7),Z2264,Z2911⟩,⟨⟨Z532,Z4058,Z532,Z532⟩,Z1375,(R u43 Z2394 43),Z3231⟩,⟨(R u7 Z704 7),Z1516,(R u115 Z2675 115),Z3500⟩,⟨Z973,(R Z1850 u99 99),Z2787,Z3817⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3987,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1187 u32 32),Z2304,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z576,(R Z4106 u36 36),Z576,Z576⟩,Z1417,(R (R u48 (R Z2460 u44 44) 48) u64 64),(R Z3261 u125 125)⟩,⟨(R Z760 u32 32),(R u27 Z1552 27),Z2691,Z3572⟩,⟨Z998,(R u70 Z1944 70),Z2808,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3880,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1054 u69 69),Z2049,(R u115 Z2849 115)⟩,⟨⟨(R (R Z442 u2 2) u9 9),Z4015,(R (R Z442 u2 2) u9 9),(R (R Z442 u2 2) u9 9)⟩,Z1274,Z2339,(R u57 Z3111 57)⟩,⟨⟨(R Z631 u69 69),Z4149,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1465,Z2583,Z3341⟩,⟨(R (R Z870 u2 2) u17 17),(R u96 Z1626 96),(R Z2750 u125 125),Z3716⟩⟩,⟨⟨⟨(R u6 (R (R Z264 u2 2) u5 5) 6),Z3922,(R u6 (R (R Z264 u2 2) u5 5) 6),(R u6 (R (R Z264 u2 2) u5 5) 6)⟩,(R u70 Z1100 70),Z2150,Z2889⟩,⟨⟨Z474,Z4039,Z474,Z474⟩,(R Z1317 u122 122),(R Z2376 u112 112),Z3198⟩,⟨(R u70 Z674 70),Z1500,(R u115 (R Z2643 u99 99) 115),Z3432⟩,⟨Z898,(R Z1741 u97 97),Z2768,Z3763⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3966,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1146 71),(R (R Z2271 u107 107) u112 112),(R u121 Z2937 121)⟩,⟨⟨(R Z552 u44 44),Z4062,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u27 Z1383 27),Z2422,(R (R Z3236 u59 59) u64 64)⟩,⟨(R u71 Z720 71),(R u96 Z1520 96),(R u115 Z2679 115),Z3512⟩,⟨Z977,Z1886,Z2792,Z3824⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3993,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u96 Z1198 96),Z2311,Z3084⟩,⟨⟨Z580,(R Z4111 u36 36),Z580,Z580⟩,Z1421,(R u121 Z2523 121),(R u96 Z3294 96)⟩,⟨(R Z787 u112 112),(R u96 Z1564 96),Z2700,Z3578⟩,⟨Z1002,(R u70 Z1950 70),(R (R Z2829 u39 39) u51 51),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3884,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1065 6),(R u121 Z2096 121),Z2860⟩,⟨⟨Z451,Z4021,Z451,Z451⟩,Z1281,(R u48 Z2343 48),(R u57 Z3118 57)⟩,⟨⟨(R u6 Z642 6),Z4158,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1476 u125 125),(R Z2591 u122 122),Z3375⟩,⟨Z876,(R u96 Z1632 96),Z2754,Z3724⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3934,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1110,Z2161,Z2898⟩,⟨⟨(R u43 (R u27 Z493 27) 43),Z4045,(R u43 (R u27 Z493 27) 43),(R u43 (R u27 Z493 27) 43)⟩,(R Z1321 u122 122),(R Z2381 u112 112),(R (R Z3205 u122 122) u125 125)⟩,⟨Z682,(R Z1505 u32 32),Z2647,Z3441⟩,⟨(R u115 Z937 115),Z1836,Z2778,Z3780⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3976,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1153 71),(R Z2275 u112 112),(R u121 Z2944 121)⟩,⟨⟨Z563,Z4083,Z563,Z563⟩,Z1390,(R (R Z2431 u107 107) u112 112),Z3245⟩,⟨(R u71 Z727 71),Z1526,(R u115 Z2683 115),Z3546⟩,⟨Z981,Z1905,Z2797,Z3828⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4001,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1212,(R Z2323 u125 125),Z3095⟩,⟨⟨Z607,Z4118,Z607,Z607⟩,Z1431,Z2541,Z3301⟩,⟨(R u65 Z828 65),Z1576,(R (R Z2723 u37 37) u49 49),Z3596⟩,⟨(R (R Z1025 u5 5) u17 17),(R u71 Z1993 71),Z2835,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3873,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1039,(R Z2005 u99 99),Z2840⟩,⟨⟨(R u65 Z411 65),Z4008,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u121 Z1249 121),Z2329,(R Z3100 u122 122)⟩,⟨⟨Z616,Z4133,Z616,Z616⟩,Z1451,(R (R (R Z2566 u34 34) u49 49) u58 58),Z3320⟩,⟨(R u65 Z837 65),(R u96 Z1617 96),Z2732,Z3696⟩⟩,⟨⟨⟨Z189,Z3902,Z189,Z189⟩,(R u70 Z1086 70),(R (R (R (R Z2138 u34 34) u41 41) u44 44) u58 58),Z2882⟩,⟨⟨Z460,Z4029,Z460,Z460⟩,(R Z1294 u58 58),Z2360,Z3158⟩,⟨⟨(R u6 Z653 6),Z4163,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1481,(R u115 Z2625 115),Z3384⟩,⟨Z886,(R u96 Z1637 96),Z2760,Z3749⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3944,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1124 7),(R Z2169 u122 122),Z2908⟩,⟨⟨(R (R Z526 u91 91) u107 107),Z4052,(R (R Z526 u91 91) u107 107),(R (R Z526 u91 91) u107 107)⟩,(R (R u27 Z1345 27) u59 59),(R u48 (R u43 Z2388 43) 48),(R Z3210 u122 122)⟩,⟨(R u7 Z697 7),Z1512,(R (R Z2670 u36 36) u51 51),Z3475⟩,⟨Z961,(R Z1847 u99 99),Z2784,Z3803⟩⟩,⟨⟨⟨Z315,Z3982,Z315,Z315⟩,Z1170,(R (R Z2301 u37 37) u41 41),Z3052⟩,⟨⟨Z572,Z4089,Z572,Z572⟩,(R u96 Z1414 96),(R (R u48 (R Z2456 u44 44) 48) u64 64),(R Z3258 u125 125)⟩,⟨Z739,(R u27 Z1547 27),Z2688,Z3568⟩,⟨Z989,(R u70 Z1938 70),Z2804,Z3835⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3877,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,Z1048,Z2038,(R u115 Z2845 115)⟩,⟨⟨Z434,Z4012,Z434,Z434⟩,(R u121 Z1261 121),(R u48 Z2333 48),(R Z3104 u122 122)⟩,⟨⟨Z625,Z4138,Z625,Z625⟩,Z1459,Z2574,Z3335⟩,⟨Z858,(R u96 Z1622 96),Z2745,Z3712⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3912,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1095 70),Z2144,Z2886⟩,⟨⟨Z469,Z4034,Z469,Z469⟩,Z1307,Z2365,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u70 Z668 70),Z4167,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1490,(R u115 Z2638 115),Z3390⟩,⟨Z895,Z1731,Z2765,Z3760⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z3956 u36 36),(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1139 71),Z2265,(R u57 Z2925 57)⟩,⟨⟨Z539,Z4059,Z539,Z539⟩,(R u27 Z1377 27),(R u43 Z2395 43),(R (R Z3232 u59 59) u64 64)⟩,⟨(R u7 Z706 7),Z1517,(R u115 Z2676 115),Z3501⟩,⟨Z974,Z1851,Z2788,Z3818⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3988,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1189 u32 32),Z2306,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨Z577,(R Z4108 u36 36),Z577,Z577⟩,(R u96 Z1418 96),(R (R u48 (R Z2461 u44 44) 48) u64 64),(R Z3263 u125 125)⟩,⟨(R u96 Z768 96),(R u27 Z1553 27),Z2692,Z3574⟩,⟨Z999,(R u70 Z1946 70),Z2810,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3881,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z1055 u69 69),(R Z2059 u112 112),(R u115 Z2850 115)⟩,⟨⟨(R (R Z443 u2 2) u9 9),Z4016,(R (R Z443 u2 2) u9 9),(R (R Z443 u2 2) u9 9)⟩,Z1275,(R u48 Z2340 48),(R u57 Z3112 57)⟩,⟨⟨Z633,Z4150,Z633,Z633⟩,Z1466,Z2586,Z3351⟩,⟨Z872,(R u96 Z1627 96),(R Z2751 u125 125),Z3718⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3926,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1102 70),Z2154,Z2893⟩,⟨⟨(R u27 Z480 27),Z4041,(R u27 Z480 27),(R u27 Z480 27)⟩,(R Z1318 u122 122),(R Z2377 u112 112),Z3199⟩,⟨(R u70 Z676 70),(R Z1502 u32 32),(R u115 (R Z2644 u99 99) 115),Z3434⟩,⟨(R (R (R Z921 u3 3) u17 17) u51 51),(R Z1742 u97 97),Z2770,Z3775⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3970,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1148 71),(R (R Z2272 u107 107) u112 112),(R u121 Z2938 121)⟩,⟨⟨(R Z553 u44 44),(R Z4078 u36 36),(R Z553 u44 44),(R Z553 u44 44)⟩,(R u27 Z1384 27),Z2424,(R Z3237 u59 59)⟩,⟨(R u71 Z721 71),(R u96 Z1522 96),(R u115 Z2680 115),Z3514⟩,⟨Z978,Z1892,Z2793,Z3825⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3994,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u96 Z1200 96),Z2315,Z3085⟩,⟨⟨Z596,(R Z4112 u36 36),Z596,Z596⟩,(R Z1425 u91 91),(R u121 (R u115 Z2525 115) 121),Z3295⟩,⟨(R u65 Z821 65),(R u96 Z1569 96),Z2704,Z3579⟩,⟨Z1003,(R u70 Z1951 70),(R (R Z2832 u39 39) u51 51),Z3860⟩⟩⟩,⟨⟨⟨⟨Z141,Z3885,Z141,Z141⟩,(R u6 Z1067 6),(R u121 Z2100 121),Z2862⟩,⟨⟨Z453,Z4023,Z453,Z453⟩,Z1283,(R u48 Z2345 48),(R u57 Z3122 57)⟩,⟨⟨(R u6 Z644 6),Z4159,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1477 u125 125),(R Z2592 u122 122),Z3376⟩,⟨Z878,(R u96 Z1633 96),Z2755,Z3733⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3936,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u7 Z1116 7),(R Z2164 u122 122),Z2899⟩,⟨⟨Z501,Z4046,Z501,Z501⟩,(R u27 Z1325 27),Z2382,(R (R Z3206 u122 122) u125 125)⟩,⟨Z686,(R u96 Z1508 96),Z2658,Z3443⟩,⟨(R Z945 u91 91),Z1837,Z2780,Z3782⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3978,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1155 71),Z2276,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨Z564,Z4085,Z564,Z564⟩,Z1391,(R (R Z2433 u107 107) u112 112),Z3246⟩,⟨(R u71 Z729 71),Z1532,Z2684,Z3550⟩,⟨Z982,(R u6 Z1920 6),Z2800,Z3829⟩⟩,⟨⟨⟨(R u65 Z403 65),Z4002,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1216,(R Z2325 u125 125),Z3096⟩,⟨⟨Z609,Z4119,Z609,Z609⟩,Z1433,(R (R (R Z2562 u34 34) u49 49) u58 58),(R u96 Z3303 96)⟩,⟨(R u65 Z830 65),(R Z1586 u91 91),(R (R Z2725 u37 37) u49 49),Z3602⟩,⟨Z1032,(R u71 Z1994 71),Z2836,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3874,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1041,Z2011,Z2841⟩,⟨⟨(R u65 Z412 65),Z4009,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u121 Z1251 121),(R u48 Z2330 48),(R Z3101 u122 122)⟩,⟨⟨Z618,Z4135,Z618,Z618⟩,Z1455,Z2568,Z3328⟩,⟨Z840,(R u96 Z1618 96),Z2733,Z3707⟩⟩,⟨⟨⟨Z190,Z3904,Z190,Z190⟩,(R u70 Z1089 70),(R (R (R Z2139 u34 34) u41 41) u44 44),(R Z2883 u64 64)⟩,⟨⟨Z463,Z4030,Z463,Z463⟩,(R Z1295 u58 58),Z2361,Z3178⟩,⟨⟨(R u70 Z661 70),Z4164,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1486,(R u115 Z2627 115),Z3385⟩,⟨Z889,(R u96 Z1638 96),Z2761,Z3756⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3946,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1127 7),(R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59),Z2909⟩,⟨⟨Z527,Z4054,Z527,Z527⟩,(R (R u27 Z1346 27) u59 59),(R u48 (R u43 Z2389 43) 48),Z3211⟩,⟨(R u7 Z700 7),Z1513,(R (R Z2671 u36 36) u51 51),Z3491⟩,⟨Z963,(R Z1848 u99 99),Z2785,Z3806⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3983,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1176,(R (R Z2302 u37 37) u41 41),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z574,(R Z4102 u36 36),Z574,Z574⟩,Z1415,(R (R u48 (R Z2458 u44 44) 48) u64 64),(R Z3259 u125 125)⟩,⟨(R u48 Z746 48),Z1549,Z2689,Z3569⟩,⟨Z990,(R u70 Z1940 70),Z2805,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3878,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z1051 u69 69),Z2040,Z2846⟩,⟨⟨Z437,Z4013,Z437,Z437⟩,(R Z1263 u91 91),Z2335,(R u57 Z3106 57)⟩,⟨⟨(R Z627 u69 69),Z4139,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1460,Z2579,Z3337⟩,⟨Z860,(R u96 Z1623 96),(R Z2747 u125 125),Z3713⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z3916 u36 36),(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1097 70),Z2145,Z2887⟩,⟨⟨Z471,(R Z4036 u36 36),Z471,Z471⟩,Z1309,Z2372,(R Z3183 u58 58)⟩,⟨(R u70 Z670 70),Z1491,(R u115 (R Z2641 u99 99) 115),Z3413⟩,⟨Z896,Z1733,Z2766,Z3761⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u39 39),Z3958,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u39 39)⟩,(R u71 Z1142 71),Z2269,(R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u59 59)⟩,⟨⟨(R Z550 u44 44),Z4060,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u27 Z1378 27),Z2398,(R (R Z3233 u59 59) u64 64)⟩,⟨(R u71 Z714 71),(R u96 Z1518 96),(R u115 Z2677 115),Z3509⟩,⟨Z975,Z1880,Z2790,Z3820⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),(R Z3991 u36 36),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u96 Z1191 96),Z2307,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨Z578,(R Z4109 u36 36),Z578,Z578⟩,(R u96 Z1419 96),(R u121 (R u115 Z2516 115) 121),Z3291⟩,⟨(R u96 Z771 96),(R u96 Z1562 96),Z2693,Z3575⟩,⟨Z1000,(R u70 Z1947 70),Z2815,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3882,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1056 u69 69),(R Z2061 u112 112),Z2856⟩,⟨⟨Z448,Z4018,Z448,Z448⟩,Z1277,(R u48 Z2341 48),(R u57 Z3116 57)⟩,⟨⟨(R u6 Z635 6),Z4151,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1468,(R Z2588 u122 122),Z3372⟩,⟨Z873,(R u96 Z1628 96),(R Z2752 u125 125),Z3719⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3930,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1103 70),Z2156,Z2895⟩,⟨⟨(R u43 Z481 43),Z4043,(R u43 Z481 43),(R u43 Z481 43)⟩,(R Z1319 u122 122),(R Z2378 u112 112),Z3200⟩,⟨(R u70 Z677 70),(R Z1503 u32 32),(R u115 (R Z2645 u99 99) 115),Z3437⟩,⟨(R u115 Z928 115),(R Z1743 u97 97),Z2771,Z3776⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3972,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1150 71),(R Z2273 u107 107),(R u121 Z2942 121)⟩,⟨⟨Z557,Z4079,Z557,Z557⟩,(R u27 Z1385 27),(R (R Z2429 u107 107) u112 112),Z3243⟩,⟨(R u71 Z723 71),(R u96 Z1523 96),(R u115 Z2681 115),Z3519⟩,⟨Z979,(R (R Z1900 u69 69) u97 97),Z2794,Z3826⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3997,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u96 Z1204 96),Z2317,Z3086⟩,⟨⟨(R (R Z601 u5 5) u9 9),Z4114,(R (R Z601 u5 5) u9 9),(R (R Z601 u5 5) u9 9)⟩,Z1428,(R u121 (R u115 Z2529 115) 121),(R u96 Z3297 96)⟩,⟨(R u65 Z824 65),(R u96 Z1570 96),(R (R Z2721 u37 37) u49 49),Z3591⟩,⟨Z1004,Z1952,(R u115 Z2833 115),Z3861⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u36 36),Z3886,(R (R (R Z164 u2 2) u3 3) u36 36),(R (R (R Z164 u2 2) u3 3) u36 36)⟩,(R u6 Z1071 6),(R u121 Z2109 121),Z2865⟩,⟨⟨Z454,Z4025,Z454,Z454⟩,(R Z1291 u58 58),Z2346,(R u57 Z3123 57)⟩,⟨⟨(R u6 Z647 6),Z4160,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1478 u125 125),(R Z2593 u122 122),Z3378⟩,⟨Z880,(R u96 Z1634 96),Z2757,Z3735⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3938,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u7 Z1118 7),(R Z2166 u122 122),Z2903⟩,⟨⟨(R Z521 u91 91),Z4047,(R Z521 u91 91),(R Z521 u91 91)⟩,(R u27 Z1328 27),(R u48 (R u43 Z2383 43) 48),(R (R Z3207 u122 122) u125 125)⟩,⟨(R u7 Z691 7),(R u96 Z1509 96),Z2660,Z3446⟩,⟨Z951,Z1839,Z2781,Z3783⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3979,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1156 71),(R (R Z2297 u37 37) u41 41),(R u121 Z3026 121)⟩,⟨⟨Z566,Z4086,Z566,Z566⟩,Z1395,(R u48 Z2437 48),Z3247⟩,⟨(R u71 Z730 71),Z1534,Z2685,Z3563⟩,⟨Z984,(R u6 Z1921 6),Z2801,Z3830⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4005,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 (R u27 Z1220 27) 57),(R Z2326 u125 125),Z3097⟩,⟨⟨Z610,Z4120,Z610,Z610⟩,Z1434,(R (R Z2563 u49 49) u58 58),(R u96 Z3305 96)⟩,⟨(R u65 Z832 65),(R u96 Z1614 96),(R (R Z2726 u37 37) u49 49),Z3613⟩,⟨Z1034,(R u71 Z1999 71),(R u115 Z2837 115),Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3875,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1043,(R u48 Z2025 48),(R u115 Z2843 115)⟩,⟨⟨Z417,Z4010,Z417,Z417⟩,(R u121 Z1252 121),(R u48 Z2331 48),(R Z3102 u122 122)⟩,⟨⟨Z619,Z4136,Z619,Z619⟩,Z1456,Z2570,Z3331⟩,⟨Z845,(R u96 Z1620 96),Z2736,Z3708⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3906,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1091 70),(R (R (R Z2140 u41 41) u44 44) u58 58),(R Z2884 u64 64)⟩,⟨⟨Z466,Z4031,Z466,Z466⟩,Z1298,Z2362,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u70 Z664 70),Z4165,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1487,(R u115 Z2629 115),Z3386⟩,⟨Z892,(R u96 Z1639 96),Z2762,Z3758⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3948,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1129 7),Z2263,Z2910⟩,⟨⟨Z528,Z4056,Z528,Z528⟩,(R (R u27 Z1347 27) u59 59),(R u48 Z2392 48),Z3227⟩,⟨(R u7 Z703 7),Z1514,(R u115 Z2674 115),Z3498⟩,⟨Z972,(R Z1849 u99 99),Z2786,Z3816⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3984,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1184 u32 32),Z2303,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z575,(R Z4104 u36 36),Z575,Z575⟩,Z1416,(R (R u48 Z2459 48) u64 64),(R Z3260 u125 125)⟩,⟨(R u48 Z752 48),Z1550,Z2690,Z3570⟩,⟨Z995,(R u70 Z1941 70),Z2806,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3879,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z1053 u69 69),Z2043,Z2847⟩,⟨⟨Z440,Z4014,Z440,Z440⟩,Z1269,Z2337,(R u57 Z3110 57)⟩,⟨⟨(R Z628 u69 69),Z4148,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1462,Z2580,Z3339⟩,⟨Z863,(R u96 Z1624 96),(R Z2748 u125 125),Z3715⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3918,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1099 70),Z2148,Z2888⟩,⟨⟨Z472,Z4037,Z472,Z472⟩,Z1312,Z2374,(R (R Z3184 u58 58) u64 64)⟩,⟨(R u70 Z673 70),Z1499,(R u115 Z2642 115),Z3415⟩,⟨Z897,Z1736,Z2767,Z3762⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3962,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1144 71),(R (R Z2270 u107 107) u112 112),(R u121 Z2936 121)⟩,⟨⟨(R Z551 u44 44),Z4061,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u27 Z1379 27),(R u43 Z2401 43),(R (R Z3234 u59 59) u64 64)⟩,⟨(R u71 Z717 71),(R u96 Z1519 96),(R u115 Z2678 115),Z3510⟩,⟨Z976,Z1881,Z2791,Z3823⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),(R Z3992 u36 36),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u96 Z1194 96),Z2309,Z3083⟩,⟨⟨Z579,(R Z4110 u36 36),Z579,Z579⟩,(R u96 Z1420 96),(R u121 Z2519 121),Z3292⟩,⟨(R u96 Z777 96),(R u96 Z1563 96),Z2699,Z3577⟩,⟨Z1001,(R u70 Z1949 70),Z2821,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3883,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1057,(R Z2062 u112 112),Z2859⟩,⟨⟨Z450,(R Z4020 u36 36),Z450,Z450⟩,Z1280,(R u48 Z2342 48),(R u57 Z3117 57)⟩,⟨⟨(R u6 Z638 6),Z4152,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1471,(R Z2589 u122 122),Z3373⟩,⟨Z875,(R u96 Z1629 96),Z2753,Z3722⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3932,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1105,Z2158,Z2896⟩,⟨⟨(R u43 (R u27 Z484 27) 43),Z4044,(R u43 (R u27 Z484 27) 43),(R u43 (R u27 Z484 27) 43)⟩,(R Z1320 u122 122),(R Z2379 u112 112),Z3204⟩,⟨(R u70 Z679 70),(R Z1504 u32 32),(R u115 (R Z2646 u99 99) 115),Z3439⟩,⟨(R u115 Z931 115),(R Z1744 u97 97),Z2776,Z3778⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3974,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1152 71),(R (R Z2274 u107 107) u112 112),(R u121 Z2943 121)⟩,⟨⟨Z560,Z4081,Z560,Z560⟩,Z1389,(R (R Z2430 u107 107) u112 112),Z3244⟩,⟨(R u71 Z726 71),Z1525,(R u115 Z2682 115),Z3545⟩,⟨Z980,(R (R Z1901 u69 69) u97 97),Z2796,Z3827⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3998,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u96 Z1207 96),Z2320,Z3087⟩,⟨⟨(R (R Z602 u5 5) u9 9),Z4116,(R (R Z602 u5 5) u9 9),(R (R Z602 u5 5) u9 9)⟩,Z1430,(R u121 Z2532 121),(R u96 Z3299 96)⟩,⟨(R u65 Z826 65),Z1575,(R Z2722 u49 49),Z3593⟩,⟨Z1019,(R u71 Z1988 71),Z2834,Z3862⟩⟩⟩,⟨⟨⟨⟨Z187,Z3898,Z187,Z187⟩,(R u6 Z1074 6),(R (R Z2112 u97 97) u107 107),(R Z2880 u64 64)⟩,⟨⟨Z457,Z4027,Z457,Z457⟩,(R Z1292 u58 58),Z2348,(R u57 Z3124 57)⟩,⟨⟨(R u6 Z650 6),Z4161,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1479 u125 125),(R u115 Z2621 115),Z3380⟩,⟨Z882,(R u96 Z1635 96),Z2758,Z3737⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3941,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1120 7),(R Z2167 u122 122),Z2906⟩,⟨⟨(R (R Z524 u91 91) u107 107),Z4049,(R (R Z524 u91 91) u107 107),(R (R Z524 u91 91) u107 107)⟩,(R u27 Z1334 27),(R u48 Z2385 48),(R Z3208 u125 125)⟩,⟨(R u7 Z694 7),(R u96 Z1510 96),Z2662,Z3469⟩,⟨Z954,Z1841,Z2782,Z3793⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3980,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1158,(R Z2299 u41 41),(R u121 (R u115 Z3027 115) 121)⟩,⟨⟨Z568,Z4087,Z568,Z568⟩,(R u96 Z1412 96),(R u48 Z2439 48),Z3256⟩,⟨(R u71 Z732 71),(R u27 Z1545 27),Z2686,Z3564⟩,⟨Z986,(R u6 Z1925 6),Z2802,Z3831⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4006,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u57 Z1223 57),(R Z2327 u125 125),Z3098⟩,⟨⟨Z612,Z4121,Z612,Z612⟩,Z1449,(R (R Z2564 u34 34) u49 49),(R u96 Z3308 96)⟩,⟨(R u65 Z834 65),(R u96 Z1615 96),Z2729,Z3620⟩,⟨Z1035,(R u71 Z2000 71),(R u115 Z2838 115),Z3868⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474300 ok2474300)

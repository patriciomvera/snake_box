import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2458786 : Store4 := (node (node (node (node (node (lf 548871) (lf 11437512784544503578646) (lf 13429720636300764741676) (lf 12214255621)) (node (lf 1543675923) (lf 12819341497) (lf 136904768684216) (lf 15704662122)) (node (lf 6644080675) (lf 7449747535) (lf 3244301) (lf 17046683732)) (node (lf 4094042157) (lf 193520355475488) (lf 3539285) (lf 4094042157))) (node (node (lf 188423) (lf 136901614297257) (lf 69826438324271) (lf 16912523388)) (node (lf 1237015) (lf 5033746499) (lf 1711436586065559612) (lf 128653061865496)) (node (lf 125905424130211) (lf 5436465225) (lf 3522841) (lf 16644964472)) (node (lf 7449485359) (lf 13134568224772871192612) (lf 3391851) (lf 7449485359))) (node (node (lf 1417361) (lf 11585104751533025017882) (lf 9372026984762365821102) (lf 1106004)) (node (lf 6107127827) (lf 1477224663142154248) (lf 141304358887615) (lf 12080185396)) (node (lf 11342766243) (lf 16711884953) (lf 3178801) (lf 11342766243)) (node (lf 1450033) (lf 16712016101) (lf 3424633) (lf 1450033))) (node (node (lf 1695889) (lf 139100905971869) (lf 1007667) (lf 10201735192)) (node (lf 6375612447) (lf 6241755205) (lf 17249018097) (lf 138550679928886)) (node (lf 6789194545579406164104) (lf 8389369933) (lf 3195205) (lf 6789194545579406164104)) (node (lf 417811) (lf 61030076801067) (lf 3408255) (lf 417811)))) (node (node (node (lf 1335431) (lf 104465954168982) (lf 130307900350669) (lf 1089620)) (node (lf 1220629) (lf 12685090993) (lf 8389615707) (lf 16644186232)) (node (lf 11208532131) (lf 100949364644900102929465414) (lf 3162383) (lf 16643981402)) (node (lf 11611234469) (lf 7181475939) (lf 3490139) (lf 11611234469))) (node (node (lf 1237127) (lf 16711622837) (lf 17114734831) (lf 1187847)) (node (lf 10671562903) (lf 55530236715075) (lf 140754468700348) (lf 139648178307096)) (node (lf 125906229469349) (lf 186923151433796) (lf 3211553) (lf 139654620758136)) (node (lf 7449468967) (lf 129757943210148) (lf 3285391) (lf 7449468967))) (node (node (lf 1417373) (lf 4094074925) (lf 132507057856689) (lf 15301927012)) (node (lf 2214830101) (lf 58829979623499) (lf 140754602934462) (lf 128654940913716)) (node (lf 12282290339) (lf 104576584825608357357895706) (lf 3473717) (lf 12282290339)) (node (lf 16174686383) (lf 16712016041) (lf 3539321) (lf 16174686383))) (node (node (lf 1433759) (lf 8523341871) (lf 8121147447) (lf 12080783412)) (node (lf 12819112095) (lf 14832738507) (lf 3219847) (lf 15301640264)) (node (lf 8560118009301034123400) (lf 14832730268) (lf 3162443) (lf 8560118009301034123400)) (node (lf 1387141674136125476) (lf 130857723322538) (lf 3539327) (lf 1387141674136125476)))) (node (node (node (lf 172037) (lf 12416639157) (lf 139104396091621) (lf 15301910628)) (node (lf 29139004497941) (lf 17248428193) (lf 1040507) (lf 17046839422)) (node (lf 1351717) (lf 16040730831) (lf 3293455) (lf 16107995236)) (node (lf 12685025453) (lf 7181459491) (lf 3440993) (lf 12685025453))) (node (node (lf 684626317392527492) (lf 16711622825) (lf 140203907735727) (lf 11275395112)) (node (lf 1261021641035644936) (lf 55531042054213) (lf 69826438225983) (lf 11275026472)) (node (lf 8412526037914533249156) (lf 1531274456545656852) (lf 3375401) (lf 8412526037914533249156)) (node (lf 16040468655) (lf 15637995687) (lf 3391859) (lf 16040468655))) (node (node (lf 385041) (lf 8389107741) (lf 8892402629997261095088) (lf 1966215)) (node (lf 10805813397) (lf 129206509478091) (lf 141304359002353) (lf 139650057355316)) (node (lf 10920688686960707141640) (lf 8389369947) (lf 3424567) (lf 10920688686960707141640)) (node (lf 3691421747) (lf 136905372803241) (lf 3391869) (lf 3691421747))) (node (node (lf 139273) (lf 12819292335) (lf 25233924214) (lf 1187912)) (node (lf 14966841503) (lf 15906513101) (lf 3416479) (lf 16912449608)) (node (lf 10994736874783114616866) (lf 8523604047) (lf 3457359) (lf 10994736874783114616866)) (node (lf 1387141674136010772) (lf 1941613) (lf 1187845) (lf 1387141674136010772)))) (node (node (node (lf 1220741) (lf 12416639145) (lf 139104396091565) (lf 1966213)) (node (lf 83417800140907063963435012) (lf 1153025970829394080) (lf 2072701) (lf 10201137176)) (node (lf 55528357437477) (lf 16040714439) (lf 3375385) (lf 16108044394)) (node (lf 1433647) (lf 59930162274341) (lf 3375461) (lf 1433647))) (node (node (lf 630801) (lf 4228358171) (lf 140203773485263) (lf 12214919222)) (node (lf 7969822186296669536392) (lf 1630279) (lf 14093884496544365527102) (lf 136350717116456)) (node (lf 30239321546787) (lf 1827015) (lf 3522857) (lf 30239321546787)) (node (lf 12819226791) (lf 15570878630) (lf 3539315) (lf 12819226791))) (node (node (lf 647199) (lf 16980091061) (lf 1007735) (lf 16912539772)) (node (lf 14832607389) (lf 5167996997) (lf 17249067249) (lf 125356540198966)) (node (lf 1333091880732508168) (lf 51133398294557) (lf 3440955) (lf 1333091880732508168)) (node (lf 450611) (lf 61030211084331) (lf 3506557) (lf 450611))) (node (node (lf 1187977) (lf 17114325151) (lf 141303956054201) (lf 1187930)) (node (lf 10625473221738958618640) (lf 1695823) (lf 3547567) (lf 15704342612)) (node (lf 3288703019) (lf 139652943691934) (lf 3391829) (lf 3288703019)) (node (lf 101167217803412) (lf 68726792478797) (lf 11274616837) (lf 101167217803412))))) (node (node (node (node (lf 548883) (lf 11437512780695877238806) (lf 132507057873125) (lf 12214902838)) (node (lf 1812111379) (lf 12819308721) (lf 1153058409375531192) (lf 1966097)) (node (lf 2886000675) (lf 7449731147) (lf 3260685) (lf 15301640282)) (node (lf 4094009381) (lf 1585318752055590944) (lf 3359067) (lf 4094009381))) (node (node (lf 319495) (lf 136901614297241) (lf 1648378493627121710) (lf 17046683653)) (node (lf 30238247673875) (lf 6644392003) (lf 14020088513050138345532) (lf 16107372568)) (node (lf 99517413499043) (lf 5436448841) (lf 3195163) (lf 16913399932)) (node (lf 3154468903) (lf 1603340847750348836) (lf 3457387) (lf 3154468903))) (node (node (lf 1679505) (lf 11585104750432842235930) (lf 141303419363565) (lf 737287)) (node (lf 10404368998033204142098) (lf 1477224663142137864) (lf 141304358756543) (lf 12080283700)) (node (lf 11745435815) (lf 16644776088) (lf 3375413) (lf 11745435815)) (node (lf 26941189365801) (lf 15638241449) (lf 3449251) (lf 26941189365801))) (node (node (lf 1302663) (lf 1135011022027194524) (lf 811059) (lf 11274616849)) (node (lf 2080595991) (lf 7315497029) (lf 3162371) (lf 139650191573046)) (node (lf 8560118009301034123428) (lf 8389369885) (lf 3342661) (lf 8560118009301034123428)) (node (lf 1482805) (lf 109412288176133265261609034) (lf 3441023) (lf 1482805)))) (node (node (node (lf 10872733828) (lf 101167352037526) (lf 130307900350637) (lf 737285)) (node (lf 29138736029715) (lf 17248526521) (lf 1024123) (lf 16912449553)) (node (lf 11476967587) (lf 14027448523) (lf 3211535) (lf 16912449626)) (node (lf 12684992683) (lf 6778806339) (lf 3318163) (lf 12684992683))) (node (node (lf 1368199) (lf 136901614280873) (lf 16175194319) (lf 10200743943)) (node (lf 12282175639) (lf 46734412128323) (lf 139104060407996) (lf 100066832859176)) (node (lf 125906229502117) (lf 186923151433748) (lf 3277089) (lf 139654889193596)) (node (lf 7449600047) (lf 127558718357668) (lf 3309935) (lf 7449600047))) (node (node (lf 1679533) (lf 4094074909) (lf 132507057660081) (lf 15704342535)) (node (lf 4093911069) (lf 58829979639883) (lf 1153061708313116862) (lf 16107601972)) (node (lf 12282355879) (lf 12765696388745191309338) (lf 3506485) (lf 12282355879)) (node (lf 16174686381) (lf 136905372803301) (lf 3187075) (lf 16174686381))) (node (node (lf 1695919) (lf 8523341855) (lf 8523800631) (lf 12214255633)) (node (lf 14966595743) (lf 15906480331) (lf 3227907) (lf 15704342600)) (node (lf 8560118009301034107016) (lf 1826911) (lf 3244363) (lf 8560118009301034107016)) (node (lf 1387141674136125460) (lf 1071986469458493610) (lf 1105925) (lf 1387141674136125460)))) (node (node (node (lf 303109) (lf 101717107974313) (lf 132507057823949) (lf 15704342533)) (node (lf 46731190542357) (lf 855787295642878112) (lf 8255266907) (lf 92369177608216)) (node (lf 29139809902627) (lf 13893198023) (lf 3277077) (lf 136354743648356)) (node (lf 12684992677) (lf 13060772240729089523746) (lf 3490145) (lf 12684992677))) (node (node (lf 756683911430455428) (lf 16711622809) (lf 17114718443) (lf 12080021511)) (node (lf 1261025489527685128) (lf 55531042086981) (lf 14093884496544902529118) (lf 125355600674856)) (node (lf 8412526040113556504708) (lf 1777863) (lf 3408169) (lf 8412526040113556504708)) (node (lf 11745452199) (lf 16040648871) (lf 3424627) (lf 11745452199))) (node (node (lf 647185) (lf 68723570810909) (lf 9445818464107209818288) (lf 16643981319)) (node (lf 12684894365) (lf 13826097355) (lf 17249067261) (lf 12214403126)) (node (lf 1333091880732508196) (lf 6241869853) (lf 3522871) (lf 1333091880732508196)) (node (lf 434227) (lf 1117024664621449384) (lf 3416479) (lf 434227))) (node (node (lf 270353) (lf 12819292319) (lf 25233924214) (lf 688145)) (node (lf 8191210140627843104918) (lf 14832738501) (lf 3449251) (lf 17046683720)) (node (lf 95669055742114) (lf 8523603999) (lf 3178833) (lf 95669055742114)) (node (lf 846777897163456660) (lf 68726792478821) (lf 1089553) (lf 846777897163456660)))) (node (node (node (lf 1351813) (lf 12416639129) (lf 8855504637150434525356) (lf 16643981317)) (node (lf 99516339658901) (lf 1153025970560958624) (lf 68726792364093) (lf 10201235480)) (node (lf 55528894308389) (lf 16040845519) (lf 3408153) (lf 136355146301546)) (node (lf 3288719403) (lf 1603340847750594628) (lf 3391845) (lf 3288719403))) (node (node (lf 368669) (lf 4094058523) (lf 140203773485231) (lf 589831)) (node (lf 7969822190145161576584) (lf 1695943) (lf 14093884494345342271550) (lf 138549740404776)) (node (lf 30239724216359) (lf 1630359) (lf 3195179) (lf 30239724216359)) (node (lf 16040452263) (lf 130857454583974) (lf 3252619) (lf 16040452263))) (node (node (lf 9961593105864873607174) (lf 16980091053) (lf 974947) (lf 17046683655)) (node (lf 1302559) (lf 7315497035) (lf 141304224751857) (lf 128655075131446)) (node (lf 1333091880732491784) (lf 6241820749) (lf 3506491) (lf 1333091880732491784)) (node (lf 3691405347) (lf 59930565173323) (lf 3539325) (lf 3691405347))) (node (node (lf 1319057) (lf 140200551833775) (lf 140754200363224) (lf 15301640209)) (node (lf 10805829785) (lf 5436465227) (lf 3383707) (lf 1966164)) (node (lf 4094009387) (lf 6376103969) (lf 3424597) (lf 4094009387)) (node (lf 103366241058964) (lf 68726792478765) (lf 11275378728) (lf 103366241058964))))) (node (node (node (node (lf 9518817198302440767492) (lf 105015642742935) (lf 139104396091627) (lf 1089608)) (node (lf 3422724115) (lf 17248542905) (lf 8523849851) (lf 1966225)) (node (lf 6644129827) (lf 7449731143) (lf 3293453) (lf 15704342618)) (node (lf 7315365933) (lf 193520355377184) (lf 3391835) (lf 7315365933))) (node (node (lf 581639) (lf 12416622761) (lf 16175194347) (lf 17046741118)) (node (lf 30238650343447) (lf 1613893) (lf 140754468831452) (lf 136349643374616)) (node (lf 125906229436579) (lf 12396576851988690042896) (lf 3277083) (lf 17047617662)) (node (lf 7449468971) (lf 130307497435301) (lf 3342701) (lf 7449468971))) (node (node (lf 1286277) (lf 11585104751532353863706) (lf 132507192107185) (lf 1106010)) (node (lf 2214830107) (lf 1663051) (lf 140754603065566) (lf 12080332852)) (node (lf 12282306727) (lf 12765696389844770185290) (lf 3391797) (lf 12282306727)) (node (lf 1369121227842879504) (lf 16712081641) (lf 3473785) (lf 1369121227842879504))) (node (node (lf 1433735) (lf 1564735) (lf 1666398940256026674) (lf 11275477032)) (node (lf 4228112407) (lf 14027432139) (lf 3187075) (lf 688200)) (node (lf 8560081976655523119240) (lf 68725718556749) (lf 3408201) (lf 8560081976655523119240)) (node (lf 33538661834773) (lf 109412288176133265261609002) (lf 3473791) (lf 33538661834773)))) (node (node (node (lf 1089541) (lf 855785096552431766) (lf 139104127639757) (lf 1089626)) (node (lf 46730922074131) (lf 12685025441) (lf 8523833451) (lf 16912621692)) (node (lf 11476983971) (lf 14027448519) (lf 3244303) (lf 17046683738)) (node (lf 15906218155) (lf 6778806307) (lf 3375457) (lf 15906218155))) (node (node (lf 1630343) (lf 136901614280857) (lf 16175194287) (lf 10201653272)) (node (lf 12282224791) (lf 55531042021443) (lf 1153060608667254972) (lf 11274879016)) (node (lf 6641602578041397330052) (lf 186922681532436) (lf 3457315) (lf 6641602578041397330052)) (node (lf 11879702695) (lf 129757741613220) (lf 3482023) (lf 11879702695))) (node (node (lf 918828892453732484) (lf 8389107765) (lf 9445818464107210014928) (lf 15704580202)) (node (lf 4093878293) (lf 58829979607107) (lf 140203706269886) (lf 136351522422836)) (node (lf 6715398561535624495238) (lf 1810525) (lf 3522869) (lf 6715398561535624495238)) (node (lf 16174686377) (lf 132506789388457) (lf 3219847) (lf 16174686377))) (node (node (lf 927837191354318982) (lf 69823216672815) (lf 2039929) (lf 12215001142)) (node (lf 12819095703) (lf 14027432133) (lf 3260675) (lf 1966152)) (node (lf 7181017131) (lf 8523604059) (lf 3260747) (lf 7181017131)) (node (lf 1387137825643986964) (lf 129758144315562) (lf 1089543) (lf 1387137825643986964)))) (node (node (node (lf 565253) (lf 101717107974297) (lf 132507057823917) (lf 15704563818)) (node (lf 46732801155093) (lf 1153025970829459632) (lf 1007723) (lf 98966247473176)) (node (lf 55528088969251) (lf 14966972619) (lf 3211543) (lf 138553766936676)) (node (lf 15906218149) (lf 1876069) (lf 3514795) (lf 15906218149))) (node (node (lf 237585) (lf 136901614182553) (lf 16040943823) (lf 12080701492)) (node (lf 1261025489527668744) (lf 97926681079912863791333380) (lf 14093884496544902529086) (lf 128654135607336)) (node (lf 8412526040113757855876) (lf 14967054535) (lf 3424553) (lf 8412526040113757855876)) (node (lf 12819226795) (lf 15973810374) (lf 3473779) (lf 12819226795))) (node (node (lf 647175) (lf 12685058221) (lf 9445818464106941382832) (lf 16644104312)) (node (lf 14832378013) (lf 15705145547) (lf 141304358969585) (lf 12214501430)) (node (lf 10920688686960707141640) (lf 51133398294605) (lf 3359035) (lf 10920688686960707141640)) (node (lf 3557187619) (lf 1925227) (lf 3441021) (lf 3557187619))) (node (node (lf 401425) (lf 17114325175) (lf 25233924214) (lf 1187924)) (node (lf 2214846489) (lf 15906480325) (lf 3482023) (lf 737364)) (node (lf 128654538801323) (lf 17114587343) (lf 3211601) (lf 128654538801323)) (node (lf 103366442524836) (lf 59930565189709) (lf 1187973) (lf 103366442524836)))) (node (node (node (lf 1613957) (lf 16711622839) (lf 1957999) (lf 16644087928)) (node (lf 85772108734596) (lf 1153024871049330848) (lf 1711436586065690716) (lf 10201284632)) (node (lf 55528894341157) (lf 8781650092566125297862) (lf 3424537) (lf 138554169589866)) (node (lf 3288719399) (lf 1603340847750594596) (lf 3424613) (lf 3288719399))) (node (node (lf 9887797121271134814212) (lf 4228276251) (lf 17114718415) (lf 1105992)) (node (lf 6107144219) (lf 1477224663142154308) (lf 115457101795695841518534718) (lf 139649252048936)) (node (lf 10846892702916925472774) (lf 14966907031) (lf 3309867) (lf 10846892702916925472774)) (node (lf 16040583343) (lf 15973531814) (lf 3375481) (lf 16040583343))) (node (node (lf 1302673) (lf 16980091037) (lf 974899) (lf 17046757502)) (node (lf 2214846491) (lf 5436448837) (lf 17249050873) (lf 16107618358)) (node (lf 97318121824421) (lf 8389369941) (lf 3350935) (lf 97318121824421)) (node (lf 3691405331) (lf 59930564976683) (lf 3359103) (lf 3691405331))) (node (node (lf 1450129) (lf 140200551833759) (lf 140754200363192) (lf 15302008932)) (node (lf 10805813401) (lf 5436465223) (lf 3178765) (lf 16643981396)) (node (lf 7315234859) (lf 6241787937) (lf 3473749) (lf 7315234859)) (node (lf 1499191) (lf 68726792429645) (lf 12080021509) (lf 1499191))))) (node (node (node (node (lf 1335429) (lf 104465954168998) (lf 139104127639781) (lf 688133)) (node (lf 1812127763) (lf 17248542881) (lf 8389615723) (lf 16643981329)) (node (lf 87650737709102135901454371) (lf 7449862223) (lf 3326221) (lf 1966170)) (node (lf 90673421238059478307651620) (lf 193520221159456) (lf 3440987) (lf 90673421238059478307651620))) (node (node (lf 1122439) (lf 12416622745) (lf 140203907735787) (lf 139271)) (node (lf 10256524826167014998022) (lf 46734143692867) (lf 140754468831420) (lf 138548666662936)) (node (lf 99517413531813) (lf 114912791199888) (lf 3178785) (lf 138555109113976)) (node (lf 4228243495) (lf 129757943210180) (lf 3162479) (lf 4228243495))) (node (node (lf 1417349) (lf 1548349) (lf 141303419347177) (lf 15301640199)) (node (lf 4093878299) (lf 58829040083011) (lf 140754603065534) (lf 125356405981236)) (node (lf 11745419427) (lf 12765696389844770185242) (lf 3424565) (lf 11745419427)) (node (lf 11879702697) (lf 16175145129) (lf 3506553) (lf 11879702697))) (node (node (lf 1695879) (lf 8523341879) (lf 8523817079) (lf 12080021521)) (node (lf 6375596055) (lf 13758980293) (lf 3195139) (lf 737352)) (node (lf 8560118005452542083208) (lf 68725718556701) (lf 3457353) (lf 8560118005452542083208)) (node (lf 29140480991253) (lf 130857723322570) (lf 3506559) (lf 29140480991253)))) (node (node (node (lf 73733) (lf 104465886920854) (lf 139104127639725) (lf 15301640197)) (node (lf 46732801122323) (lf 17248526497) (lf 8523833435) (lf 17046683665)) (node (lf 93469629776035) (lf 14966989007) (lf 3260687) (lf 128658162139236)) (node (lf 11879686309) (lf 7181459523) (lf 3408225) (lf 11879686309))) (node (node (lf 40134926082057) (lf 12416524441) (lf 140203907735759) (lf 11274616839)) (node (lf 1253401) (lf 46734412161093) (lf 2089087) (lf 11274977320)) (node (lf 8412490009117514285188) (lf 1531274456545656852) (lf 3227943) (lf 8412490009117514285188)) (node (lf 12819243183) (lf 16040927431) (lf 3359091) (lf 12819243183))) (node (node (lf 253969) (lf 8389107757) (lf 9445818464107210014896) (lf 1966087)) (node (lf 14832345243) (lf 12175328513094859710530) (lf 141304359002361) (lf 138550545711156)) (node (lf 1384489) (lf 6241869909) (lf 3359031) (lf 1384489)) (node (lf 8855234388183685070992) (lf 136904835899561) (lf 3375485) (lf 8855234388183685070992))) (node (node (lf 1187857) (lf 69823216672799) (lf 25233924214) (lf 589841)) (node (lf 14966579351) (lf 14832771277) (lf 3326211) (lf 16643981384)) (node (lf 7181000739) (lf 6376087583) (lf 3342667) (lf 7181000739)) (node (lf 11363464594523139899412) (lf 130857655943338) (lf 1106053) (lf 11363464594523139899412)))) (node (node (node (lf 1122437) (lf 136901614297269) (lf 139104396091597) (lf 1966085)) (node (lf 46732801187861) (lf 1153025970829459616) (lf 1007707) (lf 100065759117336)) (node (lf 29140078370853) (lf 14966972615) (lf 3227927) (lf 139653278580836)) (node (lf 15906349229) (lf 59930162520133) (lf 3309923) (lf 15906349229))) (node (node (lf 368657) (lf 4228358187) (lf 16040943791) (lf 12214255623)) (node (lf 6789122479188201341064) (lf 13691822212) (lf 14093884496544902398014) (lf 16107503656)) (node (lf 1368103) (lf 14564253847) (lf 3457321) (lf 1368103)) (node (lf 16040452267) (lf 15973810342) (lf 3506547) (lf 16040452267))) (node (node (lf 385055) (lf 12685058205) (lf 9445818463007429755056) (lf 16912449543)) (node (lf 12684861589) (lf 5436448843) (lf 17249067257) (lf 12214550582)) (node (lf 1333088032240467976) (lf 68725718605909) (lf 3391803) (lf 1333088032240467976)) (node (lf 3557187603) (lf 61030211084363) (lf 3473789) (lf 3557187603))) (node (node (lf 663569) (lf 17114325167) (lf 3080313) (lf 737297)) (node (lf 2214830105) (lf 15906611405) (lf 3514795) (lf 15301640276)) (node (lf 1417261) (lf 17114587295) (lf 3375445) (lf 1417261)) (node (lf 103366442524820) (lf 59930565189677) (lf 10201636888) (lf 103366442524820)))) (node (node (node (lf 73735) (lf 101717107875993) (lf 69826438324303) (lf 16912449541)) (node (lf 98966516703364) (lf 6644342851) (lf 1711436586065690684) (lf 125354526933016)) (node (lf 99517145063587) (lf 1712209) (lf 3490073) (lf 139653681234026)) (node (lf 4228259887) (lf 1603336999258325028) (lf 3457381) (lf 4228259887))) (node (node (lf 1286289) (lf 11585104751533025017898) (lf 17114718383) (lf 688135)) (node (lf 6107160603) (lf 1477220814650114056) (lf 141304358887647) (lf 100067638165556)) (node (lf 100616656707747) (lf 122060287819926) (lf 3522861) (lf 100616656707747)) (node (lf 8781505959783715651750) (lf 16175145189) (lf 3408249) (lf 8781505959783715651750))) (node (node (lf 1433745) (lf 139100905971885) (lf 1007715) (lf 10200743953)) (node (lf 4228128799) (lf 7315529805) (lf 17249050865) (lf 136351656640566)) (node (lf 101716168335525) (lf 6241820701) (lf 3547567) (lf 101716168335525)) (node (lf 417827) (lf 61030076801099) (lf 3383707) (lf 417827))) (node (node (lf 1712273) (lf 1144019320927797406) (lf 140754200232120) (lf 15704342545)) (node (lf 725166411895472272) (lf 6376005711) (lf 3195149) (lf 16912449620)) (node (lf 3288703013) (lf 193520355475536) (lf 3490133) (lf 3288703013)) (node (lf 11437512784544503578662) (lf 68726792429613) (lf 12080685108) (lf 11437512784544503578662))))))
set_option maxRecDepth 524288 in
private def p2458786 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f41f883f308a2109434047b78f6e11da426c84d102d21561e083b68f2b11bc3ca832890a704a4428c3c307551e663cc832a909f10a4342475780fa01ec11487568a1b143402d484d8f6e11ba425c3bf074d212626f8684908f134c3fa45938b2a164a422c0a10401210e26b807d00f609d410e829a9083122c250483f848e128240bc48b102d20f6340842708a51ce600287390a4d20ee27b84a0907313dc2594837878a138423d45c18f6a163a279c4f30b8211da41ac5350b2120ce13a84c68ecb0d043b2483180fe01f426d882f878a1152416c09503d915462e185508f03046c0f487810ea120364068474905701fc03e8427080a114a414c2b1065108ae115847c904f1fbc344482582920ef22eec149077113ee2ee84fb0b320e722cdc389073913c6278859a8e5f1f84251459d8e5e1672411c48707e60d7424e4821890e0fcc24f481f84b207ea2a7c38907ea0acc1cd45198a9e177c28c481d8c5217c4037808d01261cea40dc3c70d09139e2e684e689ff13fc02d481983a20802048c09103d513f627e803c902f09342504815828a2002409c09506552046158839a89cb093424f44e389ca138a407c46f012a20362e3878d0655202e04a81ea8b570e6c2cf832882df016c21185110b1616aa0b6c16d02de0d1c1a280bd01820b34164873a9013117404a811b03d915a62e58568900f0864402c14502d1096e12e825a85db0bc417683a6900710b40a383b69003086410347c185761f023ffc2f3056d1ff621684548ff7097425447f9805e02d23fbc2770862132a3fac27509911fce12c81f68fe310a41da47ef88ce11ba3f5c79906591f3609b81568833035417b8418827f04fc105479388d21e4a2b3c5ad0acd1f0621583b48f670fc41d347af8f1e12ca3d6c14904151e6623b87958f0616fa3bac19300991d9e1a0823308fd1d96116847e8aff0d0423f4545826e082a27bc77b0b9d10e61a0848086030c0421c861b08b211cc00a80110ece16fa180c4390c360c04009801109ee11740f6854509e313c42bcc5bf08ed13de3ca87b2860310e430d84f70c0202842fe879d04ea188c233826508e616f427d85dd0fe212da17fc2ff060113de21c861b0bfa15fc3b2861f04b212a41a68469002a004423985bf09e215e427b476588d211cc2df84f10af217ac3034761844a1e622bfc57f0c46136430b45eb802a00443f5457f8872186c3e085bd09f6177423487f10a6f099c25b44f78662181a21cc0a10a6e1dd4303843909ed14de05087610c0e1d9413284f78f5215fc27b854b0bd6180429b87ae8ecb181c3e68623002a00443f783310afe13dc2a585eb0f5a18022f5c5eb08fa1d9411481d10bf91f36303801500221fbc19885770afe13ec27b85dd0a961f343f8c36d0c151f3625b845d0f991fbe1a7860a86fb0df416147598c02074400a801300221d623f6c1ed0a9613dc2bf832c8fd70d7419845c9842e120229cc259095113e62e4815709f214e229ac5c30a691fa63c487508fcf105c20c47e584ea1e723f1c72f0a8d1f86397857a8fbf05141db47dd8f9614ca3edc3750fb310f426247d7837201b2285c50b0bb91f561e2847a8fa70dc41c28301860212ca3e8c22908fd1f3e2e985448f9b17ac3b2c01300221d923e5c5d30b35106620c804c8f9302d43e3c5c70a3f165428f47c589e617023e1c4f30b8211c23e0c46908e51dfe25b83070969148e2e685228bd70f1430b4537842e082227ac4f50a6d10e63bf85f10bd609dc13c806d091612541ba861f0c26134c21c84c48f7f0f243dec23108f91eee10c820c8f7310a426347b78b7e1ed62e985d08f6715143b647b18ef6150a3d7c76d0bf91eb610e827504111eae0a2820a8f530054008832c8f4f074c0f6475983da152c27b857f0eb11d9e27887668f4b0f0424045318a9e13ec29847a3845211f23d0c4d708f91e7e1b684b68f3b0844104479b83b207fa3bbc7770a6d14c629881568f33073414e4797883a0eda3cac4f10f2716fc239454d89f215323c8c231039a05a212dc25b00991e3e3be84728f1b13dc2bf478b89ba11fa3c4c32d0b3f167c2d6857c8eeb135c26e87748f0f07b43c2c57f0b2a152a2b2c5650f07174c2bc47818e7a15223bfc4910c451df62de877b8bbe17723a1c39f0e8611d23bcc5670eef16b42e247758c46121430f452f8b7614ba3b9c4dd0ee3087423e47658eca11f23b7c23f0aab13ec2aa476d83a61dae009801103d91da610e847e8ecf15e43ac4765845207b42fe4763878211ea3b0c4e10c2d1d7e20384a68ebb08a43adc4e108f91d6619686068e8311d42a0c7410a89071602d850909ca15040e242fd802a003c17e475784b20a723aac259094d0bf615f82fd05851d4e0e9824d03d11d46158839e8e8b0ba43a2474f87560ea417a841500991d361d583a905ea0ada3a3c3190e8d05060a083c907711d2e21283ee8e93119c25a4747837a01b23a2c2eb094910be21784d109891d0e2cd87418ba616fa399c73300091cfe044832a8e7b13d42cf450b89f615da21dc3e907de065c175804c887310ec21c806c89ff142c274c03d09d213fa271c4e300091cee002803d09c6172c27e47398b96138a39bc5bd081f177c2a7440d881e1034026473588d6099c25a473380b6139c2e6850a8e63142c02d472f89e61752396c1450771) (ReplayFast.packedGroup 6 0x74c0f6876b0bce164c2f0838d071623041a0889101160254462408b912219d4304863f0df21a6c372888701160d34275837f06461402460c5e30a8e074c0f6876b0bc211fc46080950466197c462c62b10fd230e2f081d30712160a460c47b117f0f1437d464d83a61aec35786b106da22fc35c878f0966107432686b30d6e22c61df87c105da22c2326c36d0c9922fe358836d0d5e0d3c31785f90cc6074c45f86b5118215dc2af877b0a1e0d1c1a284b70966030405f82a304d2107418187450a1a1acc1c684ea9183230c23f82331181230e1a088c18656025434948bf8c5e17e433181d3117e178c2f085110aae15c445c839102da0d1c1a280bd018202fc16482cb09d61404286824904d208fa45fc5370d6e226435548bd88e21ae245dc77d0a6d228608d838908e216fc2de87cb0f9e1dec1ce88a110d122e61c78582916f03e41c348b586460dfa459c3ab074e065409648b188221132176c2ed064d22be055820883d3092408b81e8915b087436e41cb8daa1bec208844f076e0ea40e581490259229e2e3859306fd1d1620383e7094a129c3a288a6915714dc3b886be9153101c25284a7074e0bcc453c0d906d1229604a834f06550c26133820103fe02940518137027613ac1db83b90a1a107415c82cb06420c22451c30d064d228625b84b3083e0fd41fb824b113f09ac44ec26909fd226e29b86d70e0e226610e8897878a11f244ac3c50d95224e060873a912301dc0398384911f19e4004855c911b182c32186770d621c2408d847310fe16fa445c1d30b05222624884970e19221e25284a904ba103228bc5170a19221629b88838b061782440c0f909de14aa2b6c0f9059e15b4295487f83a61e0c3e7858303da21a41c5838d012e023c12484e309fa19761ad82b3065115ae16784eb0ad519161c586448cb318ac32f80c50d39195629380f8818b0d3c1bf838105fe140c29580f9018a03241a3832b0ca315ec2c3464d8c5e17e43318467096e09ac134846f0c930d3c2df85c70f0615c42c1859306560d1c1a2838b071a0dfc04182fb0e6519161c687328c830e043e9835b09fd188631086a88c7b1b6c1f986d88c7311bc23384690dc518d6017815a8c6306dc0dd810e8c5b051c1de46218a6e1a5a30ac489090e1c122fac71f07e61c5a2f7c5370db9177e1c4839a8ba71c641f987108a6f11ac29b403380f200ca2e6c48b093a127c12685c386a21b122ddc02d00560ef22dbc10b0b6d16e608d8752832707e40fb8193025d06361f3818d07dd16de0c4812c8017186400545b58c1216d22d9c6030b6516c631085b08b5f18742d745ad8c4a16b22d4c6150b51165e30285968b2b17fc2ca458b8bee162a2c4c6110b1116162fd85848abb18342ae406d8bea01b2013c017004d00ce00b80328063005c018406d8bde01b2004c00900d9002e328800a8b6b190400545b38c72002a2d8c659001516be32a800a8b5b197400545a98c9a002a2cbc63d0015165631a800a8b1718b400545898c92002a2c2c63100151576322800a80cb0194005406380c6002a016c02d001500ae015800a804f009c005406780ce002a014c029001500f62ae803c800b1574002405b8b16016a281c5a90a0513be2d484ee89db16a4276456d8b5215b2275c5bb09d5145e2dd85168a77173429d45118b8614422c1c5d30b6115c62e985848aaf174c2ab450f8bbe143a2afc5df0b05061e2af81868a43157c290453f8b2a1622184c5ad0611041e2d6810688cb16e4232452d8b6e1192288c5b308c9143e2d784648a0f16d423243938b2e0e4a184c5710611061e29f8186820f14b4083405b8a22016a281c50f00b500f6283803c8a03140401e44ef8a0600f2002c4ef000913b6276800489d713ac002416d892a05b23e9c4670fa5106603d841890b3119c42c487988d621e23dec3cf0f791fde26c87f6814f008405340f980e603e239ac4910e6904f6011813c856b005415a432580ee0c9204cc01101311d5e26e875685e301fc178482b89a220aa3ffc01d0ffd00ce0138032864f01fc193409d8032027204fc019013d073e03e81ce8063009c01840ff80f603fa3a3c02d0e8d0536015814c856f007415b4135803604d2099c01b026504be00d812e8263006c098412d803604b243ec2bb077921ee20284a681fb03f414e430f86360c3c22a4311889e0c4422b45a38b5a168a2e8c5d108e5151e2e185468b43174c2d045d18ba216fa20cc4a7083212a218ec2bb06391426284805a835306ac0d481fe90f309bc43bc373096d141601e858b0a09139e1a886f4833f139c002419d833e06740ff4875848e02240f545618b9a1582439c48906a212722e8c5d30ba2127a42cc36d10b121c60a2820690df0764133824090db0524107486b8baa16441b184a101960e0242dc4730a8207a2418c1f903ea035c04e474d8e9a00741d542f185e20c9a115c3d1045516c62d884648acb0ca42b282be8b9720c42e584d50852216c3ea83c5098e0ddc19a83bb0faf00ac3eb483186ea10ba2e5c429106114262e585088b4f172c2d3486983a607a2433c3290b3e0e7a267c4cf09892196242849c8af7170c2bd451d8b861472431c26704011f4627087d0908b099442245538abe154a430c4d90989217e21984c490bb00fc021836890b7134421484c490b3123c3d7485780fe)) (q (ReplayFast.packedGroup 6 0x205c2ea857b0bd617642c985cf0ef61f142a381d3049a11bc4348501030e07ac32986870226023c15546798682120a32cc35d109919361ae88170bb2164c2e7877b0baa1f142a3857b04d209ac0e9824d10d214040c3876b03d6044c047846f0ca61a1c155c2ab0bcb0dc42f242ab8a120aac398464987121b22320c311064d188e284873103d22034049808d055713f4155819e8a930e341c5819e86fb152c28f878d0a92159c04a802f056220a41be87f88c3f04340b94607829200aa1c9c60701f219020adc07100ea056a14fc583065a0a7c1c9461988e616fc3c185090a1a1cc427e81e9055613ac047880c85570aac1944517840206a428b80a68c0f149c294850903d2179617f837e8ad70f043b84561878a18622a6c233043a1a5a198c2b1066114ee3b385f68a371d9c34f450183a6092c04b81ea89db00bc0ac43a38a4614ec0b882430106030a1bdc40305b10dbe191802f05850b661df83a883c3046c1d140019112000436886c30bfa18cc33386cf0d8a078436682d90d8e11bc36186c5069e0db42df85bd0ae21dec1a38345096e12cc11e841d0b061d141ef86c885b30d3c1b6846f0b7e16f42b8877b068e12dc05f8269047a19220f0c6c30d8a0d3c0f086c706de1b141b682d886df178c2bd8329054a0dbc1d384110d950dbe1e586ca83c30d3c1b681e1065615dc3bd82d9912a22aa0f0c34f06da18cc2fe82d903c212dc11e83470b0e15ec19482b10d8107860f081df069e178c2f085e70af615c42c98329068a0dfc15682b305620bec271857306490b661a7836d0cce18cc2fe82d9096e14dc259826b04d21afc10e847f06821a54360808d05620ca42bb855f0a1e0d141c5838d06061cca16cc34f0bc617842f3857b0a2215c42c9832907160e341c48347068a0dfc15980c105f615aa0f8c4730b7e16f43c185710ef60ca41a38345096e12cc05f82d906062272045c425076900060e988890002188c32d868f0d7a1cac380870d069e022c39484730b7e171c3c187cf0ae2160c2c9881306560ca40c38097011e0a7c1bd836f0a021c5c28d8869048e1d7c38f839109da138c29581f109f9146e1528111075a10443924501823621fa1bdc29f068a0dfc16c82fb09fa15a42718391059d022e380834f0d7a074c045871706121aa4162c1c3049304440e5c3c10e99022e0e9811b03861d9c354400191121934045800106da0dcc1b886f50c16190c33b870b03961c0c23985bf0b7a171c3c187cf0ef6164c28d87310a12149c0c381e910260ca4195809709d207c616e88b683d30d7c1ad84e8830f074c0f44001830e11cc2df85bd0b8e1dec2c984b30002072c381870b083a22c438341cb88da2232000c4b704d209ac44884b30ae21e0c0e9834f0bd203142c1834506520cac1c0800100aa0f7c16c80970ad9061e32686f50dfe11c42df85bd0f9e15c43bd84b70a6e12cc0e581870ded072e20e86fb077e072a0c3c63f0ce6181c3048675023621a445082390df2221c1a683468117222404586ff0e161c9c1b68187096e14dc2f486e10d4e08742bf418786da0d3c30f865703a6178c2f085e70af614442b8859310260d141a386a7017a030405f83410a021792045c1d31112022c0c3836d06e60dc437a860b0c8619dc38482c50e06146c39885090ac20c2434e809503e2070c40981170afa16042b3854d03d6092c27e86e7005e0abc19182c283e302540e9837b06be0d6c27e8249022e07c42a1854b0a1e1e3428f832d0ff20a7c15a451b84d212d420e84210e8a1c12184c3410ec50b161b681d302360b140e18308858b0db41bd8309023619dc321860b012a21fc28d87f90dcd061e444818711361c220c3c8890966107425b826904d6074c0c386fd0ca61a1c1a785e9018a1bbc2c8858f0af614442b88329068a0ac41ef87130e8a1c6a0c3c8890966107425b826904d6074c0c3834f058a17a42f283410d3e19643a285910b1e1a8428885710c430f7c1a245e9869e074c04a88130aee16042af854d068e08e40f542c582360b141a081c30cb21a642c882b10af60ca2162c47f03861da41198620838702543c38812830f14dc36a88bf0ee1022e2f385930bc215c42f1857b03a6022c37e861b0ca61a1c384834f06da14444098347068a02f406080bf058a140438981870e361d1420384a7094a0fb406c818b036e0da40b982f302160eb20c3c2a30bc215c42f4816d07220b2416583db033e138c27e87310492045c0e181868a030a8c1c4838d033e0014294856f01f20e0c16b82fb059d022e2f1808b06da1bd42808703078214742bd847b06821a7437380950ff20dec409408b81161bd428087030bc6151c2bd81d30ec60d0434e809503da044419682a507820eaa306c35b1169140633c860d0bc615ec0e9888307121c14443834d10260c263b3869c8117178c2bd808b061214041a788130bca0d04350869f11520f2c35145e588f6230423f45018dee1be428088a88613178c2bd88c30682178c2bd85e103a622e42f385930ae2151c3b58309069e14441a3881307020e4405e80c1017e18ac39c80f88613178c2a381d30ed6179c2c988910bc222e42a885e50dee18fc34d86e50a220e441e0877106121b52461c47b08fe14041a78813118308cc1e0869e8a030f0437b408b9186046c0e988830bc6151c43482490496) (ReplayFast.packedGroup 6 0x1cea08ec11d0b35097e12f82610099154e25384a5075203643ba44658aa61192282c1290751102e158850507351026094840b081207d40fc80d70099170e1c681d50b05170610b82068b4709341ab81eb0f0a0caa2b7c4d70ecd069e10081a704050e8e27083a28ab30024014452d884a0eda1f0c07700e20f82295c4910ab2178c11f83d9096914963c6852c8a0b1cf42834503803e008c323811b02ad12c604a87f8834b074c1258768800300040d284e100761b2a1c9c36304a212820f4c59110d60f8c27e41a5834a00ec36881e906da1b120f4c6cd0922199c31985fd08de16fc2de85c70f8a1ed43bd859310d6170c08241a580760694367408183b2080428b8081010e07a440641a58002137c365403b800200140d2803a85af17041c341a5834a1ca42708724858f12c440b41a58cb21c02089c3c1075100ee002872b0002137c3928005800a00ec00084e10d6d00ee1c980050002044c270849105560934163837306e20b5c1ae88170b9e1dec25a86430cee074c2e78555047e069402d85030a7a149401d42d789221412163c491096e17843da856e830f1f8c40b411389c20b5c1b683df0dea19dc32188170baa151c2e785550bae168c0e9824d0a560db4248875303d6061c2808113011e0b1a2c6c7e303d50b5e2c6856f0bb2164c2e7877b0baa193c12681d30a8e07ac248826904d615b416b458d849a074c2b785d50a8e07ac04a86fa8adf205c2b6c35d0df514ae008801303dd0e4e000800509c213743914005800a14ac1c9454188060e9a1c9c6b9049a12440e983930dfa0d7440b85cf0aaa1dec11f84b5096e06942f5452b800a14ac3588351109914ae002865909220e4c282c2ab0de90e4e248864c86a70eb42db83ec860b044417dc3bf08220ea2151c353054508f638d83890e25001600285e30f8a08f42388726847b0004002878f04790a8e05e8346847700bc15f417181f2140c29540c5805e08ea002c001060a031400282fb092212dc2f483930e120d7c1ad8170800b0bec1518473000a171c2c98890860b0db4385829f89be1c1a0b8c095092212dc134826b0966074c23a81710b7e171c3c187cf0b261db40f688910236044c1828505083e0a7a0f4c245048205ec0d281e90e6113de15c82c089cf0ae4160866e8727124425b826904d60a8c04a8393092211d418285c70b261792048c1d3049602421c9c07700e601c41c380b50a3a1642182c09503a611d40b885bf0b8e1e0c3e7851f0eda07b408986230042007c05840c58d76137c35b4005892212dc134826b02e2001423985bf0b8e1f3c2c9876d018a0e4a17dc6ff09be1bea151c727047b137c39040c58cae137c327400588e6150428040018002122c00286d1018a1b0a0bec24f093e05f411f423b85fe0c1416041f183b2218a082c4b704d209ac250849d06fe179412782df09fd031633385fd06ba1b141b680c50d9a04142f185e10bce1ed42b885930b9a12841a38345030a0b6c128823b007a14442b782a307b60b3c17d837e820b1b141b6835d0cce18cc2fe8537096e12cc35f826b04d215ac36381050b9a12840c284f704a208e427483470e62157c2c685e4820b17542e7855f068e0d14060823d0606191428840c586da0d7433386330bfa041406285e30bc2179c2bd87b50ae2164c2508347068a094406080bf0476139c288410586da0d74237880d0b7e024c3da81f1049e1282062c36d096e09a413586670c6603142c787b504d209ac1ae86670c6617f4250849d049e09443e185910bc60412293c6690012165227bc3fd0d8e0e8c36541058bca1424180852705be22da002c001000a1af4082870089cf0a8c1c0837f01f20bec29384e70722138a273c32907020dfc16e856c87bf0d74273400583a60004126848b000a198c2fc862f0d620d441b682ab102e09ac13485d50b9e151c2af877b10d207ac25986af011e14441a2810101c50016000848b00090b5e44885e5070214240648654800b074c12680050556182c32186770dea0d7440b85cf0aaa1dec11f84b5096e1dfc0d283730e890aae1a8836d102e13dc25b400584ce193400286f50daa0d4440b85d50a8e16e42b586f6800b074c126835d102e17542e785d90a8e157c3bd85930ed621a4280818703d6044c04782ab06da12cc1a2851106060f7c15182d7059e15bc01e862700090b5e16b837e8557023c1ae88170bb2164c2e7877b0baa15ec134826b0c8619dc155464d8c9a1bd437e835110fe205a071c30305461cca061c0e3010e030a072c0e501be02ca43fc5d50f8a1fba3b7c0090b0913ae00485ae896317642c9838087c70d8445a430189d20c0439843a387961dc2163c26904d6074c12683710962143439884eb09d20e8c16383f9071e0f8a180c3710bca0bfc1b088810709003e008800f060202c2193c2e5064d1d0605580b887c30b0c337430990d2061c089873a82e31d040c3410586ba205c2ea87c50a8e074c126846f03d616e439480950e2e0c24354403b83a617542e785470a221554120823f020a0f840b8803b022e030c04781ee8e8b074c12685030a1214943a28817093e0d941b384fd030e05f43b785428e8b074c2ea85cf0a8e15543a282408f0f0f840b84769812e07ba2f5c37306ba205c2ea87c50bd622f23a2c1d30a0207ac04780c28e73023c19545eb86ba))) (q (q (ReplayFast.packedGroup 6 0x19b40b0c81b100d029e248806100be017439d852703a619d405787410b8e164c2de840f0ef616fc3e786250d12119c314806f0be21d14336887902c208bc332811b03da025c04785830a92145429480a701f2069c3e9873082c31894344806100be017439d852703a61d042de840f0b7e1f3c233807d00f601e40b38111023619940b0813703fe080c13280a1052621d405b47458e7601ec03c803f043602ac04f80b682cf074403e807b00f2059c0f6824701120a4c42280b68e7719d4312868908ce1e3c39d868d06ba18943448467090a18a4037805f00ba17c403087410b7e171c3da8593072604141b6888e8e831894413473b80fa01ec12c873b10920a6239dc73b04b2217401f8539050a02740fb473b84b201f403d822710920a72312c6250ce914c629882028c4b1cec346862506ba21942ea857b105219c239dc4dd0f7e1994030805f00ba1d5c29384af00fa01ec39d829d03a6091c338800108b61e0239dc21d046619b433081d102fa19c2396c83b096919561ae88648c4b1a141e2885686cb0fcc1c48821073a091c08881f4855f0d9415783288c4701fc03e8429105d18761e0847c8c23178c2f0857b0f6a0ca424e82a50f650e2e1c5838d103a0cb2304c7b7093d181e1e1872c8c0b0ac43a1460381ea0e022ffc3f3073917ee24383f30ca915d62ba83248bf301fc03e83f107e620f22fbc3f108a117a60e6844e8b7707e40fa80d70b7517360fc81f507520eac06b82f50b77065c02645af85ee0364026426186fa098425440cb87c60dfc1c08321019613fa2d4c4d30fb6166c2c5837704f213222cdc4d30b2b10fc311458b8cda00242d9458589be073422b4561807a169420042818cc200242c5425f848e099403e8079050209d433681d310d211a40ff8111023604dc0b08664800f001c12f4559800e1562204c0070811154e00385528a77001c3034065800e0192031c00700c500a6003802880cf001c033402b800e00aa016c0070059106600384188907001c418443b800e1f9a12dc00704b51036003874e809b001c026439f800e10ea1bec00708190cc600385ba83e7096406a84a883c311dc1b688ba830f035407f416788d2074442d413d848a040e081813c822b046408a873a82a7025400c401787a2120a006c1870ea5001e0068017000e086c2fb4007801a005c00382110bfd006e21984c6800f001c00d85b4808b137c253401d8f9e16e200dc01d0c22005c0068007012a087410c85af0b0a046c23b85bf0f9e1e9a00cc2b10f12054a00bc6050c12001c00b85af001a059c2cd858b003a184423b85bf0f06001c00c85b10e8a165404a837c80331ed43c1801d0c220064003801b06ba011419881f3012a16520b3c017001a059c10480ab0685059e00e86110c0a182415880070b5e003413a862508ce059c2d887450a760d0a0b3c0070aba0d5c3ca40178ac2005a0a9c11b0bd2118c3a84017802e18743ad85f8802f003400b801b02ce006400d85cd0c0a17e400e861108ee17142b384f50b7e1f2c0038153056216d20a9c01d0c22046c00381e1073e0fc41c485a9084a022c1db82b9026e0af40a985f3863e0704228416782ce17ea2a2c0a10a8917b626884c88a77001c2ca853b0075176626e847c8b9b07e42ff453b801a011e05587aa808b14ec02380450932098a29dc247000e1d142d8835d1081037e06f80e1096d059e0a28166803b006c00e83ab077e17e228cc487094111ce153873a86fb0ac419642ab86ae1224250428b86ae0caa137c35d102d05f604a837c820302c428c820281c7163424f4081883e1422036c46b04de080407384b6801b180c036817d01c6040431280070b5e0a2c248826708d617cc2f6800d08e616fc2de85570ef6103c33484b50efe0202145c0070b69040600385b10e8a001c2d7862508d6007400d81010002214430841018922099c0ec846b0be617b400684750b7e16f43bd840f0a6e12d43bf820101ce06a405187310a92160a071c00702fa16c403686250c061d142ca828b055616d41b6849104ce076423585f30bda00341a78813038615dc3bd840f0abe143c25e8201068a04040d480a50146038a155c00702fa16c426e853a8517001c2ae417d80da1894248860304ce11ac003817d0b2a0aac2ae41a3879212020bec06d0c4a180c248826703b211ac2f985ed0032001c006801b0e8207ec2d7824708e616fc2de87b50aae1dec20784a1072605f411f88790efe07fc1b084fd03461422036c7690b9a001c2ec85b100da180c3b685af08d21dd4145876b0b291dd603684c68edb135c26345d980da1da426985d88ed301b430184c5000e1da42ca84d309ae16c42d784690ed7001c32c85b48ed3006400d81f903f60a2c14084ca8517006400d81f9051607ea036c00700da09e41bb87688b4702542d147418032006c3a0476989921364005406d887e01b2238c4710a1e16f2036c43d00d91d1600c801b103d1d0611481f88cd3124413588768caf124425b46558f6e1272326c48b093909b613681a90e910e5e3da8397093919161df83aa872f1e0c2c18397065113ce27985e28c4f10c4311c277098d17e6003800a8bd70e2c1c684e286fb046c1be81ec8bd3046c15887ec8bcf08d423f45d9898e17361bb837504ee01b22cdc019002e1d02159c2b10236219a156c2b3055a) (ReplayFast.packedGroup 6 0x1b522e8c2670dc117360e484528b77205c36645b9842207da2d8c56d0941154e05785530e5116be17382b68b5b02bc00045a9815e0fcc2e8407b80f61b2a237c0af08dd168e2e987228aff11ac36e4553815e11ac36f43e9837a06d41f44515817202ec068809e89cb08440fa44cd890a121c38f44c387121d0a234c3c50fe1119e00485ac84af07341e38168831b01340c68256815f02bc23484670db913061e183b6897f02f4449446788d202bc23386e309b210a42628469015e119c37184d906ee0dd42c586d704ee072400d84bf077e0bb43fe44bf815e11a436d84670dc616a437083510bf61b621a1c1b9029902be057833d86860ddc1ba84c1098612fc03781578296083c0ab833d0c591306419834306ee10fc21484e500150d0e3fa84c1099a0d0c436802b041d130613d827d09821394033806e840b08141de4343815a1022057c4670b5a05242a9820f09f2119c2d681490aa6082c057821b0d5102be23680af08ce154c2d68149041e0ef428a8343067d154e23380ad0b5a052419d85530e49145628a85ac8ab30f0c1dc4553877a10ac21680088a9302b4139820e89f30aec139827109f114e60a28219078e14de07688148a2b0c6c07881bd001114061398061042209c40bc820a89f300240164437886e10d40bc44f18852136426544eb842621c2272c149001210f443e448389060274024812e891700bc23b87c7016111d629085da88bf00bc21dc4f908ed106e23b85bf0f6a21ca0e7c18f039d10360a5827b040d102621e843f02f102062108080869709e42634257813607da12ac3570695063612b82550099062e0c6807c82eb062c0ba43cf824a0eb21cfc43f098d0e7616484fe82df119c3a4877f02dd007600e85ae872700742e64007803a001a1c5c01d08110df600e855280130074004436f803a10ea12dc01d04b50cc600e840c806300740184327803a1d1a026c01d00990c8e00e839e862700741be430b871217fa184c01d09d50c0e00e837706ea13aa17ac01d025214141d582f50b750c0600e876e81db007410583b901da0eda169c2d30e56122438642d3890a123c38541b78e461214392417387da0f9c0db8172857f125c3834261803a098425240178462138400b42bd86260b4a090c1210c610aa61df83b685470ac415e4263871211c212fc30b064d080e242886508d620e20eec14b076d06ce13381a98b06178425e41a78ef6157c25b84b3068a06ac181816e8303076435f4179803a15620b8c01d001216c2076c0ed0e8d059e0dd805f803a017a0b0c01d06ee00242c5802b02af00a41074115829e0452002c1e3000904761fb811c827b12141804115895e0002009c013022904660f18000800b12bc002410b892217ba07bc1d30b4503d6039817081c7122c1c940a7892e0a8a052c4931171028e248853680ff1244437407d8366187a037c01d00120cc2030c01d0fad017e004802a80bb084413a82068087099c3cd4041824a120a00ec01d00860ada00ec041003a19f41d3805d0d09010600e80410cf9017600e867d07e21044346806f003a19f402e86890d0a0f2c3ae405d8f6e017c02e806110e6223a037c07d0d12018402f805d0a4e19d41ae848b049a128c2ea857b0a8e074c12681eb011e1d4c088850106ba007433e862900de17c419482a507560f3c3388665055e0a9c184407d80c2017c02e852709161edc272407b891609340714041877e1a1201dc1370f2d007601d8691003a135c0204079846a068a020c01d00f21984119801d00f215fc330403f821604ba00ec68500761a4426c868900f2198401d869100fa01ec03f868d01460074113829d0536122c1238275093e19b42ea84690f850076030805f00ba149c34680790cc200fc117821b0cca19b400e8792807f01f403d8041007e098c14e407f872a2174344804100fe010c252841b08ee16fc2de87cf081e029a03fc03b0d2219c403e807f0852114c1f8882b0d020e2423b85bf0f960292051c03b0d2217e4342407980f219c2048c1d1040501e6342803b0d22136401d869101221a24214807900fe01f422a8453078e0fc4332802f09e2028c336846908ea16fc2e2878309ea159c0ab81190cea2044158836f0715028e03e807f00761a44214845307e2028c052c8110ce9028e01d869107121a0413a801a81231354311407980761a4403c866d0ce204dc03f807d01220ef41db82b90d0a0f1c1e286650d1204e409d802f08d211d42e285c70ace147c16082bf06420c8c15480a3016603d41f884d908a5028e314806f0be20294051873281eb11a423a85c70a3e171427a85bf0aae1f2c017862900de17c407a80f70e6213a40cf81190146077431a839d016206040bc845f0106090a053c03b0d22217402f805d00c2134c00d85390952097c29340918076213c348407980761a4403c88430d1101e62bc807900c2017c02e813700761a4413a82070422149c42e87cf023600ec34885b910d21a3412384d3095101e6332813700761a4413a880080771894344806100be017439d852708ce12bc01d86250d12119c3a085bd0ef6059c05386610b7e1f3c030805f00ba1cec29380910cd2074c248814f081e155c314806f00f219b413385370e6a08043cd836d03521cc428685230a5e030c09e407980fa01e40b04167892201f403c83710a6e)) (q (ReplayFast.packedGroup 6 0x1af20bec6bf0db21aac2a686d302fa1b520c8c7c10985036624a84970e09013626d84a5094e0364177804d03221902177c4db08fa0a24177420d841a12920ddc1bb079610441d384db08fa0a243ff84ac8377104426d83cb08ad06b60dd81ad089d101e2ca87db064e09e400444018d6a0fcc359406f80de1a6a0fbc0bd048105a62548169094d034612c836f089203440fb43ef813608540fb43e38d12018a179c4dd0f7900a6179802887b714fc2ad439f862e03bc004439783b211943cd437d886a21f21a9c6ed10521c42193c7db09920e7c18cc3770011080e1b6820281a7034c07f42af85160ca41578093011a11ca18ac2bd07d504be0ca812e82cf0c6c0b343098e2e0db43814235879208d215fc7230e0e1bec15f828b06ae1cba033c3b706321102032c2590bf6019408f8066860313743d142f1878e07340b140658a0213aa031c06300ce019400442e3828a0f1c29642dd846619e215bc42d085600220c5c42b09b2217c18a862503161d2a15ac4d70ee10a9e27980a285030854457427d883a13cc39a40cb8356032a12ac109029902460108023012218da0d5c4b3035612da106c2f306f9033613e800880df0ac434c4019842e07da005c4bb08b212e2004c00900160064233842900dd009e1fc8864803300641848027060202bc00480cd04ca04541338527041a16ca066c019061211bc2de877b0199075616e83288053101c1a9402780320c24013846708de16f43bd80290b16075439a402980320c240138467001200a413280cc83ab107403741cb862612aa07ac5e501ea0e020c9c34f0385009e004800b039a13641e3842909850066004800b00be0024013813d00321d74293413d87a21e4200cc1e309c20f1423e8233003100b6270889880330c042938281001216d404a802d0eb6162400c83ee8243137c43d40cd801206d42ae40c587c6121443580af03d204f4062850881331c041ae872a810b1e040d8842d05e1020e11485c10292064a015c14507860c64260802b10da04840bc404584b21044022403d89c21d9a001c7b50f061224155849d0652061406682e309fa13bc01e85130ac616940418003013207940e583270b05000e0018085072e0ad2041c78306520b8c244857105620a9c20081cb01320214041858307b609520e5c78306520b8c39c81d509c5057e1e081cb0212057c15b463d8c7a1b822fac5f50e551e16381870b07e61c123c0c1b10ff91d6e32e842b0eb51d761e2875c8ef306c43ab477586da1b5a3b7c48d091e1c122f8c5f100991da605585148c0f1bdc1a787028bd719b40fa447187be1c2c1a786fe86d3074423843278bd60e3c20041d58b86075420082f78722160a110c3c90441071e3ef860704e60c9a0b4c2f706d1050e0a181c702d1115e18882ed08ad14163b486fc898f0f0c28244318862131a3b6c0950b19105620a84508cbb0efc1da4263815e098a2cfc42910c1153e32e859f0a9d13060a284c08ed70ac43f547698dde0ac4389475b8782059a2d4c4870b510b86391824d0d950b7617082dd06fd1d5e17684508ea71de4161453789b21652241c71b0e260fcc39342b78e9a22cc096804b056d08860a282210a6d064e24181928e9f200c004431b862e0c6c1da41b1836206b41db43b98e221a8c35b81530dd901860b38061064e0eda015c02b005a0ee2379c4dd0f7d1af638086f30da21af435481530e2d059e1dc816707690c661db831907711d1e33683b88e5b12143964745832a04ca068c0d10539184e0e8880a83df02540f744ff8c26192c33f84fe8e87183c323867b09fd1d0636786e103a21b3c41686a68e7708c427083d108f91a161e882348c3307440be443987e61b220bcc0ad02f108d611a8438827f02ac09f458d8b1a1282292c525102504ae024812b0661165e24881d9110913163c187b5107e1a12261c45505e30bc422743ef8012165a1f4c09706be0caa175c0af0c31031605780c482af09ec0ab41b5815e1cea00dc01b0fb613141bb8061077a01bc0da83ef07d20bac15e4105912204120d3c48f034d032e44880ca88e302bc23841c580ea071221fc0af0985055e21f815682c30dd40b0411583c6045239fc0af0f290836033820c8e77123c3cf425589120952302c0af0c09196605786588d5f02bc4074691815e20620f8c46b03e107ce14381f2832f08443f9401d832e0072346c7110d961a8c376817d0d6d19f633e87168c83190422b4393824a0e4a344c1250e991a1639f81f68d030ac433a42ef85ee0bbc22b467d8da21bcc35e817d0d5119d629283288ce30ac40fb81f5011204443f4466d821200aa1b2c7cb0f6a0d922cec8230b3a177a332c27704f20c22330c6d50d7e204c34b4127824e17ea0b8c27704f205c2318c4950c61131e13d84c68c6b124444540d381a2034c0fb463183a6143a0c4c07700e60e1a01fc189007d0eb608d830a871704a41c583ac841b018c03282110419038607380e101650636113818c8c5b0d7436a46298d86046c35745cd886213642e64625862e0c6c1de4147828e0022311c22d0df5052e0a58206845b0d74391409d83f607d4116809c841b017c0bc820c8c3f001436545ff849a1cd435f4029805200ac3dd45fb842607d22fcc1d90dbd17c609381f48bdf02bc3d7418785320a5411381868303074c0c045db84ce) (ReplayFast.packedGroup 6 0x2ac059c36b06da13c42fa40ab8932174c23782f9038602942de877b0f8a02bc050863d10d602ac16585f4815702ac43c83ae814b09942e983c70802126402a846f0b7a103c3bd85bf0aae02bc050863d01b20764052864b0cfe02cc3cd813b01c205bc2fa40e18e1e0ffc13280ab093209e43c2800905f213fc12881f68167036413280af093218f43c2846f017e07642df85bd0aae15c420782410402126c0738346814b126431e81d901b2099405780ab016617d413c878500120be423785bf0b7a02942ab8571081e02fc1008241048a039c24d83dd069102961f9867b0c1e191c1fd81d9015e16fc2de8557014a103c3cd813b02720c8c25f8251048102ce0ec8265015e12bc3f7827f0b7a1f1406d877b081e14ac3bf822d04a20c8a02ac499015e028431e80ab03320154132827701b217d43f785bd0f8a1dec207877f03b201b4199803504a214ac05940c581b202bc3bf84b701560dcc06240558932038402a85f481cb1fbc2de877b0142028c31e40e18ba612641f884f10b9a1e14064c36b063e0d44453846e80ab1264050863d090a1fbc2de877b10f2174c1e387ef0b7e1ed40cc8273080202ac02a80c581c60cca059c64b02dd01563f785c70b2616f43bd85c50ace1f14242805300aa0dc417e85ef018a107c1ff870e81570ff41fc870e8143174c24c8409014217d427881fd02ae0582050c39d08120284056820f028a10041d882b9067e09cc2e9831d015a083c09b85d307e2126424180af0fde171427a856701560b54140811505dd02ae01781590be60b02050c0e1090a10241ce82bb057209cc2e984990a76002410781990142087c05583c5078e0b542418401005e02bc3f7848b0b8a16f42e385670ef6147c16080b301ca0b7c17f80c881c31214204839d05760ae413985d30932102c29d8009041e0664050821f01560f141e382d50906100401780af0fde122c2e285bd0b8e159c3bd851f05821dfc25b80b305be0384064c0c90665102e2e9831d0932120c0578409015a083c0a284af0f3a0002204c4f90739101e1e3814507750ebe0d58332873b0cfc4128062867f12642e984290bea0cfc241841d10b21e1219fc5d3063b1d7417785d3078a0cfc16a824d03a6036418e835d0ed90cfe2e984e105b90cde13c84f085ef0adc00481c9089d087e15d80ad0e9e018a0edc1db05ed011e10f804686670c8c38783ff09fd0c8e1fd83f30e850c7637c83f30ded09ce37583f30dd109c6138827300110c26270889685df10e436342d58d420fcc34f42cb86ea13c214bc1d904c50a4626c8429089a0c341da428f88520efc16c84d9055206b412a428786da0a9a076c0ed040d09b61e381cd046b097c228422d815e09b2096c1090259037e1b980df0701080e1b9860280071e0c001828a83db075c04781ec820b121408241bf88d6165a087c43307cd03ee3a086fe81e7027435140d7824a043a02cc29d052e06bc0e7405780ae016421140bb8e320e240798706817302c430f409d84661bec031822306821e94376871105620274054833b01720ef4084810d028217ac0fc80d706461c643c587230b46167205cc6fb0f4a1c1c36e841d081210dc392878b0e4608b42d18202813b0d043d28235006611fc2408515017202ec04d82cb05aa0cfc15d83af051e0a1c07d8291013a002401f81be85ab03ac312856f06f10b2e14785ea816302bc390872508d61b740588223844602ac3d68062816302bc39080b10e4a11ac36e80af0e42085c16580418082018a165c0af0e421c9423586dd042e1bec376845b0e2219c412382590e46188c16587e110510b2e37d82ab0e0d01860788060858b0d3c15885aa836f08d41e4823103c61bec35180950bb21c8c0db862305c2074c2c641338e8a04cc0258640838718540e1871c83471dbc38f84930e19050609f80b10ade0504392857f0001050611a80b0827f02c40318223028204fc01941418682088c3b440b182fa02c401d8724816300ec37d803b0e0e018c0be803b0d9605040d186a3012a22942c085210d6e00bc05880a1000211ac36e88ad0f59068e1a783b90d32000422e82c4828308c403181410666068a01dc837066600ec1e587470e9900ee39d817d106e0ccc27086bd003a0b4c1e28897011600ea14cc6a70dfe1bc436786bb02a61c520e1c4930e1505f626b8406819f1c1c35181930d9501be165839c803b0f1400e404d8ca20d1201dc21d030205f417781bb009a176c37b86f906da0e240d4803b072d01360dd82ef009a1a5434f86930d4201bc08d8389069e219a026c267009a1b1c38786070612229429285770ef6157c31084bc809b0a6402680cf03861b0214cc6b50d5a0e240e1c34f0d0106ee38186e70d621b1434e86190de903ce1a78674809b046c0c9401d809a0dbc26d801d0ff5033e32486c6803b013400e844b088a0dbc06a80cf080a105c26d847d08f6072414180f3066a0ed2079c2d5063a002407983370769007639d84db0ee200720c8c1d30da100763ae84db08fa01341b780d50376101400e834d07e20b7414c82650b96064420e818101b205f421582ef03861bd437b86f90c520db41c484fb0979070e0e186c70612146c25e850b1025070e0e186c908161b020e1c1c30d6a1a4c1c485248387046c0e186a10d32102e1c4840a885719f438042ef88d6)))) (q (q (q (ReplayFast.packedGroup 6 0x1463ae864e809f0c24327404b843609d44574039806a12241a8887309420d141a3818505b6031c2b04033868e08e425b4029880a137c2538425080a0f9c1368033003a1ae4377802909be1d5436686fd04b6097416882e508a60724144828d02a60024352809f015202da014c40509be1d5400e8713094a1d7c454825b079a0ba401440378ba203ec3d884b4806b012c33180350d0e1cec34140358d0611bc2de840f006e04dc01a866b015e010c3cd868f04ca13643dc40378cde01c403b846f0b8a159c27b80370cf6012c2ac8662806f03243374035806a199c23785bf02be1a2c2e3859300e601dc05a8384806b014c028804f007200d401b866f01361d0c064c0c90ce5026e038804b0cc6084c337846f0b8a159c03b82c3054a04a41c585fb00ea036412386730d160d7404d40c980e201dc158875308dd02d61b588470d1e0db433b409b80e601dc16b84a080eb0964272404b80960424343404b809600dc01c804f00a2014c01a80750e86026c088803700a600e40288035009e13fc0ad85330f960c2c08940758d060424343809b022201d43ae8667003a1a2c3378073106e03241a085910ce6197c28e84b080eb0074345807500e201cc03b84290cee21541a88137016a0e1a084c109013502d641a8150813700dc029803900a200d4027804b09fe026c33381150d1604c405a867a8263046c1d687dd02b502d634183bf075602d409d8686822b026c33380b50d0e1a0c01b80530072014401a804f05f61d0c08d8198816b02d4089c68b003a1a0a05ac04b01b2026c333803700a600e40288035009e13fc038807302261a0c1e284e105ba197c339809506ba02d423a849c8227014c028804f007200d41f881130645026e04d81150d0d026e01b8039009e0144029803501361d0c02581350d1604c427f85a9048e07d40448154813704c4044807100e605ac23785c70d06147c19880b50136197a0aac07100e6089c23787c90cbd04d6098808900e201cc23785c70a3e02d432f8259044e07d2098c04b0262207c3454131806e014c01c8051006a013c27f848708de16fc3da81fb048e208424f867b07e20b64341404b82b21a2c02581150d0e11bc2e3859303120d4433b41158eba1a0a064c0c903110426088819880971a0c025810906f619ea084c66702b21a2c0848137026204542994131823601d4038815482130644296404b8322053c2db81b1026204d4084804b032a1a0c21283150775022e201808b0a8106c60a785b7032206c42a0868283630e940c88683011710941f582e7057a022a0ccc46f0eee056a0acc683003a1a1c0c8807500e211bc2e284f502b204dc296419183221a1c1e28682832305ac0a7807500e211b423785c509ea159c0ac813707a601c403b842509ce0ef20b5c3bf0d0504f60af8578826708c427081cd07a204f4115816b021204ca0b1c5530432051417840f3843203ca0b0c6530c361cca030c31b00c1057e3da849908e2205a08ac1150ce5051e1e385e882770a9423785c50ace0f8208ac7b504dd03fe1c681df0a1d03ce0a2816281a7096402c81f501a601a40e740e981d200f439240e981d2007439240e981321c04074872b0d52078c04a82d3032209342c640e98da21d7439240e5902e1b42067c4dd0452096414a829d01d207cc07f40cb82be0eda05dc063076a0edc15d814680f701ec39280bb083a045439186cb0e0e03cc07b86fa817702ec03d872504521e8203dc07b0e4612bc05d80cb036e0c0436540cb80f61c8c05d86fb01961b7404e81d90602033c124868c819701ec39180bb0ee501ee37d80e50d961c6409d86dd01e6074404a8499095e02c4170807b0196099c2a3852a82771bec07984af01ca1b2c04a84990162107430f82e10982168c15f40e5883a02ec09d8855026e039436e84af0162027406c822907260bd40a68069036206e40698293048e16c42ea81d904ce15440ff413b8e221bec37682b10e320e2424c85a307361cf42eb865481cb12bc05d85c90442006205dc6fb027602ec07281610d96076423183c10e221bb436e821704b219c209dc13b095e02c205dc6fb07821c4406c86ed056202ea0b0c6fb07820f2404e83b882af0d3c1a9413b81ca10743928115899e039e2cd80a081cb1c641e080e507121c42072c6ed0782168c1e087110e0e0b1437d40cb849a184a059c2b10bbd006638383410d460324376849905a61c9435b80b10df60db401780cb0af614d414580b30112085c00c81f9048e044415585cf0ef612dc13287cd0b81032e2c885d50bc6128424e818504060db432786170162032a064c0c901ce0d7407240e78e7615b2072c499013218b4235800101c31d7437d40c986ba00b437d405984b201640fa40c591660eac1d381090886215205cc48b0a8a117a059c70701e6229436540ab86ae0aba052c4af0171000e1ab800281430dd418c40558ba6126402a831d0905015624c80a10c7a01542e9842904fa17d202ac0a500aa174c1f88499015617d426c83370f0a032422640a580aa174c1f88499014a136414882f681571264050863d0f0a070c0f040a58bea133424c80a10c7a076413387ef0b7e16f43da877b081e08b40624055814a174c24c80550156002405985f506ee13c2059c0b309320392059c4990f0a029405985d2815712643c280a50ba6) (ReplayFast.packedGroup 6 0x1074029405b816216f43bd88790b7e1ed401387cb07aa182c381805b10420c2c1b1818300e2020439a406989b2167c31380a080bf01741ea870703b203640308709015e11bc2df8583008a037a01cc4c904f21f64004402f8e0e00e438580bb00be02c42df87b507aa068c017842d0552035a01cc0bb00ba044c02f8069037a06bc1ea80bb03461c34035802f057201740308709015e17142b3870709be0aa437384c30e060f1c3588039016608ea034c05f021a0a7c034411383fa018431c8708821b0724383406984b201a40c384a881770ce402f87f70e0d017e373802f00c602ec358822500bd02ee0308709005e0ae41ea84770b7e17143da856700be089c34e823b054a1c1c05d870b0386031c06bc47100b5031e0928644817702cc086870281670ac437a405f80c21c241ea80b3024a035c0ba81f4805f0ae4030870905760ecc1d886e70176017c01786b1044a0bd4059c703071211dc2df80b306ca1c2a059c0610e1209640fa81110c0a1bd2017c6e7026e01740fe814f029a0184384805d01b602bc23b85bf0b8a16f42d084f50ace103c059869d09da00bc06381c1058206840ce819b063e1c1c23084630bee0f92059c0610e1211dc2e285670b7e1ed43e5822707261c0c37a882301660a8c383870b07e20c7c26f844c817701a405d40c788be13b4017817f05820c84063405d80ba14ec36b405d8dae084402e870d09220184384811304e2099410580b10b7a1dec3a4841d0576081208ac2590241044e1088206821b049417d410983b2099c0308709054e11bc1b985bd0ef6103c061c22d018503f615386d681bf0e2438140d58b7e02c2066c3fd00e5031603087090dea11bc2df8783019a018438480c50de903361ef832b011216e2062c24706ba1edc42040b789a210c405085ed085e0332058c06108de1c22051c22505e9013e3e28051009d006e21384d90035026e24285910baa178c435809a81070b241aa834480f708bc07e40518b8e164c2de877b01bd00e62de840f0ef616fc021813900a1009e1b0802680671b2404a86a080230054008832e805b157c1a3401982fa00cc0168018806f1dec0054019806600dc074849905a60884111803900c2006403d808304ca02c425b403981d20db40304037827e00ce030803709320b4c1ae803307821842019c037006603a41b6849905a60f0401c84b3083a0edc336874c807300dc1e080e906ba11ac19482a50dba1d743308685068203143b1403381d20db41ca849905a60d742bb857b0abe17541a28865094200cc23586010dba00e43ae83d70bfd00de074806106da1264169835d006e02dc2ea85cf0af61dec05186d310521b6205bc4e1078a219402d83f10e761094296844d035a097c0a6810d07d500de074836d09320b4c1ae857f00f600dc1ea81570dba15dc43c80b680f7178c2bd8156806f01ec41c805a80330f0410e82b500321e9200bc0170446005c01b810904420a6203cc6ff08e220a200bc017068200dc38a86f10dfe1b8403c86bb0d4e18640894079806e01e401881330e4501e61a08017802e035403c86ba81ab044c0a780d50e561b84235811882271b3c084c75d0e45005e37086a70de21c8c37f80370e2a005c3e886bb0c321b3a01ec08100e100de06a872b0e460f2c084875d0f8200f41d184e10dc20214235874d05a6044412a82a9083a00da01ec03d0e45042639d872281ab1c8c26a83c50faa1f04234842902e20cd4265405388de1df40294059803a1374114825900b2098406a816880c31c1c08986d70212018427087670eba06ea089c21d06121c1a084c73b0e0d018603084e10e0d018608487bd0782187415a80610e0e13c4147842908d20a0c20988a308a901861e08061064d042607481090f7a0f043d18000821311ac2b586d6820b134c2cd87db06061994264408b877e022a024c049082a063c198410188520aa2066c27b019903ee3e082b703ba002207ac4d904ea132a065c0a700dd013e2c8804e80ef01dc0384035806a058200fc0351101000e00f8035000501be01a801f00dd02ae00f80350155032600f80350559031e00f81c4818700d400f816e8103007c01a8080816f007c01a81a68027007c01a8012816b00d40f440a9803e00d4175409f806a007c44f409b803e0412048c01f033d021e00f80350e6101fe00f80350a1901de01a801f0a1101ce01a84e880e300d427e406d803e00d40b6405b80aa1272029c491015e12cc39a877480a300d400f8557015e076439a80a304ce07c4116806d060e145c02d80870a7a160c03f824502f61e1a027c01f035621ac07a4025847e091406380c280470d3c3cc402182be16fa00fc63b004a18bc31f80510042194c011801f08de10ec2df81110f06193c1948829054a191432340258c7e190c1a780210ca6009431980af0d5e18ac023846f0e6e0242012c63f00a2007c012863b009e1592028c34f0c85013e15282b110a6191a010c0770f7e0084315863b009e191c317863f02a6014a010c0770c76013c3238023003e008411183410eca18dc31981d10bce18bc281811b0a6614c43e5845b0ea218fa027c04f043a18dc1e080510c660744039865b08d601c423d807789c2193a039c051009e0f043278429019501c602783c10046007c010834108f218fc3158101012a1e8c31940538c66)) (q (ReplayFast.packedGroup 6 0x16bc03940bd884a0aa203dc35b03a900563e5811d0f060e2405785c30b06075c00a832d03ce10fa025c5c70b2616fc3c1834f01d2012a03bc7590bf901ce1e7806280df02a425780c501be06ca027c1cd06de137c12e807a809316f43bd836d06a2013a016c359017a00b41944041829605e4104402f877e03ea015c069018900160178071000a017c1f8802b013a0efc16c810108521974020830d05d90106024845102ba04b2015c02f00e2001402f83f1067a027426383bf05b204042148125068605340768778800b00bc03883f1000a023c031812505b20272002c09102620094058802f00e200ac2578005018a01bc048836d0082020c2b8858f0c1a024a037c1e302ee0fec04a809d05f60efc07d812d0a910106017807100820efc04e4041816602c41b684af00560014062802f00e20244246804107e20ea40888073012a0274126815f102e03ec03b85e10baa173c06d800b0a8e157c13481a500de0d12039c3a7018a08340318073050a0342039c0630bba0cec436402b80560272033c14500cd00ae0178071095e02b403982650056099c0544059839a016417840ad878603140738145015a03ea039c3f10122032c03940ad815a1eea065c35d039a01c41f884c7011e0f0c3e080cb083a1d5a065c24d0e5901ce0e680710786025426f845680970c941bf4041805e01c405880410122037c0658025012a0d740e9808f04361174025828100be09941b680730cad032e06f81d3011e021e03a812500c501ce23085e30bc215ec3da84c5065614640f2808e8083010406f404d86da026a020c02f00e201341088040809b074c047402d805a15da017c0f100be00bc01bc36d004900be1f880b1072a034c04e80f101220414081810900be032c01b841d091a0fdc1fa838907e2013401784df021a02ec08d80730b32044a039c3890aaa18c411f8809048e01fc256834d023100be210841f083a12341c480b30a86152c2aa8593047e0914123824b00e6137c0868087095a02ec06e834d07060acc01740378212017c026805f091a0e240d480370b320384089c7510125013624683f7071202cc134826b004a0d3c08c807f02262294037804c82270d3c0898587014d032e02f83f7071202cc1ec812101960092090c129046e099408480e10242086c457412180fe07bc0908131869e0092094c3d90212017c246838907e206a4094824709be0384256834d02420464416807e8253017c09480e110d104a601b85428243152c3c68389102601fc08cc04701760acc04940e18222046c07080ba8227025c2bd8547065e0e640d241098212017a086c4df028d04261c481bf0151032e246834f0a2206a42c3826904d6032c1a2410583a6040e04780fd89be1d5203bc48d083e0f6403b83db048608fc05e809e80ef123420f842107ae0d2405f80bd00ed03c61ca801701a503b621e865d062e13c2075c34f007503460a480ec8107124c0414085888e0342035c06b0109014e24380528193125414b4015802a0322003c215000d010e235804281d30d3c41440e78786071a00bc0170209038600b816281bf005c2fc4035802e00d206bc0170479035600b850481a7005c24140cf802e1992062c0170aa5030e00b85ba8177005c35c40b3802e186a058c0170e3502a600b86de813b005c3904095802e1c9a049c0170ddd024600b86fc811f005c366407f802e1a92038c0170e2501660b2822f006100ee158873e803b0254011401986520cac04980c8802f00ec3ae809d007608a403f8019002e007426e80cf00b20bcc069405980fe006400b801d0e2200ec03f8019002e01c412c82290ce20e2400e803b0e321bcc02c407f81c200ee0a08309046600ea01cc0e7007101c63728019002e00743764061892e009202fc0e90e5100be0398574800f001c1f785f0804b0094385802f0d8a057c06a402580be039c0308709005e02bc38384df004a0de400081cd078e0c3a012c4df00be039c386802500c21c2407880eb00e2073414d821901f901c602f80e700c21c2401785ac80bf00e4386802500c21c2407e80610e1200bc01c870d004a02bc00080610e1211bc2de877b015e086424884b700be0994457803080bf08640a282570e0d00960308709005e0dac01c870d06e20dcc057805f0e0a068c01280710e0601fc36b802b000101fe37a80610e1200bc362846f0b7a103c3bd85bf0f9e1e0c1b883730c160744116808700fe0e441c783e90152024404781ed030607aa03fc02f0d8a07440308709015e160a038c0610e1200bc362846f0b7e02bc1c48634804b068c38280610e1200bc362846f0b7a103c3bd85bf0aae1c3405782650e9210743838421010e01fc291852f004a0aec32e8703071201c436b8407000101c62df80af03a2160a012c26500c21c2401786c5015e09c436b81810d2207fc0028025029e040a01cc4d30b3600e202fc36b00c21c2401786c5015e01c4386805f0dae0174002407189a6217a02fc02f0d8a07441ea80610e1211bc2de840f0ef61c341b9849104ce030a02ec14506fa09c440a405b846a0f9a017c02f0e0a1c1c212805b0a6e13640c5834b111d016e017805b00ba1b5c38682d30211017602d80c50e15016e0178705022a1c1a029c3fb049e1822017c05f0e160f540e18707005e01740fe80690e1a016c03087090cba) (ReplayFast.packedGroup 5 0xd1201bc007012900d600387228067001c395402b800e1bc2014c0070e29008e03084a2803b0ffc0664017800e005c04880d5012a0d740038095065215ec2ea80c2802f001c00b86c3027a1bfa00bc007002e1c5432c86c6802f11bc2df801702be001c23785bf0f061bc40748024802f001c36786c106ba00ea00ac06104a60d9c04b858c800702bc23780030b7d004e09b8042800f001c057809d00260114003802b007e004e00380af006e024403880070056004c057808f08b604c408c4013800e02bc03f8013004a01c4047845d01220c140c94013800e02bc0488007015e023c00e80bb023611740c98024800f001c04e8013008a005a009c007002600a404e40138072001c06b80b100e2017c24680070122007405d8015015202cc012834f06da037c03785110a0e108420f85870106029c0368345068e0b3406080bf006a004c09c8106800f001c0348023002e01140034023802a005c0038115004a008c38b86e301921c7a011c287091e1b6c36c86d506da0d3c23b88590a9e014420f80810ae6012a00bc033002e008a019c00700d2008a00ac0150066011400a8033007f084403a801d01fa021406540378822137c1df820d109500ce00a80b70047000400ec023003a073401583c70061008e00e80af0139007600a81cd0046007420883cd0b0a137c208831105d9008e26f825908321d8200ec01500460f1c0e68031006e007437b86f903020364131401d806e00540e683c70062008c01c801d009e043406c841d004a216436887170e3e1b8c1c48368803b07341e38031004600e4012801d0da21c5c38f86e30066124c1b4401d807e1a7c00e86c6807f00cc01f80eb0d8100fe2478369003a1a5a01bc015039a0f1c0188023007201c4047805f01aa001405880d7015207442468267006d00ce1c48032806308640238031100900de1e38507072e1cf409b83a102220162011c4df084a10140a34015813a001e01c8725000e00540438036802b00942d68023008e0052011c025006e00fc0cb808900461bea01fc0af0002001c01b803f015e0174000404184e2010201fc03104320f0c0a18066802b13cc0684007806e1c4401f801500ea001c08887190df60e2430286ec807f00fc35b86a3006e005410880750222065c04480b90dd900fe01b8065002b029402e8719091a1b2c00a86fa800f00dc03a825907de0c4c0e58007007e018c09183ed05d20632003c259006e0fbc0e5831300ea049c003811f05d205ca02ec05d006d0056388846f0b7e1e0c376801505620d7c194403788de16f43bd8037021503461b6810a806700cc3b586ea819703440974073821e))) (q (q (ReplayFast.packedGroup 4 0xe0128019000611bc2df8783004a055c37d400380360094057846f083616fc2de87c50f061ed41a88841030a00bc0088003002a004a017c0310e01009e3e280af001a1c92011c12b00010086000842904221f9407a840d01de0e7c0b3401f8c2e000c37d40178f6a1e0c1ab804b01560fec00b401980aa106a00bc24f0045005605783570516011c046801880271c5c006c35100990006000809d000200d4000813d0d9500263e084d900d6033c05084f08003005c00084d9077e1f0403580a1066e0022000c001015e017c012836d018a005c01780db011e00dc22e80ad0176024400a803706a2023c05980c302be003407b82c70baa163c08b801f0af601ea000c02100be000401b809106ba005c01380050caa17542a881cd011e00dc00b83bf001a0444079801280430084019802508de16f43bd81b5000214e401f402180420002018c3510b8e147c3e2836d0092003c04d402188de16fc3da8021008a0392010c017039a0efc013846f0b7e1ed407180310041009e0e6804e804311bc2de877b0b7e1ed403b80210d7e1b24334873500a6009c01e404f877e1094201805a8027016400980a8805b0184016404980c20122003c00700f1012e03081da808f018407f4045800e0262021c00701a500fe00385d08077018405a403980c2) (ReplayFast.packedGroup 3 0x15ec016803b0ef6157c2b3858f003a027c2b485a7001600e41c0852900ae0b3c07c82a104750036001800f002601c4074857b0019004e00180b2801f000c01b4001818e0002003c2110001000e0018035000e0efc1f18000800f000c014802b08de16fc3c180068007004c00180af08de16fc2e3851f002a009420d83f1067a006436e801f001e1bb438c80170df500660398000802b004c23780250b7e1e0c37d87a9004d004e0008003077e1a2400c8015077e136408080210025006623785bf0f6a00944398003004a0efc1f883a7054a11bc05783510e7e00ba00ac001077e028a009c06b02990046045807d0179)) (q (ReplayFast.packedGroup 2 0x160018007077e008c0088004800f003c001800b0006001c021801b018a017c0488025001a024a003c00f0006001c005c091004a0d5c32685d50126000c2bd802500e203a404840078006003c009804301aa024c17180bb067a017c03883fd07fe0fcc0038091004a0d5c02082f901d20db42bb857d0f06) (ReplayFast.packedGroup 1 0x100060272000c003000e0efc0048003001e017c048835d000e001432a85d50af60ca4152800100c5)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458786 : (runProg 6 (evenMask 217) (s2458786,get4 s2458786 0) p2458786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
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
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  intro h28 h29 h32 h44 h48 h52 h56 h58 h64 h96 h100 h105 h107 h112 h113 h115 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u93 := (R u29 Z1428 29)
  have u41 := (R u105 Z2064 105)
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u106 := (R u121 (R u107 (R u105 Z2093 105) 107) 121)
  have u109 := (R u121 (R u107 (R u105 Z2102 105) 107) 121)
  have u97 := (R u121 (R u107 (R u105 Z2104 105) 107) 121)
  have u73 := (R u121 (R u107 (R u105 Z2106 105) 107) 121)
  have good : Claims4 f s2458786 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z1345 u28 28),(R Z2776 u56 56),Z3909⟩,⟨(R u1 Z370 1),(R u96 Z1614 96),(R (R Z3102 u122 122) u123 123),Z4006⟩,⟨(R u1 Z802 1),(R u7 Z1968 7),Z3375,(R Z4122 u106 106)⟩,⟨(R u6 Z1071 6),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3715,(R u6 Z1071 6)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1410,Z2821,Z3936⟩,⟨Z474,(R u1 Z1653 1),(R (R Z3181 u58 58) u64 64),Z4027⟩,⟨Z875,(R u48 Z2016 48),Z3439,(R Z4162 u56 56)⟩,⟨(R u7 Z1120 7),(R Z2566 u58 58),Z3803,(R u7 Z1120 7)⟩⟩,⟨⟨(R u70 Z272 70),(R u29 Z1451 29),Z2856,(R Z3958 u106 106)⟩,⟨(R u29 Z599 29),(R (R Z1824 u44 44) u52 52),Z3246,(R Z4051 u100 100)⟩,⟨(R u115 Z928 115),(R u107 Z2259 107),Z3545,(R u115 Z928 115)⟩,⟨Z1163,(R u115 Z2675 115),Z3860,Z1163⟩⟩,⟨⟨(R u71 Z303 71),Z1526,(R u57 Z2925 57),Z3980⟩,⟨(R u7 Z695 7),(R u6 Z1923 6),(R u96 Z3308 96),Z4075⟩,⟨Z998,(R u48 Z2343 48),Z3633,Z998⟩,⟨(R u57 (R u29 Z1235 29) 57),Z2713,Z3882,(R u57 (R u29 Z1235 29) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1371 u89 89) u123 123),Z2785,(R Z3918 u106 106)⟩,⟨Z421,(R u96 Z1624 96),(R u57 Z3111 57),Z4010⟩,⟨(R u65 Z821 65),Z1979,Z3382,(R Z4137 u109 109)⟩,⟨(R u70 Z1089 70),(R u57 Z2493 57),Z3739,(R u70 Z1089 70)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u96 Z1414 96),(R u115 Z2837 115),Z3940⟩,⟨(R u107 Z507 107),Z1696,(R (R Z3207 u122 122) u125 125),Z4031⟩,⟨Z886,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3470,Z4166⟩,⟨(R u7 Z1129 7),(R (R Z2589 u113 113) u122 122),Z3823,(R u7 Z1129 7)⟩⟩,⟨⟨(R u70 Z277 70),(R u29 Z1486 29),Z2898,Z3966⟩,⟨(R u6 Z644 6),Z1860,(R (R Z3260 u123 123) u125 125),Z4058⟩,⟨(R u115 Z939 115),Z2300,Z3568,(R u115 Z939 115)⟩,⟨(R u96 Z1198 96),(R u115 Z2682 115),Z3864,(R u96 Z1198 96)⟩⟩,⟨⟨(R u71 Z311 71),(R u29 Z1549 29),(R u57 Z3003 57),Z3984⟩,⟨(R u71 Z720 71),(R u70 Z1940 70),Z3320,(R Z4106 u100 100)⟩,⟨Z1002,(R (R (R Z2377 u106 106) u109 109) u112 112),Z3661,Z1002⟩,⟨(R (R Z1291 u28 28) u58 58),(R (R Z2748 u113 113) u125 125),Z3886,(R (R Z1291 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u96 Z1402 96),Z2790,Z3926⟩,⟨Z433,(R u96 Z1633 96),(R u57 (R u29 Z3118 29) 57),Z4014⟩,⟨Z845,(R u71 Z1994 71),Z3388,(R Z4149 u56 56)⟩,⟨(R u70 Z1097 70),(R u57 Z2506 57),Z3760,(R u70 Z1097 70)⟩⟩,⟨⟨(R Z189 u100 100),(R u96 Z1419 96),Z2841,Z3946⟩,⟨(R (R Z551 u28 28) u44 44),Z1707,Z3231,(R Z4039 u109 109)⟩,⟨Z895,(R (R Z2143 u44 44) u58 58),Z3508,Z895⟩,⟨(R u71 Z1146 71),(R u115 Z2630 115),Z3835,(R u71 Z1146 71)⟩⟩,⟨⟨(R u7 Z286 7),(R u29 Z1491 29),Z2908,(R Z3972 u56 56)⟩,⟨(R u70 Z670 70),Z1881,Z3292,Z4062⟩,⟨(R Z972 u28 28),(R u48 Z2332 48),Z3575,(R Z972 u28 28)⟩,⟨(R u57 Z1220 57),Z2691,Z3874,(R u57 Z1220 57)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u96 Z1565 96),(R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64),(R Z3992 u100 100)⟩,⟨(R u71 Z732 71),(R u70 Z1947 70),Z3331,(R Z4111 u100 100)⟩,⟨(R Z1027 u5 5),(R u48 Z2390 48),Z3684,(R Z1027 u5 5)⟩,⟨(R (R Z1295 u28 28) u58 58),Z2753,Z3900,(R (R Z1295 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u96 Z1406 96),Z2794,(R Z3932 u56 56)⟩,⟨Z442,(R u96 Z1637 96),Z3158,(R Z4020 u100 100)⟩,⟨Z858,(R u71 Z2003 71),Z3432,(R Z4158 u56 56)⟩,⟨Z1110,Z2560,Z3775,Z1110⟩⟩,⟨⟨(R u6 Z257 6),(R u29 Z1431 29),Z2846,Z3950⟩,⟨Z577,Z1746,(R Z3235 u64 64),Z4045⟩,⟨Z900,(R u107 (R u105 Z2207 105) 107),Z3515,Z900⟩,⟨(R u71 Z1153 71),(R (R u115 (R Z2644 u113 113) 115) u123 123),Z3841,(R u71 Z1153 71)⟩⟩,⟨⟨(R u7 Z296 7),(R u96 Z1520 96),(R u57 Z2919 57),Z3976⟩,⟨(R u70 Z679 70),(R u6 Z1912 6),(R u96 Z3299 96),Z4070⟩,⟨(R (R Z976 u28 28) u52 52),Z2336,Z3593,(R (R Z976 u28 28) u52 52)⟩,⟨(R u57 (R u29 Z1229 29) 57),Z2704,Z3878,(R u57 (R u29 Z1229 29) 57)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u96 Z1570 96),Z3097,(R Z3998 u109 109)⟩,⟨(R Z760 u32 32),Z1958,Z3339,(R Z4118 u106 106)⟩,⟨(R u6 Z1060 6),(R (R Z2432 u109 109) u112 112),Z3708,(R u6 Z1060 6)⟩,⟨(R (R Z1319 u89 89) u122 122),Z2761,Z3905,(R (R Z1319 u89 89) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z1346 u28 28),Z2780,Z3910⟩,⟨(R u1 Z373 1),(R u96 Z1618 96),(R Z3103 u123 123),(R Z4007 u56 56)⟩,⟨(R u1 Z804 1),(R u7 Z1974 7),Z3376,(R Z4133 u109 109)⟩,⟨(R u6 Z1074 6),(R (R u48 Z2459 48) u64 64),Z3733,(R u6 Z1074 6)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1411,(R (R Z2829 u51 51) u56 56),Z3937⟩,⟨Z477,(R u1 Z1659 1),(R Z3183 u58 58),(R Z4028 u56 56)⟩,⟨Z876,(R u48 Z2022 48),Z3443,(R Z4163 u56 56)⟩,⟨(R u7 Z1122 7),(R (R Z2567 u52 52) u58 58),Z3806,(R u7 Z1122 7)⟩⟩,⟨⟨(R u70 Z273 70),(R u29 Z1453 29),Z2887,(R Z3961 u109 109)⟩,⟨(R Z602 u5 5),(R (R Z1825 u44 44) u52 52),Z3247,(R Z4052 u106 106)⟩,⟨(R u115 Z931 115),(R (R (R Z2275 u100 100) u106 106) u112 112),Z3563,(R u115 Z931 115)⟩,⟨Z1164,(R u115 Z2677 115),Z3861,Z1164⟩⟩,⟨⟨(R u71 Z308 71),(R Z1532 u93 93),(R u57 Z2927 57),Z3981⟩,⟨(R u7 Z697 7),(R u6 Z1924 6),Z3317,Z4076⟩,⟨Z999,(R u48 Z2345 48),Z3641,Z999⟩,⟨Z1269,Z2721,Z3883,Z1269⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R Z1372 u89 89) u123 123),Z2786,(R Z3921 u109 109)⟩,⟨Z424,(R u96 Z1626 96),(R u57 (R u29 Z3112 29) 57),Z4011⟩,⟨(R u65 Z824 65),(R u71 Z1988 71),Z3384,(R Z4138 u109 109)⟩,⟨(R u70 Z1091 70),(R u57 Z2496 57),Z3756,(R u70 Z1091 70)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1416,(R u115 Z2838 115),Z3943⟩,⟨(R u107 Z510 107),Z1698,(R (R Z3209 u122 122) u125 125),Z4033⟩,⟨Z889,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3472,Z4167⟩,⟨(R u7 Z1130 7),(R (R Z2591 u113 113) u122 122),Z3824,(R u7 Z1130 7)⟩⟩,⟨⟨(R u70 Z279 70),(R u29 Z1487 29),Z2901,Z3969⟩,⟨(R u6 Z647 6),Z1866,(R Z3262 u123 123),(R Z4059 u56 56)⟩,⟨(R u115 Z942 115),(R Z2301 u41 41),Z3569,(R u115 Z942 115)⟩,⟨(R u96 Z1204 96),Z2684,Z3866,(R u96 Z1204 96)⟩⟩,⟨⟨(R u71 Z313 71),(R u29 Z1550 29),(R u57 Z3012 57),Z3985⟩,⟨(R u71 Z721 71),(R u70 Z1941 70),Z3321,(R Z4108 u100 100)⟩,⟨Z1003,Z2382,Z3665,Z1003⟩,⟨(R (R Z1292 u28 28) u58 58),(R Z2749 u113 113),Z3896,(R (R Z1292 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1403,Z2791,Z3929⟩,⟨Z434,(R u96 Z1634 96),(R u57 Z3122 57),Z4015⟩,⟨Z847,(R u71 Z1997 71),Z3417,Z4150⟩,⟨(R u70 Z1100 70),(R Z2511 u51 51),Z3762,(R u70 Z1100 70)⟩⟩,⟨⟨(R Z190 u100 100),(R u96 Z1420 96),(R u115 Z2843 115),Z3947⟩,⟨(R (R Z552 u28 28) u44 44),Z1710,(R Z3232 u64 64),Z4041⟩,⟨Z896,(R u107 (R u105 Z2198 105) 107),Z3509,Z896⟩,⟨(R u71 Z1148 71),(R u115 Z2639 115),Z3837,(R u71 Z1148 71)⟩⟩,⟨⟨(R u7 Z287 7),Z1500,Z2909,Z3973⟩,⟨(R u70 Z673 70),(R (R (R Z1900 u69 69) u97 97) u109 109),(R u96 Z3294 96),(R Z4065 u100 100)⟩,⟨(R (R Z973 u28 28) u52 52),(R u48 Z2333 48),Z3579,(R (R Z973 u28 28) u52 52)⟩,⟨(R u57 (R u29 Z1223 29) 57),(R Z2699 u100 100),Z3875,(R u57 (R u29 Z1223 29) 57)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u96 Z1566 96),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),(R Z3993 u106 106)⟩,⟨Z735,(R u70 Z1949 70),Z3333,(R Z4112 u100 100)⟩,⟨(R (R Z1051 u69 69) u93 93),(R u48 Z2392 48),Z3689,(R (R Z1051 u69 69) u93 93)⟩,⟨(R Z1316 u89 89),Z2758,Z3901,(R Z1316 u89 89)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u96 Z1407 96),Z2802,Z3933⟩,⟨Z459,(R u96 Z1638 96),Z3178,(R Z4021 u106 106)⟩,⟨Z860,(R u71 Z2004 71),Z3433,Z4159⟩,⟨(R u7 Z1113 7),(R (R Z2562 u52 52) u58 58),Z3776,(R u7 Z1113 7)⟩⟩,⟨⟨(R u6 Z261 6),(R u29 Z1434 29),Z2847,(R Z3955 u100 100)⟩,⟨Z578,(R u115 (R u107 Z1789 107) 115),(R Z3236 u64 64),Z4046⟩,⟨Z903,(R u107 (R u105 Z2211 105) 107),Z3519,Z903⟩,⟨(R u71 Z1155 71),(R (R u115 Z2645 115) u123 123),Z3854,(R u71 Z1155 71)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u96 Z1522 96),(R u57 Z2920 57),Z3977⟩,⟨Z686,(R u6 Z1915 6),Z3301,Z4072⟩,⟨(R (R Z977 u28 28) u52 52),(R u48 Z2340 48),Z3595,(R (R Z977 u28 28) u52 52)⟩,⟨(R u57 Z1231 57),Z2706,Z3879,(R u57 Z1231 57)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1578,(R (R Z3099 u122 122) u123 123),Z4001⟩,⟨(R u96 Z771 96),(R u7 Z1962 7),Z3341,(R (R Z4119 u56 56) u106 106)⟩,⟨(R u6 Z1065 6),(R u48 Z2439 48),Z3710,(R u6 Z1065 6)⟩,⟨(R (R Z1320 u89 89) u122 122),Z2762,Z3906,(R (R Z1320 u89 89) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1365,Z2781,(R Z3916 u100 100)⟩,⟨(R u1 Z376 1),(R u96 Z1620 96),(R u57 Z3106 57),(R Z4008 u56 56)⟩,⟨(R u1 Z811 1),(R u7 Z1977 7),Z3378,(R Z4135 u109 109)⟩,⟨(R u6 Z1077 6),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3735,(R u6 Z1077 6)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u96 Z1412 96),(R u115 Z2833 115),Z3938⟩,⟨Z480,Z1693,(R (R Z3205 u122 122) u125 125),Z4029⟩,⟨Z880,(R Z2034 u56 56),Z3446,(R Z4164 u56 56)⟩,⟨(R u7 Z1126 7),Z2586,Z3817,(R u7 Z1126 7)⟩⟩,⟨⟨(R u70 Z274 70),(R u29 Z1454 29),Z2889,(R Z3962 u109 109)⟩,⟨(R u6 Z635 6),Z1852,(R (R Z3258 u123 123) u125 125),(R Z4054 u109 109)⟩,⟨(R u115 Z933 115),(R Z2297 u41 41),Z3564,(R u115 Z933 115)⟩,⟨(R (R Z1187 u32 32) u56 56),(R u115 Z2678 115),Z3862,(R (R Z1187 u32 32) u56 56)⟩⟩,⟨⟨(R u71 Z309 71),Z1534,(R (R u57 (R Z2929 u41 41) 57) u58 58),Z3982⟩,⟨(R u7 Z703 7),(R u70 Z1935 70),Z3318,(R (R Z4102 u100 100) u106 106)⟩,⟨Z1000,Z2346,Z3653,Z1000⟩,⟨Z1275,Z2722,Z3884,Z1275⟩⟩⟩,⟨⟨⟨Z35,(R Z1373 u123 123),Z2787,(R Z3922 u109 109)⟩,⟨Z425,(R u96 Z1627 96),(R u57 Z3116 57),Z4012⟩,⟨(R u65 Z830 65),(R u71 Z1991 71),Z3385,(R Z4139 u109 109)⟩,⟨(R u70 Z1093 70),(R u57 Z2497 57),Z3758,(R u70 Z1093 70)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1417,(R u115 Z2839 115),Z3944⟩,⟨(R u107 Z519 107),Z1701,(R Z3210 u122 122),(R Z4036 u100 100)⟩,⟨Z892,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3483,Z892⟩,⟨(R u71 Z1142 71),(R (R Z2592 u113 113) u122 122),Z3830,(R u71 Z1142 71)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u29 Z1488 29),Z2906,Z3970⟩,⟨(R u6 Z650 6),Z1869,(R (R Z3263 u123 123) u125 125),Z4060⟩,⟨Z945,Z2329,Z3570,Z945⟩,⟨(R u96 Z1207 96),Z2686,Z3868,(R u96 Z1207 96)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1552,Z3052,Z3986⟩,⟨(R u71 Z729 71),(R u70 Z1944 70),Z3323,(R (R Z4109 u56 56) u100 100)⟩,⟨(R u29 Z1013 29),(R u48 Z2385 48),Z3666,(R u29 Z1013 29)⟩,⟨(R (R Z1293 u28 28) u58 58),(R (R Z2751 u113 113) u125 125),Z3897,(R (R Z1293 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z1404,Z2792,Z3930⟩,⟨Z437,(R u96 Z1635 96),(R u57 (R u29 Z3123 29) 57),Z4016⟩,⟨Z849,(R u71 Z1999 71),Z3424,Z4151⟩,⟨(R u70 Z1102 70),Z2541,Z3763,(R u70 Z1102 70)⟩⟩,⟨⟨(R u6 Z255 6),Z1421,(R u115 Z2844 115),Z3948⟩,⟨(R (R Z553 u28 28) u44 44),Z1716,(R Z3233 u64 64),Z4043⟩,⟨Z897,(R u107 Z2201 107),Z3510,Z897⟩,⟨(R u71 Z1150 71),(R (R u115 (R Z2641 u113 113) 115) u123 123),Z3839,(R u71 Z1150 71)⟩⟩,⟨⟨(R u7 Z294 7),(R u96 Z1518 96),Z2910,Z3974⟩,⟨(R u70 Z674 70),(R (R (R Z1903 u69 69) u97 97) u109 109),Z3295,(R Z4066 u106 106)⟩,⟨(R Z974 u52 52),Z2334,Z3589,(R Z974 u52 52)⟩,⟨(R u57 Z1225 57),Z2700,Z3876,(R u57 Z1225 57)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u96 Z1567 96),(R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58),(R Z3994 u106 106)⟩,⟨(R u48 Z746 48),(R u70 Z1950 70),Z3335,(R (R Z4114 u106 106) u109 109)⟩,⟨(R (R Z1054 u69 69) u93 93),(R u107 Z2425 107),Z3690,(R (R Z1054 u69 69) u93 93)⟩,⟨(R (R Z1317 u89 89) u122 122),Z2759,Z3902,(R (R Z1317 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u96 Z1408 96),Z2806,Z3934⟩,⟨(R (R Z469 u73 73) u106 106),(R u96 Z1639 96),(R (R Z3179 u58 58) u64 64),(R Z4023 u109 109)⟩,⟨Z863,Z2005,Z3434,Z4160⟩,⟨(R u7 Z1116 7),(R (R Z2563 u52 52) u58 58),Z3778,(R u7 Z1116 7)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u29 Z1440 29),(R u115 Z2849 115),(R Z3956 u100 100)⟩,⟨(R u29 Z590 29),(R (R Z1820 u44 44) u52 52),Z3237,Z4047⟩,⟨(R Z921 u51 51),(R u107 Z2214 107),Z3524,(R Z921 u51 51)⟩,⟨(R u71 Z1156 71),(R (R u115 (R Z2646 u113 113) 115) u123 123),Z3858,(R u71 Z1156 71)⟩⟩,⟨⟨(R u71 Z301 71),(R u96 Z1523 96),(R u57 Z2922 57),Z3978⟩,⟨(R u7 Z688 7),(R u6 Z1918 6),(R u96 Z3303 96),(R Z4073 u56 56)⟩,⟨Z978,(R u48 Z2341 48),Z3613,Z978⟩,⟨(R u57 Z1232 57),Z2710,Z3880,(R u57 Z1232 57)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1579,(R (R Z3100 u122 122) u123 123),Z4002⟩,⟨(R u96 Z777 96),(R u7 Z1965 7),Z3372,(R Z4120 u106 106)⟩,⟨(R u6 Z1067 6),(R u48 Z2450 48),Z3712,(R u6 Z1067 6)⟩,⟨Z1322,Z2770,Z3907,Z1322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z1370 u89 89) u123 123),Z2784,(R Z3917 u106 106)⟩,⟨(R u1 Z379 1),(R u96 Z1623 96),(R u57 Z3110 57),Z4009⟩,⟨Z814,(R u7 Z1978 7),Z3380,(R (R Z4136 u56 56) u109 109)⟩,⟨Z1079,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3737,Z1079⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u96 Z1413 96),Z2834,Z3939⟩,⟨(R Z496 u43 43),Z1695,(R (R Z3206 u122 122) u125 125),Z4030⟩,⟨Z882,(R (R Z2059 u100 100) u112 112),Z3469,Z4165⟩,⟨(R u7 Z1127 7),(R (R Z2588 u113 113) u122 122),Z3818,(R u7 Z1127 7)⟩⟩,⟨⟨(R u70 Z275 70),Z1481,Z2896,Z3965⟩,⟨(R u6 Z641 6),Z1858,(R (R Z3259 u123 123) u125 125),Z4056⟩,⟨(R u115 Z937 115),(R Z2299 u41 41),Z3566,(R u115 Z937 115)⟩,⟨(R u96 Z1194 96),(R u115 Z2680 115),Z3863,(R u96 Z1194 96)⟩⟩,⟨⟨(R u71 Z310 71),(R u29 Z1547 29),(R u57 Z3000 57),Z3983⟩,⟨(R u7 Z704 7),(R u70 Z1938 70),Z3319,(R (R Z4104 u100 100) u109 109)⟩,⟨Z1001,Z2348,Z3656,Z1001⟩,⟨Z1277,(R (R Z2747 u113 113) u125 125),Z3885,Z1277⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z1374 u89 89) u123 123),Z2788,Z3925⟩,⟨Z431,(R u96 Z1629 96),(R u57 Z3117 57),Z4013⟩,⟨(R (R Z840 u89 89) u113 113),(R u71 Z1993 71),Z3386,Z4148⟩,⟨(R u70 Z1095 70),(R u57 Z2505 57),Z3759,(R u70 Z1095 70)⟩⟩,⟨⟨Z161,(R u96 Z1418 96),Z2840,Z3945⟩,⟨Z527,Z1704,Z3211,(R Z4037 u106 106)⟩,⟨Z894,(R (R Z2142 u41 41) u58 58),Z3501,Z894⟩,⟨(R u71 Z1144 71),(R u115 Z2626 115),Z3833,(R u71 Z1144 71)⟩⟩,⟨⟨(R u7 Z285 7),(R u29 Z1490 29),Z2907,(R Z3971 u56 56)⟩,⟨(R u70 Z668 70),(R Z1875 u5 5),Z3291,Z4061⟩,⟨Z951,(R u48 Z2330 48),Z3572,Z951⟩,⟨Z1212,Z2688,Z3873,Z1212⟩⟩,⟨⟨Z315,Z1553,(R (R (R (R Z3073 u44 44) u52 52) u58 58) u64 64),(R Z3991 u100 100)⟩,⟨(R u71 Z730 71),(R u70 Z1946 70),Z3327,(R Z4110 u100 100)⟩,⟨(R u29 Z1022 29),(R u48 Z2386 48),Z3670,(R u29 Z1022 29)⟩,⟨(R Z1294 u58 58),(R (R Z2752 u113 113) u125 125),Z3898,(R Z1294 u58 58)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z1405,Z2793,(R Z3931 u56 56)⟩,⟨Z440,(R u96 Z1636 96),(R u57 (R u29 Z3124 29) 57),Z4017⟩,⟨Z856,(R u71 Z2002 71),Z3425,Z4152⟩,⟨(R u70 Z1103 70),Z2547,Z3773,(R u70 Z1103 70)⟩⟩,⟨⟨(R u6 Z256 6),(R u29 Z1430 29),(R u115 Z2845 115),Z3949⟩,⟨Z574,(R (R (R Z1741 u97 97) u100 100) u106 106),(R Z3234 u64 64),(R Z4044 u56 56)⟩,⟨Z898,(R u107 Z2205 107),Z3512,Z898⟩,⟨(R u71 Z1152 71),(R (R u115 (R Z2642 u113 113) 115) u123 123),Z3840,(R u71 Z1152 71)⟩⟩,⟨⟨(R u7 Z295 7),(R u96 Z1519 96),Z2911,Z3975⟩,⟨(R u70 Z676 70),(R u6 Z1909 6),(R u96 Z3297 96),(R Z4068 u109 109)⟩,⟨(R (R Z975 u28 28) u52 52),Z2335,Z3591,(R (R Z975 u28 28) u52 52)⟩,⟨(R u57 Z1226 57),Z2703,Z3877,(R u57 Z1226 57)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u96 Z1569 96),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z3997 u109 109)⟩,⟨(R u48 Z752 48),(R u70 Z1951 70),Z3337,(R Z4116 u106 106)⟩,⟨Z1057,(R u107 Z2427 107),Z3707,Z1057⟩,⟨(R (R Z1318 u89 89) u122 122),Z2760,Z3904,(R (R Z1318 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1409,Z2820,Z3935⟩,⟨(R (R Z472 u73 73) u106 106),(R u1 Z1650 1),(R (R Z3180 u58 58) u64 64),Z4025⟩,⟨Z873,Z2011,Z3437,Z4161⟩,⟨(R u7 Z1118 7),(R (R Z2565 u52 52) u58 58),Z3780,(R u7 Z1118 7)⟩⟩,⟨⟨(R u70 Z271 70),(R u29 Z1450 29),(R u115 Z2850 115),(R Z3957 u106 106)⟩,⟨(R u29 Z596 29),(R (R Z1823 u44 44) u52 52),Z3245,Z4048⟩,⟨Z926,(R (R u107 Z2221 107) u123 123),Z3534,Z926⟩,⟨Z1158,(R u115 Z2674 115),Z3859,Z1158⟩⟩,⟨⟨(R u71 Z302 71),Z1525,(R u57 Z2923 57),Z3979⟩,⟨(R u7 Z694 7),(R u6 Z1921 6),(R u96 Z3305 96),Z4074⟩,⟨Z979,(R u48 Z2342 48),Z3620,Z979⟩,⟨(R u57 (R u29 Z1234 29) 57),Z2712,Z3881,(R u57 (R u29 Z1234 29) 57)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z1586 u93 93),(R (R Z3101 u122 122) u123 123),Z4005⟩,⟨(R Z787 u112 112),(R u7 Z1967 7),Z3373,(R Z4121 u106 106)⟩,⟨(R u6 Z1069 6),(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3713,(R u6 Z1069 6)⟩,⟨(R Z1344 u28 28),Z2771,Z3908,(R Z1344 u28 28)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458786 ok2458786)

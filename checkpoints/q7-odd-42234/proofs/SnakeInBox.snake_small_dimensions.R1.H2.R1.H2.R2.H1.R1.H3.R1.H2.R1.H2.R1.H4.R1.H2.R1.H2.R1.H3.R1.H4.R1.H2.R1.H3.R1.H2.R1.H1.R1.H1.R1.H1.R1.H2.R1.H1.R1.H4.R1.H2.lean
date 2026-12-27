import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2477812 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 3441003) (lf 1204357) (lf 1204357)) (lf 12550840499) (lf 113813212455107) (lf 16980484269)) (node (node (lf 14161207443) (lf 14228185172) (lf 14161207443) (lf 14161207443)) (lf 66524816023577) (lf 14698569923) (lf 1153058410315055288)) (node (node (lf 120407194837147) (lf 139650057355316) (lf 120407194837147) (lf 120407194837147)) (lf 9298023808194401632412) (lf 68725718605901) (lf 9445881518900173848766)) (node (lf 11611218085) (lf 9445602263833815416992) (lf 1892579) (lf 3408183))) (node (node (node (lf 1188972293469110281) (lf 3252619) (lf 1188972293469110281) (lf 1188972293469110281)) (lf 103915996995733) (lf 7315628109) (lf 131407076245678)) (node (node (lf 99516339658901) (lf 12885426193) (lf 99516339658901) (lf 99516339658901)) (lf 101716973658265) (lf 990909030104334484) (lf 16846119099)) (node (node (lf 6241394717) (lf 16912957564) (lf 6241394717) (lf 6241394717)) (lf 106115691372703) (lf 16980353237) (lf 3449251)) (node (lf 1333122668064743432) (lf 13758931139) (lf 129757942939812) (lf 3473729))) (node (node (node (lf 1417373) (lf 3359103) (lf 1417373) (lf 1417373)) (lf 170428463505430) (lf 6376005711) (lf 2023603)) (node (node (lf 100615985504407) (lf 92369177608216) (lf 100615985504407) (lf 100615985504407)) (lf 855787295844221082) (lf 16711885001) (lf 1153060609606910172)) (node (node (lf 2214846487) (lf 126458065109076) (lf 2214846487) (lf 2214846487)) (lf 9371806279240076607646) (lf 14967070927) (lf 3244303)) (node (lf 6789194545579406164104) (lf 927851487757353094) (lf 9076870067985174806694) (lf 3211601))) (node (node (node (lf 1695919) (lf 13422862408) (lf 1695919) (lf 1695919)) (lf 31339772813337) (lf 8781650092566125297862) (lf 25233924200)) (node (node (lf 119307280507029) (lf 109962437656616) (lf 119307280507029) (lf 119307280507029)) (lf 139101174472891) (lf 121510733439179) (lf 141304358985951)) (node (lf 14966841503) (lf 141300197744825) (lf 14832836817) (lf 3375401)) (node (lf 12819226791) (lf 128107132035271) (lf 136904835915977) (lf 3440987)))) (node (node (node (node (lf 1597587) (lf 3408241) (lf 1597587) (lf 1597587)) (lf 12550824083) (lf 113263389532354) (lf 1040495)) (node (node (lf 1220629) (lf 16912539772) (lf 1220629) (lf 1220629)) (lf 101717107974313) (lf 51132995510293) (lf 2056315)) (node (node (lf 102815008776339) (lf 116560447045686) (lf 102815008776339) (lf 102815008776339)) (lf 35738356211743) (lf 12839352759550854397980) (lf 141304359002305)) (node (lf 100617059377319) (lf 15235326147) (lf 15638225093) (lf 3522871))) (node (node (node (lf 6198790635083801870468) (lf 3449251) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 103915996881045) (lf 14832738507) (lf 7315529777)) (node (node (lf 6641530511650192507012) (lf 14227767313) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 136902151184553) (lf 5570617367) (lf 68726792364093)) (node (node (lf 10805813403) (lf 119859653066816) (lf 10805813403) (lf 10805813403)) (lf 105015911309487) (lf 139103053717709) (lf 3383707)) (node (lf 101716168335525) (lf 14295834821) (lf 196819561537606) (lf 3227973))) (node (node (node (lf 253969) (lf 3473791) (lf 253969) (lf 253969)) (lf 135802505339063) (lf 7449731143) (lf 1859795)) (node (node (lf 819742003801809030) (lf 105563317338136) (lf 819742003801809030) (lf 819742003801809030)) (lf 1126003273486450842) (lf 1117012018828214424) (lf 1139548160517701820)) (node (node (lf 4228112407) (lf 126458467762266) (lf 4228112407) (lf 4228112407)) (lf 35738356162593) (lf 17114587295) (lf 3227925)) (node (lf 8560118009301034123400) (lf 44535120453701) (lf 7047274537) (lf 3424597))) (node (node (node (lf 270353) (lf 16644087928) (lf 270353) (lf 270353)) (lf 66524816023607) (lf 12396576851988690042896) (lf 206716307046456)) (node (node (lf 119307280490633) (lf 136350717116456) (lf 119307280490633) (lf 119307280490633)) (lf 139100906021037) (lf 122610245001371) (lf 141304358887647)) (node (lf 35736342732825) (lf 141300197728441) (lf 14832771233) (lf 3506473)) (node (lf 1450033) (lf 119310502109321) (lf 16712016041) (lf 3162463)))) (node (node (node (node (lf 1351813) (lf 3506545) (lf 1351813) (lf 1351813)) (lf 169328817668149) (lf 5167996997) (lf 8523735119)) (node (node (lf 46732801187861) (lf 11274616849) (lf 46732801187861) (lf 46732801187861)) (lf 106115288719513) (lf 12544200348022960848916) (lf 1040507)) (node (node (lf 837756402579759250) (lf 138550679928886) (lf 837756402579759250) (lf 837756402579759250)) (lf 1432179870104207390) (lf 16980353243) (lf 17249050873)) (node (lf 819750800968704134) (lf 14161633475) (lf 15906709701) (lf 3277117))) (node (node (node (lf 630801) (lf 3187075) (lf 630801) (lf 630801)) (lf 846776247694688404) (lf 15906513101) (lf 1657385143260282928)) (node (node (lf 1237015) (lf 15435874321) (lf 1237015) (lf 1237015)) (lf 9150449853405433594024) (lf 188021991850006) (lf 14020088513050138345532)) (node (node (lf 10805813397) (lf 139650862661696) (lf 10805813397) (lf 10805813397)) (lf 140200551866527) (lf 6376087631) (lf 3178765)) (node (lf 97318121824393) (lf 5302198343) (lf 131407277777063) (lf 3424585))) (node (node (node (lf 1302673) (lf 1089553) (lf 1302673) (lf 1302673)) (lf 9076653869361651925158) (lf 14966989007) (lf 17114800375)) (node (node (lf 31337759301653) (lf 126454038577176) (lf 31337759301653) (lf 31337759301653)) (lf 68723839311925) (lf 51133398278219) (lf 69827243532351)) (node (node (lf 10805829783) (lf 136354877866086) (lf 10805829783) (lf 10805829783)) (lf 11806208975238779502624) (lf 14967087321) (lf 3424537)) (node (lf 15906250925) (lf 44535120437257) (lf 8121032777) (lf 3359063))) (node (node (node (lf 1319057) (lf 1187975) (lf 1319057) (lf 1319057)) (lf 35737953542185) (lf 941365585509941392) (lf 136905775456441)) (node (node (lf 6789122479188201341064) (lf 12483723316) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 139101174472885) (lf 9224371956933029675162) (lf 140204310388959)) (node (lf 10805829785) (lf 106115288670369) (lf 17248755873) (lf 3309873)) (node (lf 106114751783085) (lf 8560226109437932765320) (lf 8255299693) (lf 3359079)))) (node (node (node (node (lf 1368199) (lf 3424627) (lf 1368199) (lf 1368199)) (lf 1387141674337476628) (lf 6241787981) (lf 140203773452495)) (node (node (lf 99516071190675) (lf 12214255633) (lf 99516071190675) (lf 99516071190675)) (lf 136901614297241) (lf 990910679573217476) (lf 16980599003)) (node (node (lf 1946378261) (lf 14228602964) (lf 1946378261) (lf 1946378261)) (lf 106115691405487) (lf 121510733455517) (lf 1157564759124410560)) (node (lf 1035927981531652230) (lf 178125984563269) (lf 129757943185604) (lf 3350935))) (node (node (node (lf 1679505) (lf 3416479) (lf 1679505) (lf 1679505)) (lf 170428463513655) (lf 8707854109071898132676) (lf 24831279186)) (node (node (lf 3691241495) (lf 16912449553) (lf 3691241495) (lf 3691241495)) (lf 105016045559987) (lf 14564368537) (lf 141304224653533)) (node (node (lf 14832345237) (lf 136352864600136) (lf 14832345237) (lf 14832345237)) (lf 9371810785588751548590) (lf 69825364451359) (lf 3293453)) (node (lf 101716705222821) (lf 113812943986883) (lf 9076870068535266394278) (lf 3162443))) (node (node (node (lf 1433735) (lf 12080685108) (lf 1433735) (lf 1433735)) (lf 9076653868811560468630) (lf 16040714443) (lf 17114783927)) (node (node (lf 10330428900450345598984) (lf 98967321215016) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 1423205656064065564) (lf 122610379350227) (lf 1720444884831944766)) (node (node (lf 12819095707) (lf 139654620758136) (lf 12819095707) (lf 12819095707)) (lf 106115691421873) (lf 14967054497) (lf 3195163)) (node (lf 1062952877965025444) (lf 12101532526851584983048) (lf 13282196222757367775272) (lf 3490135))) (node (node (node (lf 10403094675) (lf 12214919222) (lf 10403094675) (lf 10403094675)) (lf 66524279119913) (lf 745555) (lf 141303956054201)) (node (node (lf 7969822190145161576584) (lf 119858847760436) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 139100905971869) (lf 1810525) (lf 9445881521099734106334)) (node (lf 12953329821) (lf 9445602264933595545776) (lf 1153043565163249824) (lf 3473717)) (node (lf 864788446912544912) (lf 1663051) (lf 893005) (lf 3506535))))) (node (node (node (node (node (lf 1597573) (lf 3457387) (lf 1597573) (lf 1597573)) (lf 12148170899) (lf 120410416455883) (lf 138554371571884)) (node (node (lf 12013756563) (lf 14630838362) (lf 12013756563) (lf 12013756563)) (lf 66524279021593) (lf 14698569875) (lf 1121531562716496056)) (node (node (lf 102814874558611) (lf 12483739702) (lf 102814874558611) (lf 102814874558611)) (lf 9298010295745849426076) (lf 68725718605853) (lf 9408965512754617893054)) (node (lf 12148088997) (lf 13356277955) (lf 1859779) (lf 3424567))) (node (node (node (lf 1188989885655154697) (lf 3375481) (lf 1188989885655154697) (lf 1188989885655154697)) (lf 103916265447589) (lf 100344827939109294114947140) (lf 139654017433774)) (node (node (lf 117108525703317) (lf 12886089792) (lf 117108525703317) (lf 117108525703317)) (lf 136901614280873) (lf 990910679573102740) (lf 1144052860663316666)) (node (node (lf 4093878293) (lf 17047175294) (lf 4093878293) (lf 4093878293)) (lf 140200686117047) (lf 14832803997) (lf 3482023)) (node (lf 10920940896786848227336) (lf 14295802051) (lf 1892455) (lf 3522881))) (node (node (node (lf 1679517) (lf 3383707) (lf 1679517) (lf 1679517)) (lf 105015777091763) (lf 7449747535) (lf 2056419)) (node (node (lf 100615985488019) (lf 98966247473176) (lf 100615985488019) (lf 100615985488019)) (lf 1126004373065261234) (lf 14564270233) (lf 1153060609606910140)) (node (node (lf 4228128799) (lf 136353669906516) (lf 4228128799) (lf 4228128799)) (lf 1581121) (lf 17114587355) (lf 3260687)) (node (lf 8560118009301034123428) (lf 1035941177416278150) (lf 1908841) (lf 3342673))) (node (node (node (lf 927837191354318982) (lf 14228168788) (lf 927837191354318982) (lf 927837191354318982)) (lf 66524279136309) (lf 1712209) (lf 206716307046456)) (node (node (lf 119307817394327) (lf 116559507521576) (lf 119307817394327) (lf 119307817394327)) (lf 103916399665325) (lf 121510733439131) (lf 141304358953199)) (node (lf 8191210140627843104918) (lf 141300197744801) (lf 17248788697) (lf 3408169)) (node (lf 16040452263) (lf 128107132035269) (lf 136904835915945) (lf 3195229)))) (node (node (node (node (lf 106662426886276) (lf 3441009) (lf 106662426886276) (lf 106662426886276)) (lf 837769598330101906) (lf 119860593524939) (lf 909391)) (node (node (lf 29139004497941) (lf 17046757502) (lf 29139004497941) (lf 29139004497941)) (lf 101717107974297) (lf 1531274456545771588) (lf 8523849851)) (node (node (lf 120407194820755) (lf 119858981978166) (lf 120407194820755) (lf 120407194820755)) (lf 69823350956087) (lf 12839492372788972978204) (lf 17249067257)) (node (lf 127005338443943) (lf 13624729795) (lf 15638225061) (lf 3309881))) (node (node (node (lf 7379382255801213173892) (lf 3473785) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 846777897163571364) (lf 15906480331) (lf 1657385143260479568)) (node (node (lf 7822122132367603810436) (lf 14228267092) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 136902151184537) (lf 6375923735) (lf 1711436586065690716)) (node (node (lf 10537361557) (lf 126456722931776) (lf 10537361557) (lf 10537361557)) (lf 105015911309471) (lf 139103053717661) (lf 3178761)) (node (lf 92919941079177) (lf 14295867589) (lf 1612349146718330950) (lf 3342661))) (node (node (node (lf 647185) (lf 3506559) (lf 647185) (lf 647185)) (lf 105015642742935) (lf 7449862223) (lf 1859763)) (node (node (lf 819742003734659206) (lf 109961363914776) (lf 819742003734659206) (lf 819742003734659206)) (lf 1126004372998078618) (lf 1794139) (lf 1153060608667254972)) (node (node (lf 6375596055) (lf 136354072559706) (lf 6375596055) (lf 6375596055)) (lf 35738221944865) (lf 140202699612367) (lf 3277079)) (node (lf 8560118009301034107016) (lf 57729259987013) (lf 66527500755017) (lf 3473749))) (node (node (node (lf 401425) (lf 16912523388) (lf 401425) (lf 401425)) (lf 31339772715033) (lf 14027448525) (lf 141303956300009)) (node (node (lf 119309428007061) (lf 138549740404776) (lf 119309428007061) (lf 119309428007061)) (lf 139100906021021) (lf 138003676356763) (lf 141304358887615)) (node (lf 10625473221738958618640) (lf 106115557105825) (lf 17248788641) (lf 3522857)) (node (lf 4362477609) (lf 128106595131529) (lf 15638012073) (lf 3318163)))) (node (node (node (node (lf 1613957) (lf 3539313) (lf 1613957) (lf 1613957)) (lf 1387141674337476628) (lf 6241755211) (lf 8523735143)) (node (node (lf 1243022086335823893) (lf 11275477032) (lf 1243022086335823893) (lf 1243022086335823893)) (lf 136902151184567) (lf 121510599237829) (lf 8523833435)) (node (node (lf 981871590655615122) (lf 139650191573046) (lf 981871590655615122) (lf 981871590655615122)) (lf 11732696719620923899934) (lf 14832853149) (lf 141304224751809)) (node (lf 1035923583082487942) (lf 8338874188302428700867) (lf 15906709669) (lf 3162431))) (node (node (node (lf 147339658625040) (lf 3219847) (lf 147339658625040) (lf 147339658625040)) (lf 846777897163456660) (lf 14832738501) (lf 1657385142991847472)) (node (node (lf 30238650343447) (lf 15436226662) (lf 30238650343447) (lf 30238650343447)) (lf 9150449853405433594008) (lf 188022797156374) (lf 1711436585126035516)) (node (node (lf 12684894365) (lf 116561655005256) (lf 12684894365) (lf 12684894365)) (lf 140200551833775) (lf 8523604059) (lf 3195149)) (node (lf 128104984289447) (lf 6912811079) (lf 135805726941383) (lf 3457353))) (node (node (node (lf 1433745) (lf 1187973) (lf 1433745) (lf 1433745)) (lf 9076653869361651925142) (lf 16040730831) (lf 16712130791)) (node (node (lf 10330320810210796666888) (lf 136349643374616) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 68723839311901) (lf 104576584825608357357961290) (lf 69826438225983)) (node (node (lf 12819112095) (lf 138553901154406) (lf 12819112095) (lf 12819112095)) (lf 11806208975238511067168) (lf 17248805085) (lf 3473689)) (node (lf 12684992677) (lf 12101532530700077023300) (lf 8121032745) (lf 3408215))) (node (node (node (lf 1450129) (lf 10201653272) (lf 1450129) (lf 1450129)) (lf 35737953542169) (lf 1728595) (lf 136905775325369)) (node (node (lf 7969714099905612644488) (lf 105565196386356) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 139101174472877) (lf 9224371956933029609626) (lf 140204310388927)) (node (lf 12953329823) (lf 141300197695649) (lf 17248690337) (lf 3375413)) (node (lf 106114751783081) (lf 8560262138234951729288) (lf 1630370142700273738) (lf 3408231)))) (node (node (node (node (lf 1630343) (lf 3473779) (lf 1630343) (lf 1630343)) (lf 103916265447603) (lf 7315529805) (lf 140203773452463)) (node (node (lf 117108257235091) (lf 12215001142) (lf 117108257235091) (lf 117108257235091)) (lf 106115288703145) (lf 8117540287063797563540) (lf 16980598971)) (node (node (lf 4093878299) (lf 14631256154) (lf 4093878299) (lf 4093878299)) (lf 106115691405471) (lf 139103053766861) (lf 3219847)) (node (lf 1384489) (lf 112713432342723) (lf 129757943185572) (lf 3375425))) (node (node (node (lf 1286277) (lf 3441021) (lf 1286277) (lf 1286277)) (lf 1396149973103861782) (lf 1695823) (lf 2056439)) (node (node (lf 1252030385236410391) (lf 16912621692) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 105016045559963) (lf 136903762026697) (lf 141304224653501)) (node (node (lf 14832607389) (lf 138551887888456) (lf 14832607389) (lf 14832607389)) (lf 9371810785588751548574) (lf 8523604047) (lf 3326221)) (node (lf 97318121808009) (lf 127007083520195) (lf 8781695141208057757862) (lf 3342667))) (node (node (node (lf 1695879) (lf 12214902838) (lf 1695879) (lf 1695879)) (lf 1515577) (lf 14966972615) (lf 16577781943)) (node (node (lf 10330428900450345582600) (lf 100066832859176) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 106115557187765) (lf 122610379350219) (lf 1720444884026638398)) (node (node (lf 14966579355) (lf 139654889193596) (lf 14966579355) (lf 14966579355)) (lf 106115691421857) (lf 17248805073) (lf 3178785)) (node (lf 11879702695) (lf 12101532530700077023240) (lf 16712016103) (lf 3539287))) (node (node (node (lf 12013707411) (lf 1523847) (lf 12013707411) (lf 12013707411)) (lf 66524279119897) (lf 14698586323) (lf 136904835801273)) (node (node (lf 7969822190145161560200) (lf 126455917625396) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 7084401006900703232156) (lf 51133398294605) (lf 9445881521099734106302)) (node (lf 12953329817) (lf 9445602264933595545760) (lf 1153043565163184288) (lf 3506485)) (node (lf 864788446912512144) (lf 6107537483) (lf 8389501005) (lf 3539303))))) (node (node (node (node (node (lf 1204359) (lf 3285391) (lf 1204359) (lf 1204359)) (lf 12550856883) (lf 120410282221763) (lf 1957999)) (node (node (lf 14161240211) (lf 15436144742) (lf 14161240211) (lf 14161240211)) (lf 94300641436780481776779288) (lf 981901281160872082) (lf 9445854497302006923448)) (node (node (lf 120407060603027) (lf 105565330604086) (lf 120407060603027) (lf 120407060603027)) (lf 9298023808193998979228) (lf 68725718556749) (lf 141304359002361)) (node (lf 12148121765) (lf 13624713411) (lf 15504007363) (lf 3473719))) (node (node (node (lf 1188989886728896521) (lf 3408249) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 103916265447573) (lf 14027432139) (lf 1144045712428351662)) (node (node (lf 117110136316053) (lf 13422362641) (lf 117110136316053) (lf 117110136316053)) (lf 136901614280857) (lf 6376022087) (lf 2072701)) (node (node (lf 6241361941) (lf 109964048269376) (lf 6241361941) (lf 6241361941)) (lf 140200686117039) (lf 16980353229) (lf 3514795)) (node (lf 10920940896786848227336) (lf 117111747322053) (lf 1612349146718330950) (lf 3547567))) (node (node (node (lf 1679533) (lf 3408255) (lf 1679533) (lf 1679533)) (lf 105015777091751) (lf 5302214727) (lf 2056403)) (node (node (lf 711652314142883974) (lf 100065759117336) (lf 711652314142883974) (lf 711652314142883974)) (lf 9224227824150620029082) (lf 16711884953) (lf 1153060609606779068)) (node (node (lf 6375612447) (lf 138552693194836) (lf 6375612447) (lf 6375612447)) (lf 35738356260913) (lf 14967070879) (lf 3293455)) (node (lf 8560081976655523119240) (lf 1035941177349128326) (lf 8121032807) (lf 3375445))) (node (node (node (lf 1187857) (lf 14630821978) (lf 1187857) (lf 1187857)) (lf 35737953558569) (lf 5436465225) (lf 25233924152)) (node (node (lf 101715631349909) (lf 119858042454056) (lf 101715631349909) (lf 101715631349909)) (lf 103916399665309) (lf 121510733373595) (lf 141304358953183)) (node (lf 1318945) (lf 106115557171377) (lf 14832836769) (lf 3424553)) (node (lf 16040583343) (lf 114912455598217) (lf 128108608430249) (lf 3277149)))) (node (node (node (node (lf 1122437) (lf 3457393) (lf 1122437) (lf 1122437)) (lf 1482805) (lf 119860593516738) (lf 8523735143)) (node (node (lf 46731190542357) (lf 10200743953) (lf 46731190542357) (lf 46731190542357)) (lf 136901614297269) (lf 1531274456545771540) (lf 1024123)) (node (node (lf 120409073901723) (lf 126456051843126) (lf 120409073901723) (lf 120409073901723)) (lf 69823350956063) (lf 14832853205) (lf 141304358969537)) (node (lf 127005875314855) (lf 14161600707) (lf 15906660549) (lf 3178813))) (node (node (node (lf 7379454313395251101828) (lf 3506553) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 846777897163571348) (lf 14027432133) (lf 1657385143260479536)) (node (node (lf 7822230220957683957892) (lf 14630469649) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 136901614182553) (lf 188022797254726) (lf 1711436586065690684)) (node (node (lf 12684861595) (lf 136352327729216) (lf 12684861595) (lf 12684861595)) (lf 140200551866551) (lf 9298154428528259072156) (lf 3211529)) (node (lf 128104447402149) (lf 7822338331541218279556) (lf 196819964190790) (lf 3227975))) (node (node (node (lf 647199) (lf 3539327) (lf 647199) (lf 647199)) (lf 135802505322647) (lf 14027448523) (lf 1728691)) (node (node (lf 1253401) (lf 116558433779736) (lf 1253401) (lf 1253401)) (lf 1548349) (lf 52233044189267) (lf 2089087)) (node (node (lf 6375858207) (lf 138553095848026) (lf 6375858207) (lf 6375858207)) (lf 11806208975238779568176) (lf 140202699612319) (lf 3375385)) (node (lf 11879686309) (lf 40136939708425) (lf 66527500754985) (lf 3490133))) (node (node (node (lf 663569) (lf 17046741118) (lf 663569) (lf 663569)) (lf 66524279136297) (lf 14027448521) (lf 141303956299961)) (node (node (lf 101715631349897) (lf 139649252048936) (lf 101715631349897) (lf 101715631349897)) (lf 106115557138605) (lf 9224371956933029675210) (lf 141304358756543)) (node (lf 10625612834976808796176) (lf 141300197728433) (lf 17248755921) (lf 3178801)) (node (lf 1369129474381381648) (lf 8560262142083443769540) (lf 136904835670185) (lf 3342687)))) (node (node (node (node (lf 1122439) (lf 3359091) (lf 1122439) (lf 1122439)) (lf 169328549208084) (lf 7315497035) (lf 8523735119)) (node (node (lf 1243039678521868309) (lf 12080021521) (lf 1243039678521868309) (lf 1243039678521868309)) (lf 101717107875993) (lf 119311307415701) (lf 1007707)) (node (node (lf 981886983818403986) (lf 12886425664) (lf 981886983818403986) (lf 981886983818403986)) (lf 1432213955031851038) (lf 121510733455565) (lf 17249050817)) (node (lf 1035927981128999046) (lf 1613893) (lf 15637979301) (lf 3211583))) (node (node (node (lf 1286289) (lf 3375485) (lf 1286289) (lf 1286289)) (lf 1499191) (lf 15906480325) (lf 1657384043480219696)) (node (node (lf 2080579607) (lf 16643981329) (lf 2080579607) (lf 2080579607)) (lf 9150449853405433495704) (lf 14564368585) (lf 141304224768237)) (node (node (lf 14832378013) (lf 119860189937736) (lf 14832378013) (lf 14832378013)) (lf 140200551833759) (lf 6376087583) (lf 3244301)) (node (lf 101716168335497) (lf 6912860231) (lf 131407143297191) (lf 3490121))) (node (node (node (lf 1695889) (lf 10201636888) (lf 1695889) (lf 1695889)) (lf 9076626847213796245654) (lf 13893198023) (lf 16712130743)) (node (node (lf 10330428900450345598996) (lf 138548666662936) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 68723570810909) (lf 104576584825608357357961242) (lf 1720444884832075870)) (node (node (lf 14966595743) (lf 139653412798566) (lf 14966595743) (lf 14966595743)) (lf 11806208974138999439392) (lf 14967087265) (lf 3490073)) (node (lf 15906218149) (lf 12101424440460528091144) (lf 7047028777) (lf 3424599))) (node (node (node (lf 1712273) (lf 11275395112) (lf 1712273) (lf 1712273)) (lf 66524816023605) (lf 696403) (lf 141303956185305)) (node (node (lf 7969822190145161576596) (lf 109963242962996) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 139101174472861) (lf 9224362949183415074970) (lf 140204310257855)) (node (lf 106113677893785) (lf 141300197630113) (lf 1153043565163249872) (lf 3391797)) (node (lf 106114751766697) (lf 8560262142083443769480) (lf 1941613) (lf 3424615)))) (node (node (node (node (lf 1122313) (lf 3506547) (lf 1122313) (lf 1122313)) (lf 101716973740197) (lf 6241755205) (lf 139654017630414)) (node (node (lf 117108525670547) (lf 1523729) (lf 117108525670547) (lf 117108525670547)) (lf 106115288703129) (lf 990910679573217428) (lf 17114816731)) (node (node (lf 2214830101) (lf 15436562534) (lf 2214830101) (lf 2214830101)) (lf 140200686117051) (lf 139103053766813) (lf 3350935)) (node (lf 1333122668064800809) (lf 117111478853827) (lf 127558517031076) (lf 3408193))) (node (node (node (lf 1417349) (lf 3473789) (lf 1417349) (lf 1417349)) (lf 170428060852246) (lf 5436465227) (lf 2023651)) (node (node (lf 87421443301523) (lf 17046683665) (lf 87421443301523) (lf 87421443301523)) (lf 103916399648923) (lf 119311307448473) (lf 141304224522429)) (node (node (lf 8117414157133615939732) (lf 139651399532616) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 9371810785588751483038) (lf 8523603999) (lf 3162383)) (node (lf 128105521160357) (lf 127007486189767) (lf 9076843046387410583718) (lf 3375437))) (node (node (node (lf 1433759) (lf 1523845) (lf 1433759) (lf 1433759)) (lf 35737953558581) (lf 16040714439) (lf 1144050661371723958)) (node (node (lf 88520954929301) (lf 12483625000) (lf 88520954929301) (lf 88520954929301)) (lf 106115557187757) (lf 138003676373211) (lf 14093884496544365527102)) (node (lf 12819095703) (lf 141300197744829) (lf 14966988961) (lf 3211553)) (node (lf 12819243183) (lf 12101532530700077006856) (lf 15638257865) (lf 3359067))) (node (node (node (lf 14161191059) (lf 12886007872) (lf 14161191059) (lf 14161191059)) (lf 35737953443865) (lf 14295916739) (lf 1153058410315186392)) (node (node (lf 1269787) (lf 136351522422836) (lf 1269787) (lf 1269787)) (lf 9298023808194401697964) (lf 68725718605909) (lf 9445881521099733975230)) (node (lf 7084274890716363292816) (lf 9445602264933595480224) (lf 1153043564894748832) (lf 3522869)) (node (lf 864788446778294416) (lf 6107553867) (lf 8389501005) (lf 3178857))))) (node (node (node (node (node (lf 1597575) (lf 3375473) (lf 1597575) (lf 1597575)) (lf 12282388627) (lf 120410416439491) (lf 909415)) (node (node (lf 7748434236364146507923) (lf 16644104312) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106115288719541) (lf 1744981) (lf 1153058409375531192)) (node (node (lf 120409073885339) (lf 109963377180726) (lf 120409073885339) (lf 120409073885339)) (lf 1564735) (lf 68725718556701) (lf 17249067261)) (node (lf 810742502202318980) (lf 14161584323) (lf 15906709731) (lf 3506487))) (node (node (node (lf 110512261243017) (lf 3424633) (lf 110512261243017) (lf 110512261243017)) (lf 101716973625493) (lf 13758980293) (lf 7449976937)) (node (node (lf 117110136348821) (lf 13422960712) (lf 117110136348821) (lf 117110136348821)) (lf 106115288604825) (lf 6376022039) (lf 68727731888189)) (node (node (lf 6241624093) (lf 116561118134336) (lf 6241624093) (lf 6241624093)) (lf 140200686117023) (lf 16980353181) (lf 3547567)) (node (lf 97318121824421) (lf 13758963909) (lf 196819964199015) (lf 3178821))) (node (node (node (lf 918828892453732484) (lf 3441023) (lf 918828892453732484) (lf 918828892453732484)) (lf 105015777091735) (lf 6375989319) (lf 2056371)) (node (node (lf 819738705199775878) (lf 12483493912) (lf 819738705199775878) (lf 819738705199775878)) (lf 1126004373065261210) (lf 136903761928345) (lf 9445872513899808129212)) (node (node (lf 6375596059) (lf 139652204838996) (lf 6375596059) (lf 6375596059)) (lf 35738356260897) (lf 17114587343) (lf 3326223)) (node (lf 8560118005452542083208) (lf 1646665) (lf 7047274569) (lf 3391829))) (node (node (node (lf 139273) (lf 15436128358) (lf 139273) (lf 139273)) (lf 35737953558553) (lf 5436448841) (lf 206716307046456)) (node (node (lf 119307817394325) (lf 126455112319016) (lf 119307817394325) (lf 119307817394325)) (lf 139100906021045) (lf 122610245066907) (lf 141304358953151)) (node (lf 35736342749209) (lf 106115557171361) (lf 17248788689) (lf 3457321)) (node (lf 1071961176731410598) (lf 128107668906181) (lf 16712016073) (lf 3342685)))) (node (node (node (node (lf 1220741) (lf 3482023) (lf 1220741) (lf 1220741)) (lf 1387141674337476628) (lf 1679437) (lf 7449927759)) (node (node (lf 46732801155093) (lf 10201735192) (lf 46732801155093) (lf 46732801155093)) (lf 106115288719529) (lf 1531270608053633044) (lf 8389615707)) (node (node (lf 120409073868947) (lf 136351656640566) (lf 120409073868947) (lf 120409073868947)) (lf 69823216672799) (lf 14832853197) (lf 17249067201)) (node (lf 127005875364007) (lf 15235342531) (lf 15235326117) (lf 3195197))) (node (node (node (lf 237585) (lf 3539321) (lf 237585) (lf 237585)) (lf 828761849185206420) (lf 14832771277) (lf 13577299093589848621104)) (node (node (lf 7822230220957885309060) (lf 14630920282) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 7084382990303170461848) (lf 188022797254678) (lf 1711436586065559612)) (node (node (lf 14832345243) (lf 138551351017536) (lf 14832345243) (lf 14832345243)) (lf 140200551866543) (lf 1826911) (lf 3227913)) (node (lf 101716705222823) (lf 1630279) (lf 131407277777095) (lf 3375433))) (node (node (node (lf 148439304486928) (lf 1106053) (lf 148439304486928) (lf 148439304486928)) (lf 7010591510958326464662) (lf 14027448519) (lf 1126035161941164210)) (node (node (lf 18143619768341) (lf 119856968712216) (lf 18143619768341) (lf 18143619768341)) (lf 35738221977629) (lf 52233044189259) (lf 69827243663455)) (node (node (lf 10805829787) (lf 139652607492186) (lf 10805829787) (lf 10805829787)) (lf 11806208975238779568160) (lf 1144036915530023070) (lf 3408153)) (node (lf 12685025453) (lf 44535120453641) (lf 57731273269289) (lf 3539285))) (node (node (node (lf 1187977) (lf 1105937) (lf 1187977) (lf 1187977)) (lf 66524279136281) (lf 14027432137) (lf 136905775456473)) (node (node (lf 119309428072601) (lf 100067638165556) (lf 119309428072601) (lf 119309428072601)) (lf 106115557138589) (lf 8191345281055680184474) (lf 140204578824415)) (node (lf 106113677910169) (lf 141300197728417) (lf 14564335777) (lf 3211569)) (node (lf 97318524526761) (lf 7969930299079227113608) (lf 1117020816129196200) (lf 3514795)))) (node (node (node (node (lf 1237127) (lf 3391859) (lf 1237127) (lf 1237127)) (lf 169328817643540) (lf 5436448837) (lf 69826438291535)) (node (node (lf 86321931657363) (lf 12080783412) (lf 86321931657363) (lf 86321931657363)) (lf 136901614297257) (lf 121510330671253) (lf 17114833147)) (node (node (lf 1286173) (lf 13423296584) (lf 1286173) (lf 1286173)) (lf 106115691405495) (lf 139103053766869) (lf 17249018049)) (node (lf 8486322024707362447494) (lf 46734412161093) (lf 15906414757) (lf 3277119))) (node (node (node (lf 1417361) (lf 3391869) (lf 1417361) (lf 1417361)) (lf 34638441930775) (lf 15906611405) (lf 1007699)) (node (node (lf 3691192343) (lf 16644186232) (lf 3691192343) (lf 3691192343)) (lf 9150449853405299277976) (lf 16711885013) (lf 139105067049149)) (node (node (lf 12684861589) (lf 126457259802696) (lf 12684861589) (lf 12684861589)) (lf 7084410014100092207262) (lf 69825364451407) (lf 3260685)) (node (lf 128105521160359) (lf 1468229558850879559) (lf 9076870068535266394310) (lf 3539273))) (node (node (node (lf 1302663) (lf 11275378728) (lf 1302663) (lf 1302663)) (lf 9076653869361651826838) (lf 14966972619) (lf 17114783975)) (node (node (lf 10330428896601853558792) (lf 139648178307096) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1423172670715232284) (lf 104576584816600607743361050) (lf 1720444884832075838)) (node (node (lf 10671579287) (lf 138555109113976) (lf 10671579287) (lf 10671579287)) (lf 106115691421881) (lf 17248805081) (lf 3522841)) (node (lf 15906349229) (lf 99135754491495030974873608) (lf 66527500509225) (lf 3473751))) (node (node (node (lf 10134659219) (lf 12080701492) (lf 10134659219) (lf 10134659219)) (lf 31339638497305) (lf 6107603027) (lf 141303956185273)) (node (node (lf 7969822186296669536392) (lf 116560312827956) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 139100905971885) (lf 9224371956382669815962) (lf 140203773386943)) (node (lf 10805813401) (lf 7121298999747529801888) (lf 999920078052524192) (lf 3424565)) (node (lf 797232803100295312) (lf 8560262142083443753096) (lf 1024109) (lf 3457383)))) (node (node (node (node (lf 40134926082057) (lf 3539315) (lf 40134926082057) (lf 40134926082057)) (lf 101716973740181) (lf 7315497029) (lf 139654017630382)) (node (node (lf 117110136283283) (lf 1523857) (lf 117110136283283) (lf 117110136283283)) (lf 136902151184565) (lf 972894631594852500) (lf 17114816699)) (node (node (lf 4093911069) (lf 16644522104) (lf 4093911069) (lf 4093911069)) (lf 106115691372719) (lf 14832804045) (lf 3416479)) (node (lf 1333122667527872520) (lf 13490495683) (lf 129757540286628) (lf 3440961))) (node (node (node (lf 1679493) (lf 3539325) (lf 1679493) (lf 1679493)) (lf 1396149973103861782) (lf 5436465223) (lf 2023635)) (node (node (lf 100615582834835) (lf 17046839422) (lf 100615582834835) (lf 100615582834835)) (lf 105015911276699) (lf 136903762026649) (lf 139104127525053)) (node (node (lf 1302559) (lf 119860995244116) (lf 1302559) (lf 1302559)) (lf 9371810785588483047582) (lf 12913288357382577569822) (lf 3211535)) (node (lf 128104984289417) (lf 127007486173379) (lf 9076870068535266164902) (lf 3178833))) (node (node (node (lf 1695903) (lf 12885991488) (lf 1695903) (lf 1695903)) (lf 31339772813353) (lf 16040845519) (lf 2039929)) (node (node (lf 101715094462613) (lf 105564391079976) (lf 101715094462613) (lf 101715094462613)) (lf 106115557187741) (lf 122610379350171) (lf 141304358985967)) (node (lf 14966579351) (lf 106115691389089) (lf 17248805025) (lf 3277089)) (node (lf 16040468655) (lf 128106595147973) (lf 15638257833) (lf 3391835))) (node (node (node (lf 10403111059) (lf 13422878792) (lf 10403111059) (lf 10403111059)) (lf 66524816023593) (lf 14295916691) (lf 1153058410315186360)) (node (node (lf 155033153011739) (lf 138550545711156) (lf 155033153011739) (lf 155033153011739)) (lf 9298023808194401697948) (lf 51133398294557) (lf 9445881521099197104318)) (node (lf 99517413531813) (lf 9445602264933327044768) (lf 1153042465383121056) (lf 3359031)) (node (lf 12282405043) (lf 1486237360290627659) (lf 16980484301) (lf 3391851))))))
set_option maxRecDepth 524288 in
private def p2477812 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2da634f86fa96cf0a340ff822a96cb096c3324b6384fe224c5b0c07300de06340e04b5f8efe210c3a64b5d85ce227a5adc32d113d282e5058750879b12c41e680d6934326840274b59816e12c25abc0b704792d56039807104ea098c58488a29493023c5244b538fee02dc391878504792d463338b4f90461ca43f88b4d8c26169a5a5c6050b4d2d264cd8666968f1cc40194b458a5e15ea5a1c08f04292d0630488be967f198433285c304c609e459ec89b11262bc459dc5c511652cb63468b2c967309d459bcb0515f12cd638f8b33904a1992598c83b165f1c843bb821292fb25f44134b2d904a1c7c41b8b2b8bee1aaa594c5d10cc12c9e0e4818d11352c9623a808f09192c8e2f2828311252c861688212963f00cc29d853d130326043994b1d84f6199258dc30705852c662e888a6962f1984411872910822c5630486d496270ecc2564b118cc22c3e4118b0d8e522c2e40a863896132bf444d4b078cc2023c4168a2309192c1641d8b038e42209c3324b01906e1c7c57fc8250cc12bf6191837e95f70c7444f4af985a21aba57bc9910ccd2bd604782128f73023c13b821485ff20c43dc42fd85fe010417e4af388f613c2578c28f15df06340e44a2985ea28a2576c431085a1662575c28f04a12ba657489d18a4a2742574c9930d821b0c2938a2895cf1be437e832713a92b9621983ac95bb2b7443a88e100c6171c30c88e695bb175443f80630b92186449b42f385e617fc3008adc95c7170c008801310c2173c570c86715bf16042ce4add934e011c56dc2f50d890bce36086c305e6269a56cc27715af007c06d49a78a3a269a56ac2a702f603e2569c2f104592b461de85b6959f0e7c2ce4acd84ea1992565c693155d2b264238ac794ce19823d9c80f0f652b162fa85989587208c3314ac1943a209255fc72510592af60e9804695770c2c36b4ab9854a1a0255bc2a50cfd26ae39489aa956b1aac559ca1310692ac639487f10b512abe18586d8955b27dc2564aab90521f52554c183038d2a9e4d984ac954b210c3e84aa383d60692550c04f06222a7e3a188050f2d1e3e419878e9347268c3f14a9d8b8a2a6e1d985a494f3110453c47e990621fa254cc1f306ed2a5e10082db04551d1e3f6871d809e1c743a347af8fe2210c3d74a958f9e1df41074a938c2e1b52548c28d0d0525ee08782ca8ed71c9c3b5476590521d9210cc21912f61aba547c3a90b312a3632c8323145925ee4bd8776951725ec3e44a898c1a1692543c3b30b51294618b8a50950b06342dc4a83840a0cb452f4a818c321be253fc1e100c526be4d7884094fb0a343404a7b94ea1e7253cc4430da929de14f868094eb20e43ba4a7381b629c64168a6f8fde1d52536c3a90b3916b630985ac94d70e9424c4a698efe210c3cd4a678e42209a532c82710521e7a531c5ed1435298636c844b0dad297e34f82c494bb20cc3ac4a5b840a0b841624a59942a1b6252bc4ad08921b5252ac6110da9294e17382c494a308141294a4f9382169a526c4990c8a1b02525c3ab008d292623a848e948f19540ff828d04a51d9e3918766948b18e43b988431029290e2f18a41855219fa51fc6af147b209451dc839106d28e638f88370d5d28de38b867c946b0a7c33f4a33932a1dca518c69909e128be38f87f2945b07fc1438252940b28143b34a2b88f61434278477d8e4e1df2514c2f3008d289e41288390eea0852512c1ff05120952511c7250f99288610a8a1f8f9a1fbc3bd4a1d90721f1a50dc2a30d0528663068669142f1b5c50ac8231427210c4204a11873e002a507c9e9104528364138a0b9052202a504c82b0cd1281e3d98a05901e20aa501c20700152806149867e93ff0ea41fb49fd8bb619f24fdc7250f6927e625d867c93ef1f5441488468f5b20843d649f5850e27ba4f9c477091d27c62c085dd0b7927164e2877493df0bc41c049ed83fe1954146825493d71dcc4f4c8430fe1279e219804693cb194438589e3898a1a024f0c5fd0065277e1d5849504620bbc176804693bb1a5423b8638939b10a44e647a788220ffc1cc87b910621e9a4edc59d0b3610d41d649d588ba27524ecc61b08ba018a4ebc6530c9d27560f2806293a709d410849d18bfe1b024e7c5a7033a1fc44218760939b10ac36049cb8c9a0af427849c98b8a169a4e3c3950915271641c8824938708e42d387851383203c3fb49bf8b06193a4dec089042926ee08784f093730c6c16249b7816e08ea4dac4af091a26ce4d787d0936315342a58062935f1ca43e249ad8b3e16642f4818693571f4425649a98906120400549a78a36011a4d2c2090015268e419875c93431cfc4cfc0330e371c6c399499d8c0e169a4cdc82513331c7c3ba8210932f08e4411899590861dfa4c9c601008d264641187290fe2169a4c7c7050df526361d784ac93171fc42d2498984020b6c16249878c9619044bb498585a21ab24c1c3b9080e0e4a4c0c71b12ff1cfc027497d8d5625ee390883a92f317143314977831a16f24bac0a5093d25ce4b98971125525ce3328269121a25c62e2866092df060c2ce496d8b8a23ea4b1c96312c1259613a890492c7258c4b2818312d724144b4c27f11b5259e2e2894092cb258c13682690306237a4b1c25b045625864af890504ea23ba4afc26304d223ca4aec00f00f204ac0888051008d) (q (ReplayFast.packedGroup 6 0x12324eec6931615205633388230e5220544ee4a1f80e601c412d826913de228a4fac2810cc926d6039807113e91c960ff8a53113d01f629784f900aa01445de807d117e153c2a8851109be26d43928a1f117622dc451868b1776199441188250e521c7c4208837155e1b6457c86af11360c1c44b82cd113e07fc1624bcb84d219925e4c03710a6061a5e3c7d9178b1fbc3c34bc38fa620e440b49b3895a26cc2454bb1959a1994330889704b609fc2e18bb0978321c44298585001501f65de807d115611d429784f900ea01c40378551136a1c9450f88b711462eec3328823104a1ca438f87d10f8e12b45be848b075e02241ca80f307de223c4538ba9011e0ecc44d8897116619645dfc1ff0b02193a5dec05500a200e401a84dd0a5a1a5c2a74bbb80e201bc12d8281177303e44474a1f8aa622ac39288b7136a14bc27c8a1f111e2e945dac07300de198433285c304b609ec14188971763224c0c181ca974b11d4039807110462094394871f0fa21f1c5d48b7d1136023c44b828716130dfc553c317113d2886039807104b609bc5844a1f88ea01d4038806f01f203cc153825b0112224c5be87c50f8e1ca438f87d1104a12b433383af0b86175c5d247258aa622ac03789b500e21c9407c888f0d0211d429784f900aa014432086550ca2226c45f854f175214443e888bb0e521a2c3e2883516fa2e543e6c2cd0d5d1c964da88ab0a5e13e4038806f04b6154c51088970e4a223c0798089143e22aa3dcc4750bce176c45388b307662a9c5be47259442225c23a808f16fa1f143e687290e4a1f443bd8ba911360a5c3dc889296cb007c5514a2184b611d453e82a505460a7c44d888f1126228c05b84af0fa21f5c3ec87290e461c943b087c50fee1e1c510867d0ca222fc185823e94432884453801f1647170c5514a218b8601d403785e11166122c2d48395075e0fba50fca2116f926d605888ab08ea14bc27c807100de154c5918897136a22dc2578a1f0fa202240478729111e208c5b280fa936b22ac27c852f0aa62c8c44b80b108ea2ec4447808f13692ec6038806f006a214c5d880bf053202b407d4bb1816222ac23a807100de0144438889b019601dc07d825b047a1e1c5cbc7250fb212ba591c07100de01444388b97164622dc53e80c9054a03ea591c0b108ea01d4038806f00a221c425787d10e521f14411848b072a2c8c06480fb04b60a845d84b23872a2e9c1018009017e223c5da8b23114e08bc0c18893176f0a0c5d74b2380ea01bc02a887107ee0fbc2e183c51646199a5dac07500de096c1448bb18cce224c2e185d707ee229a5d3c07100de014443880c501960a2c07d4b978162022450f4a7d8caa29f250fc475136901f645584750a5e13e403a807100de01540288871007200d442984d90a5a153c3838551175a287c03e80b10102032c5d1800b071a0e1c1f788a7172e0a2c07d808913692e5e455847500e201bc5cb80fb04b60a5414c8893116e175c33384af17372a94411407d915618fc3268b9b04b601d4038806f10e2214c5d3888f01e6022403e8b9716fa002c55c82a10f8e0e341c388b711261c7c1f78825114e2ebe2eb8666974f22ac31f864d173619143618baf16fa023c44b8bb104b61914361863f0a5e0c1c37b8ba70fa21f64394872510461e1c5da89b711352ed612d8a7d051222dc4498bb38ba6199a5d7c8ab0c7e19345cd8645175e2ec6162889e975f1f1439487d10a5e1bdc5d34bab96b6226a5d3c6490c7e22ac23a807500de12bc25680b7075e226c12285c111660ecc45383ef0b220fd25cdc07300e201bc340838101f222dc451888f05022e545be8b35966a1f1a5cac089011e08b444b4a1f89b200e401a85510a5a014402a854f0e0e193432486450c7e22ac23a852f09f201cc03886bf172a2e6c4478ba3143e1a041bf8bab116e228c3e882810e521f14411848b0cce0e545aec5c30b31287e50f87d10e521f145ae8b25112d287e37d82cd08ea014c4388a1f112e088c25780b71136096414481930b62166a50fc08f16fa287c5d34bad80a200d404281129757094c44d8ba9816e12ba5d3c25b04252e961fa88a697470144438808101892e6e32488ab00e201bc0288871006e214c5cd8b9701e603ec04080cb00160a541c381870b3d2afe3ec8abf0ccd2e6e038806f00a221c45cd80f301f6020414580ca973711d4038806f01122e6a5cac63f115611d4297807100de2e544478ba301122e5c5cdcb7d044a1f1407c872901622e6a5d1c07100de014443880f301f6091c04080ca972f00d4429807d01592e5601b8035172e22dc3408b9506ae225c17d808f065a2df444d8ba18f8a2e7e05b8b9d8e522e6e3e884ae972f0b341838b9711460c8c178889b112e09bc5ccc0b7011e12bc5c28212972f0a043328823104a209c394871f0e421f443e3879f095e2df4067834e972b1a041ab805300a20b9c53e8336972707ac3164b91859a08425c7c4f90af52e362a1857a971711d42454b8980e601bc5c3c29715dd2e1655287729707181436a4b81890604425bfc2a30cfd2df623a848c85ff00cc1ff82ff0e612c9e039806f04b609bc5934b7b8d322de628886c496ef102427b4b758d2e1b025b9c20f166a1dd25b8c4f90d1a1ac25b7c2810ccd1e8e5ae88968e4f1c9c3d14b6d87662a225b5ca8b0d61) (ReplayFast.packedGroup 6 0x27ba5d6c563007200d439288b7096e14b434b807d0ca21bf418386f9098a223c455805300aa13e4451889f065a226c1338817112e080417386210b02275c5d682c8902f02dc0478b7d047626543e24725915e158c03e803500721c9429988bf180e14b434b88171136314632c8b5b96b61bf240bc8af0a6622fc50f8665104a20e440b8c5098ab223c2e88c538986229a628c8af0d2a11e431c4c4f8bbe166250fc25b16aa287c44b47418e82013a603c4f9096a148445d8ba58eb2229a3eac3b309611d662e887019602306237fc6ff0c761c02392c8af08f2019427c8ba5117e1a4c3928665104a209c41188391052210c3e388370fbe211c3e884d50daa1b6425684af08920524027873f10661d6439987d51156148445d86ab0d5e046c4f047d596fa046407f4725974a22fc2b188af09f2301c29088ab136a223c26188a704b61a4c23c807300e21f5441487e1108e135436c80fd060e0dfc451827504d2225c44d889f0d361c923eac7c90faa209c24584ad079619824dac28104de09ec451889b136a225a603c25b0ac600d401c84f9117614b425c8c07111e0a044514ba5915e11e42b1803500722e94627852d0972223c1408a219442228a627c56304b62d5444b807100de13e42908a1f1156226c5fe88a30502223c26188a70ba2198441288231072210c3e387d116fa12bc04480b101e12e9645784790ac601f4038806f09f21994412882b104620e440788430f8e20343e884ad095e02c462785210d2e22ac5be848b01120e545d284c301e2229c2e883b3079222cc2c086570df21bf430286330c5617d4361859906ae177c62888a2974b022445586971046210c3e884af095a0ebc41388290f3e197c03a806f111e13245d48ba5019e023c1f8889b1146225c32c81ff0dfa0c1c1a78353059a08c45ca81bd18a307ac4494c4f915e11e441188430fa2209441c87df106e00d401c84f9117614b434784b90d5e135444782cd01fa2ea4541889a989b0ecc625c4ad18931f5c623c80f0fee1692622c5c30cc12c9e1418b271125310e2e588b29587210c5614c418fde1e1c11d46bd8d7a0cb444d831d114613e445d870b116e30fe1348c3d965a199238fc71f106e3062611c4f918331a345954b378012043c5bb4b2387de229a35ec70b0d792bee32082c28d7b1af434f82c3116e13e410282011136225c13187070e1e22ec451868d166d28e61d185af8b3216bc1c946bd806e00d435e8a3904022bea51cc6bd006e00d451c8afb8e1e0c1251cc6bd11760b3427c82db1146158c38588b715f6196432b889b116609a451c897895f71a7c03e8039006a1c0c591852d15f600e401a852d174f21c442989a8964722ec45b84f90a1a22bc34786af106e1c7c4128ba695f7193c4bd805500a62f043104acd816e035203ec5531646226c57d8acd116e01f425b8a7c95f72c8c44d8afb1832308c01b8035060a227c61dc205065a30e634f82c29647154c5914c319826309a617c07100de0a9425f8c089647306456688b70ca201f459184b70cf92c8e27c852f00fa308c45d8acd116e30643288afb114630bc44b8c31059a227c34f8201164622bc26f82c8964711e45914c3788f22ea2618c651185e225c2e185e9112609940f58c31106e1c7c3ce8809069a0c1c44f8b69186b1814619c5f70c5930c63578637164530be2e182d104ba17a444981eb04221dd438f876303392cfe31b84ae95632ac441a47218e421ddc1084b23896e19f43408ab90bce17a412d888f114e224c5d4801f0fb61dac5914afb98322bec60c8acd116e2cf444d870d00e601c41bf837d04b60aac44780b7167e20d4394c7290efe08f259fc2cd184622ec27c8c26967b1c34039807106460a4c1bf4acd983201cc038805110e22b344518b3f18622cf444d8323050e2a341bf80c50dc201fc6194b3d984622ec56688a31862223c59e88230e521f444138721107614bc27c8c2f175130ce1918989113d2cf6039806f0cca198413782830b862cf25ddcbbb112530c659f8acd114601f4038806f014a0a742a880fa967f225c56688a3183213e461188bb167e209438f8837113e0c7403e807300e214342a988af06fa1a3c3e64c2f8c6e2caa59fcacd114601cc0378b3e97772bc44594acd985e20dc38f882517762b3444b4bbb985e20dc38f882500fa15445d3c66504d20a045dd889b111e02fc0528ba6985f308c45d84f91656308c616c68d117530ae3468af895072a0c44f4c298d1a1aaa613c68d0d5d28e6412868d1471309610282ca9847148403e4c218b52307e60d87f2983b1f4c60dc71f102e18e260cc07d00aa0144286854e982f183436a4c1593d220d2609c83f0efa0842608c62b181f2104606c843100d302e5f188349813029407d4c078d1601cc038837f07020c1c16686d9180b2acc3574c0395661b52600cbe50cc52ffe41f876b03492ff603980710e122bf25fdc6070b492fe6183823897eb0c1c5fa862c97ef0c1c5fac6050df52fce04f823097e30ad41174bef84020b0a5f6c9910cc12fae08982ca8e471fdc391878504712fa644f889b040a0b125f3c66117cb208c5f1c72910822f863488b1497bf27a43e24bdd8b86169a517c6390b4e28bc40b4bdb86162abc5ecc23917af211c5eac8290f052f4e2d38bd1908e2f3e41487f4979b2c343e24bbd966a))) (q (q (ReplayFast.packedGroup 6 0x98c3308825104620b441c88430fde1dd43bf87551a2e072c0c08211042a08f409180b7119a02540ba8749008e208420787358e6a00ca68ec94319be2d2268dc0b71199346660986ac9a2f007401388cd016e09bc06c4d0599d6242467f88f701621c5c6824d158bee344e5f08ab30d5934464d283bb0b6d343e1668d0d907220dc3564cf180ee33c2685cb3f0cc12a7e2378576862b183c0278a9f0629342621586029a0f0b3466c4d059286098c681c6630e52208a67fc183152d1fde40787f7169933ee1d78cfa99d733ac32d86551286259c67f4d01804e05ec26180f899ff33ac32d89410caa250c32c8cfd128d283e507866099fb18345f64cfb88c60fba675c28f19d6250c67b8ceb19f31c5c4a14cf78bd219fa67ac84719a718346694c0d8b4e1fc660687f099e71834637cc6f169933c616d82df015933be309894099d70a3c1028251031a259c67589470d3e0a3c1028251031a25040c48a51016219844158823101e210c3fb87d119de055c1654cef910222ac0318cef16972d2c3814cef8a5e152c2578ced88f224fa675c28f040a09440c689410c260a3c1028251031a25044b38bec967f208c42187d1104e20a44238b3f0da933a608182c499cf18b4672c6ad19c728ec4044ce1874e166266fc25b04c623dc16d837699bb19a466dc82b180f203c3038c0699b31a343564caf83da013c657876c99af30542d34cd5831a0942669c8290fea169a668c47b0a2e1b14579833b89da075c09689cd008d0ce62c083bd0b79095e19d805d0671093e12b8641049d2a1632d8a84999f0c3c666c53d0db1332e19589d49993266c3324cc78a5614a40234cc58a4a149c023443f887e12b2661c043008a0bea660c161067932fe2fb862a997b08bc1158137015532ee19080c104a532e634e86a1124532de4a7869f1235276e4ed8cb580261672391c7230b4929fe00c8a7e9967003c009849e99630cd437e439189e213cc1c88408910b2214433800a995f20c439e4cad870a10225e1c639178612b23a5c00f0026128205dc04f01761d0c402874a99571f4442188230cc132a6418873d009d2ff6384825b143e2ff444d4ca7865a096235ecca50d79328e382865118d51f1e34586aa8d7b1af445986070f8d2f060f586348f8f22ec27c8a8b0d7a22cc65188a707661f1c5e08c750b49328e4d487c698eb22cc2e185c718ea229a591c07500de0ebc1d98b2298c7089c2ce4bc191761f1c35e88b309f212ec4538ab18766262a545c71f0fe5262e2e38ab1183121c62e38a868f8f22ec35e88b300fa01d403884f91156262c2be84c50982223c45383b30b8e2fec23a805310e21fcc3fb8839101e1f1c3eb848d0962023c05880b7112e226c32a89ed051a19fc2f4819293171af403a806f10e201542b1870b1316229c2f383f707ea0e7c1e2498b8d7a22cc45f860d09f20ecc2e3898b108620d460c49a98976318a420c6ab1516122a3e4c8290f911af62ed86bd0ca619f43298ca5117617dc34686b710a621c427c86ab0e161c5c41a88bf1146210c30488410dae0c2c44d889f0d4208142c089a88d7b00e402a807d0d6e1af4324864317822cdc44f46bd8bb6329465186bd194d328e6528653006e00e433f8603194e1adc34e8653006e214c4388039195213042cc859b075a328c1c18187035216f2653c039006e3294301865300a601543118ca70b6d32a62498598994f21c402a84c107820e0c2cc4ca58a221ada651c21d135326a43274bc5871610223a8c8290ea11e263c487a5109a32323dacbc50f693286350889e993f29a411d4c9d8dae326e38f8844992b2be412e8c94993320a43d84c97840a0c5c1614c959076324e5ea823a99231e943c44c8f860e0df2646c60919171a4436b4c8985c20b0a643c1830381321604181109907214c438800a9407214c4388a029903014401a8205040e044263fc1ff0c9d31f6596897898f70a9c1bb4c579072315a63cc0b104792dde004807f16ed31de4e087d698eb01d4037887100aa0fd41fb839d07892c2e50a86d495872b0c5854c7395921b525eec8b30c1a2f72637cbd10da9302e5338668976328f433141a1803e068235bc07d00ea1adc0388bb10afa302c45f86bd8d7a227a605c8af0a66302c5d88c231175318e2f389fe98af20dc3554be9860e0c2c5f44bb198de318c45b88af18ae22fc38a88a300e601bc5d889dd88f22772638cabf09592776411884313b931be35b807d18db01d4038857c93ff01d403789fe98d71a5c37c4c69909218cc633c80f10193196388867c98c71adc03e807500e23186388857c98bf171c54d4c5d81f6223a62dc66118b32b042454c578d6e01c403a807d0e0e15f2620c2030c9d301e3fb85a6975b007c0d24b838b02060c2ef859c93df22cc40bc60d07661c9655686d48d6f1c9445b8039006a12dc29684c1114e131444788ab115e11e42b184f9102e22fc34985331706225c4f788a30d6e226c5d1c0b704ce2ea418587b998821f6235bc9ef111e014c02884f90caa0a340ff867f0f7202245ca822f0d6e0b9c2c5864f067a2e8c5234b83811e2df43dc87c510861f444208ba9095a226c1d783b30caa22cc2c08b830b6d205e39288b7098a223c01c8035096e14b4455856300fa13e432886970dfa0c1c5d68b3d113627bc44b8261102d27be0398071053e) (ReplayFast.packedGroup 6 0x194c67b47758b8e025239fc6c70e3602542e1873f0d12190c31d86a10d3e24fc4a387751286259c2db83af08f214cc39247758c76290239fc6c70e3633ac48488a910c633a416682db05c223dc4a28d1906ca33e468889470d16290c4a1826319e2233405b8665104a209c59f8839105214ec41b8775108e1cfc3564a438ca6290a68ccce905c2251416d88f719d6242416e88ab10c60b7c02382cd0d8e02542e18cf91a22251c34586851286098c2c083a70b3217d468c46858552194c3428d1e99f31b1c66f4ce98d8e02542e1888110c6354c66fc0950b86259c4a182a91a811b1e04a86c7126627862e88cf88d8f352c36381f5012a170c2c089e10c761a6c2dc81a715be166c657c3a70c05278636380951a96218c44085c313c234a24d2c599073e2694674800a8d8f025438b89430d8e32ba5c8c25b04c63552363cceb12121c5c4a186c717220b6c170836f11ee337c6b0477790521dda6b0c947128a1a2c16685f71a312e466a586c7128e02542e18ceb121216046b782a70536233447b8b911ac128460238603020628442cc4d6f9a9602542c085c3110222ac1bb8d610c7616e42db818b077a05cc0314d61812a352c43188810b86354e4f082c29aa314cc49f4d4b8e2e250c4b380949a6f20943ffc8390ffd1b1e38b894319d624243638d2d859a0b6c1b788f719be33223bfc2cd1ab11c6e04a86050e361dfc3028d0d1a951dfe3bf89429a23195c5b44d0d8ca22da2657c5d112652e4631d86a10b6e24fc1d785331aa5278632586411a211dfe6a58b690cae259a38dc6050efe0db438d480d877a0eec6b0477f812a189c302877f059a0b841b78945101a352a4d8c3a70b41203604a85c319d6242444088ab0d3e1c344a1896719be195c38185810b72062c4d8893f0cca1a3c3e8cd0d10491dfe302871b9a961b1e04a85c3110222ac431869f0e1a250c4b385d10cae24cc38185810b7216dc0c583bd0776018c4d2815b058902566a88943012a24cc3e882a7119a0a6c47b8ceb12122c744138829108e20ac407880d04b61b1c6b78343033622a43bf871b128a1a6c17088a917c2322c0a689e10bea1b0a4f0c62d0c561194657471b963a209c41488471056203c406882510721dd441b868b0e351f466a889430d8e35bc6758909012a24cc45488ab10c633fc47b82630cc6209441588271072203c41488370eea2034423877f0fa207a40fa86330c5a11942fa873f1a5a251239fc2630d161b5c187804f0e7e20cc3998d7113c11f4667589091aa2250c67f88f704c6198c41288390eea35bc69b477f8c121b1e6a88943128e35cc6b78ceb121235444a18cff11ee098c33188251056208c41c880f10861dd4406877f0fa234dc0f481f303ea1a7c1a188ab10c62e4431685f50bee25141708cc50d8d34d62a386fe9723181469a8b690cae25024c0c8390eea2e4239ec2d50d5d1cc64c089e08e371b5c187871b1aea27843988733106220cc39e876f009e07b423286329aeb022c16a82129adf35444a18d6f1ae70a9c4668ceb12120a6c47b8b1d1046210c3bf825b16ad35be67589091aa2250c1a1819b11521c3c4a38661104a20ac4138839101e20a441b8775101a211c6b78715128a1a2c66786d50a76013c39f873d106620c4399876d1ab6278467f88f704c635c616a8d6d0d5d35be3878d4a9adb04941094d6180c626946b04d6b99a6202a6b4c827105220ec6ac4d619ac20b1238dc6ad0c56356c16a84670e351ce601987eb0e71359e2998d6588f212b26b1c64d05893586084800a9abf17d42cf4d5d8d1a35662fb86ac9aab33fc47b4d51915235544a3886311560aa438b8d51128a1a2c6ab8653128218346758909012a24cc1d98d591052211c36a853b199e013c39e88310eda202c1a1819b0bee356e0f6862c9ab31fd42d24d5785521c5c67b4d558e2e0aa43288cf69aa702dc130823d178e12ca3d8c8290f620f6a6a8c69b05c21b0c362837906f6074421b8135008d353e1668ce699cb33943154c9b99362f826a6c839106e34143564d4b8c12251a04acceb1212025412d82a9054e250c68188cc9a9314ec02787430e7a2014418875f0e56009406b80d9011605b2691c1af1a45351e34586ac9a0702dc6814d458c82350e31d82c29a7f250430989468e3700cc38d876e8f5320843d44d239a4616f269ec0330e6620cc3b781ec812b33ac4848d3d119a02dc67f88f704c202542f58d3f1a8313043434d3f9a06250a69ec863012a33c269dc2cd1a7302241094d3797220de2680ccc50d8933c60138cf11a0134d63668881115222ac30286ff0a5e26c449f8479095e02e418a82389a670b843614d318bda34be26386869a5b0b84662869b0d8d347e6758909119a0de416d88f704c20b3405b8d1e99e3130c0bd80fb19e20dea342c5ed098e1a12695c079025602b2694c36d0585349601380f0812b33ac48487171286198441288390eea025431d864119fe23dc13182111a0b0b34161409599d6242468280950e2e250c330882310861dfc41288390eea33fc47b826306ea3494693cb571199349647b8027137a03c2691c64b05853476607862c812b33ac4848cff11ee0254166836f1a3a17ac34184c7119a02dc1308d1e9a431e0411e4d1f8422345e519823c812b33ac4848cff11ee17ac45488ab10c60ddc0b287171286)) (q (ReplayFast.packedGroup 6 0x35e614c867e9aef306c4224a5d94ba25fa6b9c479095d35c66b8827f04ea23626b8c8df04f223ca6b7cd6f04da09e44774d6f91b2098c46d4d618d26246a6adc45108b60fd26aac0a705de08b26a9cd5311b60a0c4624d5384de09b44604d4b82b6044a6a4c283175935061d5859e9a67057c0644d3188b60f12696c9551a57181c2f94d2982b6044265ac915155e240a59bc01119692ba6008800f045d296e345892294a7057c0624a1982be032a445c5850b6d00b6037802c9113222446d82671181222613e82651189221e43488b7008d220e46780b71215220624f8139093121fe101847f0c9d21f605280f490f7082c00b8019049d21e6008800f046521de00d80190b8112a6254823c90eb12ec439c5e10d0521be25d886b8bce1a0a432ca690699214e38a8ae8909f171450c48438d422cda005c863001520c642f88309053216c414482190d6208240fc869103d2076436881c9037218440d481990b22062402c85510091fbe42b87ee8fd721743f547e390ca1f8a41cc69b14a520ce18b8a5a80c7214c031479990a21e6200ac00d002900b6006802c80530034014402b801a00aa011c067004500860338020804b019c0124063909e018a003c00700c50016002806280172204005483190fa002a414c87900152086444800a903f221c005481d9116002a40dc87f0015206643b800a900b21cc00547ef90ea002a3f5c87b00151f8e441800a8f3321bc005405980b2002a02bc0570015006e00d800a803300640054015802a002a02dc05b0015005e00b800a80671e64019404f8fd6013a39dc8050e751cde40287368e9320843a4472f90421cba3efc8330fc51e4e41887928e8b20a43a247dd90721f7a3d2c8430fb91d5e3d287568fb31fbc3ec4639903e18e23dec81d0c711d1640c86388e87206c31c44238f7a108a027c745009d1cee3a1804e80671cec01947378e6e00ca4efc01313bd0c5630683149473161451c45af8b0a16ba5bbc48316ed2cde2418b3695cf006c5734d238c0e2a7268fc69b0d8934661568d309997006c6654b798cb62de266ac65b19a932ee1488cba94a708045294bbf8cb62efa5aac25b16a9296e34d8a5a93b3006c4ec416d80d205b20b5c06902d507b603581ec88d301b423449cb8c8e272a680c68b130933fe34586d693c31c4c4f04cf9853e2a5a678c29b19fd2b960098ae49713178c5c443c580360f121e0c01b07810f0e00d83c2805b0054016447180ea11c2054c00f015102ae00780aa815b003c05641f780e607da0fdc07303f507f603981fc82fb01c40be4029802a00a2015c0150055275600d89d4818b005c06240c9802e0322063c017018d065e00c8196832300640c840cb802e032a1d6c013075902be00780ae83f301cc0fc4195803206520ccc0190331064e00c8192830f00440c34ceb801e34aa656c427195932de65c8cb699bf17a43414b79840a3352508c02701f1209e332880d904e20a42d9c6090b65025604a880c901f2f943324783908e2f8204ac80f0c76025418e89470e2e1e0c3458693128a24fc3fac2e116f11e0e38b880f0ca6250404a831d128e1834154831712120c1c36b884710521e0c3fa8a1111ee08e413088cd1a6224cc5c8c5c716d928461548cfe901f025418b8909063a251c183880f04b60a9c4668609142220a44238b90995f18245c8480f901e250c04a831712120c744a383070c1233fc47b826317b22e461838c8a901b250c40680949483182436b4a118f0626da407c80f06c9278634d8d32934b2854332480f812a1c5c4a1880d863a251c18b8909060e2e44401c60904721f465eb8c8a8eeb2ea4466473f8c1218aa399c0330e6620cc3b78d5a8dbf198c342c685104d1b1e01383f48d0b20a42d9c847191506ee13089b6835f017c3114095835e24cc3ba8941012a06ec3298a40837706bc4998095148206ec1b2c2a919ed06ee0d7893313c202520d7c6c7012a170c455886319be06bc16f82dd008e1a141b285b308de0e9c1f881bb15bd0d960d7868506ca1b7c67b873e8eab203c40146858dbe337c342873f835e0b6c47b8ceb1212250c13189a48e371a3419cc5f703731f4433241af8dbe337c36380950b86220445588630eaa1c6c0f981f5035e06e440683390c76340439f43398672188a406c1f30d3e195c4068d228e3722ac44086c719be1b7c1be8a11148633ac38d875504b63462508c61b14211d564558cdf0dbe290c4a186c70e3633ac484888110c60de41bd81f3172233fc47b8a11128e33c43aa4a118d3e186432b806302aa1bf236fc6df06da1c5c67589091a5a250a36fc7171286337c363871b012a170c6758909110222ac4318581172233e4323863b0dbe1a6c68c8caf03e607d4311846d077a0ce40d882c107e20e9c5084d19928e0a6c47b82a70eab23343aa890899f3337c38b80950b86220445588630e1e1c5468c8caf03e607d457d8cf90e7d34664a38ceb1212250c5c8871b054e0a6c466875511ed32be38789470e2e250c675890917221c6c67f837711ee05ec466875592860f1c1a1819b115202dc332882d167e1fbc29e87551a911cfe2c0873f195e2b7a67cc581034e20342de4ce9804e03ea66fcd4b19bd269616682db199223da39fc5990b3626941d38181008d1b1e04a86c70e7e24cc3ba8941148629062e88942906f) (ReplayFast.packedGroup 6 0x2162749cb0d10693a46100885c9d1f081442e4e8d88ae13d2745c159066d3a2600082f105c2082a72ac17d0ab2054c37e4dcd814a08b26e2c4b11a2f31dc2d447af8f5e0f6a1a4c0b70766173c00f8b590fae1f6c3b387571922068c06c8349047d2dc61c6844f0789279e17b82f9008d1ed636186c105ee0be44f346738ca62554338866d0ce618ec31e88bf10da345c3da8b7111ae0ab44768e89128e11d46e6893d074e2af44c985c91caa1fcc60d8695129e37141758922957b1b0c360859b02762af26e6c947072a0ecc2e785a908ea1fcc3fc8a1d13f61f645c583d3095a13e42318dcc9d13255447688bf19a2253c23c83a9127a1a54743c3b30b9e30825b8c7b51a2e194c4aa8655122619b4339863b0c82096c5b84e7b8f8a1f3c4ca875704760d1c06a4d3b85d20bac69d4639992218e269dccc7008e10d43604b71816e0e5445f8b71128e0ea449e83b31a7611e4668894e9a7722fc43684b10fa629d460d8695129e371469d8dfc96e302dc45f886d08ea023c741848f059a1f1436186c5124626544c9812f04760c1c16247b59a2e0e5432a89130ca6255433886730c7e18f412d895b16e217d42cd8e7b11ae02dc74387b5127a0ea411e89470f0211d40478a1d091d3a1e46b83951226083412d88bf10da24c415782d103023a0c10889470ee60ea41d583a3154a24f4023881d07662d6404e8479093a14644a74e7b8c7a19c45b885f50b36256c32a8913041a18ec320825b055624c416882110ee6265411c830712460b2c16181d31cf52dc6329895516e21fcc74382ad11da172472a4e8796e21e0432a891304b62d5c46b4b7192b6345c1ca86730c7e096c50e8e8711ae2dc449887b5127a0ea4524894696e30b445b88e83128d3a1e53a895b04b60aac4988e8585a208426e6c52f0ae92dc61688a3b14ea2dc46e647b58ca625541d98d17072a1954489825b05560aa446b88ed016e173c00f823d0f6a0f62741c475011e2a542474e8187060f1273fc4790e89345e10686710c7a345c1568d989cf704b41824e778fe6169a68bc63f0ce6235c73b8655122602dc12d8d171cf539f631d8641059539ee12d82149cf337841654e778112023c24f89469ceb18ac739ca0d0cc539c60c1859a9cdf07ac2e986329cdb0b4c0b483549cd708ec1848ca89cd31ab435582d30832383a714c5210d821b140eb8e29008e10c42ba857f06ce399e0aa817c9c5304cc09b8e289ccb0a341284e63933e39723f8c7f10c59398614e8a969cbf18643814e5d888e396e0a6897e9cb3063414b81c69497127424f813b1495395e2f5802707e539564ce89549ca7164c2ca84389ca3001c00b4e4f82f603ea726c5371525392e00780130945392625b8d849c8f01b403383dd1149391629b86d49c87148429285110d6e218c51489269c832c3471fc773042938f623b84d49c7705ec1bd4e398a4214344a64e37811e2c744e2c9c504251c9630883b10e4938d638b8d7a9c671d5c3ed4e318e2e3612717ca05034538b602f80c49c572f342474af584e62bd2714c7110a42128c24e857f0af218fc228842d0cfa0f8c2384e2788ea238a712c47b0a1a12724fec65313f9388e1c584550781388629386c49c3f2f3c54d4adb8e2e130463685e70cfa18f431d8b3710a6149c56d4e1d896e1a0270dc06d00d618ca4c9c5ff132538660bd829106f538560a0816c98db38546364e17801e004c431852109453856038807500fa15fa709c3ab08e1384634c82f29c1f11a401987c29c1b111c1ed4e0b84f209c44964e09896a143423d8dd098d331a436b4e078bb6166a702cde1094137662ee8dd89c071cbc39a4e01872a11dc2454dff8b0217ba6fec47b0a2e12726f1cde302d537ee263886a931b11d44c64df994761e026fbc59b0b3e179c1d64df58752127a6f9c6530caa24326f8c479183537be23a84ac90e7131c43948758ca621d26f6c3af072537ae25d8dd09bcb37942764de98906081c3274de788ce17e43154de582b613d26f1c73b0ebd378609580790151377e210899e9bbb0e5c1ee4ddb912e001400388189bb316045474dd795661b626eac149028603623f2c5090e6e1f926c2c2931b09374e1d485a09ba30ea424c4dcf874612626e6cd390939295e29d8a56889311242564aad8a762ab45494d298d32145c36086c508f634a419d4dcb8c1a23ea6e4c08d01b5371e16686c49b8b1a6436286c30c02269a6e1c5810b3535e632a8d789b83131c6dd4dbf80ce01ac0d24dbd8c1a24aa6ddc5e70cf936e634c851d15b536de2638d7c9b6b11d42574db388ea1d126d8c091042536be0038005003136b600f83dc9a530bd451489cd086a13d469484a086771a6436286c1067613c2668c6990a2e1b1436081d708f61d2c66885ff008e04b409b84f5094236ae22b8cac9a5301e46944da983a6061a6d3c1e90c65369606b87570ff5368e2ed8ade9b43176c4954d9f916226826cecb0b0cc5366e13c86649b3316742cc81d5030d365e0f5834c9b2b11d46bb49ab9356208a6c9c9f70da93646393884c940319545004d8f8c26363660d88450da9362e22e83c09b1316042ed86530b6d361e23e83a30725361632a86809b07192c1294d7f8caa35fa6bec6531af9360632a84bf1aff0a643404d7b897e35ea6bec5e10cf922be4578007000a1f8a6bdc2ab0d01)))) (q (q (ReplayFast.packedGroup 6 0x5560aa88591913090c007801104620b6c42e41c58e6e1e4416b41558006000442d81c519663b840aa881f19123b5e2e18013002217145704b378c7a2cda74bc003007e1022644c1550006000440f82630cce20946448c1a82ab0c9c00180010ca21c3437e852f02be055476b880517521f6c64880b70006000474b881904c208f276bc00f001a0aac0784e978486003c0088ee49967000c0008edb038a0c9c659885b1d2e3ae638786fc9d4701747514e9788e618dc009800f00060004008863d0ca2207c775847508f2002c3f184a10a2e13e44108665104a28ec74b4cb3800600042a68ed6838b181475c83250c36077c0f18ee1038a000c000888510b632cc40f8eeb1ddf171457b4cb388e6004c00780030002194438686fd08ea002c65985510941071664480030002221400680111de23bbc2c381c50fde3bce2e48eca9ddf32240018001110a004c0088eef0b413bc60018001110a322400980110b3a3bbe2e18eca9913090c00180010d1a208464487ea9dd30b340dc4ee384da3b664c88bb29d7300f4009803f0022018c22f84590c323b6475c86430d2e3b5275cc00300022214121803d007e3b8c75c8603191221724e1cee91385322618e8c889ddb0bc41184eeb8486096c1318ee69dd3090c12d825f1dcf2ba442c4eb98026000c00080110b423b9c4108eb90d853b9e2e1868d1d953b9614f822e9dc7000c00087090e1a208440f868d0b8a3b2a76cc70f1db13b7666b8c189db33b74121803d0076004c01f800100223b64088831d0dfa0b0c31e82e11da93b6676e8ed89dc31a7c42e4edf85b60b0a76ec00300023b6e34e8ed69db311cc001800109ee3b5e23c87e29d97181c5174ec983be07da74dc27b1c6d090e000800304863a6a761c003000213e428887e308ee123275ec6110a761b6a756c00f001a05ec26180f29d130d4c08f834c960f1c1c6354417882e10645c548798d720d3c090811d16f91ae6093812316f9090e43c8ebd1046265411c8ead1dae191c3208307048621b438386fc84870c1c001800110f20c2c41887eb040220641218ec90015090e304864b002600442cf80030002090c40f88791d7a3a2427c8ed7046a20ac6338ecb0bea1ae431681e91dba14440bd87e3100a11dc5834e899dae08d474486470e2a1b12756c8791d7a208c509852f1d5a2f844364ead9d8621e611a8ed700060004121881f04b63ab4131883110b23a2443c4ec39db23af476188229db33b6475e882b1382191c3208edb0df53b7676b8e8906f93b6e22f860500060004765854900c6186c2d388849db31c1c76bc64b007a004c01f80111dab180c2cf47258a761c92769c85108ea02dc5d4823b1cc612c2768c6470c820c743878ecf8a861bf2766c189063e093a764c0030002090c40f864d0026003c250850d09f214843f188211d921994347897c9d97192c59bc5c3166d3b2632580130022357a763c9970cc93ab600180010486207c13a82691d593b1623c868f18353b0e183899504713b0618582389d7f1a546f84ebd800600041218665103d3aee29987e29d730b8442e4eb78d162be275ac17b06fd3ace11c885a9d4f05840ad82c694ef1c5c53b419d8ece067274ac03d001a0044748c1c70396076c0fc4e3383d61fc42d349cb855a1a0235fc1eb0339090e00080031d2220644e588630486201404784750d7e192c00980110b3a179c2ed85e910c222143f7801f07661fac102885b016e2d6471980d69d1f15ec33a857684870004320800f001a00fc2628e8f05323a54121816501e62864065857d00be370423842439d1e00040018e911032090c41082ab10be0b4415687ef0d7e07ac1aa87210f3d3a56747864b0cee2cda747c4c50002003c00680fb01ee05c474780ca9397193425b8cb290af1f645ac46bf9d2a096c320800f001a1afc42a84c501f61a0c0bd885f04e217a442b46bf8002000c1308e9a8487191c320864d0006000438886bf0e961b1443182cd048619fc34084c50982201443089cb105207fc40c8ea704ee33dc42b4ea7811e170c001800104261de44e085db150e22124e5c6470d8a3a5411a8e8910be099c166864d0e96218c0018001041a2e64105852f13963a9c3f18eb18a6621b2121c7110d7e19343a5800300023ac412187e2973311d45cc4eb19d62191c38886bf0d8a000410d8eb304160af43268003007e13d42a084089d63000432387110d7e1b1410d8eb30416000c75889cb0fc53ace10d803d0076081414982fa9d63096c00080030c8e1c4435f86c50436206416682110ee6284c42d8e890416217c753886d159714cc5654eaf8a662e8a35fc7110006000429085110fc6090c35f4bcd8d262f6a121c25b10c611d432386410c96004c0018001002216742f385db0b86218444283b30c0e312c297853310da1bf418382430e46216a35fc52110c611d400080030a221f8c27c87110c82192c01f80110d0213144028df70d7e21e440c8695179a2c92314c62903493ab641481ff10b13aae648823c9d53176c33f4ea78c8e190438286fd1d42217c65181e5060e18143258013000600040088201040a0cc440c885b00c6097430c88850b3a179c2e1886107661c8a752c1e5066e3a8e02f86209d430c7442e4e9f8e1a20c274ec31d0e1a1bf274dce8f10513a662f686829d2f357c3554e959d22) (q (ReplayFast.packedGroup 6 0xf401d80030002150c52f83070dfa1fac38383050585297e3a5885502aa217c42d825d041a00f401d800f001a000c0008c790e0e19944108305104620bc16889950e4e0d3c52f816501e531e642d874b10aa055442f825d001e003400180010cca208c41789950e4e08ec05880f302ca0d3c16682d116f620825f5c0030002207c42d874b10aa055442f825d001e00343328823105e26543938e8517d631e40794beb800600043f5869b0e9621540b8816510b6055442f825d048600ec0008eb1059a0d3c183830b10da2fac38385110a8613b42ba86ff08a63a5a758c74b10aa05c442d815510be097411c815510be216c121803b00020c1c18582c510da044c3838b7a9d0b055442f885b04ba19944128a7500060004742882094bf216c0aa885f04ba090c00180010162032c0ab823b02ba0c2c3f58a5f10d9392e16187ea992b1d2c42a80030002121c25c8f011042392c28687e30d1e11e40aa885f05a2291642d825d148a08424cdc00f001a000407b80fb02a2032a3bdc5e30d051d2e42d80010006055442f825d0ef6207c64a80010006055442f885b04ba1dec40f874b09f2266c3f5869b059a1b143838a2790da3b5c18589968e970004001815510be216c12e877b103e1d2c431808f144e27d273dc30b109d1d2e00180010ef6207c42d815510be09743a587e31e12325641082d11337266c58e474b82aa217c42d8c95061621b400080030fd60c1c3bd881f019a083473d874b10421a3c57c8a3d179539ee34f84cb0002090c01d8e409c2f1a543de4c9590b6055442f825d192a02dc23c8ef6992b14bc758885b00060004066820d02aa217c3a588210d1e02dc64a474b890e00f401d85211c2e1c1c34b874b0d8a18fc76d82fb1caa1bf42bd832f0662114c0314e7784ba3a12720cd4b05951dee42d815510be09740018001016e39043888eeb011e39dc5cc8a9504260f3429784f90ef6206c53784c101aa05942bc4e779c823bac047885b016e055442f825d16a239ec7614e4190b602dc0aa885f04ba000c000882105a2390425b84c110c621841e6c08f08ea3a0c10987730ef62a9453783cc9c83055442f800100062084168803d00760834182885b016e09741218013001e390427c8a950016127c712863f0c8a1f8c3478c95060e0c2c3f5886d058a1c2c6a586fc952b023c54a8b249c83055442f82d110b602dc12e8013001e128c431808f1732084c29787730ef62654537823b01aa0c2c0b2886d0e1615e260ec6810cfa17a41574b518006000416682d110421fac3888d1e82ab216c001800100220554436885d16a221a467c8819183a208417087131dc23bac5bd8ed30fc620143498477011e39025d0c477164a14cc5d04c1d8002000c5a8886910b605544368e7700161a2c009800f0006000425b8efb093e389440284730fc614cc60e8ba89cef0004001801110ba2d444348cf910320554436868b10b63c0c4028261011e1c5c78788611cee17a43f78f13803e02dc5afc0d716be08f273bc7171e1e121c00980030002004456f89db110a18f41b284750fde184c60d8ae31ced3c3e00980110bce13042ce863d0cf93c0e5a888691da7131477d4d7596621ab25a8c85d0486003c0088b5110b20b6c1184cb3832217025a8c85b02aa21b442e8003000235d43f78f0316a2208230ac61519512d46345826310a2004c001800100222b8433188251056208c51d8c67142626547278b5110ce2b7c2c085dd0b3e21842fa86ab0d5a13e416a8ed30c2225fc4cf85010a0a1f8c659800a96a3098c5a88ae1802600445704f03800600043f7801300223c0c570c5c30b9a2b82781c2630cc6208c50982e10d36090c3048ebb9636322a756cb0f1765393e187823b02961b626bacf0f09f205544368f0310b6098c00180011aea19944118aa51c9e12e4402874b08e611ec75d8ba89c9f216c0aa886d1e06098c33288250d16218c71bc475183535d6756886100060004727880504c6199441189951e26209453a8d75142620ac63384f910a2392c43185051c6e267c3548ed30c2225fa789c30f016608ea769c5d10d16214436a8cff0c560534232846713413ab627c8ed30bd6098c009800d07e60ebc7898ead1e2d393e1538e4e9e2f199478acb9b09613ab605880b71d5a2152789c013001e000c000847308ea126c0054ed384c6000c00084c3096a19944028863104614142838995154a3b4a787cf0310b6098c78788610ba23c4659686629e1f1a9401e8013007e00442f58f0d8c061682785cc1516993c0e00180011e062082784c013001e145c783c47b09413c1653a8b428f231cdc3c84f0390b6098c7818ed70cc53c0e42d82631046265442e82e10d36216c1218b1b04713c060008003001612e470b4eff8bbe2b7a77ecc1b0f0208e277dc2ab1c9d3bae0018001001612dc70b4ee58a0a1aaa519ca330425393e007800d1c9d3b86007800d04b60984131885510d23a862628e4e82ab3a840aa4357845e0d5c11841558e1e0004001885b02aa3b9477d881f1dd63b8437d8657166e221450c866710462a9429780030002150c3f1847917522c4c42a8ead10353bee3868d0d10b93be63d683b69def1ee45d44997932e198a772c1551dc9215e42b87869deb0d7c2bc4ef185562792772c70f1d421bfa76dc63f0c8a1be2659c47b0e95) (ReplayFast.packedGroup 6 0x1c4c128825319ee1a0433f85db032601740ed837f01c6031201ec001000600ec434800f10320034121803d002600fc00888210f3a21b434888510bee170c2f485db0fde2214306885d0fd620c418b8ed50c86169c1618d0f0fe51e765718003000200ec43488510bb622142e1879d0fde20842fb800f1032003432a82430026004442d859f0c86181c346885d10620a4c38682510df6078c0c9485d83d60b44673400f801a090c0078011051a08ba42dc03d007e180a428c03d002600fc0088f0c8f3b003432a829719ee17a43868e9482ab1ab408aca3b0f3900ee01d830715d2000c00081550fde270c570800d0cd220bc393811510da0c8c6cb885e822b000c00081550fde270c57086691046284c657803b822a004c008885b10ce16042cf85f515be177443080030002003432d81550fde2b84121803d007e00ec30285b11d92094412c86030162270c0068003000219a4415882d18ce29bc316862b03d6118c4188c8905221c5440c8805003e036406b8165011e0df47218a530af50456009801110b6219c2c0859f001a196c121864f1c32217201dc64510ba2144009801110b6219c2c0859f001a196c001800102aa1fbc4e18ae1048600ec3278d071a961c0c43686631056319c42e85f5007a00fc301860905c218b40f5885e807700f401d803f0002386408a86990c05386601e803f0d36180a6a5c0010006090c3228e4a95d3216c433801100262b7c2ee8861000600042c0859f02aa1fbc5708ae89a0f00ec00084e71a952eb6148817b06ed2ba60008003059a17d4006865b138600f401f86030cd220ac4118c670ece284c5748831175a1c545bd87e30d2a341c18383230dae21b2683c2cd001a000c0008e19034220125d6c00d0c0a182443683230d2e1c2437d4ae9801a000c00081eb0c5a1fac302860910da0cb43838d1095c70034196885c9387090c12d82791dcd0556001800102aa221442dced710b3336c33041558026004477f400d90b6000c00089c3103e2ba43328823132a08e4121800d059a0004001885b02aa217c3f5830b10da1a7c58d400d800600044e1881f001a21643f58d0710422ba438d49c39cee055442f80030002003442c8243001e004411782a30fde07ac152880513862ba442d80b704761e143b384c110c22b8c5d64eb3816e36d2758c1651689390642380b71925341e121800f00222cde17382309387055442f885b1c820c2c43680010006270c38388210bee000c0008e77103e2ba433288251476003442c8243001e004468382309387000c0008e411cee207c42d815510be1fac185886d0d3e2ba400688590486004c0078011138618fc59b8231093e0b9c431866710423a5e23a88251d0b1a3460d4e778002000c42d815510be1fac185886d0d3e194438589c29c833904574c00d10b2090c12d8ae89c83003442c815510be090c0078003000200447598bd519221e7c417866510d208bc11882a3059a365c3f74dd789fa1a3c3574c9588ee13f42464a45876618343914a19865e0b0a4cdc665133320ac4e085c51339215608682ca90a3090c165474b9aee2aba31cc4470b49121612e8c1280c7097477e400d8e96215442d800300022144262899b055a1fbc31c886d0ca21c2c4cc86971386018c3a5885510a2000c00084c50c7221b44cc870b0ca219f434b8c950486003c006854314321214079864f0aaa161c36049c3848600ec0018001060e1bf43f585431c81018e262870b0ca219f42e18697007e31ac37e860503ca270c43386191afa018c238817118c12666001800110421a340aa885f05a232544318475148918e60018001192a218c23a885b02aa217c12e830b1332208411c868b0c7131e6168825d0e42211a5a8c68b09fa14cc6eb8eb69333055442f885b0616000c0008c9510c611d412e89990fc61a4c77e499990a2055442f885b0616097411c851116a226643c04a2785a20d32428c85b0e9621540aa885f04ba000c000881f144e130c63c8667104626544288de384ba0c2452fc0b9047521460aa885f10b6097464a88630006000440f874b10aa289c2618a5f10da31e4333882514ea208c552882b0f66218423a820d10a2003c0068de30e5a25fc1d884ad096214c422080b10fc60f6c34e802103360ac407885710aca084416682d10d8a20826f1c15510be216c12e8c9510c6000c000881f0e96215451384c314be21b463c8667104a29d46d88de310c136c61678db09bc7199c4128a1d10a2000c0008b49059a0b44410899f0e0e1a5c73b4c798ba22182532c66514ca0d3a52fc74b10aa289c2618861192a218c0018001103e11d442d815510be0974428830b0cca2094411882f143a26545528727047621e405c8a5f1bba31e46f1834e98f3216c23a815510be09743328823154a37740008003104a29d44ca8a1d061620bc3938879047602e463c882110a20b343f5869b12fe267c73bc397171613e43624ddd8a760ec42564c7982aa217c73b885a94bf08340aa885b10be09741858c9510c6000c000881f0cca208c4ca823b0162003c3a58855001a289c2b880f10562066c05c882f0e4e284c41587b3104a287426188611dae3af452f4beb8d361b2252fc87910a225fc654872b0042267c20b8ddc944f32540018001103e216c0aa885f04ba2fac31f8645090a289c10681550486))) (q (q (ReplayFast.packedGroup 6 0x170c7a68f41195612ba7a6c50d0d6d3d2e029805100aa11d423c88ab115e3d2c2868f409e97170c5f34f4984f208527a3c65b0c9d2ee612d828317713d167a08be09e8708546ed4f4180ea01c479fc52f0aed3176038806f04b62c9c44780f901f601dc64149ff969e22cc03a807100de17744ff83f507ee22ac1d7839508ea3cf43e987d9143a20b424786650112096c5938c5c9e7b11d45a788b300ea01c403784ad096214bc058857709f2122c50e88250cca3cee12d80f9164e223a5a7cf3b169e198479dc5a300ea01bc02a85c30b963a044534f398d3200dc01c86c915e625741738de09e6f11fc79ac47d19053cce052849c9d030fd474083f69e630c5c797812b05813cbe143822c8da31b4429f4f2d969a248a3cec2550f3a094a795c00901553c96117822b026e3c92794c20104563c9e17182e5008d3c960eb80469e4708244144f218bc6286a78fc2a3054a00a20d7c1e5035e0d0278ec483090220a278dc4370276011a78cc2011b993c5e27684ef0d42053c09481109e1f0ba43614f0d88ee2b0a784c6c50d96191432384a10b2e08c2781c3110f262d1a780c3270df93bfe44d8005000e20a277ece751bce11944d04efb8b0620a277bca61002625fa746c47b1d1a2bca775c08114a53b864478007000a201276bc25d04713946326863f04a209540ae80c496e30fdc5b883f29c5304dc0544e119dce23d26e3c3e715c91ed63838886800300043da4d3b800234ea4f3c00113cd36be0008e50932700044c94abd80022af2525c001149534a60008e288677000419d4cc7800236ba662c0011a510166000805880af000402b40178002005a02dc00100b5006600080188037000400d4877800221da65ec001198d2e360008cc4966b00047084a29800232f2179c00105e5214e000885293a7000451449a78002269a4d6c0011359011e0008046910f01d40388b8c80fb121c01c8037006a221c10b805500a2014c457847900fa2d5403a806f0992223c04789d307e20e5459a848e93a7023c5aa86970b86199c4128a751b8e084a10bc05500a2014c457847900fa14bc5aa8697075e12b43e987d914ea20b433385d1114e12d426188ab111e1b1404782cd042d21ee09d812f058d0886000887b0442193402d8c83132617fc4e9881f1bd611c476b849d1dc204c42bb4ee78b8e181c6264ed793a612dc40f49d393a63b8425a8ed69dc3000402d82210bfe1024641899310f6191c3268057093a04ac09b84f50d8a1c1c2a74ed78002206c43d82211d2a1904326864b0032006c330882b13823b5c25085910b7a348c4424ed7800221ec11089d31906264c32381370aae1b124e9c00110f608842ff805b0812191c32684ed0fc611e434a89d29dab1a4c29986d493a73a54588487b800208846418601198d088629086470d821c4440f86470d921b0443d88311d2a19844128a75059a320c11089d29da7073c0fc4e958002190432580190036170c2e28e9493a7274c40c487b80020bc41ae836905c221ea761c12d0221088600086470c9a1b244f3822107561282758c5d303061fba74ac5bd1109396e34b8e5a9cef04c41be4e5b8d360d025a4c2631691321e14d8c869cb3110472d4e4b8a7a0c3436d4b758e0e2dd2359c2d10d6539262588447095d390e05a84af028a035270cc4af1d6203526d1cccf1951352e147831716f1345e1918d07851e093a644c4c11af93186560848e95d31c5c7244ae382ae0312570c53317c1270e388898f898219f2436c0b104b121a605a85351b69219e29d8a9290c711e429984ae90c302c4183825290bf12dc385868090b70c344d048518d2614cc36c42439a2e12b2071c7130cfd00fe26083f2807b178c72c403b86463352009c143028a1b62008c4590811003e0ee81f8801b1a344c2400385220312000c003000200ec43480e3110a00f4006865500260044303800f0b4217d4121867f0e26217c74a803f0fdd090e0088013001e16842fa8003000200ec43480e3110a181c006829705261fbc42f803f8b9207ac428862c801f00ec43480e3007e0c1c01e800300022214303800f1032003400980110b8617a43f7824304b60a641498677100a217c0f588510c5a17d42cf86431dd61b04361808f059a3b0c1a687270f9d090e01d886901c600fc2f4879d000200f40068655048609540ae87110d02131406248518002000c01d886901c600fc18388850c0e00344038a130fd60cb4645886c8f3b07840c940e3802600446d1403f81c6217c01e803b10d200340098003000200444428607007e16842ce85f50c861e7442882971d2921460018001110a181c00686550fde064c0f585c903c618b44058bcf169a263c436479d8002000c0078819001a1954121825104b2096c14c8297016220143f781eb0b9218b4405875118ca000c000879d003e130440d479d81ae023c775403f807a000c000888501c600ec434800d0caa090c01f85e90bce1fbc3ce819304a2096433d829910a2017c0af815108e23182428c00101891e7642f800110c2170c0068655048601743ce825104b20a64062479d80ba0004001800f103209c40f5800d0caa078c388879d0532201400f81a30ec227a45a6886d0d2e1bea3cec00d0caa090c12980b1001a000406283b31b02371423a886281c700f4006803b10d2195412180010526) (ReplayFast.packedGroup 6 0x22dc03a80710af614bc63688b30b8a181c62688a7096a130c455807d0f45086e5b0807500e232942bd852f18da12dc26084c51156229c447847517921a5c362821b1dce22ca5cfc7d7138221c210dc2cd0d2e194479f8b9f0bb6086c33f4b9f9156015402980511bb63cfc2ed867f04b62e7c2ce83951d052e7e2ed88ab00aa014c0288ddb011e11d42cb8be9041e2e243b98b9f11352fa679f8d988437088c10d859d13b60e1c3274bc998da12dc4558475098201d40388ca50af614bc02880550a9e2dec34c88bf114e3cfc02980550c4618245f48f531166362432985b9078219fc24083830c9e167410d81a917912fa62e185db1ebd2d865b08ca516e92d866528b610d321b025b0cca500ea01c42bd805100aa153a4aec071194a01d458c852f0aee1c5445188bf16c222ac25c888f13ea208c509869908f613b45798037006a015401c8cad08121a4430484a100121b5c0548f3912ba0c1c10086bb05852d8634c8071194a01d458c852f0aee1c5445188bf00a6015431186091ef6226c5b086bb17d227d462a866097d31a444118a130dae0c1c5f4889f19020b0a5b0cf7b11361a640388ca500ea15dc79f805300a2015401c86c9059a2d8441589c1113e081417388431bb63a6c44784c3114e348c459865b0c9e12046414b619e7e2d8433286611eea225a7bdc60904d20c2c7bcc6850cc93dd613f85c31ce2224a5eec5d317252d8679f82750cc625e45d985c311662a144494b19917e1c54451807300de3dd44478be1108e2f3c5338b1904b609a413f82751136224c44b818303962d845ee4b198952130c58c86689eef17443314f758e2a228c5f289f49ee726544db4f71845e01dc514438f871e0f127b5c7070d8906de12c81b704a53cfe2c08f3f116e22cc7b588589edf283c6914f6d8d221b527b5c58111663cfc2e288b69ed3043c1644f678b9a169a664c2d519913d96325863d051e094a7b1c4a9117d3d865d886aa9ebf31344594f5d80a6014402a84fd0a8622ba7adca3b1ea313f460c4f3f9e7e3d4426088a6908317dc4204f518b0222cc30385c7007201542c184091e7e1af4324864300a6014425b88ab08ea3d6c1d98c4b0aae1c2c2768f51117d3d6e35e807500e215ec2978f5788ea313279fc6490d7a3d5c455849907121274321807500e2014c0288055007216046f588b30812320c45385c70c0e01e427a88af08f23cfc6264115822a0d3a7abc583190600e402a840918da1af4324864300ea01c402980511eae22ec2fb85770e1614bc45f8be1108a28ec3e384fd115e227c7acc10f09e93d5e3888c6c8e3f1c7c4044f55954a2c4a7a9c5c718993d4629988ae9e871e044db4be391660ecc5e14bb988f235dc4284b9588f6193a553c07100de01447a746cf80e601bc0c68295039112a636785c3095202c45a788b30bbe224c5dc8669104620ac3d987671e8627fc453807100de0194029805100aa2f8c04480f3111e02d45ca8f3d154e376c045808f195222ac7a684a3168e0e542338dac9e8b193c23f8c82972b12a4058806f00e20224079888f0d9e170c5a788b30bbe224c5dc8669104a28ec50e8f4311361b34029805100aa197c2998f41115e13e47a68c6d0a2222ac45d8719164a1a2c3578897059a07fc1438b9497c71b3c2e184a901622d3c45985df11262ee43348823104a28747a28be2954f22cc44d865b01623d44447801f034a07ac4518aa714593d46038806f051603e25dcc07100de2ee27a1cb4f11661b3c2ef88930b8612a4058807100de02dc136888f0cd203e407988251046022453a89951e853d167a084f91e9a2df44554f4384da014c02880551d82228c14e8f429e7b2a945098ddd0c2218dc36a4f3b80ca268259fce3710491b3e5a788b30b022d3c45984a901621b3c332882314263d1459f88bb0d162d3c45984a901621b3c33288231426209451d8a1d00ca13e435586af1e761b6436a81490c223d342fe897f11561ae44cf4f3b967e22ec3458b4f116612a405886cf0cca208c4128a3b09f21aac2fa86b7154a12ac28688ab1e7a2e761ca8598967f2d3c45984a901621b3c33288231426014c028805517c214cc7a08511115d1b3e038806f1e7512a64ff88a7169e22cc039807100de01445ce8f510d9e12a4455847513fe229c032805300a201544128823167e287451d8a13154a14cc7a084b1115e13e4288848b11760e5c34586af19fe1ae473146cf895222ac5ce89ff114e2d3c459807100de014430286cf0cc219942eb825b164e224c4478581150a3d3e07d80f900ee032a367c4751166014c0288055104a208c50e8a3b154a12bc4318f410d9e22bc27c85110916160445d8c5d872a2b1435544a99e9a2e745a788b31e823d3c25784b3075e3d4c4118b3f132a181462e84a91136196c2c085b68b7f18f42df4c5d80e201bc028825b164e31744478009111603e432d80ca9ea727fc4538b4f116601cc038806f00a23d4633086650bae096c5938c5d112607244478009031a032c07c4f4f93fe229c3ec882d16512e765ce8f4f11563d3424c8f4108e612bc55587829e9f170c4ff88a700ca014c028805508ea19844128823143a28ec55284af10c6392429e8f41115e13e42888c5b11760e5c3458f4b8d5e1ae44d04b9d8b860e547a58f4f1156316c33084f910463d045ce4f4f9e96)) (q (ReplayFast.packedGroup 6 0x196419186fc81a3083c45f80d1111e086c31488b713ea28843324629841e22fc0688c6d08ea223c03e88bb00ea01c4029805100aa1af432884c10af6221c453852f1eba22bc34786290fa62c4c5d484af1166226c05886b710761f245928897051a3aa235bcb3d11462be444b889f065a291a314c68f08ea3cfc50e8a3b09161aac1ca85f50b32176c5f1421b81a201d4038821b0a5e15ec35e80d1041e22fc412821b0a5e01d4038857b0d6e1a74628889b08ea223c4118aa50996265445b826f0da2306a10dc823154a209410788bf01a211d4447807500e22ea444d8659043615ec35b869d16b5086e3ee8a3b041e22fc03e88bb00a6014402a85431eba22bc3478e3d1bae03f41668a82841f01f445d868b01a231b423a888f090e01d40388065041e22dc2648bb5104a208c50e8a3b14262a9452b8bfd0e8e225c31488a3161214bc2bd84f904361f1c35788b30bfa0b4c4cf89b296132ff41e380650daa12b43068ef90e811d1e447847500fa22ec10788b7176a208c5528bfd0d16295c4128a1d00ca2c942838505134118a6447847500fa22ec10788b7176a208c5528bfd0d16295c4128a3b143a034403a80710c5214bc2bd84f90f8e1abc2fe86b91e7518a65528a1300e601c436c8ba9060e226c143837e84373cfc27c87c7091617745aa420f80fa22ec34580d118da11d4447807500e21af4260857b114e14bc40b88b30ca6083c451821b053e3aa210dc47500e601c4029805100aa376c10d889b016e2ea413087db079a32441668c8f136d086e039807105262c22107c88f08ea1a2c453852f102e22cc02a805100a6083c6ed8273011e17dc10d420f8d9a227c02a80510a9e3cfc3508201174e275a068c475111e01f445d805300a2015406884fd115e1d1c59d88b70e161c5c45f88a3041e226c19f8b31112e18a4166889f17131a845f746298616099c05b8f3f171228ec35685f50c5239c444981eb193e0d32314c6290bce229a5c4c30b04ce3d0a598c267011e0b445198216841f2cec45b871711461c2c45f805100a6015403e88bb111e2eec1078ddb011e086c03e8c5484370b445988d00841f2cec45b87171146083c4598b89112607ac03e88bb111e2eec32a874700a2014c02a80d109fa22bc243828d043601f445d85db0d061304453801f0baa17dc5ff86ac985b211c3b281a4841f01f445d888f167622dc38588bf0e2e228c5dd86550e8e0144029805501a213f445784870c1a083c44985c903d630b41468c5519ce086e1668ca1043531562fb88ba985b224c029805100aa376c4f5c5f710b9083e32a888f00fa22ec039806f00a6014402a82970bd2337c0e584c10306229c6ed83b30b8e023c16885ab13d6083a5ddc07300de096c13e82731126225c0c185e903952cee4478b3b050209bc451889b185a2eec33047ed8e3a1fb429f4c2d90462a943a3807d11760344282850708ea223c032870f117e295c4d08bfd816a14f42574bf5851e33525ddc07300de170c2e285d317751126225844894af2a945098a56967711d433288250e8e306a593c483021e1a84278474780fa30b2368c0650da1034603e88bb0d1a0342368c0b7175226dc724814d0e8e1b424d9c06510ce25fa068c88f01a226cc45f870f0e16228c4fa88b6936703445fa88a71366170c33085e7116d26ce23a888f00ea01bc59388b70d7a13047a083f707ea0e541d789b2964f19943308b2716752fd60688475111e01f445d8f3f165222dc38b88a30c5217dc355883b0f921d942458b25072a225c2ce818311262fa62ea89ef803e09f455146298d7a19d42ed8f4113dd034623a888f00fa22ec2438f3f00ca20944158823143a28ec3b387b3154a12342458b250d5602341ca841f112e17d401987ab0b3e16640c185c311262fa445f8399078e03441d988b30bb622dc26484a881a3007c25883db01a218a25f4c70f0e16228c45b81eb1a920e625b1c7ab07312d8642388450f9228ec62e848a96ab0e545624b198c1233fa50fc2d1138926d6055823092bb1104225862a80fb01f438888b70e0e2c6445f805300a20154299895d115d1ed610b889a84373cfc01a81ff045a193c24180aa842f0c2c4db407d994a01d40388c6d0af614bc10d88b700fa22fc10b89b5111e130c45387a397ca2ca210bc21b116e01f445f807500e232942bd852f101d01f665286970d8a1e8c32b8b61059a01440298055194a1ed44578479043622dc34b85f500ea01c42bd852f18da3cfc01c840b00fa12e425a888f114e26d42e88a1f11460bc46ed82170cce361c4118aa51752226c5018f44943f195c79f86691056208c4178c67154a1c9c5d484ad019e226c1d781eb112625de2ef897680fb2d843d1821b116e32943da807500e215ec2fa852f18da22ac03e84c3114e1744655807100de36d40588be904b6287c5fe8b5501e2226c451889704522d8a5f4c5d1059a014c02880550cce2094415882f14ea319c3938be90422376a5f4c657059a1a5c039806f05e2228c06781eb1126177c0c182a10395033e5fa834c80fb22dc4558657059a01440298055115e11e42978f3f00ea01bc44784c900fa26d42ee889705e2228c3328825104620bc50e8aa50e4e36d45d484ad11360ebc1f885bd072a06342478893019e2f260f583548f4701440298055194a1ed445784790436) (ReplayFast.packedGroup 6 0x12821a8c039117e00dc38588b70d3e0d420d0c073115601c4037825b050209d4447889700fb12e46044039807201cc455805300a2015420588b7096e01f412d8bbb111e30bc3688ddb0d0609c4255407d80e2034403a80731156102c45b84b70aee14bc03e88bb0d161b3403280391e7e014402a84a90a9e11ec35086d5108e2f540d0864f0ca622cc63a8e1e895717a444944a980e2034403a8073115612dc2bb852f00fa22ec34586d500fa22ec02a805300a201cc455888f185e376c4228a3b0bee3402205c0370d9a01f401c83430cbe1c62032c0650d3e2d02032c03700ca22dc3858b4080cb01941a8c07101a201d42bb807d11761a3401c803700e622ac79f8051006a12a445f86ed0dca150c2fb85d10cc2209451d89850d5a225c166820110fe0d42032c07d11761a3401c807311563cfc25c888f050219944128a3b00ca22fc2fb8607130a22cc44b8657040221fc79a864e80cb00e403988ab0972223c14086651046265479f8613034222cc032889b0cb63cdc3274065861601921a8c1130589086e23c85331625068610287b4807300dc451870f117e01f445d8717116e2ca44118a1300722c62032c0b704de08ea01cc073006e228c38788bf007214cc29e853b0e2e22dc03e88bb165220ac63388251476174434580650da625fc3ef87590bee379c35681270a1100e601b88a30e2e22dc59480370e1e2f9445f403780ea01c4068857b006e150c45f8073115631b425b88b70972223c2978be5176900de03988ab18da12dc45b84b5114e12e4447807500e203442bd852f00a6014402a88af08f22ed42e8882b10461d9c5528ba91626226c4598037031a224c14181a0806f01cc4558c6d00ea01c4068857b00aa01442a784b9111e014c45784790a5e01f425b88b7176a208c5528ba91136196425683af096a229c58988b3095e02c479f80370072170437b82590c06102c3268a39140503460398f4d115501ce23a84ab1146034435e84c5098622dc4538073104a28741a8821b117e034435e84c5116e01f445d868b0956228c26188a700e6208c52b86cf00ca26cc28389a086a301f445d84ab1146034435e84c5116e130c453821b117e01cc4118aa514261a2c1a889ff8db20524257407380e601bc029805100aa198433285c30b96175c12d88b311262bc40e5889b0306098c6ed49b3843622fc35e89b30a7614f410d88bf01a2131445b84c3114e1b3c03e88bb0d160194594882514763d2a4d9c07d1176034435e84c3114e086c45f84c5116e1b3c345806516521c9441288231476284c55286af0db212bc35c81491341221e62b87d28d7b12ac451821b117e31b438b86bc8d9f01f445d821b117e1a2c28286cf0d5620ec3e484ab1146086c45f80d100fa22ec23a8747114e130c4ff8c6d0e2e22da367c07d0bf622ea29fc47518b512ae03e88bb043622fc34580d10d9e130c45384750956209451d87e9143a1d1c29f47e985a61ade28386ae8a7f12ac23a821b117e01f445d868b1046295c29f8f3a8957034436784c3114e1adc45b84ab188619823a3c505072e122a367c21b117e1adc35ec4a9116d1ade10d88bf01a201f445d84871e7e01d4038805100aa1af426285770a5e1adc15286d10d9e0c1c185889b113e07fc2a786a10c9e139e27382ca8da31954553453f843622fc186807d11761a2c36788b706a21b644238aab14ce14fa367c07101a21314037807d1176121c10d88bf0d7a01d42bb852f0d6e0a9407c80b10d161b644238aab1b691ade345805300a201546ed86b70532226c63c8aae8d6f01c4037803501f603e403b80ac8c530a64341453f895622cc10d88bf01a211d45a78b1318a512ae06886650cc22f2c13f85c311361b3c4494351843614f445f421b81a201f445d8f3f00ea01c4029805100aa086c387870b114622dc23a862909f2141c27e85051eba22bc2bb869d0986229c2e886611056208c4178c67132a2a9439386b71166195c1a88db5096239241d784ab029a051429f81eb11261b442ef85bc8da3063444d8269047d14fe32b8c3506a61d1c38144ab8d9a14fc3f486d086a31adc4598657043601f445d80d10e1622dc038862909f201d47ae85770986229c2e8866110462a94028805300aa13f4457869d0a0a141c23a83510c0a112438184ab1e751d1e1348baa8da301945a344ab81722eaa1a8c6b71166086c03e88bb01a21c2c45b80710c5213e403a8f5d0aee130c45385d10cc220bc3938823154a20ac3d98c6709fa141428384750e1e228c36680cd00ca2d1c39a87e90e5e12ac25683b10da202e40a4814111360d440f5888686a318b435483508da3019465444ab8ba2052c255853f08ca0f6c73780208d6f086c03e88bb01a21c2c45b80710c5213e403a8f5d0aee130c45385d10cc2208c552882b138213f423a86cd07662c4c258814b0b4a019422487ec8c53086c06884750e1622dc38788a300fa22ec35b83950da21d1c45985c50c511d1e61f889b0e8e221e44985df0d9d1d1e2e987008da3034410d870b116e01f445d84c317491ade10d870b116e1c3c45180d108ea2e2c62d8a1d0b8617142e988251166224c5e586cf113518a63308823154a209450e807100de2c8c5be84b1011202c4079421b81a201f445d8c6d098a130c45b88a70eb201f445d807500e213e47ae857a841f))))) (q (q (q (ReplayFast.packedGroup 6 0x30d412a4fe783fe0a2466a4fe5826605f27f1c1ff05123efa69ac18f169e186469a4fe19056320e2fb8c829fbf174c4734fdd8392071c0e681f89fb7011c1d584989fb3010c09884710aed29c6141801f0cd229c406b49b3936619a27ebc5b9031e2a9a7eaccad09413f4e0e681f69fa312e479b849c9f9f063c19982509f9b0614792859e8ae300b407b857101e13f2e196869f0e053f26101881c978711d45e14fc783b607da43dc87b008d3f161488a509f87184c59d4f1588ea3c543304fc1814208b27dfc18d0cb6095277bc2ef05da011a6efc2d10d161e7c41d8847069e340457c8ef70242377a7dec481090622127ddc299052e00a27b5c5210d2e3daa7dcc5ed09760a5c3414fb7851207fc7924fb59f66232413488c49f670a0413789049ccf15fc73385749f631a5448d4e51803239427d7c69b0c9d3eb632382509f57174c73a4d8b8b72362c2de4fa980520fba7d3c52116e93e962e085b90bba0f027d1c61b0df53e8612a833e9f3f0b7c16e80469f3b0bac17480469f371b1436082eb132529b62f58a6c9f330fec4d04d419326350272fc6450c7e151c72f4f97876614cc49a4c4d8a6631327cac2651d813c6e12d822f1add00d601a8f1a9e3f00d478f4f25806a3c92794c0351e51000601a80009a7700d469d49e7806a279a6d7c0351b5d264e01a8992957b00d455e4a4b806a292a694c0351a510cee01a833a99a300d46684cc5806a3312002c0350009001e01a8006997b00d465e4ccb806a332a5c6c03517192cd601a8b3495bb00d456e42f3806a0bca429c03510a52b9e01a8ae693a700d44e949a7806a269a4efc03513bd276601a89d8805300d4014402b806a00aa4eac03513a9011e01a80469f2711d47c8cb0f0cc9265e2e689969f1f0ef42dd4f8d929a21444ad4f8b806a2d3c0028007003616ea28cc0350a3214540234f89814a04cc09a8dcd0c9a12727c3c27512f13e1658789789f071a5c34c894e9f03160c40f4f7f83aa08c27bec035000e207a7bdc6fb1eeb2d6c12c4f63806a060c738859d086a3c927afcbcb12e2244c32d89549ebb27a42d44f538c7a18fc741442f8af215f421784709e9b26944284f27806a3c9a7a5c1d703aa08ca7a2c035000e1fba5ccc0350cb609542de8b990b71338e671862a9e8704bc61f4f418d3e286279fc30b125e33e44904f3b8c82192c2de888b1e73078c0c84f37806a147c29180469e6b0c2c36d4f039df2120c24088210d16207277ccee312b61a3c4a74ee38d161a4c4a64ecd806a001400387ea9d5725fc20b899e9d0700d41d48dd10b321674440843703aa011a3bdc6530ef516a62e785a89ccb0ecc4388c770965396610488189c9b00240624e3d8c361c0a61fc157187d3866098817c978b13c42148bc49a9305846a44e0f8bee23fa6e2c4fd0f8d363e2ee85b89b0f1a4436c4d4982b228c2691c1070591331e13788ee99571a2c652cd77163132864128c9f8d2a306a52fca5f13412b060bd857c81ff135c269814701fd199e5608666991f02f402b4c8398ce18b2601c68b18061f1a640c68b0f8e2acc5574c75831e16e2638c609120131b627e8c5298bb02dc6e24c578d1a314a62ac47511ed314e74986aa98a3097413888da988713dc276812f022130fe03f8110986b00d40028dae985f181c47d4bff885210225f1c69518412eee0c48250974f2e9c5d24bb583ca18825d5c475016e023c13089b70f021e1c50e8a6f0fb2123427c8e18974f0cc44904a33946626da5d2c035000e00144104485890a2be25ccc15d13a92e1601381ca96b7078c5a7c035198d187e1688b4e842f099c10b45bf806a04ac02345bb8b7e16ea30ec61d00c2187a5aac06d1c1d2d3e16a8f0290831a344204b418b9a3b8a1a4c26506912cf63488d8e9677172c6264b2384c22e6258cc61319152c260368e5895e31a4c72648738ca621ca42fc65110bd2bae1478ecc8ce719443394ae38b06361a568c035000a001c4424ac7806a00140038830954f2b4451c4a8380fe2b8a53fc32d123d28e601a8005000e21da510c8e9031a2542501c03514fd26ce0ce882a93531d5c3e748bf8caa0a646fd48bb85c2347a45bc199039122ce143832304a122ae2e68b4c914f0b34044822c91470c2c44fc6130db521b643684b09137097410848978ba22162449c08f04c22d645c28214911f2b1c405487f8cb2081419682508ff7061c2cf47b583fe3dc43ce479190763062372c99f1cb11b4658286aa8d9f023c13082128d7b0294284c2a1045d12ae32b869f0c9d12a61858ed686a3022453780da85b33aac3fd41a18bb6194c34140d18ca21c346bd40b385ce1b2203ac79105b101ce18e86fa80e30a0404687e90c6e2ef2037c0b301b101961918aea80ab301436b405397a61b6a028c1ff1cc900e63fd8c911d8100de5ea8ed6806b01cc4558035114e00dc4d488b6806f01cc4558035114e12d47b1807101a201d403988ab006a229c25a85770a5e00dc037805300a201543878543114622bc0d0847900720ebc03283f70b8631c2032c073115600d41d488a6807301d403988ab006a229c25a806f07520fba01ac89f006e019401c88bf0e1622dc2e88661105627041a880350cae2a6c459435180e63cdc455403580e622ac1a884b9007222fc34f80d11e7e00d432782010412320c054840b8746) (q (ReplayFast.packedGroup 6 0x13ac2f390d721ba176c2f481930526162427787171b0a131485582550c9a42f632390bc89d7070418f907521ba13aa83fd07f21a543762a08ecca1b7188c51c44eb89d6095c86cc589060e42fc85e4363995a113486b83e706c542fe2e184cb212a42fc3048cb69deb0d8477a50d7884e0e141d650d592b6254c4ab88ff11aa09ec42750c78c1a247285fcbd7215b208c50986d71245095e0e085950d3a095c23d83a9075640a485686570ca21bd437384ed195a113485d8105008e17bc0fa81d906b615ea856d07520c2070419283230d3a16542c490bd0c9e152c37b80831472082c77b8233205e0a7c2f742578d3a162427582570dea1b9c2768cad084e0e1422683ad07ce15d282fcef7046113ae24084830fd5095e34e85432179070683a85950b120c1c2e190bf212e095c19e8061212232b482f852f03821a6436086c909ea04b483081110012081c327909d0492155c85c8dfd1986248c1d686d90bd6211c5339049123d070682f9075217e0cf40308cad212207740f081e504ae16542c490ad07460ea41d5805921aa12741e081c10c76092427a90b9020a431a0e0c2070c9e13ac0438247017e170401581c1096e17ba86ac09f013a431e17e90c383b2011a856d05f0a5e42fc18385c3215a176c2f38919212e090c36c884708ea2aac256891d0766245a121c93d12aa0ecc23a8242a15b417c29790bf212e0c1c2e189232082247a82fd075217e0cf40308cad212207740f081e504ae425c2ca8589060e0e542e184cb09da13bc323863b0d324184863849d090e0e8c1d483ab215a016403f810504aa011c12d81d92166170486986692186208c82f895aa1a7256449c895121a32c641d98bd11511430e1668669037220944158823105e28ec3d98a130e4e1f3472384210fca04841a790c5126142fe2c4869d217e0e8c23d902921861bd432780830fd5430e34e90c30cb242f285fc543217d433e48489331282420446650c9924a21c449550c78c76191c85f82570b2a1624183833d00c207940f08cad09de4184863800900fe041412a90b30b8243246fb867b0cee10b42ba50c984b616542e190c904620a2c845817d219b0eb4865c3e707c615da864d0951246247c331882314ce284c36b90c51b9622746ef8920a18f0cf40308cad00b23c5c1cf83a1218e11c474750c7867a018438c84710af5431658c892aa17f1a7485f90c30902120c8488057066d430e27884ed02b232b4860c061066d42fe34e85950b120cd432c90bd0c9a12042418019002a005c85d825509de41840888043025a04a41d68df704620f9c2f580f3056d42f632784f109da020c85dccad070a016a85cc1ff045d42d623d90b509dd2f5e330891e8dbb244447f895311aa184c0dd8bd70db942de4898263120142d6830849ca1670f7c857507580be41d2858c5c1215f0e0c1e050ad897e19ec12a90ab80fe0312854c61312a5429e150822c9967178c3298cb2a14b005c3ce50a384fe3d12850c69119e525964b2890f04ba24b24b2c95f12c9427e493826912114276335864ea137152c27690998902120c02d4bc387662f0a84bc6911245423e1b0908ea0c301e483050958d1a2482849c4751de54246240848300b1423e1af857ea11b3c5c2bb508b808601141805089908e299c83650879276254c46a9081122142162fb8ce6a107254449c890f11a6420605b8e64a0ff198483ec82314261b64491507b8db22854837507992ae41de49d889712a541d60b08159195a13ba839cfb50cc541c635086490d920aec27a505fa0be254a67accf51631419e3469066a0df41b448f4e9b923e246474d88c6a0db35bc331506b91da2564480827911da25544ac8997122541a652d90678d22256a832c8ed1de62552831c16102b213be277864509e541860958110a0bf284c58c505d9056270448b88711239416e47d887111e90d8e2ba83630aed4166115823105163862630cc610cc1415e07b80f9026202b282ac95711d624444a990538c0e2d02828cef7050e08aa827c4751231413634e854b09e5412e14e8dcca09335c4334504780c2017c115823101563984145833ea08b0a8c1155043927a3b9c4aa504195921b6281fc22b04620a84055503d8d4213cc15d86c8a07723ec47e889711e92a0632b8a80a07310643f24d239e4e348a81bc15700fe032a81ac95309fa2522819c043008a0c0a818c209059526ee24189baa05f060c14d82329c431ffc3f948538e2a3884429502d885a10cc2bf502b83e60c7c1bf4b3784022cda814c47b1d1a32b427a4b73894202245b94fd58a2e11ec5bd86c1132604b409b8e8d1faa13d27e0c0471dee3f02813c4b520254096325822ea04716042e085b70bbe0642810c17f0465407e2c085c0a03b16042ef85b89b2f09fc6cb501b8d3e240a80cc0bf056d405e1038220a02b0cd42a48702a02716042ee8e82a023056c612500f80320962806c32d0666402e19a8ecca0130b446098af8a00f062412c5005893e220405450038aae400a4c3c5e50776261a7fec2951ff9400e2a98498a003151c5834fff8d2e193a7c7c6191f1d3ff619a8ffb8182093a7fcc2d1069d3fde5ad85bc92ef16044bb4ff5862e0b127f9cb9917e93fc67e2892286a30d444164fef82c2117c0f28fed800a001c40e4dc982d237227f5c321140607fc143831f1fd3) (ReplayFast.packedGroup 6 0x193a072c1c10a2203941d1839f0b2a1f34350848120ea0e241c18385038210cc27c83950b86144c02381fb20ce093484786f30cba193c15f82b909ee435487046f38012144c02384810d4213e418385c30bbe296486a80070a8213dc15f90470de543560ee81d894b31a8427c830705763c9c27b8d6f20da14bc52c90f4a11f250c88389568de735bc83690ed21e909361c2838307121a842409075073e0e8c289800909f20c1c1948205062e3d1c84780070c9e187481d90d3015a1504124824d08c2436458085610ad203d483390d50cc22be44118a13218907ee289848100121a8427c85c3065e0cb418e911f000e13dc15d82bf03b2193c25581fb037e1bcc81f8461019602b42b0856901e62ac48398825105628ec4e08c1921f5448e10282c8a2432b2436b511f865e152c003511989ee0afc3274f47840a3d1a87ad0f5128d03960e0850d01c943b64118a13148141d60b090ec956324e44a88ab112ad371e60a88708dcf23fc48881bb11a91246100907481cb07046e387cd08660c1c1ca85c315ca16242ca83e30bba17ac37380e5090643aa072c51109f20c1c072849121ee446482a4491860e0c5c2489101a22e255a248cd710cc6208c509853f2201039628890670d4208047938f290922193c118836104921c6407282b4a23b14fc005511b8cba193a87bc95919ea2542373c1c115ca17ac2ee83e30b2a16246e387cd0b860cb4197831d03f61a8421984f9072a150c2898511008e1b9c88d905521ee445a88dcf2703b11b9e196831d0dce415488b9119965a41b288bc8e912a224b447e91158d1a17dc889c60710b9444615c81d88dcf0c7419682011e4e3ca43278231056a1b9c072c0e50af9443e79382c89b8f124c6e3510d84da265a884c65918fd1f360e084f9072a1f341d1851122110bce38982f2a217144c02347cd838214343e64f5f965643ea3e6c1c10b2a162421984f9072a170c6fb90f88923137426c852f09f20c1c248820321d51246183864f0cba0924828822b21720b3404484910f9a35a623a89448f9b0b343e68d69106a284c36c89591ebe24c2884c9211232441e23a8840a20344044a3510589f20e542e190f8a20708c4115828b01550d5e1ab8ef701560a7411551019632250287fc289217143f605b88c6a1f724ec4388952a1f343c448f436186be0d842be505183fe414287bc47312e6316c4158c07128143d63338b8a95831c3c56044918922251462d895689231abc41d883f0f921c9c248894311c6365c49350f3851642e2878c661104a28745c58918a1df081c02d50ed80be056465684f6a1cb081c3f550ad928a14fc4ab50759e4e08c282cc2690cc540f600290e484af056402b848309e107062ca907503821a8482c82570d821b2415d82e905d60ae41709029008e109c1d383a11eb240f427a8019002e14bc376863f067e095433b90ac84af07043508589060e170c12b83a308f640a4871810f057e2084327868d0dea43942ed90eaa1cb20742979041103d095e2ca81c120b241d418385c304ae176c2f485e721ae3d6487290eb0902001c2a090e2a1d7207467a8884a1d32f4458c50e59eb21a8418e909b158e2e945688f450fe326741b1c1eb0c0e17dc3f842578b2a070482c9075060e170c12b906706c60c5c872852f21ce438440f90411039439683386a11376438c31f84812132207c40e801b0cc2208c50986d7163218148118ad0a1c71a844dd90bb09d90d8e2e1859504ae41d41b1833e84af0c7412b50598d4201840ee9091195a3d6427a80590576041c1d090c286c7170c2ca825706c6419c83a83070652416487185dd0bd60e7c87290e7800a115c7ac50e5903e20744428d71109d438e29790ad21c3150400350598b12081419485c30b2a095c1b1852f20ea423c85683e707c60e9c793871920b215fa856c58921ae3d6440f805b1f86196c86d508f840a1a8424083a10c9e09247944f598d42120c7ac4fc3903a002c40d8fc311090d8e3509075060e0e544dd90bb09da13bc239863f0c9a12048489099057620c4410881d0032207c0058799002e0cfc330825518c2299c12d80891bbe08c46ed42578a860cb419786a120ea0c1c1ca89bb2176426c27684ef158e3bfc0038f7d08e6193415d800b0cc2208c6308995011208c476b8dda8383070412b86990d820d743644257838241d412b836308f60ea41d590ad15d20d040308471096e1c5c24e908f0d02418431d9028a1bf256485b8662a15b095c85650d9927a225c4aa50ad860e170c48f8923212a198430490ac97e73bdc1018bf286c70d8c858c5db0bd241ea83fcb4d12a541f612f8722a0f74254643d04f123a3bcc46e436384ae41d41b1834100c232b484881c10b2a0c1c2e18c870c8218ec27684f50a5e41841ab907b20de177c32e507ba12a41f2643c25706c6425418385c321b214bc64390b120f617ac83f50b18a5e170c2ef907ba0f6248a643c1c104ae0d8c83a834100c232b484881e103ca16548588c8707ce0f8c1d38ef7211e4372643d09103ba07842ca85ef0536321c86e802b1dee0e8402c820301320d5a7e1c4751f85437611582330c8e418427a50b18b12177485850d9a0ea0d0484890d89e5b20ac4e084eb9e5a24721b1c1c120ea0c7c275863f0c7643741b1507fa12a41fa1b1c36309d913ae0e0831f20ea))) (q (q (ReplayFast.packedGroup 6 0x2b9283dc92311e23adc48a506f8a7e249a7afcf5f123d41764a98a9b12753d7e07391050752170c7af4a098f6628227afc4f90cc220944158a3b13823d7a80bd14511e13d7e84a8f5e9f87170c6cb891e9e5b080c40f4d9789f243c2394c7290f89302e0608c3486e308ac1b881d8934720ec6b88c0a85fb237448e8b411205039e79685df05fa039c34c86c10d92268c16685890b861c547e1847b07563d544f38923123e365c8364fc38bbe0b342ca83950b86435c1d68043085a330c48f90971246245c46e8919122a413c13f8b2918c218246cb80891b3a2efc879852f090613248994f2d923e0bf42e18f2c9eab196c80b864e9b2f20bc39388dd122a240c1858d9693470b3435283950b86132c1d485dd0bd60e9c4f389d3123e246449190c71ae2198c41787271046284c4158c67104a287446e904f11e2245429f8a4918b607ac7258e6f06aa105c0b589a30a153c6e679891c9b5f12e47994cb582420d525d6c0051f850dbe5a78c35049d042e4aa8947127a45642478f550f89039e08582fd06de039a3e6ca071b59039e83d85c30f9a417407385950b12170c48f8923075611ec24384cb175a3bdc65a852f0a822f8465688471b5e43725d6d09520de2484412882b0c1228ec6338e1b175932d61d5847b17e632d44ef8efd8c8242f265ad0bb21691f3683d85c320ba247c2e189230f9a2fc62978be68f9b170c1ca859520f6248c1d6804321ae42542779061219a321478d84830cc613b4415882318ce284c48c892121f242fc2fb85070c12386c36a8917029a3bf2077c0890461039e83d85950b864174073891f124642540778923212a1f345f88cb48f9b118c3e6866097e31c648a585750c8e125425c8bf081cf435c1d68043085a247c4918719212a03bc0738cb5a0de248441285f7147624544c288f081df14bc3308a151969039e2ba857b09de132407380ef190a08ba829c95912aa23b48298912a0f717741d485eb20f5386670c857886e718246ce436f85fa0dbc1b985df2167436448f824d8b86093280fc48306710dce17e80e50b121654085836f06e6247c4918921090e42541ca85c309961984412882b1476319c3d98e47175b17dc6ac8c190c1218ac09390388f9b20ac63386090c560dd62fb892086e7430c1d6842d0086435c2f7865b212a170c1b98c3f09de14bc2a090b321b6063c80f8605212213d4323825104b6247c6ce892286e7011432d83750f9a28b486d81f7206643942a08bad04a613241b98576a1870eb438c908b075a10b402190d70bde196c3e68c3f09de150486d818f212213d43239127046240623e6c65b06ea436c2a090ef0aea15ec12980ef09910dd632d818f00b2081c12c436f85fa42542ca85c307ce0f8c1d3915d17ae208c50989230c121b5429783e307ce0dd43e684ef0aee04a41b7437587c60f9c65684570f9a15dc0bc836f86de0dd4861515da12a1c642ba852f124618248ae86d4a2bf247c796cf2d0cc141762ef891f20ba19828adc15f22b545764238a6717ad436686c8958a2b7055c277515988ea251a8a9c54522a613ba8abd0c70da9042e02f8cad00ae042c8aac54509dd454e0a7857aa2971c648a584b90ae945460f881d8a29f005c00c8d06a29b240413a8930a2971c64579857b025244928a4c1ff051208aa8a3c12d1909000e326863f21ea000c19c514384fe237217ecb7505f944ee48b8897123941e65d488d097933bcc46043398c9a18fc80742fd86720bf24b9c92b1792239a19cc54d00be1a7465684ed0906015a17ec69d0b2a039489d847b0752150c579869d0a8613b48309095225644f432086570cb21c3c8a182fd20f2247c4b9896310560ce44e0905b228b0b4448a5143a12a08c411782cd04b60ce44905141920e225c486513f920e2c4c486513b8d3a03942a1913b0c7e120c3819091219a13cc22c8ecca19b04440218129219944ee2a1869d0b2a162489d84ed09e2435c83083e707d60f8c2f587cd0aee1c3c094817d187e321407b864f04b6196482a82b1212a08c416683398672247a5cdcb9b1b6939de09b8e76a27b32b488c854b0dfd44ee34e85890bba195c86b83ad0c9e13d40218c849d373a6c4784c5b98c2049462d49c5938a198a89cc26304f6231289bc9e10cc544d64a288ff14922352899c4f30aee053c0885131a122436a52cca59215706241288259052a42aa897c61b03161702896c07f002d44ae381911909d944a60bf822aa24f01dc00b51258e3215ec0a7817ca23f07cc1bc511988b232b2888c9150616240a80cc25904a2406400b504789da411c27a510780ae0442126c24d0cc143d600b82529bfb1a648148dfd208f056c8304daf84b6302a52cc0051b5e2d3c12c49e192be259447747cd87ce0f8c2ba424d905627045a6891c838320ec5e784ea81cb170c18381c108661f3435080e5049a0024240838507060e2483a8595073e176c2f481fb14b218748859047000e0cfc4f082dd19f2419c2a0846108c607640f486f30c1231a283eca8b20b51bce3798900a08f00b435081fb09f20c1c2e181dd21aa444416682bb1e4e0ba432784f720ce19bc338852f0aaa032c07c90870d5e20ec41a8bcf1426416c36c86f294b31204350911f0ca24462379c955127a244c47683b30c0e41f2126c0e5038210cc2c485950a1a37da0fdc2050caa) (ReplayFast.packedGroup 6 0x3942e185950bbe0e847a380471452419c0f789591202256c85b85f70a8206e400382cd05a2454449841ef8a5e07bc47e8957121e2f8463c892d05ba454487041ef8a5e2f9483641d985620e14350861d090213d40838de501ca0e7c1d085ef0a82011c00381ef03b2079c15e818922ab1974879514b921e0c2c49651338c2a1b5274fceb3119115c623a8b1283b315c40ec496b92d62fce134826d11bd184e3098fd487cf194437e42b187ce039c87182b101ce1a845f980e7056203ac0728e9ea1e716243274e9f9b563d64879854b103220842fb868d00b2170c2ed85e9110a18843f786071a1a217474f50f3a0ce36ac2978f59103a170c2ed8cf3110942e65a48828a033207c40c8885103a2084879860d2171296632c8a588563039c1f390e31b563d6440f80e501d6206487982b1110a14bc2e19019103a44c6303912b8d223672879c0170032096c131824f105140661f380e70a86438a781d019008d34765f086091a39368e22d845f0b810ac61f380e70d4203ac07285890bbe0ac481483ab021e041c0238f031b46406617486c89b471a846d190e29e071a8432b854322550ac62ee85df005a039c35083e70b123d1c07583ad21ae010c7ac84ed015a14bc2a18f030d821b242ab87150abe0b3415880fb100a002c40c8b2310513c0e3508da38a5e419c7a385c3103a207c6b7837287cf0f9c07386a117e6368a75cc95511da24f448989310692235a6d1c3e70bb6179c2e18c5a97bf43ec5ef91349a9f3bcc4764c5b890611cc40d88211f7a0ecc3468c208ae306b40f343eb80b2016c02b90da87cf120c23d864d0c7e11cc07380e5072a170c1f583e7075a435c20790190bbe15c440f800b0032206c00b879904b22ca478e8c5b1046284c5a38d4f103a3c0c52b8da29a9f193431f86a10a863ae46a750e58c12256a80cc3eb07ce43927eac92b061624321f5c48308f6193431f847301d603941ca85c307d6177c2ee802d075a010c0568fd48ae311ec07584830bba0eb402180ad0bbe193431f847301ce1a8407283950b861b0436482e1103e002c40c8019002e406463082b1011e15c440250ef85a235621f5c3eb21cb120c866c81f216b206c44b8fbc87d711ec2418473072a170c1f5881f0016022463043eb8bd60fac241864d0c7e11cc07580e5072a170c7eac81f0016206400c801704b23184047880501e605ec15890569ebf28ec6ae4efd84020b6c825410b87561242075c0eb01ca039c350810a9453080477e410b84020eac77e40eb81ce080435080e501d610cc77e40eb81ca039c7af82010d42170c0598f5902160f9c1d685890b2a010c4da8a290bb6177c26480eb059a3f54833881d0fde208441881eb216318248424a298216165407380e51ebe3d6410090b10cf6131451450b181ca039c7af810b07ce42c2075c23101d608aa858cf59103e3cfe40d88971109305608691548217039c0728f5f1eb208042c485950216176c2f485e71bee010c2168ecf059a33e435080b31b2e3cfc0fd8c149e7f1a8410084e719f20b346cb863f1eb208042ba867721ea30562e1903d0c12419c60a90b519163cfc1858d591b4220ec5e7899c982b2434488899d182a356281ed06712b6255447689310bee181c0f58ce6821716542c480e701ca3d7c7ac86a10166080408585dd0bbe0eb4021842d136a42c438c858901ce3d6435085c30aea454c2a09067219a3d1c40e883100b240f41858828a19b18fc89850b98d163672858c5c31fab12ac6a7c6571eb21a842a18e5f09e61c0c71e810d0c0a3d145d28ac703d61a342fb8d4f05853986487892d0616434a4dac20105b639844da410b81ce1a84059859501ca3d7c7ac8201072a3f542f783ad19e2010c216903f059a42c438c85751cce14bc28480890216182483386d5216b211c4228bcf1476356487d50b181ce03947ea83ad008610b40728f5f1eb217bc2ca8201207e0b3467886a101660e542e1854309da13cc2bb84730c7e04340be8509011203740db908d2162255c6308944a1631a346ac883b179e299c4ce895120b224aa846d141121d3f5610086a1074e3bf27afc2010d42109c77ecf27058532163238c848ceb063c1284457a24e1e72073c0e708ae1a6477e847b0a2e3f5433a8e2d09393bf622b869901ce179c5728bf38e221b02121c243128d115e858850d2162039c22b8bf315d211ec25b849d1c5a18ec2f385db0e2e38d46f090cd09de15d42268cac9c5b11ec8239029195a017c8304bf381ce3d7c2ed85e908ae42542e1892111ba247449188f1122a18344f54457a1620eac2ca845717e61faa22bd0b101ce16540728e2d08ae3bf432390ef0bce0eac846847100be114485a508d88f6127404f8f330bb6179c866908c9dfb11ec2ca90291bca411c85c9147093a19ec119445781ce16242ca90b108f632b402f8457089a3bf487290ef892a19ec11750e5893a3ccc053817d0aed42e623d85892052193c830866f093938b6523828d2172029404f8e2d22b60312716ce2d195942c685880e6a127254c47590931289437633b82991ccd433629790bca187131453b4c878bd2176c64350bd922e2474463908112053d7e0728d9701cd3b3e118822b054a02aa642c64d09ea37946424d978ca21a743858ece81cf039c7af83950b86247c28b8d969ebf039c7af85dd0a1a)) (q (ReplayFast.packedGroup 6 0x211c5e78a670cc243c64a888711271335e8338b178a5e2c5a43dd0930bd6039466b864d0412167c0c0887b103e3b3c844487b8c9a43c427884f7085221ea878c2090c9a041c0238f3f080a3b3c27650c58902422627884ed020e10140234cd7a11225444ab860920ce170c16182cd19ae3562844d0930bd6419c2e190f121120b2c161810f020e0b341ef804721f212048629076a1f320648a790b8a18b101486250f1a12603940c0859ea18b13b485dc4f921632c0435750ad89f20fe427650938c12170c82e90930c9642764bd8efb9f02160c325863d0222221400c87ef04b22d0477d50938b8641740729093021a07be0f7859ea0bb1824833905d20dd424e84485c301ca17bc0c3860920ce187402281cd03a6423c4ab911720de1374161810f0c9a081440f8983032a4272847d05d058619341048205032a41b40f3882b1382260c5a68ad09307260c02d508981ca167a837c30721ed417618385690dae0c5c84441ef83de061a7e0c29d1f813df60028f7ca07f11d43ea4f238c9a0b2a78bc823142620ac4e08cff20b93c461028f229d9f143c8854eb999e625426fbc10f134626ea65fc20912f52f7e0e985189763101c02d4ab1880e001a2b4cd712092208c5338a130ad1268e27b8429221d265e6d482c28e033e0432786e58902207a2b4d0c50dae372c58c88b11bbe254a2b0c95311d6255c497891104fe265a271c951125a23f44878c7916310f7e0e9830483df074c16341118b06005a073ca8912a1039607585db0222144408880e50d420f7a072c1ef02220394271847b0746039c85d811109c603ac2ee83a301ce11ec0f784f909ee043c41082b1103d138e08884f9072a170c8568701211d070649682d111f903ae088851109c603946cb811101d613e42e190971242070459544eb8cde19ac21744e381d604441efcf17220903ae07283df1b2e03aa1f1c6a10c9a138c16540eb81d6144408840eb87be3c5c088843301ca0e542e183e3073e17ac07584f909d63e7c3508ed1058513ae4d190ac87c70f7c35085951e2e07bc088843309f203941ca85c321ae0eb42f78009090213dc097804707c63c9c100903e87c72ec43878f9f03ea0df41bc817b04b62f7c7888ab087bf1a842ca85891e2e07bc088843301ca0e541ef85e90bce37dc86b800909020e0c0fd84f7025e0434270851107c513268ac8eb887c704bc00480ad0c3a00b427c85c3206e0f8c7cf84c9000e118423185610ad203cc27581e917be1c7c2fb863489c33c9c1008ece87c7419c30e8195001213e405683e308c2001c0f381e92126419c83e8c1910762f3c86482d1216240f21f1c02d09f2118c2b0856901e62f7c83e8c19107620f45e78c6721920b4481e8609197d0f7e08885110d42044421980e510f61a840f7811101ca1b941ef83e30c3a41bc23084e121771394643506f82221b941cf80eb0bd6010478b859503de10cc27c83950b86210c85689a30992015c88e8f7c9347445c4d18c188dcb3c5c088843300821a840f784f901ca0e542e190d7075a17bc00484810c3a321c85d810d0dca2ec684790ad207641bc60c827517611b961c1804108663e7c37281f5000e11842b3856906f939ee4ab895b125e254c48889e11cf542ee2ca8f270402440c8aa509d83ce001a80cc1cf03cd3f0e1d98f1b9eba208a78bc50d02213b7e7cf82c2990f13dc1658209217513767cf82c683df07bc0728d970222144426e44eb86fa19dc1bb44dd83de179c2ed811109ba1364297843301ca170c28685410a8a0eb4003824320ce2c544238bcf09d617a476f41ef822207bc1ca80e51e2e3f0c4d384df09ba0ba4163437383fe440a0f7c5c3072a044427c8f17211e43c41ca811109f23c5c643839f211e150c83384330a26011c85f854509be137429780e50b860b2c16386e505c607bc10289e106e6090a78bc3a3190f044426f84dd09b213e407283950b86039c0758e7d190e145c8798209001614fc40f4c878866137c73e84dd09b214bc2e18c87075a43cc2ee82090a864062643c4df09ba13e41658209103e20841d482b18eb2206a088c2b1001212041c2838902223c6c78b83a309da1a248718c869e371a6436486c109ea379484e82bd1d853c5e08880e51b2e3c5c158811107460e7c29785c30bb6090c84a852f1e35432e14f822a80a3195402850bf8a82151400350b38402193a78bc2b101ca04441d185e909020e143508de50a82001c6cb852f1dbf0e242e1839f0bb607ec30e8243032a2f8430488471092079c5e78c6703d230cc87d4bd784023b7a372c595074213267cf9151008d0766323825282230ac40ec8009070a120478b90cb070a120427686990d3a18ec32390e309de002478b838307460e84859811100be017423886230af615dc811871919761322088c111022e1a6434e8921072a170c87c8bd7217e246441585051246319c3d9915b1c8e1b4c2fb86e50c5542ce276869d2165457623a894283b3150c0ec4fa38cae3e8a693cd27121107660ec852f0b86248c8adcbe517ad3c0e7ab894283b30ac41c284810d4213d40838f0303b144be302912a96772cec730895896772784897893d12aa456459d512f8cc6208c50986911b3a184c36c4f0387423c0a0ecc54303b1438632b912e83b30ac41c286a1090213d40838de503b207be35083890902) (ReplayFast.packedGroup 6 0x23a43728287152d1b964ac892d03d631cc68e44e59eb2080437289b509c91b96833847b09da1984297882314262c5439c44e5a0ce440c166903d162e2ec2124c2010c063c9c2488f2900820a2c55a82c30156092423d8c7e89c7419c2fa85ef21b23edc8a4842b086e0b347ac84e31df61b9427644e38e6614bc58a8847108a2f3c51d86ad21f50d5e00180e70b2616442c385c309ca17ac1ab89630ad243da1abc20106ae180c021842b086e3d6427189b486af0b6c10080450082335c55a830706ae0c6c18c847b21d6260c00349638402419c2fa8bf10c06010c2158437086241548298609176214bc5f08d9d108a343c4b14bf18402419c0228fcd05c6096c161830720a643b433144e58006039c2c985910b0e170c2f78cf109ca180c215843721b2398486c8bf10e673d64276848121691396100804500823f34171849105422ad405584e388f6446a001d06701ce16442c385c309c613942f58c5b040a0c5c66b8603085610dc399895112b2424c001473381ce164427284e30b86161c2f58c5b040a0c5c66b8603086e10ac833873300073d6418b84ef09da0434240800299af0b741614c5b8c3a419c2fa905320ba182462d8603085610dc66b84ed0a5e2c544238bcf14ce41b46a4c99d12a1335e82a84730c9a335c4a88ef311d1335e8368d4d1049316e02282dd03a22ad416184dd0c9a04344c18195211e079c7be44e5a0ce039c2e184e51cf64364301842b086e44742e184ed0902316a399ccd71a91139639984e51df714bc4ac8be1108e2f3c87844e58a5e419c2e184e512b623fc488860904c63672272d0670b86335c272473381ce1ccc301842b086e3d64276848121991cce27180e70bea170c16e873312a2255c4ac90671df613e484e89510c0e24e4161864d09da0fe479fc5f31e2f2004781cbcf10e13bee7858c188e67138c16e80e7156a01042c8873308f614342508499175b12e405447338b861ccc4a98f6f12751cce07384e320ce17d427285ef012a066c1a190670b8619843048825105628ec63386ad0d56049c2828e1b0e6527863ff85f289c7039c2c885870b86138c2f589e11cf6180c021830517593ae64238845179e28ec87d90c9130a416a73dc1d71759278607385870b22138c2f585f50b8627826a4c95b09cb13944804bad840a0b0c86c83070c12434c78b866093c3419c5d68e7b0d5a07044f08663105640ec4e0898521912eb641d883514ce284c86f86090dae44dc2b444e3a0ce170c2f78bad0c12138c3018043085610dc21891011ae23674639c52f176313bc38c857509864492271cbad20ba07440eb82c3040a138a5d6c959229a2cee39c866289c71874833905309c641743048569058e043484749bb84020b224d1c2051fe925ee100910e8ad3452c4ac45618a322bca271d06720d615842b484e290331a347c942b99762426a12bc475069106b617489a681cf170c0d680e70bd624f44aa8f6f12b1039e12b81ad0b062074087864b01ce14444dd85410a8a414c75c82ca84af06b485181bd8bd643620d6c5c3035a192c0de8f81021e41bc16541bd837a17ac0d685830c92182407380e50b86144436080b30d921c5417582e9008e095c15d90711a9213c4201852f20062eb41948b3a84af17ac325897b1e7d06f60d680e701ca170c2f7864b0c12144436080b30d921c5417582e92092011c411846f142610e40de852f09d23da436d41bd8c9226ec51882bb1df506b630480e701ca170c2cf81ad12a2428c2f581811272269c36086c905d6011c844881f090626ec801852f1e0506b607380e50b3e268c30485c3214606040d681bd134e1b043648715059a0bac023908910320aec15c82570a5e1a4463942579376095c5188059002e18fc7d048199032082424189bb0c9e14bc32e824f0162342a40cc05b00ae016440c836f217142262409089080a156c72950a381ce03942cf89a3030e074c28886c8a13b0c1c86950938a5e33ca7b4c30705953ae61948fec807300e45a64ab584123da24d1c0b3030a269a073c0e712b2170c43dc6610e73336c4aa44e592aa181c2fb88bd0b86139451d87ff183235648778d2d024e104c39c8771133a27045e7882b1016198c316827903d913962e18afe81cf419c2e1887b01ce13942978eb920ce14bc58a884714ce3112272c2010c12139488b4701956a1b5a272c58b0b06192410084e504b62a5c6fb8f3f00b6015c02c88310bd6428a272c6090b86198c27288230bd6284c79f86d7060e25ea272c6631046284c36b83072139039e30490670b86039c2978b15108e2f3c5338c450b4e2542073c87b01ca167c0c2820120ce170c84989570bee039c31f84830e01039e4ab8df7103e42246fb881f040213e44d184e50d560e4c41d83af179e039a849c60920ce170c87c90929bef08046fb50938306080430490930c7e12042418fbd0fde005c00c825916823c72849c1830bde08044bd8983030a182476784f109da041c0868047080a1fbc442805916820b0c414822306dd21ee83385c3212617ac43d910b223b14bc58a8847179e335c878510b8c961824833910b222f255c7c0897b13760c1c27c8c9ca217192c30490671e7e25ec87cc30722413cfe2c18f3e90f7424c2f5860920ce170c87c887b060e1b5c4238a670cc2434a882d0ad0be543e6833852f162a)))) (q (q (ReplayFast.packedGroup 6 0x3a1413080b71a4128ce047826114651e9e3d3892094b713148c847a785fa1e9c52d8655051a07fc8c286291ca21a0c76d84c10ac613bc27890d70c862cd4684859894b71e9c56e8a5b123a413c4918903122a0c2c30686d7221f3a144224d599256249c48288c9124a45bc46f4b2f898a0a943434add85fa1c2c8c291928f4f0bf42658add14b6465c31488c71232413c48a892311e20b443d34773811e2cba109c2d1042635d43b987770bfa295c68747a7923a356441d883d106a1f245e7875514ae292443887a7221d18a632a84c50c51465e56e8a5b113a413c48a892311e2240c8a9c30b04ba454a56ec9150e160bf4328867f23260a5c33e84c11b2e1a7437c81e5066a2b7432886f90c0a23c446e909513d5039e2bd80e709dd465646189eb1181464e385869d1d49464615686869027460c13388c2833b06743c2476b8ed6204a8c7c2a51bf546368608702a3170ab46fd51898e2e13141558686a30f1c2c328867ca30b1954146867e98bb0ecc62e518384ba098446451538e8a377a845cb2f1bbd3b6e279822d045e422c76d4c7f83a6011a279c079025602aa17ec2fd18fe1a64388851116f645843608993089b04b4099839109e611342bd50a58d322dec8b089e69b7312048524b8196f6144434c8db913a6273421891531701459e1c5801aa1db1a64388851116f61b044f3842b0862454c8764c7fa2ce247222bc5e9051a115c63f518184be09dc462517f9c4e307c470486590ca3b5a8bec717098a05ec155842f00be3d3a8bdc3b3184145e6306895aa2ef131407a856b0d0145d686988d4a2e707c40f3516785fa459c07591709d4b19441f38ea50df1115e2c5858708ad45c623d850d096e12628b7c3b308ea1ee23d7c7af0b4945b60ff879ca2cf0bf42f385c322cd19ae2f3863d0c7e190431d86710cd619bc59a8ecf09da45ae2ba9169889a10942385167922e42541d9904f1841307e60f8a9a99c7338c35547b996b202dc13587b8a1eb13146bf4feb83fe3fac87a496392c620ea8b2c1cd03a60df2333c66716f9458e23d8517067545862ff851b0d81457e0e9859ea1273a8c849515b84be23f27a1c4ed1e8613da8aac0b704d608f217ec2fd123d454619283271ef9453e0c2859ea297249c4798b43119144de4c986c90b3e074c17d5125923a2a1c48b50ff830643fa17ec00305fa448e34e87070a22311475191250c7e120c5bd86fd1d86448c5da51258a221c1c19d512388b213ba860c05f218144861da8bfaa23b0a044614edb83a604b40234c458a221c1c76d833a85fb0bf449048a38516031217ec8a300061a742e182fd123a23748858607122a31140f58fe0a2371164310511788ba11641c9805aa21f24742fb8d2aa2171c3c1074f018e1e3c025bbcecf09e110a603f8b7709ee10a4278510589f22caa17ec2fd0c0e2472881c40500ad440644e81c4a1f3441435550f782a6057407c50f183ea0dda876c043086e2e02869c945164a23fa866c3250dfd42e621484f6a16b2bcc783815920c1428e57990611e0d3d164588f451149427623a8e849f9719647e5509b86661bea849c3270a9a1bfa847c3312113001c002800aa0e305040b54cc591763312837c84717aa085a836cde1205141ae478827b118d33ee2d28cfb0c554176495827511f5415638a8b7aa0a7100c20283c49e973d2c28c40718a0e01c281ec4630c6540ee27c88490aee319c231862a8fcf00cc3f3850a9ca312042418e509feb09d44614131826204cc1164fcd8a1e11bc2ba4b8189da2e042794fa98ab205ec7d44fa188ea24227c0cf9f06320df27b7c47b0931305e3488c169ed33d640054f4580da019c1d983da9df70b8c0bf8201045539ee02d84089cc300841ee4d63854e05ec1c04d238402348c0234d4d93ce1b12687c68b1076216c6ef4cdb86560ca47be4cb980d201ac1a94c83800a3d12639c9e70d911ade16a86b690b71fa442d4c5b92fe267c0a7c5070d721aba094c14f01cf04a40be40038006039c65c4c41816228b2073c0030d42039c48f4bf1990621225d8cfeb04a52cd60228fcc8dbf3edc8459148849b09fc14088c081cf000c350824c8007000c07381bd8e2a2cd2073c0e70dbe06f2073c6df12aa181c49888ed03d62ec449186df1262256400185c301ce17d44c985ff0b2618b4248880b0142299c4fa88d697631b7c498895912aa170c4808cdb1f0d1b7e36f8bb1123d27864f0882497631b7c1264a319056319c31688dd03d6245236fc00301ce264c08382eb13761b7a419c05f0a8a0e4236fc00301ce264c175851d020e170c36f85eb224620cc4298e6090671a445648a4114622c5236fc00301ce264c175851d020e17fc2e186df224620ca58bc755109120ce87b830709ba15a236fc609162e081441982c51ae20c1c36f4b179ade41b44118a130d2218246ce8a41146314bc1838d6314612a5e05f801688af07fc2cf822f0c7a160c22b49b5814208ca4bac47b12e9111e4ae84471016258e5e78a88914717ac89d45618ac21464702473991ea098c483473391ee098c48446e59f7a3104442461384f20a0c46144e588f614346d744e391ba09b448140eb8b2203aa001c5c30006457a1abc2490d16254c48888a3125d092636c86130da9000e07385930b0e17d42e1800306ae138c2f58249008610ac21b843109ca) (q (ReplayFast.packedGroup 6 0x2c9c05580cb201e160c2038405218a193c2388abb040217a47478ceb005a05f426280f70cee15d2807c81b110a20c440e88291fb30ecc2e390e89ab308140fd85830222403a19cc013069d005e00b833881571a8402f810d015618f431f84f109ee3b3c73e90d702a613ac55dc59d03aa16622b2c83b106a2f3c50990c90993182455d40ad821a1a849148c14815706b4612810d00be1a84056922720ce1594183815320ea13246ac86090dae211c4228bcf147643ec055906310663f642128e8ea0eb043402f86a10bd23f642878ecf030241e483a4565821a1a8487780c702c6159460a910310650d264a9893b11aa23ac1a48910a44f06b461280ad021a017c3509067244e1324304922b060e054c6ac86d7108e21145e78a3b21f602ac9149062815713e428785131d9e2be435788430156416c1668201030a08c2915c1ad184a043435090ef1bee031c0b18f230d4213c4327856b04023072913c10d00be1a842f4867d1fb215ac2878ecf10860604063907902c641d627b90750812160c2ce4fd9821a1a8460a84f11066435c3249192815b017c2628171244a00b491390f702ba0a940798fd9015a2c9c2878842a44f1314912805f02e210bc08681ad0d4243bc6fb8f23244d48a62bb84251065489e2629225005a1a8427884f70c9e144c86b8201015a366433b80faa44b0ab466f4c25821a1a841958c24835b1a84388851116f606b445d82eb1f3a10c44e6857b0aea3054262817ca4470c7437e4fe9969e3fa2910c4370c050cf619e836ea43f06240e4521d91fe24bc2548910a427254c49788eb1276173c909521b811e036a90cc5e90546470a4f6c9ed1406291a90bcb4f1fb93a6614b8e9896ef2ddc47385d5126d48561858bd8a42723fc4a988eb0072244267bc29719ed2ffe27b8bff09e1484629790a0a1d30c2c5444bbb840a0ca45dd4a89a1d22a22907c25d04ca2362906c6c908723e72905c25d0475482609b80aea40f361c60b8fd4a40b172401c51f1920a47c446d49a78a3a269c4c992038302166a900c6a50d1630141ab51ff83be07228fec1d706092f665ec86d6a3f70a4c43f4dfb855637ea822c1832089475e35091d6a3f3181c67351f795060b2a8f7d1ef12a947b64f48f309bef160c41087ef106247b444246e58dca193a699c0430082180a372c483090220843f786e523da20c2112c2010d4237dc0878d331376089404351f584023c9c11691f389e626ea7b4c427074210cc7b44db98caa0a3410086a123d207ec6f48db8a3e307ac68e51ef9262256c47691ed8bee38ce3038e32a3d70a948f351e98bd20a8c7b151e784023c9c794822d030a02840234d2f8bce34ba8f2c0b30bfe180469151e38b3e03942cd4ca7969e001c61a8eff1e22329a8f0d0a912b5477e32a820504a1477648888bf1275476e49e88bf122547661688af4a3af153419886fc8d6728ec35951d58e0a474e5bd91d1a2c23e72719c5c91c6506b635086c1035a1b0a8e7c83b0d1a1d128e6c32f06622b1a847c32f211d454e3459152a39713042f38686a39313147a751c78caa0a3443550a58e2242928e2c5e91ce121ae260886a9e5b060c2f5859d1ec60e7c79651c3830647060e581c703b606628dfc7f30b5146f679888dea377060c7b851b983c61bea8dbc2a90bda1a1a8dac4c12367179c8d651b193ee15c28d1c55f1e9d363648e91a30a8614bc82789230c1a425c6c651ada35a19f28d7c67d0d0e195415751ad8ce61a1a8d5c8d71752244a79acbd91e6931de63b9124a3530014003881aa34f0ab467b51a58bd21a1a8d1c7a7123d46860fa81811709467e0e985a0a33b130c0b8857888970e9c02344418896110431846dd8d221b7222bc65508ad3ea633d8fa897731a4c5dc4d298e2234a26fec5171bf940460b09010a18b1a8486250ef8d4232fa798c5c9133927461728f3090a71c5442989d113a5084e3458212a1bb09845a1485b8d16216a734c06d1cd134262c18d0888af2efc22b486584ba2192643c6a1190d3ea614990dc9ef719647bd4f3d8a763cf2694c4b71a512ab61da8aac8abb15747d44feb850e3faa01cc271007142ae34690ee9edf01748554dfd9bfa3dba538c5d714e12e8e23a8ba29fb304e47ec519b86322f5a4c1d099130546660228a289c5b125c716501f8902407a780c5491e0119d632d86749a471a8469142b98d3a0ae2873d0e7164d405632c90149f9f19647e74d8f8b02363a815c28f2055019632c80649c7b195c71e4f3183fe3cc269dc69b1a75204e1a18812988b150c6224f6f8a2e3dba8b0c69922c12ad63508ab485e71a641794965841a25924bbc65b12ed3ee632a8fb881671a6c0595147857a451a7f7c6f71fdd39661008e58806b075c01a4b85854e2e128cbc06900d60d52876c019002e095283cc6490902276a4d8c6bb1362279a5c0d07912191e9e3d387110f4e113634c851121da2dec36081d71702330c22682fa9a131664684839296ef171c2e488e095bb060c0e581c703e606623d3c2fd0f4e2b7414f8717231228d4343863d0c7e190431d84c116ee3bdc28784ed21ae464e215859896ef08ac116818509e62dda8c8c18322913f260c18f630b3a0e7c7e44add8f4e0bf456e916f8e2e280256ec7a715ba248276dc41d0fcd394623a8d218b8e307a56ec2fd2312413c4788903118e) (ReplayFast.packedGroup 6 0x3664628c39f00b52c8e6ed8fed15a22e9477f8ac718a21a2c57dc30b156318345ec499d8a8a04340b890ef015a37dc76783e3190e2aea4bdc8bf0bce130401382ad12f6017487780cb20ad25ee0cc8fdc92c73b848d48ddb1dfe320c05b808f04c22d7a01ccddb19062b1c56880391dfd015634580548f6b016436ececf218919ce05b88c88cd73c8c27844df8ce6240226cc94511fe28cc46a4457928e244c4808b2311ad1096497891106161b7212bcac7235242245688eff1dc2095c6414247958e2e948448fed1dfe3b845988dda83e33564062901e802f005c32f8d8c815f18245f88be081573d7c4224017802e15042a280ab0e2e02bc2aa850f0a223b3c0f88ba521122b447f68e510d1611d474741f183e23e02057c0ab0e2e22ec00b85410a8a02bc297842509b20c6421290cf08ae1824833871712c6091c26f8b7717c2211c55584751cf62e0226fc2a9223d13662a285410a5e46a45688eff21023b82212d189055605ec2628f4f0bd200b2123c2cd1a2a115a121c2ab02f64722057c7171c620c5c149855906fe477c0ed836e815702ac28880170aa6144c28784df09b2154429786a1015e115c4bd8242815f19541028d7f14fa1a0416580af048e021c88140ab802e14bc08880ab0c7a190432a8d2d08ae18241ab8243108e21248f48aab179e319c5bb90c90bee2e4c47388e30ae22382121cd2d20ce1092055c111002e14bc055802b0486419c8678457162a211c5558bcf0cd648645bb8475133a2e02335d06708ae421c212c5f70849115e8ac9042884b2c544238845179e28ec33542438156005c35087b5084a440c1218f59230a435c22b44258902120c77590e9203d090e00b85410a8a04440558ab10f6a419c2978b7704862c544238bcf21f643244228a3b20b634042fa8afb0c12465410286a10c9e3c5c2c1867b22063d6420484250086399a3dac017156202ac2ab8e21051a1ed4341858b1b71388600b811120ce14bc5588b7704862c544238bcf21f643244228a3b0f92182405585450a82416c8ca8d010bea2bec33b8f170c9212042cc8e2107593c5e0889067002e14bc5588b7704862c544238bcf20b61f2410285410d42193c2c18e2108123d648748d589c4301140c385a1072a29247b44afb840a1a843ce8a83186a0ca41654ab1852e33dc2ab8cde8157044400b85450a5e1314912802d16ee02ac1218d2d240e211c5e790c915622ae415291a29563211451d8847179e1bce855905a82231a8438891d10d8902ae26285450a821a846bf82990abe03e405f8111186a42440fd401781561c5c0d686a1002e1954710850f1d9e3944016917d1562394427c865515f60c1c3794e51855217a40fa8181231200ac0e54afb9f3e2bea710c63f0c7a1a8427884ed020e435c64e866f22d5327655d85990856011a402c2ab02f6131407a401781561c5c0d686a106ca00b400b84f90a1e2014183831722fa1bcc558c29f23e91bce5bb906712c61bcc4d6c6091939201600b8ecf0a26143c27c80ab0e2e0d945bb802d035a1a8487783e309c235644b1917d100a45643048c1910762f3c2d38475128120164b190671ca241945bb86091d1e24dc2fb846719c5005e055871706ca2ddc0168b27002e0c1c18d8317063245f44028b270d4213b455890ea802f2c9c055871706ca2ddc30e81ad20ce1a8400b8f1709da26b41fc85831042221440e86070bee2d3471085f29e2f2c9c016917d16ee2012728d06712c641947288e8f1282239c47d893711a24604789c08f1e252d7e00f8b5e9d1f18245bb8e7b9de645fa728cb77121a226448385f711de0ecc4388ee715121fcc29e8a3b0c3e351a402c48108e63ef478e881b18ba20124d6cb270d42193c27884ed21c60654100810d020e26b40238e7b22e62ac24d6c045085626b24b1d06712a6256c8548e50802f2c9c35080171ab1159634587008157258c32a863f01561a842b28009021e32fc59384f7067e143c03084088cd748ac8644565835a258c32a80ab0aca032c335900e8acb419c27c850f0a263b3c270856512aa456449e85c722f513860c284e08acb34b4833922714823f542b28c188cd718fc31e86a109e213b487190c5020e101c55d85e909d619ac338866f005a05f467580f69a5b254c4ad893b125e3f644884963815641f4696833f21223a3c28780ab20fa34b419f806110860c1c76784f9035a1a8483c85830c9e080415f896309ee17a486b8aba9a5b06b483e83071a5a120c9144d2da0fa0c1c747850f09f206b483386a103f6160c83c810f09ee0fe490992271482255449e895b0bee3c5c6965227908e21145e78a3b219243ec57c905aa4270a348f591f4a0fb3a3c76784f9035a1a8487783e31ab2403c2c1864f0402258c2f481811576166c1ca85f520fa251c8ac884112b541f68338609245a3f5472886ab0acb20ec2b28bcf10e2241a728c9451ca224ea4b1d1ef16ee419c304921320fa489c7ea896322fe17dc1d9885d1249489e90990670bee48b24b1cfd512c63062747c1ad164e3a3c9138307245148b630486d7108e21145e78a3b219243ec915cd0120b548a624084731f7a2084655881ca44f3a3c2408b27201e005e5938481002d3a3e59386a11d1e440e0fd8d590b0643a618390799036221440e83b320eb171c5444e8f8d42438c278810709da))) (q (q (ReplayFast.packedGroup 6 0x24bc1858910859f3e84256424788b6117c2db41fb802e194c123886508ba005c329824710ca210c0da86a103f60b3c02e80570c4610941f58cb2884b1a8412381b510860b3c00b865310ca015c26c83eb8716379428d8f9d1d4d0b3e00b865310ca3ebc1f586a10e2214445bd8f9d228e101427a4247848e120c24082ce848f005c2ed80170d4215cc42181b50ca6132c2a282f3135a43bc6ac801b070636642cc85f5084a091c544c4c5244910962978a89098a155c212867e9513337c912842584b61092531c1df03b616e2212ca63084a24c2531cbe1108e21143bb8aab1476452c68a8d0111ed210e0da86a1002e194c0308da308b6117c2db85e32132210a0dac0170b0206d2527cb9319051e9e0768028836b005c3d381b50bb6426403086a1002e194c12b82bf09da13dc767810f00b60efc2db8453149e39444214a4fa3121c5c26083f5236e00a20dac0170bb606b400b86a10f4e42642b9806100be194c2658257057e13b427b8ecf021e33ac02d83bf072616dc22981b5108707ec0c841b58ca60e5427c9067031a032c5278247036a00ac0c0859b0bea074435581cb1076096c3e48bd51716349a0dac4c107ea06d434147a7802e176c00b865313ae1364421801b0f4e0e0c55d8ece848f256c488892f0616091a527c2ad22ed210e350810f10862c9a514cc790dad210e85c884293af120424187f4935b0bcc50189d50b7125ee34885f3162e322a432c48304123eba3fac019003616f23d3c6a109da13c4086916705e515ce10089d689c31c4c45d44d98b7a16dc0f18622859f0b3c00b44c99fee21da22ec48107d50d8614b8b7886af1a446ca42f38b7a2d6c2db40c78bc6194c06342cf8ca60faa15fc45908aa16da12bc5b908ba16f2112c3a71f39039e2778391084e464a063c3c1003216f200bc0170ca21c2c06384c11b75031e06380170a861e9c6cb8331065a0cbc328869d1d3a1c2c37c81e70056486412b845908a6039c0fe850f0a263b3c24184e083cf0a944f240c7802e150c3d381ad1b2e194434e8e9d0e161be406384c503ce116484c81fd89ee043c15f8c150c9d079e198832f060e376c84791cd194e2e941678ee0818f150c0d68d970ca21a7474e870b0df219f42f480eb015a426422c84f7021e305488b40ad86620cbc1838ddb239a329c5d283571905021e14b8bba802f197c6c68087002e130471880c70159065635087f4818f0c6418d83070e2e13048db82f32396096c06385411fda2b445d28eff0d162ac2063c31906360c1c1b0846d000e00146418ad10b9243aa056c0870e2e005c26091b70d42179c8c4867d0052190405685411d0211bc76f40ad89821c5c2f3867d0c821a847e68ede810f021c06380ad002e04440f38d33032a3c9c3018ab509c1065600b8087015a031c0ca81e70bea04448f790670bce0c1c35084c10a1e11bc1d3842b07da3d641d784c90c7e13b429781fc83cf04442f381e70c7a19246fb918f044a21aa0feca41108e2f545e785730b5a21920cac0c7015a021c35080170982179c30e8a2908de0e9c1fb81950051079e2cd8599030a0e9c691419589b218fc31e85e70d4213048f58043008a143c23783a703fa32741f6819509da34c40f390be90cb24ac7ca88e68dcb17245c94573921a236c2e491f089b3463c43584c909060892264c11104021a846fb86e482c7419c4a9895b125e23ac48884c917a23cc2063c087238e005a056c0870402005c2608a630c7a47a2043c163018e0c1c00b84c10bce044404380c909b21a2c4d68a4109f221140568a3b067e17dc35682cd156a2c8a26cc93112262404476835785a207ac43240c992a6256c90e88eb22f21e142e48a4e810f044400b85e702c6031c18384c10996136412390670ae626b427c80ad067e032484883570412043c55a9209010d02b62a28153015915ce4a389311226240446b82cf85a228ca123c95b117224bc48888ff11aa091c0dd82cf0f0228748ba8edb226913662608027055a43dc19f806109b1058e00b857302c613044ce8029018e0ca419583070bce419c544897b12aa24c448088ed0bee181c42e497b805229044228a3b0bee1f1c27c897b0a8211b41fa857708aa04a42774a8992a6256c5d288eb08da17241fa83af151125ee3458ddb15a22b1c641860910bb172442e4573917e005a26cc4c10bda009c52d82ad1d0215cc7a74247925e0c2c26c41f19aee29020b1c6a109821c4428886c505d63e742378e66818f005c26085e7022225ec0b18029235e031c0308e810ace156c5938b22818f058c4bd8111002e179c0f880c7190e091a0f8c6a1197e309432a86a103e1058e4bd8111002e179c35084c1133a058c02e80c906ae120c104810f010e4824164435786ae115e2c1805886af0164265839f0b322aec2fa8ecf218a180c297840f06ae24c44ad842592020b4422b4357a0ce0d5c2128847108a2aac51d8d470d56049c68a88a90fc934566288d0111de3acc4614c519d3e24120b1c017098226744bd8111018e091c8778163182b160c02d49839a6647f20b1cc511305031e2f386a10982151408690ef018e058c73e867d0ad615cc4198c15074e414c1f6499d8caa3a624bdc111002e179c350897b133a32fc591cdf71b320e7c02c499d8982179c45f899d02231444088499d933a2c8c643d0ef1bee) (ReplayFast.packedGroup 6 0xfc21a5c58500b10b8e6ae88fe81df196471040d5994e196477f40838516094a03dc69d08f6150c28684ed07f21464041807b01de150c06a808322761c3c34e847b0a1a13b4515831d021e3b4437f913d08b2188424c84a103be12e416182db16a5035634e847b0a86143427683f90a32020c03d80d501df24e44a8895701bf1a3430385f71e7d0356518869d08f6150c28684ed07f2146404180df09ca321c06a89370c0e17dc4f0897081ab020c2a1851901be139464382010d3a11ec28684ed07f201ec24384cb110a0b8c06a8fcb1e82446a06ad08d1f6a0404412882b105a28ec3ff8c67138229bc86480d51aba1a3460c86a91a55035645888d10ba217dc3ac8d5d016e049c3f284670c6a36ec1a5817f01de0352442c0830a86146406f84e5190e1a745158a830402041c086810f08f61434276848709961b74023840f0806221432c8fcb065a3dd2442c101104a20ac51d87b31382432444285cb1e8a357416987e50561321e4a9893b125e43ec46a85cb138220ac5b7449b8af612e409440df88f601ec2a1850d0d3a28ac276810d01be258464380831a6e126c49288f514b33e1c379ca3d2155126e23d807b0a86143434e8a2b09da043406f8c8701061bca06fc659040a3f2c196845922322d6c1288a5904b20adc06f84b909351bce4b08d370b96198c412882b1476270437990c89a6f1a3449588fb0bee0b440dc4c878a86146404190768ddb17143764c7b9326011c36481d30b35278634689e0975b0a847b14a31810644ea376c5d1126d15ce69d86c48ac31a340dc40838cae11ec34e85430106143428c84ed09b3160415f8cad0b3234cc64e41019f6a1992054c58500ad020e28680e50d3a195c23d85810c9e177c2e1854309b201ec27684f1010642d48518f0709321c0c080860500ae10140238f01097202a40c2859f0bea247c51886608a9723ac5c9892e81cb164407245198e0e458a26cc5430b02143434e865708f6193c100820921c613c47838499020e2eb2249c6570b0a136210ecd370cc1082e0b78c7a815b062c80e407b80f602b425d847b2025031e1dd83ec80f71bb40568c870ca211ec34e84930b02176c327856100f60e8c1058da317fe42bc1e080830b7a017406381908417152c2a683c080f711ec55d859d0a320874250807b0415158634e865108f602b42c0864f0bb647542b982090fea0e8c55d85991b3214646bf84a11a6602a2249c0ad0ca211ec34e85610b02176c0d083a30c9e124c81480830fe91586056865108f61a742b085810bb62aec2cc867f0a321c1425086030856411a445c38b1115368e30c918c8ac302b4643865108f61a742c085db0342193c2b98abb0cfe12fc1048d990a321584374802b203a0ae42a6818b242d1bb634e847b015a19443768299052e0a342c085db1bd2368c3fa46ed8d3a11ec05686511ca200ac2c085db177e37a43fa867f074636643768de49cef0ccc7d14e51815a12fc0d04e2d831a3f72714d00b0df9388619987029bef09c44604de58ac206040e581d10b41158623d856094a72f3c89246ed8a961534376836f0312093c128820714a536ee5bb8bc111cd36e612e82d1182642aa6bfc4bf2449356634691129a63022427c849c94d3485c5ad91fe815b1c2c05649758136127a0fec4bf08f63ccc05282a51e9612fc152897501ca1a0a075c5a9118d02b6328847b0d3a02b42a583e70df211640fe80ea903712fc4e540eb815a152c8b18c870ca21a7437c8605212a3a9417e91850cfa19fc25d8db8815b321c328869d01d6188437c86fb0a5e1534766881b097e272c55c8cd10159206e3288ca715a2001c0028ee1016e39944fc881a89d308ec5348ff889b724ac464892511be16a448243c38b1a0392075cc870ca211ec34e80eb0df21bec1978cd1212a0f0c25f8681157234c412d88f1011238b4490849909f2451410c43c38a5e0cbc199865113f242f2075c6510d3a079437e84e9097e34c404d867d1b8211ec1e180eb0932136c571805889d319444fc869d0ca211ec6bf864f190e017430281e516b6356466886fd14a60f0c2748205148e093c84a8db9852e2ddc6024da38746366433d900489d31a74328847b0c9e1bf4297847b217a080402c8ae3074613a426d84a11c520b1a6bfc05d0c0a07945ad84571ab343bc328869d0dfa14bc4fc8d5919ee42f26acc65113f2321c66890950d3a1bf42978b77217a01446024d3188f619f4075849e9a5b1a742a58a809a47194468ac005000e16042ed87f499670c947d149f98bce27e2643c50d096e150c6cb8ef510bd2d4e73b80a88b530ecc2d4826b16a53146386869d0a9a0c9c1f343c187820bca612c9db1b32061c02283ac889b1c442264c05922a237449089eb11e12f4648b85d511b92c9e15f838b05e52c8e6288926962f006c00c8059156b188c2dd4a63836a11741988d9690e70a944394865865e3e8a421c5db002d139e1978e3c89b318641df85b688bb005c2ed81b51b2e1a8400b85430e162a041978007000a194c2c087f4836b005c2c081b4884b2f5490542bda062015a0fdc68b180a1b520dac1b50a8a005c2ed81b50d42005c3298247135a07ec32684e683f7005c32981b5048e26b486d90ef14c60bcc0fd801b07161c5c15e837d0ab219f215ec0170ca607ec3508f9f0a1e13d415e864e87d7)) (q (ReplayFast.packedGroup 6 0x1a7432b85811f2a368a049c07b0d3a024c12d833b0e1e1a9431084570852405432c81ff1fd10cee134828104ea195c76688f1118e3ebc48140938e1e01ec2fb86a5212a06e433282cd05a60b44412882b1046246444e8ecd209e23c450e8a3b18ce2a9409f82ff0e6a2d1c3a48ca90c16392415c85d311ba060c049914908ad024e0588fe31706240c1ca80b70126123a15cc95d087e18aa0a5c971104a28ec3f48823154a20ac6338a1d0b8a0ae47558571029640fa17fc5fd1dc90ae673a8979147a39a2062c1ef0d1a158c19d843b0e1e01ec26586eb018a24ac45085f712e2209451d87ff183234ac283850505fd03160f7833b0876158c02f869d10aa096c13a826904fe15ac32c832d040a094c65f80c5057220ec533866112e2170c4b688e7182a2eb215cc69d197e306427c82b88ad717dc346890d0b8a15aa42ac0190676017c0f787b50cc91bae3468941124e259c2fb856b8c0e225c4b88825105628ec6338f748ac707bc19d85430c323f2c02f870f0dd613e42b58563187a096c7da8f4f10aa24143ac8bf3004e249242ac26912d2009c3ac89068dd7006419d805f0dd520ce7348bc08f6b209451d8c1909f21bae87382b8867700642a1869d0676188471083e393322b4219dc1ef00320cec198810d072220ec53386610b860f8a1c8c10d0a861a746ae8c19059a13e47c0864d09e10cee387807b2112035474e8ac685770c7476886fd07221bfa0f7c01903de0aec19d466b8662043473e91d686770cec7e643918c7e1164276850f1dbd0cee2a1869d0cae34b45d386fc8577150c19d91d3224503be2a1869d01de1bf42888c4508b2413415d8b7a86770cec28880190a861a7469691d3000a2dec76184ef139a0e4219dc5430d3a03bc37e851102b2418c4e6883283df1c1c7e68707124200640f787070a861a741968fcb040a186442a8ba483df1c1c387892f0032244413486651056319c19d86050dd618645d2810d03de0f8e2a186570e0e1a7433584d907c613da0f7c5c30a861c1c5d2810d0d3a32fc05486570e1e177c072866b0a960f8c2fa90b303dd0cee383870f125e244413486651046265432b85430d3a2fe438140198d3a150c00c89910f6a0cec48f49918cb20ccc37e433b8032150c34e885d06761a9403d87b508ae0c9437e863f0d1a24742e28aff0bee150c34e8a3b0ffe30648568d2a9033171457f904f1d091ed603d833b0d3a150c00c832f0dfa190416182cd0f6a250c34684751d2635723dac0190a860cbc34e86fd0c820b0c65f881905ba1ed240cc0190676150c197869d0dfa1904161865910ba20642e282cd11472c046ae4819921a24ac34685f704d22d4a19dc33b1032248242ec6570c361be240cc543188a186c891433b8032150c34e832f0dfa03bc4ab85430d3a139c7e640ef8c7e150c288833a803301ec383870f1962006440c80ef1b1a2484214c91d0b8a19844128a3b202e3572077c69d0a8603bc0f183330cb20174030842890331a742a1801901de078c30283330cb232c4383870f00ba081465f887f0596228c12d8f6f103225444ab892d11fa23a434685f710b92066371807b10322504493896711ee445447146e39dde254a00cc019123e006438389570d1a1c3c496807b12861b8c753900a8dc71a341008db311fa20ec8554019996201ec383870f0032115e79f8f06803301ec387870719623c1c34e80190dc60cbc65f8457143226444b088189433424485949918e0e32c400c860512a626444b84019865e1a742a187030c8218fc3838cbf200e0b0c00c8a19006a075c301842b09d9286631e91e28033150c34e801914321b72803c32f0d3a32fc8034a1983a628625a9cb530371402e6ae8b53859a2d4a803c32f0d3a150c381864100b21b7480c8a189e0f25144848941124e259c34685f704d2198c44b86071c7b20944158e75147627048908e689963017403085430d3a195c273861b1c7a0784783454d8cb21a742a68cb0990f0e544204c438bc62dfa5ffc00517fe310c0028c87081140163ec84b09fef023c10c4fcd9332254a158c00705613ef61318f929f5f0cd40414fa5813230527cad09922113c8e0ff82891ec643fc3248f229f031a74086833105893dfe1348f929eeb39a43154c079f0e26462e289908f0b301c3c24f6983060a841154eab9c363aac315408383fe020a7afc65712ee06347ac8ffd13b13d660c6901c810703040414f4b84d2240a7a0c5d10ba6238278bc39713413c1e78b8f069e7f24744908e979d2e25c2791d06109e132b66568c9c96930b445a4496984d225a2214c1ff114609642418428914707fc12888a304b13c766f389a09e2f00242c285c109020e2c6214f078b023e92512c5db0b020bca4f8cddb144a320a158c00500362d3c4f882b09deb299c5e54edb8cb2426a753cdb310753a96330891d0b96245a4ccc99912e13a7e03d89189d3b3a5c5e54e99a15e3662747c933150e250273dc0d9111939460c68f8e88ab115427b4e21821a0cc473e87029bd300d47bf4de591aa23fc488827b16ad25964b2896111f936ee1999006998f44e466388c280f7382403d4d378302070a5e2c5dd0b022aea22ac4551789329e75181590e0528461538a10990f010c202910696a71a7450c4a319a0a3572515c581095527865ab88ee910b0eec1c945198052) (ReplayFast.packedGroup 6 0x25d2363c94f1df239fa1dbc3b7129d1a7625b8c648d0b0614023456b875212ec69c84a288971ddc57a894685d31a6c36186c105d22e321dcc2d121150afe15f8408817702ec6da439ba342112a1b9c94722b2123a1acc581150a25dc19089d481c30eec1cf83f081bb011c4c98ce0817b02f406e80470d9e02f4153802706e60d6407082a70d8d02f605e82a7014205d46924373817a0a9c01385eb15ba07fc1908f651ec50dbe1538027116d0d66153802706b2026434243598bd6009c153839b097a02f40c18add170a2bac1b9835906dd0e6e05e802715a9092e1d383f681c302642f58add182a07fc5d640dd82fe07d42f58b84817b17ac05e40038032000a05ec2a701ba02f4060802715b9037605e82a7004e1a1405e80e1054e009c04c80a101ba449c12583f3077230d406581f3243d092e893839b1dee011c0fa824a817b038415380270bca1a7405e8c35077a15ac1f9839f224d02f62f282a7004e038405e815d02de015c67483bb01420fd41f9842d0e6b3bdc87880468d3b062c0f981c881c31a7407082a7030608cc375cef70d9f0e9c5c146c7804e1a1234ec027054e0384342d0ff0bd62b72125c66b03920ddc12581988cd7018402e81f30392280c1bb456b854e009c67483f507e605d42168ef72042011a2b1c0090195157e323864319aa06345cc45438b0217742cc451788a6117c2be450b814e010425b8f37094612741d1847f1039124e2f384bb1ea5115e05382a5097e3e2407d445584ca273a226c60712a90f8e23b894e87bb1c4436186c10a4a279a1dbc1b512450e462f682a31f910d5e3268dce867709cc16884fd15290bf6139830b042e2f546ef42cf826e264a073c30b0d0a4162029c05301ce06f44ab40e780a614bc00c85410a8a039c0de895b122225145f084751426211c4118aab0cc225c43328ba91bde174c4a9826311aa0ebc47582fd11fd039e00c8e0901ce24ec3d1895a81e7050c11c40e78e2a144466240538a5e0064079800301ce2564487895712a2481c4238aab179e3cc447480530b8e24e42a08e09128611d45d488d30986009c740855b23a63632029c0190a5e014a073c0f301cd0ae62e28d9c81cf14bc00c82b90b8a24344aa892b01ce481a029c9590ad225443038052857314bc00c86611046284c903887a81e703cc4ab8911125e09a400c895b061618248338bd881e703cc48f82b90b86160419d85d30ba215042a2852f00f62f844238aab14ce0d5c07388db0cca25847da82cf075e0bf21abca6715562b1c59188df124a19940c5802704b62aa44b042b98572247a17ec5810bbe0a847b1864105e50ae62978be700f503ce2c0833b0a5e00648e9855f0aae156c2a991e501e60bf42e1852f12c2174c2e882b90f06258458142b98a5e00648ac88ed127a19944118aa5095a46ac1d786c681e714bc00c82fd12c2198c4118aa5132a284c41587b318ce209453a8a1d0a5e00642658be1128e22f4489893122b2240425691ab1bc636c407985f900661f9c4cf87ab0a7e25fc1d8839881e703cc15c8eaa81e714bc25684af0162006445e85a3099611244bf87410fbe1eb41db8f170a7e123c2858089082e03cc00e83dc86771a6423d8cd10a2e155c8018dfd075640a4072810718f50bf64a1895905770d5c5f040e79dea211a03dc92300330aec34e80190a861c2c03d80171a5a2174531833b01cd0aee34e80190ca2150c385807b002e34b46288ae71449039e00c8d9700f6298c34e85430e16005c42e8e8b0d3a006432885430e1601ec00b8d2d14c611342ed89fd0b02136407384c109ee143c7678481075a2aea0f7c26711a503be0c2859a818b30d45a789f08127177c7384019812601ec4a180c5003203bc4ab8d2d03dd03be696854301de448a00cc09300f6250c062870712ae00640f7c9510c0e11d434685f70e8a200441d90990575006604980c50a861a7432b86190e0629fc0f780c509261c3c32b869d0a86186438190c10126006484c881f021e115481141ef8bbe024c387892d121e23a432b869d0a86031430c8703060e1c1c4ab868d0bee01ec21d8943116a099423a8c1b18a61e04283850514bd031604980191efa0314335891e818b024c48f807b0126250c23a80930e0e255c00c8f7d239e0e42049c1ef00f6024c06282fd1a5a206448e42fd818a115c00c809305fa0f8a2a6c8c70d9e23c21f1c69d07c618fc2a69093122915362a1869d000e2ffa22bc2fd0d3a006432b80c507c724547808ecc85fb07bc062809300320bf419dc54d1d990bf603d89191d3a240a062c01903de024c06242bb8d1a150c34e90f8818b031434e8543085219ac03d83e305fa0aec3528f071d2e24aa17ec5430cd603141f1843b0d3a10a417e833a8853196419686fc86771994134856a85fb19ac3da40c58cd6150c34e86571a5a1be437e80d5000e0014302831d10622f2c2fb882b18ce16044d685c30bbe293a049c0c50e1e024c48a414b91be0a0c4644093818a1c3c03d81ef0d4a00642a180930296096c140827f06760bf422b842903fe158c41d8a6712e2234447390ff1f4a3d8a2b1c6a50e1e01ec22b854305fa1a7402f8c1911ba13e4791433b81261c3c2a1869d0cae368c4638f5f11b9052e00c81ef018a024c21d85f70d4a42543878e9f03720b44478833b123a181c0a5433b8a86)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x140038b4f00723df400a829b155220ac4e08183038e170c2ef8ad10bd62a1c8d441ad92e220ac4e085c51699065601c8f7d000e00140d688210d220cf45688add0a6606543f1433d800e001419e86cd00362d3c2f28ab4835b0cf42f580391efa2aa44118a131056319c4128a750d161b34003800500362d3c5e585330fc6382400581ad03d2188c30485bb18661714568433d80723df4003800500362d3c19e85ed12ee177c2c08eff0b7616f43028aaf094e376a0cac715032a3b322f6c03915523df222ecb0f15510cf68d48ad100723df4554882b13820b662e58b6c835b001c0028015169e072412d829b054e376c5a18ee0833b006434a88ae8073001c00281ad10421c440ce8fed05b22b1c61a80391bb627b477f830b002a42944578851108e2f5410b8ee1098a0a9407b8d2f13fa02944b191a8835b06747f682d9158e30d401c8ddb13da3bfc1858005000e006c34581ad1906099419e8aeb15622b4219ecc350072376c4f68eff05b22b1c0d68c8304ca06747f6830b0b86176c2f38ad1148a46a20d6c0391bb60b640038005002a0a8c2f49216807306747f682d9158e001c0028799002a30d401c8711174a06b42f68eff07720bf40448ee1055a131407b41ad833a3fb401c8711174a1a2c16c8ac7000a001c61a8b4f190607ac13887eb035a0c2c63c8a40835b1a2c4148f110caa096430483070dae36445134039833a3fb416c8ac7000a001c61a8b4f0cf6320c01c88290caa0cf430482991dc211743f58f1104b20c1c42886d70db61f8c345852f035a208222ec8290532195413881eb108e21343e487270fd63c4412c8307144e0d3441082cd0d361b1469484f9164a002a01cc2d9158e19ec6418271033a3fb401c8bcd115d00e60028007041a19ec01c819d1fda18243378ee1098a19f44d4845d0fd500e60ce8fed05b208d4641865315a2172401c467b833a3fb42f68eff0cf6194c568860d0cde3b842f48a5a8cf717b477f820d033a3fb40028007002a30d4304866f1dc20ab440d84c520ad19be0ce8fed05b22b1c18587d1037517b60ce82d9052e0cf20cec019115e067426085ed1a462b422f6d1a908f2171c1d98be2833b1c2c32882d9000e00140ce87ef0bda376c15186808bdb19440038005002a30d410685ed1dc20ab440d90568bdb2b1c2f6869f1d9917b600c88af08f21944340867d052e170c2f685e31dfe46a456880b7076612c43eb87db1382324454d8bf724150676002800701aa00140038c7b15a2172416c8ac703d61c2c32882650cde02dc7708ab91bb6067476b87eb060e2da43028454833b17240ce466f98f62b4416c8ac704ca17243c2823c885f29bc3ec80d9095e0594297842e85b319bc16c8c7b0ca228dc56885e70bd238c477891a91906305477f42d98cde1c5c0028007003600547f682d923121a1c770825b05520a4c14f8c831dfe376c05b867d0ca62b442d491a9047a0fcc3c08787072a28743ec8a4910c62e6c00542d99fda19bc38b8005000e006c5cf86090cf6096c15482930556320c77f8ee1016e0b648d485a9144a2b422d3c8630a66364a16cc5c31afa2b4416c85a6973f194c65f8ad11fda00140038963162e26a43f14b1788f233124b1cad1000a001c005801708ea338233dc7170d0119be00380050036258c337867b1fda2894676467b92c619ec3378007000a12dc0058475098246a42628ee1186a2d3c6228eff1a2a2b441d98b9f16b1258e0038005096e002c26084c50e2e30d45a78b1718a2258a58bc007000a3fb458b8ced800e001425b800b08ea13048d48ad1002e33864578cc58d2614cc40b49638ca228d41b28962997f179c8d44cb18d2231ba63dc007000a006c3298a2498a30a4c622c323049d035606a87ea982b16a477047f784361fdc3eb433d800e001432a90ed040a0cf21dcc30b04ba0ee2603c1eb08a92ffe249886e979b14cc5e64be79ed614840eb8b7497b7148424e4aa9800e001400a8b4f0cca198412d85c317b62b1c13f82750fde2aa46ed4bdb8cc22f6c4b88ad097b7170c12d8007000a005461a8b4f17b61fbc0e38eb11d2a376c1318fbf10512f6e00380051b3609b46ed88290cb63faa5e5cb4f182e1b5456886050b752e9e25a85211ba12e6e70487e2894f208c4ca8a130d222094131823d1836129c36a4b85800a001c18588290cb619545688c071ef92d4e0da892096172e6c332442d885a10cc2bd42c78972373a160c2c70c8e0b0254fc51f153d2c060ff8f6295ff09c45ed4aeb8ca616046c48ae79e7216f256ec60d161625c2557c6410c7a0a6c7b144eb8caa46240bd824300be13aa54ace8100be356c0bec5750afa04d40be4a918caa2a4253fc655052e337a52fc717098246da51fca3f0cc5293e23e83a3094200d42cf4a19915a006445e49f18d1e244c00c890a93ab1a7c91149cf886a274a4d4c0e522e126660af80f892eb12dc71249619242298c4a640a981520d2c02d8f8a916f14cc6f7487ba2b200643f3485589fa246a418c3070586207e8888922903b43f411f481992160c2c49447e788ea33b23efc92f09fa249a3dcc8c711ba413c3dc47b59352036a032c18900c91eb68a28d748ae71a6c2908572882b1a2c3e386af082a046c0e247ab955e0c2c212c425108d1e8e3508af28f07444436b4749a252011a367c4bf08fe) (q (ReplayFast.packedGroup 6 0x12d443d4bcb89821a0a22ec83b0fd211725d2c2671c812e7e47c88f3120223bc47b853309fa32021e8c3d115452e6e1478a50970b12fc15280a501ed056616482c302b20cfa5b5c60d1da92d3e4238c169687327c3e94ad186620cbc0024ac78caa33da55fce17119d04be1628cd7025e011a55ac4b714ba12746e7809d813a015a270c017128225245d084f909c240d23d1c50d0f452aa68338b1480a319540ff828d0f3a01740ae819300a12a4e2c08adf0b3610d47924a6da276247a1adc35b1fc929a67ee805d14d1297679b8fda813f027c02b4a458b3616640c283ab008d28e60538523093911fe23f847d00ad289e2c085dd048e0bca02dc5df00b527b6355895a92c7325427e8b6a915f057c7a7431b86360b0a3fac31b00091d2617780a1205d120e2dc82570c451206241848100ad016e2c08f6280b3016c3a484351705015e02b80588e930a6c6aa8ef70e91016e2ef86410406192c3fa83a31705016602d8059000922ae0bd84c3142121de4a384fd129d20a64a184fd12952086299894c90371c544e9837a8fdf10645e047eb8e1a28023f1c70f19651f5625a8dd08fa3327c42247a5814a12e45ed479988ee314a3c2c8510f0327dc431433386660cd472880048db71e9441a467b8542009c2f58183175a470c56f864104060e7c3fa466f8bd62a3a31cc479183d185e34d82e91326149c17586c48bdb3b5448945bf8baa1d9c5514567853e1c5c34344c98bce2ffc1d4849313f23c7c1fb85671bd6128c3248c62894f10cc55e4411911a224445a8d1911490cf686086fb08be1bf2031c435093100e649f89091a361a4c30685a680371c4400540158932127421a85be80170b9c34d86c30d8a264c09789ba800f362c1c685bc800b0014003801b002a320c0058ad105ca3fb403186570cde160443b84c90c0a177401c88210d2e1044563833d1056319c5c985f516ea1c1c2908b8d0a4a1b0c1d6915e8823001c002803910420b947f682b18d2e214a01cc00b15a2001c1728fed0cae001400d8581099217748d488770c0a19bc00c88af169e1a540318015190600e47be8799186a2aa42fb82b11f5606e44158823024e10642328c67154a2e4c4cf8ac712fe11e429a84af017202d44148ee105223112172c0391efa2aa44118a13000a2d3c0038c3500162b4417280391efa2aa4366800b15a2104430485ed0cb6129c77f45ed80162b442c090da894f00e42538f7c89af14142fd87c688bb0bfc4cf441180723df455488231426323420886cd0c4510466ed8007060e2b1c76682db1cb2002c56884111472190c1614411800e376c1838ac71d9a0b6c72c8d4285cb1a4430482e4867b00e43328f7c85cb1b5c3f58307061620a4788865b04b108860478f48832b2a4c30b8638801700e47be801519061734330882b1382002c7f68015190600e44558f7c80c7005464180391efa30d40038b4f000a09fc0318ac6818b181c372400b800e0014062800b003222bc23b8015190600e47be85cd194219820a3c6611eb6209206ac82b13823d9a062c0391efa03145d28aa90bda2092062c015190600e47be85cd018a2b1c13f86691056270479840c5800e00141108697002a320c01c8f7d186a1c243038b4110520c8c7bd406384b609b46228828802b051c19e8fed000e001401c8f7d0cca03544118995002a0b940ca8ed7158d00560a38007000a018c005833d1fda006445780391efa376c0c180c51dfe005431e86410cae1af45688ee108f202dc0fc8a6d235107e62e58abf0fa900565a78007000a006c0ce8ad100723df4554882b138200542f588712351005641180c51dfe376c0c18147000e00141728015169e071c1508f731dc106762ef85810b79031619e8fed033603120a3c33d1fda0654563819b00723df4003800504d209d4062882881ff07440fc4063867a3fb40038005003222bc03184fd10421a5c38384f90db6376c36282e70fd5018e19e8fed000e001406a8007000a1fac00380631cb2376c0ca8ac700723df413480ff067a3fb400c88af08ee00145de8665011220944118aa51eb6208417390a717523b82031c33d1fda00644578695067a3fb40ca8ac7003222bc172847700c503fe19e8fed000e001406a80391efa065456382690cca20bc3938825067a3fb400c88af08ee2ef41728147069e04740a2819d067a3fb400c88af000e00143cc841101fe2682208c33d1fda006429888ae833b0cf40ce8fec828f0cf47f68019115e1a5419e8fed003222bc23b80391efa06545638269177a048c332882508ba0b9400380050f3219ec29880ff88ee287424587dd0822135c07f814714b919ee1348bbd0246199441189950f323b5c03a445d867a3fb400c88af08ee00e47be868f08b90b96183833d1fda006400380050cf6208434b86db05ca3b32062c65901891b6e19e8fed003222bc34a833d1fda065456380391efa09d400c88af08f23e4233dc0391efa2aa4412833d1fda17b600c8ec5115d0b9600380051bb63964165811305ca0b0a19ec195158e30d40038b4f000a17b4414833d060e093c3f582891e22376c12c865b15a218345c245ed832a2b1c185833d901a17b20cac0391efa30d45a781951fda006468b88af1dfe11e419e8ddb04c60674561866f80723df4003800500362d3c2e185c515a2160432b85bc867b) (ReplayFast.packedGroup 6 0x1ed4246407f803201fa602d09518092aa63668aa88d9f17143674ab588fe2ad2653c15b194d148e2e48d58857b11fc291410982120af2691c48121c5261e0ff8d22840f11f46e74103930e044a02bc10300ad04260848056812f025c02b409b8136015a04cc09900ad043e0878056810b021402b4113840e015a040c08100ad0026004811293df23ac4f7893a9de323344678dd711a93bbe4728ea989fa238a710c8d511d629c449d485590aa30626fcc4fd123136163ef89289af311fc3ea4d0d8a6a02e46da4cd18a66300a01cc03912812eae47f894512222eac46a4c85811232525cbcab112911e1e3f3894d12221b9c46a8787016e14cc5cb4c81918e23c4481891b09fa2e821f5c3eb12b5116622c88ee98ff05941aa40f7811202c407b470d8e1a36121a4c349125d2e065c0913f095e2c4c05b88ca8a47148c55a48899112232446f826b120919e62bb86790af5316677c8c5912b6244c4a38931129e235c05b888909fa08fc6fc86aa98b3316430686d7108a212451d8c6718fe1724372854b125237144934c7f91d6238c6e288e498b3254c486892b128240d47288c808e033be414f828d103e248c490870110ab215448c4b85a06a2502380d0c70e0107761c081dd06f529a62e488e49357095c5344999963a2342367c5c90b8e23a47968938820b041402b442d88ea26ac332436b88ea295a107c47518b21992063c39f018d069e0bd84c30aed01de3678ef705da19641288a8d06d6076c7e38c53041e3f9c0d386ff085a190c3228ea316b6445c03b822e8d9f1964128837903b608ac0d38fd2826b10dc1bd8379026a074402341dd83ba3f4a275c0590125115e29991b110a1090e1d98479193e46fa101c5790afe151c2384151855605ec121899909d5032e05282a5097e00b422b8c09170a054436780cb04060eac6e68c7f045d1b3e5c282a5097e30240a886cf0195309634784771d26375a5efc26520112ade34f887f065a1c2c1f38d0d0a92151c5ad474b8d261d2a4ebc25d0e4126b62ed8d791085222e18e837a9087194c4fe91a70bb612fc55b8c249027194c75447219bbe0b44390477b82c226b20fec2a308f607f425f80a51e6619048538bdf045d01e603c80568dbb204c46288ef04e6241222cc8f3061624021a5d1710a1a41b215fc4bf055a1dea008c511002106d63298f2081530a5c3bd40118e2200440048cd1002e194c34c86c10bb616048b08993057e1162008ccd1002e02a40088653003206d434c85db06963214710434b99a2005c00885db01520d2a22cccd1002e176c1a5c6530d32275c27a812d0e222dea054c58500ad004666880170ca6006405486dd002102a666888428023004444580a9057d004622c8623002201741a58b2699a31c446684ee5826e074c11482fa9dc31a444984ecb8d222402088cecb0032425c08890669dbf3e8c6294ecb9d963a72768c3e71502217419880049d3b1a3474e4ecb9d623ec2762ce95197a1804787407f840a0cb421486fb08be3a8c7bd8c3b05960bac03f81129d872ddc7654eb18e22185a0f0c1e1032d3a9e77988de9d3f168c47989011b96485236dc6db09a937de74f88c91bee230a74fce9f04ee09cc46f4e9f91e609f446c4e9d8d2a25325e4cbc911a13a664718ef312813a5e2468a230ed1380e6bb86d69027204c8c188f2804b380c0124e958d363e6a1fec3fd1f3134a625b8d290d013a4629289d29d17239423b88e29cb311e472c89349cff11e44854e7d88f2253a72cc8e5119e242c2d4894898d71bec0b08c6a87c70f8c4a34e518a662522710c9d70c9d129e25386c080e71a7c328870d00e5376e16d88dc8dbb101402b412f886e00d409740ab91b209ec4608d711ade096c0bd8e210e2a23ac6ed88dd1a860b34055865b0db939062998adc8dbb239c05fc5c5114502ae46c8d7104b635bc13d8e210e2a23ac38788ed11ba376c460820502f6350c16680ab05ba0b7c65d8fc5017e0b2c0898d5d106a284c5f0852f0dba015a055c6a111ca02ac5704d43840a0ddc6a1804105820b0c31d86a119763f1405f81129a8708147e38d4304a13886460817b1bb60dfc1bd81e91bb6073c0fb8ec91f8e388447686591f5a1bea710c2cd1bb6237410282e10cea23ac473868b0b8a18348424ddb862e2372107c659041e3c046ed4e1782f6130c2bf4ae795ce16da6fec2f11bc71c543654ddb8a8e00126dbc61711e1296e3888a5a81c70aac0714d8d875e36326d1c0b70b4d366e3298c4300561c5c6c94b5380322d4a6c9c5810546060c04981cb03a2364a6cbc76517d116fe13e801f0b7d364e0c18e909b1b18146c449b58b02060c04989930d7626d21eec71107ba345c17c899296ff17a45bf4d7d8406015a41cc307107134b669682f705f2264c6924d2d8d2e1c1c68b4d238142348a692cb8d16e9348e145822c9a2f1b0c3628601171903be30080ee9a2b064461a4c538a8e314a612c5811b32194c33f82af1b6e2bac61283bf215d33de2ea8b9299db0a9426281a099c3085c4844cd789821c2c4998b17128d331631e864123d132fe83786d699071a141154c7b8e2e28d2631c37b070207740fb4c538a920012104c20900ad314622d815f0009030e06180568f7b40143de4c45852a3fea61ac2571d3216f260ac71121e92fde389861712452f8e1558d2e979b))) (q (q (ReplayFast.packedGroup 6 0x23c43bb91d881a313f448d801912460d0c478889d168a240a02ac0d11232005c48d80eb0bce015427e89210e22130456d91870cfa248c32a881f177101560ec891500aa231c07585e7123a3c842609187124618341a38a911206207c5d28782868f03ac26085e7230e248c48e8055118e034400b891b123223c40f3cb25135e2daa0ecc05501d6179c06880171232130456d91870ace38c44908c811245015607585e7231203ac45f8903122a015446e8265123a131c2f38f21230e0d1a075c1d901d6245448b80d1002e246c48c891d03ce13f449087b90e85079e48b80d1002e246c48c891d08a215340f382cd1bae24843dccd2d0fb5079e0ec845103fe0a340758915122e034448c8017123611dc48e822d208a022446e87b9118e079c3edcb1712451ee674b8be88a9b076432a80eb122a245c41d87650f72248c38581e716fe15323dcc8351426034400b891b16d624722a6c8c717d22372228cf2103b203ac48a80d11232005c48d891d11e21d0c4908af9107620d43bb8a1323b2231c87a870b16d6248a0ecc91d01d6076402a88dd122e034400b824312350d1e57d892283b303ac48a8903118e099c48b80d1123200ac48e8017123611dc87e83b30b5212c446e87d30fb6486453a8757192223c42a681bb011e0d1c56640eb8e2e07640759189055613142f489c30d0103ae481891d122e0ecc1a180d11232005c48d8477118e00ac5ac80eb0fa6486453a8f3e83b3247448b83b301a2246400b891b08ee19541498451116e15c425889230a5e02c419181d92215114648e89170b8e31da075c917118e237400f83b30b8e22741358f5d16b21ee43a687d71baa0c5462340d181a22ba448e84b701d61c2c491860d0e22248448a8cbf11ba07ac2e48c0518661324529880a81d7247465f88dd01a212dc2e48d8114fa03ac49189cf0c0e3012075c0d1096e29f448e8cbf11ba172448a860d08a23012068ccbf11ba03ac48a890304ca034448e85c9096e132448b80cb118e007c55191ed0ec103ae068891d197e23742e4829f01d62ffc48b84b710be159c49189a90c1a246c72c8c4c81a3247465f88dd120623c40688923240a245407588c70e2e27e42d4891681d732fc25f82ab17fe00b40a88e3481a31c2c65f88dd123a172407580d10c0e0cdc60240eb93f2245c65f88dd120603ac48e49f9892627e2651c923120622746514cbf95ea34a415688c70552245448e89030bd23c8425b91871246207c3068cbe9a5334a45ff8917123a2bd4790870b0e2e248c30687831e06211a694c5e9096e1a1a651c915168b207c4eb4af5896e29fa540cb0121fe27a62c1809e93cb43f411e49cf8e16194434b8d28938700b40a849918e22148425b863f0c76126436289cf0d81217625f868280ab217448d891d1386015449085e914b5015626282ad0d4a264448c84fd00a9270e15689e480ab248c3068a7f19be207c662901700a9264649084c5122a0ab444e885f124629fc6bf8903198a23c423c915290bb227400c801703fa248c25f88f10ef22454008892112ea022453f83b912051de62f4918883fb07f400b4743802e247419b87430e222b1a3a1c9231ac2246c46e88f11232195438890f5118e1d0c48b85e713851d0e2e481eb0c1a11dc3bc874318ce270431983c917f51de604784771c55114632a83430e22148487a84b70d0219f44fc8d290c8a12645ed859107561b2c09b8fa908e2017c2288e188deb05ec148837e866f1a5c42982fb8e0e1a5c79089150ef2247c09982fb18a60cdc236846f1d9a34b437a891d0cae17742c086fd157a054c3008b8d0d8a15e48ce82cd096a3a6a19bc2fb0ef204cc48f8c53122a1c1c34b8f211a5a1bd448e86570bba2a042c086fd066e054c2bd85270a4a264c55e46f591e209d400c891b08f23e1217dc779123e245400c891b08f21c1c34b8f2105f6264442e8903123a09a47c242fb8ef2247c48a82fb11ba006448d84790e0e1a5c7908d2d11e209d437a8fa306791bd637b86f5015a0cf67c2891c85f71de448f89150032246c23c8f2104fe3ab2099c779123e2454383869713d214847b58be71a5a23c466182fb04ea04cc00c891b040612e489d8665118e195c540882312060cf45528c3708e22d124f4c779123e34b448c89150e0e1a5c79088f104ea27a45408fbd12052a0632b8e7718a62a0471449e99232245c00c891b1e4224742e58f0c8ef3245400c891b0e0e1a5c3668d2d11e246d423c891713d22dd436289930bfe0b340998203096e13143bc891d1dce14bc65183e70af6114c5da477991e2231c1398919122e204c57a87790ece2fa446e8297120643f41e649e98e0e1b3469688f1236a245c00c891b08f2194434b84f90a4e1494290899312323b0c4638b250f8a27a4438891d0b02176c55e4ec39e42469c4d68ec312393d9e3ec8db49eb7063432d810304b13d266be82309e7f437447847a588fe1e92046c08d17793ce6332882514761414107841f0f8d3c963f484d7168e216c30a86d6999b0c346664f238bbe0d645fa4f219f62006484b4f1798a61bf219dc33b11e122163228643073e2212788c70f1c2d3c3e147855e9e0f11e46bb8ae09dff12e477ac49d040e026a6e7c91f0d42252c34f895915c2211c23c86890e89356669584cf0d5507861e4848a832f07848dc81968f6b) (ReplayFast.packedGroup 6 0x3dea5bdc6a5003223ec4a088d1170a2c943e287c9154a20ec5c090ab23f624aa5b0d181118609ac4774a259a2a018402e83c1144a2d161c18d9895fb05cc1bd837f05da07da575cc4315cd29f6467808f127d2196385869f1da221946294a6194c623dc6e288f894ab178c5424a539726291e6078ed494871a8481440b588f214d405a84ae86730c3419c4a378516373208ac1150d5d1cf6281873c93ff11dc58849cf9836211476a49c388f22b0a4d5c3071882218a084c32b02111ed600f87b490bf298c02a484388ea2c423f5c53d13fd0c7e18f832100091f2e0ff8bb08ed3314c37f474385b62744143831714a20b040abd12d02ae0022398c653002e1f9c74247299212371448545e18ca6005c328895512a62e143048e511805153631e8d82890b1c3c57e4451973209421ecc01302d90cee2ef80028267198451e86b681d7098c72740e384c60b546b68a3e81a314e418686d880ab0154388813301d5015684a892101d6038c48188bf118e01542f0854d1232034432984c110d62a44718825b11e2405c7fb40eb81d63c84071890300aa194c38b8711122a24842ed85810c52231c015833b052e06344d58a8486770cec491854d209e246448b80d100aa176c2c08b61199a1c9444e88dd0b7e09f43e5883d0e621d1c42d40eb81c6240c02a90f5118e03ac49085db158e28048c28743122903ae2a6891901c60cec48180d100aa176c5009185122a03ac41d907a8677245c071890301a201543858337124243d446385db158e1fac46e833b122904ce644805481c701542ed80550ca604cc07183d91469038e2a6891901c6231c87e80d111e209843948b2487b31c5c099433b8b7e20f460c41338266248448a80e3118e153448c80d100aa194c1ec80190e16246c60c833b107a310c644845111b90f662a6891901c6231c87e823502664254490891504ce248c40f8ba507b104ce07180550ca643f47908c65098204cc49180110c12169c48d40e380aa194c07188f1054a131434140e380aa194c242892101c61da240ec4c518c91da62428921046a01543888842890b46243529095041a034448a90170909153602a85db0a9a231c3b488f1103a245413980d10ca612dc8c3869d1246248475b901710761ddc42f83a90ad622de5e28f3690bf217c46e881d122a015432985db0d3a1534463876911e2248406884b7230e248c75b84511079217e02a85db0ca61a743b488f1124201542ed881d122a1534463889d096e461c054892305fa240a40ec0550ca6176c3edc4b7146d153602a84bf0a9a0a640d0454d80aa12fc2a682ab0341153648a890300aa0afc46e84bf0ed223c43ed854d12411f6e79080d117bd1ee643980ca8ed3015425b87b9053e245415188dd0ed2176c2c084c9230e2f44491881f0ec217d43048c8d0ec7303c5c947618b3629140c282bc8e6307ac5f487630ec21d9c51d8a130f421f1c5308e6d0e611ee602a84b703411e0623f849e8ed312dc3b443b98b0a027a06bc47f093103460688919096e035c1dc876980aa176c54843b980aa034448c84b701ae02a446e83b900aa034448c84b70a9b1c444fe43b981a2246406b8ae91242405c02a84b711e22454790889d0336176c8c38923077233342a6891b1c122f443048c048a9b140c2808ed50c2226821dcc0d11232035c57489150772231c13984f9108e21243bb856b08a316fc48b43b981ae01542ed862881af034448c889d12061144388870b0e2e2484491881f122a035c47883b9011225d448d848998f2214206bc0d1123212dc264890308a21c5c48a805501a2246425b81b511ba09940f5870b103e248c44e891701962f4446390fd003e117448d8e2522e202241ca80d70ea61d443d9879f1b5a3a2423387e488bb1e04570445180aa034448c84b713f90f362ea8bc081a301543298f2101a20f342f08873098231945489187036a159c49089031112207c49190fd07b2211c5ea881c87b3240c48a889d199a3af44bf8c9308b90f361e6871700aa034414f8812879b015406883cd036a178c2628d9a879b245c243904f122a015406888dd17a233b446385bf0f960f34247808917d2015446e85db19da231c2df883d0f4209f400f81eb113a1da44fd8dad07b2119423383af15d60a340ff9185045a1c4438582cd1242248c42d834c879b0154068891511ba176c67688c70b7e21243a9827d003e3c8444e848901ae02c405b80b517d2240c3b29185148e1c4438583071242248c75e845d12fd0bee2628ab881a301542ed80d108a2131417d89150e2e280447888c7011e240c05b88f104c2245c02a8a4316be237217dc451098a231c068891708ea23c479080550ca60d0c139854d12421c4433f8743052e240c05b83cd059a2dec17d891b1d5e248a3a1c8f104e60d0c48b88dd17a2007c0f5801105f6246c4918c2d15c1153646388f104e6227427e85070a0a246c00c892301d620ec4238ddf199a216c5a3853b22651146068891711e201543298c65124213f4282891b0032248c228854d0c52328a2a6c0550ca6319448a892108ea23c4790889d118e09cc075883b1bbe1c9442d4451868e0152068c0550982034448a83478e2e27f2068c0550ca61304632892109fa246c00c89230a0a23c4790889d01a218a4463827301d620ec4238ddf10b6076629d8a5481d7)) (q (ReplayFast.packedGroup 6 0x1a0c15288d7143623b411a838908f216042db83af10ae2a2a1c4c055040201cc4a7917112ea1ebc1c4809e8d8f01cc2fb86a521560b4412e883b1aea02245e889750d8d2ed63048073089608d44328653110e181438b8c7b18e246d432985811b120d946cc8d1500c242ba225c07310ca194c30488871226112c14987170cfd112e039860912262e5443288870c0a24c422589010c522a4446b84b70982251c49e802b007a23b42df883d076e3062225c0731262244c85582d1107620f45da83c723b6295422588d6976b01cc4988073127a194c7ac862911da16fc46b4b958c1201cc577ca3112b50cce1998fe6957f02147ce82c894ab12ec23f901290bb0a6442e403d8ca600f452a818d052e2bbc3258251039a003a545d1551225293e1dc87ae9497294454189a293d70ebc6b3495f80360152443c5db10c9220625b8a7690fb2d6446b48658c1201cc22645898b12127a41fc60712a50ede27e83b690232fec48647fb85b601523fcc5e515dd1eb61918659052205ec37a837b039e3f1c0fb8ec904a2191c76d46b185e207741154615853a21f22c5c6570e1e32cc78b452b81a232a430a8e4489b723cc295892d0222160c2c086490932127c4408089013601e436e858b0d6216842f485e709b51ac632586430bea00d44c9892f05921eb22c5c63d0a5624b42c18649093e026c03c84991102192c321858b0d060abc0c08cbd060a0b2402a452b8b0224ac2c18649120a197c29588f312be1fe42e589250752127c044809b0d6223223fcc65f0a561fe2358c21514ea209458e452b8c96192429589e90fe2127c24e825b0b1e1ac411847f98b0224144af87f90752198c41589c121911fe62c18649093e026c48288c90dba340a3f8c681030a292c24f822d074635f2340c22f0d0208ca3d7c6a114c6194c5ca471f8d26184429b8d9c8e1b027c24e470b841228aa358c92d125e1a342c0892b0c920b3427c849f075224942e58a3e8d03192c5278d7c8a5714ac24bccbd05ee125a295c47f0a56264c05382f90942165c1d18f488a5702cc48a44978a5632f44c98185092e08c43258d7d0a2f0e8c2cf4497997a06142958993092e13464f4859e88ab01142ff87fa885f1a4c12143e78b7e2122121c6cd04850f2e02b82c886cf47bc30480c51dde36145c281eb1ad630ca062c367120a236c48685f70e3e03121b3c3671faa0c2c54591bc86cf18242fb856486bf0c2c64643359df21eaa121c8f311f623bc9078e9e80e7015438580730ca20f2c34082ab230e17a42f38019066a368449289290486237a19ac6510e162adc3028eb102220f2c03982fb230e17a42e189fd066a239c4a989eb11f50cd675883cb0ca201cc38582fb230e17a42f385c3066a23d446c836311fd0cd61e58111230e17a42f385c300320cd447088e506930ecc23c8c20866b0f2c328870b156e1814758807321ea461c2e181eb0a4611544884073907e01ca0cbc7ff09a234aa039c3350e1619441e5868100323c041af8c5300aa0cbc039817906ce0b0c5d882c080e70cd41af8c5300aa01cc0ef832f07961c3438589fd230e17a42f3852f0562421c088801906fa0b341a4870b07960cd41af8c5300aa01cc0ef832f06fa0b7415889fd0e1a461c2f386510a5e421c2f4819714ee13e455a8abe86bf1c2c32883cb0d0227f437c83e7176a0d7c28b43498bee1ac441d8e590e890cd6385865107961a0412d91870bd2179c2e189fd00320cd44a4893711a224ac473847903d6007c4438c1d121a34b405b834900aa2adc302842f18650cd61e591870bd2179c2e1870b13fa00643f889251252432446488df0c0e0ecc23c87f9003e312c3ec87af0a5e2d64231890502fa017475183350ed11fc608883cb230e17a42f3870b0ca21a0400c87f111c223944608871076611e43f987f914761f645ac88db051a2364855881111d51fc61e591870bce170c43287f1127628c6758805490cb0f2c8c385e90bce170c38589fd003201544328eb11cb20d241b1c36310e1148e2fb852290230f2c8c385c30e16194451886050c7110be40588110ea210bc06c81650a2d2f4643d8744976300241044bab85d201525b4c90b09fa242255bc69f16d21be41978c5294631a5c8008c6b1db60012443c05510cb1c2c34f832d156e10a414c85490a8e2e6241fc69f00a90f2e1e580548aa317dc06243cb87961c2c34f86510aa20cbc62986f906620014229832d063a219418386cd096e21ec26084c51d622eac5bf834887971b3425b887b07963a143f943cb8982219425b83cb0a6b250449985c71d1d0f2e26088650aa20c74198832f000a1c2c34f865118a61be48648019096e1314366887b060e0cb4302888708762ec451885f710e23064420894911a2243441d883d107e14d413387c91556319c3938b5910f20f2c7554bb18982044436684b710f6006449a8b7b8bee31b2443c111219e2dec49a85f7170213f44434b7b96f628c45c08aab0f212dee3fc87d9170128c63528c5f1709154636684b710f61304262870b0ca2015434f886516d20f9c751852f18a6151c2a881e317322e043e98a3b16f6006c1008a31210d2e961668d5c96f71b3443d869f07ce14bc5c087d713822afc74a90fa957f1b3443d8b810fa628743ec90cf00322dec7088abf164a13f44418e6512692e6634f820523ee) (ReplayFast.packedGroup 6 0x283431a47a78b322aec301477b8bba000a3b9c58301311cc623f8497014a1282394c6cb1e121c0605389928d8f196c33a8c0b04a519e6350850d021a151457945e1823e048c06d44e18136127a11cc2391645137e36a84db0dad131e0f388d5122202dc2d3896083cf3be45319068807f179c0ad803f0982159a01fc85f02b600fc062c717191100fe0ad8717018a058c01482fb0c12056c2f38a01007e079c47b88f90bee13f466841e780aa131c48488c51216243427e81e6898f1f9c30481111792044427080b70b4e3bcc472415b898e056c6fb8029018a179c17d81110c120154531803f09be23dc47c856b8bee142e5708ab31b8900fe4a68ae1108e1f2455591351ace0e541d7803e89bf137c6c28929124e232459289af15c1137e168850b127e17dc26f8ae08a170b44855883b106a284c3b98ed5119d137e423884514761ab477887731289056e42f82fb0c1204442f380c510fa131c0ad894d1222368c46a415b8bce21f417d860902220f1c0ad8d5109b61b5c42288491476319c7a888e50a7617dc49481eb1cd218c226dc5331031056e17d80c5098e179c43e811117c2211c555884514762c8c5958eef09f22134393884918ce00a42608609111207ac2fb8d5d0dca1ca431882cd10aa17845c2830b08c621ac2c0835307ea05941de86790a9e1dec0ad82c0849711bc12544c782c603162f3871115b603121f1c0a50fe10f2e1d1809e81db08143d740c581da2eac06242398a6624a2062cc89018a27e400b40c580e60bec30480731df2130433e8655191203142318239125223944a4881903d617246344239991203142318239125e23ac4a981eb0b920eda11cc0731df2130433e8655191203b4062846f0472090c31d86410c7a0154793859b0b3206141cf83cb008d08e603984c10cfa195431d864119121a1c12d89f90a663b544238bd507c63614482920104720b3441843e3908a28ec1688dd718f224221eec4fd0a6607ea1dbca470c6503b607680731462058a076c5f5018a11bc260868700e603b4644867d235e190431d86551a9a27e400b86030e0231640eb8b1a82fb0b0c1958329000903b606284c10cfa46bc31d8c8907ba11bc4fc80171a6614b2062c4c1018a00a426d817d00be0eda062c07302c6130434380c50aea15fc3d383e2818b01cc2608687103a18ec3208299018a00d4288805502b2018402e83b70a9e03b42be40c589821a1c03984c709be15d42be84f90f4e322433e863d0c762a545978abd0caa031406444df89821a1c26d80291e3e03b42bf8fbb19122eac03984c1019213e4343867d018b031426f44db89820f8a263c4c10d0e01cc26383f700523c7c7dd80ed0afe13e42928c890192031426f8dc0898f010c2608687086640b42ba8e6701da0f8e6ad83b789823224740436780c201742a74163876e121c0b18961076e121c0b188bf07c60d9c42f890a87c7179c8c4436785f60edc2438163071222fc1f1836710e6217c2fb892908962e7a1b3c01706ce29a44a443e3a316194c662801711f2112c49443b7917e131c2f39189076e25142648bff055a295406443b78bce462417d83b717fe0ab470484c70992179c8c48389117e0f8c485890511de42ac41a8a130bd90f8e1d484c905f60e242f383e30896136c6cc444b861642ac5598c8a87c7132417d811114aa090a1dbc389117e044448489270bee0c2c6458055108a28ec4c28a610e62463a0b1c47702222dec0b143919d2630620b1c16305f60e2445f85e7078e04448ee88ff231224bc1f5825d17b1058e17d88bf0bce463c43982a5198a34bc1c8918902c50e4627e871701890d1e40c8b9685f728c417d887b076e20ec088874485f70bec480895b076e20ec3bb84b7068e24f41c8893105a20f8c4ad84b7072224c416888ed0a4609c41d4856b116e25521c8c71723650d1e25b83b710762f3c4388955068e0edc41d8bcf10e2255425b82fb12b617dc41e8c670eee0e24498844b11da02a448082d10721112e2ea850a87c726741c8c89b12250bee1c483b710762f3c41e8c670722112c47683e3127a1b1c3b2871117ee0bec4988be911ad1b1e2ea895b0bee142c63d8a9b0bb62552285cb9312610f8e1f184bb09910f8e4a3844b0722463c01488d70bce142c1f18391076e20ec55586c710fb130454846c79226253c05b84b1098231941d7895b07e613f4643450b8722463c46b83b710762f54531850b04b60a7c146881f136e244a285c39110d5112e1db883b179e0e4442b85e9098213146cd893d10e225521c8c3b710762f3c31e865312aa21c4798893d072223b21dbc44b076e251c25b811112b6142c48090ab12621c5c8d689fd135217a44aa8e7d1a9d142e4ad85f7076e251c25b8389099224f42858a771262215c47686c70baa2e4c0d08ced1016096c46b876516c9215e1518cde8d8f0edc4a384b7099224f44aa85c712b6142c53b893106c623b2285c3b7128e142c25b863f0c82194c6628a5d23de0bb40c290ca876f0edc577444b9d62248a1dbc5f7090e04441db86aa871304443048073172a1a942fb8389128e112c1db89ec889720ec55580730c120e2443d81110c0a221c4328b9508962ed449886c71202194c42b85b7075e33b443e48578b0221921c4c60900e60444302888710ca2e542258bb512621b1c4808653096e)))) (q (q (ReplayFast.packedGroup 6 0x1943b44a0b84b605544488433112a09d4450817b140a19844158c671c36181430488bd0e1e0c8c8158768940b055444885d10b8a2294458855f82063c8a219c1551122157c32484330d7b17ac580443382aa22442198b008abf055444886bd0abe10cc3b98b008867055444885c30bbe10cc330455f82aa22440ff835d0d7a022445484750abe31841ca81551122130c01385eb0496060c7db85a08abf055444885c30b8a22c42af8bbe8d7b055487f889086bb029435e817f1fa105560aa835c916719640ff88b28ed70044456415587120124025802f006205546cf85c9181a386a1ebc049009600bc0188d9f076601ac033806d00e622f43068e1b076e202c4568c99002e45c41ca83d68e2718341db462f811e2b62200c2d1232d055620088b50c5e0554323864d0c96066c2ed889d1e8e291c10444018802282a317c15504022272200c1550c5e22540ff8899080209ac446440182aa18bc44a81ff113209944508401116a1904861462f82aa100445a8271114218bc38988b90bee2a2a317c155080222d412d8812880309e4136889503fe22620cfc8a105a222520aac06b00ce18bc4528155116a0e242ea819e82ab18bc45285d7140a1dac45e865702aa160412d827904da09fc1418895113222844468185151a3f3c1918cbb1f822a5c002840107420efc72f83928ed718bc45285d700d6019c304819e830f45940c3419f833e1dac70d462f833618bc534835d916a174c330882b0ece0d72534c073007d18be3178a5511691a7623f8dea8c5f37642fa806b00da174c1ae8765101618d21aec06b00ce067a17bc5331159055617b889502aa29a445a415586ba055445c83890ca60bdc44a806b00ce01a403685db0e22322433f869d103a229412d88a9111a1754047862e82ab0bdc44a835d02220554450865300d601b41c4863110161f242ed8adf23121f6c1ca888d149222a2545c11102aa228412f82771132223438b90f4945b22743a8ca6311590556168827102aa465a1aec5f50b02381a17bc2f7116a0d74117823104b60a7c16688a1232e1e8463387509063006c44e435d85ee22d41ae875187122a2a1aec831111a022417b88b50ca6019c034880b0ea2036c069825b04d609f4058822b11322284516835d10252a2e035806d0c62386c2fa85c31b8520c617b88b5054a176c54942f785ee22e44188a9304b6282a418c06b00da170c17cc5f710610bde54582f905ed2a2e12d827f04560bc445042f98b02022403380690cca20ac41687b314de036c44680a11326167c2cd83950b86177472342f7951622341418a9511723bb411888a1059a0bdc17c91970f3e299c3348baf0b8622942c080dc952b2a2c44682830cca209451d8ba504612a2e54588a104fe19944178727232e0b341184a8b853a08cc16d889c94d702dc06c4a358ca628d2534c06b00ce09e42e98e2f1765282e2e98a05976628146df462f8c5e282c06d4a61873a127a504c06700da28241ed4a47968a3cea506c1ff1e5d281e0fa804693db011c79b8a6a9373023c5de467f8e2219fa15ec5990b360eac0c082bd008d26be5d989588f9b1f345db49a7897245724cec47f1fa122de07880f5098600b237dc6570e1e162c37c861922a104ee09d84530af51be637d86f9064a314a2c4c6490b11221e1548cde8da31a0c24e825b1a7110ce5038f448677140c51f40e5808a0104296407b8676221c00c851112b610cc07284f90da201ec3508205116e25542c0865b150a25dc0c68ccb04a209641658961852a2a0a368c01911da248c00c850d128e143c767895901ca13e44b089010da20614248895501121734333496180322564288895b0866039427c906712c20c5c59c893092c30814350801912b2256c16182cd0ba628fa443c0190a22256c07284f9110e176c2ef896088670064219851112b5221e00c82fb000510ce00c82fb003203944ac8665104a28ec27c86a5003210cc83386af059a160c3258643110e248a45bcc7d12b110ce00c843312aa267417d80190d4a039427c895912f23b3c4128181147622dc8f1499d8032039427c82fb12c323b44b0895888670064368890108660cec288895b12b224c427c9067167110ce3688432916f006445b46d18b02039427c80191d9e14440c2895b23c617d483382fb0da22562219c0190866235c48084f9003214444ad853f165a2c724b0cb2d176510ce00c843305f6256447685d321be209451d801909f2144460c895a916f17d483386aa8867177c21991a11d9d10ce19d8019127a177c2c089a7003225644ad84f90eb10cee00c82fa838742dc29f40e5803214fc00c81c31202453485b827b11ae039431e8583152e3fc2072cecf0032070c48084330cbe0cec0728aba88670bec476827912b1070e12d81c308664094119803523c5070e00c81c30a7f0bec4ac41c3838610ce0c28ece8387197c09c825b09f200640e1822b0c9607fc8f1891313264884136826904de256c476893111ae0cec8d087591279070e32f8019006a478c2c08583000602642d088d708660a0477b893081cb096c00c820d04f609e48a690b711ae23b4072850d128d0396072839509f200647678181234207d40e1893d0a7e06342e58954913712043508d231b5613d2443c10f059121f643d8c1a90e71a8408689b88c2b12f430a48318cc2) (q (ReplayFast.packedGroup 6 0x1ac0ce88b500e622f405b8ba10f0a22541858567114101ae01e88b90092012c0178031006e367c0ce88b502aa224444682ad022a22a400b88ad09fa06f445e8533098a183403581fb0b86337c6629189033d06f60ce8073116904560ce88b5037a04540ce88b502aa224415681fd8092012c0178031006e367c0ce88b500d6171c0fe425d8b8601aa08ac19d116a12fc0aa8891055a46940ce88b50e2e04520fecbff1149045601b819d116a055444888ad03fa225423d8a19097e228408a88990c523ee42e183d71149045601e88b905a21a2c034825d06160d44698811486a300f445c82d104ba465c53d8b20807b067445a876b033a22d40de8351111a00f40ce88b50092012c0178031006e367c0aa88910d262c5c299806b114a170c25d8fb911323d4c4438857016e22843d5889486a300f40ce88b50092012c0178031006e367c0aa8891055a12fc1a888bd00d6170c2e38683092622921a8c19d116a00f425f81551122194438289ca80d70124025802f006200dc6cf806b00da1c4a01ec19d116a00f44508037002e22b417cc049009600bc01880371b3e067445a8155112201cc52f88bd04a32c5c452403d833a22d417c88a9007a023c128403d807a0946446819d116a00dc00b88ad11520124025802f0062367c0aa80730e22305445e84111132036e1858456807b067445a8037002e22b4024804b005e00c46cf806700d209cc06d874d00e6284c5b588bc806f067445a8155112200dc44a86530bc6286c26284c11b3500de0aa8891033a22d42f1803711320a5c054818d106e131438b84c100562e1c01e8fdc806f0554448819d116a178c329835111421f6c0ce88b5115228b41a888a1006e22e412881551122067445a85e309fa2e848c4888c86a3094401b88b9033a22d40aa889100d20c2c12e8ff906a21e6c05b8a13111a227442882bf0ea10d4612e84e885f320c444a4037833a22d401b81551122178c329867e807b077c01e403784a20554448819d116a01ac034825b05460aa414b889511422264185803706a509460ce88b5037b01cc45e419d8092012c0178031141206f445285d105f205544488581033a198c41587b30bbe2e7472341bd82aa22442c0819d0126225417c806700d2376445481bd111a2c740478a72837b094444c8155112216040ce8093112a0be45238823105e2654393823d016222ac45081bd080222f444e8a0b117106760ce825111320be40aa889100d601b42fa8351112a2584458818b0c6a174445286651056208c416882f18ce265453787270c6208f430280b1111e223445588a1037a100445e88b90cae314c58346358bea0be4035806d0c690d460aa889106a22284678889c86a3227410081551122060c2fa82f900ce01a4036849f1162177c2c08b83175a10d4446849106a227d224fc5c50c0e39d20dec251113206f41858037806e1e7a1edc619200106f6128889905f201ac034830b06a5001e3248006833b06f4452849f05f2019c036866510561ecc0ce85d107b506760aa8891075e0ecc0ce88b0894f125c25083ab0746279c7a441bd82aa224450288b10bca01ac0368a8b0c0a06f402f805d0b02188c523882b18ce18c42fa85f711720bde34b8707094e150a0deca8b14d622843028a051162127c17c8155112201ac036819d075e276445e8a950c6217d42fb8dd9117222a40de82f708592a5617c8b03101529ae30281551122281445885e5152a00147c78a6a952b181430d8a6b94d622f2545ca051162127c6c74a6b84a2226417c830b197236446454a2388fe37424fdc9e9094116ce2f581830456192c5678d7c893f227424f830713f6228418e88bd0b66299c523449f893e288a097c2e10c76190445d812f0d85288e128889905f23b1a4fdc2f919722c0c3cf49c79f3a3daa24fc49f105a291a24fc04b009200c40178a2313f6127c45e8a190cae367c4b08a0b1172271c45285cb1e89282e38382e8938f11e431e8155112219bc2f588a90b3213f44e349618bea0be4035806d0b8a18d67398634911f094444c82f900ce01a4535449f84a2226418588a105f219944128a751a8a0b3416d8211112910ce1538e3a84a30be40aa889100d6012c024803100d200bc2198895093e2284332882b105a20bc5378727232e0d4c20082cd060e22e444e869b040a0b145458961117a094432d8d9f0b8a223a128c1551122019c034825104b20a5450549618cb22582545c049009600bc018815511220634504cd9f140b0be44cd496184a2258412c449f8866225417c806700d22a2c4468a09140a198c4168a6f01b6022404788a908fe0ea425a849e9413055444882f914112a2e17c8155112219ac504c8a5151622c44bb83af140a2822545c2f90b960ecc504466b82f60a3c26185eb1156009c67491a10182092c0238137027219ac002846d1ab6069a505c0b11cf510ce0aa8891051210cc5054a4785f21992505c88d02aa224417c806700d243fc04480db14de20b4332435d88fe0d72447cc670c12386a17cca0b1132098c1378269112a22344508155112202f444788bd114a1744035806d05620be445c488f8c12055444880bd114a1744035806d111d282e035806d1416223413d8281112a22845238a05111f223c3194a698bfe37f2523c155112207fc3028a470c1222f2523c70f0646) (ReplayFast.packedGroup 6 0x2dc135823e805f00bc81c452b805e14aa1fec02f07f914660178aa089d300bc4eb44e5805e1c82270c02f1e491056017841485fb00bc17e44a3805e1fb2208c02f1e3910060178d3c842700bc10943f1805e454a1ebc02f1a1d0f56017885a838b00bc0e24075805e01d21d2c02f0c3d0e760178e6a870300bc72e4373805e398a1a8c02f0fc90c56017897e85f300bc3a0425d805e32a20fec02f0e3907ee017873a809f00bc02741f7805e1cda019c02f00650746017899e837b00bc5a3419d805e0c520aac653002e18ec8b880d3205212dc0aa897482df12641ce809e82ab081c03c40118caa05544888df30ca20bec008890b1cfe057e2998b3c82ab055432a865105f637cc25b860d0d16194c31d863f02de242c0698975040e057c36a852f00f213c20afc6551be6055424989070ca6171c1d9815e82df055432a865105f637cc24989070b8e0ecc3298b6b02bf211c5e7881082ab37cc32a865105f6194c00b890b0fce1a2c6bb8b6a8237173c54d40e588be153a069c50d002d02ee261851880f70ecc5f98f1b0cc501b6795912680a735f403d401d81a601b4029801c80f70264116406785b6080418e8c3880a7006402980bd053a05ec261870f00f6199405d8825059a28ec03340bb8032318c0ee816f06f6039486a8c530af101ee16d888a80a712f405281bd1dee0e943c0401d80da02f40bd84c3003a034c05d8045081e11bc03d81a70a5e0d9c0fb805302aa057a029cef9053a08341a186651046014c50982db033a0ddc08d83070db221da0cec6651046284c4a68ae112b5046e33288250fba28ec50e8ef9023501ee06980bb003a01b428f807a82371abc08d8251022b00bc08a411b9df2074401787e7147e06746a8893f038a046c26a419d833a28fa0e8c02f12b6251c08a8a3e8347199c4a240d38e2a034a05dc4c31dee06f400e806d00f719944118ef90fce2c32029c823104a28744918053016203d40448919123632544904053954a218c48d401d898605ec02981fb1dee415427280bb00da19944118a13132a00740e8800508da15dc0fe90690346393c03d41fd82f6014c261801d00da13940fd8ef720aa0744002846d0aee13e433288251476287414e86a103fa0224833910516fa25120fec20101ea40dc16441d19dee04fc0d1820110e5068e01786651046209451d8a1d20d22484491891906d63ce462d401d898605ec02981fb1dee415405d806d053a01747a7801d02f6130c0fd8ef703fa139405e83c720d2248c14e8ef703fa068c01786651046284c4158c671242237448c8ccf06d63ce42e9871d0f8611a464683070da6369c1bb41a38cca208c50981a30db1014e32f80530a5e01b440781d083470c1c332882b0ece07f41bb88dd03d2174c0d142518ba6238a0fec3191711074632f86a5053a151429784e5098605ec05e88ed128e26bc412882b085a2c2c50e89c1075e02c479880f512aa02241b9877b144e0e545e2863f1a1202620cec02f0cca209450e8f39022b1ae40e240bb89860454488819f033a01b405d8a3f059a06f433188251f42306a0dec155209502ee261817b022a244414e84f90176242c27e8909014a05540af8c0909460f940d340bb822a24440ce801909ca244c48485070a0a00bc0cf80cd163e02ea0cfc68b13e1067605e85d311b5034e17880bd053a05ec0698647033904560698201120501b60cf817b098606f4036904b153e3bda036c02f00da09b42e9811512260d0c0e886610a7614f44118a130e761e5c1888c8c83f711bc287857683a301b413685d3033e034c488811512261a2c06680ba837b01b413685d3033e034c488811512261a2c066852f02be02ee01789091f4219844118a13154a0dac3f580ba82bf05ec052904b0c2a0bb40af856301023f4208ac06d04da067c26180d3122205ec05e829d00321c3c2e981bd158215e42378ef7209604520dec01912161a3c387829d02f6314c192837b059a3bdc23790bb1e21067e05e820109c501b605e806d040223720cec6c302df0e040e88c6282b305842a741559afa19340528a60822b039463140d382f602f414e87150d61031e431823710a101b605e80d300da238c14e865f045608b40c28089014202647e08583018e20944158a1d1382138c08a88e70d9e0554001859311ca3a2c64a848d11d613e40594155873e160c06e8c9d11d632544728bfb090237b208ac39f0b0617741dd8aed07da03a41f840c78b0619844b885c311ce2bb407080e9018d034e05e8dda80db02f477e88dc80d71c3c3d64001830600042d040698b061382033c9191242375c48d404b80ba017c0be8158809305bc6478a10807b137c5318782806f16741c189da804b00bc0124031934200be0ce88b5006e00f44568017005e3824452402f807a22b40ce88b5006e005c8b8839512ea022425b806b0092012c01780311b3e0554448806700d201b41d983d50f6e1d5c06980b7033d00f6024804b005e00c401b8d9f033a22d403988bd007a1304128403d833a22d403988bd007a22e4024804b005e00c401b8d9f022a13e427e88a9162e288c4524115833a22d403988bd04ba0454454819d116a01cc45e803d11721a3c024804b005e00c401b8d9f02aa22445b581fd05f2211415188a114762be444a4115833a22d40aa8891022a067e53f8898822b))) (q (q (ReplayFast.packedGroup 6 0x1741e04639814a0a840c186808c6b060c0da82a317061254340461f85122a0230ac68520a117ee2cf8dff0b4116b605389e9229e011a2b8c1830bd6374a2b1c47f174d115e49e88d717d223b2223c0b500611116772859e885f11fc25044159afa277a0eac5c503aa0876348860d088e1b544238845179e1ffc2d284451a5507562e2841517c208742e281d5029a0c543488d2b1e16351c35581270826074220ac5c5159107562e28cf4800707540eb8003074635f404f82308007143423d84a122e227a40018aba859f043c44d425f85121dcc35e42498cb63d6211fc061051e0c7c54c4217840a085c0024239824e0d4210bc32b059505be2fd81bc82ab35bc474915b121d04be384831d025d05460b7849c807325245898934802300e431d88530021036e77c82fb03362ddc6794011842e004432881551df20b3c3f38ef2802300e4167801102a2238a008c21701b600e40aa82cf0fce004411c88e511f2297c49a83b30bd2462444988ce8473036c01c8717059e0554008865105f608e452f88d911d63bbc5d08be3118108e610b80db0ca20bec11c88f50a660ecc2b887d7138216b211cc0390022194417d82391276238427e8ba10ef2232a11cc65105f614cc10b81551df22f0a10bc0db0ca2055401c82cf00220bec329894912822e1447d8ba111a2462410b85e911cd085e12f894905f625045c28ba111a2085c3e287cf154a1df443180b1137a201210bc19b0556254c4a089490e2e32540448ea1239600b206dc651059e00e401e8cc5005a036c0aa801105f619543298b77042e158c72842178ca6194417d8155198a0b3c01c803d005a036c1068ef90e2e0d0c3f386550c762e045558847042e0a7c44f9157060e33e416d919b1fa60de210bcef91292254c5c2821681b700e432a80da842f1f8441d84d5082a134a0a8c09500a9036e2628150807b297c01f403982aa0b3c3f380110ca20bec320863d007200f449380db128a0fc411f88f681b7194417d82cf02aa00f449f86930022249c6a880db00721c444af88f7240a1eac4718d191a3500f606d8039059e0554008865105f6195411c892904921c44306842f11f248144728d19119e085c5ea8847022200f2217c95f0493194417d8155125200e416787e70022190431e894d07e208fc47c423981b600e416781550022194417d86550d26092418582391b0a10bc4798ba102c6232211cc30b0fce1c447538c1b1a321f4c11c442f80720b3c32886410c7a08fa124c65105f6036c0aa82cf085d036e01c82cf0ca20bec32a8653128224ac7ea80db11a209243888d1902b5092632882fb0ca605544a489410c8218f44a98b5111f608fe8f4803e81b70554329865105f639445d180108073055416780110ca20bec3298249007239444a0892b1746234201cc24902aa0b3c3f380110ca20bec32a86530072115c06d8925126a232c1858533047e2f1c5c04457802205543f385930ca20bec46f88e508ae230206dc011059e05543f382490072164c32882fb0a9e232406d88ce8b27238c46689330a9f173c62e44578a662e8a01cc24902aa0b3c3f3865105f6195401c8239168624a201cc63d0c8247a412482cf02aa004432882fb0caa0c2c01c878708ae136c4618b51119d136e18580b716621e1447c4457919a0bf447b40398c7a19048f4824902aa0b3c008865105f61954329863b0e223ac468b82cd00720bec18588f11466233c22b88ca885f1a4c3f38ca48493194417d842f059e004412489271fb224ca124c65105f6055416787e70022092449289350a661d2c49a42498492194417d842f0c1a055432a85c70a9e136c7ab454f8ca20bec3068155059e1f9c2f48a5b1df2380a217c24902aa0b3c32882fb0caa194c320863d129225044958fd50bd247a452d88fb16a2254a124c4c5059e0554008865105f61954329842f054a2ddc124860d0a9e0c2c249454f8fce24a462689248927153c30682650e463e5c79a4249805a2524728892b1faa239c349826503d61e1412480b1109a03e4393816506a510be16781550022194417d86550ca62ddc21787e70c2a164c40c8693092518564a48e511256239c3498afe885f10bc47c45938c1a164c49489250d2618e22c9d2050a9f2394470845711c5124e18588df1d0e2492244cb5711950b3e25b863b0c7e12245ed87110a42345c16786c08913124c2a781550ca20bec32a86530c8218f477c84890bd247a415e85f507123ae426f44898926194c5bb854f0ca2055477c801105f619542c9861504860324244860d17a6137a30ac4b70c8218fc31e8a390fe229741e58b348b27124c3298b770a9e19440aa8ef900220bec32a866d0ce2185459783890b26159a30ac25b0ca62ddc32881551df2004417d865504860324244860d09be211c5e78ab106162a1c49244899faa24ac24489488a9f0554008865105f6194c4c88ef90a9e0aa4155861510ca159a30ac65105f61834329865105f60554249801116ee3be432a85938ac631ba2a7c389096e1c5c343865102aa264477c801105f6195432984930bd200b40a885670a9e238458b88e48acf25246d188d08a9f19440aa8991096e1c5c34384930bd2195401681511df2124c0cd86870b860554008865105f61954329854f0ac739642998f97119e2d643068c488a9f194467982fa847f) (ReplayFast.packedGroup 6 0x5c406080f8872316042ed801114490d862c085db22de0d820f3c055090e298c00d84fd08ee1a9403981e70721122e5ce848a88471bac2d943fb861613a21e0cb931b2e202a1b2ca3101910d860088d570bb62892167c4fb072e119c1fd8422823321143ee88470f9213fc246811909a9036e068831481a70d940b540c98022032406985db0b020b3c06d8ced0c5235fc0c8cc351b320e8c076c3c10321036e06980db0b0224bc064893b00e6256c46a836111d616fc42484c7124203b400d83891da9131e064893b11aa036c497836111d616fc424807312b60fac646436181a60b3c25b81a101b601cc4ad82970c6a0fac3c486e6859f2d4c16780db128a034c497807312b620847c6884717aa2aac6f783af1b1218141b08911098e3b5c67688fe86c3032449d894500e6256c41080db059e3e344238aab1bde0ebc42480d30bb624bc314897711aa16fc47542cf81b6032449d894501a616042ed892f00e6256c183892107d60d84076862911d6006c41088d50b7e1f5c424856f1bdd034e490807301a6256c410852681a7005c8b880d307460b3a293c95300e6256c5a780c9179e43ea1a3c3c11a29036e293895300e6256c1a38821019200446ab80db11d5149e064893b0022176c29389110b5223ac3ed8c7b2312251447f8b611e2623522d4c0111aad15be6c68ed48a4f176c8b7434796a60a4e00889a90fb501a60348e82819301cc1a382930192179c008803f2316149c039895b07d6124c42f8786868f29540644293819229541a3829700e60324149815a868f179c0088bca85270a4c2af8875007d03262f38527019201cc008886b052e0cd67dd8346819301cc00883352316463c6fd80c8866b179c19a852780221c5c4c743359222235405b807312b624bc26091e1098e132470488ff10420cd2272d0ff0f3913761df86572045136e4b58664899f17dc34788011076356225dc12d02ad124e0c185e30022286c6c98adf07d203a2214c69f085110961d980df099e262a1b2c25d0eb50a8e2e68ed8851f0a3c081818d1fe5099e324849c84870a5454b8254838f071c0e681c8842707443ae41db89f2083a028c6110629006e00d80510e2e24a2028c05100e60bea074c0110bd20a8c0c1885703b600ac0748509204a08cc6be91c50b3a075c1d08602819728ec855405181962394028894d00220e241b289490b92084c12d886b06c624d2109c34300a21b341098ef904ce2f3c1b28949048622fc54d893486cb084c028894d0d9a3be41a185db19da18a447c890b103228a2133c051019623940f5894d101630ca109c0cb11ca01444a686cd1df2233c13e81eb042625242e4860d04ce1b5c36a83650ece1d943d0880b1cda1b9431985fd03a22c221b2c8cf019623941a186cd0052084c1a38be912690d1e0ad82fd8bce12ec1c742678196239410989490c1a17245e94243868e242a109c6cd00a23be4109893f129a032c47288cf007e24d42df883d05fe007c13e87531b9221243eb81bd0fce33346ee825c8427176c2c080cb00a225341a184b70342090c3b082af0bee084a121c4b70342032c47281eb00a225341a185f50426206415784c9126a17541c48bf11919084e25b81a1019623940f58051129a0a3447c8d01107a319c23f85db0b023a0c49a83890baa30ca065c3430196084c47c82430056076e0c185e90546071c0e581db1b263b4c5b391c08487004410988f9098a215a109c0111512090c49f8051129a233c53e82730fce084a121caf5019600446bf802b00a2253412188f90c6a4862121c8cf05fa242a065c051129a0d0c008918b119e032c47c827304862064272424380220a5c43540cb80220a8c43540518e22006e008865f00a224a403982fb06ca08d418580cb0486252413384dd003618345bf86d71106109447c426780e60bec02889291df2090c4a483650196099c46742438196233c1b2823500e60bec0288929002216042ed881313fa322425b8935127e1f9c518894d09b60a8c57588e5075e16fc3eb8b588197014406589ad1291032e0088dc1126a469c4728051125201cc17d8365061608d42e7801b129a13a447c80cb0925006e2d1892911ca08d432f84dd240a015400d824286cb01541b28eb112990d964858ac711ca01cc29389350baa01444948365051a204c1b1894886cb242c56380730a4e24d44728051125223e4855890b10761d9487a8be9119d0a7e29d825c80a301cc008865f06ca149c0288d7b053d149e4fc803e853f00441b288e5119e149c4a4829f121616a449a429f8022197c1498ae910d60146028856f1291014649a894b00220d9433f85ab00220a7c46785a311ca1f9c2a7890b03fe01443ce8e4d224e1fec116467f80220aac4f145ab91f224d44a5801106ca23942e782fb119e29f413b801f076616a448582930c1a015452880b11b4a16aa2b7c94b0a4f00441b285db102628d4500825b055623e448588cf0bb6239400880c50fb624d453e888316bd1376088894a825f1a5c37d87090d2e1b14361812f063a247a097c4370a4e0cdc34b8019025e13741618ca7176115b62b6856f03b919c64e98de2889f0a340c28f2704550e3e1d483f307ee113c1c78b711d0519b652988f28ccf12fc15283e284cf099c57d46558c1a294a329c1ff146d1946150902087c711fc1f143c180c2)) (q (ReplayFast.packedGroup 6 0xa8c387891b1a2225242fb849e8dd7006c4a5822f12f21bac5d9894903162392340c71513a6206c1bc8179140d0a8e00586810546253c183801b104e252a37cc3190fe91bae00d894b176625e447289490cae4072373c80d0cc51a36429869b1235108e485888304790a8e18e891a8017002c10683430d1a253c15189490846006c4a5822f0cc6209451d86090bee357460c8e75024e10640e246cf89e6268a151c01b12961a344a7822f0c1a246c67882a311c91a36005868d0d9e242c48d80650cae0f9c4a446d18cae1c3c3f18f010da21be236cc6570e1e191c29387e31e021b4630c80048d9f002c2fb868d0e1e006c4a5822f03fe0a1c19180771dd20de2211c01b1296174c2e888e5126a0a6c211400b929a1c54005891a8d67011c5c68a688d6304841a84651814a0d743268fd105da194212fc01b129609fc134828111ca242c46781ff06b908be48d868104b6006c4a582010d62060c678822f125209a4140890b119e097c2d489351602177c44b89488d63006c4a588e5050609fc13688cf125216ac485468191f2006c4a58263121609e447282751252096c48d831716f22524340889712691a0600d894b04ea24a4131890b04f2239413d866b119d19ee2f581830b522c0433d467d803619944a5430986120c5233bc01b129625e44128a3b0b8a18343e3856f9cea134620c823880ff1a6c3838659156e01fc37e861b18a5083e2828275041e199420f86b3104912fe34f84be887f208c552882b18ce11244ae843f1ce9123e00d894b04d2060c117822b01120b342478681072a2e0c4a444bf84021b3432c832d05122eec66a8c5316960d3a1f3c0190036252c366860707ce2d0447c8cf10d4d019600c86cd196e246c18e858b069e1c3c4ea8f010d1a151c6298bd711f20f9c4858205173201943d643e78032006c4a58897126a17dc2e286cd04c63ef47b08f85127e13e42398bcd1ba10ee61dc80191252214c4a643b99262214c4ad434f92aa00644a4423b817208ec0a68b0a868f1994411868b14ae3ce401842fd8d163e4215ec9010556251c46b808f05f625644898cc716ae265471f42af854e025c07842ab88fe409a149c47f0e19067e23f84a7092a13420b1c4b5003212e446289071216000c48785d1033e45043308823154a02d480d8162843f112418a41638006243c48885d10cc220ac63386570032242c3ac85030a02087c0b1855712061c0c273833103a2001421d8314843f17dc001890f0ba2181431584650061067e48384b91f4e3dac29085f5059a0ac438386970006243c2e888c50032242c4828fb316de20ac411882f18ce2704552872710e202d44868657033e18ac6f3846308ca00c408b81691caa0d3c2bd83071dbd067e383860502c72adc4814003800623bc0b1819f043e0aac5188073055e241c4898911121a005c1498b171215000e0b1819f043e0aac03982af120e244c4868b17003611ec25b8975135228e44f4876100062972157c02905f9087e008836503ce242425b821f14ee03141b0421f857a241c2ed8163118a01cc489819f11b6241410f890b07ce2b8210fc163033e00441b281e7121212dc34182af12ea0ee410f87af12050af61b281e7121212dc0b1819f10ea132415742ad9e6e2ad20cfc2ad0bc600441b281e712121f6c25b81b511de01cc4898905033e160415e85f5130a20d4509883b0eee0b4423f83470a1a0e2426f4347896e004436842ad80220aac1b284b7110e215c00b88ee82c70aac00882ad11de058c71a8904855b199c155416386860ab40b18677055612fc0d0856e82c70aac25f801102c61a0a156c2ab097e004455c88ef1af6241433e85db0add0aae48482a583ce0d920b1c16307e201520b1c6b1097e461c0b182ad054a23bc15589050d62244425f82d1121615bc2c086cf040e00441a346cf897e461c489819f09f21abc41a8a130c1217b2358c01110391aa61d58730849b096c7da8b01029709340a546a791ca006447646878d0e14040e84687927e1a1628281d08d0317dc00d894b12f216fe4128a3b19b112ce00d894b127e09ec782434d95060b020a1ce1514e1013613f85d3176607ac4158823105e319c50987270bce050c026834d06a603cc16686a90d4e2da45c98bc10886004c0a0814510ee2c2c61d8918809b09fc0f58bb3105e1c9c4158c670ba6050c0268c3282870b4c65a404d8ba609fc5d9882b18ce179c0f5882f0e4e208c5528825147616fc0268149028605341aa86a90d4e2f044198681079e12ca340c27f176620ac3b385d31545179e2fe87ee8b7f182c01840f384fe2ecc4158c670ba620bc39381eb069a1aa45c98bc108320d4c7448823132a03cc221c443006116ce3ae816b06a916ae0bd828b05b60c5c6a145a98ee640922b7c4c706c9149e32086470df113ee027877089d312d479b8a22830306046e94335896e29fc0398011066a21ba0cbc6a513822f3c42484cf1551005e263807305f6005c02a83f1003636f449585330bee1a2c58a8b3d1806065c42244d593ee359a263c01700e60bec02a83f100361824855883514263b521f8c4b70a1a45c45218207021d005e0f380171282079c49383f103ce249c0f3852311c50fc60f3893f00e60bec1f88909158e335c53f43f18fce0fc2068c0d115e20972246c30b121105c643088628183) (ReplayFast.packedGroup 6 0x6b436485f503be25247f388e50ba618245c941df8bea054400d894b0cca20ac6338825143a11d42e2860d087e3aac08b8992835b1a6c8cc8b8c807308bc01c81df129900e60a8801b1296002c4948665104a28ec1838487007206b416682d305a20d1447c825f09f201342fb85050d0e23943e082e50c0a182c37f83d5129d0b964118aa51056319c00d894b02a211d401c86310c5a118c2e88575030624d423484c32292220c724425f803630f44a541ad80361c6c4a540e5999a03920b0c69102a22cfc33e415184be23e40058929003605844a6894b127e06b40a889350ba21bcc331416184be23e449f81ad02c2253c01c800b0036252c2908fa71f063dac38382cd123615cc4e382eb086215d42bd8b73097218fc72a425f82a224fc0d682e5104a1ffc51d8161129e34b41b3825f12910d9e49f81ad02c2253c48d820106af11fc515432f9e4e0eac2cf8229085d06b600589290036252c13a81ac82c30544172816110550b9649a801b1eee252a0b0c6090016006c4a5892902a224d40b085d1065e07ac3b3882f0e4e246c633890b127e00e47378b9308c617d40d2801f119e12e415b88f905ca253471c869b0d9215dc1668c7e865f054449a801b1296174449f81611216239419788f90c3e177c4a48669067f20ac4e08b6c865f054449a801b129617440b0890b127e198c48d882b13820b944a6869b067e0cbc4a4433f8b0211fc7a3432f8036252c0a882d912690b9600d894b02a224d42e88663104a28ec00590ab12510ade25c828b07c505860a889350036252c2e8800b12520c2c13486e682a305844a481511216181c00d894b0b8a002c494826915ed05460b089490036252c49f81510bea0adc30081d7129a07544a78c3b12350ade274893e82a313a41d48949096a002c494801b12960604472827f056e0b942cf863d0c96160c2c4912702a21e72172c4b5001624a400d894b030a11fc47c8ba71bea3e1c4a68089143d0ade0c088e5001624a45478dd30c9206145d388f90a4625320c0c5eb03010796646894e82c30aac49f41518136027c15b40e5845e006c4a584750fd20d1a032c47f02a100e601c8161129e314c00d894b00ca03944a481e50e0e08bc332882514761ffc12fc94d045e006c4a5800b12523a742fb849f112e34ac21e8e6883cb07944a740e581ca00e40b0894f18a6063c32c854704be1b8448d820502b2096212fc03902c2253c629806503cb32dc76d403982c2253c00d894b1216079449a85d1001624a41348669104620ac4e08a871292195c4ca8423001624a4297806502c2253c629890b03ca00e425c801b129609a449a85d10cd2208c552825f095a11cc48d8ab70aa63bd212fc0e500ca0ecc4a4858108fe246c688870b0956154c1ab4039926a006c4a582690ba219a44118aa510561d9c3f380390cae02b435f88e483cb006c4a5800b1252242c1348161129e152462980650a5e1bac415882313822a9448d81e508e618fc5d48ab7119e156c23f893f085a0ebc14f8a2711ca3cc44a441e583ca25340b0894f18a6019437588251476097c151c4b51846374212fc90b03ca097c49f429f8986009c2f583f484bf006c4a5800b12523a747bf41e582c2253c38381de835b097c47c416182c2252400d81ad129505f62798b3682c3002c49480e502c2006c4a5826904fe09d448588e51fce23e20b0c52f17ca19f20acc20502fa12ec16540e581ca0564197891a82b30394030815881cb05840058c53067e006c4a580650a5e08bc07285d30b8a2394124894881cb006c4a58c01129d019622f806503ca05841728fee80cb181400589290036252c03280e5129e314c30d89490b8a077c4a68e9d045e17dc44b8e3d0cc5077e30b891a81cb1b340ef40658dd2253c34886050036252c374894f0a5e1b544238a6708be002c494836701ca1894332801b129609a413f828100c9002e005829f0546077e22f83670c45019648588e50a4e233a005c2a3053e006c4a586cd0e1e1bdc62986ef0de2077c30d89490b8a002c331882514760ee41be855507ce01944a643e79a3e246a1dcc343059a35741dc400b853e0a8c62981df0dee1c3c00588f90036252c12d827b08820dfa151c91b0546253c387842912160ac44a6868b12923a741f3468b8546253c65b86d085471a344a685f7054519de14882050d8d149e0c68c448547006c4a5829f0c0a002c47c8343054617442e2893512920aac3f3822f00360bf44a542a38d1608bc00d894b1ec2198c412882b104628ec6338a130d5a0b54151444182f6233a14fc29f0d1a2532151c6a51dc6006c4a5822f0daa33fc220801b129608bc2828419127e19dc315870912910a7e00d894b045e002c47c83430bee0a8c37d8609104a20ac4118a3b18ce284c6ae8c19191a2f8416a84410a0a106449f862b0ba224d427c84b5053d11060a681bd03a209743b78b0908823eac0f642a38546253c38785270ed21bac4128a3b1aba246c65b8d04853f17dc00d894b053e002c47c86fb0c120754412882b1046252451d8c67142630645f0852f0aee05ec3828487005e18ac384c5d1055624d2382c4b3119d0a7e14f86fb845e19f214fc68d0df6253c00d894b129a08bc23183431056208c6338a130c1217dc6468be10c623eac0a681ed053e1db237dc01b12961a344a6822f08c6))))) (q (q (q (ReplayFast.packedGroup 6 0x3bbc0268d8482b7000c00c800b038220a436d8d5c8293000c102832d0cb202a412c8957029236ec0c788eb12a6173442c41498cb20cb40a4869f019102a619682050d3e02a20a4c149065a081434f815b01530b2c00c80a882b7000c3028957065a081432c825904a62d6c12d86190dc50526196869f0032017c0ac869f029240447e541498cb2081419682591d4616d44bb88eb0006255c2e98659040a0cb4129825b0d3e05240f5858b125d052600189b312ad044674e801920cd03a60a4819c8193314c38140c58502235a039c4bd071d01560c6865b02061604228403f807a4474479403d84ea2c744644017892e1ca2001c00300a9004600c800a800700f4062801106ca005c0f38717000602541548e1c8007032401e820d02b612dc00186a106963892001c07305f603140c88e5106ca00f400b815b01921c5c088803f000627e41c480e88323002c00880c506ca00f400b815b0fb6170c03982fb032e2d320adc36503ce03140888a630fce3a62064c03d06ca079c062801700e604440088e352312298c3f38d3f1282170c517403d81920d940f3803d11e6249c0c8866702b506461b281e7019200f449384b711e6004442b415b819200f4464836503ce249c25b88f3018a24ac01f800311be056c00584790a9e1324492415b86ca079c064803d07e2249a01ec36503ce01cc17d80c50022068401e88fb11ee12dc3ed85c3214214bc299800b1c4a37843d1403d86ca079c03980c5007e000c008888114c602543f38941007a164a074c56716ee31ba064c65f041e0d942fb803f00060c2c0648111148103260f3803f00060c2c0648a63177224fa064c84514761f1c27c8111130a211c5e780c9096e06d2064c4f9018a23ec34e8b9111e9031606285db0556160407480c9007e00440c840e9818a080425b80e90016293c71240e9807e000c03982fb019203143dc8011110222240ad80e8836b081c149415b80e614cc17d40c9818a18d42f180c500221f6c06440e981d22f82064c03f00e60bec06283890222056c26f884717aa0afc36e80c90005056e1f880c482af1a6c76240c5854a0d94039803f0006031449382fb14c6002c0ab803f00060314493830b02b60e2464585f70896212447b8c67036a2e4c471415b807e000c0ad88f7018a36e4493415b82b6238c35280c50925056e062819b0baa24cc039815a841f01cc29f40c5818a00fc0018a630fce0044107807305f635445f0884721862aac3ba420f807e02541c8415780e60bec185836503ce055a0d0c7170cfd055e2628d1b0f0903a64238bd501933b04339823c810f117c229857680c710dc031403f810e0814350803f01920a6414680e91cf225d2074c0c9051a021c14c86a1007e19e4194800501d237844ba40e98a1a3a32064c03f010e0814350801108f6193c00884b722e20f0c34140a982ae04b461d408780e6021c1b2409d8d26169a043c00b010e00fc57486a5096e02a417d80110556176c2c081a110ba2a4423f8c35048a36641d1809d093a13e4064409d9bc2083c04e80e90b35083e4c182c081d30f7c16040c98a66326a043c03f15d212dc17d800b002e29fc19a8b77010e372c46c85f70cd9021e01f82ad040a0114227403f80e6298c0438a310192079c17d8d5111c6002c00880e9041e23dc3a187df007e07ac49985f70baa3472107ca630016021c51880c905f6079c6a880e90d1e08342fb8ae1108e21145e78a3b130a1f7c01f83610a6903a664d82fa810f28c406481e7012a00440438a7f0192079c49384c1041e03a447b420f8bd229fc14b86290982131c0158e2c83cb015448f41ad8942129c1d5859718e5054614581ff13ce261c641410b93d2163c08540f38c92125c1d589fa81cb160431e8773152e0a2c27240398b06145a00dc2750cc6209453a8db08017006c4a580e5129a00e447c815108ea002c49480f304b609a413f82811216239446790ff030616a404480a11602264c2e181618b3e05061ca8c6081e700e447c80e5129a34b40b0894e807303944a680390036252c0a88475001624a413a866512362094411882f0d3628745098aa50e4e21e40d680f30c2e14942ff87070d92253c1668ebd14ca00c429e8141095d06b620780f38036252c0058929123603944a68f9d04ea19944118a130d3600e468b870703c9039601c801b129605440058929090e08bc3328825104620bc50e89950e4e21e4072890b01e623e4905820f09663fe4109907081e7006c4a5822f001624a433280e51216209451d8039035a23940798c18835b006c4a58151045e002c494866501ca242c48d8201104626544128a1d007211d424782a1136e233a072c0e502a2006c4a5822f0cca209424381ad0b86174c2e285d111ca252449a8f5f0666233c25988f881cb08bc00589290036252c0a886651046284c4128a3b0d4a253c77c80e4835b006c4a58151001624a411786651046284c41589c1104a28ec01c8487191a3064855894f009a23e442a84bf11c900e601c801b001606b438c86cd129a05444a58929045e19944128a3b060e121c8558d5d11f20b3442a8cb717dd077e0a4814d1b6906b60d688f90036252c1178665104a260400580390e0e253c40c891b040a1a6c58d41ad801600e4383894f12361a6c494830d1032006c4a5822f0cca20ac633830705ce) (q (ReplayFast.packedGroup 6 0x17d415681d31c1e17742c082f683a7033c2fa84dd0d2e1c1c68b8fa716ea349457281d30531137670780cf803223640c78d71176628f400c88f311b207ac0c785d31ae20ab432b80111766033c08888ff0d561ab4104c4fd202e23dc1048356819f20bc393882b18ce1a5c3838d17059a033a26ccca10cc9112e2258b32899723fc27c84fd1af223da156c8fb0032063c1868c2f08520ab457b44298e0e36da20dc5eb0b410fbe33084fd12f900661f7870f0836314c00c88f088370fbc387842911e10fbe26e84cb031e170c18685d10ba6195c36882b111ea236426c88850cca106c663832507de22ac647800489bb063c265866087df11b42618ac0864b0554387832503e60fba265c82508973afc008441b91de314c192870f002211e4297818f03e60fbc22582a70835112e62983250e1e004423c852f06fe05ec20dc8c317521f644168665031d0fbe12d8eb5198d0bae106835a84cb25a40d08265036d093e3308825143a105a07bc62d083618ca060c0c1124a093c44b892a818323cc13d88c91ae2000c127825b07de0bac26180270182001449585c509960e5422583a9124e3c5407b8c60889724ac2e286370752112a265c46d0bd60fda1f7c00311e609ec46484c304b635c401380c1075e132c1f7846d05d60012265c3a90006093c49585c50896044448a807f1dc1112e421892680ef0a1c03b440d8b9219521f6c3170895006e2e8801a835b11fc0d6432d8c320fb2056c0ad081903962c180e480ff0cb403f44c989961a8a263c4cb0a5900262658008801713d400544c589da002a260c4f10015043e087800a820b04140054407880e002a25fc515001512ee28e800a820f041c005410d821a002a202c405001512de28d800a8967151400544af8a82002a255c5130015129e288800a8927143c005448f8a1a002a201c40300151206240800a88f711ec005447d8d32002a22fc6a1001501de0ff807681b71a4c06d445180ba2bf2227c6910a55112e1488d42823311dc08c40d18d2603420d1c1a303390d8e2e78362888338840ce443d9392067221bcde5033910be34d920c885b12d44f641ad892e06b2167c5f9059d108e1418ad687db018426e438f85560e3a121c11304850c6e2eb87cc80970c6c02540bb81760fb2206c24920450fc64cc815887cf0a844da439b8bd60e6a1efc29b0e690f0e330819c81cb35f407243b9863e19da1dac58109d50a3e2f2828e87230a2435e40078c7e001a1c4c2870f9504d601a813486fb196c63a43698bd64682070c5dd01c10b1e23e82c686b3177c1ac4367854219ea049c58101250d9634f84e686c341740ac435ba0d607921a5c739032d0d163998190866b138c0f24333a29a14fa194c96703210c364b6818e82a7054c1ad40ab815606da182c39f1cad0bae127905d0b8a0bac5fd89c1105625c2175c0031ae2093c82e8189046a096c4b8882305d60b9650983b5182e2c6429e8518849f23cc13d88c91ae2000c12d800f124a096c0018d7111e609ec46482e5229a06341278c45060e0bee4068b28849f096c0018d7105ca45340c6865b1dc21824594882314262b8464586d500160c1c2978cd516f2093c325864d0c8e044c7a185df164d0b960c682e485d724c4172c87f1229003e013800e857f13bc005400f8bca003a15ac96d10b24172159c4f70015003e0c681030ff2071c0078cd4855b0aa482e800303aa240402688f083ab17dc0ea42a991fe067413a892e854b04440ce8add12a5000e001896482ab000c0aa412f800604ba14cc0030bf50a5e00189a6851b000c6e74267800629b212fc0031e59094e0018cda848f000c8a84245800615a20e0c003038108be00190828447000c86c421380062882107c0031c1507be00182b483cf000c38c41b7800623a20dac003125906a600182b28343000c487419d8006255a0cbc003127106460018942831f000c47e41818006234a0adc0030cb9056600189508293000c7da890f03de24b207ec003009a247a054c003179e299c3318d4880330174030832d040a1a7c00c81591ef5013661d8659040a0cb4054825304b21a7c07e81d70c0610d4026818d02b6064456f404d8006006434f8205065a19641658ca7025a002403c808501fa075c3018435244217d416680a904a6096c0a481110c9e12840c091fd0d5a0a2441e804d18ce254447485511259060632c869f040a03f400c832d059604b40048085030202a412982591eca0da47e28197173106062c3864e81fb02a40c080fd02b71964102832d04b21a7c2d8818f019103f600180a9040a0cb432c8181036e1a7c165812d01fa0b34129825b04b2052400c86cd0222329c2f780090326021403081e321e63dec2068fcb06d214bc2a9855b08721f54793815a83030814196869f059604b416686590152094c12d8259029206840c68289173606a418285a1072a06740c080030e36254449c8dc71ab9067600c86cd10f61c6c001819c8343000c102832d0d3e0b2c09682cd0cb202a4129825b04b2052400c8111032e0684653800916b63dec0c880791f960da42a985570b36099c02688e9125a25442fb81eb0b9247e20adc87b009a056a0d0c205065a1964054869f04a616040c8859a833b20a44208942832f196403081930c3216041238fca8323088c4cb404d822219944128a3b0d5e) (ReplayFast.packedGroup 6 0x214a034c47f174e01a20a8c6591ffd01a623f87d50bd611fc25a8e8302c601a40e981cd02a2256c24782ab02c601a40e9811102a239044a9415182c601a40a881d389f2067429f8c9b0a66123a0e6c25b0b0611fc25a8df5224e01e432586430c7a0aac2f5838f09f2058c0398cc704aa06ac6e985f5006a0b240e6882502c907360888a3b05d61aac47f41658cc20c344b883f082c717ac23f83a90ae225bc32589e9094237a49104069802211e4034415188fe19944128a3b054501a60a8806909b200420a8c2ab019e01cc0a88011022205640c0847903ca01340d080b7193e1d143e984cf1ae501a6067807302ca0604130816300d10596067913902c701341ad40738bd60aac013807280d317ac23f83a90342058c034913882a30044088819d12a6235423c827b1f09030e088819d12a60aa415c40b38bea0a4c2fb819d016606442908fa70a7e10a436480c302b21824348852108fe2e9c0cb85c7153627044248b151daa07942978f9d098a1304202810e8187148415585810cb6168c06181b70426177c12b816481871b240cd847f0b023d545df8da9007102ce2fb819d08520a4c05984f70bea0a4c2fb819d08ea030c28e853f0d2205643038151094e1b240f28f9d039a34840cb41cd874e11bc21c8405040a0e320a8c5f50bee067423a80c30a3a14fc0af8158818702cc2fb819d0526030c34b900d03a5030e2fa82930bee067405980c302ca05440c3847d039a11f42c0845503c312045df41cd8b02196c1d0811303c1061e29f86090a7e1a4423a89ce82cb16044bb85df215e16620a8c53f0c1217d414985f7033a02cc06181970b0211d4129859f0b32170c2ef81b7030e11f40a88715063e19c44e984f9171a06140e6816482a314fc0a881b4830f06dc29f8853036a054425385110d9105460f58ed5076e211c3b28aab17d2359c0c083cf02a2061a129c5f5052617dc0ce80b30186160424383ad070e10a47a381e4818716042a183a7073e030c0f241e18902193a061c1130d363d1c1298f9d010a0b12059c5f7033a0a4c2fa80b3018616042a183a7073e044c0f2869b157e3d1a061c0c30a7e182405985f7033a056430e869108da11d42fa81e505d2078427c84a70aa614cc76a8847108a2aac3ee84d307f227ac23041e183ca11d42fa8beb1f3a0e9c217815f0805030e2fb819d0bea1472059c5f7033a0a4c2fa851b0cb60f6c2fa82930bee01840ce851b018614fc304853f032e06dc2ea858108ea17d40f282e90d363d1c26a871509023b540da884703d61f243b283b703c20f3c27c80b3030f063c13881a482cb063c0db8487030e1bd41bc81650302096c047844289ab1a6c7a3848109aa3b52061c5810186177c273451b832e11d40ac851d0a3614fa28eca0b066d146e2e383b30d22308228bc45f0989145622f82c2870b144c2028385233e011a289c45f021e1302288cf9d03c9143e14591e689bb20ec42384dc8a1b185c0f244f784a60792255c4930956011a275c18d1a0d0bde004807885270794149845f09d6214c17b410d88be043425984f5858a193426044eb834213ac001829300220914401853e89d717d40f2829305ee12a625380b28527079414981910bea17dc0ce84a9141614fc1228c8d08ee1f42254c1e50bee067434d8852888706040c887b5032d0bc6130818085270bc40d085f50bee06747d385210a7e0914646884717aa110c10382930bea0bc42fb819d1f4e14fc1228c8d108e06840da8bd50952063a221c521097206040dd81e50166063a178c4eb032e17d42fb819d1f4e148442987150ce21b2c22182f10a7e190c1d585990b861fdc22a85df02b113c61d987bc89df1be40f244ed9f3e0792275c1a1096a17d415583a902b217dc0ce86070a422e9c52686490e2a06d41d481590cde2d7460381b689d30b840f24231845a08c40c181ee8187160432b85df049206344bb85990c320e0c4ec900d0226030c12c42af82ea0aba273c65b031a120a272c58307461662271c5810bbe480a076c0ed1b15137e23d8f4689bb0f5458c44cb8d52054225bc5f9037912b601c809e88970fe4262444388fa1b0c36084b713a509de13b818088531a6c0f2438d821e0b2a1c5c20505ce28da1bac2e703c90bde2fb819c83a71c1c0e94209819e34b41044299809a2482104c04d06e9062e33288251476045e6fc8c18819f032400c818f11b2174c2149049104626544158c67104a28ec47f8d7111e6004434a80cf0bee3d8430585010a060b8c5e09017088601340de88ef01720e72067c8f311b207ac0c785d311fe3f8482440c9855a0064479818f0192186c30c8005031616d4067800305023ff446140cf831e033c156818b077623d400884790ba20e2c1c1838d075e032430d8619000a04fc302801911e619a4412882b104628ec6338aa51bce12b429885af0062045c4c988ff05a60b8a0c5c019055a195c0678585041216f40c680030896063a064c2ad019e161432b8019031e062c2e085b721c206342e1800311de198c411899511e21a7c5fc80c883170ab406785850cae0efc10485b9031623c434f8ad1019108262ef82ac819f033c4128a3b003210a447f82ad0022306410482e2819f063c067842905322ca447a429991fe0ab400c818f0022132c61e85df04b6015400141d38cae3b7c37e40cf819e))) (q (q (ReplayFast.packedGroup 6 0x1a4c17080f4826b0124131806302a904be36b830711e20b841bd40f58e2a129c36540af8092098c35280af104a28ec17140f194260dac6678314815f026c001817b02aa0124131825b16520d2c261866100ba0c3204dc049198e0bc40c7407388ca184460881d880bb33a4508912707760c1201ac05d02aa012401a826300c70324638405d806a331c0aa805d068a018c039834a80c70f1c0aa8049006a098c02e8345198e018c001825b02f612e404d86010bfe11c413c409b897205ec064890111fe34cc0ea88fb0bbe160423f8a5d03ea075c69b8abb06ee0e8c501815d013603d202ec05d02aa03c41a585eb015d03c601a81550092098c0648901000623c411b83430ba22ca404e8d0b1e2a209422f8381143a28ec429878f05c61ae416b40af806a000c0aa8cc706d2009c0248263019224044788237013a117c261824b10a6180a02ec155009200d413180c91d9624046ca8c8c806b04bc0ce80af0222070c024818f04c2060403185f502aa000c12d817b00ba00140f980f1108a00d46578376806b0794057812f038617d40ce82cd1a8e20ec01a825b0006063c088804904c206040bd806300ba00140aa81f301e221147cf843117c214bc2bb82970e8903c651d86ad03ca0b3418c837680bb02bc09781c30bea067409a82cd1a8e20d450981d7006a0174024818f04c20604001817b0222055412d8603191a2f84218842b086a08dc29781a70aee065c25c8297068a13c40788158826b000c0aa804900c6063c1308181015e070c097819d09de05ec2fa825b21e204d40239221086a06ac4228a3b03ca04346e280d7032106ae0f28ae1021904d6699812f80c604bc2778002825f000c2ff815504b61a02057c00300c6091c024818f04c206040aa825b02f61c3c1bf813503e60014629919d0af610c42384063809205540018063019e098c1308181025e151c0bd870f0356090405786fe8483151c22992210af506ae0fa81d71ac504be4c982f5025d018e0e181550006096c0318cc702f606ac25c824100d20d2c23f8a5d165207d40eb882306ee284c65742418082028c4ce41ab868a0124031826304b6000c0aa81ab11fe331c0bd81c303360d0c3048d3305ba09040239221081e11ac0d3834b0ba22ca43ac882b0a0e319c151c401186509060e186090d22331c0aa800304b60da40fa81d706960ddc5948307142d06ae2ff82b880c7070c030804902aa000c12d818f04c206040bd82c5132604440ce8609035618740ac8063068a0b741208047244211ac21581a70aee11840cb8297075e171c610424180c2017c2fa804503ea075c0e383770aca32ac4bd834109f213f423983f90a2d018e0ac860913260674088817b0bea01a425c81970b8e11fc52e806303ea09042c881c7093213e42b2424182b205ec02281f5038e484415141ab838618244c9819d0222000c024818f04c206040bd85f502aa096c0d5804503ea071c36b8565108e13e45ea824105d20c4625c82fb88fe3bd2174c04903860b941a241ab82aa264c0ce80030092063c130818102f6070c030825b008e4884215843501ae0d1416e80f18b02177c2b582bf206e33ac0788481098a18ec2ce81ab09050b9623a82371c050b7629784af09fa326a06bc4b901ad0b16001815504b6010c02086030573018402f88531cb61a02151c17b06de05640cb85c70c1a1b5c81d8564838f0c1c2768376815f0c740f240498342331c001817b00920d2c2e8825b015e244c19282b1022224443308c530e1e20944158a3b18ce240c18e837b06fe1da40f481c70c0a40f2057c1a1015e012417d834a815f01241a581a10ba2000c05782b110a6070c23e86090cc228542f641c98bfa0742057c1a112220c1c024834b0ba2331c001825b02f60724330882514760a8c1bd83770e1e07a405781c2855f12bc26242a3922204443bf429f88fe0a4a0e4c1a100920d2c2e881c90cc10a4e16e82df14b907260a681a1198e000c0bd891102220c1c477834304b6209451d89030392244c18980110e1e1e5439e837b03a2103c7cf41c9829a05540cd8003068607240f683110f261db20e4c6d3122220ac63381a100920d2c2e88c32838f0b341b68b8f0d5d0666304862c81f303e44578578809306840248cc681f70bd406e404983320554001825b0986009c0bd80fb15aa012418291268093055401384c304b6000c0bd8f4f034207242378ad5016203ec1d783e1038e011c05183451e2a171448683bb009106660aa800304b6130c0bd829f052605540138003098606840e4846d04b605ec14f8005033217941f9839f009106660aa80030986096c0bd8199053f009c15141c9998e05540138003098605ec12d81c9053e0a8e02e8f4e853f0a7c149c199098605ec01383bb00923d3a0e4c4c3004e05ec07d81c903ea17ac12583f507ee011c1c1809684f31c545c6857e839317ac0e44253804e0e7c157839a839b17242e281b6837306e403481cd00520d0c15584b502c60e3c2e1825284ab123c23d87d484a7094c30381d30cc620ac4e085a5104617dc475895b16820b92129c5f712a506e603481cd03a600a415583a9090e12d40b1838f0222170c33188231426094c4aa89530c1206e473a8ed509a23d82129c1d30cc620ac4e08c670c0e33ea0e9c20d04f202aa0e6c16303a635e20b1cba70c8a) (ReplayFast.packedGroup 6 0x6c01841138902144a086c665104a3c846f840c1937a127203fc0cf04b60084138821310fd00ae0918210802f27743324015802e148400a802b1ed601fc5f38b751986011c09b847f018103ee1d48780818312841d1858d0226054201fc0c105023fd2015c47f0055003e14a800e80572e9c23f8017005600540f2853f032e148434d812d02b23bfc58b80fa807b1a4c783402b88fe148477f803d0056248c00b89dd007e1992015c03d002a44ec23e8521002e16047aa83a3226e12840158de1021a1b1201ec5211dfe005434d812d002e03ec0ab8847179e299c82d803d0cc9055e5708222825b16047a340fb82ae1a6c29080fb0d92043407fc107132503ce13a80c0802b005429087071d2a0cda00ac015015f12e429082fa802b158c00a82450a7e005c0c781a103021e240dd40a388ce39d200ac015002e0084332882314262b84051409b8d2a270a00ac01700421994411801501f6207c079402b88f604dc09680af0941005600b847b08fa00ac0d480210a421b14364809b132618040868de1020e0054250881f0aae0e8c2c88597098a102403080ff03963d04334882301e7284c079410d88f61304057900281f711ec23e85211f3a026c4e68d3b1c0a002a079cc8d1245005e00b89e70a5203ca032c66910462a9438f893d076214c46b24017802e14840324017892e005a06bc3c9093d005e6968017021a11f434d80fb01ae04e40aac6691046284c57089228273170c30f8f40826b101c1574017821a1a6c491810d0c8a36bc23e86470c8603ec06b801704621ad40538a450b8604be4ee8668821b1b2438081ac81f703ec08681b501f606041ba812e81e7279c173847f0bfe0eac07984450941019625a8064825f3dac29f8609016611fc8c88ba7036e065c2ea83c081f734b429f81a1036a1e940c0830b20de323206bc7a501f6052c0c180d70086011423f85ff033e297206bc0fb01ae07fc12d89e70ca608b411580a7008e05fc0a5410d8716079207dc0d7036a132c0c0827d036e43fc0c1919113d2029c6a089e681af052412d80d701f2096c0a480d703c903e67a5891481af0b9c78c40c984ca25ac0da40878a7e09d430582231cea39bc2fa808711d9028e051893c810b021416540a38d2a11e429f8b0f1651026e23d809b1bc2002c26084272005026e23d849d0942155c21384c4812f0f2c5c1405f845a11fc2058d7c806b13f43cc4021806a096c00181550136008402f80970a7e028c063c011004e05ec261870f19d203e47a78139098e15242378ac0814700840348154812f017c01a819d01360554010800304b601a41a285eb06d2009c2b5817b0986092c2558ce91e9e011c87b8137021a079201ac00302aa026c01a80210e2a03ec7488e1708de274a010c05f006a026c0aa8003004213a407d40878b02313a024c69f0da221c40ac40218042004402f8111032e01240ac85c70691012601080490d3e1b44001404980be0792010c1c30c12070c02f819d0222065c01a809b0092055400180c709f200842e1828d0b8e056405183450a0e13f428281d1010e03d404b86d6810f055404d803501460d1402f81110092212c0f280870a5e0b947b34097833a141c088819b06860c3c0f280970a5e1b5442288491476319c17f8401016618c2051c4b908fe127427180a314b9025e27c817b026a021c27e85030322074418a84b901ae10ec7098576810f160404b8481098a435c2cc4021818e017c0cb81c300be00844248c67010e017c0ce818f038600844248c6700060444024815508ca119c064805f033a05540cd800306860a8a064c19b06860b5405980c8804313e404d800302f6017c0ce8111031e055436a86d70a5e079409a802108c603d42bb81d10972141c1a240218a5e04d4066819b068604bc010413589f214142808191058e11ec289412f85aa02cc672402188020dcc0e886330e5a202c01087b081eb1b5458486d681931ab4673883514261b5c0f6830f09f5031e02f8197018e017c0e1819d1936070c299846708ca017c024819d022202cc60c8565107a0c3c3aa81fd0f760ffc2f940c780be06740e181e50136000c0bd8111006a096c06385c3051a02cc60c8c9b0aca20f4297830718ce18c40f48377038e0b7c299849309020e1426240c78166338a043c0b30c55018e29784c480bf096c00181550136018c166815d068a05ec0248263019203d409788ff11e204d41a581ab21e23cdc1bb81f312022ca44118a13154a031c22f810d000a12e402f80871e9e06fc0d8847f0b760ebc711845b1ace13120d5c901060e2ca44118a1302eb31c467f415d800604d41a5804904c604bc47f811100c60d0c594882514760bfc50e8114826b012413188f102aa018c166809b0006096c0bd88ab026a40dc1604135804e130c87b8f4e80bb05ec261805c825f018c1668155006a026c00180fb8e2a358c36581f5171903d60aa804904c603244808dcb061a2fb447d40af898236ac005409788f61394289406382aa012413180af11fe03d4594834b00c6198404d81550092098c0648901006a000c2e1830d025e16041b480fb02ea150c1cf8253012e02c481b809d097604f2097c04904c6026c0aa80030ba20c341a5858106d2037207ac8231426012413180af11fe05540648901006a026c001825b02f61c5409a812f11e2)) (q (ReplayFast.packedGroup 6 0x38da0ddc015067104ee09d86208357000414c403b84b6008401d81d2833f00541ec416588ea04620b1c02103a6196c6a5828f031a161412182ea81fb000407e415f802a258a048c01505aa141c048821882bb005416a8a3f024a27120abc015162104b64128123802a306a08cc0150cca208c5528a130fd60d1a088c0011241042610283170a290056088800180021c5400a850c81ff05cc190837e802b0004158801481df12841d1810481cf0e8c70240af863e1b1a040c61301550056000808110a611f434487150c2e005405740e1965225c449b866b02c902be48e89190b8a27fa040c0010e2a185c040892280bb0a9c02e40818002214c23e86470e2a185c0408f23035202862e988dc81030004429847d0c8e190c570884714ce198433285c304b600840778f6315a61acc0508d5280ab1a4c11a83430fd6146442840158002214c323871502c6015429088bb002a3c8c89d401580021c540b180150a4222ec7a081a91245015600a80010e2a148445d80af1246240c87e845c802b000423e88528003005400087070a1900560008081019e00540798665104a0044366805481bb38cc0ac408783fe0a2402d40819a5a000202ac69510f9014e19882f680970914645402981620272004c25b00423d8c0644001810e039c040800903ca000407988f080030004013d143122900062f590ff030646441c881371362190c4c98000801302040738087002a00240da853f0322182423a80dd02b200a40c78273041e06040db84c3004e17ac1258f9d02be081434d81ab1326041c164402981661a6c17381bb036e26ec20680fe801302040738087005200241b080f31d960c34330882314260ccc56e853302310026102869b04b60b9c0dd822d029602844dd804b00a6002407f402984b6177402a8d71029600a4237850e810302040f280150102064423a853f036a039c043860901ba05640af80150d2206446ca811881bb02cc102869b0bba16040ae812d1daa21240848c6702ae06dc0f5863108c600a46cc83a7073e2afa014c5810bba1a6c17380ef1376037402b898700520382040c0811246005404080e710f61364091415792ee332c0e141098cb60df42db8aa707760422091c665105627040ae81c68207105c5aa408182ae245400b80e702ae3c8400a8087123211d4332882b1046319c509836b024609743df833d08fa0f1c3048c8d060e020446e85d303d639bc07b84688103196c2c0810312ee3d6c040864e82af039c0ab819f08ee13620e1c12d12ee3d6c040c3bb010106ee1739190833f021c332882314261a4408cc4a70c2e2c54520852f060e067c0d58f9d08de0e9c08c843882af00540ab801702b9055e348860912820ca44bc8d9d105627042d284a51f09039e04380e7004205241b380c881cf039c1228015032206ec29f40e7810e005407389271262182477084750cca208c5098ae10f0632345f084a70c2e0c1c297819f03863e1449540e781ce248c79089a50c121e0a073c0e70cca20ac4e08157038f11344e4895482af00540738665104a29d443d8c9f010e185c25381c302ae264c35d8901057a041c0bb89bd0279039e00a81c70c12039c0f484750d223e120f4cfd51ef1039e30489090652039a0e3c017010e070c25386170cca208c5098c8d17c20c1c297819e838706ac112854282fb064423a817c835b03dc0d641bf883e10845c541bb88ea1a440f841b18a5e26320d6cb550c65048e7908ccc817314f405c8b0a810f021c0918922835711f425386c8811b13fc0464123810e048c0f2415199ee06da091c0870246174448b4123802a021c3048f210cc2208c509891715c21e0c48c891508fa182479086611046284c4158c671bce099c8278725024607844784119880a044a043c015010e06d405981970a7e0644304811902a22c5c5708159108e2aac6b383af12ee06dc0bfc5d514a5054600a80870322065c08c869b02a2171c0958158823311d408c4151810e00540c884750232021c29f8197002a064434884750c12057460f8158823314fc3048691048a380a043c119002a05444808931066621ec26c893d0ba219944158c670f66021c111894710f61a6c0d5817f0cca208c552899510561ecc6338825143a174400d823b082217c417c84a30e5e2ea40188397082e2f047304087927a0ec423283d3072a021a0d5c87b1f2105fe095891282a304640a8817f0ba223d4079801682ff054437681190d36120409680210cca208c50985d1124a0d7c4834151802a046430b8661105627040d484a702fe416c86480f30cc220ac4e085350d22208c5098609104a29d458a8a410a5e0c1c0cf8beb1f3a103c0ec8e4b02a20c520d4c9dd0cc105fe34880150cc21a6c59f817e82472f84646814d0245067e34d89930d76041c27a417f8c12249c073812b1211057634d812b890204b208cc6170d360054173820102ba06d40cb853f0c1204642e385d502b206dc1f39191012608c44c9812b137504660cb811902b21fdc1d980ff107241d208cc197032211d434887250166185c0ab8ed50a66294c4238a13023206dc55582cf00620f9c0becbfd0301057630b801502fa05740ab8695002a21ec588417d85ce1a6c7a086ed07ce060c0be89ba81ff03fc254415d8cc227740abc2e70d3612a44c98107137505466d881d08247) (ReplayFast.packedGroup 6 0x146204ac8c30cca208c4ca80a301c2278200ac05d0146005446b8665104626544918d4b01e1005602e838b03360d0c09180950cca208c4ca80150ba2122200ac6651046284c4128a3b1056319c53a80e30c1217dc60c8015083239d204ac0a301c2048c0cc8665104a28ec4158c67120e099c04a8fa105ba0462133c5d1090e17dc19e85610c1208ae6f3823883331994411899513ca240a091c0a301c2066c1a183c7055619944128823105a28ec5098a6f0246025413882f505ba1d74012819f2436030c4624123a09e0bf2070c5df0b02196c0c6855f06b225dc7878d8b1a0e001c7118a831c9a12cc159405d81460174070890111ea2ca44118a1315c20384051805d120223d45948823142620ac6338825147628742e8819b06860dd462a88f70e8e053c638801481c3028c02e80e1127a1744594882501360dd409140e1814605ec02e823f01c2066411580950cca03a42e88267120d08ae05182a702f612e423f8293062213e479b84e321e217d418386090ac903a633180e9039220944118a3b14262a9423c835b0bda0cdc0e880508333245c2e8822a81c3028c0bd805d047e066c1a183750cca20944158823147629d46338a13132a038404a827103321744061890683331dbc0f685f70331038648b85d101c108fe2ef85810cb6352c0c6835912ee31146c582570706001419d82c5047d0a560a7811880df004c037427b8bfa119c19e841d06350386481891901d6038c0704267904a208c51d8a13132a09c46e280eb0c4e0c5429b8f6c8457240c074c66302ba208c0748a13132a0a8a0a1cdd50689023e04781430c5d04ee178824680ab2a94509847900a904b622f858109bd04ae22f812a81d31c7c0e4803081c309c417a80510029028e051824304a603a4125827b12f2208c4ca80e1025a01340f9412d814603a4125824304a609ec09d897881d3028c1218253068604b40e98215076e208c4ca80e10456013407482628457028c129812d03a60edc09dc82b1382090c2e28b4d048104b6051824301c204b4008804d0042031c1c78236825b028c12185c5066204b405182430cd6225c11b412d80422bda070c0a30221031e1538069018d028e051825b004204b447d81d304f623440bd80e112aa1c3c1918485009a10cc81581f518a61da409d822a81c304b4051802111f6074c13d88d1046a19ac376893701c2209441588231476319c509860917c232346f38d5d0a7a0e92096c267055a04b2133c0a30042074c13d826703aa013414a42678146074c01082eb0cd6099a14ac8d70cd6088a051c0a3055a23ec096c1d51201028e0518479052a04b41db429593360eb414a8955009a028c04d86ed00d225041c388d1054e031a14ac0170147266c1e0834f052a0e0429e853b0146367a1e0c09102ba250412a86ec81470d3c2fe8f39128211ec24787d50dda028c49b42958c120d3a0a6c823142618347b6814d052a14621d8c9791046284c4158c6707610e1e23b838684e30bd416e81d0847b09c470640e9a21a0354074823c876f2ecc4bc88e6876317143068014875b266c48e429f897205ec14f83ec8753075447d439b80d208da00ac1d108020054319439784ca090a13bc61304ee063a1b4c92306d23a9215ac0f30569071e0e38b24871f172c04d438d860a3d321c5c479025a19921c3c4fd13710af615e8246870b09d441d41c7838e1f121c0c665142a3db21bec65b1fad0dee22f84c1098a041c656437786320f5a1bac48f08f63bfa171c2e310750dbe51d87ff1852086427c844a86db0fec48642d985b224921b5c15d06a1039e073811286d320ac4e0891d122e431c54e436182de06f42808c28824721ec09140f587420e4a078cb57122502ce0e081b5031e02cc609800c802b005407a40c3802a03c201ac0150069000600080c280e7005403940c78002031a1adc0150e790d2e00084c8869300541f742a980020aa2152c00105490d1600a9040809b00040264341802a344a0ecc01503b10cf600a8f60829f00540a741a38002068a19dc0010f4d04ce00a813281d700540754339802a20ca19bc0150fd50cce00090e4866300048f04325800220fa190c0152161038e00a80e2863b00546664319802a0daa189c00113dd0c2e0008440860b00041f54303802a13820cac01503290c0600a8a3e85ff00043ef42fb800235a217bc00108790bd600a82fe85e300547de42e9802a3dfa173c0010a950b960008d3285c700546d942e18002434a16fc0151a550b7600a86b6859f000436f42cb80020f0a164c00121f50b1e00a8c20858b000481942c1802a3e1215ec0151f250ae600a87e88563005440b42af802a295a151c0151c9d004e00a8012853300547794297802a2b0a14ac01510cd0a3e00a872484fb00545564279802a365213ac0150e8909ce00a8cce84e3005453c4265802a213a0f3c00103cd098e0008910833b00040ce4261800224ba129c00111fd092e00088d4848f00044a242438002254a120c00112b508de000893a84570004181422580020c0210cc0150be5085600088ea8427000483f40d1802a198c4118a1301a206f4169833a805700ac10a41c9802a17f42808f6081b7005441288231476284c39e86ad03b2072406d42118a6630da0f9c001086d07c66a588f083d31b4434f81e4838f005458641c3802a)))) (q (q (q (ReplayFast.packedGroup 6 0x24aa014c00701e6121c03486ed0cc62094411882f1476284c393802905a230ac00681bb084200ac49b8f3d02ba367a015c0d106d500a600386ed0cc620ac4e082d9125500960038305072d005600388fb08b20992003c007002a008401280290db201240db806b04ed00a601280150042001c29f802b04ee06dc124835901c2181401484ea8057001c0128015004205ec01581e5053e017401e81908057157c11f4025802a008400380fd000e056400a802b04ee06dc012819108ea00c40cb85c707660b1a018c0070056005413b81b7004a14fc010823500a900ae003853f02b20054010819d02f600ac0cb803103ca0fb416685f71b8e351a018c00702b200ac0cb80cd0a7e005401082350686066c012828503221e2c23a827d056214f4027402b82f6001c0ac853f0c1a0054010819d098619ac0e681e507da00ac1668f9f03220f74237800702b214fc24992110aed0056003803103d20052024c32317e900560038159006200440c7819d08f200540268e8505321fcc0db8049032e031c034806309fa0642031c191038e060201ec007030d00c60188007007a14fa019c035032100c60038031032214fc0c780330a7a14ec0314033800e00c40c882bb0a7d00c60038033036e00c429f8609002a117c0ce8487055611ec2478197007614bc26084c522d2039c0bd84b90aed00ee2ea8be1193621144248a3b18ce08ac6ae4033800e00c429f8609002a063c019819108ea00ec0cb828f057614f4031c475033a0c541c28270807706740c880910336168c1a183c7057614f429d819d04ba00ec3fe85d88067177c22f8581000e121c23d848f006614bc262837b080e044a019c609033a17dc5f08c9b068221143ff823908260862018c007031e14fc0198191033a17dc0ac8475033a024462b8b3d0a0a14f429d803080ab001c0ce819108ea05643068343034219ac84e827d0fa621140be8519191500ee02783150ee209c40f6883d18ce06b2019c0070a7e0564306818f033a079401281b7039a00ac2fb81b9032e046c58b80190fe611ec22f852f06dd00ae0038159033a0dd45b58479221d009600381e50a7e0564306819d00d2065c2e38b1708f6123c22f80190a5e13141fc80de8033387c4238f6c802f3b7485084cd04ea133a00ac1e5000f028c00380190db200ec003801101461b4434f810c800f028c00a82530482005c010800703a5005e00a8253004a098c09d801501460aac11b8241002e08545d98823142607641298995004a098c07583151056319c4128a750ba60ccc6f3802b03a1009600a8241002e08545d98823142607644128a7504a604440518025048e015402e82210495009600a80170222090410a8bb31046284c0ec80a300aa04b200bc015057a00540518241055608dc594882314262b8400a80a3055608dc594882304822654003837503e5001e2ef85810cb60634124835912ee157c7878257000e18142758e23215e08dc55d80b10ba2027468584ab00c5005600a80210686005c01280810156174c01988f70cc2209450e8a3b05ea08ec032c1151bad00ce0408021053e23c2012c1f10145005e00a80210146058c0e98d4b05d605ec11f40158686005400b80251202235c47686650ba620944168a1d147629bc032894704e2292409982f50eba00cc0478b6280cb0094480801711ae19944128a3b10462a9453a801511da174c49180a3055624f413d809500ca0d6c2234095890e04b42fb8913067a038c1a84025802e00540518025118623643328825143a28ec045812311e9022e332882d14de209451d85d3003e03042f08c27024204942114025802e0054051802501160aac23c8665104a208c51d8a13132a0abc02a80948117009400a8f410cca208c032805501d1009600a80170116199441288231476284c4ca8025012b07640cc80eb062a09c469340258cca20944168a6f1046284c05180251e8203c404a815d0182059446640c19046284c0ec801f04f603040184095812a24ca078ce2702ad009651d858106860f1c2ee8cc901e2174c46088e304e23ce43ae8025033e486a078c0f103b208d41a18519191903c609f853d225e0df2045c017002a028c1558f410cca2094415882314ea319c5098995011604b40ec80f101d6038c108831481e3099c483408b8cca20b453788231426209451d8f4111ba231c48b81d9003e030413d831503a20b540458c270242108a060c665105a29bc29e8142802f005c00a88ed1766209475f80c081d33d040744017802e030600a80c1120223645d98825143a28ec1ba80f08477028c02e88f082470aac078c8f7029e0592060c015014603c44768bb3104a208c4918a3b14ea265402e8913024612e423d848f0181048e4a3827104760c5443d801511da2ecc2e985f7087d03c600a80f105263d0433188251056208c51d8c671426265409180eb06ea0a42091cf410cc620ac633890704ce3e840918908852703c400a80a305561994412882b104628ec6338a13132a0664075829183b20c5413888e30ba60574108c1d10bfa0cf420c873e8333236c48485d3012903c600a80a300ba23742e9837501e1048e099811881e3246404ac13302c90176148865b02f629441dc83ed08be3e7c2498a97090204d200ac34300ba005448088c30cca208c5098aa503b202547a680b50422) (ReplayFast.packedGroup 6 0x4402006c001104a28ec50e89191bae0b3402a4005800202541d683b51e8200343318825147600142fa8cd9067a140c280834300064402002c0010bee02541d683b51e82198c4128a3b0b020cf466c84f9059a005432b86d10c8a022c002803909ca03b2002c0010db21c3c2c080a7148a00141d584950b2a011c1b88202800b00041da808b0da2191438785810b3e126404f8227065a07740b98559000a186c866408b80021c3c052401580020eb41da801500020a7425c83e2801b000404a83ad076a3d0424380110cc6209451d800d0bea0cf466c81270151005604a8923122e237404588c6801b000423d848f075a0ed400a8581148a003401c40a9805e02a2055c8ed04f624f2054c9230c1239d201cc001094212742ca83a308290036000848f013e003401c82070b5a089c11484050ada394a031c5f500c5029614383231166114469a40a3889e0d8204ec0010bea2b142cd83a7073e06140828046812b0eb404a82ab0316004204dc1e10001025604882ab075902463328825147628744918919209e0a52047c31906050206000891909fa375c4538b7c80c3000438781ff050e0c8c4598a8d001e01dc7b88615090a03fc0c18193074e393403081e3078a157437f406b800205ec14e870f064601dc2424045800201943878a8d001e1854022806a80ff140c015406b8a3e11bc25a842d1dd615d202ec34300b9019600080a5097a03ea031c4770915017648c800785ea001a02acc851419013e40a8246807f051c48c403d800212e423f8f3309f20cf2015c00303890096088892303aa2472010c1290af5006e00081830835003600083ab0746165400640158002123c23d817905de029c077813c801f000414381ff00820bbc098919118c500366be809f20bd001e0328003841a000600380010b46000c0c781b5002a008410781b7001e01fc006853e802b000c0ce80070165003e00181e4801b00042c08003000e06d40c7819d0bbe2a1430281e5001a064423a80250fa62aac51d884704e200f2006c003000216042ef8a850c0a0794102818d0cb625dc66582590162027409640038002001c0018015004235c401f800f11ea2ca441288231476284c00640158006033c480800711e6094c00080150ba223d415588f718aa19944128a3b0572046200ac0030cc620ac633801511b2000c00388f3019e094c2fb8c7117b9005600180cf1202001c33188231426209451d8253001a11640ba400d800e000c067890103b223cc12980010492181467f8ed511e204b447b82f507a9000e00180150ba608540068247000e03cc3328823154a0bec015801a802b000c0068247002a006e1788262802b000c00d80148057000401281108037000c0068247000e03cc3328823154a284c415876718ce209450e82fb04c2000418e81d902220c54012821503d60694015801b03a206fc2338bc08057001c0798003001a091c33288231426098418e81d905f21ea43978825143a008c1708a49083a0e62012c2050cb609240c6897719960ebc436400d8006001c0798001055608dc2e886631046284c00680250482026c008402584c6001c1af8260801b001c079800300020aac11b85d10cc6208c509800d002b06ac120400d80020444570812c8007000c168800701e61c6a001c00701e6000400185d1124a0aac00682ff1879003600380f30002000c2e889250556249c048800c8007001c0798663104a28ec001801505fe306200ac00701e6000c493815d001b00440b289308007001c079809b000e03cc33189151046284c00881e7126218240124001800e0004008804f033a07040018c250321000e0278159005600041568015009e067400381b5000617dc00680a91075013e000805d0486013c02a405d80ba0154003801500060004156801105a2018c4a084fd1861017602e805504860004027c04f05590176031805d0dda174c03488e680bb0004156801500c60174486406380020ab452c805480bb2d2402ac007125600542e2800319b9005600a80fd0001013e7c3882b1382090c19282f6802b000402681110002013448e8001055a29640008007009a2452000c001002a06441718001033a001c0da81590a7e18340c7827104f200f672581d906290056000853f02b2183400381e703ca009400a88448057171c0e68069032d00960038f6d1daa14bc23d848f04aa117c26284c122d2126c2ba4015800e06d40c780cb03390006003803d0002090448089551262244c2e28b488003001c01e8003002a0094000802b125636f4493897901aa3ce404883b0805700f40038003004a00541b682d1000e000c30685c51f0e0994015912b060220ac282850713820dcc2d2402b85a2001c00185c51f0e0c044128a3b005617f4006403d800e00f4120890112aa2964498403d800e000401e82a904860bec160403d800e0ad400082350cca00f400388251046299c51d804f1256250417a8376809f209451d8823142620ac4e08a670b8a013c615800d084200ac0ca83d6809f0534132403d800e0c3447d88f311ee00a63318265104a20ac4118a3b1382284c17a819507a9000600380290552090c1988979000220ac4e0853304aa0b22014c3a9090e001c0798029007a0b441db8825105e28ec3938c2b001a1084015897301b61ac2015c5c5005500f6003803183aa)) (q (ReplayFast.packedGroup 6 0xe449882e9122500e60948131003a00dc26d810912d600e2092c125128d04c6002845f002204a409085f700ce010c0728111092604bc33080c710460b34552806b013212041d08405072606c4262412f928207544a34129806e04842fb801d01de00f64b5803c8073209450e8823142628ec00e9207024a053c29e8038824b250467780d4824700740408941128e14cc8984105800a019c020805501d20414061859f07420262090c6ed01f601f208dc00500ce0466020805a822f04ac00240838656020a084c8df11c60ba446d4037800a019c08480fb006d00068f98000822b46440004097812e0002089c231000104462878000821b45b4000410b82160002072c0e5000104267b48000820b16a400040ff865e000207dc367000103e6549800081e7093400040f192de000202dc05b000103be15b800081db185400040eb941a0002074d1e70001039e1ae800081c727a4000409981320002049c0930001038687f80008107020c00040df975a000206dc25f0001034677d8000818b466400040c38a12000205fcefd000101d624880008007000c03a40bd9e4e0002057c9d1000102b67948000815326ec00040a79ce20002052ccf1000102865c18000813f0a1c000408f814e0002043c989000101de00182d680d708b4000406784020002030c2db000101760c2800080ab060c000404585120002021c28b000101061508000807f1234493403988ea0d1a013c0b9011d0076000800500ce0004002820105b63da400e82150482009c2e985ab018a04ba00ec001053a001410082db045a02247b48efd004e16ac00e8f410cc220944118a1d142632545708946804f000414e800504020b6c116809923ce117c2408493026a1be45eb400f80020b6c084400d80ce0002002c001000a003c006814b0292009c8c88087059a02fc0484027801a003c00282610502092a006c02701420034002800f004e00e4008803f011500e60018001000a003c013808b12d60034032865304120b3409c80c6804f0004007800d0022001412d81830c720d9c2d480270162091c11b90ff059e11dc2e8808902c1009e000800f06ce18e40c180050072009c02085d1120e09a449240418002003400884fd000a096c1908661059a20941198a1d190900e600083672322021c01bc2cd0dda228a013c00f213e0012007c001001a0044002825b006e009c0598d53064622cc387803900ee003c1bf8379059a0bb40208f410326078c76d86ff0c8a156452e804309fa0c82020c04500c1009e0028037004e0cd201bc04100aa0444000800d008201ac002825b030616a401b80110cc2209450e8a3b00b900de0008183017a170c3768aaf12de166c01b89db0e9210d41968ef7008e0bcc0fa8327041501ae00080410c720152020c001001a001412d81ff151a009c8dd8001001a009c002825b11662a3487f861f013e06cc726870f01fd009e035800d808200340134081814a249a020c001001a00140208149012a021c04880810dda33f2040c001000a00340208149232243fc09b8225039e020412d818303fe3dc416781e7072217ac00d854d1a6e072c1f4815303120f94660857c81030004002800d008205240c190ff059e12b2020c00d0152010402fc08700010106000800d004a060c87f836701ca0b3c04486ed0b3e0e5448c904f18c1009631c8000801b009400680408087238c14188cc8083001402f88c6801b0094002800d066900b606188da801b04440008041008607fc0168025000a096c040865b015e32ec0bd80ad0196033c7a0800d0cc1033e23585dd077a0e9c05d40cb892612bc20182be815b418461f88b68103248c0008041005a0da40ff8025000a096c03e8661104a208c50e8a3b14260204237849317c214bc0d34041800207fc30a80411f8101f62e28fde805b0004012800504b600b46a981ff1aaa185428f807d06d211fc5df834b000207fc6aa8615075611fc250809f0cb6101457183bf063e0e2433a8a8318a20afa03ec51f1af100b6012800504b60194016800102f601f2012c0cf00aa032c067802502f6000405e85810092177c0498b83030600dc3208749086a02b40d783de8197033c0658054819f000404380248197194400040c78b7e1982062c21504da098a060c26304de092a059c2150506092a058c26104d2098a054c0f90009009e0138004814b09fc4714095818a24c2048c8d1050224aa045c26104fe085202fc28311b90166476828311ad015600288c704de240a002c00502210126000829b00b500e636c8049011500be000809300b200ba00ac0010cb6090429986691046284c55289ab1b0d001600a801103162c1400085f7000a02541d68c2919b213e41668039120600bc18881ef118e017c044891711ba43f45384039800217dc00a8011185214042818005012a0eb40438139056e198c415882318ce2a9448a88dd118e07445ee80b508f2087a00ac091000a02541d68015005e3d040aa402f8002021c0498b830c720b9421a83a3008e35f404b81d70461005658285f7090e025460c89231a8e049c30489170ba200bc73a4005800a19944128a3b002a045c0084015807217d40028343012a245c33285610eb220940938a3b002900e60008095075a024c7a08663104a28ec00283430bee33646148127002b000c491891909ae) (ReplayFast.packedGroup 6 0x2bc0208f2b0c76449c0864027803a096c0018005005200740138003000a02940d48058804f009c12d8003000a00a60a5814900aa038408a80ad01c60b341d58d5f018d009e002845f000601840528c971aa500763318825147600b4014801d1ea2251a00ec027003900a601680030cc600a44158767055600bc00e8457004f009c33188231426209451d80a2803b0724331882514760072018c00500c2000c32d809f015e03ac0368a50803b357400e8c18805b000c331882d14de20bc3938823154a209451d800500ce00b401888d7126200fc4a3887b057217dc6ae843f059a01440b381df1c860d4c04481eb02260384476403f8062000c46b86630052209451d8487055600bc6ae8c19015608e2018c02d0052198c4168a6f1046284c4128a3b143a00c40248be100860c7429d8c8d060600fa024c1170051010e0018a13000a019c493890511920c640a780b904ba05bc3ad8cd9033e0b340218acc8063001422f8003055611ec5f0852f091e0172016c663104a28ec50e8343005a00c40328946806300a40028067009200b4476800311ae198c4128a3b090e0aac49e827b1aba08e460c402d8052001422f802d0686198c4118a13104a28ec50e803100ae019617a814f0056357202bc90903b209cc6ae8c1904ba049c3c680768063198c4128a3b090e357460c85f70c1215ba014c6631046284c002806700522cec6468be1060e00c40ad853308be021c24089bf021d00c60ea8fd48053198c4128a3b143a015c0a784750052088c2fb844d078e39d421f81028053198c41284871046284c51d800517c214cc22f8041006200a40018a1311a224ac03883191e720c746cf40578cc6208c55288250ffe000c097805712aa235c11185f7067a0b7c12a8503016a0ff202bc12f0cc6208c5098003000a2f84304852f1daa117c23d8057091e095402ec4c1098a45a4010405788f6117c03080af01d603b44d1807908be12fc20284c480a3097418a816f0d0a0cf2021c08902250106002806100061b3c075403d88ee023201cc1690d720d5201bc45f015100860f38020805b001403080030cb6027c52540278a060b4c18040239832140403f401d824e00aa009cc190a0e141401540098a720c3c6c34003800a019c00480030242174c08c8214800700240028013003a009c13082630072208c5098acb0482008c12180671456000c4158c6702320b9c10a8bc108fe091c23c8aa5104a28746868417016220bc39381eb007a074410f40238072208c552882b0ece319c00480270006004c131801d01620984066802d042a0b9c7e18022805b009400e8009002602c4331882b1382009c123847700060014033805501f6030c11b808917f6035c63040278012007400980b1000a019c008802704820c1410a804100b60e5a001c0090026098c00e80b104c2033400280670bea041410a81eb004e00b401c8825104620bc01b8a1d154a1c9c1218a2b08fe091c68681bf007a000c0e885b2807b091c27f86b9034604741aa403980120b2a01bc0090bea041410a80270026098c00e80b104c2033441588231f8603543b38aa5004708dc3078aa300ca008c123872b1a1a0972016c0090bea041410a8027003a004c058838d0481009e00e800904c207ac00980b1019a004416583050482208c4178a130e4e3af41308241060a0c7474480d306a5004e004801d000a004c013808b0cc620ac63382e7009a0cca013c009000a017c07d8243046e2ca44118aa5004e013410d8240804f002402f824301f608dc5948011067e0902009c043001200140338013009a0904165853310460a941a28aa50cb605c2009c00901de091c0028111003a0984008845f0482004c04582150cc620ac4118c671382284c18c831d03fa1f0c04d80090022103c00e8261066239bc23483c70591004e00485f501de091c072805501c2167c04482fb0281002600e800500ce00dc00980270b8600b400480390b02037c26d8825147630a42e98ea88073009c2e18037000a019c02185810cb600e407c80e90106017c21885971e8202ec1be80cf19961b1a004c02d004e170c01b801d000a019c2fa80390b02037c00485990b363d041ca83a7073e017405e8099008e05dc02b85d3027a076c4714039804e170c01b80050b02017c0888599074e3d02016c027000a019c07380651e81009e009801d0bee00b41a48927004e242423c8269052d00b601385f7003a001403380e70079009e2fb8013000a013407780270692251a013c03701de17dc009801d00be0d2429980811801004e01b801d000a019c22f83750072004c2e185810136002426d8825104628ec50985d311be238c46d80270d4d004e01c837500220074066807b12d6136c412882b104620bc51d8c67154a1c9c2fb833d19b2049c08482f5002624c4353891310f62f740f581f703a211243af830906a605ac83881451b69004e00e803900f625ac2fb833d06ea136c4128a3b19b220ac633810905ea049c41787271046284c01581d1005a2f740f5861100260142084c127124e238c2f3835080f7001422f809b006d004e1ea801306a500e608d8037803a001409085f7006e04a401c8109124e020447189410246199402688251056242451d8c6701aa01ec3078338821300e40908146807304a401b801d002204c426d8109024a))) (q (q (ReplayFast.packedGroup 6 0x6d41558197005e0542005c001000a019c22f80610a7e1824005883514263aea005c0010006002c0c8834300263572005c00700020034001800508be14fc05281b70556065c2ea8609091e11ec0048487007614bc26283f90a7a068405f818104d602dc00f8073068608641b787550e9e07ec41e80d90ebe357408f816c8013000c00680010a7e003c00580070002003400481b5001e017c0db853f0c120aac0bf8196801f001c0958004801300340018001000a14fc00780090017142c0c84009800e196c04f8a51062e018405f834c800f0004001800b032217dc00380350021001e00081590c0e002c0c88009000e14fc13c804a80170004001800902b200540db8069004a065c00b800b0021005e0008159002a06dc03481970b8e0024003853f048a434200ac003000217dc00380dd0369002e212822e80130024000800302b2002c0cb85c7000e06d429f8015032200142fb821d002e06dc0228055015a103c66984dc802f000c00085f7002a06440ac853f0c1a002c0cb85c7000e06d43728809100e28ec5098016802b000c00081590016065c00381b5002a0d8c0db40158002056400581970a7e0794077860d0b8e001c022805501c20454068847f015a038c79b80ff0fee0064218842b08be14bc01082b2801700240008007036a056429f860d0016064400681e5002a06dc3728809100e28ec50981cd002f000c000800702b2183464582f5036a08741ea40158002000c0c8804500aa038408a80db01f602b404484f3059a18f43218bbb042e057c065400b8002056429f8007036a01a412a81b7001a1032003c00b000d002600080fc800f00040048007032e056458b853e801300040018159000e065c2e3853f0c1a17dc6588b4d0fe627045e78a3b1092202c6468de70c5630646ae8b09001208e2007c001001e0792003c0010006056429f860d000e00540e68016802b000400185f700d200ca003c0010006056429f8255032200340f280a5039a2d343f98a3b000e30a2006c5f70005002e0068004800f002400390a08013000c282850703a1001e29e853b0629001600081e480070674000c005000600242e1800b000e174c2c08215014e029402a80a1003a10d40798075072a091c05e80890cca20940008a1d13e6117a003c00b0012170c00180150b02009c003814b0cca209450e8a3b003613f40318c288037000c00a8007029619944168a6f10462a94509882514762874013801b005a0c6423a833700520c0c0214029822e002a003c003002a002c00d80311aa60d0c0138665104a287451d800700060054005801b0062354c0028061004e00a40168f39005500b600a80090ba61a9a015c003002a002c00d80311aa615841a180270cca209451d8a1d029e00aa014c00508be002400a8f41001616042e1809d0151009e00d801504a2002200dc015001600241558f40802b002c0018005002a1a7c02a80930142007421a801a802b007400280550016024c050843500ea022400180a500be04044118995104a287405e800108be325400a401d800a01540058093014210d404b8074802b000c466892719c2251a005c00900161714121400b8012005400e807d0652002c27e879100061f245338c9502020224070400b802a002403e80550dda000c002845f0016124c00dc0bd000201d2005c00500aa000c00580bd004e01d2005c00508be00242e183a701e2006c3248583021e10ac005402789e600da00ec009000a029403e401580121bb4034807c8013000c0028067001200440138657145611cc00e824b0052091c00a82610502198c412882b104628746338995154a013413188691d6602dc297853109620d941d79023007a1814755839d096d00a6004800500ce0d5c013c003003a009c0028009009a03040278010804f00741928015000a002402682630006092c13082810486004423c8b6f016e03540fc8028803b0014004869f003a0054026800320e6209451d8d5d059a019c0008112803b00540048003000a019c026801d0c92042c07181130942147c05e401d802a0014004804d000641cc4128a3b003a0b3405e8cd90a3e17d407f401d800a002402680030d3e00440338113011e007402980a8803b1a7c03382c2802b0014006800980060074120802d0182198c4118a1300120c146464009800600741258015048e00b406086631046284c13182411056319c013871f007a002412e8315066612dc315824f03a1009e002801d0006092c00a8247005a030433188231426098c01385810482117c05b8f15075e32341838087020e03140238481021e101407a402d804e000c00e824b002a091c120805f0062085405982610cc620944158823105e28746338a130e4e07ac1998c8d17c239bc07b8b090072074200ac01d0482000c00a80c1005a0c14373402d803a000c00a80c104c6009c15582370482092c00280a5042a007c334882b104620b463387b3142629bc037833317c2379c11e825d037a02dc11b824b042a007c06c811d0615005600e80270556000c125805f01660054130866910561d9c1894015803a000c013805f0166001400a812c80530e6c10a4027803a09045078212803b000c0028067003a096c013802900b6354c018814a8053009c00e8003005202540ea80908053096c001800500ce0184052806b1aa6) (ReplayFast.packedGroup 3 0x1403383568027001c00480050d3e1b42008c00b0006001c000800f032e17540db802f014206441ca847709fa2102007c0030002002c0048007001e16042ee82ab032213f460c883b0f920a340028067009a28ac0098ae7077a0eec00840138002000c003800b0556064427e8e01014100465688084801f002432b800680170044004c001001a000c0058033000e000400680090a7e18241558197005e06dc2ea800f036a1d8c025400f8026211451d800e8027000429f8ae10015003e001800b0686008c6ae400b8002002c29f86090012012c422800f03860642007c00700020034004853f0c12002c025884918ce)) (q (ReplayFast.packedGroup 1 0xc003800d0002004c0da8011000a019c5158473009a003c0cb8015032213f460c8841107620f41ca876518ce02840db80c907a20f3200ac0070012) (ReplayFast.packedGroup 0 0x90016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477812 : (runProg 6 (evenMask 217) (s2477812,get4 s2477812 0) p2477812).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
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
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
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
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h17 h21 h43 h44 h53 h56 h58 h59 h64 h107 h112 h114 h120 h122
  have u17 := posOk (f:=f) (i:=17) ((cell (p:=z) (x:=16) (s:=0) (by decide) (by decide)).mpr h17)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u17 (R u1 Z6 1) 17)
  have u3 := (R u17 (R u1 Z10 1) 17)
  have u9 := (R u17 (R u1 Z15 1) 17)
  have u33 := (R u17 (R u1 Z17 1) 17)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u81 := (R u17 Z792 17)
  have u18 := (R u21 (R u17 (R u1 Z798 1) 17) 21)
  have u19 := (R u21 (R u17 (R u1 Z804 1) 17) 21)
  have u25 := (R u21 (R u17 (R u1 Z809 1) 17) 21)
  have u49 := (R u21 (R u17 (R u1 Z811 1) 17) 21)
  have u85 := (R u21 Z1004 21)
  have u22 := (R u53 (R u21 (R u17 Z1011 17) 21) 53)
  have u23 := (R u53 (R u21 (R u17 Z1017 17) 21) 53)
  have u29 := (R u53 (R u21 (R u17 Z1022 17) 21) 53)
  have u48 := (R u112 Z2435 112)
  have u50 := (R u114 Z2541 114)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2477812 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z3805,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u121 Z1249 121),Z1879,(R u114 Z2797 114)⟩,⟨⟨(R u65 Z409 65),Z3958,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1394,(R u121 Z2107 121),(R Z3101 u122 122)⟩,⟨⟨Z610,Z4062,Z610,Z610⟩,Z1531,Z2337,Z3262⟩,⟨(R u114 Z884 114),Z1639,(R u121 (R u114 Z2516 114) 121),Z3574⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3854,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,Z1301,(R u6 Z1925 6),(R (R Z2855 u117 117) u120 120)⟩,⟨⟨Z459,Z3989,Z459,Z459⟩,Z1415,(R Z2168 u122 122),(R u121 Z3150 121)⟩,⟨⟨(R u6 Z648 6),(R Z4088 u29 29),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1566,(R u112 Z2367 112),Z3333⟩,⟨(R (R Z975 u18 18) u19 19),(R u114 Z1725 114),(R (R u114 Z2593 114) u122 122),Z3617⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3880,(R u70 Z277 70),(R u70 Z277 70)⟩,(R (R (R Z1348 u19 19) u25 25) u59 59),(R u7 Z1967 7),(R u121 Z2938 121)⟩,⟨⟨Z506,Z4015,Z506,Z506⟩,(R Z1475 u85 85),(R u112 Z2266 112),(R Z3205 u122 122)⟩,⟨⟨(R u7 Z691 7),Z4117,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1586,(R u112 Z2410 112),Z3385⟩,⟨Z998,(R Z1794 u107 107),Z2646,Z3690⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3916,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1378,Z2005,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z557,Z4036,Z557,Z557⟩,Z1511,Z2307,Z3240⟩,⟨(R u71 Z732 71),Z1620,(R u112 Z2472 112),Z3508⟩,⟨(R u71 Z1153 71),Z1831,Z2681,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3827,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u121 Z1261 121),(R (R Z1901 u69 69) u117 117),(R u56 (R u53 Z2808 53) 56)⟩,⟨⟨Z421,Z3976,Z421,Z421⟩,Z1403,Z2135,Z3105⟩,⟨⟨Z618,Z4066,Z618,Z618⟩,Z1540,(R Z2351 u48 48),Z3294⟩,⟨Z929,(R u65 Z1676 65),(R u114 Z2570 114),Z3579⟩⟩,⟨⟨⟨Z188,Z3861,Z188,Z188⟩,Z1312,(R u70 Z1940 70),(R u56 Z2875 56)⟩,⟨⟨Z468,Z3993,Z468,Z468⟩,Z1419,(R u43 Z2185 43),Z3178⟩,⟨⟨(R u70 Z661 70),Z4093,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1571,Z2372,Z3341⟩,⟨Z979,(R u114 Z1733 114),(R (R (R Z2618 u19 19) u49 49) u59 59),Z3635⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3884,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1355,(R u7 Z1977 7),(R u121 Z2942 121)⟩,⟨⟨(R Z525 u107 107),Z4019,(R Z525 u107 107),(R Z525 u107 107)⟩,(R Z1479 u85 85),(R Z2273 u107 107),(R Z3209 u122 122)⟩,⟨⟨(R u7 Z703 7),Z4134,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1595,(R u112 Z2418 112),Z3415⟩,⟨Z1002,Z1800,(R u56 Z2654 56),Z3710⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3934,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1382,(R Z2033 u48 48),(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨Z568,Z4045,Z568,Z568⟩,Z1516,Z2317,Z3245⟩,⟨Z751,Z1626,(R u112 Z2476 112),Z3514⟩,⟨Z1163,Z1840,(R u114 Z2688 114),Z3750⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3831,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R (R (R Z1291 u18 18) u25 25) u58 58),(R u6 Z1912 6),(R u56 Z2814 56)⟩,⟨⟨Z440,Z3981,Z440,Z440⟩,Z1407,(R Z2142 u58 58),(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R Z627 u69 69),Z4075,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1555 u23 23) u29 29),(R u112 Z2358 112),(R u112 Z3302 112)⟩,⟨(R Z945 u81 81),(R u65 Z1684 65),(R u114 Z2579 114),Z3602⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3866,(R u6 Z257 6),(R u6 Z257 6)⟩,(R Z1320 u122 122),(R u70 Z1947 70),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z474,Z4003,Z474,Z474⟩,Z1423,(R (R (R u43 Z2194 43) u44 44) u59 59),(R Z3183 u58 58)⟩,⟨⟨(R u70 Z670 70),Z4101,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1576,(R u43 Z2393 43),Z3372⟩,⟨Z983,(R u43 Z1751 43),Z2627,Z3654⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3901,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1370,(R u71 Z1993 71),(R u121 Z3026 121)⟩,⟨⟨Z530,Z4026,Z530,Z530⟩,Z1494,Z2281,Z3227⟩,⟨⟨(R u71 Z717 71),Z4155,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1611 u64 64),(R u112 Z2462 112),Z3434⟩,⟨(R u70 Z1099 70),Z1812,(R u56 Z2664 56),Z3716⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3942,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1386,(R Z2060 u120 120),Z3087⟩,⟨⟨Z574,(R Z4049 u29 29),Z574,Z574⟩,Z1520,Z2325,Z3254⟩,⟨(R u112 Z772 112),Z1630,(R u112 Z2480 112),Z3550⟩,⟨Z1191,Z1848,(R u53 Z2702 53),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3837,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z1295 u18 18) u58 58),(R u6 Z1920 6),Z2849⟩,⟨⟨Z450,Z3985,Z450,Z450⟩,Z1411,(R Z2164 u122 122),(R u121 Z3137 121)⟩,⟨⟨(R u6 Z638 6),(R Z4079 u29 29),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1562,Z2362,(R Z3312 u120 120)⟩,⟨(R Z950 u81 81),(R (R (R Z1716 u2 2) u33 33) u50 50),(R (R u114 Z2588 114) u122 122),Z3613⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3875,(R u70 Z273 70),(R u70 Z273 70)⟩,(R (R (R Z1344 u19 19) u25 25) u59 59),Z1952,(R (R (R u57 (R (R Z2929 u25 25) u49 49) 57) u58 58) u59 59)⟩,⟨⟨(R u43 Z493 43),Z4011,(R u43 Z493 43),(R u43 Z493 43)⟩,Z1455,(R u112 Z2262 112),Z3198⟩,⟨⟨(R u70 Z677 70),Z4110,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1582,Z2398,Z3378⟩,⟨Z988,Z1773,Z2642,Z3661⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3908,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1374,(R u71 Z2000 71),(R u121 Z3038 121)⟩,⟨⟨(R Z552 u44 44),Z4032,(R Z552 u44 44),(R Z552 u44 44)⟩,(R (R Z1506 u22 22) u29 29),Z2303,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u71 Z726 71),Z4166,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1615,(R u112 Z2468 112),Z3443⟩,⟨(R Z1105 u85 85),(R Z1823 u44 44),(R Z2671 u50 50),Z3722⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3950,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1390,(R u57 (R u43 Z2076 43) 57),Z3097⟩,⟨⟨Z578,Z4054,Z578,Z578⟩,Z1526,Z2329,Z3258⟩,⟨(R u112 Z781 112),Z1635,(R u112 Z2484 112),Z3568⟩,⟨(R Z1213 u120 120),Z1852,(R u56 (R u53 Z2756 53) 56),Z3791⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3806,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u121 Z1252 121),Z1880,(R (R Z2803 u117 117) u120 120)⟩,⟨⟨(R u65 Z411 65),Z3962,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1395,(R u121 Z2109 121),(R Z3102 u122 122)⟩,⟨⟨Z612,(R Z4063 u29 29),Z612,Z612⟩,Z1532,Z2339,Z3263⟩,⟨(R u114 Z886 114),(R u65 Z1670 65),(R u121 (R u114 Z2522 114) 121),Z3575⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3858,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,Z1306,Z1926,(R (R Z2856 u117 117) u120 120)⟩,⟨⟨Z460,Z3990,Z460,Z460⟩,Z1416,(R Z2169 u122 122),(R Z3155 u117 117)⟩,⟨⟨(R u6 Z650 6),(R Z4089 u29 29),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1567,(R u112 Z2368 112),Z3335⟩,⟨(R Z976 u19 19),(R u114 Z1727 114),Z2594,Z3619⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3881,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1349,(R u7 Z1968 7),(R u121 Z2939 121)⟩,⟨⟨Z512,Z4016,Z512,Z512⟩,(R Z1476 u85 85),(R u112 Z2267 112),(R Z3206 u122 122)⟩,⟨⟨(R u7 Z694 7),Z4120,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1587,(R u112 Z2411 112),Z3386⟩,⟨Z999,(R Z1797 u107 107),Z2647,Z3696⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3918,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1379,Z2011,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z560,Z4037,Z560,Z560⟩,Z1512,Z2309,Z3242⟩,⟨Z735,Z1623,(R u112 Z2473 112),Z3509⟩,⟨(R u71 Z1155 71),Z1837,Z2682,Z3743⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3828,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R Z1263 u81 81),(R (R Z1902 u69 69) u117 117),(R u56 (R u53 Z2809 53) 56)⟩,⟨⟨Z433,Z3978,Z433,Z433⟩,Z1404,(R (R Z2138 u44 44) u58 58),(R u57 Z3106 57)⟩,⟨⟨Z619,Z4068,Z619,Z619⟩,Z1541,(R Z2353 u48 48),(R u112 Z3296 112)⟩,⟨Z931,(R u65 Z1679 65),(R u114 Z2571 114),Z3586⟩⟩,⟨⟨⟨Z189,Z3862,Z189,Z189⟩,(R Z1317 u122 122),(R u70 Z1941 70),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨Z469,Z3994,Z469,Z469⟩,Z1420,(R u43 Z2188 43),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u70 Z664 70),Z4096,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1572,Z2374,Z3351⟩,⟨Z980,(R u114 Z1736 114),(R (R Z2619 u19 19) u59 59),Z3641⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3885,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1365,(R u7 Z1978 7),(R u121 Z2943 121)⟩,⟨⟨(R Z526 u107 107),Z4020,(R Z526 u107 107),(R Z526 u107 107)⟩,(R Z1480 u85 85),Z2276,(R Z3210 u122 122)⟩,⟨⟨(R u7 Z704 7),Z4137,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1601,Z2422,Z3427⟩,⟨Z1003,Z1802,Z2655,Z3712⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3936,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1383,(R u112 Z2039 112),Z3083⟩,⟨⟨Z569,Z4046,Z569,Z569⟩,Z1517,Z2318,Z3246⟩,⟨(R Z761 u48 48),Z1627,(R u112 Z2477 112),Z3515⟩,⟨(R u56 Z1181 56),Z1841,(R u114 Z2689 114),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3832,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R (R Z1292 u25 25) u58 58),(R u6 Z1914 6),(R u53 Z2817 53)⟩,⟨⟨(R (R Z442 u2 2) u9 9),Z3982,(R (R Z442 u2 2) u9 9),(R (R Z442 u2 2) u9 9)⟩,Z1408,Z2154,(R u57 Z3117 57)⟩,⟨⟨(R Z628 u69 69),Z4076,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1557 u29 29),(R u112 Z2359 112),Z3303⟩,⟨(R Z947 u81 81),Z1687,(R u114 Z2580 114),Z3606⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),Z3868,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22)⟩,(R Z1321 u122 122),(R u70 Z1949 70),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z480,Z4004,Z480,Z480⟩,Z1424,(R (R (R u43 Z2195 43) u44 44) u59 59),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u70 Z673 70),Z4102,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1578,(R u43 Z2394 43),Z3373⟩,⟨Z984,(R u43 Z1754 43),Z2637,Z3656⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3902,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1371,(R u71 Z1994 71),(R u121 Z3027 121)⟩,⟨⟨(R Z549 u44 44),Z4029,(R Z549 u44 44),(R Z549 u44 44)⟩,Z1497,Z2297,Z3231⟩,⟨⟨(R u71 Z720 71),Z4156,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1612 u64 64),(R u112 Z2464 112),Z3436⟩,⟨(R u70 Z1100 70),(R Z1820 u44 44),(R u56 Z2665 56),Z3718⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3944,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1387,Z2064,Z3088⟩,⟨⟨Z575,Z4050,Z575,Z575⟩,Z1522,Z2326,Z3255⟩,⟨(R u112 Z775 112),Z1632,(R u112 Z2481 112),Z3563⟩,⟨Z1194,Z1849,(R u53 (R Z2721 u49 49) 53),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3839,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1296,(R u6 Z1921 6),Z2850⟩,⟨⟨Z451,Z3986,Z451,Z451⟩,Z1412,Z2165,(R u121 Z3138 121)⟩,⟨⟨(R u6 Z641 6),(R Z4081 u29 29),(R u6 Z641 6),(R u6 Z641 6)⟩,Z1563,Z2363,Z3320⟩,⟨Z951,Z1720,(R (R u114 Z2589 114) u122 122),Z3614⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3876,(R u70 Z274 70),(R u70 Z274 70)⟩,(R (R Z1345 u25 25) u59 59),Z1958,(R u121 Z2935 121)⟩,⟨⟨(R (R Z495 u3 3) u9 9),Z4012,(R (R Z495 u3 3) u9 9),(R (R Z495 u3 3) u9 9)⟩,Z1457,Z2263,Z3199⟩,⟨⟨(R u70 Z679 70),Z4111,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1583,(R u43 Z2399 43),Z3380⟩,⟨Z989,Z1775,Z2643,Z3670⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3910,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1375,(R u71 Z2002 71),(R u121 Z3040 121)⟩,⟨⟨(R Z553 u44 44),Z4033,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1508,Z2304,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u71 Z727 71),Z4167,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1616,(R u112 Z2469 112),Z3469⟩,⟨(R u71 Z1142 71),(R Z1824 u44 44),(R u114 Z2675 114),Z3724⟩⟩,⟨⟨⟨(R u65 Z402 65),(R Z3952 u29 29),(R u65 Z402 65),(R u65 Z402 65)⟩,Z1391,(R u121 Z2096 121),Z3098⟩,⟨⟨Z579,Z4057,Z579,Z579⟩,Z1528,Z2334,Z3259⟩,⟨(R u112 Z784 112),Z1636,(R u112 Z2485 112),Z3569⟩,⟨(R Z1214 u120 120),(R u53 Z1860 53),(R u53 Z2761 53),Z3792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3823,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u121 Z1255 121),Z1883,Z2806⟩,⟨⟨(R u65 Z412 65),Z3968,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1400,(R Z2112 u107 107),Z3103⟩,⟨⟨Z613,Z4064,Z613,Z613⟩,Z1533,Z2346,Z3291⟩,⟨(R u114 Z889 114),(R u65 Z1673 65),(R u121 Z2528 121),Z3577⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3859,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,Z1307,(R u70 Z1935 70),(R Z2857 u120 120)⟩,⟨⟨Z463,Z3991,Z463,Z463⟩,Z1417,(R u43 Z2181 43),Z3158⟩,⟨⟨(R u6 Z651 6),Z4090,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1569,(R u112 Z2369 112),Z3337⟩,⟨(R Z977 u18 18),Z1730,(R (R Z2615 u49 49) u59 59),Z3620⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3882,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1353,(R u7 Z1971 7),(R u121 Z2940 121)⟩,⟨⟨(R Z522 u107 107),Z4017,(R Z522 u107 107),(R Z522 u107 107)⟩,Z1477,(R u112 Z2268 112),(R Z3207 u122 122)⟩,⟨⟨(R u7 Z695 7),Z4121,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1589,(R u112 Z2412 112),Z3388⟩,⟨Z1000,(R Z1798 u107 107),(R u56 Z2652 56),Z3707⟩⟩,⟨⟨⟨Z315,Z3922,Z315,Z315⟩,Z1380,(R u56 Z2017 56),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z565,Z4039,Z565,Z565⟩,Z1513,Z2311,Z3243⟩,⟨Z739,Z1624,(R u112 Z2474 112),Z3510⟩,⟨(R u71 Z1156 71),Z1838,Z2683,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3829,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1269,(R (R Z1904 u69 69) u117 117),(R u56 Z2811 56)⟩,⟨⟨Z434,Z3979,Z434,Z434⟩,Z1405,(R (R Z2140 u44 44) u58 58),(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z622,Z4071,Z622,Z622⟩,Z1544,(R u112 Z2356 112),Z3297⟩,⟨Z933,(R u65 Z1681 65),(R u114 Z2573 114),Z3598⟩⟩,⟨⟨⟨Z190,Z3863,Z190,Z190⟩,(R Z1318 u122 122),(R u70 Z1944 70),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z472,Z3997,Z472,Z472⟩,Z1421,(R (R (R u43 Z2191 43) u44 44) u59 59),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u70 Z667 70),Z4099,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1573,Z2380,Z3352⟩,⟨Z981,Z1741,(R (R (R Z2620 u19 19) u49 49) u59 59),Z3645⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3886,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1367,(R u71 Z1988 71),(R u121 Z2944 121)⟩,⟨⟨Z527,Z4021,Z527,Z527⟩,Z1481,Z2277,Z3211⟩,⟨⟨(R u7 Z706 7),Z4138,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1609 u64 64),Z2424,Z3432⟩,⟨(R u70 Z1095 70),Z1803,Z2656,Z3713⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3938,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1384,(R u112 Z2042 112),Z3085⟩,⟨⟨Z570,Z4047,Z570,Z570⟩,Z1518,Z2323,Z3247⟩,⟨(R Z763 u48 48),Z1628,(R u112 Z2478 112),Z3545⟩,⟨(R (R Z1184 u22 22) u23 23),Z1846,Z2693,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3833,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R (R Z1293 u18 18) u25 25) u58 58),(R u6 Z1915 6),(R u53 Z2820 53)⟩,⟨⟨(R (R Z443 u2 2) u9 9),Z3983,(R (R Z443 u2 2) u9 9),(R (R Z443 u2 2) u9 9)⟩,Z1409,Z2158,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R Z631 u69 69),(R Z4077 u29 29),(R Z631 u69 69),(R Z631 u69 69)⟩,(R (R Z1558 u23 23) u29 29),Z2360,(R u112 Z3306 112)⟩,⟨(R Z948 u81 81),Z1693,(R u114 Z2583 114),Z3608⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3873,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1322,(R u70 Z1950 70),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨(R u43 Z481 43),Z4009,(R u43 Z481 43),(R u43 Z481 43)⟩,Z1426,(R u112 Z2260 112),Z3186⟩,⟨⟨(R u70 Z674 70),Z4104,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1579,(R u43 Z2395 43),Z3375⟩,⟨Z985,(R u43 Z1763 43),Z2639,Z3658⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3904,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1372,(R u71 Z1997 71),(R u121 Z3029 121)⟩,⟨⟨(R Z550 u44 44),Z4030,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1500,Z2299,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u71 Z721 71),Z4157,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1613 u64 64),(R u112 Z2465 112),Z3437⟩,⟨(R u70 Z1102 70),(R Z1821 u44 44),(R u56 Z2666 56),Z3719⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3946,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1388,(R u57 (R u43 Z2067 43) 57),Z3095⟩,⟨⟨Z576,Z4051,Z576,Z576⟩,Z1523,Z2327,Z3256⟩,⟨Z777,Z1633,(R u112 Z2482 112),Z3564⟩,⟨Z1200,Z1850,Z2753,Z3787⟩⟩⟩,⟨⟨⟨⟨Z141,Z3840,Z141,Z141⟩,Z1297,(R u6 Z1923 6),(R (R Z2853 u117 117) u120 120)⟩,⟨⟨Z454,(R Z3987 u29 29),Z454,Z454⟩,Z1413,(R Z2166 u122 122),(R u121 Z3143 121)⟩,⟨⟨(R u6 Z644 6),(R Z4084 u29 29),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1564,Z2365,Z3328⟩,⟨(R (R Z973 u18 18) u19 19),Z1721,(R (R u114 Z2591 114) u122 122),Z3615⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3877,(R u70 Z275 70),(R u70 Z275 70)⟩,(R (R (R Z1346 u19 19) u25 25) u59 59),(R u7 Z1962 7),(R u121 Z2936 121)⟩,⟨⟨Z501,Z4013,Z501,Z501⟩,Z1460,Z2264,Z3200⟩,⟨⟨Z682,Z4112,Z682,Z682⟩,Z1584,(R u43 Z2401 43),Z3382⟩,⟨Z992,Z1778,Z2644,Z3671⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z3912 u29 29),(R u71 Z311 71),(R u71 Z311 71)⟩,Z1376,(R u71 Z2003 71),(R Z3050 u107 107)⟩,⟨⟨Z554,(R Z4034 u29 29),Z554,Z554⟩,Z1509,Z2305,(R Z3237 u59 59)⟩,⟨(R u71 Z729 71),Z1617,(R u112 Z2470 112),Z3470⟩,⟨(R u71 Z1144 71),(R Z1825 u44 44),(R u114 Z2676 114),Z3733⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3954,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1392,(R u121 Z2098 121),(R Z3099 u122 122)⟩,⟨⟨Z580,Z4060,Z580,Z580⟩,Z1529,Z2335,Z3260⟩,⟨Z786,Z1637,(R u112 Z2486 112),Z3570⟩,⟨(R Z1215 u120 120),(R u53 Z1866 53),(R u56 Z2767 56),Z3793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3826,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u121 Z1258 121),Z1889,(R u56 (R u53 Z2807 53) 56)⟩,⟨⟨Z417,Z3974,Z417,Z417⟩,Z1402,Z2117,(R Z3104 u122 122)⟩,⟨⟨Z616,Z4065,Z616,Z616⟩,Z1534,Z2348,(R u112 Z3293 112)⟩,⟨(R Z892 u81 81),(R u65 Z1675 65),(R u114 Z2568 114),Z3578⟩⟩,⟨⟨⟨Z187,Z3860,Z187,Z187⟩,Z1309,(R u70 Z1938 70),(R u56 Z2860 56)⟩,⟨⟨Z466,Z3992,Z466,Z466⟩,Z1418,(R u43 Z2183 43),Z3168⟩,⟨⟨(R u6 Z653 6),Z4091,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1570,(R u112 Z2371 112),Z3339⟩,⟨Z978,(R u114 Z1731 114),(R (R (R Z2616 u19 19) u49 49) u59 59),Z3632⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3883,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1354,(R u7 Z1976 7),(R u121 Z2941 121)⟩,⟨⟨(R Z524 u107 107),(R Z4018 u29 29),(R Z524 u107 107),(R Z524 u107 107)⟩,(R Z1478 u85 85),Z2269,Z3208⟩,⟨⟨(R u7 Z701 7),Z4122,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1590,(R u112 Z2416 112),Z3390⟩,⟨Z1001,Z1799,(R u56 Z2653 56),Z3708⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3928,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1381,(R u56 Z2023 56),(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨Z566,Z4042,Z566,Z566⟩,Z1514,Z2315,Z3244⟩,⟨Z745,Z1625,(R u112 Z2475 112),Z3512⟩,⟨(R Z1158 u85 85),Z1839,(R u114 Z2687 114),Z3749⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3830,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R (R Z1290 u18 18) u25 25),Z1905,(R u56 Z2812 56)⟩,⟨⟨Z437,Z3980,Z437,Z437⟩,Z1406,(R (R Z2141 u44 44) u58 58),(R u57 Z3111 57)⟩,⟨⟨Z625,Z4074,Z625,Z625⟩,Z1553,(R u112 Z2357 112),(R u112 Z3300 112)⟩,⟨Z942,(R u65 Z1682 65),(R u114 Z2577 114),Z3599⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3864,(R u6 Z255 6),(R u6 Z255 6)⟩,(R Z1319 u122 122),(R u70 Z1946 70),(R u56 Z2882 56)⟩,⟨⟨Z473,Z3998,Z473,Z473⟩,Z1422,(R (R (R u43 Z2193 43) u44 44) u59 59),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u70 Z668 70),Z4100,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1575,Z2382,Z3353⟩,⟨Z982,Z1746,Z2626,Z3652⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),Z3898,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23)⟩,Z1369,(R u71 Z1991 71),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z528,Z4023,Z528,Z528⟩,Z1493,Z2278,Z3225⟩,⟨⟨(R u71 Z714 71),Z4139,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1610 u64 64),(R Z2434 u107 107),Z3433⟩,⟨(R u70 Z1097 70),Z1806,Z2657,Z3715⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3941,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1385,(R u112 Z2048 112),Z3086⟩,⟨⟨Z572,Z4048,Z572,Z572⟩,Z1519,Z2324,Z3251⟩,⟨Z771,Z1629,(R u112 Z2479 112),Z3546⟩,⟨Z1190,Z1847,(R Z2698 u120 120),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3835,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R (R Z1294 u18 18) u25 25) u58 58),(R u6 Z1918 6),Z2823⟩,⟨⟨Z448,Z3984,Z448,Z448⟩,Z1410,Z2161,(R u121 Z3132 121)⟩,⟨⟨Z633,(R Z4078 u29 29),Z633,Z633⟩,Z1561,Z2361,(R u112 Z3309 112)⟩,⟨Z949,Z1704,(R u114 Z2586 114),Z3610⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3874,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1328,(R u70 Z1951 70),(R u57 Z2924 57)⟩,⟨⟨(R u43 Z484 43),Z4010,(R u43 Z484 43),(R u43 Z484 43)⟩,Z1427,(R u112 Z2261 112),Z3194⟩,⟨⟨(R u70 Z676 70),Z4107,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1581,Z2396,Z3376⟩,⟨Z986,(R (R Z1769 u3 3) u33 33),Z2641,Z3660⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3906,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1373,(R u71 Z1999 71),(R u121 Z3036 121)⟩,⟨⟨(R Z551 u44 44),Z4031,(R Z551 u44 44),(R Z551 u44 44)⟩,(R (R Z1502 u22 22) u29 29),Z2301,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u71 Z723 71),Z4165,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1614,(R u112 Z2467 112),Z3439⟩,⟨(R u70 Z1103 70),Z1822,Z2667,Z3721⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3948,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1389,(R u57 Z2070 57),Z3096⟩,⟨⟨Z577,Z4052,Z577,Z577⟩,Z1525,Z2328,Z3257⟩,⟨(R u112 Z778 112),Z1634,(R u112 Z2483 112),Z3566⟩,⟨(R Z1212 u120 120),Z1851,(R u56 (R u53 Z2755 53) 56),Z3789⟩⟩⟩,⟨⟨⟨⟨Z161,Z3841,Z161,Z161⟩,Z1298,(R u6 Z1924 6),(R (R Z2854 u117 117) u120 120)⟩,⟨⟨Z457,(R Z3988 u29 29),Z457,Z457⟩,Z1414,(R Z2167 u122 122),(R u121 Z3144 121)⟩,⟨⟨(R u6 Z647 6),(R Z4087 u29 29),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1565,(R u112 Z2366 112),Z3331⟩,⟨(R (R Z974 u18 18) u19 19),(R u114 Z1722 114),(R (R u114 Z2592 114) u122 122),Z3616⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3879,(R u70 Z276 70),(R u70 Z276 70)⟩,(R (R Z1347 u19 19) u59 59),(R u7 Z1965 7),(R u121 Z2937 121)⟩,⟨⟨Z503,Z4014,Z503,Z503⟩,Z1466,Z2265,Z3204⟩,⟨⟨Z686,Z4114,Z686,Z686⟩,Z1585,(R Z2406 u48 48),Z3384⟩,⟨Z996,Z1784,Z2645,Z3689⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3914,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1377,(R u71 Z2004 71),Z3052⟩,⟨⟨Z556,Z4035,Z556,Z556⟩,Z1510,Z2306,Z3239⟩,⟨(R u71 Z730 71),Z1619,(R u112 Z2471 112),Z3472⟩,⟨(R u71 Z1146 71),Z1828,(R u114 Z2677 114),Z3735⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3956,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1393,(R u121 Z2100 121),(R Z3100 u122 122)⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u29 29),Z4061,(R (R (R Z601 u5 5) u9 9) u29 29),(R (R (R Z601 u5 5) u9 9) u29 29)⟩,Z1530,Z2336,Z3261⟩,⟨Z882,Z1638,(R u112 Z2487 112),Z3572⟩,⟨(R u121 Z1246 121),(R (R Z1874 u5 5) u33 33),(R u114 Z2796 114),Z3803⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477812 ok2477812)

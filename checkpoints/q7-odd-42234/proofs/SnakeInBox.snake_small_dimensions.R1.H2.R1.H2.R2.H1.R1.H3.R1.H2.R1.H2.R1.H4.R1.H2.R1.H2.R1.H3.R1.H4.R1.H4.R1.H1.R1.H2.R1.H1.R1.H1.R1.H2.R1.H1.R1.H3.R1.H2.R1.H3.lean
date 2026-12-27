import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2456419 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 17249018081) (lf 155653) (lf 155653)) (node (lf 30239724216359) (lf 16912539772) (lf 30239724216359) (lf 30239724216359)) (lf 139101174472877) (lf 8389402701)) (node (node (lf 1433735) (lf 3457321) (lf 1433735) (lf 1433735)) (node (lf 129205167022243) (lf 126455917625396) (lf 129205167022243) (lf 129205167022243)) (lf 106115557171361) (lf 6913024035)) (node (node (lf 7896026205551422750854) (lf 3490133) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 7084346957107568115856) (lf 139653412798566) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 128107668906183) (lf 129758144315562)) (node (node (lf 10805829787) (lf 1089543) (lf 10805829787) (lf 10805829787)) (lf 136901614297241) (lf 16040714439) (lf 1153052362329948336))) (node (node (node (lf 73733) (lf 3482023) (lf 73733) (lf 73733)) (node (lf 127005875298467) (lf 14362484822) (lf 127005875298467) (lf 127005875298467)) (lf 34638576148527) (lf 69825364418639)) (node (node (lf 1812111379) (lf 3506485) (lf 1812111379) (lf 1812111379)) (node (lf 90673421238059478307651620) (lf 105565599039546) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 111063963566275) (lf 61029808365607)) (node (node (lf 6789122479188201341064) (lf 3514795) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 29140480991253) (lf 12175256455500821782594) (lf 1135037413930401964)) (node (node (lf 53330676293661) (lf 12885426181) (lf 53330676293661) (lf 53330676293661)) (lf 34638710399027) (lf 22817570836) (lf 136904835801273))) (node (node (node (lf 1630343) (lf 3260687) (lf 1630343) (lf 1630343)) (node (lf 97318121824421) (lf 100065759117336) (lf 97318121824421) (lf 97318121824421)) (lf 140200686117023) (lf 140202699612319)) (node (node (lf 83417800140907063963435012) (lf 3350935) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449485359) (lf 16644571200) (lf 7449485359) (lf 7449485359)) (lf 47834058006599) (lf 7047274569)) (node (node (lf 120409073885339) (lf 3441003) (lf 120409073885339) (lf 120409073885339)) (lf 11437260579666835849238) (lf 5167996997) (lf 16040911023)) (node (node (lf 8265006124671624773776) (lf 16912449541) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 104466222637226) (lf 123709622509769) (lf 1720445434923434046))) (node (node (node (lf 1679505) (lf 3195163) (lf 1679505) (lf 1679505)) (node (lf 1400875) (lf 109962437656616) (lf 1400875) (lf 1400875)) (lf 70922862583865) (lf 141302345490641)) (node (node (lf 47832447049751) (lf 3424585) (lf 47832447049751) (lf 47832447049751)) (node (lf 16040583343) (lf 138552827412566) (lf 16040583343) (lf 16040583343)) (lf 127007486173379) (lf 1925227)) (node (node (lf 10537361557) (lf 3375485) (lf 10537361557) (lf 10537361557)) (lf 35737953558553) (lf 6376005711) (lf 16040927441)) (node (node (lf 29140078370853) (lf 12886007872) (lf 29140078370853) (lf 29140078370853)) (lf 68723839311917) (lf 6107521051) (lf 70926889394241)))) (node (node (node (node (lf 9518817198302440767492) (lf 9482770506747171569856) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628540203047) (lf 10201735192) (lf 56628540203047) (lf 56628540203047)) (lf 7084401006900703232156) (lf 12839492374438240419868)) (node (node (lf 1695919) (lf 3260715) (lf 1695919) (lf 1695919)) (node (lf 1053944578930204834) (lf 139650057355316) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 9445602264933595545776) (lf 7315677221)) (node (node (lf 10330428900450345598996) (lf 3424599) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 3557187603) (lf 16913465468) (lf 3557187603) (lf 3557187603)) (lf 128107668971721) (lf 7315742797)) (node (node (lf 10671579287) (lf 1089553) (lf 10671579287) (lf 10671579287)) (lf 101716973658265) (lf 12396576851988690042896) (lf 24831082546))) (node (node (node (lf 1122437) (lf 3178761) (lf 1122437) (lf 1122437)) (node (lf 8486322021408760414342) (lf 15033573472) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 69823216705567) (lf 123710025195727)) (node (node (lf 10134659219) (lf 3424567) (lf 10134659219) (lf 10134659219)) (node (lf 15906218155) (lf 123157785346106) (lf 15906218155) (lf 15906218155)) (lf 565315) (lf 13208364209916567142438)) (node (node (lf 7969822190145161576584) (lf 3457381) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11363446580124630417428) (lf 129206509478091) (lf 61030076833839)) (node (node (lf 87046201075363972919820304) (lf 14362001413) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 33539064487963) (lf 188022327394326) (lf 8658067517))) (node (node (node (lf 79791760605864921497911300) (lf 3227925) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128104984289447) (lf 117657945423896) (lf 128104984289447) (lf 128104984289447)) (lf 140200551866543) (lf 9371954918371161129118)) (node (node (lf 702645114753925252) (lf 3473729) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 4228243495) (lf 119860189937736) (lf 4228243495) (lf 4228243495)) (lf 56630151012419) (lf 1621353597059530792)) (node (node (lf 120409073868947) (lf 3309935) (lf 120409073868947) (lf 120409073868947)) (lf 101717107859607) (lf 630853) (lf 131407411994831)) (node (node (lf 2886000675) (lf 1105937) (lf 2886000675) (lf 2886000675)) (lf 1548349) (lf 119311441666201) (lf 141304358756543))) (node (node (node (lf 1679517) (lf 3211553) (lf 1679517) (lf 1679517)) (node (lf 58827831894059) (lf 126455112319016) (lf 58827831894059) (lf 58827831894059)) (lf 96718788228421268288241696) (lf 1153045214564909264)) (node (node (lf 87421443301523) (lf 3162443) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737416605737) (lf 128657491050586) (lf 35737416605737) (lf 35737416605737)) (lf 8486430125394151096454) (lf 61030076801067)) (node (node (lf 12684861589) (lf 3473789) (lf 12684861589) (lf 12684861589)) (lf 31339638497305) (lf 7449731147) (lf 16040730801)) (node (node (lf 88253503491431971867082756) (lf 14362402902) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 95509714830349899919622172) (lf 122060489179290) (lf 141304359002337)))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (node (lf 96218610196643) (lf 12080783412) (lf 96218610196643) (lf 96218610196643)) (lf 35738356244535) (lf 53332690001999)) (node (node (lf 401425) (lf 3211569) (lf 401425) (lf 401425)) (node (lf 4094009387) (lf 117659958689846) (lf 4094009387) (lf 4094009387)) (lf 9445602263833815416992) (lf 7315431461)) (node (node (lf 88520954929301) (lf 3490139) (lf 88520954929301) (lf 88520954929301)) (lf 3959840803) (lf 8560262138234951729288) (lf 8389501005)) (node (node (lf 14966579351) (lf 11274616837) (lf 14966579351) (lf 14966579351)) (lf 136902151184553) (lf 123709085573321) (lf 16913465524))) (node (node (node (lf 1105927) (lf 3195149) (lf 1105927) (lf 1105927)) (node (lf 26940786663461) (lf 2031633) (lf 26940786663461) (lf 26940786663461)) (lf 106115691405495) (lf 140202833862871)) (node (node (lf 1220629) (lf 3178809) (lf 1220629) (lf 1220629)) (node (lf 12684992677) (lf 138550948364346) (lf 12684992677) (lf 12684992677)) (lf 112713432342723) (lf 131407143297191)) (node (node (lf 50031738740763) (lf 3408231) (lf 50031738740763) (lf 50031738740763)) (lf 846777897163456660) (lf 120410416439491) (lf 69826438291503)) (node (node (lf 123705863954585) (lf 15033171973) (lf 123705863954585) (lf 123705863954585)) (lf 11584834534455804051482) (lf 122610110881943) (lf 16980484285))) (node (node (node (lf 7379454313395251101828) (lf 3277079) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 101716705222793) (lf 128653061865496) (lf 101716705222793) (lf 101716705222793)) (lf 7084410014100092207262) (lf 6510338129)) (node (node (lf 30238247673875) (lf 3391811) (lf 30238247673875) (lf 30238247673875)) (node (lf 11879702695) (lf 16644636744) (lf 11879702695) (lf 11879702695)) (lf 98531217785703672605851654) (lf 136904835915977)) (node (node (lf 2214830107) (lf 3424627) (lf 2214830107) (lf 2214830107)) (lf 101167352037526) (lf 13758980293) (lf 140203773452495)) (node (node (lf 87650737709102135901454371) (lf 11275395112) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 68723839311931) (lf 136904298930329) (lf 140754602934462))) (node (node (node (lf 385041) (lf 3195173) (lf 385041) (lf 385041)) (node (lf 102816082665643) (lf 139649252048936) (lf 102816082665643) (lf 102816082665643)) (lf 106115691421873) (lf 9445746397715736690848)) (node (node (lf 118208171548823) (lf 3178833) (lf 118208171548823) (lf 118208171548823)) (node (lf 11879702701) (lf 126458870415456) (lf 11879702701) (lf 11879702701)) (lf 12101532530700077023300) (lf 13355929156955920744490)) (node (node (lf 4228128799) (lf 3408255) (lf 4228128799) (lf 4228128799)) (lf 101717107974313) (lf 14027448523) (lf 17248919761)) (node (node (lf 6641602578041397330052) (lf 15033491552) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 139101174472891) (lf 794715) (lf 141304358969537)))) (node (node (node (node (lf 1597587) (lf 3326211) (lf 1597587) (lf 1597587)) (node (lf 127005338443943) (lf 12885426193) (lf 127005338443943) (lf 127005338443943)) (lf 35738356211743) (lf 52232909938767)) (node (node (lf 1450129) (lf 3375413) (lf 1450129) (lf 1450129)) (node (lf 7315267629) (lf 128655075131446) (lf 7315267629) (lf 7315267629)) (lf 11880144576919061954627) (lf 1603340847549022244)) (node (node (lf 101715094462601) (lf 3375457) (lf 101715094462601) (lf 101715094462601)) (lf 31339638579237) (lf 58829979623499) (lf 15906726093)) (node (node (lf 35736342749209) (lf 12214255621) (lf 35736342749209) (lf 35736342749209)) (lf 9150449853405433594024) (lf 15101206733) (lf 16712016089))) (node (node (node (lf 581639) (lf 3326221) (lf 581639) (lf 581639)) (node (lf 89464347826477860678582308) (lf 17046683665) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 106115691372719) (lf 122610245099727)) (node (node (lf 29139004497941) (lf 3522875) (lf 29139004497941) (lf 29139004497941)) (node (lf 1433647) (lf 119859653066816) (lf 1433647) (lf 1433647)) (lf 112163609419908) (lf 127558852591782)) (node (node (lf 102815008792731) (lf 3539303) (lf 102815008792731) (lf 102815008792731)) (lf 34638307581975) (lf 981897982156300482) (lf 16040943823)) (node (node (lf 123708011454621) (lf 15704342533) (lf 123708011454621) (lf 123708011454621)) (lf 105016045559979) (lf 122060287959190) (lf 70927023726655))) (node (node (node (lf 237573) (lf 3473689) (lf 237573) (lf 237573)) (node (lf 8560081976655523119240) (lf 98967321215016) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 9371810785588483047582) (lf 6510223393)) (node (node (lf 47832447000599) (lf 3227975) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819226795) (lf 123159664394326) (lf 12819226795) (lf 12819226795)) (lf 118211393167559) (lf 16712016041)) (node (node (lf 4093878293) (lf 3252619) (lf 4093878293) (lf 4093878293)) (lf 35737953558581) (lf 15906480325) (lf 17248936173)) (node (node (lf 93469629776035) (lf 12214919222) (lf 93469629776035) (lf 93469629776035)) (lf 68723570860077) (lf 1117015867454570648) (lf 2105473))) (node (node (node (lf 1302673) (lf 3227943) (lf 1302673) (lf 1302673)) (node (lf 129205167038635) (lf 109963242962996) (lf 129205167038635) (lf 129205167038635)) (lf 141300197744825) (lf 811075)) (node (node (lf 118209782145171) (lf 3375445) (lf 118209782145171) (lf 118209782145171)) (node (lf 106114751766697) (lf 139653010145376) (lf 106114751766697) (lf 106114751766697)) (lf 12101532530700077006856) (lf 131407411765419)) (node (node (lf 6375596059) (lf 3539327) (lf 6375596059) (lf 6375596059)) (lf 106115288719513) (lf 13893198023) (lf 15638077617)) (node (node (lf 810742502202318980) (lf 15704580202) (lf 810742502202318980) (lf 810742502202318980)) (lf 139100906021021) (lf 745501) (lf 17249050873))))) (node (node (node (node (node (lf 286739) (lf 17249018049) (lf 286739) (lf 286739)) (node (lf 56628003282983) (lf 17046683655) (lf 56628003282983) (lf 56628003282983)) (lf 139101174472861) (lf 8389402653)) (node (node (lf 1695879) (lf 3522857) (lf 1695879) (lf 1695879)) (node (lf 837765199746654370) (lf 128654940913716) (lf 837765199746654370) (lf 837765199746654370)) (lf 106115557105825) (lf 7181459523)) (node (node (lf 1253401) (lf 3539285) (lf 1253401) (lf 1253401)) (node (lf 3691421747) (lf 16644915306) (lf 3691421747) (lf 3691421747)) (lf 119311039013061) (lf 130857655943338)) (node (node (lf 10805829783) (lf 1106053) (lf 10805829783) (lf 10805829783)) (lf 106115288703145) (lf 16040845519) (lf 1153052362061512880))) (node (node (node (lf 172037) (lf 3514795) (lf 172037) (lf 172037)) (node (lf 127005875364007) (lf 14630469649) (lf 127005875364007) (lf 127005875364007)) (lf 34638576148511) (lf 69825364418591)) (node (node (lf 3422724115) (lf 3522869) (lf 3422724115) (lf 3422724115)) (node (lf 11879686315) (lf 109963645616186) (lf 11879686315) (lf 11879686315)) (lf 1613893) (lf 13208364209916567371846)) (node (node (lf 7969714099905612644488) (lf 3375461) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 33538930286613) (lf 12175328519692063703115) (lf 1957999)) (node (node (lf 53330676293657) (lf 12885991488) (lf 53330676293657) (lf 53330676293657)) (lf 34638710399019) (lf 1761367) (lf 1153058409375531192))) (node (node (node (lf 1122313) (lf 3293455) (lf 1122313) (lf 1122313)) (node (lf 101716168335525) (lf 102264782405656) (lf 101716168335525) (lf 101716168335525)) (lf 105015911309487) (lf 140202699579599)) (node (node (lf 86321931657363) (lf 3375425) (lf 86321931657363) (lf 86321931657363)) (node (lf 3154468903) (lf 138551351017536) (lf 3154468903) (lf 3154468903)) (lf 56630151028807) (lf 7047274537)) (node (node (lf 102815008776339) (lf 3457387) (lf 102815008776339) (lf 102815008776339)) (lf 11437260579116744491030) (lf 7315497035) (lf 17114718415)) (node (node (lf 1335331) (lf 16912523388) (lf 1335331) (lf 1335331)) (lf 104466222637210) (lf 136904298930391) (lf 1720445434923302974))) (node (node (node (lf 1286277) (lf 3244315) (lf 1286277) (lf 1286277)) (node (lf 32438747504683) (lf 117659019165736) (lf 32438747504683) (lf 32438747504683)) (lf 35738356162593) (lf 123710025113761)) (node (node (lf 84022336846697872777953286) (lf 3457353) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8781505959783715651750) (lf 139652339056726) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 127008023044291) (lf 61030211084331)) (node (node (lf 12684861595) (lf 3391869) (lf 12684861595) (lf 12684861595)) (lf 31339772715033) (lf 7449747535) (lf 16040927409)) (node (node (lf 3020234789) (lf 13422362631) (lf 3020234789) (lf 3020234789)) (lf 68723839311901) (lf 1558297154224209946) (lf 1729453183732547648)))) (node (node (node (node (lf 1204357) (lf 3162371) (lf 1204357) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 11274616849) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 9298010295745849426076) (lf 1826911)) (node (node (lf 927837191354318982) (lf 3309867) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1417261) (lf 102266795671606) (lf 1417261) (lf 1417261)) (lf 9445602264933595545760) (lf 7315726405)) (node (node (lf 10330428896601853558792) (lf 3473751) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3959873587) (lf 17047683198) (lf 3959873587) (lf 3959873587)) (lf 8560262142083443769540) (lf 7315742765)) (node (node (lf 12819095707) (lf 1187973) (lf 12819095707) (lf 12819095707)) (lf 136901614280873) (lf 12396644407632502292496) (lf 2072825))) (node (node (node (lf 1220741) (lf 3211529) (lf 1220741) (lf 1220741)) (node (lf 8486322024707362447494) (lf 15435874321) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 69823216672815) (lf 140202833862875)) (node (node (lf 10403094675) (lf 3473719) (lf 10403094675) (lf 10403094675)) (node (lf 11879686309) (lf 126456320278586) (lf 11879686309) (lf 11879686309)) (lf 5167980613) (lf 13208364209366475784230)) (node (node (lf 7969822190145161560200) (lf 3506533) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11363464594523139899412) (lf 120410282221763) (lf 69826438324303)) (node (node (lf 88521357631641) (lf 14362386518) (lf 88521357631641) (lf 88521357631641)) (lf 34638576115755) (lf 1540282755446259734) (lf 8389500989))) (node (node (node (lf 110512261243017) (lf 3277077) (lf 110512261243017) (lf 110512261243017)) (node (lf 128105521160359) (lf 119856968712216) (lf 128105521160359) (lf 128105521160359)) (lf 140200551866527) (lf 9371954918370892693662)) (node (node (lf 810733704834072708) (lf 3522881) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 7449468967) (lf 123158724870216) (lf 7449468967) (lf 7449468967)) (lf 56630687883331) (lf 16712016103)) (node (node (lf 837756402579759250) (lf 3482023) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015642742935) (lf 7315497029) (lf 131407411994799)) (node (node (lf 3422871587) (lf 10200743943) (lf 3422871587) (lf 3422871587)) (lf 35738222026805) (lf 136903762043033) (lf 140203773386943))) (node (node (node (lf 1679533) (lf 3277089) (lf 1679533) (lf 1679533)) (node (lf 58827831861283) (lf 128654135607336) (lf 58827831861283) (lf 58827831861283)) (lf 96718788228421268288176160) (lf 1013431976446263456)) (node (node (lf 100615582834835) (lf 3195211) (lf 100615582834835) (lf 100615582834835)) (node (lf 11215841098488869093392) (lf 16644784218) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 8486466157489704943750) (lf 61030076604459)) (node (node (lf 1302559) (lf 3539325) (lf 1302559) (lf 1302559)) (lf 35737953443865) (lf 6375989319) (lf 17248919785)) (node (node (lf 95119098552483) (lf 14630469639) (lf 95119098552483) (lf 95119098552483)) (lf 106115557187765) (lf 14899962010) (lf 141304359002305)))) (node (node (node (node (lf 1335431) (lf 3227907) (lf 1335431) (lf 1335431)) (node (lf 100616656707747) (lf 12214255633) (lf 100616656707747) (lf 100616656707747)) (lf 35738356244511) (lf 69825498701911)) (node (node (lf 663569) (lf 3309873) (lf 663569) (lf 663569)) (node (lf 7315234859) (lf 119858981978166) (lf 7315234859) (lf 7315234859)) (lf 1597507) (lf 1603340847951921220)) (node (node (lf 119307280507029) (lf 3342685) (lf 119307280507029) (lf 119307280507029)) (lf 3959840787) (lf 8560262142083443769480) (lf 8389500973)) (node (node (lf 14966841503) (lf 11275378728) (lf 14966841503) (lf 14966841503)) (lf 136902151184537) (lf 14027448521) (lf 17249018089))) (node (node (node (lf 73735) (lf 3244301) (lf 73735) (lf 73735)) (node (lf 57727112241189) (lf 2031761) (lf 57727112241189) (lf 57727112241189)) (lf 106115691405487) (lf 123710025162911)) (node (node (lf 29138736029715) (lf 3359035) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906218149) (lf 139650460008506) (lf 15906218149) (lf 15906218149)) (lf 918844288368394372) (lf 130857454854342)) (node (node (lf 50031738707987) (lf 3424615) (lf 50031738707987) (lf 50031738707987)) (lf 1499191) (lf 129206509461699) (lf 13503516619794991923246)) (node (node (lf 123708011454623) (lf 15033475168) (lf 123708011454623) (lf 123708011454623)) (lf 11584834534455803985946) (lf 119311441649815) (lf 140754468831420))) (node (node (node (lf 237585) (lf 3375385) (lf 237585) (lf 237585)) (node (lf 128105521225897) (lf 16644243480) (lf 128105521225897) (lf 128105521225897)) (lf 9371810785588751548590) (lf 8657838175)) (node (node (lf 47830433718291) (lf 3424579) (lf 47830433718291) (lf 47830433718291)) (node (lf 12819243183) (lf 138551887888456) (lf 12819243183) (lf 12819243183)) (lf 113812943986883) (lf 136904835915945)) (node (node (lf 1946378261) (lf 3473779) (lf 1946378261) (lf 1946378261)) (lf 855785096552431766) (lf 15906480331) (lf 140203773452463)) (node (node (lf 11208532131) (lf 12080021511) (lf 11208532131) (lf 11208532131)) (lf 33539064504365) (lf 136903761928345) (lf 1153061708313116862))) (node (node (node (lf 647185) (lf 3227941) (lf 647185) (lf 647185)) (node (lf 129204361732267) (lf 100067638165556) (lf 129204361732267) (lf 129204361732267)) (lf 106115691421857) (lf 1153045214162190496)) (node (node (lf 118209782161559) (lf 3211601) (lf 118209782161559) (lf 118209782161559)) (node (lf 106114751783081) (lf 128657893703776) (lf 106114751783081) (lf 106114751783081)) (lf 12101424440460528091144) (lf 13355938164155175485482)) (node (node (lf 6375612447) (lf 3441023) (lf 6375612447) (lf 6375612447)) (lf 101717107974297) (lf 14027448519) (lf 15906513073)) (node (node (lf 774711505958748292) (lf 15435874311) (lf 774711505958748292) (lf 774711505958748292)) (lf 103916399665325) (lf 8389402715) (lf 17249067233)))) (node (node (node (node (lf 1597603) (lf 3350935) (lf 1597603) (lf 1597603)) (node (lf 127005875314855) (lf 13422362641) (lf 127005875314855) (lf 127005875314855)) (lf 69823350956087) (lf 69825364451415)) (node (node (lf 1712273) (lf 3391797) (lf 1712273) (lf 1712273)) (node (lf 4094009381) (lf 16644489270) (lf 4094009381) (lf 4094009381)) (lf 13356277955) (lf 1603340847951675428)) (node (node (lf 119309428007061) (lf 3408225) (lf 119309428007061) (lf 119309428007061)) (lf 31339638579221) (lf 58829174300739) (lf 15906726061)) (node (node (lf 53328528793625) (lf 12214902838) (lf 53328528793625) (lf 53328528793625)) (lf 9150449853405433594008) (lf 15101206729) (lf 16712016057))) (node (node (node (lf 1122439) (lf 3162383) (lf 1122439) (lf 1122439)) (node (lf 89464347790445215167578120) (lf 17046839422) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 106115691372703) (lf 140202699612375)) (node (node (lf 1946361877) (lf 3178813) (lf 1946361877) (lf 1946361877)) (node (lf 3288719403) (lf 123158187999296) (lf 3288719403) (lf 3288719403)) (lf 1630279) (lf 1071984270166769830)) (node (node (lf 120407194837147) (lf 3342697) (lf 120407194837147) (lf 120407194837147)) (lf 11437260579666835947558) (lf 1053955576194228418) (lf 16040943791)) (node (node (lf 123708011454617) (lf 15704563818) (lf 123708011454617) (lf 123708011454617)) (lf 105016045559963) (lf 118761685827734) (lf 70927023595583))) (node (node (node (lf 368669) (lf 3490073) (lf 368669) (lf 368669)) (node (lf 8560118005452542083208) (lf 100066832859176) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 9371806279240076607646) (lf 12987084341976450596896)) (node (node (lf 30238650327059) (lf 3342663) (lf 30238650327059) (lf 30238650327059)) (node (lf 16040452267) (lf 126458199326806) (lf 16040452267) (lf 16040452267)) (lf 127007486189767) (lf 15638012073)) (node (node (lf 237589) (lf 3449251) (lf 237589) (lf 237589)) (lf 31339772813353) (lf 1062963875027697860) (lf 16040960209)) (node (node (lf 1351717) (lf 12482723847) (lf 1351717) (lf 1351717)) (lf 35738221977645) (lf 1117012018962432152) (lf 70927023841377))) (node (node (node (lf 1433745) (lf 3309863) (lf 1433745) (lf 1433745)) (node (lf 102816082649251) (lf 117659824472116) (lf 102816082649251) (lf 102816082649251)) (lf 106115691323553) (lf 811043)) (node (node (lf 118209782210711) (lf 3391829) (lf 118209782210711) (lf 118209782210711)) (node (lf 11879686313) (lf 128658296356966) (lf 11879686313) (lf 11879686313)) (lf 128106595147973) (lf 130857723322570)) (node (node (lf 4228112407) (lf 3178881) (lf 4228112407) (lf 4228112407)) (lf 136902151184567) (lf 14966972619) (lf 1153052362330144976)) (node (node (lf 1368103) (lf 2031623) (lf 1368103) (lf 1368103)) (lf 106115557138605) (lf 794701) (lf 17249050849))))) (node (node (node (node (node (lf 548883) (lf 141303956119745) (lf 548883) (lf 548883)) (node (lf 56628540153895) (lf 17046757502) (lf 56628540153895) (lf 56628540153895)) (lf 139100905971885) (lf 1024077)) (node (node (lf 1433759) (lf 3162411) (lf 1433759) (lf 1433759)) (node (lf 1053937981860438178) (lf 16644472884) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 106115288670369) (lf 7181459491)) (node (node (lf 31338296188951) (lf 3359063) (lf 31338296188951) (lf 31338296188951)) (node (lf 3959857203) (lf 138554169589866) (lf 3959857203) (lf 3959857203)) (lf 128107132035269) (lf 1941613)) (node (node (lf 12819112095) (lf 139269) (lf 12819112095) (lf 12819112095)) (lf 106115288703129) (lf 8781650092566125297862) (lf 1153051262549885104))) (node (node (node (lf 303109) (lf 3547567) (lf 303109) (lf 303109)) (node (lf 6715398561535624495238) (lf 14630920282) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 69823216705591) (lf 105784551419033653416149022)) (node (node (lf 1812127763) (lf 3359031) (lf 1812127763) (lf 1812127763)) (node (lf 11611234469) (lf 117660227125306) (lf 11611234469) (lf 11611234469)) (lf 4899512387) (lf 13208364209916567371814)) (node (node (lf 7969822190145161576596) (lf 3391845) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 11363464596172608782372) (lf 113813212455107) (lf 69826438324327)) (node (node (lf 87045020344130017658339344) (lf 13422362629) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 34638710399003) (lf 188022797295686) (lf 2072701))) (node (node (node (lf 40134926082057) (lf 3326223) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716705222823) (lf 105563317338136) (lf 101716705222823) (lf 101716705222823)) (lf 105015911309471) (lf 140202699579551)) (node (node (lf 99516071190675) (lf 3408193) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228243499) (lf 139650862661696) (lf 4228243499) (lf 4228243499)) (lf 56630687899719) (lf 57731273269289)) (node (node (lf 120407194820755) (lf 3342701) (lf 120407194820755) (lf 120407194820755)) (lf 105015777091751) (lf 5436448837) (lf 17114718383)) (node (node (lf 2617548835) (lf 17046683653) (lf 2617548835) (lf 2617548835)) (lf 103366643761306) (lf 123709622509721) (lf 14093889002892771967038))) (node (node (node (lf 1417349) (lf 3277083) (lf 1417349) (lf 1417349)) (node (lf 58827026571307) (lf 119858042454056) (lf 58827026571307) (lf 58827026571307)) (lf 96716463925156082222497824) (lf 141302345490593)) (node (node (lf 84023517438318590189256710) (lf 3490121) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1450033) (lf 123159932829786) (lf 1450033) (lf 1450033)) (lf 127008023109831) (lf 59930565173291)) (node (node (lf 10805813397) (lf 3416479) (lf 10805813397) (lf 10805813397)) (lf 35737953542185) (lf 5302214727) (lf 17248936145)) (node (node (lf 3557105701) (lf 13422878792) (lf 3557105701) (lf 3557105701)) (lf 68723570810925) (lf 122610245001371) (lf 141304359002361)))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 1335429) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 11275477032) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9298023808193998979228) (lf 53332690034775)) (node (node (lf 139273) (lf 3457325) (lf 139273) (lf 139273)) (node (lf 3288703019) (lf 105565330604086) (lf 3288703019) (lf 3288703019)) (lf 9445602264933595480224) (lf 7315726373)) (node (node (lf 10330428900450345598984) (lf 3490135) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 3691405347) (lf 139654889193596) (lf 3691405347) (lf 3691405347)) (lf 7969930299079227113608) (lf 68726792478797)) (node (node (lf 14966579355) (lf 10200743941) (lf 14966579355) (lf 14966579355)) (lf 136901614280857) (lf 114912858317001) (lf 2039989))) (node (node (node (lf 1351813) (lf 3227913) (lf 1351813) (lf 1351813)) (node (lf 8486322024707295297670) (lf 15436226662) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 69823216672799) (lf 123710025195679)) (node (node (lf 10403111059) (lf 3506487) (lf 10403111059) (lf 10403111059)) (node (lf 12685025453) (lf 128655343566906) (lf 12685025453) (lf 12685025453)) (lf 598085) (lf 131407277777063)) (node (node (lf 1269787) (lf 3539301) (lf 1269787) (lf 1269787)) (lf 11363464596172608667668) (lf 129206375243971) (lf 69826438324271)) (node (node (lf 123705863954589) (lf 14630469637) (lf 123705863954589) (lf 123705863954589)) (lf 34638576050203) (lf 1540282755446259734) (lf 1711438235534458940))) (node (node (node (lf 6198790635083801870468) (lf 3211543) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716705222821) (lf 123155503644696) (lf 101716705222821) (lf 101716705222821)) (lf 140200551833775) (lf 9371950412022486253726)) (node (node (lf 810733705035423876) (lf 3547567) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 7449600047) (lf 126457259802696) (lf 7449600047) (lf 7449600047)) (lf 56630687948871) (lf 15638257865)) (node (node (lf 981871590655615122) (lf 3359091) (lf 981871590655615122) (lf 981871590655615122)) (lf 104465954168998) (lf 893005) (lf 140203773485263)) (node (node (lf 3422904355) (lf 10201653272) (lf 3422904355) (lf 3422904355)) (lf 35738222026797) (lf 136904298930377) (lf 140754603065566))) (node (node (node (lf 918828892453732484) (lf 3522851) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10994520702001000833058) (lf 16644374568) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 96718788228421268019740704) (lf 1153045214564909216)) (node (node (lf 118207768879251) (lf 3244363) (lf 118207768879251) (lf 118207768879251)) (node (lf 11215908654132681342992) (lf 138553095848026) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1646665) (lf 13355938164705535475786)) (node (node (lf 2214846491) (lf 3359103) (lf 2214846491) (lf 2214846491)) (lf 11511056563710617518104) (lf 7449731143) (lf 15906709713)) (node (node (lf 99517145063587) (lf 14630838362) (lf 99517145063587) (lf 99517145063587)) (lf 106115557187757) (lf 14698496154) (lf 17249067257)))) (node (node (node (node (lf 1597575) (lf 3260675) (lf 1597575) (lf 1597575)) (node (lf 127004935774371) (lf 12215001142) (lf 127004935774371) (lf 127004935774371)) (lf 69823350956091) (lf 69825498701903)) (node (node (lf 1187977) (lf 3162419) (lf 1187977) (lf 1187977)) (node (lf 3288703013) (lf 123157516910646) (lf 3288703013) (lf 3288703013)) (lf 5033730115) (lf 1603340847951921188)) (node (node (lf 101715631349911) (lf 3318163) (lf 101715631349911) (lf 101715631349911)) (lf 92484965266054652776169490) (lf 8560262142083443753096) (lf 13429788191944845393964)) (node (node (lf 8191210140627843104918) (lf 12080021509) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136901614182553) (lf 15101206735) (lf 17249018073))) (node (node (node (lf 188423) (lf 3260685) (lf 188423) (lf 188423)) (node (lf 57727649128485) (lf 16912449553) (lf 57727649128485) (lf 57727649128485)) (lf 106115691405471) (lf 140202833862863)) (node (node (lf 1677893651) (lf 3391803) (lf 1677893651) (lf 1677893651)) (node (lf 15906349229) (lf 109964048269376) (lf 15906349229) (lf 15906349229)) (lf 109964384813188) (lf 130857454854310)) (node (node (lf 10404224882845128286226) (lf 3457383) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 31339772698647) (lf 129207314800843) (lf 16040943847)) (node (node (lf 106113677893785) (lf 15435874309) (lf 106113677893785) (lf 106113677893785)) (lf 11584825526706189451290) (lf 122609976533143) (lf 2089087))) (node (node (node (lf 368657) (lf 3408153) (lf 368657) (lf 368657)) (node (lf 6789194545579406164104) (lf 138548666662936) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9371810785588751548574) (lf 6510338081)) (node (node (lf 30238650343447) (lf 3490115) (lf 30238650343447) (lf 30238650343447)) (node (lf 16040468655) (lf 139651399532616) (lf 16040468655) (lf 16040468655)) (lf 118210990497987) (lf 128108608430249)) (node (node (lf 237595) (lf 3506547) (lf 237595) (lf 237595)) (lf 104465886920854) (lf 14027432133) (lf 9372022478413690945710)) (node (node (lf 11476967587) (lf 12080701492) (lf 11476967587) (lf 11476967587)) (lf 33539064504349) (lf 1117015867454570696) (lf 1153061708313116862))) (node (node (node (lf 385055) (lf 3309861) (lf 385055) (lf 385055)) (node (lf 102815948431523) (lf 102266661453876) (lf 102815948431523) (lf 102815948431523)) (lf 106115691389105) (lf 843875)) (node (node (lf 100615985488019) (lf 3244369) (lf 100615985488019) (lf 100615985488019)) (node (lf 11879702697) (lf 16644833376) (lf 11879702697) (lf 11879702697)) (lf 12101532526851584983048) (lf 131407546245323)) (node (node (lf 2080595991) (lf 3473791) (lf 2080595991) (lf 2080595991)) (lf 136901614297269) (lf 14966989007) (lf 17248886993)) (node (node (lf 810740302977712260) (lf 15436144742) (lf 810740302977712260) (lf 810740302977712260)) (lf 103916399665309) (lf 745549) (lf 17249067201)))) (node (node (node (node (lf 873787397950718084) (lf 3416479) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 100617059360931) (lf 13422960712) (lf 100617059360931) (lf 100617059360931)) (lf 69823350956079) (lf 69825364451407)) (node (node (lf 1204243) (lf 3424565) (lf 1204243) (lf 1204243)) (node (lf 7315234853) (lf 138550679928886) (lf 7315234853) (lf 7315234853)) (lf 13624713411) (lf 1892455)) (node (node (lf 101715631349897) (lf 3440993) (lf 101715631349897) (lf 101715631349897)) (lf 33538661834789) (lf 58829979639883) (lf 16980484301)) (node (node (lf 53330676293663) (lf 12482723845) (lf 53330676293663) (lf 53330676293663)) (lf 9150449853405299277976) (lf 8265082710607389065360) (lf 16711884985))) (node (node (node (lf 1237127) (lf 3211535) (lf 1237127) (lf 1237127)) (node (lf 89464347826474012186542088) (lf 92369177608216) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 140200686117047) (lf 122610245099679)) (node (node (lf 3556974613) (lf 3277117) (lf 3556974613) (lf 3556974613)) (node (lf 3288719399) (lf 126456722931776) (lf 3288719399) (lf 3288719399)) (lf 47833655337027) (lf 130857387475110)) (node (node (lf 102814874558611) (lf 3359083) (lf 102814874558611) (lf 102814874558611)) (lf 11437260579666835947542) (lf 1679437) (lf 17114718439)) (node (node (lf 7084274890716363292816) (lf 2031621) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 103916399583387) (lf 999917878962077846) (lf 69826438225983))) (node (node (node (lf 9887797121271134814212) (lf 3522841) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560118009301034123400) (lf 102265856147496) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1581121) (lf 123710025179345)) (node (node (lf 47830836371475) (lf 3375433) (lf 47830836371475) (lf 47830836371475)) (node (lf 12819226791) (lf 128657222615126) (lf 12819226791) (lf 12819226791)) (lf 127008023060679) (lf 136904835670185)) (node (node (lf 499741) (lf 3187075) (lf 499741) (lf 499741)) (lf 31339772813337) (lf 1695823) (lf 16040960177)) (node (node (lf 2751766563) (lf 12483354682) (lf 2751766563) (lf 2751766563)) (lf 35738221977629) (lf 1117015867454455960) (lf 70927023841345))) (node (node (node (lf 1695889) (lf 3375401) (lf 1695889) (lf 1695889)) (node (lf 129204361715875) (lf 119858847760436) (lf 129204361715875) (lf 129204361715875)) (lf 141300197744801) (lf 7181492323)) (node (node (lf 6715326495144419672198) (lf 3424597) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953460909) (lf 16644882534) (lf 12953460909) (lf 12953460909)) (lf 119311039013063) (lf 130857723322538)) (node (node (lf 6375596055) (lf 57349) (lf 6375596055) (lf 6375596055)) (lf 101717107875993) (lf 16040714443) (lf 1153052362330144944)) (node (node (lf 30239321546787) (lf 2031751) (lf 30239321546787) (lf 30239321546787)) (lf 106115557138589) (lf 1024097) (lf 17249050817))))) (node (node (node (node (node (lf 548899) (lf 17248821441) (lf 548899) (lf 548899)) (node (lf 56628540137507) (lf 10200743953) (lf 56628540137507) (lf 56628540137507)) (lf 139100905971869) (lf 1024029)) (node (node (lf 1695903) (lf 3195179) (lf 1695903) (lf 1695903)) (node (lf 1053944579064430763) (lf 138550545711156) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 7121298999747529801888) (lf 7315677253)) (node (node (lf 10330320810210796666888) (lf 3408215) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 3557187619) (lf 139653681234026) (lf 3557187619) (lf 3557187619)) (lf 128107668906181) (lf 8389501035)) (node (node (lf 14966595743) (lf 1187845) (lf 14966595743) (lf 14966595743)) (lf 136902151184565) (lf 1712209) (lf 811059))) (node (node (node (lf 565253) (lf 3383707) (lf 565253) (lf 565253)) (node (lf 8486285992611741450374) (lf 15033171985) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 69823216705583) (lf 123710025195735)) (node (node (lf 3422740499) (lf 3408183) (lf 3422740499) (lf 3422740499)) (node (lf 12684992683) (lf 119859250413626) (lf 12684992683) (lf 12684992683)) (lf 4899512387) (lf 13208337187768711561254)) (node (node (lf 7969822186296669536392) (lf 3424613) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11363464596172608782356) (lf 120410416455883) (lf 61030076833871)) (node (node (lf 87046200935750735069642768) (lf 13422862408) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 33539064487979) (lf 188022797295638) (lf 8658067565))) (node (node (node (lf 79790579942186610048679940) (lf 3178773) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 97318121824393) (lf 109961363914776) (lf 97318121824393) (lf 97318121824393)) (lf 140200551866551) (lf 8265145767599913156766)) (node (node (lf 99516339658901) (lf 3440961) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449468971) (lf 117661166649416) (lf 7449468971) (lf 7449468971)) (lf 47834057990211) (lf 7047028777)) (node (node (lf 120409073901723) (lf 3285391) (lf 120409073901723) (lf 120409073901723)) (lf 105015777091735) (lf 663629) (lf 140203773485287)) (node (node (lf 2885984291) (lf 17046741118) (lf 2885984291) (lf 2885984291)) (lf 104466155389082) (lf 136903762043081) (lf 1720444884026638398))) (node (node (node (lf 1417373) (lf 3178785) (lf 1417373) (lf 1417373)) (node (lf 58827831877675) (lf 123156577386536) (lf 58827831877675) (lf 58827831877675)) (lf 96718788228421268288241712) (lf 123709622460577)) (node (node (lf 84023517546408279781031942) (lf 3539273) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 35737416622121) (lf 126458467762266) (lf 35737416622121) (lf 35737416622121)) (lf 7896134315035445444742) (lf 59930564976683)) (node (node (lf 12684894365) (lf 3441021) (lf 12684894365) (lf 12684894365)) (lf 35737953542169) (lf 6375989323) (lf 17248936113)) (node (node (lf 3557138469) (lf 14362001415) (lf 3557138469) (lf 3557138469)) (lf 68723570810909) (lf 14899962058) (lf 17249067261)))) (node (node (node (node (lf 1597573) (lf 3195139) (lf 1597573) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 12080021521) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1564735) (lf 69825498701915)) (node (node (lf 270353) (lf 3178801) (lf 270353) (lf 270353)) (node (lf 3020251173) (lf 109963377180726) (lf 3020251173) (lf 3020251173)) (lf 9445602264933327044768) (lf 7046996005)) (node (node (lf 10330428900450345582600) (lf 3539287) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 3691405331) (lf 8560226109437932765320) (lf 68726792478765)) (node (node (lf 12819095703) (lf 10201636888) (lf 12819095703) (lf 12819095703)) (lf 106115288604825) (lf 14027448525) (lf 2072757))) (node (node (node (lf 1613957) (lf 3178765) (lf 1613957) (lf 1613957)) (node (lf 1384489) (lf 15704342545) (lf 1384489) (lf 1384489)) (lf 96111964126363120197550110) (lf 123710025162959)) (node (node (lf 84672462880915) (lf 3522871) (lf 84672462880915) (lf 84672462880915)) (node (lf 15906250925) (lf 16644522042) (lf 15906250925) (lf 15906250925)) (lf 630853) (lf 128108608413863)) (node (node (lf 50031738724379) (lf 3359079) (lf 50031738724379) (lf 50031738724379)) (lf 103915996881045) (lf 129207314784459) (lf 69826438291535)) (node (node (lf 106113677910169) (lf 14630821978) (lf 106113677910169) (lf 106113677910169)) (lf 11584834534455804051498) (lf 122610110881991) (lf 17249050813))) (node (node (node (lf 7379382255801213173892) (lf 3227927) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128105521160357) (lf 126454038577176) (lf 128105521160357) (lf 128105521160357)) (lf 140200551833759) (lf 1843297)) (node (node (lf 1237015) (lf 3359043) (lf 1237015) (lf 1237015)) (node (lf 11879702699) (lf 128656283091016) (lf 11879702699) (lf 11879702699)) (lf 98530627489893313900199942) (lf 15638257833)) (node (node (lf 1286173) (lf 3391859) (lf 1286173) (lf 1286173)) (lf 104465954168982) (lf 14027432139) (lf 140203773485231)) (node (node (lf 6644129827) (lf 11274616839) (lf 6644129827) (lf 6644129827)) (lf 35738222026781) (lf 123709622395033) (lf 140754603065534))) (node (node (node (lf 253969) (lf 3178789) (lf 253969) (lf 253969)) (node (lf 10994736874783114616866) (lf 138549740404776) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 96718788228420168508112928) (lf 1153045214564843680)) (node (node (lf 100615985504407) (lf 3342667) (lf 100615985504407) (lf 100615985504407)) (node (lf 106114751783085) (lf 139652607492186) (lf 106114751783085) (lf 106114751783085)) (lf 44535120453641) (lf 13355938164705535475754)) (node (node (lf 2214846487) (lf 3383707) (lf 2214846487) (lf 2214846487)) (lf 106115288719541) (lf 7449862223) (lf 15906709681)) (node (node (lf 99517413531813) (lf 15033171975) (lf 99517413531813) (lf 99517413531813)) (lf 106115557187741) (lf 122060489179290) (lf 141304358969569)))) (node (node (node (node (lf 1335443) (lf 3293443) (lf 1335443) (lf 1335443)) (node (lf 100617059377319) (lf 12482723857) (lf 100617059377319) (lf 100617059377319)) (lf 35738356211759) (lf 69825498701855)) (node (node (lf 1319057) (lf 3195187) (lf 1319057) (lf 1319057)) (node (lf 4094042157) (lf 126456051843126) (lf 4094042157) (lf 4094042157)) (lf 5033746499) (lf 1603338648525766692)) (node (node (lf 119307817394327) (lf 3342687) (lf 119307817394327) (lf 119307817394327)) (lf 1482805) (lf 1663051) (lf 16980484331)) (node (node (lf 1318945) (lf 12080685108) (lf 1318945) (lf 1318945)) (lf 7084382990303170461848) (lf 14027432137) (lf 17249018041))) (node (node (node (lf 319495) (lf 3293453) (lf 319495) (lf 319495)) (node (lf 89462576903014139050622984) (lf 16912621692) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 140200686117051) (lf 140202833862815)) (node (node (lf 3556941843) (lf 3440955) (lf 3556941843) (lf 3556941843)) (node (lf 8707709976289488486564) (lf 117660629778496) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 112163408068740) (lf 1071984270166769830)) (node (node (lf 10404368998033204142098) (lf 3506535) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 34638307680279) (lf 129207314768067) (lf 17114718443)) (node (node (lf 123705863938201) (lf 15436128358) (lf 123705863938201) (lf 123705863938201)) (lf 11584834533905444192282) (lf 122060287959238) (lf 70927023726687))) (node (node (node (lf 630801) (lf 3424537) (lf 630801) (lf 630801)) (node (lf 8560118009301034123428) (lf 139648178307096) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9371810785588751483038) (lf 8657838161)) (node (node (lf 47830836387863) (lf 3211591) (lf 47830836387863) (lf 47830836387863)) (node (lf 11745452199) (lf 119861129461846) (lf 11745452199) (lf 11745452199)) (lf 127007083520195) (lf 16712016073)) (node (node (lf 270365) (lf 3539315) (lf 270365) (lf 270365)) (lf 1515577) (lf 15906513101) (lf 16040960233)) (node (node (lf 11476983971) (lf 12214255623) (lf 11476983971) (lf 11476983971)) (lf 68723570860085) (lf 1008925627905540248) (lf 140203706269886))) (node (node (node (lf 9961593105864873607174) (lf 3211559) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129204227498147) (lf 105565196386356) (lf 129204227498147) (lf 129204227498147)) (lf 106115691389089) (lf 876643)) (node (node (lf 118208171532435) (lf 3342673) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953460911) (lf 138553498501216) (lf 12953460911) (lf 12953460911)) (lf 12101532530700077023240) (lf 130307900137643)) (node (node (lf 4228112411) (lf 3506559) (lf 4228112411) (lf 4228112411)) (lf 106115288719529) (lf 16040730831) (lf 17248886961)) (node (node (lf 810742502000967812) (lf 15704342535) (lf 810742502000967812) (lf 810742502000967812)) (lf 139100906021037) (lf 1024091) (lf 141304358772929)))) (node (node (node (node (lf 1089541) (lf 3449251) (lf 1089541) (lf 1089541)) (node (lf 127005338427555) (lf 14362001425) (lf 127005338427555) (lf 127005338427555)) (lf 69823350956063) (lf 69825364451359)) (node (node (lf 1543675923) (lf 3473717) (lf 1543675923) (lf 1543675923)) (node (lf 7315365933) (lf 139650191573046) (lf 7315365933) (lf 7315365933)) (lf 13624729795) (lf 61029942616135)) (node (node (lf 119309428072601) (lf 3490145) (lf 119309428072601) (lf 119309428072601)) (lf 33538661834773) (lf 58829979607107) (lf 16980484269)) (node (node (lf 35736342732825) (lf 12483338298) (lf 35736342732825) (lf 35736342732825)) (lf 1531963) (lf 565269) (lf 141303956054201))) (node (node (node (lf 1368199) (lf 3244303) (lf 1368199) (lf 1368199)) (node (lf 89464347826477860678582280) (lf 98966247473176) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 140200686117039) (lf 140202699612367)) (node (node (lf 3557007381) (lf 3277119) (lf 3557007381) (lf 3557007381)) (node (lf 4228259887) (lf 128655746220096) (lf 4228259887) (lf 4228259887)) (lf 56629748359235) (lf 1908841)) (node (node (lf 120407060603027) (lf 3391851) (lf 120407060603027) (lf 120407060603027)) (lf 11437233557518980268054) (lf 5436448843) (lf 16040911055)) (node (node (lf 8264866511433774596240) (lf 2031749) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 105015911211163) (lf 122060220711062) (lf 1720445434923434078))) (node (node (node (lf 1417361) (lf 3162395) (lf 1417361) (lf 1417361)) (node (lf 8560118009301034107016) (lf 105564391079976) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 35738356260913) (lf 123710025179297)) (node (node (lf 47832446984211) (lf 3408201) (lf 47832446984211) (lf 47832446984211)) (node (lf 16040452263) (lf 16644751446) (lf 16040452263) (lf 16040452263)) (lf 118211393151171) (lf 1117020816129196200)) (node (node (lf 10805813403) (lf 3219847) (lf 10805813403) (lf 10805813403)) (lf 35737953558569) (lf 5436465223) (lf 17248936169)) (node (node (lf 3557072931) (lf 12885426183) (lf 3557072931) (lf 3557072931)) (lf 68723839311925) (lf 1794139) (lf 70927023611969))) (node (node (node (lf 1302663) (lf 3408169) (lf 1302663) (lf 1302663)) (node (lf 129205167055019) (lf 123157382692916) (lf 129205167055019) (lf 129205167055019)) (lf 106115557171377) (lf 6913024067)) (node (node (lf 7895918115861830975622) (lf 3473749) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953460905) (lf 138553901154406) (lf 12953460905) (lf 12953460905)) (lf 114912455614601) (lf 1071986469458493610)) (node (node (lf 6375858207) (lf 1105925) (lf 6375858207) (lf 6375858207)) (lf 136901614297257) (lf 14966972615) (lf 1071986469257216176)) (node (node (lf 56627600613411) (lf 16912449543) (lf 56627600613411) (lf 56627600613411)) (lf 139101174472885) (lf 794653) (lf 141304224555201))))))
set_option maxRecDepth 524288 in
private def p2456419 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1aca411c1fb067520862128058875326f441183a910420d5c3d1878b138200044c685d10bfa26c24d0cba712c1208e4de83a9000226343c6899517a62f8c4d080cf004a008c3c58bcd1382240441188a106522e04181899d12fa26625f1cbd317ca0094011878b17c52f963d18be50ba226c25e9c38113320c0c012802317a52fee39b8b6887530ea44de4bf597ae1efa5f3c61316512f8e4e083df117e2ea41964bdb93221a625dfc96f12452ca620d87c2930b2e2c2d2492992b62422482c96f120920865e688ff104224a445f491796f6248a45fc6bf0d960e944da4001800226f2217c077085e21044a388be8ac7131435145618ac2158a459c383177d21161c18bda903b245c40dc07710362112000c0cf0002261406c899916520d5c60c89a112fa267440e882711661e344ca878b060a0d3c4e0840f17a30f5c1d8492f925e25bc46e4b29930a036406789990f1a26545e889a106f625f44ce830517c5261e451832c930b26a40678b2917ce0d5c4c3898513312ca64d48b2917cf170c5f289b0965326a4067802500462f444d0878d165226544cc830317a52f46012802317a12e7e3cb834e973b1cbc3df43a997f617f41d44b8782920f1a441c82511052ca61bd898693232e9c491498586ba2e1a000c00113790e960138025173d04d638e8784820b1c745944001820a04d406c8999019e00042078bf3132a0e945f389a090c32c5444e43a5881e04b41b3886107920e945fa4001819e05d4082813501b226640008357183226844be899d103a209c4a6878d132a0da4182899106a2086c4da86750f11226e33a86a2903f19d4353481d91f22f321d4c7f91381000609680230042043c42a881d11361e344ca88610792000440f89c480030084011810f0f1a26544308855103a226c012800113420dec4be899d07520ca24bec431069d25b610d86b4903f207c4ce83a91725207e22383c280030084011810f10a6209c4b68857103e231c00087dd17390006000846c80b3184c3e1400180b22614000897d0f861f04310861b05822ff23a8c7510f992e5e26e86b291f72e9c48c4861804a008c010810f065a20466098854826b26f402c8175000225f447d833301ce21344088861026e04d44d48105019e2e5c1ab89870b8617c44d84987930e25fc2dc85bb06a20d3c0c9857f18370b740454c1986ce2e1a5cbc0230042043c42a881d11362e5c5c34c179826231247dc8fb1331305632d85638ac61efa45dc8bb07d1304e4b2889a982317042dc4c0f8c4e16e25c9c02500462e4a5c2cba70f8123ee08288fb06ba2e12606c8df124b2594492487d965621f242dc92110b52e465c8897698171c943554c09914a25bc461485f92ba217a47dc023004223ec0874c0783261162602c5c30b71300e3e1856f0f8123ee42a881d11f62f32600c6310fa12ff603b8137107a2f564af8860820b05d40828bfd17aa26c45f289bc97ab01644c280010c9e06a4433880d10be04d45ea89bc97ff16942b687be97d718a45f54bfd820a009401189bd17a31e2c4e0878d132a2f441ef832c97f720044d84bf98b2a1e025fbc63516bd2fd61e1899c97e70dd41a74bf1913e08f4440c82111012fbe3c4889912de25325f6c63917d714d42f74be987e20f0a5f3c37b069d2f963c585fd13812f8e01280230f1a2f4c4ca4be187222f625efc73d0f9d2f761bb834e97b70bfc2434bd985fe123a4b1c96512c52f5e5d3889897ab0094011878d132a0c145e9c32917a32284411890117992f3e10d8350979b009c01185a097972cac44c4bc9903a24c25e3c60b0b712f161b7834e9787166c3384bc18c7a16fa5dfc2ff09212ef61bf8350914720944514bbb87222e8a5dcc73d0f992ede200806c976b16845d9c82312012ec62d08929129623fa5d7c901175b24844504bab92ca23ea5d4cb4b113d2e9e4b7896c974b0bfc12b4ba385fe09725d0c4c30d452e7e33a869690f3256443c4b9d8f1627025cdc3af1733209c4594b97860a2e56012802306512e4e1948b86972313d4472c82311c92e3e26685a50ade1a8a5c6c7c7171724244ad897291b3256446c4b898cfa1e2230cc619099a16925c3c78d13292e164ca878d13792e0e4328889928e22225c0c30507ae0c925bfc30306b6081419486a716fb22645bdc96f125d2de6256869696ef19d434a4b75857609b25b5c58116d52dce39a870296e319dc38386ec96df19dc3838b670dda2db64b0893d92de24f25b5c2e101152da63f687cc96cf0f7c3ee87ac96cb19dc3794b638aa60aa40364b618fce1f425afc7e716bb1d0c3e64b5b81c2037c5aa4b5986761a945abc8ab126b252c49a4b55840e082458ccb1900112d4e3f387cc96a31f9c3e74b4f829217aa5a6c4a90d252d2e41089289693036419e4b47840a0cea5a2c4c515951f2e3e583c29687207444d832696831f9c39b87ce965b00240f38b2c967f11241e34b3d8dfa1c0c15a855300d92cee16e81d89673076c0ec4b37907a2cd602e88111061202e4058008966714dc3804b31817e2cbe0048b2d80ba202c4ae882e965725bc4524b298e3e01b2593c827098a24bc3514b258c7e179a591c3eb07852c8621287c0963f0f7c3d64b1d89ba16da58dc4ad15952c6603b880f12be20f258bc83d00ed2c5640f8966962712ec3534b1181e616ea587c04b04b5) (ReplayFast.packedGroup 6 0x39a071c03501c5083601b820c841700dc105420f806e083a267c039099d134601c84d0808f0084023458b8126162a2c4c0930b11012601080488183008c0604d01854a3512275c09b1a0113a602084ea89cf010427344b5808213a2028c02f096900ee01d80508b3b026c2ce40c980560322065c02b01950c0604c8300837b025c0de404d80760132027c03b009d2dd61468b74837f025c0df4b6b80822daa07ec03d01f903fe01e80fe845700fc1154225807e0892080c03d0201033601580cc83f300b40fc41c1812e0702114c03f045108b601f822c844f00fc11344b7805e12da259c02f096512e601784b883ef00b40fb41f3805a07ca0fac02d03e907c601681f09a57025c6954d478056351a675c55119d531560178c549aff170c2db4d7d83460d9c2344d7b80d610326bcc04b025135de29a85e6971319bc33481bb0bb5253e4b2894f171135d60da84909ae7160c2ba87829ae31df42bb87849adf012c2894d6d86ba2d224a1c94b1285356e21587c0927f012c095489d864a20f64ad889c9063259449f470f82be122a386c6030e5601dc41e895f1062356c387870d00b935ae0c683c29ad316643374d678e321c6c0364d6584f20f0241dc83b00ed358e15482849ac318ac3e84d5f8c161f42654c4c51951357630585870cb5356e3d683e707ca180402e4d59859a0b2c19d4d57885a185c3e14d5581720f9c193483780ba245441b4d538c3616926a8c6670f09155e3be85570f05353e0c3848e86730ce40844d4d83721232407c80f0011352e13f83c09213256c48485a69a931b742e987a29a8f02ac0b080ca9a8b07540fb4d43809604826a0c1d7078134fe3918d3d89761aca69dc04b0ba604a269cc04b0a2934de35c81fb067d34d610386810d4934ce36e85c70f4534c639287be9a5f0a041e04d2d89aa16ea695c18102be06fa694c1970cb5349e0af83c29a4b201c691c59b0f0534862c9850e9a3f25cc3df4d1d83f6033c1a94d1b878e0f040b18b3c9a33086c1a64d17861610941d84d1596421f04689c41515191156110835488a7115404284529a2310b4687c6230f8534363c38d0b99a21f02684c44516d5341e16d8284881301a403584089a0b10ec077834e9a072ab41e88abe9a03155c2ce4cff86be0c2c208833a99fb253c3c44b598cfa2d62606cc0d09e9306e01f8c1a99f71d1422487ce99f30bd43a2878299ef113c3e84cf5860a0c0c5454cf3895a33c63c486931696254a676c1e519da2efa677c9fd0115325e33a867715f531d663a8c9719292f2626286c10f122f24351483b92ba20ea676cba9064933ae24e853a99d31a8c48b869299cf1e2464b85a499cb01dc0718841128e2142671c30506493386223835499bf2d5c19d4cdd8e6a1aca47ec95b11f9336e3a387cc924f256c4934cd989e23034349485792b6215a668ccd112e9335e2348c090679329633a86c3194923864ad88e099ab19f43928ca099a7259c454833c915f23344574cd1926a1a8a667c01909c603f42df4ccd8e461bf2665c38f090d33263f38bb8998f1314662c5a50d46330e49a890a9983327c3df4cbf842a1ad265ec40f06992eb64008a32920324045d68326997710543e04cb98e6a018265bc0d906c2325420d8c99067932d659588f8996719dc34a4b5b867a2d6c19d483f907e01da658c0d9098a16a2657c7230f01247e490891e96db2db43774cad86f6123a655c1d7050931ee33a8c7a995319f43514ca786060c925dfc1e516ed22965df88a4994b079434b4ca3817a0ca2650c2050d492f265e4894e9153256c4544c9f92e624ce4ad8932993b07941928ba916f1326e07983790251326648689211159325e4838965129d325606c85a699270c9c482889897cf1f7c5f3419b8336196a417c05d0a4223a44174c9184421af2647c2210d71232e29d85ee904b20944654c8d8a7617b2645c7250d45322630987be962b2c544934c87898a1a9a642c7250d49320e1b78490895712ac3494c8181b231fe208833c98fb1c1c3d64c7b840a1a9a63cc6770e1212bc3494c77914a25bc4294c7586161e22639c7230d65203e4af880e966f2cdc03b4c7181b216a2497c92f09e131be181833c8a871bcc37785430a4131b605c832698d702f42d04c69879611a2030c06118cf1e2c5194c65905e0172631c60b0cdd3186256869280c301843ca8a3298bf0c244054061813228cc3cc8060901b2ec4349480b901a202a62ec4c50b49316e1b7833098b302f41934c5797521a52474c95d11d1315624e8551096d314e33a867715fa1cd45814c5186520cac1ab83c90921313e1bb8c4d843609725dbc403176d312e3a0821f0d6931261bb834c979b13945e64c4789c6311435985bf0e821cfc07d808a988b006c27186b30d721d041124c4398862b2c2e18ac69887171c2e68ad898831d043c1406180be018404d87210f0930fe3638ad4987b0da4022810e987730e456686c714d130e636086c314c130de3078aea986b16e427e85be9867060c0c7848c986315f42b88782929b2584413c827129a1e223eac43f0e8a1f52617c43d0fa130b61c78c2b837604a2614c5cf0ce1309e26d86b2984b166c3394c2389ba16ea610c2ff0911307e2cd8512983b1e1416a877a983307b45f2c21104b52f8e109835091c7252c4714bd38c5e13642de4bcd8e7e)) (q (ReplayFast.packedGroup 6 0xec427184e5025a1c5c38e88ca9c5f0c1420a83cb1c3a177c3c58a6d1c321f043918e290c26185430b860b1c5e338c44c8c13173223141d883af08d2119c0968151058e023c17282e9137a27ec5298adf1c561e0441d8a9b18ca17bc079853d0ae230d42ce4e2f8f1638b60f28a6c9c570c144fd8a311c5622645958b99067a36dc05283b09c570c1470b8327016e27ec5188db71c56229a6dbc33d1ab236dc0724e2b916a0ec45fe83ae9c53177c70c87c3082a2b0270ccac112e620f46f38e17060a2e544bc882512e222d420a83cb1c32119c1d883af19c60c9c17381c7016e04dc4fd886310ca204c444868304dd389e05b85a0970704dc5c1826e9c4b0e4c1bd8a409c4707ec6424e2182ea0cf270fc5c70a291a0e34188949c3b02f46be8c17982e0c9a70dc2770df938661e5819d08d1385e18283d51c2b02fc1934bd592f220944b888b512e620f4182841507960ec41d7832708ce028409b82bb17a9384e0c3848c9c230054008803e9c1f011427c4e0d8e2e1eca705c1e50d352ff61638bfc9c1315ec6754e07950e1e2c5424e05917225e2701c78b161536a60f28da89c0317fc2fd8b349bcf0c146f34dff8be22bb26fecbcb139937ee3c58aea9bf3294c6fbc0f306f20d3a6fac6c716f137ce07981249be302f451e4def8e2a01744a24ded81e616e26f5c20303fe2c626f4c0f3069d379e1e98de583c20c926f1c8e918c937865c587be9bbf20944bc4ddd884a0cf26edc67d0e4a23346ecc9710f7d16062c084e69baf15cc2ce4dd58852109c59b4dd3861636ca150c1e3079a0ba413382a09ba3033c1a74dcf82662cba6e6c3d31065372e4a487329b93024c047865a9b8f1b2c3594dc59562370e3c58aae944b289400a8011002623aa6d5cdab1b832bd46dfc5f115d536c644c89cc9b5736c46d54dbd915e0cea6d8c5f11b6136ee18288cc9b73204c43142a18e160a826dbc84f107d36d65028db3919a25c26d8c78b15ed06960d2881910d536be01c856509a2002446d4dad8f162b826d5c78b15d936a61828c13119a0ca467186790cf602fc05b83d3101617ec6324da78cea23326d2ca7d0c1a29ea5ebc415139a2f5c3e14bd597aa2c5a4e6c3cb1399368e6d18da515ca186c56c4da58c1e184c56b4da395f22b8c3068aee9b430c2c19d4d9f95ea17cc5754d9d8aea15fc2894d9b88220f442334d998502346a281c5030a0e1dfa6cbc707153136560c6814c9b27061c0df4d9185b60b7c0ec4d8f843e1af26c6c2811ace1bf26c5cd670df526be044857b0e0626bc1414d898d9a1aca689c041007a16ea642c67d190931ee6898c7a9b0f10542128a8c9a271f0c5028d129a0334046c2c707160d360e0c6814a9a032fa45834cfd992e33b6383869298f72a845948a8a97d319dc3494a05884a1f0a500ca71160231ec54f49fd810a192a4fcc08300fe192a4fac19101fd02560c881008077025401d49f193e2296c1b08a3c93e30dac1af8a4080bf005c16b828300be00424f6c9d114e527a652580d91525279607c834e93c30a8c37e49dd91d617cc4ab49d980d2052a4eac041007e1af20f8c1d503e127460f28b80939b0c141b281e506492726208835f08cd26be37d82a90e0507c615281f093173024233498383c62dda4bfc6c319d925be3ed8c88803b26ac00e495d934625724adc99b12b525664e1895892af26cc4ab4955937e25524a9c9c712a525464dd89509297269c4a54947932e251a490c98f124124564db89149223264c488490d933e2432475c9af11d525962188be88117262c04548d593122352018c9810061230600f88c092bf00b4680403b805200ea026c0290099013e014804e808f02340234049811a0122023c033008d012601980488117260c0454015802a022a009c01301150046008808a803b27a400e495d93c200724adc9d900392566500801c92af27c400e495593fa00724a9ca05003925464fc801c9297279400e494793aa0072490c9cd003924564fa801c9223274400e490d93ba0072475c9ed003923564e4801c8103020400e407f80fe0072020c041003900fe01f801c806300c400e48c192fe0072041c083003900f601e801c80bb230402e40099182002203bc91500ed205e48a8816906b251c41a4819928e206240ac9471029204e4ac881290e72564439484f92b2213a424c959109120b64ac882c862b257c18a48d392be23aa443c95f110d21c64af88709073257441c488592ba221244ac95b112921b64ad886c919b259467e449992ca126245ac965116921064b7884083a323340e848b9919a22e242ec8cd10b9210e490884291a3248448848cf92422432150c94b05411e264ab8788912f25543c4489592a21e22446c9530f111266468849890db234c24c484391aa1262420c8cf09310c5644b83149073225418a42a1911a0a820e8c86d03a101de4218076906b210403b405d90720172419c83300b9206641a805c801320640044817902e002240ac8150011204e40980089b0319dc6794c9d8d8e3272674c67519d1311e00a8c46988b00546224b55806e2d52667c015199d302e33e8c0a9a930e546a44d098082342269dc3951a7534161bc8d04977f1b0c5df4d458fea1f52072c03501c90bb604882ec85d7024417541a5811e06920d4c08f0351069e04781a683d300940f440e7806a) (q (ReplayFast.packedGroup 6 0xebc30286070dca073c1498837111609ba02dc9ef1362289c1eb87c1180620d403b883b10ca222c02d87ad0c0a181c3898c6480b70c144b38961107a22545cc83b1075e073c374826f00b6078409b8e49816e0caa426c97312e220f445a8e171bce0ec4302884d10be31925cdcb9b1131391e05f832a9c8b172c6f6484d860a385c19380b7026d1a1e191840f0852109421384151b5617f45148a67152a2aec3438369149a38d44264e43926a2232426cad9152a289c4d889ef060a0f5c0f286050c0e390c4b3883d12522254195867b0cf202dc407884d162e038c31085a69c87293455d837b145226cc51389b113de1eb463e871315e6319441d855d069e0d3468280eb0c96179c29b803d043a004a720c5d30da21e8a71cc67519391a1e55d830507ae38e452680bd064e226445088a3176625ac3d688270d0e168271cca671452289c4d889ef07ae274444c88a3120a2e9c4b587ad0c0a181c3898c65107638d456c8bff8c422ffa71bc56d0b4926163108985173938ce36b87a29c531c4c3888b2e9c0f20f44e84dab8bfa2bd2191c3231c0d36a6189880a9a5319dc54140bb8176043a4e1c4ad09e924663668b968ca319ec33c880e87a7184c2d3432386460f4c57b415186ca0f2c20a8305113222846098b99174e2ecc46283b1075e1f043e1846908ce05e4163856f02a20ba441d886718ca069c05e85490b410f4e3c58af486470c146d5865114de2c341918a5506d20f4c56184151bf10f4e0f280bd060a0da458483d3064e228442d8899174e227c440891900b21f0c570860b0caa30f40848ad3019e171c2dc491986d228dc4e1839f081e109454e837b069a0d3c0fd80cf0212065c245848f05ca0ab4168823908161b0c0b18aff0bda17ac11081910af6384232cc8a110b6227c47180bd008a12b461e865909f10f4e0f283d3079202f41b489c1146a27fc1828329113e22644508881174e247c48c80590f861f0457086170c2a1c8c714873105820b2c57f82370d9601145cb8ad29233270451a89ff081e10a42128427153a38a41bd86150ac234a424548d783ae0a0a191ca6f146e27044ff83050bbe36a41ab835b06ca2a745848ac3064638d46828ae103ca184c46b805912e625c441e8929112a22d419585a70cf619e41d880bf016e204c0ba8863026d235e51b89c1138628d44ff8305081e10a4213834d069e033c2d3890718262334195867b0cea19e405b880f15fe38cc58b432394de36a4584835b153a0d945618357146e27044e18a3513fe0c141e483d3064638d46828ae10c26246402c897311fa24a444a85a10b4a169c33a86791c0212b40678aff11ae13441a88e3384463056110855d1c212466309840f0852109c245834f032e033c2d388cf120a25dc48c8c151c5136a65378305161236a45618415139a380e44c8c13174e01643e18ae10c16172c2dc8bc701e62a726d4ca6f16120e4c51b89c1146a27fc1828e031c662b842e58e35153a36a45e3c8a712e20cf43e180cf178d38ce71980589c6b0e4c2e58e350f45380e4e08a3513fe103c2128e03153a2b841a78613019e36a448385a69c6b341407985b90b760d3c1a886390d5e10e400982269c07103c2128de9153919466d586511c0537e61e58e1c9b9b2b142088a9e9197209c49186948ca31e2c3288a6c913703cc611465191960d5c3c5835b06ca0da45608e391536294c0f286510f8625cc51989bf1b9a2b7c0798de9113610e421d872306a2390471f82210b7e18e47084dcd8f8625c445a89731252294c51889fb146626fc4de8a9b060a0e7c2d388950b4a033c33b867b0cea19e45818afd1c6a37e40ba80dd0762204c2ff85fb1b9938d615c8d0506a208847088749135e35da6fcc973112a19e433a88fd146227ec5198a9b1c6e38d421c843b0aba33ba44dc93311fa249c0798de9113600ec56884ad0d8e1a6c38285a10f6602c423981209137172461185bb15fa12ec361889a984717246114651946626fc30586131bf22b7c21c843b01e616fc2dc84bb16d61724568865112e61f041a88e3f1c832bf411387250026075c58185350e0538fe11084e51c21194636384ad11c219442784e3994a628cc4df8a9b060a0e7c2078df91c6e1efc3918d05069e0d3406780f301d62b7c2d38907119a19dc33a8b0315fa0884111803d1c2214dc4d785e69c6f25cc4948a9b14a637e46f48adf1ba2169a71ac81b107e236c42780e3016e1344706c4ad0b4137e63098de915bd232e3c588cb14da38e42078429084a109c51989bf03ca38d46fc87bf0e4638343958b030e2e1bec2978bb70f6538360f28e351bf21efc71b8899146227ec03b8949060a209c33b86750e6537e654d8a3113f628cc4df89bd060a182c30a861315be37e444c8b991c520f4c2f585e7025a0ed41338b030a5e2edc7064df9860a0ca405e8df89c73079471a87c30f82182c30a86171c7138f609685ea9c770b0416582389c7328c44fd89bd060a17fc2fd85eb025a38dc44c8b9907620edc1e982c7166d38de51889fb137a379c6718e0107922c5c3d9872d0e2e2c0a71aca3113f626f4719cda912e138c63d985eb1c5f0f2409683b09c53380458b48cb8f162b043c58a6d1c52184c30a86170c16177c70c8305082a0f2c3e08e1d1c5e1c144e6897f14a62b7c7158a9b11322bf40798b990b7e) (ReplayFast.packedGroup 6 0x1c8276dc5a919861a9a231c20501b21314362804518e2242c487888110ba22bc11f810d08c60d0276cc6d70a293b5e26584cd1631101e202840700d93b56767833c996b0cfc65a85a09da702f4480c9010b413b4624d84e89d9f23344534ecd867a2d0e5a188a69d970f0c15383c69d930b0c0e4826c9d8f0f7c1b281e51d85334e20d830319a62d9a762c33d1d56106441d4ec3924e20f4760c6951d7f1e1c1924ebd830e06f275dca29002600444ab4eb98cf60c1c44a40b387be0d9c19680b3165b077c5964cbd83f632f275bc3e50e261eb275ac67b060e2332759c039166a3ab2758c7f718013abe0c480fc9d5b15ac0bf8b169d570cf4164833e9d5312f42d44ea784360dfc12d40b381660c2419340b987be0d9c41e8927065a0c9405c80b30f0e0c1c34a86970e221c4c2538b2e9d4b004c00a803c9d0b06ec0954bf58e6a1ad2408c8110f4a1e42408c415084a0c1402d8bf50f162a74561881107923a142e885cd14aa2b4c750c0bd1cd63a764508bb31c193a16400837b0f461b2c36b8aff15a6079425686751d123942408c78b1002109454e841515860dec20783051d42122c0cb80bd102217345698c3d10aa2eac7064811817a0da41bd87a30dae2b4c0f28c3d10220ca260acba91ca12fd602d8bf51d0a2c241e48415084e1094214840f060a1fec4de89bf146627ec5188a9b15822edc2cc871d03ca3a7452985cf0b8a06ec1bc8d0515a22b7c5c4848f069e0d34256860b05ee033c2d38907124a304c4668e510ca2305457e4e9d9cd602f444c88a11766209c2d0867518a612b457e877b0d9a2b42742cb09082a109420783050ff62a6c5608e8514a60da405e81e5065222643fd87b30e2e2c0c33b882697eb1054207830500b626fc5198b0915821fec74e83c9176e166438e86690ce6182c24181bb0f02294c3918bf51cd53a764df8e9c9d4716643394e9d8ff63a0c3d9810503723a72750ca9d158629544038e849d3f0bf43c04e9d891a1dcc33941c7838e0a3c1374b85970a2582328c651162d3a6649485a8972b02f40854687916e25cc74c43a9804600841d48b950d0e263274dc62115bd3a661d786e30f8139ee05b8e7a9d2f181c3028dd49d2b22e44b54df386f237ca749c5a11d232ecc44b4e8f86ce316240ec0bd1c19189640e86249d1b19dc64e4e8b893e15e42734baf975e1682744cb4b11193a1e019803703ca08f2742c1bb06f2122a741c097013619ca740c039006a16a2723c30507aa391a73fc365158139f62e08b1c80b711f472d805a9cf30b04165823e8ff30f643d6405b88fa016c54387f91cf139ee07185a69cf311f45424e77840a368273ac68103fe1a92739c49d0aa212ca23ec15103c2054402d8b0d0ff211f2701c82d10652f562d286e59c0613c223ecb0b02a3016c23e8bd514ce200c55d89b1144e27bc0a889cc839f073c3724e49907a0c9a328c1e51c921942738c963114d2f562fe8bd49cd70da462c486190c20c9a668c72f098633445ce4e6592c62f1a701c90511b92ff61b38e6a97ab2f5402d847d0ff229ba5eac47d060a016c3fc89ff146a200c561841507960d947358a5517ae183c30b86150c262b847018e650b96385c54e8bd516422f1c45a8bfc9bcf171c58e4c6d86d231b46f38b349cd310543e14e658c16184c7228ae09c3315e429d4dbf9cd2179a23ecdab15ea016c5368b091cca36fc23e805b14da2c242ef87fd1c3139be33b8b029cdb011427a4e69831a17b22a3c5470cb5398e11186bc9cc308741a64c37916a231223ec47d15e92ff6182832707620ebc05b817917f911f602d847d186e39a223ec05b1cd229b4731847c9c57153459a447d8bbe11f430986150c2e38aa23ec6550c26182c1828a5315be03cc2f585b9025a351c2e4803b1cc211f456083cb07622e64461836508d111f60798379024211f46f44e61881e10546f48379158138ae5848a9b084a0d6c5908e2b07963982636c30507aa31b2731c3691cc62c247308e6b860a37e2734c7c31cc710547314e6784c21bf2732c3651cc1398e5848e618ffa2b0272fc3d90f5a0a4c1d743238852109c58b405b80b6396c1914e5d8e26260a6eec30b1bb9396e2fe8a7e9cb3153c2ce4a119422004400a8013128d395e58b8711166939562fe8e5680b7016c1918e551caf17dc5724e558bfa0c8a729c9a10f8502960ba80a5026d394633a86c30d2d393e41e88b69c9b004c4884e4b80262552703cb150f59069659a81a5162d21363928afc834b18542b08601034a196a372c6e504dd1ba607981268d0f228442d810a84c702942d3405b8646016c0f0c5fd15f1016e182832307ae1a1c2fe89b1144e28a45338af500b601d4131835b06ca0da454a8abb149a38d456c862303c21f0a131c2630f86381c4b94263860a0f5c0bc86e90761016e57a8a671452289c4d885df060a0f5c02d82b9109a0d6c1b28369152a2aec5268e4b0f8225cc4b8889512c622d43d683b1075e181430387050dca0984131881915e62ccc43286fd026e1c0404e857d12ae34140094e4b857228a44d9830507ae1c8c39882c715e20ebc36586b30d6a22e4110896b0f5a34143828e110ae61dea426ca2713620c141eb8e4b109a1f02725c30507ae0b1c1d786e99c0e22da02dca67144e26c42ef830507ae016c0f0c97312e222544b188b50f5a)))) (q (q (ReplayFast.packedGroup 6 0x3c6c4ac83df1dea263c100801d0b8a266c181835913122604015802908361f74772833d019e048c0cb8469118e230c41e8ba7064e1f046018f35013e36da772c7dd07be26244c0801f114e22a44b18c13118e25cc5b383251ea211a43e187c118060a742a68157058205cc59b4dbd8f1208146de4d9585ae1bf259fc5c50b71083643c820c929309fc381473385c21162100cf4b0f160802328c27f167d08067a58201138e1fbc18b833900ca018c007800d0016256420686510672268c4cd8063001e0034005840f082224343e883c30c563652328c33913460f7c7a58201138e003c006800b1dea263c2d185d11e760e54488899b06060d6477281e5064a22645958827067619d478581fb0d6a26da100c201001e00340058ef5131e3d2c2d185d11e760e54488899b06060ce44d18359062e0194031841b1e36256420687dd0462300c68886510e660cea328c98913020f7c00f88a7182619444664733801e00340058ef5131e168c79d83951222266c10281fd1312260419c89a30fba106c1188c031a2201dc4a48b170f820f7c1818359005600a400f833d1e7e037c091880f032e11a446386830e6508c61ef841b06060d644b98979107a22a44128325067608c47a84201801e00340058ef5131e3d2c2d185d11e760e54488899b06060ce44d18359082e0b9c100833b1152231c7a789c71e5a3d461ef87dd08cd3d3e4cd83391346105c1ac8303001e00340058ef5131e3d2c2d185d11e760e544888201067622a446382e7005600a43f78f4f0246040404a818f0fa13d3e007800d0016065c2328f4d87be3cb27a5c00f001a002c4aa4f4986060d6420c80e1067938561ee8e149e8f18d43f987cc8983188426085a498d30d642088c689e8b0b6c045874d05093d0e44782ea9e7f266c2d183030672268c1ac800f001a002c067810103120cf40c784110786243279dc02b0052002c093812b0306040277ac00f001a002c77a89549e631f0c60186249d5b203c7564ef5801e00340058ef51e2726cc77fc78b0bfa256277ac99b1dea26ac06c83030672268c1ac800f001a002c3c5895907be02f47938c93064e182c44c88a11656216c19e81090836065c4e387ef0cd93bd6081800f001a002c2e1878b12b217dc77a88ea917b22f44a54339801e003400589bf06723cb232cc0bd0cb122f636b88bc98ef042c63b833e86730034005800f137e1e344a3899b06060ce449688a31e8624441ad81e5065202f44c78e299d0a3c5a19cc00d0016003c4df878d128e266c19c898f07262ebc4d38e291e82264a742c5d11d0938a625683031312260400f835b03ca1b1c5bc83e71c1619ec33c80bf016e38a25d7c3930ba621ae4018e328673266c006800b001e3c4c4df878d128e0c0c4ee89c708ba0d7405e8f3f136e3d1c48883e712961b4443583390e0a1c1c4a887351e761bf2435c02f00521f6c4d985cd1dfd0f9e0f28bae86730c0c1ae80bd03ca0ca444c8b2b1e6220f44b388a110b62e9c4c48981003e3d1475b886104020f9c2fe860510322cd44358b1703520ce46014f4787221b4c7774f45801e0034005889916560cfc06780d90bfa17dc00e89b311d6170c607486190c21eb279fcf3f13263d0e1c88f418db23bba79fc675017a0d7418181e517de0ca279ec74105ae1ad279dc27f0e6a3ce611286b49e6f1cac41d4f35885a0cf40be87c29e670f0416b82849e6310b406a833c917b00bc014859b0b8214521f4c3e9103222f2610c7fd18413c4e007800d00163c4c4aa4f2f8c3622b44678c949e27002c006800f1e263cb63c589589e5719d46734e8587263a12793c00f001a002c2e885cd1242269c791c4ad1da53c4e4cf89dd13363c5c7918f13132d3c8e007800d0016255479183d7138e1094185800f001a002c79385c30ba226ac4908f2981b202f47664f27900a3c8c4e3842506163c9c007800d00160e44488839312423c8c185879b13a22264595833d0676033c06c81fb040a00744db85b9179a1ad4319874101153c9e1eb8f259dca1e8a742c02b00523a12791c02b00520d5c1ae898f137e3c862e88e849e2f17f44d94f13801e0034005878d12a92776007800d00163c5c78d89591e2610fc220808b0c7e18d44ee4f139e263c7e3fa87ce8ad315a424ac4950a413c7617b848c9e37003c006800b1e331e2c4aa4f179e261fd43e64f15828e17bc37c83c69e273bac007800d00162554220800f001a002c3f887d10c6e19043c589dd12b13c461f883c09e1f0fac1e04f0d82ba055c2344f0b801e003400586770cea25443a389b69e13085c21c83529e0f09fc37e4f0588360cea781c73512313c0639f86b49ddf00a40168eee9dff166c28a4efd8c6e022a66bc02b005204ac0938197019e335a77dc7cf1dd71d147754caf8d661ae43a08224847f19d41028da1114e22ac492888111c624d4349823f09f21a9438282e50b0e32ba77cc6790cf6202a32cc1e50cb20ca25d7c4ad175e0ca277bc00f001a002c36586d9122a329448846e9805600a43744ef58c4e17ac7578c0e9de71c4c778c6790cf62cba777c2ff04bd3bb644b88cf18e1324e05e8c9319293bae3a1808a9dd310dc773c7f10fa13b96007800d00161b2c36c86d7122a244471c89a69dc712bc2548b2e9dc300ac01481af1dbf03bc0904cb383ce32ca76ec06900ce) (q (ReplayFast.packedGroup 6 0xbc014800f001a002c3c5879d12b20f7c196889f16962de44a588bd8b363b6214fc00f001a002c0158065005a3d6c475829f1366189c7aa8981001e002c00689211222268c4a3839d0b8616e405e80cf003e2154085804511790a7e032800f001a002c4888f5b134600ac016802f005226244a389bf070224840d180bd003e215448d8eef187a252c2e385b91aba3b6200fc1e5124a304c5df8e51065a0ca414f83dd003d3d864e68f5f860a2fba7aec30512fd23ae005800f001a23ac4df8f2d8bee3cb24c4c00b001e0034015806513030dd44aa401f9312007c2a584a9130231927adc02b00ca003c006800b1e330dec4aa4f1781f60d52772c621173936566ca822680573c64772802b137e21ac2e68f169e33003c006800b1e322562772c00f001a002c77289549e9f052c2f54f27887a3ac26cac2df1b293bde2458777090d3b96793802b1dee3b944d94ef7801a002c007878d128e269c7428921095a02f45d8800f001600343c68947095a3bda1f3c1e507ce1e1c5bc4f27934e00ac016800f001a002c4df878d128e3d0448886c7095a3b944d98e85124202f42d08bab10fe237c47f8b4b1e4d3cfe39287c09e4f0794007800d0016382c34b8e510e0a19dc4db89510e6a337435a84bb03f613c411c858705ca1dfa253c4a70cf21a5a4c0c981003e0c24183880a9e4b186c2d34efb8b2a1dea777c065001e003400580cf01e63d3c4904eeb83460422015c00f001600340158954905320a402340b38b9e1432015c00f001a002c7968ee51366200477289b3001e0034005802b12961734719402b805a268c77289b31dd6271c006800b001e1e344a383df1312260400f84ad005617442e18921135602f42d088f911fe240c47e890511c6228c4b384c1065a2d9c75b868d0c0a181c02e80b311ee12f423ec58b09e100ae256800d0016003c3c68947005600a43d18ef70d96248c4958915120a2ecc2d080bd131e11f40938f5b1e7d3bae006800b001e1e344a383df0fde2fac4cf83051dcf3c9c7924beb80ca111c3e7834d0fa20b7c77549bb80ca103c2238bfd133d1ba620f8b368117186c3e140638c1a169a016c08b12ce25844948ba7137e1ba44dd802d1d0a018a4ddcee71ec22fac4e3406386ae1e34032802d087a018a23ec47d00c91ba6006800b001e0d5c4df878d128e24841b4836713263d044ae447d8b961ba2031c0650862267c4d9800d0016003c4a389bb08f900b6006800b001e0d5c3c6894700ca018c015802913460d944c98eef00593b9e006800b001e0d5c3c6894700ca0d3c06780f313560f4c4d98e8513460d944c98f5d122a1b647af402d805200b4770c6d904b538a62628eda97d73b9c4c9408b801a002c0078357137e1e344a3806517d6271c714895d087a1fc41a78ee112420da44c9808b03221f42770c357001a003c0058e2912ba0194770843d0fe23bea045c06506ae0034007800b1c52257421e834d0fe2085c3e887cf0b06022a714c00d0016003c1ab878d128e0d941b38993131e1b643f687a30f16174478b895897d70034005800f06ae26fc3c6894700ca018c0158029005a38a45f589a306ca0d9c4c9898f0db2096c777c34b0242049c0c285d103812fae714800d0016003c4df878d128e01940318431087210ec4cf814b01161e2c4ac83d718fa17f42fb895113662fac4754e29801a002c00789bf0f1a251c777891106ca0da44ae898f1c523cb2777c065137e0d5c1a6834f0db2085c006800b001e0d5c3c6894700ca3bbc4d18367131e1e2c077895901162d9c38287070bee25444758f638a6a1ce437d4f5f805e00a4007800d00160f4c2d489b3097613144a585cd0a213b9e1ab8065069e033c77389ab0fda3d7a773c06506ae0d3410b834f001a002c007878d128e03cc07d892101160d9c3218ee712b93d861ab8065069e033c006800b001e1e344a3836506d225744c78e8501e626cc4d583d3138e1fc47afcd5f0b4d3d760328029005a3a9e3698ea6937701947708063001e0034005840f087a10c421c89c70296022c3e180590f82183c00e88eb01e62fb41a889bb04361c9448a4f5b80ca003c006800b0976131400e8f5981e617142dd417182e205cc3e14f578fae1d7c3e84f5581e617146074f5385ba089a7a7c1a3017a04227a5c7ad1e8b258c4624f3f819e16a44d54f3b86f206ec2434f1b844e0d52217c17f085d3c2e1648f0a8397072c0e283249e170af42334eff861e23322afc55f0b153bf604f8b2e80cb003c006800b00ca255277ac045115622b4471885b119e383c08685a70b0e318e0cb8c629dd718d477e406580ca1e344cb4be792e62f9a6f2c3db1bc90a561ed8325052a119a35dc2190d753b96007800d00163bfa66bc30306b2266e2088ed4867309fc1e340659e360192100c56b0d450196007800d0016256478b8ef5131e003c006800b0402007477289c70c623c2c03287d91dd61f32032c06500c60c5c19c8f1b081a3b944e3800b001e0034100801d0c623bd44c78f0b19ae0ce44d1899b00ca003c006800b081e104448683c11e8a1f5a785c5c5005600a40d880f10245335e4cd83030672268c1ac800b001a003c78d895907be3bd44c78201003a171466b8ee5138e18c478581150cda1fbc4aa4f0b8b8a003c006800b181e17dc4754ee58672268c005800d001e) (ReplayFast.packedGroup 6 0xb5c46b4a218af22882757c0ad1d5d3f0e03080130022005448a495d80c2004c008801512b9309e6138fbe9f83136c6c449ab815a26aa7dfc0610022005400989d49f7b06441aa4fbb953a1e2c54d4fb994da086c57e4c1b80c2306a6b3c0131acd3ede58683d315c13ed642e89028c2318442d24fb3884a36827d8c3df194f0d646534faf8c2613145ea4fad91ca13c25f8c04517e2328a7d5c01902953ea61eb88609f4f02f41ae83269f4b18545ce4fa387ae1eb27d0c41b1c213e7e1ad81e51c162ea46714f9d83aa07ca7cdc2810df93e661ef8ec79d8e3e5e4b387ac9f2b084c1a64f93802e032a760c92518263b0215fc46908de0afc1754f9186060cfa06ac0d502193b4600d84e69d071b2c35a4d6d8d9e097265cc3f10ffa1eca43ec33f10fa08f2633c3031ad931862898be7893612da5d6ced91da2144a519c7df0c2e107c3e1406180c228ca51bc6750d4928a60fc81d880c30184514878b0bfa28da51dc41b0cea1b0c1028f7d0d4924264848972945b097c12e81d303ed288624f84b4943b24a45f34a0d8e0e2d9a504c2cb162d026e30d8c5c8133005c0a540978f8601e60bd85a680c328cc03085d110023a0a030ca3300c21f647418a210136026404b85cd0cde28743058a090f0a1c1403c8a2d18ba241c49286750d82318203cc099013632e43c1406180c228ec5d68c67146e026c04b80790cdd01865d68e830136026404b866f0c1601843df87230f0628cc504ca211412173436c86cb143a28345168989098a3d6c46e40619442026c04b8bad0cde182c74189731252169425d8a330b9a287462e8a2d0d9633740304f8f86c202f41ef830316863e1a7c6c0d70c46169a7bac3771a3138de2b78e3697ff24145d38bfe9443288451988011ee93e2e1e887ac9f130f842334f8788362d227c2c5370bcd3e0e14187029f03145c2f3424b86aa092c1a74d7d881e35f203ec149078901ee383869480f301ec03c807d0bfa17dc514862b14493dfe0a485ec9efb327c3e04f7b86b625fa7bcc4c5095a16943498925120d3dde182836912fd3dd62e18e829ee70c2c7214f7186163dbe46688a716913db66a082249ed712ec66e4f69825604a405481009ecf144c76885149ea70bfc3be4c578d8e079462b89cc986f0d447a9834e9393104418589c9186e0eba7b2c2810e010fd61f983f500d92cee37a82b316762eda7adc9050b493d5639f862f0b093afe493883d1d7e1a5a7a6c6cf1e83086435a44ab8e2212aa78cc4410fa13c4e3f587531e0f10fc3e74a15942a004c008801512b53bbe3fe82ff0f093b9e3e08c0302e20b0458b4ea58b36201c3394e858d123afa71fca090026005400889209c770c0c7954e1186060d6419d4d999b320cec19e820501b2293a6cccadb1cee2a92203c4ad1019002e00584069b1b002c7524d8b801638fa6b3c00b1c21346e0058d8c9a27002c6cc4081801602024fcc00b13f1318e0058d8a80ff002c03f403d801600f2041c00b010500fe005803e97d7002c6894041801601024eac00b13a92ede0058d1a96c7002c6b341058016041259ec00b176d2cbe0058b6280db002c0364b2d80162cf2415c0bd03461f940878e01105601224eec7230dd9271e30d87be937f058c0a549bb8cfa22524d9c1650919269e25784a91659268e39a86b6933f166c366850e932716a42b585a680532ddc4c18028931f080c71d86a48213169c631810880cb078c014c1dd165d007e005803f007a0c0c182895b19c22432007c1df060e0ca2006c37706a5002e007800d001625543c5801f001e0034005895913ba268c3f089bf136600a42e68064805300a4032c9a7001e00340058065137e263c1bf891106ea251c1c0892106ae00be05e891a8053007c005800d001e25644ee89a30fc226cc4df802f005222f24c7c01f00160034007895913ba268c3f089b3137e1e344a3899f06ce0d944c789930ba226ea4cfc00d0016003c00f895913ba268c4df878d128e1f643f089b30fba271c5f5899f060a0f7c77349dd801600340078959003e01944ee89c70fb626fc4d9837b1e823a143c689111242251c1b480bd1236252c61ec5cd10d52ec607d834e9377007c3ec806506fe00ae36c87a2803f0194007800d001600ac00f898f070225524cbc74b1e0d26060228e0f0abe13d200fc00f001a002c0158065003e26044cb49b78e260f843d649ab831203fa475c75b0cdd00b6367896c803f00ac032800f001a002c00f8f1912b9007e22e80bd062e040c015802d001e003400588eb045e07941ce801f1206228c7a6832c803f02f400f85a092371b1c2568bb107cd007e475845d00560c5c081822f073a1e74475801f136e11740158317020608bc1ce800f00160034256894b0da200bc01485150b363c4a475c993001e0034005806511d600aa00fc02b00ca003c006800b003e23ae1bf89548fcb0f6c0f3832c8f4318f42dc429f896a16fa00fc00f001a002c4aa829f135623ac4d9800f001a002c4888f5b134600ac016806506ea0e044a38921017a068c00f8855120e246c61e894b0f4217f43098959138e26ec3f28d5e8f4300ac01780290b4a196c25d85870a1a1e8428748eb801e003400589111eb6268c015802d00ca26fc1ba8381128e248405e88ea9abb0ba40f1823893131b0c26284ad1cd923ae0f286c30cea))) (q (ReplayFast.packedGroup 6 0x1e6c3b7834d0dfa29cc5418fdb8e4a28ea7bcc6750f061e0435f86d70e0a3de453c4d238b0e166c53c84ad098a1b047ed4bd5975a182c3c688010d961ad435984bb0afe348c3168a111e9a0b4452c87830b0e166c53c84ad0d8e2f52691c78d0f1624bc5434cc386f60d325d6c78d0f162a1c2c1900917592f861e083a714e92eb630586670f1a2a045f08cc3175a2a22661c78d150219d439186670f162a1c3df880112e6249c49986a30976131453c85cd0dae166c3d1850b0a26330c2518c550d2633f43828a830f0a1cec38082a304a20c025f0c60b0d7e1b043618a7914b217344008d490f4628fc1bf839114e629dc64a892912e62eb45948a88975b160c31b87451421199e2d1878d0f162a1c3338be114f2402c691858314221d045d687451511330e1bd8393072229cc51f8a59040a325466186a4975b01842e687dd14ee1b5c2cd886b07260e440268baca017173431b818715121f747528a769a471f643c6878b150e402c54486350f9e284416986d71a45402e03085cd0fba29dc36b886b1a4a0e4c1c882f7009a36745084be18cce182c3c685a30f162a1c27684ad17c2402c8068a811b8e12ec2bf84e70b4a127c48388b50ed21e1c33b87a90bee2a0c53e87030c5a17b41308a11025a0ed413f8a74a01b12b433a8c5d0ed2241a805c60b0e46402c5408675198d402e2c190098e824022676c67719d92f8633387d90f1a1e2c54386c70d8229645408f4d2016160c39e8a111512064c0c387dd17c229da805c78d0d822a043638a591e9a1afc3c58a870d6615fc804ca111ff718b4497c5f714f9199e03087d90f1a1e2c5438ffb15121f7453b8ff714f211dc3db8a810d961ad449786c714b23d4c1c882ff042a1e8c3c185d10cce013c248825f056a07da497c78d0f162a1c7fd8a890fb21f7453b8ff714f21edc54084770d961acc25d84ad0b4624bc3b486770bee2a0c53e85e7200b14d4615c53709cd24be46f890709ea13c42d480430b0e033c3c182ff14b2011451f85d1072630aa3dbc4ad0cea13143608769120e24c462e87b70d451da649287a70d2511de3c68ff714f212b43c58a870e4611dc80190050b0e1da48048a810cea1314360892ea0131e343a08a110366123c803c79d0cd94016030878d0f162a1c7fb8a79095a19a43cc85d10f3a013c80281b30cdd401653c90030e4628447e587410e760b5412e8a81150630ec2629000a0071c8c39f873915022a0c26286c120031c1c6744ff78b362f262e6866888ef1e343c58a8705c24004508818b087610d45398a7506162f2453c859b08ed2f26391878d1fee2a0c39a8a810cea2f227fbc78d0f162a1c33b888d12862dc428b85f71fed4006391873f0aee1ce45408a830e0e11dc53c8fff895a13147fec6c119d111de2e6886b08ee19c27fcc6d71ff13fee3ec85e18fa217843e64ff98b9a142a2f0c2e10e46103c3c6878b150e2fec39e8743192e2a0c50884410896062c2278a7714ea29cc18583d1111a22544a188b716e20ec428b85e11fef17bc53e4ff594ea0c2c5394c7f86b231fa7f9c1e514b927b64f68a5a9fe30d641b28a5a9fdf02b40a54fed80c21f447e887cc9b1b01840088d8c9fd317f45784fe791c213c25bec7ed16f93f9662a85e69fc3085c1a64eeb817a0d9c7754dff80c209fc5db4cd782d210325bec78b19ae2bdc57f8b7d0f9e1f442c187451fb219046ff4b7d8f162bdc3c68a871fd23eec5be8fe11fca2b0c21f8fe69fcb3f84181840f0cea28d44ff89c106b20f2c55884491fb21d0c3e6860b0c862d6c5704b7d8f1a1e2c543867515ee3fa47dd8303081e3f943e6872305c21d0c7ec8441031e062c56183591fda2b842dc85bf0b96171c25d8a5515a602f4360832716fa1a8a7f6c359060619d451a89ff13822d6c30685eb15d93f9633a81931fda3f947ec4fed8c160c0c2078a3513fe270421f8ac306b22d6c570863b1bfd2d6e6738789099a132c4578b5a9fd702f45f783269fd31e2c227844d1fcf3f643a187cd1fcb18fc6ff4fe3889a3f727f0c44108962b0c1e58ab09fbf1d343e64fdd8e9e1f3a497c92f0d453f6e3728c5c9e5313642db4cd78f162bfc3f78fdb19ae1f341708f290e863f62084c30301b202f41ae8b49115a216c46781089e531fbc66b840f0f163f4c570878d150e1104227818508962b0c7dd8ab119ea0d641e58fdd1e5229525a1cb4316913f762e8866c99af1e2c7e98ae10cea28d44e0878d150e182c31a81931fb20ae421f844d08922b0c7dd8ab119ea0d6466b83cb0f12233407080df1146241c67181df1dae16927edc78b0fde1f3c3e886350c6e1d147ecc0610026005400889589faf13a47eac5110a26155425b4fd38fde300403085c30c6216e43e685b71fa3063c5b54fcf8096097a7e6c04b04b93f2e16f8d669f9303ec2dc4d6780c2359a7e3c7070e6e2b720d2c7db0349204618b88108cb30da432c4151862e05427c3c3611f0d324e1818c9299fb1b8467e4cb38e1632ca73dc0bd1cf52046117881087cf1b1c1f346598d8e1962032c02500c9269e01289a688c70d7c2314ed780723b5a0a8c7b502a137ae01b8dea99a70d646694c9386ba324a6f2c3651bc9260e36189829b5f125c6d749af8b0626ba645c67d191539763618e5c9e9b1d047a64fc58e8e1af2784c3771e11073e14981ce91af) (q (ReplayFast.packedGroup 6 0x2a1c81385c70b7216dc26c846b206a2842235c5c70f1a1b5c5d685b709b2135481783a115061cec37e87030e3214e42358477a04629d2235c78d07422a0c2e386d7175a16dc26c84d51ba640bc39d87030dfa1c6429c85eb00c21e345d683a115062fec2e3873b0dfa2d8c38185b709b2135438c853908ee28fc38d82b90b721b5c3c58a871512283c4e9812d015a3abc5f5821d03b207e4117837f10d61e8c1a68a771002103c7c583d1202229fc4b0896b0c2e18540d18b99104a01dc1d9846b11260a3417544778f1a17ac6a3815f206611dc02d5033872a24fa817cbad0f1a0e845418bfb12be40bc81b8a1104fe0b5c1678a7520621bdc3be8797100240ca81bcbad0b721e343c58a87206b06242fb85eb14f940c65d68bc8a05f2eb43c683a115061be45e44dd3975a171c2db84d509b216e43c683a115062fec54486750e0a40bc37d87010e461cec50880fb01ee29cc5f5828114ea374c590502f8b8e1e3436b9031205e1e8c80bc801202d40ce12b805aa0632eb42e385b709b216e4067878d07422a0c5fd8a890e461cec37c8a1101e203ec0c4818f147e29cc1e38a75084a0c2c590897311520cf41ab836110d629da817c0610f1a0e8454187050dfa2eb42e385b709aa136436b87970ef61df42cb82cf054614e40368a11205b04ec2f5502b919a2f1a72cc5711cb140a64b88b20a02f405c53f50278f1a2eb43c58a870bfa29fc2e190258b6e28845e45023967617aa1a1c42506160d0a810c0e900fd407e1bd901b8322064c1a7501985460c02809c0610cc606e45b18780a007085c6244fad8f3a09722f0c6cb1ccd0e865d683a10fda178266cc5c714410e863c6878b150e396c80983a0978720047fb447790022f0a1d0cbad0f1a2a243c58a870e0e19dc53c84ad07422a0439286c10d26248c49e8b710a2e2f221d0c78d14f212b47d68bad15121e2c54387070cee1b2c80c8a7f10020e843ee866714ee29ec5e685c3142216dc3d181b309760e443388a590b0e1b1c66c43a18f1a20042568fad175a2a243c58a870e0e406c53d83a108ee400c3918a77142217dc53e85eb028e29d480eccbb13423e2a80dc78d10021b2c7d68bad179a170c50885b9030619b280cc78d202f1e2c2fe8a86a02b085412d4fad8f1a1e2c5438e5b175a1e343c58a870e0e3eb439187411502404c53c8ffd097613146bf8a7aa02720045d68ff69f5b1e344008bad15121e2c5438707074229ec2e185b709763eb454087251ffa29e4807c59b0cd13ff62568ffc9f5b12ec3c6878b150e1c1c33b86cb1e9a246435a8a5914f20b4425686c718821a4c2c38fad1255402611186b49ff710947bcc8cd12e21f1a5d6c78d0f162a1c2fe8bac9d07145c5b84bad94fe17dc5d68a7d0c4e29ea733c1930d6a1acc691c57f18352f263c6878b150e17dc2f38a7c967701840a48141028e14d42978537142201b44a3827d16761bf41708d91165f0ac41e043a7839a09ba1d0c78d0f162a1c5d68667141e265433b8707074225cc4b8889512c620c463e86050bee181c53e85e70a2e1bc45b882c7039a0e9c1488c65110a09b21d0c6e1179201845d6878d0f162a1c2fb8a7d0bce145c2f586770dc21f3454486670c9e1f045b8840f1282250c44a896918fa0f241d08a75028e05040a483c1165e28442988527010609d40364bc98f1a2eb43e68a891506168c3c58a870e4a2a0436586b30bee29f42f38579093e14ec273859717912f8631187c302f616b2597c78d14fe1e343c58a8715061c1c5d687cd15122cbc35f86d70d9629e454084ad17ab13143928ce8965f018428b878d0f162a1c54187070cee0ae45d687cd15122f5431089d3141e188c58b861b14fa199c4ca8be10d6a2a043928f3f16e225044a18927112a25a463e86050c0e0f241d085eb166a29d44c183e10782050452c8a77165e3d4a5f0c78d0f162eb43e68a8917aa186c53e808905ae0b442ab877d0e4214ec76e82b500320f047a74bd581121e345d687cd1512199c5ea8a7d0bce145c1ec8a831a462f843df872515021b2c35986b5093e0b442ab853a97c31e343c58a870e0e19dc4b98971112a258c4188c7d0de20f241308be09a471e343c58a87081e306c3e1897110622dc43928e8315010f663c68bad0f9a2a2433383d90f86103c69143d98dc21e343338bad17aa29f42f5812d0bce1e2c54386070c0a0ae4507899512e2258c45a8e67081e0b6437e87050f5a2cec53a8f8b07b229dc41b8439111629cc18588cd076e19ec1374b3b80c214dc2978141029201b459d80809ccf25c445a896312e624a43c68667175a1f345448bd514fa17ac2f3852f1ff604b43c58a871bfe29d47bc8a771f1610541e887051cce0eca7bcc0611ef2122c24481b905de01b27fdc06102c62cb4139806c9ef30dec1c98a73192a28fa691c0610f1a37fc53a8a051cd229cc53b837b069a0b5c1688489091e059c5964bd58f1a1e2c2fb8a86975b1e343c58a87175a2a24315892e975b199c3058bad0f1a2f54540878b150e20046918f792012403c7fd8a10a01f18a44974ffb8f1a1e2c7fd8a86a0131e343c58a8705ee0b4c16782f114ee40243bd8705201e37fc53a90119f162684734500f8e0a1e3453b878b150e2a0c76e8725081a1efc1e0897114ea402e4b18f8aa0131e3417a8a5905ee29dc16882cf05a6) (ReplayFast.packedGroup 6 0x3cc1bc835296a31d145a8508f809e0952846c44d089e0052845c2f304a942262da8354a10f03bc1a950858a6e1bea841c5f7158542062718040a0ff0f7c2344d0989ca342422184451f7d41f67e586b8a0d3139421d843920d141ee27186bca0f310c41e1507584360ddc3679074a0ef2cf43d9507588be3dd2839c2d30f0141c6008801512a541be2c1819305c2004a05dc19f017541b621d8c1b06de10e4835cd8d06a141a60099062a0cf1cfc3a08d8c855f1e0c3bd82af060121ce4398832a05f1cf481750358a6e40d2832c3711a31418e27184e500220102830c1670379007600a80110026007282fc371179d41761118d8b0b7d149629285850aaa12822afce3d076113e627a855f09f1416e35a8223184d416636a86b6a0af15cc273502f8fea1f4a7a8c03b0baa049a79bc62d205d3bf617a877e9dcf0e3c0dd812487d303646518c930bfa17fc2fd8eeb03ce0fa2715c72d1e6d0fee1fe83fb00d91a862f585e7028214bc03642998fba106c350867f1df9055e1ef87dd118e259c4b98f5108d22d9c14c8ee702ae38aa82ac38106fe01326b2c3f71ac93af63398ebd0cd13bf61ef835906061f044b9897112f220f44548963104a0cec19e8b1f052a0c9c0e5815b0a9a3bf2829cba913a133063928cc1190941464e6867517dd160635a85810d71413e026850c84fb09f4009504d8ea61f3a825c7750cd941261f783ed00d9411e1fc83f700d9411628c8b3696db19dc63e870716d9410e218834ca083186c66340618e721cec008400b80c2002a71ac0611c69362e0308d8a9a37018468d4d1380c2344a631c06118c5004e030801280230184008401580c20052684c0611a112ede0308bb696c701845b14c4780c2311a082c06102092cf60308b3c809b0184026404f80c2013a5b5c06116d501b6030806c965b0184596503f80c20f041e18279028201b281ec6cd0e7e136c35b503b80c2359c00880150026010435b407b8cee01ea7e8c2b103ed3d161be8de89c97018400a8e4a99df018431f864119dd39365bd8b2b20661e1c19f4d6b952a081457843f580c20fd24c7c2b505660cc2475cf451f1522ee030806d0a56179a3acc75911d515b603080151c99117e03083510d723f4435a4297832635aa0acc35b040a1b0c33a81e50d2e248c4968b7b1656220c4518a370d4e0cec19f898f04720c94194856d02f60a5c22f8159107622ea372c6e50b5140e600c8017096e01ac0fb50378f8a327c51b50358e021bec16d8282921b01840098011002a2432819c2050d8a1a9a015c391100600aa818c579093e14e2299c01b0a660a12817c0610a5e40b403650278da61ad2812c0f906a93fbe0c48fee8ee319b43b8866a9eab13942ca8f54a04705041e250178db6144a7e6c6db1b39396e3928a829ba71b6c7e64d0b83262f260c585ea975b201c7a94b9185fe35ca59dc44f089a2842497c1bb0ce1199e764888518c911f631a8b5c88d71b6c3c243d9950a0e863c6878b150e0e845418bad17f62a241ec87350d96337435a84bb03f611ac3ec87db0fba199c53f8a7714f6170c7fb85b90f4629e4067835707260d241c884ad147e29cc52c86c7008a13d446f88dd16560cfc3c3876888ef03dc03f446b8f1a405c3c683d90d960e8454187350d6a11f43c182d108d611dc508446b80c21e341d08a8307b21cd4365847d0ef62d8c2358bad17f62a24497902d14f924be30d860f14f629fc2e181ad0ce111f65d6847d179201843c683a115061c645b183d90d9633742b98bad093e14e42f5813b027e2844625894688fb1e341ec86cb07422a0c66e85730e6a1ad45d686fb0dfa1df424f854f0546235c811853888d71e343c58a8708d629ec23e85c31cb5224e38285870ef511f6030847d0f1a11ac53d83a115060f6439a891914f212b43658cdd09c612ec35a8bad17f62a242dc80f101f603dc0c78a3f14e62fac689821514ea296450286c7008a2e4223ec3d90f1a1b2c2358a7b179a0e8454187350d6a07ec5d68bfb1512306c5088f4d1bfe088c53a8a73140a016c21289731002170c45487a306ae3682235c78d07422a0c5d685a307b21b2c66e878b150e17f45e4847714fe127c4008ff709cd0f663c6878b150e17f43c68bad14fe20041ec8ff714f1109e030825100990f663c68a7f08d629ec33383a115062eb45fd8a89150219d43c58a87141e274c25686c1098a26141ec8477142205ac2138ffd0d261cc4302892b1036239447b847c884f1e34540878b150e11ac53d84c50d8240c4497878d0f162a1c389871115020e845418bad17f62a242358a7b0cce261433a8a0f132a274c30385eb18ca2cec41d8a75084e1cc46854477975a1e341d08a830f162a1c2fb8bc90a6a29f21ecc78d15021e2c54383a115062eb45fd8a8908d629ec33384c5130a2004507899513a60ae439d83d90c36188c53e881b162e20ec4778dd30e061bf4382889308ed374e030878d14fa0e84541873b15021e2c5438bad17f62a242358a7b0cce13144c28a0f132a274c13f827314ea224c38287110e261bec632852f029e01b2449c4c50d8212b433a869319e2181449583110626148c421880e8ccf1e341d08a83175a2fec544878b150e199c3ed8a7e88d71e341d08a83175a2fec544878b150e11ac3ec87db14fe170c7fb902488d71e345d68a810f16))))) (q (q (q (ReplayFast.packedGroup 6 0x456e8688aaf158210548695159955a105455f5157955e2a6c21290d2a2a30794543511583ea45447ab8b5118aa190431f9114a2a301442838505219a07d48a887f51eae33bc3a2915585ee1e020a5c0110295433631590cca2a3453c35f8b09228a128c8a851539ace36341aa515196061c1c67e8b4b13b22aba8a7c6cd00a1453613c8700a2971b6c2595149802642aa8a1c63b22862dac3e65145a28a2c228a3cae1150e2a746338a54a28b2b043f08af4a28718ec2db43bf877e17ba8a0c18f1b1944fe4b78aa49aef021c6bb410995be2a6c542810914a544f61eb83d114ed39de4548aaf14da2bf473b8a9aa0e70b84839513ba2762bdc3ef8ac2a2771f743ed8abaa273432487b4d778112116a115c231165107d611581f518aa1c041df85ec935f35dc008422b845607d462a90ed227244ec4d785e6a277315488a513985c21bea88fcb4f223e179a89bc0110af63dfa896cacf14d62bec56e912d14a1424e1829092a26b16fc2db85cb1d5d44ce8648629002a00444aa51319d3e01b2897caaf150a0c141d8512d898a39b2895cb0b16062b4456f8afd1e7e1314894cc9f1915449e18283cb076144965578b0315fa2a14182867d1b663cfa891c08908a1448639287c6a23f33ac24e80829fe73fcc53a4e5b9cb62a025eacb0316122b4456f8afd0e0e2f5288ecb0d15c62b546c28b012237131467450ab8c7200540088bea89bf137c020506f815a03fa4ecc9691f162b0223acb050e4a2bfa1a3c5050aaa16720facc55068e11d47268793068e315423a85e71c9a1f24305878f13b243b411587fd0ebe1ddc3fd845920de00542f68639077e0eec0a08d4703820f6485584b10db601b40fa82b6a15743f435f85d52156446664b8b0b15fa2c0c5688adf21df1c9466350ab8d9e1af401d834b02462b445368a531cfe00ba837cc5500a2141c2f6814913f32fac4fc4e4da0de1eca23ac34713b24464877839f18aa43b4880840f09461afc36b86d90d96014425c803b002a01ac2f685e70c7218a42c1860b0f261e04180847b08621e3423a90ab1a8e42fc0908e4d21b625cc88787c2a23331548768fe5221a445e0088e4aa1df31548768b25002a004402886d71c9527661a38c5521fa103c17082dd08920b4c22185ed0bce0eec4ec878f0f661e2c1ec86bd0fb2182c5858b0315362bf41818ddaa1bb2a6c1ac8ac093b3440425184798c161afc3c087d90f2643bc23c434798aa43b488083472232445c22b90dd13b2179c2c187fd221611c43d9511798aa43b488b511998aa43b486e910313b2179c36b910ca22f2c9488ac5ed13b3005400889d9096d444e1829111898a339a887c7db15962bc48068ad8a21b18a486acdab16110d1e88082e105a643541a3910b8ffa1e021a3d0d50f16021462a822b0bda43542f3910b08a6440c28382d305c2022488090fd21ce1e0436d87d90ff6192c2dd83471fde019c0b181f3066243da885c085087e1f247d5c7b30f1e10240b18fab096d435662a85ed21aa179a873c0ab21cd2f465e8910991721e2286ac08522060b4c170910109461e0436686d70d7e103c3e490d4a20f2b54580900d15c544160f08b0ca207014425c801913b144062828555097143fe2aa8780a1fb13ec24d8050a1f7249c34950f995122a7c5388b01158a3614181835b07be25fa878c5af09cd43ae13d81d8967311242258012845743ac115801b094612dc62a80510aaa179c36686d70326004c169844904f6306c59c506f877617b259cc40f1eca41bc59c90f0a1ef016c55750f585c20b6437e50eb803612dc62a806921d543ce4038780a1e3325c30586bf0f021f6434b90ef92462e9c3e18b0aa1d743ac876c193031617a2875c017029617b2874c44f089a004a873c161029543268648b0a990f2b8c5808c8715a9439653f87db1511438e1828bd0a1c3049c09481650195437e33e86a49ad735ac533422b8456021c00b801b096e01a40a590dd98aa17b2726cad514e22c1c5868ae316022a7c52b84c519fa081406c83631c9a248a86dc92721b3325c86bc69719fa2a0c0f28a6a88f32c0c6768b0888eb11e423a8780a193432458450d58fb2434e8678b0aa1a3427c58450cf96062bf45848f3f132233f2863cc97218e21364268b02a19b1fcc334422b803608ac865c6d700a108ae00d84a30d7e12dc62a805100d6155436686db0455431e3e0903792e6249c34b422b9eca022420785ed0bce0efc30586290c7e160c11581d903f21e3c58590c7161108ae20781fb045610c418087810fb22c2c57e90370e4a2c0a863d0c721931f6c57a50c78f8625cc862c927218733f458150c1860220243c050bf93fe28d457f8a6f153a2a1c0acc30302b142f65868ae10c262bda85dcadf0c262bd285cc9910d2542de58f90b58bfa2aea859c3f900d942c60a08169078942be036852f18c542b616e8458a15706240568100a1532bfc2fb8ae6a14f131427888e5112d24be034806b081508f60f283650479108e403892e884310842118b168e53080c39486a4a0e3004c8384ea3900e3a8a852c5550ce5428e21c848e9adb0bfc6b650a18e721cec6c6509f95821f74585501583da4052614c59b185142761898826a13707bc1984dcf825e373a82cc4dd20b142663188cc8a12f03ac1ce509586961af2849c3d71f463a5674a83b0a123) (ReplayFast.packedGroup 6 0x128c35f90c921a218a4313801304f60bdc1e083ed00da15543c087231f9628a436d87d797aa44720f8d1730fae0eac1788e091b7e182c8a7821d223e07540fa84a30d7e33ac25b87b30782350429e8b0b0ffa1fec0f890eb0aba18e44de89fb14622a145818a6d15822bf48e78cc103ca080c1ee83db0dd2431a675c60b09460f241f88b0b150a2c0c5368d1f15f91f5e1d582f11c1236fc8a7821d223e07d425186bf0fae1b6c67583c104f6004c31c8bd5161533ae8a784a30d7e4312592cb07238a2c323ebc1d507560bc47048dbf229e447c0fa86bf0fae0f046a081f1221a43aa3ebc4a321890bc68a7821d0756447c0ea81f50bce475c28b827507820fdc1f68b0b150a2c0c5848ac115fa1c945b7424f84260d3412781d8843b447c1d581f519d6051c17887d7043a18fc3ec8cfb00250bc636d8e73164a004c3a2827b04220bd4171421d875633ac0a3911f229e07540fa86bf0dbe14143eb863f043a2d44009421d99d605041cf84a319de1d1413d83c10792476c20682f105c6087485f91c51605476e3a287f522a91f5e0fa87d6a23f0eac88f8e0923b33dfc4aa51198c1618e488c51d78bce17ac2a8814100d9475654c841b157d474e0a383c6a3a343ac10f8012a39f2c2c5368a8515fa2c0c6448d1f83ca39fc3928ebf1a3d45468a88a6e9713201c5c451cd957a106c54b51cb90621bba8e4c281078d141e3838abe83ab0754283805083ab014436b80510d9a07548e151c7a18a0f028e2ccfd162a31f28e1c78f21a9470600990eb1b220b443c051bf8026087487550c587922c0c58490c512ce31f20eac4b700d60eac3c7910100a207d462a8f7f09461afc36d90cd238246fc64b81db03e607541e083c907d64344585869712462d2c5d389690bce182c3df8b030e4a31f457f51bf89460eac0fa8c550f1e3dfc25b8051220243348e08069237e3a9440383eb037645841e080c90c520cc424290f305b61d528dfd0cd237e3dfc35f90d11616179c3148955002643ac10e91c29fb72b6c5318ab715ba3f6c54851c39582433c20d8a9aa3833d944aa51bf828e18b42f450eba1d6004a895ca9b1582106c89549fd811227f28dec223069946ee1eb8e6aa37329a455e89cd150130560f28c15139946de58a86928757432c1d55181a3022b828dacfe915fd35863f78d609f5f2bd45688faf15bd33fe1028cfea36703bc6c651b18c4e179a8d7c0d91bb946b664f8b20a3572abc5818a6d15fa2a6c18591a999aa469e33e8e42990f2acc5838b0114e22a7c18582050cfa321c44651a58ef2123a8d1caa3082a2ad28d0cafd16062b4456f87250cfa331a8cfcb05233b17f4579481190222a128cdcd671b1a0d4a8ccc1b91fde17aa8cbc0ad007937366e68ab2990f24d464351959562464e2fe8aa8a3232aac20a8abca27f106c5504c89a1762c2a177cc8919762ac489f8aa884e709cc17782b6801b00f401f800ca31f25744868e6920e1463629a86290bcd33ae2f585ed0c7e33aa8c5cadb192a293a8c4ca7f18d62932137c3b507620b14137518787be2a82387c1630e1d46165478c5d152d460e10e8354936705a44d951818bfa2b628bfc489091a0e3c695487390e607a26c7c30b153527567df8d8f13a902a6054803ca2fb1bec16d8700a2f72a1c6358a54a2f309cc37e5177828a01fa8a9d06f22a545d658a8fa2a0df085c1a6835506fa41ba3ebc7d70bce15f467551738db6014288acaa108362a2a73bce7712e50eae88a83aaa2cb06cc75243ab8756459439d80610e72004c4aa5165a2ca0eaa702ce05075d45c613e86fca22b31546df50c19b7e14bc042916f0bd6064431680af222a43028b7c13b028a445403651699476285284bc355069a425c01e4c89958a2adc6448abaa2cb315437d515793da0cf42088a5f13a229da88ace1b00fd3fd65708aff18ba2b4a7d5ccf51fe92c9e56e8af322b2016227dc34f069a00f410e8d8c875744540fa83ab1fca01442838505096e315403485ed1fde063427d87fb0c4e19cc3d98fab03761e3c240834f16162abc54d8425021113ee1d58fe500a2141c25b8c550bda01a43669115192e1b6c27d860b03ea2c9c58591570f1e2a144de89fb14622abc5368a9b15fa2b7c67a835b084a2d6a8abcfef0b752c9e62a85ed096e01a46c18017031a3fbc2dd864b01123c6a259c78f00b50eae88a86bf1fca12cc3668c970c16128c5858aaf16062c2457e90c30e0e1c944918ba7127a1f1c37783ab19e112ce88a8fe522ca189c30581f509461afc259806900d615548b4916f0d9e325c58591570fb2434417f87810e4645c48618ad115fa2b7c5938922a2e32b4c57f8ae122be158c64f87c6a2df18a4316860b0d7e1b7c585916b21a245b40099132a2db1d0417b90f2a2d72abc5818b0915361c1c502899117d145a6313862919d618b425186bf22d21b7c2f68d831fde052c00b8f0905ea085c14482e30e46456c88e51698bda3fbc0a5916784460d528b2cfe5222a07d435f80510a0e13ec28286cd0db645942519162a2cb12dc62a85ed00d201ac6c18fef031a005c2dd864b0112160c11390c106a60dbc89c5163a192455c585515f9562109454e4ceda2be109467651618a0e14143344ced99da2ab28afca991b2e2fa262bcaaf16062b445368b0915822a1433b870718ad457655884151585)) (q (ReplayFast.packedGroup 6 0x2ac219bc4b900d2360c2f641f184e21e2c0288271093a36fc3d78337102207c40fad13b161a2be43f08ac483e309c4028849d1b7e1ebc19b910504e21b64028801b0dae1e3440887d9220212746df87af05e20e7c19b86cb03ea128c35f89d90c72005417b879b0f023f2c1a681f093b30e7c305864b0112089c8878cc2902309c436b84b900d6014424e8dbf0f5e17b40a0833703ea20446758639002a1e4c3c68a2913b133ae36c864b01121e4c6754811866e09c43658051093a0bc46df87af220a1b6400d9101192e0e7c30581f509461afc401878d102218e400a82f70f361e043918fcb069a42fc3df8973124e435a408d105073e182c3258089044e2044661ccc3217d204686d89730f7e467c3928fe88f5f18fc0ea8014866f09c43c5805104e20cdc24e862d0dae440c2f6433780a212743168629002a45f431381f504e2358436586d90dae182c00c84a30d7e20443d783371c12441c5864e09992e27d45828ad315fe43bc57049f58fba2adc55e900d15690cde331839f1002182c17b81bb0f1a1e044fa87231f9644741aa8c97217e436c4b987c71c46435c491892b16f62414472912d066e3822711cc971d12435a704ca6315b633545484d1f86b60c0c4bf4b258f6e2ad2408c0510c5a18a400a8271100212742f68141145207d46b0917d0d96189c36c86d70c16128c35f87af0cc612e403588110f1a276219bc5a7066e46124ecc40d0781204640082f703761e343c08723223a1efc4b988fd21b645ea3d7c80122021e6433945058f7e1c942824777926a388a138c051093a09c42f34347a09619aa138c051093a006413883470bda36fc4df87b30f1e440c3ec87e70ff61b6c87b4347868e09c4028849d003207d42f68dbf1b0626fc3bb815f21921ebc86843ab955e44944088a6c868f0eac315863f068e014424e8dbf002a0bc413891db09461afc5578b0916061c1c4ec8b4b17d10eae25181f500a209c424e8dbf05e217b400c89bf1b06057c1d5806709361afc59286cf161638244048ceb01121d041a38d1e9c13182c31480150e82398c8b54b2589461afc8ad899195662c3459283d115890eae30586bf0f5e3bdc1d586cd0db644e41b7916287573bdc1ab86bf07561b3c5858aaf16122c0c536916b0e0e0dbc5f4905315091ebe4038629091a0bdc00a43ab8d7e1b7c17f848706ee45ac585427180a2126c24e81f50bda36fc0a082f104e244041d587d90f660fdc1f8806d09621ebc79989910d9e38224c8cf330d7e325c4c886de9e672c2c56087df15e926463ec860b0c52189c00a82f50f021c8c57e8ad1198e2b7a1d5c051093a09c46df81f507561ebe31f8b5100290eae028899100d61274138910105e236fc24d801b03ea0eac3678f3320de1d0435e82d10f5e1e02837c3f10f5e33aa704c7fb1c113cce3d9875f1e661af24c8c4b90d9a0eae028849d0bda09c43c782f11b7e182c24981f50d7e325c1d5853d09621b7c117899107e2446400a82b920de26f44fd8a3116062c2c57e8ad1150a2bd43928cc10f7e25cc4b8892716f232cc2ff81df106621e44098eff041541be313906f22562c2a4c8c051075612c429e849d05e209c464b878f0c16124c0fa86bf0bbe1ecc3fd83c104c226f45188b0316162bf45688a8515ea1c9466887bf12e625c4493883119661bcc2ff882e8faf2a0c55f8af31dd629421d5c051093a09c43c782f10c16128c25c86db16162c0c57e8a6d150a1c940f287bf13223942138c051093a0bc42f681411b7e006c0fa82710fb21ddc86490d122660bdc1d5916d0aaa198c824848c87571ddc8648627003644cc86882f70fb2128c35f91010f021c8c1d584b10fad0eae89987d921a20bdc1d581f520920f023bbc63f0c5600548a2834723b509c613885518c56435223cc3df193909c6028849d05e236fc2f681f5094609c43ba875f0eee154486283bd0f220fac4048b0b0c5200541718223218211e2862c5510d9a1d7c24d801b03ea0f0425c806b050a0b5c35e50c19536106c560455189461afc86285509ce7085c171455183ea2c2c1e08261192e128c35f8b0916062bf467e87070e4a248c49e86ee84e3014424e82f10bda05046df849b03ea09c436787910aa20fd41f983eb0aaa382667587411a3f1e0416886bc99d7005418086508aa30f042a88a29859e0eaa2a8c01b050a28a400a427180a212742f68dbf05e205040fa87910aa212c403683f5078209c41518651002915460fa84a30d7e1b7c88c8551002928a632882a307811be613883c08ca315d42c187808aa30bd41d591c68a0b2afc5948a98875709c416d90ff00d90bc66df8f6322fa00520f8d0bf03e2245c86c41f18fb62bcc6b58c8515e107563f68cfa80a3432c1d5805105e207548a585510439075617881f5075601440ea8651229e1b7c28281f08ca33d942f291c883e308742a890470ca207c44aa4651843a17941e3827904fe1be403683ef02d22554860913685e301441d581f51a5e01441d581f523b2154481f421d8bda0ef438041f18c820524328913683ab01441d586a104f217ac0a385e70a6a07d41e08b4f056225546898d91002501461d581d5223e07c43ec82f11c1236fc10e87b307ee0fc402891010db607e48e080890b060c043c0421d87560bc470485ed028236fc0f887d9229e087488f81d503ea) (q (ReplayFast.packedGroup 6 0x19a40b385cf0bd6051c0de41598dbe0f8c028921310da1b7c1f184a114da2b040ac8aaf17ae0efe3c78a8482b31b7c1f1805124261e941cf878f150a0efc0ac8d650326110c7b19116877f0f8c36f805124261e3c542839f0f4a05641df8d6482b329b473f81e515822bf454d90c102b208141818e11114e304c64fc59f065112860289213094221b63fe90768943182c8ff8c8900a2128421784b3155d10be35083f704f201f44aa8d2f1c360efc1e281470e650f8e35f85df161221b4014c029062b2bf45818725146226f46f187bf193e43aa014cb0916061c1c5368afd0dbe1afc18a8ac107c62abc0148a8522ea2efa014c60b137a27ec5188afd160600a454d872506de3e044988971190a32f479f43e38c1626f44fd8a3115fa29b458180290e4a19d41cf8f8116062bf451889fb126225c487587291e7e15ac21740298e0e19d466a8931124a3bfc67e91fd0952181c014431596122c0c3838afd0e4a40745578315177e2c545b343159612182c35f85df073e0c5456f8eb91b550c5657e8b030e4a28ec58483b30cea28c44fd89bd0c42188c18a841d162e221c1f1826d1cea07348d343e38e0e1bbc5b6894107c6249c905431595fa2c0c3928675146227ec8698f3f095e25cc4b88933112a20c464287291cea0c5458b4eb995fa2c0c39285c11f0216dc49884bb21d5344e689908512a90efe2228443222e14d439c83bf0dfd2fb60a48b4f17da0f1c31e827f002121b6436879096632c2451889fb137a181433a8b3112e62e748d64b31907a3afc75c8895065a12a41848b30a35b055c8aac41d0dd1392e41e81568337017459a88f70335162639784cd0d45066e58b8589033521b65848afd0cea29b436f886d1c9636aa74dc433086a445a725c59b1c96201c5578e9b0c5a18a488b873b22a93a6e2cd920d07f6201c35f92051d3e0bf439187390e76445c0d98c83153646b4650486d8dc22c2433a8a6d146227ec4de86bf0bbe2b041d98e9b24322abc8088e690e2225cc4b886070bfa22a4499805d10662bd467f88ef1536482456f886d0a46159439786a2a413189c904486d8cea23341898311102612a4265886ca4332c247258daaa167110c88b4e4b8b3648349038e4b0c52443a74dc05121662c246d5860b07661b8451889fb137a1afc7258aaf082a0f443038605166a485c4b98971115224cc67f820315360e9c9048e9aa42f0f4420a860b0dc228c44fd89bd18061f0439883a7162e229c3118cff15be482454d43b39cba2c544db43a7924a22d472e8837166a222c58b817907660e9c1d84e4b87ea2d3c7c285e712aa14d41409101078a051c72544a18a6e12828a2c14122894856824903e8adb00442b652138e2e42ce29785970ab5359681f8d65216548465ce8dd50f85483e3018dd4a2632d8c898520d8e320144901520ba3fa2cd2904c59b0b82303c07d90a124121dac33444fb86de136426a906d13ca13ea904c5b70b72136426a80f922e23822101c2030e6228da903c3f5207d3a7e2cd8807240a1c6c74f520580da06e428452038e323e22900c039006e1a9a8ffc7170ff6166c3d985090cd2059c2e785eb0bce06042978b3d03793e26297855a85d30ba47c44f9d854a3e72374c6070dd147f625787110d2547ee2b384949bc71efc4b8883112c625cc493807b19fa31f45b88549053605742b28de309290c564698887062947e62ac8050a3ef201c8fac1bb1851317e62f8328a3e70f7423451f18b9e47be0c0815f037947b62cd85c10cd10c5618a80050a421bb4379870b1d9147ae403859b0b82189c33451e983ca01ea7c0c83102333e045b840b3990a322c0fd84bb069a0d541ce81190165479e1848ed6821b033c08651e581f2478e26a8040a3c341b41a751df8b3201b28eecaab0e4a2ab28ecc62d0bd5475e4a189749c7b38f487151cf81d600f28e3ca1f13ce18928e0c67f0d4545ce2df85010b7145b63828ccca2d704fc2f54545903623dc2a24ccd916e25cc1d787c104c233320b9c17d02e5458e54e915f168d456e1eb8305075d05ce0b9810c8a8b13d427b85450b15453e0fd834ca297188c3e3419f833e2cda68ec40f1a39337e7d58afd160629b45428a9b155e0d6c66a8205084a337a8a2d0490def17b437b83c4a2730fb415483c0a18343045855137a25a2b4a899c53b1efd44b62fe8acaa24b44dc5a7511f8c7e2d7288ec7430f01446622284430025443e87a8193222d128626a84a0a21b17ac2f381410a5601b2883c3570699142633785090cd9440e2e28422a20343d46ff50ff944216fa6ffc73b1bfd0a7e00a8d8d053d3c762198f1c911f20ec44782eca1f714c400a4bf186b60c0c1028bf0a1ef28bc4fb89b902ae2c12877c2b108192c8e0a48b22a1d72bf46458b02a19700540a385ee999f16dc2e28cce82b327ec5188afd02b229b2862cafd14da3294542506f95820f7c54250539b0e3732825ca6315b62b74548820521bd3bde86f86a9098a2b3a711c6750ac53826020803d0b7912760f28ebe83e32a8c5308acd151e33fc55a415982b22a6a028c05103e212742f34d8393b22a1a675cc9721f5330e31c863d002928a6314862d002927665698a6f15ee196452a48118da200ea3d7c5fd15290cde1e082cf091109c65678a6b150600bc52841f180a212740f882710dae006419b44b980b6) (ReplayFast.packedGroup 6 0x145c2ff86670de519465688af5095a2c0c57e8725146227ec4de8c971912185430b85eb0bce145c510878f150a194479f90c712e625c40f38933106232143798e0105862c5a328c40f0ca243043fe83f105fe45fa328cf451d7113de0598b4f00be00a436d86bf0ff6056408285eb0f66051c1de83bb07e20fdc823910d0b3225543378669049e06f42e2912a885f2b346988ace87e73b242a1405f816600a42178afd0cea017c1f98aaf09ee25cc3c78a85060a225227bc3f3155e1c5c7348a050f8613dc5608a9b081e1ff417f837720361ecc328848f0c9637a42018d9287e71c5c02883f30a5e3e247bf87750ec2393468943f38e2e411c81f8f63221d017e01486db15a22bf421780b307e62abc02f897312e224a445a8c5d15be17ac2f3812d14421e3c5918a850ffa2b0420a912680bf3e1455787171cd228143df87c315822a6c391840f0ffa0bfc1bb8f95091e0d347b186fd0bd625540c0805e87e70fcc350475fa08e1eca217c0b30e2e182c57e86750ebe42ec3fd878f0ace3e143d98a8507922cf4560842f155e0c1420a889519991d7e059860b0e2e00a436d8f850bd6179c2978a2116461d7c8b78f6512aa02b42df4b238bce14bc2f58f850e2e1ecc59e81630b7e10bc7f742c9881e10542128ac105922a6a1f9c2fb0e2e0fcc1fb81ea8ff304b4893431595520c1453f42c9967a0ddc61040b38d7e177c16480b3062a2c223b5c9a514362b3c39287bf1bc644a227bc7bf0f8639a45028723081e2b043b58a9a875728842db40938126023450f84c509ed02ce37082c900521b6c35f85df137a27ec5188afd15a22c2433a8cd101662a14139890712e21efc3e18723081e0eac5578e69140a2b0454d8dab0ed70ddc17f86db0ace201c2478489037206cc0dd806d2262013c158859504aa1ba610b8d6687572c246d5840f15a2317456f8bed0c4e1dac6894273895a19d4492896316f247f475b860703be319441988e90a4623341848813097e1262059cb0901662abc13989710f8639a42078ac110ea36aa139c675155e1afc36d8ad119a212b4492896323fa1a4c3fc87050dd225cc4948c5d15be36ac313827307551ba651889fb137a1f0c734840f241e2b0443a8af481672c2436d8ad10166241c4b887bf0f861c8c20792070e32344c62e8bed15bd02ce05986bf0db62b4433a8cd1095a24945bc91fd0d260a7438286e912e624a462e8adf1b56189c35046e9946227ec4de87bf0f861c8c398840f0dd2344c5918ac0997b0c842d048758ace210617f8383100e0fec24445678b324832164c0290db61afc2ef8ad10ace2bf4581872516121c1c51889fb095a17f47fe90cf19fa446c2b5817f124618945bd82c91909159e5848afd0cea00a436d8ad10d7e12b44208875150a159c75b8713236d159e5578305095a19d43028567135f3a2434b45679462181c4de8c65110a217c18283d7095a1b8433a89fb0bbe159c0ef88f9112a22dc13781791c4e04da43acb090c1617f457a876b161221042fe8af50c1621d41d5cead00a20eaa43ac8411612182c01486db00ce21d44d78c8890eb0a2c18b8aaf00521b6c5688afd0cea28c44de860b045e1afc1398967124e12ac5bc88950c0e0c44439427385160c5c55786db15a212b451889bd045e1afc7c28273158232f47c5860712aa1c4441b81c31c3621d439181e9206e32ea420cb090c1617f457a88410ed71dac3b6902d16c5210642086a09eef28dc16487c090830fcc2fe8b4f15ea255470d8f650ebe1d840a3866f030a3b2a059c71b016507ae13c807d03d625521d5c3ab00da3ddc8b589548acf12b433a860703be319447488270612202c25f88410ace148a3fcc7130ff140b6337815f0bd53dde8168f659ec639de73b80129d7317742db4ead803640d273bc73b22e1359640388b2935f17ac2f38fef21fd07ae0f58277056d09ce0f782fb00ce01ac1c1880707f6317c6418273066226bc0644cbd8bd646340a2801100c245e2641c38f0376124262fc807036622ca5ebc1670cdd2cc62978f648def17f44ab43f38a6e3d8c88090ca87c705042f743ab8b32480a059c3f305f609e40f782b680532bf453680b30e0a00a438b8b030e4a0eac3df8973124e2efc1df43ab805202cc08287170c160eac0acc1410bd500a635f85df161200a40ac8b0901661d5c3b7876b0e0a2bf436f8b630e320f8c6d58aaf20222b045368afd03723a942e78a530dee1ca654283d71eed1bde55783fd190612442468a9b06ae103c73b8a0487c7053c5368b091b56182c5578a31137a3a7c56083b31f1625843028ba7166a485a0accb090d7e177c01480b30e362d8c38c8afd14da05640a086bf07c6451454281e516122b041d9906f1cfe2cc21f1c3f50ded056630586a081670f8c0ac80b307571e3c1d540b395fa0564581872507c6014453686df0d7e1ca466087bf040a07fc4b98a9b124e20f44998cb918f229b457e8a3113f626f40598af50f1e2a1486281e51cfe32cc254886d8bfe31942cf8c5e8167166c3c784a10c5a18a485980b28e530f8c65c860b15fa0564581872507c619d45368a3113f626f436f86bf158228ec54d878f150a079473f84a115ea32248b980cf01e6294c05e8eeb10aa21644298925182624d45d390c51946003c87587291e7e12a41848eac89431fec2cd866f0f66)))) (q (q (ReplayFast.packedGroup 6 0x12042398483137e445c1a790f3002e337c16f8fd10db6423a127c15903d62bf401487d91e662b041278aaf082a199c2508b030e4a13da333c76d17ae041227bc78f150a2abc1828afd0d7e17ac2f38e3102c61dd47f78a21116e2b442df893319522b7a250c66709ed093e3c78a8515820f2457e86750d7e0fdc82383f9169e1ec445d85eb0bce12844aa83bd0776051c29386df15a2004c108824f03b212b454d81db0a1b1a5c5d48ca682b307ac57e867500521f6435f850d0f1e0f640ac860b0f660874382871d020a2c0c3928875155e316c53686db05922b443e384ad2171316e1828afd0cea2f567448bbe9647182c0dc848d081e3de243ac1410bda15ec43a49878326384a43ace9b078505660f5802915fa19d43ec850d0f1e0f640ac8aaf060a1ecc10e85e70e0a2c0c28b87250dda20be44a89408cbf10a46f5415983d600a43ec87b302b204122b3c303235114363ec8f3315821e3c3d98a850eda1c5c0828b030e4a40b430586290c5a445c2848aaf082a0c147bc4509a0460504280c2d9078507ae57e80290fb21afc86490d1161207ac284860b0c4e2b7c280900d15a114063168629222e189c3058afd0d7e1b6c2cd8a6d0ace2c0c383865f155e14040dd8a530e4a1c1c56f8675146227ec4de8875198a25044b984cd0dde1f1c1338e968a032bf4314862d222e166c36d8a6d0ace2c0c32f8aaf05ee0f2435f8ea50a0246ac21c848f0a1a0d5c7ae8a848e530c14413465f8e4a0bdc33a86bf20920fac74d8a85177e248c5bd893d190a1bb437781fb0a2e0984171875700a2156a2b3c6db14da166c3168629222e0bdc1e485670e76194482483fb21e62abc5428705060a3a944bf85cf06d2294a284c1eb161200a486890c915fa28c44de87d90d7e177c2848ad10cbe2c0c3948afd16061c943838ad10cea41242cc8b89095a46c4861851716451ca655787250e0e19d42568ffd2186130c25f8923127a1bb437782670c0e1814417465f95fa00a43ec90c921a207ac2848ad116121edc56f8567209246c42f58a2102c6344a284cb0915fa28c44de86bf0db629b432f8b030e0e1c943948aaf18b62b7c28481bb14a6046643a8941023121d633a8927125224cc44a8be9171e3e346428313095237aa394c3c907d6142454281bb03ca2efc529892d017a0da44c3465f8ace3a7c39c873b222e06cc284465185ee1cec80941eb961200a486890c915fa1f6435f81eb16061c1c39286510c16189c314862d2342445c36d859b05ee29b432f8aaf235610e4244835706de317a32fc62715be18a43058afd0cea1afc74d848d0372331425d865f00a2156489c806c8ca32bf40f58b030e4a2c2401490c90d7e194456884ad21862f54491893d16e2145c8d84651961207ac5818707005243448648afd0fb21b6c5368875155e14240dd8a530e5200a486890c90b361f640f588750d7e1b6c8d58509037206cc33485011b260dbc32884889b271d8c17b82fd222e01b429385848ca300a4864859b0fb243440f588750d7e1b6c8d586690a0214240d981b908f610e488b898f00da19442938d92931f0dbc2f3857d21e6263c87385ea9b271d5c2c24c5f950a0f5c7ae4c5b955e29b42cd8b0916061c1c57e85c10ce2108c0d98a530e5217048d584fb0b6d21d636d8a6d0b362bf4581872516121c1c33a8a31137a1afc2848b4f0cd206ec0dc80c90b82294c56f887518b62a145df892316f6241441390eb040639d47c691e698b71c943838675078209843778941124e24cc03d8cd503b6316c54d4875881e10c454d836319aa081406c8939115e0d020f5cb09005243448648afd0cea1f6435f856703d6182c31386290c5a2b7c88b900d05ee1cec56890130db6124424680b314da0d5c2078439155e2a6c1858dbc90df229c19d41eb8052432458490d115fa19d43ec886f0dbe2b4417f8c830f6e013c5298adf03d62abc8d8918d0bd628840968875150a02f462f81b91a273fbc2df4c5f860a0f5c248848d06ae103c1938e4f21c521d617f856710ea359462f8c1b0372017c03641eb9f0a1a8438d81ea90df159c74f87630e721cec8f5911715be06cc248848d18520d5c2078e9b0876294c5578f711535087638b8f6310de1ecc2f68dbf043a45f4201814a8cbf197c0dd904e8a1b0dbc1fd848f0cbe06ec02691f90a192c8e376893d124521be38b852f20ed13de2b3871700da13dc3d947758b36142433481810b9e06f2333c71f0f660fdc03385eb1fde0a9c7c291ff1ec61bf425a87610e7616fc3378669029606c42ed46518b3201442ad90f320e6149c3aa44f782c617aa030c0610df90fce00a8eba81674124219848c80bf0e0c0f782548053017c5818afd0e4a00a436d8ad113f626f464b822f0d7e177c25680b30c1634c46608cd112e625c44938933106231e45bc8be921d6158c0e2870b097e2b7c3138af507e6199c55743f3946226f41cf85ff18ca221447483f281671afc01486db0166017c56884ad16062bf44fd89bd192e08bc27b8aaf0ca225cc4b8892712662de45f490eb190a071438584bf0ccf36ec0f4886f1b522332328caaf0e4a32ec79f8b211582103c1648a9b00d20ddc2f58fef069d13de35f80290db602cc02f8ad1095a2c0c57e8725146226f464b839f09ee2bd43288d31198225cc4b88927106231e45f4870b0bce) (q (ReplayFast.packedGroup 6 0x1b642b49035204a263c3918595081e193c2ef8119160a270451a8ad3195212b4498911b17561c243858f639ec6168208cc3bf0dae1b6435f8119192e1da46805025992e409456d8ac715c22b748008707095a1a4c4918b7b209610e421d801ca06b170c816c5b71442179a812c40f192e409475d8f56a04b10e421d906d121a3f640098011002a28444a58951060a12b43838cf09d77168c64b8c871d063dcc2b18ebb12622ac44aa8a9c9ee729845678aa3151e3dcc66a4ebb8ac624d44ba87b70f813a0e5eb91dd0e4a13145358ebb1531263e2b483bf0dae1afc2ca898f204a2b1c5708add0e0e12b4675894115b62b7438390011ffa12ec7418584a04b170c2db90138af2179a800cae30e4a2b724c7c3bf192e1b5c35f898f1f5f2aac57d8acd15fe1c1c2568cf11ef70c141d0498f8ad20efc64b86d70d7e263c5588b0d160a2b4c23a8faf1951263e3ab83bf0b2a103c64b86d90dae1afc4c78f7b1a022b3c56a87c11f0225c2680cc970ac624c449a892512ea1f042568d009f5f24c46dd83a09ef71da408cca61159e2b543838aa31436269433485d10232291a72dcbbf0741263e1df8d770b2a021c64b86d90dae1afc5eb84ad0ed219bc0dc847b00da43cc4c7870521b233c44068b4b12d236f418f87ac9b7b396c5444bd7959e1c9456a4769895a1edc3b48a7111be19a44c485d114ad1d5e29385e68def1f8455a45698eae0efc3f687cd0e8a1f4488f85690db21b5c35f8dbd1ef62f5c22790e9211a004437b4f7b8e4646047ab8c971ef63dfc8ca4dbd888236f40098f898022005437b4757877e1fb43e687450e46447c2b487d10dae1afc7b8875717ae113c874908d1f860074008894b12a2131425690008eaf1fb43ab4f7f86162a745478d97095a446a7abcc9715562bec7ab8afe9ef722343c48935115e158c0f84f71888236f47e1801d0026004400a894b12a213143838ffc9ec7056c0f54f57959a2a5c38384ad061633c2783c59907f53b361ad8a849d770c2c72190329d73037c05b8ecc9d5b22dc1d84e9f887e110488b4e9586160f447c584111d293a6e53b8ca314892e0e2be853a8577021c891416d88ce11a415d816d17053a5e3fb8f18815b02b42f54e4f830a063c0944dbd887e11047ec4d9385f2121a62fcd130f9d2d5e6c98afc830333fc5ab9032829706040af814a93072af45558a9707a2317a3abc7610e8a19bc0c284508aa3113c226911f0f9a00740088fc30026005439189511952252a1dfc029077e15443ab8cef11d311245a847578fce1f44224844b13051546014855100521d5c7ab415d924a258c418815c8eaf00a41df84490896445c88f802916121fcc6d543bf805236f43f383bf11d2447c677911708823d5a1dfc0291b7a0efc7ab8b5119dd0efe56080291b7a1f9c2b48adf155e2bf433a8a3113f626f42078d1315360c2c3ab860b16b60d641df4e4d8e2e43d23abc0290fce1d5c709c7e70ee936f60148e130fea36f40148e130fea38c6220843f1305389e18583d71ef5386e5b18f629c272c245578afd0cea00a456090d50c561fcc7ab8de387a2103c6898a9b0616225445b855e9bb317f45844dbd9eae33bc6d4c7450f9d364e67f8a9a9a27113c2268983a23e445a4aac30b119923a621f8b508de31fd4374c7451e0d024e5158093143515a631d86e912a90a6e385898282bb33f463e870700f6009c2a483c902ba0a6c1e08c6504c223a437785690de1342e00c853a8dd31ba48b9911f1eae1d148a04cdf8e5229e23abd11f0f9a3d5c3ab87450f661e3c20485e71a1643ec29d49558c761ba488f8f570e8a255414f4bd7a23e2f5a62fc30b0761316e3a28c49889a1f3a5ebc7cd1eae1d142278fd892ab18ec0c7818b12aa17ba5bbc59f0d2d26fe8ca919d0e0e3e2c85a4955a2e643fa489c1b90cdd22ee1c7848e90eb44f43d647758e6e1f32178c53705e11ba631d87cc8ccf1bdc4ac465f81da00f20b7c16f034d195e33a8b77134e1a4a304c2d703ae08b227bcdbb1bb112062e78389018e06dc49f424f8422422a0f5c05d12261822014c029161505661f8843322fe0f0a028d09d101500a60148afd03d605641278481167a1ec402884f70af615d42ad44f780522bf433a81eb049e056424083f1155e0ffc1ec87d9043a2c0c392860b09ee1b7c2f287c7081e109454d83771892406c37445e59b7625c227bc02915fa19d40f587a5049e05642408b3d07e22abc1ff83d9060a1f6410e8b030e4a13dc3d8805108021afc36d859703f2337c2ad852b0bca27f43258755203611fc88545e58c7a445c17b90730f023f2c6c89025010113de22e860b146227ec32786270c5218b43f18adf222e25ec67382b9119a13344b8883b08521f1a240c60b079219d43ec86bf1e662b043c786270c5218b45428adf222e12045578415060a128458187250f8e25cc41e8933139a32a453686db15a1128638b873b0dfa098488483ae8903411c3d8859900a241cc2ad85e5078e0b6c1678780849f05641e481eb15fa00a43ec86bf049e0ffc1f88b3d08060f643d88aaf0bd6179c10e8fef0a4e153c581848115ea12845688a21095a16fc32b8fae89431c941828675146226f435f86db22e629b485d8adf03ca339c4668827099a132c483893112e222642d38c850f8e0cac04f865e89031afc33781bb0366) (ReplayFast.packedGroup 6 0x209c42a8907126223e444c86070c0a224c89b85d3149a462405e8f8d1cd60cac53381db03ce269c17f825f166a034c02188690352041a449c675111a2d2c25686c11c46429c3498723112503262b880c9236915c608c88030f46171c2f585e71a1a28842df80fb1fde01a4033870f0872363429a857d0ae21c843bd416186ba2d6a064c11910061e8c1d085eb232a460418280c90ba634ac2fe89ff146a295433a85ff017a36ec413890711f222647db8c6b01a6269c6518c5106d20bfc53740c9a30244dc26285fd217a3caa055c0ab02c20322776c6c300f515a633a86c30ad13aee57c8a7f14ce2bcc54a8e918d86159a741c3d71939396e02d87db1c6a43945388e3915a9392e5868ae122be392a666caab199a2bfa725cfab138227fc51a8a9d14de42f4543867506b62d6a71ac3d721c9389685e8ff482330efc3c581189ba30d6c1b48a409317262c7084dbd9b1a00448704db19c86158a6ccc1df02d934362f585e7144244d2681c2dd045933b65588b0d15ee29545618a8722ba2ff22b4c1e5017a2dfa139c4ad15a904661398aff077e04645fd856915562a041eb8305077e1b5c56684ad16021b645348ccd19be293c1a38ceb950228ac4f989b514d22aac55e919123720d947254cdf86d23b4a666cb0115e232a63ed805a93232aac1858adb149e0d8c06c8ef51b3109ce1df811917f609cc33a8ab30dae2b5436c8a710d7e1e346758a8884e709cc33a83bf0dae2b4c55886d90d7e15a45439151060a33a2139c3bf0dae264481a82730fba32a4592cb25156d32a61df86d7206a32a455287b7154532a633a86d90dae1e341a38be114c2337c53c8a4711320c148dd4be18cea1edc67647ab8f6e32a2139c3bf0dae04644c890350db21afc13985690f56267450b8aa514ba276c5518aa114ea3fcc26284ad07660d941ef89851d7e18148d647ab8cea1b6436b87ab14c22ad466f8db114f11eae36c913d0cea1eac5bbca63156e29ec1b2830519391eae89e86bf098a12b433a83a1060a36ec6738cf1112a24c43828e230f7a33322c5c30b1dd9060625684c51b0e19d40c08989047e237c46e88e713322a344928ba716f6241441289f1076612ac7868be10b1506065228181148109ce33a83bf0dae40d437086d900761afc2ef87ab133a285c5528a5d13b62a8c26289850f1a29d413988df120e24c44c485a92066290c0678e250376174409447ab8cea0efc36b90350dc21b6435f878d0f56298466f8a791246226418283d703ca2ddc1954d0190021b5c36c803b072606ec2e881290ce23da40c791a48f5719d436c83470f5633b65318a4914f60c141eb88bf86d232723d5c6750db21afc26284ad130a33b43d58a59060a3a4463547ab895a19d435f898911be23744928dbb16f6241445f84ab0d26274c5078e230406317430387ab0f7a0e9a676ca3f147a33ae18281e519d3209c4918b78868f06ec2e883469953298c5488a49155b12b411f4991877e04645fd86d90dae19d44c887db14ce2b2c55487b715b21e3481690e5062a172c1eb8c9d06d229324ecc4c5130a10541e88675126224dc49288cd119e12ac3038d0d18ba1cc41d3458b8cea4804101858b098a130c50f8b3693230efc08c8bfb0db21e343c9c05b2329162e90090330d46284c3978b368ad31e341df4119877e1e4c08c41e1964e1c941774119823207848da44b98bfa2bfa0f0c3bf023215a436c81e103ea162c3c684b88b170efc2b486d703ea441464b86d90d7e26444df8961174e162c56791a31e7d162e2c5919c83c304642b483bf192e1b6436b86bf03c22ac45868b0515a611d44ec90bd198e2b824ecca6f161a276454e85670741276671a878d150e0c144ec41e1877e1b642b481190dae078456a8acb19522a8a0f0c6bf077e1b642b481190dae264464b81e10b162ab45798ca98fb61e3402d423f808a10941b1823e8b1712b4383872519fa3ff4491892b007212ec26184bf16f624f447285b7190a2dc437785fd0b96072453389b11552162c52641e18ad207824c8d12d0ed312b40f0919f0e0e1c9488d9180823304642b483bf0dae1afc3b48aab16022bec5668aff157a12b43ee83d123891da61df81190ad21b6436b86bf0bbe40d4278c64f192e13c45708b0d160a270451a8ad3098a11d42568ce90d461c24385893117563d8a278c4f1159e2b5455a8ca9154513c625684f1160e26e44fb8a2f14d62b7455f8d0322b21edc1d984c51a0226143b487110f1a436c6de836523591da66758f9689e31c1c2788ab715c62a948008bf289e312b467e892b11ca248c5bd8c97098a13c464585870ed22642654cbd70e0e2fce3ee901c931f12b486c458b9c1e014429fc53f11e2162a08cc569077e1b6436b86bf206a04644c78ae315b62b1c5708add200212b467e892316f6412c642837b229d263e64b8faf192e263c1bd8ced15622c345828ad308ea32a42628931190e36ec0678bf3150d33b664b8ced14c22b3c5518f7b0e0e209c4918e5a99db0dec2628c971ba2321e8a78eda931f325c75d8c871d063dcc8af8563126224942568cec823315a41df86d7206a193c36c86bf0bbe103c812855d131e1c8c08c8ae3154a298c56d8ac715c22b7438384ad19fa33ac49188b712e62dec3e38203238e05e487183a082330efc35f86d7192e3ebc35f83bf0dae))) (q (ReplayFast.packedGroup 6 0x3b4a1d2c3d1060a392a0b6c30b06c2320200fc0c9023220040b68357003e0dec7fb838707220e4c81a8fab03020dd453a838d94ba290c0178aa286eb19d41ba8ac714f63a0c53143758cea30ec41388cd1dea248c44c88dd120e24c43ea91fd074a27b40498e81171e224c2108a6118da29e20c0cf631501007e0648801003e170c8079034803f03240b6818106ea0dfc1c0801f14ea2974521802f0b15007e0b6818120aa0e041bf8375019244f400f8a8114d2293c182802f19be2b3425185cd1179007e0b6818106ea0e0406483571002046400f83a113063a841d4401f8cea05b40c08375227a0dfc064864f003e2ddc621401f82da06041bf80c90b9a30ec1ba913d07020d5c40081190bbe007c1d484f1132a274c5078a77147e29e45448a590dc2131420a87dd130a26244ec88df11ba080c3038605074e3d6a00fcc3b100235845fd911f089a113c874855104e2423459d80111262007c4a74181819205b41ab818115562a84545867508c617441c683951d4229d47d58a5d08f22a8a231caa1154a2aac52184630b172f0c5514463895a13142318c7114ba241c1c58bab18d629d20c0c0c902da0d5c4008181157a2a5c56d83d108220c2c2c587ab1692293c1c683951d4233ac61d8b0117f63d5a3d5c3d1114e22a44b188cd192e2fec58087dd22da1eb22c5c3570b9a17445668a4f095a3b4c540838b187626445344181819205b433a87ab03022adc1e8858b071a0e547508b77158d162e548830b156e10441e889e7143e26a44008a491d422b1c25686c1101a2b8c725823f14f60e2c53141818cea200408c8181071a0e547d588cd114e24c4750889303e1060633a83571002046472b8ea1164a162c6c387d51f560c2c1c58a8f14b630e43db81809d4320048074e57900235845b4874508a22ab60c2866c8f5719d4064816d1002193c08c85cd0ba22c943d589a9143e279c55b8c4315220f44360830b082220342c58aad1c960e2c53d480d95220c2c36084ad0cea2da47e38cf08f5720042e685d1164a19d41ab864f101a162c6c387d51f560c2c1c58a8f14b630e43d58180901b0d5c4008d6117f62da420787230faa3eac1c58c391efd1f5633a88cd114e24c45a48893151d05b6064880102321e8c2e685d1009e05b45558a4315461f54550878d074235440178a5c8fab20043d185cd15461b0425685c3154a131433a85d11486276c50b899d009e1f5454583a1130602f463583671566203447e87110e261f744c291ac8fab1b04262867501b231c42318edb120e29740fd89251cae096a0b6c0c9023220043d185d10b9a013c2e1864f02da1f54750878d0742354476a8f63949e2b34534802f86d200ba76ac3d7060a3bd476a8ae317c2310a76ac675104e233444c89311cd6224c53047ab8cea30e42c587ab1886291c5478a610616109406c83631da93a86064811910021e8c2e1816d0ba21734027878d07420c141eb8d511ec629a45278ea115993d8e1d083050cea3c8c77a4f2b917e298a791c0bd07ae0c1441388f912c222646358fa30d220caa6a8c2ff04ba097c0e98fd103ee12441598d509dcb1e347d54aad98862a445568a62964b29041858ef48fab170c2e688011ac22fec5b4911f0faa1c8c7b8416d8192046440087a30ba21734791816d164a2af45278a97159a0f441858361095a3b4c1d04b2590021e8c2e885c30b9a19d4772858b0fba2c922c5cad515c6295c54f84c50b153c8e08c88010f4617442e185cd0f1a0e8489e830513063c8c4da89f314562af45278b012322392a791c3050cea0ea477a8367156e2e0c55a4ef58cea291c5248b839c86224a1d4c305227a0ea45c18a451e462ad25c1c675060a3fac1828a571396281c5238a49082a3bd24c1c8011ac22fec5b4911f089a113c5c1416d8bbe032408c88010f4617342e185d11e562af45278a9715b62b341e8841106c20c2c5a484ad114e22a45d58963116a233446386070b4231f44c18e5f075e19ec05a816c9e571e3433a88010f4617442e185cd1f563b947958a8914ee29cc51f87f914f53cae89e8f2b1e9e2a7c5208a8d1332284c4eb8d871c953d3e1ac835d14893cae89e867507523fac52b8a451396281c5238a491b0e3bd60ab893311253b966b08b690e8a2f242284e5783b62de267fc30b1d9e33fa5e5c5c7053e062c0c790ff0bdd03260648b690e8a2fec3f6911f0fa22f245c1c011002a179c5c180691e9d179658690bd09ed032606485e515ee26c44f78a2715522be455d83d1082a2f2c3c68a7f062a392c5268e450b962a542dc8359019e055c4548c7e9c970d9c05e8e499c92055a6c1c6c123892f2e2f28af115f219d40648abb15ee2aa451389ef136207d456c878d14fe0c546dd889512e2259c1778ee51cd242dc30389b70e62188c72b47f9861623344538f868bcb17943c680c903ea17f45588b0d15864574543830517fa295472285cb153a0d645e385eb116a1fe22f2d1b50f1a03240fa85fd15622c3485e8ac3150e19d40f0c5e51cd106a60fa81e081931e34064835707220dec1c98ccd03522bdc5548af914fe299c54a8d6b13a215c62128bcb1b4106a67d581a90ae231462dc8eaf0bd515c62e385fd1b0506a62fe8e4a81931e34401845d02321e8c2b880c915ee26c44f78a2715522bc457c8a7f15b20c541eb86751b76) (q (ReplayFast.packedGroup 6 0x1e0c275877c96ff0fcc2fe8fd8819303243c591b482c325c473440c9820e05840644657887e3f720b0c78b232a1e2c3058161175e4604182865722222b4a0b0c78b0c162dfc0b09181060a182c5c089ef144e293457b80bd1b760f5c3c48827120e228c47c85a7065631ac0698607134d2e0618283171006182c2fe8a3513fe29546738dbb0f12209c2628907114623e45698fb722f617fc36b80d3134e328c80f83690c962e445374161a30205845268af7152a0f5c6494161860a17f44e08a3513fe2c3452a915f02c22a725bfc60b0c7e19045bb801d1c7e31d450a837b087a466a5bbc43f168b1fb46d44b438ba6012c36e8d9d0c9606440c38d3a9677004400a801312951f4e1b38a408193041c06487d314131e2c55847d394121f4c3c581f49413041c064860b0fa61e2c0f0cac303c22c323e9c10701922df237bcac707962dda347c2ad0f0103263d291950f4a182c18280c903ea22542fe8973157639a457c4657860a17f45a28ce68193032418b913d060a182c39b863f0c821fb43e7840f18361f4c34788270f12233444c88b9120e456c8718c5d04c204b450486570dee1b5c2e98d490f460d5c1c08b9317020c9c38181db016214dc0ec8789115e209c44c89ed22ae033c01a80af11aa2d6a37bc6f71595282618b913d060a3a3c85a47d38fda1cdc3e78305104e17f44b0889915760fcc85b89cd05a61c1453384858db21df2064c3050f4a121406481f5137d121630584848caf29343f08a44890b1fb418284850d1e209c46688990cae241c2fe8c5d15762b2c4e68d4914cd1a3e56c87e1156d195e18b913d060a22642fe8a4d1d1e2aea242c3050f4a25344df4107803e2bf433a8106857f12143c241078cae0afc00f8aaf060a2b7c57e8119020e1ffc5a1821d112a11e45858b030bce250456887250a2e166c376866f0e0a1ecc2418784820f0c1457e8b0907ae2b7c4668907111a24d44138853113223e4403847915a247d42cd8a53017a39ac6358327065629b4257860706ae076c3478a0905fe19bc069825f032e010c0834657803e2bf433a82bf0cae007c5578ac115be2bf408c87d2928b173c0d8866c8fa70f2c18287fb08f2209c56888990b363a3c33485cf14a5195e00f8afd0cea195a38ac5cf0b3635ba32bc01f155e2b0415f8adf0232195c182882711322b0457e87d921a20c141e58e8f14a611e438a8ad08caf007c32b8b088827104c8934657803e2abc1e58adf060a209c4b087ad0a9a181c44a8973057e195c57e47158b36173c866465793f628c44de87070e262c0c59a8657161632ec73487310c46261458b46578e6e1fcc6f187d2857f007c57e8675003e2abc57e8119057e2dfc3ec8af5060a2b7c86a87291b762d0c491890712e22c2c64485fb08f2339c1e98ad1099a17fc06e869f0d861f1c53682c905fe04d62cb813481bb1e944fd8a31137a2cec6ea8b3500ba1f1c4a287250e621c5458b80dd0cad2dfe57e8af515be17f4584830516862c2c64484f719ce1a7c5bf42bf803e2bd42fe801f062e2c242ef801f155e098c5608af51c260afa6fcc3df1c951c36396870c85df44ec1774dc98d824032449c3031125362e31e90aa936f1f744db4d878d82388a6a8c7470fde1f3431586350f9e064c60d86bd1f7e0b6438190f50aa640c2415c3671055066e6e4819a87d30d741f4470d8fb61c32689c8071aa10bbe3da82ee9a030d9c70e498b86b2262a0acc2f302b133ae3c783d8930b13344c24cdf9a020ea2447c091111d0ece3ee83b2999f138c667433788660cda332c7dd20211946332865084071b0c1014cd9860a3ea263fc30318fd08763fe821c996718dc74b405f85f2017a640c59b1ff131b61118d8a98870e7c82941a988ba06a2231c62708c52f2e2a091fa970715fc8784533811214ca24ac54109292dfe57a8adf0bfa2c241828a3113f626f46dd8907126225c44468b8f169617ec59d8b43161601642ff8dd496871ff488f8e9f16c12cee3fe8cb3043a2c0a504cb8f146227ec4de81db03be07940f38a6d166a319417f880b0d02132c52986a70d4616a406b8a088d030e3c7e7446f811e0244237467f883a1cc43e242639e6626f44fd8afd15ea2b7c5428ac11616322418283cb082a39a44b989711252225445a83d30cfe1a0489785ff014a098c6dc46558c2634c215fc01f150a2bf4581867d060a2b7c51889fb137a195486e8a9b057e10443298b5a8cab1f9c6898b60857f2bf4581867d150a0c1456f88cd120e1ca444c88c3146227ec4de85fb060a0f2c19380b71c2a338c4e681e703be3804632889110160afc26586550b492c9664b88cc94d316e466c85be94b7462c54b49d98b8e16e48f285b693773aec57849958f0a35c42ce401f8f16007a4c8cf5f064d26265398a951bf229024c1c7cd0fa2447c3a28bca917b3f2c12e4549a2f615240f54893817a0d745a1480d8ba2162a3eac25f04b60bd41164299948226344e58a0706b2055c4548895053238422c5c3950f450e9620a83a483533d3c1b08a3e8193259c4b08ba7035226ec583401f8192162c00f47ab8d862dfa2c5c5c31d4240d22a8c8051fed007e00f8ab1019204645708aff10022f0c5698479060a13c63c68a8688f319d45c144638b8616e46bf87ef1fd9108625691c4875320142e883930f450e9e18583d706ba) (ReplayFast.packedGroup 6 0x215c41e882a95571124225895c90db0a5c7658cd7015d0a6e3c591810f160e84555886d053644142bd860b0aba12842ef8b6f1c3605042f64c799ca642da5b7c1f5192e2dbc57b8aff138227fc51a8475160a17fc3df8ddb12e625c41838309125220c42fd85a50996204c47688330a421c2c3764b6f83ea2d6e8da90b507be17f45798d31134231f2436c78b23021e2c1d08aab053612847f283e3220a21b40fa8b5b15ee2bfc56189c113fe28d485e8b051a62376c2ff897312f20c1c1848929104a17ec7fa8fb70b4a1b5c2c980cf0976132c287850b102641542e98833069e29541ed8d7c96b71e2c8da90b507422c8e8ce85e70e4a145c5b743e38a6a0f8c70d486d85361e2c55583a1094217ac0a08e1b192e2d6c882429b95561e2c250829b0c9627f414b818d0322064c1e38ecb0bda10340348169015e2c8a14dc78b155607d41d084a117ba321c8828b7f088636d42f58c9722a636a45708af715fe2b0c4e089ff146a11d485e8b0514de45443df8ddb06ca1b0c4b98307198a249c41e84cb18f20a6c43686969b5346d40fa8da88ed31b043b44da98bfa2aec5798a6707be1c1c3618ec6990f12843c58bdd15560e846438b7f1b6a325c5adcda915c22bfc5618a9d138227fc51a90bd08360d641818b5a9b5336a418187ae9b6b440438d86a09b5307d464b882712c242dc689c707233d321e3c58aab2209317e2fe8b0c984b07040b3850897c32b1454f835906060f7c5808a7121f225fc382910097bb051c2f54b23964614ec00d8284964714dc140807e95571e2c25081d50fda2df488f8aab0c822dfa555c7ed03aa1f4459c844b1f1128ae2e88f68936b45543e144219b92108234fc30b1b69148e3fa8523223e33bc74f8da88a471fd471887d0894312840148af5150a1e3c6ec44a180520e82131c9312065041e64a8c9902d90376382877c8053041c0648afd155e03741318675005110a639d877c805318ac014830515be2bf43058dbb112a241c4a08c5d15a210a43ff862b161618b4314911705ee166c69287850e4604143d88b22885318ac585862d0c52445c3058b0907ae36ec4838c5d15a20c14413889912e224c415c89fb146226f440382f70b3634943c287230e761c143e38b030dde109421486050c0e099c13588371066375443d884f099a162473d86ab065608cc10542638192041c06e862b0c5a18a488b8aaf15fa182c33a8b0b158210541e583051b7625c473487c721a21c942508b0281bb032457e867501922bd4557830515be2bf4083860b04c6148c5858dbb104e339c483897112460f4c86a80cf0bfe13342fd80dd0d3e1b0c3e38a6d081e10945ee8a9a8a4718fc6778e9f16a23762131c0c915ea2b7c557810715fa177c18b82630bfa2c246778ac1060a27ec51889bd0c161d143f38c5f153643742088b5a83c339345a840c9820e03240f085230cea2aaa291c6290c5a148c3c5867515fe0f5c7e18adb100a182c18b88bf05ee293c6498a9706f610e464b8651091d26ce1c886dd0f45148e3c587870c5618a4316860b0cea26d45158fc316022af457f82b9232219943ee87c30c0a181c4b88963116a397c8ad88371116073a252cb8b18b9078608380c90c5618a4316860b03c22aac5808dbb12e212945558305112e2ecc18b88bf06ea293c40e8acc894b2af473487dd0f162bfa24cc6d90b15078608380c90c5618a4316860b03c22a944868499121a2a9418b84a5154613146738fab06f610e41a7834d019e085c64386c514b9129618b837489332acc2ef878b15420ae450b899d13b62ac43ee89b31546131462e8ce7130a241c4948307061225cc30287c31a62107c40d8b1711de203c29184a5093126ce5508ab10fba0ae450b899d183a1c145b3896712c222545d3830706121f0c20f8ed71eb507863c581e0857f173461241e1860a041c064862b0c5218b4305831703c20afc5708897119e31745698375917e1b5c4d942bf8c5a18a4315860b057e0c5c0f088bf06ea1b6436b83d7060a0c5c6898ae317c22b1a689cdc9104e291c53088991cd50dd64d9804f100a0c14327831717263b543d1835706f60dd215fc62d0c5218ac305831703c222fc15f49b38b9a166c01589a5809a3d9a45fc805075206ec1c985d1175e1b6401d8f69025604a40758d8d01960bdc21c89b2857f0f5c18282bf0db21b5c4d28a4914c622fc56349a5860a339c79184c5148d0afe1eb8305062e0afc00e8a49134a2b1c0278b931e5526962e68c1d005621ac3828e1314c50afe402830508f2209c466896112e2181c7d18eb70c0a1c1415f8ad5143626944f19210857f20142e6859b1d4a0afc4354b938722344c01541e1860a07845718ab715c21f746d98e6883c307843ec83051726378c5618dbb104e241c44c8c5d139a2b4c6a48a6e9bc717443ec830507ae372443a88271132378c3ee8ab50dae30746a487a30e0a297c709c35712fd378e5628ad5139a35245384b93860a2e4c5618a55079635be5f78e8e97271f6418283d71b92209c44c8b930fba2ad452285cd017a0c9c1ab8e3297272b147478a5690eb41c43ee895c83c30c1418b81e1112e209c46688cf12c225c462e8875231e1c145c98c1d90021b5c2cd8c1c97272ad47348ad4890b0bd424240c981921e2c33a91b49723200c1c882ff1ae6192c0c98d4e9703)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x68c3c581f50f1a0a6c14f85c700fa19fc4feca831bc5068e3c581f50f1a0e8414f86d70536171c03e89fd009a3094597860b1c46110c6c58c5f09aa144428984a30b0e068c5808ac514e22c3458383df17c5068e5ad81a298f325845d38fe91a6246720d1caff15ee2b0c58281a314a9317e7ea8beb0b6a460a597c78d0b8e27647948bdd223246fc4af8b2f03f1309651d8e230cfd2f8e36191c497c3268459845018a020f124a4c53719861cec4a4454195fe27045438ac314de28d454e90bf060608142578f05114e24946098bbf1c2a37946f7429f80fa0e7c14d878b07421e342a0819b053e2a0e2fe89ba853f0e7c0cd81f5053e182c31c863d15062dbe5f0907095070e7c0cd822b8bfa08aa2a0c78b03ea1e3403e829b13fa12e42a090b50f1a1e2c25c83a107be2cc44b389271fd217f45338af30e0e2efa2a0c29b053e18e431e8a3b1c46330c00980110f3a150251dc4431bfd1f163c2877b05aa0c0232ccacd17ae298451d8a8e8a0b0c0c32c44b994aa2a1c537802f15a508ae55d8a9514ce08ac53f419b95a612b485f407d80fa04ae57c878b18bd01f614d84b90f1a13b4117807d0f160e840cd81f50f8a182c31c863d0256394c2fe8aff138229545618a351c621412095c5c70f1a0e540258dbd05ea30946e98d3b02560b5c07690b101951f162e38be31e5216dc2dc839517ba13540768d8d17d60bd41088dd289bf1c1c541407d853612e42e3878d09da08bc3c583a103ea066c26f8e530cfe18f42fe8a5515862a7403e841b06060a047b28d0116c60f24811467f9b6a3ca42dc8bdd1b19137e2e3878d072a012c26f8db51e522f746de44df809618e431e8dbd1bfe0bd460d8dd28337171c1bf8b7709be387479480fd81f6363207bcbeb01fa34b203ecaff138229545438ac3153a28d44ff830308362dbc680891d12e60f241ed83dd00fa182c33f87c50e5e066a03ec5b91aaa382407b8bed224a0b6403e44b98f1644143c684b89663344c3d64777a26a17ba286c6c116f112e63bb878b03ea0a6c28684b90b960e8464b8b230f5e216485a4b2395862a7442cc41b06060d6481544b99ca612e4729804f03ea1b6414d919f0bfa34343928a55150e2b0c30586390c7a1efc1b38e4a8a1b1b643c5829b07420a7c30586390c7a46d428683951ca617f442c450d8a1a17f455d8a9507e6106c8808a698e0a31e2286cac3153a2b4c7ec86750d8212b46ff827f05ea440460d8b6304ae408c0ed83c90a190a7e6da829e90b3013c52a8a8715862a741b38e4b16511dde3c591b50536137c067837f1c3a1e2c3c68b77053e2cc4591877712e6215c42c44df96ee0dfc5de85bf14d20d3c10985ef088a306c0a484de96ef0dfc70e8b771c450a7e1f18bdd053d38965698b050d822de448b8c8490b321642fe8a551dd62a1a591cabb15ee2c8c53f4b7786fe387471247778eee21662fe8ac28eef07d42fe847514aa2a1c5698b050f823bac360840f10b21ddc1a64b3186fe2ddc5984e578a0a47343e14e4b92e6392c20d88a9107a17f452a8a871fb20c0c70882f5194607ec0ed82589ca726c44f78a2715762bdc54a8a4d14fe106c726c3031bf1392e2fe8a9c9c8b0cf46ee913e9c632dbc4b94be38b7202b45f148fb86fe34ca086c10d0b7d068e0d188fa9c4b18e431e85b11ace2ef2711c6390c7a452270ec4431fc1386e1ac835f14b131be1ac8c6e91f7196c47d8d309b2b02f463b4d8b829227f407c8443015e0f0c0b480cc9ad708146604d558b6e16e424f8eaf0bdd32ae15881f897c716e45ee80fc96ff0ad42064b7781e62f8a598c5cb1c8a37a42218d8a93fb391407983811bd218e488c8c368ed3306c1a84541807a00fc1a843e5891e12240b381be85370a6c3c5918085371e3414d878b100612841f28b77223e31f45bf43e58f1646d4598829b0f1612841cf8769192e365453f89b1144e2be45798af7152a1c9438383031ffe253c4468789104e2b2c45389071286228c47c8baf16e24624526854106ba036464a8fa71692355475585a907ca3aca3b4c4a105362cc44fe878b1ad62bdc3b48aca93fb10c41bd834f069a2ebc4d585eb078e3b2c4fe8caa9ad7128414d843106f60d3c067834d03f61e2c5988c971ad617f414d84a108620dec1a780cf069a07ec598878b161a2c147db8475121624d486f8d870d862b4c5378baf172226ac2f54d6b8d7e1b5c76d84c5159e2b4c56a86130fb62422598c4a105361e2c59891b51c3a0e8422e8e2313de2be457b8a9514ce35ac33a830303ca1b0c1ad88cd111a21fc45389311696386a711c4a105361e2c59891b5073e36562fe8d949c3b200c17f86d907222e441f186a10bd601ac033871b07da051c88087850922359c2ce8dd3037d386e1018e5d04720cec2c4842d111d36564018a87138242f433a8e1b175e2b4c71284ad0d82241c85f8cc7124a0bfc36c872301ba1a4a598c29b094210c41bd834d069e4854034806b0e322cc48578d9521421b645c88f149c3728d454e8a5507d30c0c64a8907121e304c42e83e892132424698429b8f1a0a6a6f1cb0d08ea378a709c30f1025378e57f8ac3161a29bc51d8a9c9b53165c2874ce19ace36346708a148a8f07543f6911f1556151c4ae4d7d9d960a12643c4cb238131f6320844b0fa1151e32087d08337068c2a3819a96df) (ReplayFast.packedGroup 6 0xd4464083810f2527e61bf8e1c934b20142e689b307522692128c6d71a9209441f987830f0a0b6c4fbcedd16fe0f02286c7330a1a11624ecc6d71a9209441f9873b0f0526ee33e86ee93732b8c5628a9f1512295c2a4c3df112514c657089c1161a28d45618a9d150e29542988c6707ba0f6c4538bab0a91159e1818db28a632b0c20d853088f71654314878308f619ba2b1ce3f003a2cec7e18a11142a15b406c80bd06ba0114181820518ed060664b85670302263c4918b7b0ac6412a4dac725030125265808ae315aa2a2426289488acf29e45668a8f159e159c53049a999be18b41f6442190021b645c9880d009d0ef61de8b0115c62b542108b06877b27d432c84ad1fb6395c8e283bd12e526865708aff161a2b4c23a8cc69297255c4ac89730fba1f047ed91cd12963ffa4c1c7c313421eb24adc6591cae255c4b94959957a297c53b8abf0ace2a324abc927131d254e5668ac717ae2b3c77b8f811261252e38391d4928f2c0456a8ac5153e2a2453883df1c360c0c71c4911885217443344659956a1f7432c48758c1618a43168a2900223f6443a856d12ba004c00e8b3b1f8641c41d986c3118200c446a867518ba3344302892912e626d23c9ce3f0ada2cec0178a108dcb0c0415182ad0781161643a856d12ba45a47e142998f2614c4372858505322af423c8ab4853332dc5278299147d22f615981f68df32dfc37c479b810a022416d8fcb078e0f0412c814121dd1e4e5488a9d151a2a5c50989d713322a3c5398157098a12b43608fe68dcb26a450f89e7156e29ec7268a488b0b0c0c51f8a791502036426284ad0d821b92298cae1150e224c52a450d85a61e0a217cae3153e2a246498a56885319bc8f785ea87e725747ec801d20e2285471f8f8f14210ef649483bc87db0e4c0dd8a2a87cb0dfc5de8c1b069d0ef657d8c5d159d0a6e44c8ca684f70c0c7d3422982e211a2066c14723b1003614d800d0c76007c5ee87ed1306450c3e84061886e1f42006c29b00c2003400f86390c7a1e2c1d0878d04f6171c40186d7019a00ac666879304522acc5388b0d153e41c471382f70e0a10a46c24229999a08a43ed8aa913762a5453383f30e76389c17b80dc84f71e341d0878b0536003400f863d0c72018406681f9199a1e4c67a827b15662be45388b0d153e0d6c72d427b99ea08a43ed8aa9152a299c5658e3506b638e2114ccf5153a29bc33a835b1d9e458a0fcc803072200ac17f86d90b962e0402788bc819b200c1bd829f019a359c83540f7817a0caa066c2f708720f92006c0610536003428681f90b8e08a431c863d0f1a200c5d786d7009a033407b801304f610cc17b83c120920fb44a38556819b18f431c8019029200447ea85010b6a0332114c29b03f2171c0068061175e31420fcc5850f161434006839f00c20a6c298860b0c7218f440183a10f1a066c4dd81f9045210bc661843305ee24441718b810f360cdc82483bd0a5617b2488c72305b60f041e48957129510be25a8953122107e64dd839f0336004c21982f704f60f041e483ed03f236445c086bf085e255e3ed8b0114e22a7c6c28d1e885f325c8828b3112ce25844938ba721ae12b4217495390060524008850108660bdc1f783c705b62e043cc879b0b76123c07681be9297441448acbe10f7d24464a9894b122225444ac891512b6255c3ed86c51ad514c6006853092932a7c50083031c8524864dc89f7145e2cda3abc041007a16fa2c2c00d00c20a6c49085c7175e314431c863d129216143ab8bea928f07e46c849218a1a0034030829b0a6218e431e89490b0a1e3428287578026199e2198dfe8a0b27e42e585048b0b18f431c8bed08660042282c9111296256c4ab89210a0a251a298cd0d053514363c6829b00c20e4429886390c7a14341c8802b05fe1b642e5804f04ba097c60d8d6705ae08447e883c08a630a6c0068d0d053601841c8850d8b8e21aa066c0af07de033203ec35d194500363c6806108620a6c1bd897d01f60d346f4800d0c7201f48cd400d80c210c41bd834d053625f407d8de90bd634ac00687d9091e122c17b90490eae359a006c00d00c210c43c5837b053637a44be80fb0a1a12e41a682f1192e17ac69581fb1006123c24582f7079241246b38b310a4e163c4b38927126614c45668c3b131d14c629885b30b0a1c8c61c86a48a631e8c2db86bf162514362e389d91e52398400942f1a42a068e03586a080fb0b4416b83c71a56200c247400d853601841bd897d01f610c44f2834d16ee38747ca8d67001a14c42f34061853601f400f860b0f1a1e2c28681a30b9607d41d0863d00c2325c17889bf0ccd0bc60fa8961174e0bc2333cb23161901860fa806114d22bfa030c1f500c225c4178cc7b220901860fa8963116a42dc38291951eca0bc4621915b0cce09840304a69961a2ac454e89fd8cea1a7a286c78b03ea1e3403e850d0f250a7e0798381053d14363c581f50f1a0e8414d807d003e18f431c860b06fe27f410b834d0a1a0d44079910519da31e44df450d881e27f40fa850d220a33b453490f493fb115c8cd476985ea19fe10b825c8a1b03cc14fc7691bd108ae57f86750a19068e0fa910519da17f4729407d853601f43c583a10f1a07d40d1829f0c7218f42a089fd0c1608aa2a0cb6f161908ae370839f04562b0c7f88540853f)) (q (ReplayFast.packedGroup 6 0x254633b8b049297013428749498daa095a4a3c35b153524567c285e70bd614bc09d8b6322dd13be1b9834e821b12ec277810c92230bec0f7825e90eb21d454348d585f6097c159877e828b05142f542b79d5e16fa121c2f9090e090c15b48c18a46315a45fc7531e8121d65589127158521b60d78cca8fa72c0c3838b088f37179c29d85eb00d23fba3c9c73d16d11dae226904c8e970d9451e46a1867a302483f42f18d960bc22c2c659003e17ba2bcc74b1e8115b610d837f0a93117c68c4547803e127c018442f8e961c0a1e3c0b3078e1fb463e43c78166007436587ed03aa447c178c73d20750a8e224904c85331d4c04084d70d650946214913282bb22a463740b3853202cc316801d0d960bc431e8b910326051c042901f02ba1cd48e48f3882bb007417880b3010a0a64316863d028e064c3658b91203e0a8c3c686590f16182c282815d052e0f1c39183a10792075c35c84e7175e10bc12889150fb62b6454a8c9314991416042856285471b2c00d82250d6a1cd42b140b3803a0a643658659016607e6625801281670bc400e86cb10060a6432c80310166192c2d787a306f613740fc84e307c61e342b686a10a0902ce32c80b30026151a059c74105ee31042ab866301650a16151828485e30a6400e86cb0f161964178801b1896004c0a38193052e47243c6842919190bc600e82990d9619643c5878d0b0a1cd466e8485215e05042a4857905e214dc6df47339586106c54e46f98b4a2a422a4c3e30a9240ea2c2c01d0532161404281470326158a2c2c6cb0f1a19643c583e30b0a0bc400886a19e7a2e1a2c2c6cb0cb20f8c00c80150b0a1d0479e82d5100227dc3be46598afe160c35945858c96420401845798322064c436456d8c96418c01845639afa0f1a2a4c74b04fe1c0c5c385370081151e3168a2900220bc216ac2d505a21ad22a0c4e51afd14c61d488050b9a144c4d9804c8a13249c34c83211129121613c871b0df9118e8408d7e885301a46bd43f384ea0f121f2c7af15390f8e0188c1b16d61ad21dec6ed23ae1f0214cc01d0d960a641bac01f0bcd0d1e85e8af715c22b0c54e8a1d0b490a6600e86cb0532312c5ee801285332d3c00e86cb05310bc601f80410d710a662f385eb028e00c424f804084a342f45708a9d14aa324c543421f802a004c3ab41a395aa2a24538802f14ad060683e89d482bb1ad410f81d723a640ea066cabf13e209c2018c6b91f961aca00fc57d0af21aca00ec00d0062118c3f7862b1ac2007c774844908961e2c1d0878d16fa151c88f8bfb07be2ce4670801500223f0c00e895106060d64517870712fe15b2064c1a90fa500762258449081e28445558ce11fb200742a48e3e806300341d080310192189c00f4031801a00c431385c31d4200c40068627206900c63c6800d006203340ae860b0c5218b41ba83a1030210cc00e8fc3142a2cec0cdc4c51c7506061cf878d07421e2c21088bf03361e4c6ff818082bb00c40068551006203341cf878d07421e2c006815d0076066c4d4818107c61a8438d82f1220210d42b141819876325c4a48181136a29ac6e8827082bb00c43c6842100190336006880508620dec4be834d02ba0334314862d2335057616b82d1078e123c0dd89aa819b0dec218800d0b0a0d1c1d440318f1a1e2c0068801006218a4316815d019a173436b859b0f463d9c0d18397023a0afa0d1c6d70a1a276412840cd82ba0034018862d0c52182c1cf878d07421e2c06688751876066c2a089f512b637fc880840f0e0a2d8c4c183c90a1103360ae800d006218b4314860b10021e343c5864f0db228bc02783f305ea068c066850d215a1ccc2cc8259090a0acc39040cd85ea1b643c6878b0f36033476e848483470bd402785df1bfe440413f840f0a1a42b45b185311372161c12e902306ae0f2414c415d801a00c4314880102ba173436b859b0f4641547b3415d801a00c4314862d0346182c3c585df10ea30ec51d8443192e26841de8b0115c628e456a8b0718ba37240ae8906877b1e2c61d8c9713421e341d089f518760ef44ab89730f7e0f941ab8381136a09c21f2c34d03f623521dec76b1599068e4fc83e480630e7c3c683a10f1600340d18bc3006210a461d819b21f219644ac8957095a252c3ee83df1fe20ef48e287bd21ed10a6018800d1786068c517804f085228bc36c88010bd6051c8f78459215a19b417a8fac885328bc36c88010f1a1e2c2f58147028203341f985951221033617a879b0efa155c37c8720806300345e180310b2a200448840318f160e840d1800d019a10a401884430bd62004460858523de401a460c42918761e2c1d081a3001a03340188443192e0e047308c37069a033c0fd88c116022b8c7148ad4918330ec3c5878d074223044a988d59876325c4ab8967131e248c5bd88d5157a283457d48d5903e1a9426290009183325c57f91511c4900c600a8fd91b1a257400990711ace00447e1856d07be2544460803111aa0d5436181e506ca1c1c2078ec302ad10a600680cd100227e451783e50b2a10a22c2c5eb13560d3a1f2cd8d07c9068e1cf878d0f1600341f181a314021a8413c871b229a2ccc88086fd18aa13a43918c81145628bc0cd894717ba1612517c8010db22032515c3e317ba0fca500c78d001a28ec06680151b1a359c27484b707ca) (q (ReplayFast.packedGroup 6 0x2c62243ce5515da0cbe2f88af685e737b41a8834f0c6618bc60d42a59826233475a832d0612093e40583dd18c9090e34288cc83df0f7c72441b58da615b20cfca91154a3a5455b411388ce11a4173819e8223064407540059036236c2d385a519ca001426840cb84ba096c17c81f680cf012c1c789d9007e0bfc6b686811ace06bc088806705660a9415882430922393c0c78121019640e408986b109fa2352089c50f0eca3622088c04b007e0bfc1c78d6d0d0208540fb403f8f1e00fa074c2ff1ba500fe01f85cf0ba64352054c38f0c2100fe054838f0096049c0748953018a06bc088803f022606d40f7824f03de00fc0548953035e012c1c786d513b200547ea424f8db63d9c2888555122201b20f7c6db0152254c025838f024e03140748111007e06bc08981b50082135c00a8f091ece1f540f7859700d906d62de84d51c1100fe054804b071e049c06286db071e012c17f859304ba1a0428981d309a600fa088c04b1f9a02a44a981af00960e3c09380c5185a03ac08991e3009602a44a981af185a0442089c1ed049e004a088c5bb01d7191c04a864a81d30e3c06381b5127d017e02f806c81531b6c0748113009602a404380f101d6006c7eb40eb82260e3c05481af127e03a4077804b031e1f541978844815303a4089838f009602a44d481111b1a1364269895d002e03ac1168ba28223044c4d480e9071e012c179868104ba07b410b84e901da13542da8756815303a4089838f0096031406381110a0602a4243851109a613546c6810105e619fa281c01b03da2f94009895d09b23f52243c0a909620fec03682f9137103a6089838f00961b544ec80e91b1a136c4d48513018a15dc4b68b97020103a636a838f0096405408980e9031e06bc03f893f09ae031c28985110aaa0fec6c9806c82270e3c025895f0daa40540898087090e0fec28189d48227012c1c7895f0daa276408985c91b1a136c4f083fb13e2252419849f18daa27646c684db189e040400c84b71a4127864af86d50096140c2c649d984320bcc12e49d581d201fc26b8da8890f044c4af86d5071e012c80a8117066226d46c680e9031e01fc24384d71293090435c458d89b6163428745038226257c36a838f009640542588559007a252417f90670a05257e08b838f00960bfc36d8dd30d02074c4dc83fb03da275401e84b100961b6c2cb895f0a1d27561c7804b01d61b6c2cb895f03da143c2ac82ff0efe097416f822c937326d412e8487069608b24dac089010a0bcc12e8c1b090d26a61c7804b127e144c28881b50aaa263e1fd909b00d9257e1c7804b12be03b426c84d501e200f460c8d8c92bf0e3c02582ff04ba1a040e984e91a0a03ac10b8d8d09a62572274c22d01120214274495d807a04044acc1ed0426096a274c4e9003204024a4c0e9035e350a474c3170741230618082cf05a60f0210fc5b901e2087a45dc8750f462004095487586fe0e4445d80b31b9a2b141c58a89153e0e5452b8ab30796224c43a8ae291772bbc3c585f7161921d65448a9f06062b1452b80b315660f2c7478899165631fc0678c0f0255208e4d385a08c5722a40ab428983f61ada04ac0950c56208c14446f7951a291418586f68eeb0d84529471b8e3627843be4289812a18ac14488750ee916462c88d38851321d488f82888a4709844dd428991760254315911710ea0a245e48c0085130a242918ac0851322ec88b887518fa2abc1448a9b06162b7c58188c115fa253c45380950c5604640b68a53036230a423c8ad0918321d44604447888e1f42460c0950c562ee245fc5cf0cd122ee04a862b10ea1d143e647538ea61f3243ac7f3012919060d788ba8513190467b4095812a0a24411c79300391f2624f84e68def2adc55f8b490cee3b3a378c8cf0b510a2657a8dd9012a2d7c1448095222e2f245b0463f92c622d44df8874843f004410f463b83ae0892308cdd30d02074c11644a19066319440984a101be3aaa2eac4cd0c2115e66dc813689df03bc277455f807200d42d489e6894320ec40580df13250f3610a8f00873712b45684289812a0a2400e875316d10a6614c8aa885130a2486a4399916a0f442af429995ee2a545798abb0e0e3a52144c0950e8a2d4a0e0c3cd1669059633b8ce6812b18fc320809502ca0bc400e416599de025604a816503822d12128c03519c907863698578838300743a786410c7e18ec16e82d907c63f1438186d11855059604a81e121a902563788094819b1224247904907f60ad40b3840a812b1d1404a801d0bc22d1204ac63b012a128447490d4812b470c31f863b0c1602544ae8c4b0532006406681650382088c226909683831d147d58aaf15822b7c581867710462a6a0b2cc4b0e8a0bd410c82a902ca263c12c8949073613fc226895905121dfa0b2c74512be07dc17182b30f921df2066c019089205245a882510a01025645f89a9012a11345a888c0812b2abc31d860b073202540668677158205940af8a9a82cb1bdc53d415f98ea294a04ac03b0c761754320863f1ed207040af816500d23d442f68d0b012926a62248b510f2122fe36788be9047104470d8ce70f1212ec45788230d6d268610c90268d7719dc39442a98daa1aea144c2a90511263e10c804b04b1257636683be92b70df4025876892b30bd47394957a1ba2a124a9c38f1af1) (ReplayFast.packedGroup 6 0x7406481b50da6097412c80ad00360f340fc863d04b70254059879d0f3616e2056c01d03ee22f4035825b0b86189c60780ad08c5096e1ab8095016621147d5878b03ea441467689bf132a26244b1879f178d086600e878d019206d4369821504320aaa120c01d0f1a03240da86d305ea090412d82150557007404a80b30f1619645e6908100fe268c5e089530d66330c06785e70b861c8c28b81f519da26fc4b3896910ae250c5b887d684830254059801d0f1a03240da88450da61e2c12090270e461d9c3d185c303ea44146768b85137d03263c6801d0da60254059878b164e013c06481ef86fe086c7538c4d17520aac0fb40c9819229dc5448a75147e34a453d87f914e5032642280c91566295c5868273074e2a7a064c7770ada3eac59d80c903de02f43438d970a0507be4e58a07131a2944523815703de19dc38384ad0a111a1e1ef80bd1d1e3e3c281883d15ba1a1c5524b3b951a3d3c37b456d903615b43ee83d7148a224c5464b27803a0254059878b18fe2c9c0fa85cd036a2cec422877706ae1f7437b4b278f161e3463f801d0da602540598b270b9a20042cd87a31902293c31686688eef1ddc52a4c818d6a09143c14b2799da26fc4b38961174e2c9c33b88950bfa0c5263fc01d0da6025445d85cd22091dde4a88ab115c22b0c3fc8a9c8cb3005c63f89a320c619643bb4c7f8c7a05123bbc01f0eed17964a88ab10bca2a1a63ec4e30d651d4e3e887510ea631e622589a28c6318c43e64a59805e299a3a5ca59148a1d2c51f4a5994b20da41b38a5e94b329dc1b58a588c87190c5ae4c77a1062ae25f8ca4b15ce2b2453e8a9317e229920d4c1a91e9e29da634d0b51585147628e904498bf0b6473187c9085d316e182889698af10945d14c51903a28f2627c11706a5312e2088ba29887120c0d78ba522152b6e5528a7b156e298c0208ada98832a4c61dcac914ca29f45418a4a98732d2c5bc49e194ee297c550830513c12fde5fb8b5118b627d261bca45005e29da616cab9082a2a9a057c0af00fd30ae6948677157e3a3c52849899f562a3454a8a8b0fbe26225a8cb5117922d8237bc6f715410a2625d828881eb1f3c0c987cc81d7268c075874516d100f607a803c985310948904c2585be0b443be4c238b8e1b4426e8de7183f160c4a94c198fa211044d14c178376201c2484c0985ee10fc247447d88fa268a602c70714d5300617b90a28c6b30bc659863497db06ec5f5c5cf0ce5093e00787e5049e0cb25f2c3ff17c71ffc3d946358c6a268a5f0ca7b1b4a184c04a8a8897bb03641b18c95193237725ecc19301d52f2631a8bc897af160c0754bc98c6e268a5dec57f0322268a378c6f1112d152610d86cf0a912eee0da8b0a97730df48434ba9803616025d2c7390e76268a2a5cf371b7d0f763f28329001e0cb418483dd1dc50a961b281e50d8619d44928c13177e1a5c3f2854b09520a925c9c18503060d524eac08713a927a64f48ab919a62a4a452c35b06062efc4528b468deb1c5c37a873b0e722e4c4d14ba386163b3c6d04aef8bee2bba5c9c185032643b43ac8486970f1bf42be870096ef1bf438185530a712dbe2b38b2896d71f343e78cfb16b7064c4d1433988860ce25a7c0870112115a22cc3c50782062c22c4b45889611244d1407d860601f2274cd4709d12cee3ec8e329227201c4894b39888210fc4d1447388e6418259bc4e3166716dc31789538b76254c2db4b2f8cb200c2591c0890e923e0a57dc55320622bea589c43507812c1e21a89a2810716fc2dc84dd0bb902063678ba480ff01fc041808113452bee37a86b295f31cd438c877f0a9e1bea571ce711f152b3638c85990ef52af6824843509192aae46b8bf4952f086c3678bf4950702f40f2835b0606328c5d483e695030e4c2e587a294f317dc5754a4f8e82293a534c66f0cda166c2ed4a4f8e7e268a51dc32322962c5a515c59b19f126a62e7804b135128a656280951571191632286431345289601a80371f22275a166c7bf059a1f0a50ec38f17b12856443880f026609ba508c657141b268c31a8fde870f0e1c500c8050f4527e6175846493ef3a3c13d8a8c93eb113c4d149f19572273453249e1862e07945f78e9a93b30aec3e785830fa127560448458937312b4523410795462b1c5238107151d1aa65ce872f0ad61aa24d4c59b202d268e008911692bf0bfc36d8d2483031b3c4d14041860a414200acf250c363782009c6d9177500460098015002201044af86cb0301257e0098015002200747968a24879f17341e7495d88360d6418181ee879f1b5c60f42af97020f3c15740ed81e203b40fc803c92a716d40c880309293171c26e86d10b6e196401881910b7523ae4758d9a927f308c48c80f120cd236e7b38d9d0cd11c9e28e87270dd9235640285cd13651676309860d153e025454943cf8b3a01ac18041c1879e07020cfcadd0e0e067a430c40f078221122bbc4e720ae02242bb48459b9a310c88a481b95421f7455847d59b2e2a723abcd8516191a16576870715d119fe4f48ad68c9712b456946478b321f12308ca9308362ae22bbc73f055d15b657087dd156d155616a8c408a1f18cc60241ab81de06ac063812089b30c0c1e584d88a0733648c3886089d33b2c66b83c289b3305c63444d59a2a44543e044d38d960ea2268c4bf0986)))) (q (q (ReplayFast.packedGroup 6 0x283652789a305ee1df2250c4e309ca1282121c30d048527861be89e0941316ec2db80f1165d28067a689a281db138c27280ec93cb293c3bf49e181e62f3a474c8e90fa5276e3838af2933b3c7c5eb8c2e92a7173c75240978c46025a486c70715b923a6474899d180a24344a9870509be0d6c3ea87d31006276c3658d05149e1dec80486b30ae6268a4edc99d0fa6276600e89bf8bee1a124d0c707159d2676486895312a229bc4c48a8722a21f4c5d78ad30d8e192c5bc892b16962ecc2d0831b1119262647487d292db10e421d89a2921b25b4537890d158525b66028707157e24361b2890c92a725b44658953180925b65378a5512a70da4486c3a10fa5232e3838a509177201c1fd848b091206e417e806c803300640c480168033465c0c480188e5f108c8ed8bc884032e74397820088bf117c1a6489d82ae2aba179c5c505e5223e3978ba08af71fd439b87cf0f9a1bec2bd8b3890371cd45fa871b11ad1fc636782ff1ea61dfc4038e588f3f1ec43cf47678376201c50e42f386f20bca3a7c71310651d365cb84dd183e2c72354c4dd0d511c9e21c91bc8d63166c4038555149e309a2c0c37b14010e362bd8bd882bb063c07f415782ae193c3c5919482af1e340ab40b581a602d42d08fb50215055e39386cb14ea2aa4393899d142e276c1c68aa50b863f4c3c58b3715662ac42fb8aa70c4e303c2a080cf074e2a842c08a8b108a0d640ae81568b031c9c250c0f901f607e21d3c6270b8620148cc866c871b0e9c25085d10b022a843a68a75148602f40278aa30b461c9c5458fab06ba03643ce838d019612b40fd8cb48b0312842e88a09148629d42fb8aa7012a1d3c55944a1874e168c53a8727133a285c4ed878b156217dc3038605154e025455986b11542206c3a68a8b108a3eac3f8835902ae0a7c0fd81c5107a22a449486b50b023d24391849309421f046ef82948e9f3e3c3b346b1875220143d1839107190e9e39383a715420ea446a874e874f1e2c558874d0bee2a9c04a8ab30d62117453a8727133a285c4ed8a8b108a3eac1ac83a7053e37e40fd81db14861ad439187c1046229741ca8b0e8fe32acc545899d142e276c5508845074d1c9e00e872688a306ec1bc848e81eb2fdc39b8717168243d407a84508faf086c1aa47a18ade0b0441d479f85fe166c36d895f0f0a04143cdc9130372160c4c3848d05c2268a3bbc41f1a1d18d63f7837b0c6a10f462482df06991d9e545874d8f162ac42fb8aa7003a06d43a688010d961d3c1c085d10f451d3e3658801074201341c683cf0b9a166c15f84db0cd215540c3890c8e9b464c6e2464987020a642e580f31bd200742dd8ded0afe064c324474b861202dc194456d8ada3f8c399cbc90fa11c9e553878b0bee2ac2143ccc90d9e2f7c4ec82868d6311746e1881a8d53170459946a18b8a37b2089c36b022508fe360823e8d0f1d2c4f043a786b20e9a1a3c7b5068d196618186a08b0b168c2c246578d3a360a26cc35909b118fe1818eb885931e2c16445058cfa1c9a0a6c095117504f60a1850480ff04f403f4143828601fa07cc0f900fd030e061807e818b031403f4149829201fa04ec09d00fd006600c814c802f005c0a640ff802e03fa080c017020118ae52585f714a917a62fb8a648bcb2bb454e914714aa3cbc57045b58e662c32008c7f10cae1f343e8874d088200422cec0b1019e049a2c2ca5b230a169c62e80d9148d15b67f1844f1419144e3f787d10f9e1d3c5e445098c362a4420d8ab68a0714d4591413f827e01fa231c5b90b7e170425a43e58b822f4a179c0f305e5098e33e894f04c50f36361820510fe229c498897104723cd410186a9111d0e9e3158e1086eb0d7c18181e5053d0a6e18181e5104e0a6a155c30303ca232a14fc15707be227214cc3810b9637b4588829f13ca0a6214fc5cb162213946f68193053d0a6684085b508a90a1e0c983e284bb1a7400e42419c0e1a6a065cba90195086652786b6835322f40fb806b1329067e0d48a4114e60d9c546414b952a167454841458b26144a059c01d015a067c059872313420512059c01d0da602b40cf814b012a06d43c680c901661e2c5178240828b1b4c0a58095184e1ad4359821509ae01fc0a2862d1685067e00e86d3043226844b680950166007436980c904ba268c143878d0f1602545e68585025a067a143c6d30c520dd212ec0ad145e025400e80ad049a086406486d301661e2c0fa878d220a09743058c7b12e2258c4df83e512a21a7c558425d810e025435984e7093e067c09685e8833f07d48828845053218fc4b88c7b00b2067c85e4219819202b400e809501661e2c3918a2f0f1a293c10c8241049b172c07887a0848307d488284d512e2258c4df85e484330e540778bce83b3189c59b8c0f0a821e6a064c0ad0192172c015414b98462e5a064c0ad003a1b4c1d480950166200c17f8b910bce17ac7a68c310296268c0c58a1c815b007436980950f1a02b41c8880305fe3d3406481d911aa2e442f585e71a5630c4247818b1345076601584210bad032600e8f4d036a0bfc401802b0da6170c2e38bcd009e268c5c080130c7a1ac489a85ea815b00740648219015a379c82c863d149d02b600e878d019206d436980ad05ea0aac056804f0482093417a809501660bec143821903b102b602782190f1a) (q (ReplayFast.packedGroup 6 0x44424c8a48820f07c455a8a2f020d113e0ab8675222511263f7844883ab1fbc2b18fab03aa3dec0ab44498f9a31245e44447888e1fbc2f087cc888f1fbc3e741d58fde111a023c78d008e07543f78449089a113c5e48751134511260238d510892055c0ea85d10b861fbc3c583a10f3216142f4851306ba11f22f4c5c30ea62b822c2c095152617dc7dd45138ba2025452585f70f16295223ecfab081e03645a485e9114e22b46948c13119e32542d4860b09761d4401884410dee0f2c61540478b8602540238ad70bee36b2131c675095a2ed462d404783aa011c226844f13462f243f78b5c81270f2c4494047812a1e2c02382631525011e32785c30ba217340ea840f0892055c3dc80470cea0c2c23e85131649011e3c58095114e237c48389310b0a182c5fd8733008e291c5478c670741011e74085850cea131436085a90596024c5c7867f02fa20fc2a2882d008e098e2fb8a9c808f1314185826318e2011a3dcc78b012a42a2289cbfb0c16161223ec907089225540ab444983aa1fbc224844b08f907560ea85128e672b3c5288cb1153117a63c486f1115e12ec69b45138a2602543c585e9160a1a1e2fb8ae88bd31ee404a85e915ce1e2c2fb8afe8c6b02f452545e98faa19f43f785d10b9a20242f4822f02ae17443c683a10c6a010434345e98f1617342e8804f0fde025446585e90db21da439945e98f1617a2465c37f0bd317a453748098cfa3b9434e8897119e357c2c247d58b86025456b85f70fa907563f781d50e651f562e18dac8f731fbc3cbd04d0e651d4e2e180950bee2b5a151c75305462f22386c7db12ce25cc6ab870c83df1e340f7479398f21f423b5c01d1ca91c5636b859b0b9a1e143d18427884e236a093c04b12b2166c2e787150a2a126c06291cf024d1d5e3198fc885971a9c16586a28453107c114472780d2166475e444783aa2f2422340158f4a1f4c00a89d88a0f235421044e18b92012c4ad8c9b035e37b46ce89a289bf201c17f846b8b3611aa118c59515150766361830303ca0c9444f8899126a2cac65087b9168d04461818bef04f500563d387a50fa61b2c27081110a0e005446583a914b900563d280150faa1f4c3c684df06061c9c4b9883d09c202cc4748c0503ca328a088c7270f4a1f4c27080b3180a076439e8757002a1f54088823109bd1c9e27087a5002a1f540ec873d0eae1c8c3e98b210aeb0f1c0ab44e18f4a26fa0ecc7a50fa60764400876a83b31e943e981d902ae0f1c4df41d98f4a1f4c36587050efa0b9400a87d509c21d5c212857513b61e3426f83d703b2232c1d485070d6a1f740fd898a83b31e943e9878d09be0f5c1cf86cb002a1f54449890d0bee170c0ec86848aeb1e9439387d289c31e943e986cb0e0a1fb43bd84e113b615d455347278f260e822bac7ed0ea615d45b544e18f4a1f4c36587050fda1df416a84e08c6f1fcc2b1ccfb09c32f243e642f18c6e290a157ca4f0d66139450042718b26268a00ac7a50fa60bc41bd872705e20abc4d0801509da1c143c686cb06f6200c3bd87a30d6615cc4d182711a0a175a178c7a505e21f4a250c57f20250bc63d284a105e2268400a878d0d96137c27090091346158c0ab898914e5158e27086cb1342005427682af09421e5c80489a300361c1422286cb20121b942b1877d03122e7a3cbc6cb09ce1aca270c6cb13421acc3c686cb09420abc3d282f1002a13b427085771002276c53985f302ae0f1c34244a1934200b2178c70505e228fa157c80915421e941578c6d06aa2a9425042af9542202407d83550d5e086c1a7808509ca268400a84ed147e0dec2878797055d20265548aa120d21e942728ab31346113c22289a1002a13b4587821b163a276c1578aa710112c7607d87a50a1e1f4a587c9a10d692ace4d082230d6a2aa63d28aa4954f1e340ab879309bd2a9636587d2954718bc31989a2954326843d28dc70fa51ade367821b0d6d26863b58a3f0f1a137c5278015036a2626276803b131203bc2e88381036204a2138c6cb0f4a10841d4870711d209c24c4cc05005e232a00ac9a1002a13fe39f8fc0802b268427f801509ae28fc3b583cf15420132088c7a5131100564d087a5022200543e98aa190020e047204015802a1b344ed8a3f0f1a0e0426f834f0f260f8c2228156947f1e943e94111934204443b5c5fd13b5044627f804d0e0a1e942cd81110fa630742e6880113463b640c390a5096d04463d28bc30fa5005651f87a50d9a1c1400a84db09ae2a844d587d3022230742e6859b10022ef433441118f4a276c08885eb0ed52a8607781f9239d00560678a3f121a1e9427f86cd154203bc0c18191009a1acc391873d0eae2a8c55289db0fb60052552c3cf100e29a2551c7a5019e243455183cf0fa52a8e3d287570a0e1f7400ac0150d0a29743e94aa1949e362251fc6cd09ba323c55080fb147d2a863d284dd0b76171c3e944ff8f4a1c1427f837f0fa513fe10d903d0d9a34645e7818f1346293c1698769055213fc3bf4a8b8fea447253dc63d0c72268a53ac77d1ae21d523c9c7a50ed61e4c18b864f0f4a025453947938f4a17dc05986848ed717cc34242f18d961fb43b5873d0f262f7c3bd844f0aea0bc2539c9db19521d5a52ec0950f1a0f1c059805b02ad296e4038a4f1df62832521c441205d28fe5278c7d01f1) (ReplayFast.packedGroup 6 0x79406e40cd8202033209bc3bf1c59040606480dd060a079453686cf101103362ca880701ba076c0648c1307ae1e941828317073e294c05e8e6b0b5e0c9c5368a9b06ae0bfc12f82570f0a013c10d80cd069629e41f2802881bb2044064830507ae304c671832b026e2c2c4fd87a52192427c3ec802306ae22d44928317073e09bc54d8d1706b60d740a980a114da294c17f81bb091e35dc06e816b119a3ad42fb86790af1037652981bb05fe123c60b80b11346306c1708dd301ba19dc33a810116062bf477381810d9e283404085c509ce006c45e40dd94a6374c568839b16f21a6435f80dc820319dc33a8b0315fa06043678a0d010203b415a810103ed09be18280c910220f5c6098ce3065602c409b87a52192427c3ec835704de29b41b48a53037630042a680ef09d6268a2a6c121024a173c01d44eb8192204460983d70f4a04dc864909f19c609bc536836914a61f642ca81bb0cde18a453c445183761142137c0c9060a0f5c609832b04de02f4529436d85fe25b424780cd0366137c4d1804f0ed109be0648811026e427c17f822f06660c141eb8c1319c60cac4fd845d0f4a43243ec8023116a2494081826f03760db4207896d1162438c22880a10d7e1b6c77c8b7915a111462ca8d710f0635cc3ac426f85fe073e403845082ef2e9437e4137860a258c7d180150dc2304c1eb832b12c60f5c0ad8fa30a9a008c26c88b5060a3adc75a8819106e2194445826f0bee258c3038fa3116a0c1405b88cd026e05dc8ad90e309d6073a43ac9631f4620b6182868911990336244892f0199204604a80c914f120266d38afc8d3727ec4de8b1885ab1dec3be86b50d6616542cd82d51da20892343c7cf0f9a10fc5e445d38fe620220a6c6d910ea1e8a064c0c9029a2bbc3d28047090d05360648c1307ae02540d1801d0da6053404a81a3016607843698bbb0e6a337454f84a104f641c452b8dbf122a174c29b8b8289d701d409b40c9905a200c343801d12c61b2c408882d11b61f6c34d8a670056032417f873519ba1df43c184a109fa13aa34dcc13124a0f5c18281e51cd629345d78acb16361b1c3d3869a91b70f5c3d2839f1f462cc43828512902320b44028687003a13646098bab124a0c1418b88110d960ea43d185cd11b626344e589b9148e108451e86050b42233430386c71c1602dc77948db98262044402830507ae1b2c3d185cd17560c5c05e8e6b0842232e7068a6090230d5c1c88393102120b6343801d0c56304c5d583d70f4a0c1463486cb100220743d18357064e274405e8a5f145e291240ec5cd0ba22ad440e8a448d0f18ac3d28c770f4a1a1c243481187ae0c1419389d11be11a1e4088805060a0e7c36588cd0cee1a1c39a8cdd10361c0c566903090231e9485483051b4d18ae45a896316ce1054382915b04c2005422e8c1307ae0c142fe8e8f0bee18ac24c801c8c57304c3d289f115ca28bc315480d9472011c5134809996628423f7c6cf1ea5136660985fd0bee289c5118a31003a136405880bd140e17446098a2f141627444e6835706b628645098f211022160226cc01d011e0f5c182832706561fbc50381e514161b4c0da880d0752284c3ec84d914311fbe00e83690b5e282c3eac1b514250cc604a89ea83e707cc19843bf8d9e0efa3d7c0f306aa088c3d789a28f7346f48d9834e8f5f17143ab479992da3cea37bc01b0ded1e4e158816900d914263df85090f811d3e1018731083a3df21c3c5cd070d142628486108e671b2c5fa444988921bf20d1c1a302550f3e3628c0d1ca1068e53888010e661d4c1d081e50d961e8c1ab83cf04e630fc3c6878b161a2b5451c89c51406068c48d8381075202dc05f8a9f158a0c0c1ef8fb1193a227c33c867b1696204c70586050e9d1d4e3c58b0d003a2bba399c3cf0ba21e340d1472781e2143a358c1b315790f3e36b85691602173408e8387075216041e78a888ad31b442e6811d22ca1ac21e7ca57009a2a7c53883cf097615a2380c7d9100a016a37bc6fd0e0215f429c44b78782126e222844313450afe2e68c610a29047636b88010b3612dc08e806b0ab21f1208ec4b70936173436b88010f460afc08e8be7079d12de24d85cd0dae20043d1859b1db20474339449b8b36200436b85cd009a0f3c28a849b0e4e12da36ec303104d035e06b80d3163119fe3e78e670f9917a605e84068bc31ddc5c58f8c8b67107c0cc907e8b5f0f5c13d458592da46f44d140ad8b86395400685cb0b8e1b2c0568bf50e6a33742c285af0b66245482e40ad8b86467472a878d0b8e172c05683c702ae44b42fe8a4d14ce0c5453f836907ae3a322c2ce550f1a02b41e381570f4a441489687af00b61f6c8728a4d1506299a056ce55015a00322b1c6d303c21cd45e68a7b122a268a056c6d31e9a2f340568a7b13461cd448a45139036126639a86fc88fb1cec37e444f8c1a184c51444499e7a40643bf42a38fd20a8a223cbc90f25041e181841b1cca2c7a023c107088e1fbc3e8810705c2011c3f78743155a268a223c745179107c61e483d70782055a0eac2e12281041e3c687ef0ac6025422381d508921e2c1d08fd316fa1f3c3e6860b179210fc08381f10cea42a20f8c43f012a055c413889903e217dc4f841f18fde1b745154107812a055c1eb80470fde42a433a88cd114e041c2278a9115b6))) (q (ReplayFast.packedGroup 6 0x1e2c2f989fe82f700e401b81a313d600d430d85ad121624d40bd86750d5505ee0bd81870b461a7439188010d821b0c4f189cf0b9a166c51787a3084e1e0a0d1c25d13f5061e01b80390d7e207c49b88cf1d01060633a86bf0dae1b644f189cf03ca2de20bdc037006a00e433a8eda82ab0c347094139969e115c1708c5e82572f8453f40c3850209e40a181390a5a01b2049c085010e12dc22c40298e2e1e2c3fe878f150a024c06180290f65024e3fe87170f66024c39a87170df61fc401d878b14da1bf456887fd0f1e2a141f88b3d0802100c46b852d0a52153c3c086bd05ee11fc241802f09ce0a0c4d18a531f2603c409040c38f162b443fe87170f661e2c2568afd0cea1e3c54283f1155e0c1409580c305fe209c5368923194904ae3c58b3d043a16646e040c380a61e2c1f88aaf167a08746fd87170f1e2a14182853d07922bf436084ad0cea1b844de89fb0256442c58587231b76209c3c48931124622e444786a30d4a1a5c25f81c503ce373c50a8323076100a659e87170f16165c0498afd005229b436d8eee81271cd404940298f1604ac58583f1155e0c1406181e50d8600a44d7412b8e2e15ea014c1e501861e2c59e83f1155e0c1429e83c90dc200a456f882711320c944a38b3d0b2e1e2c1f88aaf060a0f2438b8e6b0656294c05885c9188637ca014c0530f162abc36181e50d3a0c144de87a50b46225401488271b7622dc6fd89231132241c498861b02561a547238e6b0656080c2c48def016e0a4c2d383af02f60942095c30306b607944138899193d03ae36d8f5281271ff404940c38ffa1e2c62986750cee2bf458180938d9a1c5c7a9812a80ab024c02a83910da61cd4435880319ba0bfc27e8782812701543c686d30e6a200c66e82ff08422e042b98782811f108400940558da633743c58055036a1e341d080cd0da6023c0cf80c317ea07ec04983c701d605362da85e481d703ac63b8303033e1f741ef8fa1114e258c60988cd1d0a1eb2075c5f71525024e0ab884519ea03ac5618a9d14aa024c57040eb80a603244538fb3144a2a344cc8df91481030e27184e503c2268c3698bf5042a158c3c584770a1e121a047c4bb036a01540f086d3072a1cd435a81fb042a28bc0478c7d20c6172c12680f10b7206340c380af0252030c1238c6315f240c2047c78b019a0d1c85a83a10116229c4838fa102961be2045c3a10192055c1e38e5480af14241e384d480ab1b4c3a387ed0cfd01263e887cd08961d0c075402180a60084701804880a7053451a8a3100ae28c40298a0b01161e3402a814d146a068c2838a1880ab022c0aa8a31144e1f6c02a408b9462022c3c68a0e8117014c5058a310faa022c50c8181143e053451a815500a6282c51886d3011e288c1e38a1701920f5c21289711126208450383a9144d023e0a685f71469022e0aa8181143e053451a8a31011e106c1ac907f118a230c3158ba7142e022c0e9418182aa28c40298a0b0302289c2e181b514261e34507814d146a1ed404785f71446303c1e380cf074e211450c83590cb106060a685fd1469055651c8a3100a6282c36987ed021d0406403848d0f0606cc2ca89a281d306c433940918fe618dc67d8743088d02363cf84de80ff0e3c074407380fe01b2038c62f1e5101be2cc880718122f243374053946201540298057803a0602029ca3100a601563c58a3480a7040450780530bfa289a029c05500e6015c038805300de0244490870703ee05540468a1883ef055450c8369140e17f42698a26821f1cf433f408d8d96023404783a9140e02f4087885509b217dc50b81d3878e288a0aac3df06ca05540d1c7e10fba20320aacf4b08dd054e1788a4f0d0d0246518878d012104063c68a308123068c0a98a0f0e6a053451a8101045e2fd479e81fb03ae08940aa81d314320f7c04841d3829a28d40808bf503f6055443f84d9142e10c483c8a31078e0dec401897d03531c3c00c409191022324048808f06ca11bc23287d90fba103c3e78a388347054c153810117ea235c0a68a3514620f1c0c0c5f71445054e39a8a0f029a28d40808153030204dc0aa418187920244047887f110213644648a17176e2cb420783ef14320d94232415382021cd4507814d146a054c0fd815510fe136450b83c516e61bf45b1814115f505560f28091011a08dc11d836506d21b1c50c8a31140e2ebc50d415382022fd20a6c78b146104de0fd8bf482571cd438b86fd0df61df43bd871b059e153c83b830082031b2c51840dd870a305a066c0dd0256173406640dd83461d4c139812b0f162c34517878d1776295c5448421153e0c0c1ae8ac507be3b4a066c12b034620040a640138722200c17f86d900261e3412f81d3035102864b180c91022028484f81f68143204406487a5019a04043ec90c9030222d406481bb14da287420790e3071e0bfc60b80dd02aa028206ec8b5081e456c13090e3019203740ed82ff060a04cc4668aeb0cee314c09b8b0308f61bf412b8c1b056a152a050c0a101ba03244fd84d91756208a050c0dd116a03240dd8a6d143a103c8ad828f21c6009426c830502a602844fd86051de223320fbcfa3105a0372080c87501b903360648dab030203245298101019a1e9418b839f14da09bc54d835d03ed09be403837706d907de0648a5318260f5c1828c588303) (q (ReplayFast.packedGroup 6 0xdd42258ae510021214172863515ce1b2c23b82d48c6b1e3453e80ad14ca0624549835b0606112c572858b03ca19d41028239119a21fa242d0f30b2a166435889a28313112c572858b100202b4532878d14fa18946fd8aed019a06a455c87dd1f321c140c4844508862e944d18595090a08da0c4c8011a5e0f041e1827904fe2304315822706aa06245d28bf9134518ae36587350ef906a61bd897d086206a483c4625874237ec3428ae915da112c57280cd015a29942c591e9169625a43128b67157118966fd8aed015a29942258ae50b1647a44918b7b019a18445738cd5190a2a4c0fd837b208518460568a650ad21b2c56483a90b5f00bc525458b815a299436386c3159215a45734375957202b453289ad152618441ba4477900602b44a486cb15023102225cdfb0bfa2bb20f7c78b090d02b66fd844b15ce1b4c2438047019a2bb43c68a2f14fa292c23b80ad0b9a2b5c02781ef08422a4c7c78ab888ef112c573878d14fa121c5178047019a2bb40da802b1526162c55c444b890e011c0668aed135a1b644008a2f0f1a292c53e80bd08962b5c056802b0f462ae41bf84768897121c02380cd15da200436c878d14fa28bc34e85a308962b242e688d50e2a1e8c382837f13d1112e2438047019a2bb45178a4b0f1a29f405e86750c0a26b427684ad0f6e1b04203842118d626143898ab911fa0d9c225447788ee2a4a2c5c9ad0c6a11da1c6c7cf071a1bea105c2f110f2082a2c4c1b12042048a2bdcb3d17c515e660089a28ae71c743d9456384d2099c275455f810e021425a801b04590d262728218815f0d24057444d889a27d22a7cbcd149e40244d143f587ea14022a5c187104d151657a8adf1912183404a8aea8a5b29b47668a9a8a3b0cc41394509895a2de4349829d08dd141e171827282ab29bc3ed8a66806700cc0aa405380a61a6a06bc03300a6035a27ec03300a63cc227ac03300a61c32275c05300661472273c05300661e821e6c03307990dd6029803306e90a7e0298033053d070602981c089b3014c0198a3a849f014c019824e854b00cc02982a489a300cc02984d087bb014c01983dc800b00cc029800489a700cc0298ee288f7014c019882288ef00cc029895c822700cc029811288df014c43943e980a60fa2128c05304a111660298dee874b00cc02983a480a300cc02841eb80a607aa227c0531055112e01980532359111e02980330c49109e019805322a9100602980330a890f9e0198ef887bf00cc0298e2a80cb00cc0298064877f00cc02989a6817300cc02980b8874f014c0198ec4872b014c76b439180a638021c5c053006637520d2c03300a606921c3c03300a636da1b6c033102d00260198008869700cc40a43478066203a19fc03310250cc6019880a864700cc0298b1685e300cc029883e85c7014c019883a859f00cc029883480ef00cc0298076854f014c40c429980a620da02ec05300b90a4e02988328503014c59a427380a63192137c0531bd509760298b54849b2aec2278ab6847b28bc5d7811c847706c440085d102521e8c3b081910ce101ee03d89510c961a5a11bc78120e60c0210ecafd0cea067a0fbc5cf1295067e0cf8afc838b1dbc171415d86a205741a641a38f162a720cfcaaf158229b467f8a9a830f363c557418196162abc57e89fd153505ee0dd85c91d49032e0d780f10249018e3fa864300c5022e0dd895280c735144d140399a0a00de527905a806700cc4fd40358daa13742e48a088067022c01989050abd00ce0bd89f30196278c3688033006a214c01b89df034623541c385cd0752273c4e98581139637445ca40378116279c01b8035030e275c0c089ef0f1a274c1818359067e22b44678035007216ac0318613033d06060c389d70116011c5018181006e3e8445688cf0abd061e22e817b13e6032c4f181a3036a0472065c08b13ce00cc01c80cb139612b40c389ef1d02242c47184f50d8e28bc4e7419f8662280a065c19f06ae13b4081804f011605ec4f9878d13a60d9c1b4835d13be273c4eb86d30436032a0cfc08b13ce06040198035017a042c42989051d01022e3c6821d13be022c4e5819f139e0dac0bd89f31292278c36380370066274c0e2823c833f087404589cb02f627cc01b8033006a1e340da89d313ae067c0fb421d82f627cc4a4808b009e08743c6808e843b273c0bd89f31292278c363808b13961e344e983691d0e071643f8925017a0f9a045c17b13e6022c4a489e3006e00cc01a82990b961e344eb89d3060608544e7835b03890856369858a838b1b1c0f2887c81171e2c3ca89ff02f627cc0e289eb0116273c2b180b2811705ec4f986cb01161b1c3a689e28117200c4ef878d13a6200401b8033047a022c43f41c5900217cc4f741818f1a274a0bdc9fb038a05ec4f381810cea1b0436189e3139e23ec6a485c7136634cc1c583a113ae067c51283031d9d07de1818d94830319d40c041e18f9e1f3487a8644830327ec0e2817b13ce00dc0199201126224e4492888303c207dc4e781811d0e08f41b489df1502272a0fbc1e1240224e4457893711ca27ec0e2817b13ce00cc01c81f71a66270c4f141f786ae0dfc51241e1874227ea0e9c62f0d4107164fd878b100227fc2fe89ee82f727ec0bd8a03008e068e4f781878f1617f44ff417b93f6068c4f5817b13de) (ReplayFast.packedGroup 6 0x1e8c365822a8297248c0a5892a82ab023c03d824c811f0044087864b15a62c344e08a55009e1e3454384b9005e02f42d088f911fe240c5bd8b4b104a06d457f8155045619d436083070612076c0f3831d063208b40fd881f0d4a12fc398808f068e134456188910332107c4fc422d86fe3b820a5c90517663c942ce85a080f7043c56983c702ae1e345438305029629bc8a886c700f62b4c008810f029629bc363878d22a20f1c0ab8a87060a00743258b0d045a2b0c8ae83650796273475f889f116e2d2c1d78e0b04c21c1424c422d803a08b4365810f02961e341d484b8845b0074008810f02961e341e381570972016c3ec81f50d961cd45fa871b2012341411085031345052e00e8a970165043e3c68a9d05ca0f1c0ab830b003a043c11685cb0ba22b4c0a58a6f0d8e00448a8805b00f61f6439a86cb05df206c66e90050e050b96087822d0ba2121a116cad3153a052c5378a5515060e820a5c22d090e089c0a5422d829608b4087864b0b860b941138aec85cb295454e8ae101b200445868f25120e2eac3c6917a829708b452a8a9d0c96052a116c10f0ba208b411dc01d090d08b608785d1042b01540598486821f0044087823b05ca29bc10a8055016608b400c42e58476004454e864b15a61b1c278830303ca0bbc1e38019064a2b0c2f88af700f620043658bf503f60b9203dcb0512a23a2403d42e583ca0d6c1818011161a3c1445388ab124a23344408e0b12a208e438282e50c550c9611d810f0726200c19242ef89e208bc11d810f00222a740ab82ef15860e4c0ab83170e020c9636587a285df0d6c1818ad300222c341e589cd193a22644a88b2b1f6607ec399423b821e08ec537801d049b28bc243423b80222bfc33a8b0d153a192c11782050f1a2a1c85f835b18ad08b6400832e821f192c54e8a55021e052e27880bd06060552087c4f115a62a7452a8a8314de1b4c18180bd02962b0c1b08011161a192c2d088f91656209c0878f048297052c569415595fe19d4749414b80561e345378a83150d04de1ef827280bb017447b412b8326306a087c13712a1012616b863a80232df43f686cb021d0036006815500221ed452e8da2802307bc066400d8c1601240088da302aa00341e381570f1a015402d4119910e0c8a024c11900921fb46d140b7816e02fc28e4119849a025406683c702ae04640a5822d0db200743c6812b0192229c7d081fb17ea02ca08cc119045b025406683c702ae05543c68151025504660da800c8093182c116811917f6368c2ba822d0232182c5fd8da3019a09343d2839f082a08ec0a5804906161c8c177839912e108ee3058bfb1b4605543c6805b152e0072024c24d0c1608b408c8bfb019a368c024814b0f1a04ac1ac801d073e05545fa871b03f6235c7d98499114e1c14805422d9caa1b840aa8a5c82332bcc56e86130c1a033404a80ac809317f4305811900920f1c6d141198c1608b46d186cb023108b612681570d962bc41e881550c162fec36b8af315962c6c32b41558f4a05540fa81ef812a39520aac54503de368c00e8155044f015405941558f4a15140f78da3019a1f6c3c690e50f76182c0aa8227175e0f1c5268157062a38d47358899173238f2113c54503de368c11387d9003a08b40a5837b0f46175c6828a4f20121acc25089a2845b15140f780cd0fb62b2c3d281551b461e3487283c702ae2c6c71a86c70f4e3e7a113c54503de368c365801c83df1f6430587d10a8a182c21f844113461d0c5b441d98de224c419a881e831311043204145845a182423e412789b6051205cc6db024d02b600c804703dd00662258ae50b1600640ab80cd015a29944d68dfb15da02e455c8c2d0f1a29f40f2830506ca0a7a05cc3a108962b9405c861115cd02e600c81571bf62bb41eb8305015a29940f2845d08962b94066867503b22a4c1bd8c3d19d22b2200cc44b15ca03340568a651bf62bb4312878d14fa062411d8ab906ea1f74400858b1f321c1400c844508862e944d185950d1e08da00cc23b1572112c5728dfb15da03343ee878d14fa02b4532858b1f321c144008375031210a431283250c5602e403682791d962cb437b80190e763c6a05ccdfb15da033411d8ab90fba18940568a6508962b943c68a7d1002162c7cc870503120dd4192862b15ce1d3c3888713023a2b241b281e5135a053c0b1828123920ce4113834d0702292c02280b9118e16cc19184c3095a0f3a192c2ad0dca10340b18338847706241f7904908962b94402845d07921e3453e86251bf62bb406680ad14ca11c423b847f04762b3468d86cb15ce076417b822720862a4a0ecc67503ca0c0c1ad832512fe07646098713079908ee0568c3d00762b245328ba5047616ba23bc7190b32162c40280ad14ca29f40f290f30c561e145d286d7036632b4247839317e111c68248719086a10cc2388ba5090906263c68a7d1bf62bb42258ae5019a02b4532818915260dd423b8705091a103c4528ae70d9615a41d48c3a891b03346fd8aed0f1a29f40c4837508962b94400862508ee2d8c0dc8f1d015a3db424682e50ede18d45fa8ae688ef03346fd8aed0f1a29f40c483750c4a18dc23b84331a9518de0668dfb15da1e3453e818906ea112c57288010c4a2e9439a843503662b9c24682e50c6911de056878d019a37ec5768a7d0312))))) (q (q (q (ReplayFast.packedGroup 6 0x1482115c309067d089e7898644844b1fac7898751183101861f887eb086e01843e78bd7031a1f2a031c7f500c61ba432240638fea3c640314215802a3e2a0fac2e3105210020f8c77d0cc21dfa0f7c75b0eba201c38e8105167a1e6a0dac8071ad215ea039c0730df5030e40380c3167a166438e866f09061e02061c807018606d408287731a9906d62cc857a8187201c3d98913020901ce13f82790186268c294853300e5068e2198b0683330bfc1c1848882c31c4414041538fee054a056c0ad15d5055e55186a082ab0bfc60b415188320c8a0a6cb6116be1132094c7350efd043e0878a9a823b19d440f82cb0415043e00681a2820f37f45ab40c99e6602546e040b38f5a427c04a8a788163082420b833a80bf16542cc880710820fec45981850372306c02f408f8b8213743668c8f166e03e42dd404989be1d9c2ed4047871e35d200ec36f0b3216544b688ba80370bfc641400d8f4a003402380cd00361f740588049003a31da024c0b1001a011c066801b0fba023c3c68a7700922afc0598ab5002a297c0a5892b1766207449688a30fb21e9436587a306ae27440ab83c718ed02c600680b301621e3421040b181920e8400685d10092005400d80b30bee1ea405683c702ae0c140588c5b104e2ecc4918899021e079473589b90d310326083800d0166006c08e87d9003a0f1c365815707420ea42c080c9120e04a4359873f006206cc316866c825312ec00f85e70c16169437c8ac714c62a0c524411d8092003400d87d90b86041c00e862702c216dc36584e304b61e8a058c67714a229ac0178ace80d70cfc47640498f1a012202ac03311e901260cc804900361f64059800d0e6a1b2c5fa86b30f461c6c2e1801f16e6053446b401f803e1f22024c0b106f6015400d87d90166003439a86cb17ea2b34359804900d640c45b9406b8e6a1b2c1bd8bf500921bf45b181b9078e04743ce806a816301540068047019a006c3ee87d901662ad452f80b1070230da058c6cb0e6a1acc5668bf5072e174438d806d036e012437e8b7315f6127c2bb806b8c4e1dc202ac0550331006e3c6801a80af01ac323401b81661e940068047074205442e8815500762004058812903321b2c3d183570702015c16a86b50d66006c38281fb05ba0b5c2bb81f1093e1eb438189671dba20f44548b7f078221840ab8fab067627b202bc00d008e02c40a888010ba2066436587a3070202cc0aa803b02520e84066872300ae25c406485f702ae0f1c056401b8d6a1acc112801b0aed06a637e90190f0104a640085d1075206ec1c98129035206d47278191091e1de421141b5872606ec400857907d906a62e881bb1002165433940b18162066600e8106816300340a88727100202cc0aa803b0ba20e843d286cb179a293c1d487a316660f8c4d186b506ae03b42aa8c250b72198c3828123016213a466c815682c318bc2a04155801a28bc0a8c08f020e0e8405983c702ae0c141eb815512ce249c41e8151131a291c51e89b90d8e07947058b79094e0cac38987110cf602da0a8c15502a2259a0aac3c702ae00741d0800d1f461c1400a88010d96144a0a8c3a1017a0f1c0ab83d7060a02cc47e883d1cd6232a0a5c4ad0d8e2fa208ec73505dd02ce00680b3023a023e047810681671b5c2cd823d11aa15440a5804d0c5e18cc0598e1e82971b5c2cd814b0aa214c42bf89a4829b0f1c083c5f7015902ce15f89a30ab23072009d0950b7d00362fe8013001a1b5c2e3874d0ed500363b58e55001a2b6400987a5012a0f1c066878d02ae29fc064890712e2041c2d385a5019e12ec0594107957607d473440b3975e293464a8a9506f636241a7843b149d004e08380130166200c72a801d078e1b2c0ab83a119ba2a0406484bb15b2003448385a481672bcc33b89db16362b2c3c68e55078e02cc18a8a670d8e33c2009c3a1020e013c5268acb00262962083c9b115761e3453f8107149a07bc0668e55078e0532083c1ef0f4a03340fa81510b96041c3248a94820f1e3453f8abb1362106c181835910b20a7c344810682a31e3453f8abb001a39541e38157019205820a6c3a502ad00463c58010821f3144530402b927a209c37686ef0622006628f851904ce1472008c011161a0064015878d021e054411e8569129206d4047814c82a3043c561801100561e345438b0d227606640a881b500aa05520ccc02b003200443058de7217905460878011161a44ec3c68a8702a22ac41e3848682ab25445b78a9c821f0044015878d150e006436b8b0d13822ebc4018a55129202f4570814b15ee42f40aa8a6f22a20da40cc8a9d06f606a43c3830515620f1c4be810f019e241c7db41a98652226448288270b4a3dac4a8419997ba0fa20aac019005608540a5c8d50ad100ae00c86d715fe19d411d823d0b36173452a878d074202f40a5802b0b0214c45379151153a12ec3d5414b8476006440083a10f1a173436b87a3047a29542cd8011003a2bfc33a8b0d158604741bf8a9d0b6a0c0c08885e5119a0f2c4538ab118de033c1f285b90a1e182c4d1850d1ef237fc23a410f982636ec1968ab1079206a2047c227003901ee0a183c280331e34087808f0702055401d91510032172c0798de9162237b41a88e4f1a45006603d8ae1090e2b4c087808f0702004403d80190c962c342e888010296) (q (ReplayFast.packedGroup 6 0x7fe064832f1b6632ea07bc325073a134c27481ff01ee33aa11cd06520be1b3c10d8b4f01f607540fc907b01f1074623f8471134503de0e880cd0e161c2433b819f067e03dc11c872b0e5a0cac18a889518b622dc46785ff0b4e0a041c5832302ea0eda195c7230cee1c1419584c7059207f41ac81e50d76248c1d144c78cee3d7a1d1c919074508e607b81d1019a1c2c3848239065613c21d1cdf506390cae0cf85f105db1054197840f037e0d646fb82ef005e0c74366854f08fe03ec0414239819a19dc0cf833f062a059444a8f7912822d942ff8565071503de0e880cd0e161c2433b819f067e09a413584f5081e10541d1832f01ee3dd418a835902ca07943c488a30bfe0cac1c584c7004503de20a832f081e06fc1ac81e51bee105419783330d3a1c2c0cf833f05de02f407b889f114222045d983910b4206fc43b88910d160d6410782ed06d208e227ac6e309e30334275c6771ef10b260cf80c9065e2ff44e682ef13c20d620e8c0cd0e161c2433b8705021e10943c781d10dc63de20e8c1d107b2043c2128677067e02cc16487c70e461cac39681fd06b20f340f284eb07aa2e6c72344eb85020c8c44a8789116e22bc71083b6859325cc4b88683116a3bfc19883af07aa09ca059c10f084a0e7c064832f016631ea0e8c3d9021e19dc13581df03a107f63fe87ee83a310943c4869f1ef207443ec80c90e4607f43f7835883ff0c941ce84d309d203341f681ff021e19dc7fd41ff873a0c940cf86770e16134c066870909d20fb42f8821d0f1e0f642758c5b0f121ca44468f79119e228c4918935081e0b240ff81bf06b21b0c0f28e51146e391c0fd844d21221d2c1b482ee8593067c19f83150baa17fc1c541ff8cee09ac0ef82c906b21b0c0ff8e7503a224e2164c26b037e1f1c4b888b510621bcc28b84f0837f0ddc17f87fd081e0b2424780691e8a0d3c07d81be89e30edc09680ac89d70f6406683ed019213da274c30519d50ed61da83af025e0e2a270c3b50dce178a0d0c1871ff506760d0819d0a0d0e3e1ec838f06ca00b41ac41c1875e0edc0e081310645134e0cf84b98be209fa255c7e90f2d0d7e087835f06b1129e087889d074a2e8a22fc30513210eee110845e86931b3c10d8348836f06dc33542519346165433781b7020a1ecc246834f0776115a001c6a70596082c0018250850f10bc14340739f3601ca0d5c3730355018603180608943177c32640178bbe005a24cc5df0a7102b62f680ac891b17ac0564487a2ee02b20a4c149015904fe09f80ac827704ec0564141828202b20a3c1470159121629580ac88ff18f4056447d8c5a02b223bc629015911d631380ac88e714d405644718c7202b2237c5270159114629b80ac87bb14bc05642878fe60a1a013c02707b908ee21e899c83ef201c22840398d9a00e205bc7df0475008e01180b681272c4c04940d783ee142a000c00101ad02e61b980b888ab1b6c27040678daa019a226c02709a50096012846e8897173c2c844418872400a030c09100c1049e3668126887f0dbc8f0408d8ffe0232219c383131d01c62e08070885f1f9c5fb4429812a0332211c18508e504ae7a2812b080110862f380ac883317bc056435384260d4a206c6a11546085c200c0f306fa0d42059c3cb1c09003600680b287db003442640c9801a0322083c00d020d01260068048879f00344ab43cd801a14b21e3c00d0a890ea6006854a830f00340c34083801a020a029c00d00a506060068180874b003473743a1801a29a21cdc00d07350e7600687d2873300348604397801a3cca1c9c00d17110e3e00690dc871b00348644381801a44ba084c00d02110dfe006909686f700347dc4375801a43421b2c00d1cfd0d860068c5286b700341ce4359801a29b219fc00d13790cbe0068ac0865300342ec4325801a2c0a18ec00d15a10c560068ade861700342ee42ef801a294a16cc00d0dbd0b5612c838f009d0aee00690d4843b003457e41e1801a087200fc01f0d65069e2f9819f801a2bd20b6c6c3055502560b6809505a905b638b87e7012a1cdc5a981e10719025639b80950fe61f3a07ac5d30fe6024407a4095812200340b687370fe6174c17782bb15fa025466d81931792306c16c8fc5085e127c5bb416d801a103c2e987370fe618c4177869d06162d1407a81a70b362a6c0c38adf15822abc33a88cd033e229c0b68a5303b31b6c02585cf1ecd069e31886e1001a025405683150206193c0ec810f137a061c56f8ad115822abc58486c107a219d45d18227119a209c44a8209040e038406f88c5124622dc25583af076204bc18e886704e6069c1468464863b221419881c7094d07660068a9b001a061c56f8ad1098a1b0433a88cd03b10c5618a8319801a2a6c3ba8ac0862b043c0068675030e2b7c7b78a5282bf003454d8adf02be2aba185c7371e8d066e0068adf15a2066c54242ef8fe615b2172c00d0f210b760068b0916da2c0a16ac00d012a367c58442bf801a2c22039c0730df90a7e3a289a2844f0c2c4cd4225844e089213fc0950159096e37785630dd909364b984f512dd046608c826c80230b0c275400d801a004211ec30502622254756423b833a107c23441438a2e128c2ad40cd819a2c2a08dc51f0a321472057c0f31bda16fc2718d091bd20d5422a811b015e050c636422d80d6) (ReplayFast.packedGroup 6 0xcbc2cd831d024606141a8819103d70df417780bd1d3a3a3a0c8c35707b20c747468358830b0f6434e837b04360d142a6802f05dd048e1aa834f0446086c1ad89a30076048c32e819482b71c1400387fb0122056c3c08785149e1ab45c9866f03263ef20adc705000e01243fd87b3053602440ad82f5134606140c981910fad06163378183030a1f5a0adc705000e01243fd87b305360244217832506b21f1418086cd0ec602148398223063a1c2438582d502b64224731415b8f4a193c19f84a10f1e0f641c7891b02b607aa16ac66f0cd2418408f8c4e853702242ca873f0f021dec15686cf0601098e1e0889c839f1b1c736404980921c1400388070f660e72097cbb113450126024812f000e201c382839d07e20ffc59e81b5113a0f642cc81b30376108c33482ef0186170405e8a4f063a098c10e4049825e001c4038705009216541c9866f073a47dc2118483167a04d406191610afa156a024c3a500920f641ff839c8093012444e83f107390126048896d025e001c38283050e5222641ce83c9100e2cf42cc866f0cd206ec02482ef1cd60d62097c00701220c9419f8705073a0e9421787090e1603343c783d917c60f241f8889d060a316c3c4889511a222e40e7812f1346341480d82ef06ae02f422f412f8c16157423b83b5025e0eb427041cf8f1e0f6421c82f7039e0bbc05e880707920fc459e889d0b320a6c883845e858b16542c1877a857b11bc210429b85ee0b7c3c0427b828e11f424641df8b2a11dc3374091858a0cbc0ef8015057e0c9408780070c9e0cfc048878f074a03341cc83d9079e1c243858303119a209c45388c511323e846378e15050221a444882bd079209ec0b7829a857b1fec38287b285370a6c23282bd05d50b160ef8015057e001c38283f117c5077e0ef839c850f0d7417742858b6e16fc2e280cf05de0d7419e426d893e38620efc1df000e201c0c3889d021e0c9438283a5050a09b413f80cd0f660f243c488b9075e345c371812d1ef2182c246426d84da0a16207842516a20332136c78911721c1413683af07922f8a136c789115e223449a87a508ba193c38286e304da03343c7806302a60f6418a821d1b0e319c18e82ef0b36173c397426d8dc622547bc89730c3e1874371826916420b8c4bd87e2825f22dc4b9812e83bf0e7444e832f04da0f641e583cf021e10440c38325050a0e94384870b053a0a1c0ef826b1736329a14ec3d908be2272143c89d07b20f2c208833f017e008c139868310be22dc11380a507010a1644e832f04da0f641e583cf021e10440c38325067e0a1410e867d129e0ea411e845f112a2e8c4988899017e22dc1048207194e0ebc14e86e30e121a3401182730d4613241714285850a2274197826d07b20f2c0878411030e001c192833f050e03341d28dbb0e5222544b88899116e329c14e8709025d0a1613683d906b2227419783cb021e0e9414d426d8f1e0e72097c3b1075e04c409786e304d209cc3e3861d05c5082e717848c83ff0f1c18e91110629072662281ff188d020617f82d5010106fe16d83c0833b0f1c6ed4119858a046207bc51708410326274889c800f1c141ce80f7113a32e400340b788620f048218337091235041424007800e03dc44e832509a603341ce870b0e1219dc0cf833f01920cbc0df820b06060c1c184810f039225cc4b8897911fa24a44998831104a09b418f8321063602fc05e8023016e119c23482a7053209cc22682ef07be21444458ebf01c62dd435f83d30de60c5428f851b092e0e8c0ce821d1e16302a136c19f0bfe11342d041c9865e0cfc1c881c8841733ac1ce41c98f821cb45198c03064506fe066832519d60cbc064819f067e0c1c184841f083a0bb439586150f7e25c441885ff053209cc445833104da146c5b241598ffa0bfc0ac8a74800f134c06681bf043a0e7407b889d064a1c2c33b819f0e0a22544b98519000e194c79f4007819a067c192889d043a0fb428c86150c2e184c33b88cd126222544a0850f19720cbc20d841d06460bc444388d9041609b40e480071816321436084ce84170c8c469867716ca150c00384971916302c361820a8a33376c65c80c88a273a4408741bf837e143e2f8819e8657226c17780bd19d506fe07b889d064a134c066839d0e161c2433b819f067e1c140df8315078e22544b98cb901920cbc3bb85ff026e1efa0dfc39d01ee227426987050f1e0cac20781bf0a1632e41cc450b815e03cc8b381d0837f1c143c783d905de32e419781bf07310cae1ce80f7113a134c06683250e161c240cf87050656231c4b98cb9019213da0dfc50303a206fc42a8bab18260f52281cf4d0886088c1ad834c89ef0cbc1ec833f0f82300c27b87230e5a0674139838f23e513de51984f587be1f02278c14707850f5605e836719461a442d043a3815e07fe0e88741201106fe0cf82ef0106033c77540f7864a134c066839d0e161c2433b819f09d203dc30583c70c1e185c30a878f07b206fc0ff889507b20c9419f88b712820e8c1d784f107aa04da1d1c19f064a0cfc13482ed87220c8a0ffc42505da043a0dfc3c7033e03341928677067e0fb40ff83a3116e250427a84250f76043c0df805a89eb185430b860f0c1613c413483230bfe0a02278c3b70de6131e096851708310e8e192832b8cee2252185c30b0b6d))) (q (ReplayFast.packedGroup 6 0xee40d18b870749066e0c8889d079e0f3407082ff0336087436781a70ece07dc0d1419b8d3a0f640878303019622544b983cf079a0384021813d019a1e9417f833f06ae066c02586db09be02a4516819f071a0ae414586030c023e94158419b862a186c0cd419181960c541e783cd01c2010c08783d9060604f4066861b0142241c4988971084a17cc50287c7033e1f64391895f0fde2eb418e821d0d7e13140c4c6750d4e0cd42d6413d85fe02543fa818904a21b6c36783a5043a07fc1188b390ecd032e1e7806304c60f341e782ff021e0f64181804301c20d5c066813d00520afc0c8821d034a05543b383c9081e032c87985990b2a412444e80a1114e07541598475096a0a120eac31d0d8219d41ec889d081e168c181810303aa44241ec889d014224c444788a7067e0e048ad813104c20a1c37f873109320bc4249884f04ba03941a141d582662f42065c5c50ece055417f8ba50e7207543198435019616f4881892f0f26157c3b08256834b04f40cf83cf00520692159c4510df50ac614083231b66355a0cac2ff032a1dfa0d6c43510d9065601482bf05fe0f6472c819500d2163c0d6889d053e1c8c63141ad85fe068c6318ba50eca19020cace59132a1d9437d419185fe1b3c1598cdd15f2375c094413d808603841e683cf05620acc0cf819119720afc0d6813d149e1d042f980f1086a07440ca413d879e0f3415881910d9e31f415a81a3140232fc09e42b589ca1aca0d6c1af035906461e783cd01c2010c15882b300920334131810f113a0b143f7819105690b16212819f07b21f643fe82bf053e0f5c84985f313061c8c096860b0fe2106215ac10f019a227421283cf079a038402182b10566067c367832504c60bfc1ec83030fde1e1450e8723149e39640c9818b0832183c27542b38d9e0bfc3b38bad03ee293c0ea8633167d0ac613182ac855f02243b342ad879e0c9410e867d00920c7408783d906060a761cd829c84c70f341e782ff07b2010c070810f00ce1b6c0f5807f01d602a434086090422340c3ec87f50ffa033415f8fd10dfa0fb4131829f814240a2143cd350d4a1a8c10484d0843f171410f425988fa10820cac147032901ee4cb8f9b0df611cc22883dd0346268c824807a84931d2412441ad8d9e0aba033c067010e06b210fcaa3043d01ce0a38ba500e5094e0f580ea8087010c0cf83cf079a038402381a58bfa0afa042c42b085a0692021c3cf079a038402382bf06ae0bfc40381bb0ece305c12980430816068c2fb81de808703841ab83cf079a043c1ec8303050e0bfc12c80470ece305c4038253010a171418a81bb057e0c7476e83ef0dea227405088df120e0a7c33785870eda28b423c8043043a34f4279429f8c16197462e87830d9e0872042c2ff182e201c12987670376096418e80470e0a3a8c3b886730e4241240c9876d0ba6116c042821d0cea0a763608cf0850f0d5c1e680e1079e0bfc12c839a808f0bfc08287fd008d097e0ff821c84b3012c36d8a2d0566097a070c10f050e0f6206fc0e101be014a035c06b0929094e17c82b51905011e201804684a31fd417f8f531ae20a7a124c4730df5007e00f8420848f11cc23b84208113201c59e840307e204142cc8d7720e62d6c0da4085810a02241f141eb80fe1b6c17f82df01521cfc03341ad8db60bfc044859313ca02a20c8c1af149d06160a080ac82cf132c198412fa08e0f0a091c36b06d20cbc5f283d8823f46f409741178976130c2db85c1063902460a4848c80170c94091821d0cfa012404880070e0a0e7421787fb0f6603341f6800b0112045c23b85830c5e0b140b483150d7e410418e41178b2a0224043842f019a1fec337866920c2045c08f81d30b9e094418a831d0d824102005c39d0f1e048c382800700920e743fd87b302ce02442178755001605a62cd87810ef60ab436d83008017048c0488007073a10bc0b38755134603341f687050ff60c943d9821d00920cbc18e839b0d82002c0c281690b3210243bd844504a609241a64169855a0f2433e904700da064412c81ad02d20bbc12282471dbd061638280070092048c1ce87fb0f66087418e86c107b2024421781670eaa03341f68325079219f419787810b32411c44e8191060a0bbc0ab81ea82cf048c0488007073a10bc06683ed0e0a1fec3d9821d00920c9408a839b00161e3c17a82170e0a045418e87fb02ce02143d983c90cfa0cbc1ec818504b2411c1fc849b0b32092c16a834d0c160df46638ebd0b620c5212cc3d90cfa2274182819105de10040f5cdb1062906461ec80bd06ce0a720c2c217063a1fec0b383c90f0a1df42cc82e1208e22741828479062a3d14177804f1d1e096444f81db1871002e3fd821d065e0d6416c8057208e002c44e8c1507b104563fd859b20e60614235878105be04520c2c7fb0b3641cc17a82d1022b166c3fd878f06aa0d341ad811517d5059e36186c106b20c7417a846a8247048c1ce41639346293c73141238e0a001c3fd87b301221a74024812307ee0ac420282ad113a0f641d2815b06b20dec23586cf04ae09641be804e82b73d8419741238e0a001c3fd80490f660a6c192809107920cbc0ad859b0b320c7403690470016058c0b38169113a0f641828123030a0d641b28e8c830b0f640c28d1903aa00b20c2c30503d60c72091c3d9060a) (q (ReplayFast.packedGroup 6 0x11f40bb40a58cea1e3c1ec83030e2e1fec0f59101112a1e24466882712e6228c457890711f22d1c19e8359019e028418a8aa3182216e418e85c50d8233cc1ea82ee8143186c04d87c7063a1c8c2cd86db0ef5005e3c783d90e2e0cbc3fd873503521bf444e826110360f2c1d786bf0d9a1b3c45b839b093a0d62008c325021e033419783a5002208741f68017113a061c0508315129e25c407f40a1830e227408787fb0ff2042405082ef0c16166c45f4017843a033408783990ff61e3c1ec8303002e0c5405080e11ef1005e08780cd0f1e0f64748835906060e640508f790c3606fa008c3a5019a0c94005810f07320cbc19f869d002222740c38017062a07dc46688270f1222544538899117225043c783d900860f2c70b9127031227dc12d81330e560e1a00bc187113a043c46688270f12225c45388991172234400b878f07b2010c1e58c6f1f42385c4e69127075e072c0528269041a218a00bc187113a0cfc30d81090bea1cac39681c104ce1bac2f185f9026204da008c3a5019a0c94005810f07320cbc19f878f07b2010c18181ff062a005c06588cd104e225435488a7124622644a0839b1e0a385434c81fb03ce1ad43918a4f0dda1bbc0b5801083ff1e3c1ec8303074a002c06588cd114e3c140fd86b50e46293c7bc861b04f507de3fd878f08ea068424681fd04da07dc2db41fd881215ca0fbc5bf0b8a3aba0dec6cd0d51005e3fd847504f6123466781410292005c2cc86690cde17140de41ed8e2e1fec3d9820b113907ae38b87fb01261d7a0d4c7350e2e1fec4cb87b3208e166456686cf035106fe36d859b0ff609ec28681d508ee268c17a81350f06411c0df41d58cd219bc8f8848c83a711d435041579e8a110c0ab41af88ea16da06fc8a9030e043c44a8e450cf619e406f416f82de11b20cdc19b0629034e18a8973125220f447e82ef1e4a17e405e8c6b01a61f9422641ad88ee268a0d3c2ef017a0d9c48041a588fa268a0d0c4750841066e7c682ee832b1c8c25d86b683230c1c11541898262104a03bc0771b95024e1ee80730159005e036904704ea005c1e0847513aa14ec210401784ea0fcc049801682ff0b5c6b1415d83da084c7ca835104aa063c169845682a30d7c197407982fe01e20a2c22102b9048e20b815080331b84005833f0dda00643774109821e068444e40ff8ff6028461480e18c1647b2065c6bf0d9e0aac1ac40a983a6126c3d7407f8d823602037c21d00de0c7403f82ef0dc2002c33e86c10bd233aa050c31d0d821b84005867d01130e6c678406f843a01fc177845d0f4a193c39286e1001619f4046859b06b2022408281b912263a94361860b0b820c5466284cd00de376c46687e3120e24c44bd8f8d04060b8a037c6e1001601fc1778089020a06e475285c10b36244c201808d06b21fec39280c91e3a1e3c14b89a307b211dc5df806f12460f0449e8522811302341ac87fb17ca1ecc65c812307b20f247ae889c80ff01fc042c08b063901fe3fd867d010a2cf400d835903761c9436287b300fe1dcc2ca878f0f32144c1ec407f8cde01fc339408583761fec38e85991d4606d45f28bed1972171430583d9063a2274889831480ff182c2e28cc7062901be18a82ef0b36201c2078431034610dc084810f019a0fac6b280d906b23c941b1890f115e0d040fd8205207a0872033c43104420d341aa837901fd01661b086fc8087032c04483c7033e01bc13f80cd079a0f3c17f83d900860384087835700b2012c03386db03d601fc05482530efe08443ec87fd0b0e165c15f8085028a0fb2042c7bf053e25dc44e891f2092196c0cb89b480b306440658089078e01bc13f80cd062a0f341e782ff01c2043c18e80590e46021439a8ba5043a062426280a112e5021602c87230322032c04483c700de09fc06683cd079e0bfc1ec80e1021e0c940248085043a293c0c4897112c620c43768517032a1ff415f87d9053e1eb444e83c9035906560d78a1d0326062c20c41898f8e1efc20787d90c81021634e82ac80b30644065808900de09fc0668043021e0f341e78059064a021415640a1925224cc0cd85aa810b0f640fe82bf062a0c0c0cf833f112a093202cc043079a0f3c050808900de09fc1e78029071a0afc18e80cb078e067c066831507b20cfc02180e10206043c22e83cd098a065435f8601031224744b389730c063adc0428058831324a449981888323032c04483c700de09fc066810f07b20c0c02180e1079a0f3c0c8806703d601fc129821d0c121f646ed86fd0649064602183cd079e0e9433a8361014308743f886fa81130f3c1ab83cd01c205540dd806f04fe1d9c04482bf07b20644824889d014224c448388df0086137c18e88070c9e033406583150206043c11781a50fde2eb410e86bf098a207c33a82cb066a223c0fa86230b5506961e78357079a03840aa81bb00de09fc3b38089057e0f640c89049113a02844b88d77081e033439182e10f8e268c305818b0919066e19a86aa8323201c49781df034501be1e683cf008603841ab8191057e1ff4129819b037605543b38b3d00de02220cdc0cb079e06440cd810f07b20c0c12f80cb078e0f3c1e6804303220afc0cd810f07b20c0c0fe8cb90e461cf444e8ffb0199066e15f8029074906460c8889d0336069c02180e1079a0f3c1ab81550ece) (ReplayFast.packedGroup 6 0x10c1cc80cd0022067c1978005072e182c1e38617004e087433a8041113a041c1e58895116e231c4b983af08ce32ec163828d09ce3d0a020c71700e61232013c0050e2e00441cb8735004e3c0c37e86fb113a396402d86cf1e9a32fc3bf82fb050500b654b84b280571c5c03980930672411c1e183c5088a09e44d1806d08e60612013c0050e2e1cd437d83dd056601cc4cb8f9b208e0f0c6038090800b00440cf85f10009001e008850e800b033400283ed043a0e941928011000e067c19783970046168c3c783d9004e0ccc01582ef005a182c2388d3112e6249c0958bbf06b100b60798ded0b7e172425d8ffd063900ae19f80bd008200ac698897312e2215c41e8075054a00b2020c0bd119a209c42a892311f222645df85a1005b12b4227402b8c2e1854305802b083a03dc1de402b860e0c241788053109e12a4073807510aa3baa013c0cd021e159c00b4023833e0cfc18a83c7033a242432a8985014e25cc4b88929106217ec2d289bb0dda132c0e6822c800b008c1d283250022001c066819f065e0e5c002878f07b2010401589711cd21f0c44e840f004d00ae4928c13119a3ad403a802d0bfe0c241cd844d05de0cac1b387e4800b1a740668011033e0cbc1cb83150f1e0f640208b6f00ae241c4b8809707a616943df87c3059a12ec391872b081e0b3c1c786b7005621441ac810301c6001404f891a80af0cbc0cf85ff067e249460988cd1d6a01d42fd8309095212b41df80090d2a24ec36483650b3e093a011c011078e182c1d28325019a067c19783970f1e0f640208023113a10543948899059101061ec80cd065e0e6408780430606233441388c512e2226414a85fb09ed00b649f89e1063a052c1ac402b87a6169406784bb069e1adc1ad40278046142c28181d0804702bc041850301f6293c4d1891909ca0c2a00bc3990f810046008832f019a008c3c783d9002e087433a8027113a0c141e5802b00821e241ac88a3081a3a3c177402b8f1e0f6444e83cb060a105410e86750e2e1fec18a8895116e25cc6dd8041075e241c1ac8261014203840f64027819a008c00b87170022440401387fb0f66411c2cc811515461a84099866f20c2108c5c9818304960d3c1228784804f0c5438b910103d6005c10e878f07b21b8419787fb0f4a1ecc1e490470a7a166401381690e462e940b5802b0b9e03a2015c67505de35bc17780bd06ce0c5430d833f06120c1c06987c7083a0e546a989070bf22eac609847b0659009e33a833f063a0e6c04d86c1120e17e449280750d2e079c22c40178f1e0f64197873503520e3c44e8415060a005a011c0cd064a002c197833f0ff6008c44e8027043a0fb401680570c16186c18a91ed063a19f4360807f095a1a4c18985f90056248a02bc3250cfa10547bc87c70bf20c44189897110620062016c32507da002c3c783d9060a087433e8415112a22dc4a08f79224e1bb430584c6804f008c44e8325002200b46758057011e0c7419783cb060a009c256835913c2069a02bc0cd00220c5430d8305019a0cbc20a8677004e05947bc819506b100b644e87fb0f1e07f41d2878f07b20044016815b06b1009e33b815a80470334005832f00221e3c1d283d9004608741f6802700ae045418e86c10bd23ff417784bb1eb1015e3c783d9074a0c94005833f0ff60c5430d8fff063a166c02b87b30792411c0528907126225c46a98f250c32271c3e384cb019e103c20f841d08c20d3c1aa82f103f60644642897f0d7e0d641228134814b20c403a81430dd9015e18a861b0f1e0f641d281050f62053c02b890712e23c943e380cf081e0d541e081d702fd015e00583151ffe0c7430d8325067e2494418894f1d6a01d45df89bb0a0a0c2425184a9089a0d641308265068e1b6c25b83c10646112c2078b8d0335009e10e87fb026202940bb827b063a1ecc2cc81331ffe0c5423a815720c219ba011c78f07b20e94066832500160cbc00883330ff6039405483150222009c1ac87b306ca07941e4904700ae1afc760887f120e354c0118f2481531a74047831d01520bbc01785e906b20dec35f80ff1e02126a03ac9251756233465e8698804f1ec438f80e50f1e0f641d2832500160cbc19987fb062a04441ac8365004e21fc4838d531e4a12ec01186bf191e1acc683873f096d008e25d81e50d3a0cfc34a8923127a209c2fa8309060e008c18e8daf13ba3622011c4bd005e246c1a5836d0046214443d8d5d01c601d4107402783ca2494609814b0d2a1a6418e86bf004e166c27f80bd0aaa268c1778297128904562e087570ff6166c03889a3088619cc08a81050f62349a0bbc7fb014a1d7a099c2d900ad04c63fd80a50f66411c2cc827b03aa11dc08a89a2805b1b3c10d802d0d72293c1368258822300b40888445149d04463fd86cf005a086c7a68a4f0d720d545dc8b93177a0e8207fc6cf04363c5c2a740e58f1e1fec13d8a4f005a02943d983f7208e0a6c655859900ae46fc0b182370d5e43f41bf84850ab5029613d81050f62050428081ad0919004606683990022043c3c783d90606010c38b86e1065e1fec00b821d0cea029444e83cb020e0d6407f8c5b112a1e246258227022208f446788b712e6228c1048381075e0284671813301ca071c444885081ff2274087878f07b20c0c38b8895116e0ebc0f6826101c3)))) (q (q (ReplayFast.packedGroup 6 0x1ce1ef8d5b05c5001600282ba80df001416e4067800a0dd2031c0051db9018600282be80b7001439040599a6233044b88ec92395015e389816080a711d41d5842080930bd40f840438e0a010c00a40478e6a166c366844880871cd403d4041800a0afc34c8b150019001e49380070d3100e63988f76806305045b18072805f11d42e0859b23da19ac246880723dd00b62e0859b23da19cc3288aa2805311d42dc4021800a0b9200dc1f90291006623a8e7c801f201c39a86cd0b363494566871b05ee01b40dc891303be0692003c607089900163c7800500520e94192800b07b2001c1ac800f000a006c066801906d20bbc045831d0d8e360418d84068037001c1ac800f000a10bc0a9810f02da087200cc00b000e0d64002800f0ffe010400d889d07e232e40f7810503723c7400c810f0556032c36386b30d6a0c7426d81a31ed9006600283f10ffe04140dc8f1d03de002c2188965003202a4061818d00ce358a00dc1e5060a1ca449188991bea328c18e808b05dd003e3c7819f0972001401480cd07b2003c0878303000e0d64021800b064a0e94748821d003622742128021062a0f1c6738f79019634fa010c2ab03ca1afc363831d127e137417786b900fa07ec2b8401b801e043c1ec800706b20c94748821d074a002c0f28303033e0cfc02185f100360c541e38ce7019622543c482ab0976250445186c7195e1acc3a581c30e4636bc376401b87b2003c08783030086001400d840f086a068c52784e50d7a07ec466886e803700141f88cb907860504082400f8f1e001401483d9074a143c00280290092001c1ac801b113a003c010802d063a00bc17780f31a0a0de46fb835112da11c482e402d89fe1b3426e80310392323c23f802b890e1232010c30517aa087200dc00512ca05040828cb8801f001418a83c7000e0d640f28029064a0124182872902ca248c25d8bbf02961a6434a821d063a128c35f8039009a0ca428840078f1e006c0028007011a003c01680cd00c2054c7d58049064a0c7403f821c8037001c007842f0199001e3c7800f003610a40038005019a0f1c1d283d9021e0184181815f008e04f200dc00f000e001417f8377019a00143fe814d087a353c11d400f8f6a00143fe8029074a0084087800f011a1e3c1cd83d90606225c5d98c6b05de06ec157801a801f00ac10e810f000e0c54002833f0ffa067c1e3800f0e461fbc023878f05de0f6463a83e8801f001c1e3800500520c9402481090f1e003c0238cb88057001c18a800500520c9402487b50d3a1c947ff8041063a0f1c36d810902b21e3c023800e8043001401483a506ee00842a4821c804300141bb8007062a00a4192804905fe1ff434e87251ffe010418e83c70db604d459e8c21081e10c40648f78801f043c1ec8043062a0bbc06c8303017a23343c48f6f0022241c4518079084a264c007832705220462003c78f00ae0334015802d000e00143fe804700a6325c1ec8049064a008410e405388aa094a010c31d07361b045f4892316f632140fd84010dba043a003c02b000e014c02c800505fe1b6c3fe8135167a13b402d8063192e0084177406386ee110424881d11a561232010c3d9033e08bc0218021021d016e003850e80b3001417f86db0ffa04d459e871701d63bbc5d28c33130e30d2029c02d0056001464b83d9063a0124177821d0d8217a2003c053000d015e0318004800f001c0664053805600b4020c00500de0c9201ac1b30876123a016c029000900ae01686cf000a0bfc3fe802b006a137409a8b3d0082293c3c182a904e1010661989870105008605e8303112e1e245d9885b114617ec2ff85a100fa079c1df802101a2042a015c00505fe1b3c0298043005a00ac11283d9019a0e6c02483a5021e0c0c02b804719722274212804080af001417f86cf00a6067c2f88f4d03a2020c757848c805b001417f86cf011a014c01583a50059014e1bb89e1009e3132016c043005a043a020c6cf111a2e8c5a581fb0d32076c040402d800a1b3c17f87fd1e9a2f3455189a3036619bc0da859903de1ec455e86b5020222740fd840f174500ae00287fd0e6a1c5c3f74007800a0f6411280f51e4e3ac410e800b064a010c087840f1672001c181807f114e0c7419e80cf07c9009e4b6811e803300142188f10802320bc3774007843a043c181894e800b001413f850f000a10bc0028095000a09fc19283a500161e3c1ec810f0606010c197833f000e08744a78827112e2234453889911a2250c05885f90bea1414008827305020e9c171812302ea036c0be833b0bc6081c08d401183ce0f6c65340078f1e010c002827f065e0f6425582a3081e22741e59099113a0c941d2810f06060cfc18a84a70c7e2334413888d047a117c45389071132250c05f85f519c6072c00c81e71ab238dc2834005800e00140088397065e009c3c783d9008200ac44e8305019a1054016821d0f8619d46d940418022067c066832f000a009c015889d082a0e5c3c783d917fa0bbc30583c701e637b42df85c9005a2884210402d805600b444e4027819a0cbc00287170dc200441cb8399021e1e3c1ec80430606009c020889d07961f0c059897312e225e4130883d116a209402c8ca71c2a0a5468b8eff1b31010600287170126001438b8073008204bc87a8c06804f043c3c783d90606) (q (ReplayFast.packedGroup 6 0xbbc010810f005e1fe418a402f800600840088005005e11d40d0848d14420ada010c00900060044002832f113a007403380210072182c07282470842123422889ab007e268c10b8350807f03940c58353090d00e6030833f062a087433a80cd1cd219944b987130e22181c494889504e61694189831102cd0086072800300120044002832f113a007404d804f0042026c23a81a100f21234228813f16c500d638280788007018419f8005019a0024197889d082a0f44033821d0cea00d418a8003030e0ea40c0889512c2188c31088b712e63e2c30383af09aa015c163832280070184081822f066602e418e86c1098a18144c280390c46000c1888607007d000e33a888d00061bc201fc33f0d8219d40468917023900e62528e68806b018400285c50bee11d401685c500a500b62cd86db0096145462a8420803b0184066800b07da2fca008c5f700c1002603085f700c20cfc10e8675019a00140088031064a002c1f6801d021e00b41ac86c319aa24c449a892510623bfc4ba8eed19fa1bb437781dd09520984004810511de103c5e587c6805b00c41f6800b064a03a4403821d01ce0bfc08383370346035401683151ffe0c7436d8c31084100b6030821d0cea01c418e839b0d8233f4491893d0dda145c0d0401d806203a440380f5016d0046002821d0cea033444e801d021e061c212801106b21b0c102802d062a23345d1893106c61a9c17784c5010900b610e82050d861094016832500160fb466a8b5912620d8c49282ef029605ec18e402d900e0284177802d063a0e6c11f402d900e00b2008c0cd113a00740878425030e087433a822f006a0c9400583ed00720c5444a894112e60ea40088f790dda248c133826b04d2188426c887111a603ac24a8698807300d4005801d030e001410e867500720a7418e403988ea201c8f64035803a061c08780050c9e087433a80cd006a0c5444a89730752233446e8907126200e417780a701b22e94378895f098a0c7201cc061045e040c01f831d0d821edc26284c1007234440fa403581ce034c23a81a1048e12342288eaf08c5007619f8061113a001410e8675019a03d406d801d064a002c1f6803506b21b0c02883150156188c310806b126225c41018c85190e136413788d306262254678894117962dc2028c061067e1b0c177864f0cea024c23a831d07363ff40a58117097e248c4958b7b127a239473a8b711c1e014429f403581ea036c06583151ffe0c7426f80cf0aa600d478489ab015900d640380f505fe00d406d80d501a2268a00ec0f501b60074034880716c6027c05380c305fe01b2088c7230511042e3bb83de8103199c04040918d9e11d40d0827b0a8e293c65f80908213051c366903d0432474426b81488043057401041078332008202fc05f0041007600e8020820b3c3c010408d811a142206ec0dd004102e605c8020818b0314010403f807e0082080c1ab00410096046802481ff417c01040fd87f6008207cd065004103de046883881eb0dbc01040f387fa0082075c08d03d1030604680c081d30fac01040e787060082072c3710041038e1b98020815f0e1401040318062008200ac705008e0052018c031015d031e01086cd006e1114277407f8d9e01fa057c0ad01020f741fa405b80421b3c24080af16c6016a052c021100e0bfc367803f0ece05541fd85990aae293c0c98392810f00840629021024900f611c8020804f00840528063010e10ec21f88bb007a12c426b899e80270084013873f09ca18bc64880c7002603e429288ba81c3182c0db4003926a000a061cba516c61e02035c925169a01aa055c675198a1334265806b120e24c44b885a7146e34743e3406b924a20c446686930dda0c4c188806a8133008417b80d501863c1c1c9406d8042036c034880705ee0bf406a806d0742029c24189a308de106404c80ab03e5036e010801d100e06ec600866f01ab11dc0d240cf804201a442080cf08ee25b2069c0210b8a06ec0aa8ea307f5032e22080cb15460bcc068c069057a033e010843301561232065c02101fa10fa064c04502e639e427e40bf84e60e2c27a40bd817a02fa063c02106de0d445e285bf087631b2061c021100e0e1406e81bb05ee0bf40ef848b1346063c23e81210726031c8ef40bf80420dbc00e839308fa11dc2c240bd804211d4403836f003a19bc0d98a4f0026047c45d846f1ea9004e834801281670acc059806d22f209dc24389a281670acc09d9171027d007e39a86cf003d00ae36787350d6631f47a68cbf20c60744015405b8042166c2e783890096244428a855900b502be010859b0d9a173c1c4804b1352405409384d7015e03142c440b182520bec39a8aab0df902be5278efd134502a63668bf5044200dc66e84d708fa00aa031c6cd149e296c692806305ee0bf403689a30ab21632053c807036611f41d040a580421b341b783bb19ba13fc01b84d7007a10fa04cc08708ee026420c40698042201c1b78069037222ec0ef896c814311d440381bb0b8a19b204fc09300f1026e0e9802e812f08a408940958e0a00545d28780812700842e0875709f606ba047c56f0582111a046c3170041020e0b880d4810309ec12389a280ff171459980ed005101f641880f70dd901ee2cd81d880f311d41238421144211442df80fb1cee03e203ac47d02c5) (ReplayFast.packedGroup 6 0xe6418c802106b21b1c00883250016052c491892b125a2e9c42d8883002e03245944011821e11d42d1864f00622274008802a8043003c003801f063209fc08780050006168c3278067065e0084005802b01222272015c06104fe033474a88eb0cca2fcc0bc808e804300ac001401f80c20cfc002800300320e6c18e8475000e0bbc327827f001e019c19780cd00260c94005801f06b20dac02286c7029618144958b4b10b623944b480bb130226dc02e401f800603fc07c803d01f60d2424d401380c20cfc13f80cd00062a5c0188359113a0dac36383d1082a00447c5824112c225ac0f18ba7104a181460180968023000c39a842107ba11cc38286fd01661232003c061000a09fc0078067065e0334001869d0206004418a80070736004c0878399003e1b8439a8031003a22741ac81510042098437e87051d2a19945f981790c420b1c03b402180c20cbc44e83d1030e043c4e483af05ce22dc45a80df12e2300a00fc061021e0cbc0668325074a1814303801f136e259c4b088fd112a2e9c2d0830f0052211c060401f867e043c1498273109200a44b9897111fa3bfc06085a0803b0184087827f062a0334001869d0dc200c444e818707a200743828e951f1619945f9817912c2188403b8b99058e0eba00ec0030e6a1b3c00f804901a9004e030833f0022001c18e839b04fe040c002800f065e0334009832500160e9400483590d8e052c6788605080e181c5a580a3018225a442589b7054d004e00180e304fe1cd454b8031048e00ec3dc813901de06c4080854d06a22d8c11082b30189001e030801104fe040c002800f00ce0cbc066800300b60054009801d064a0e94010806102a2043c1ac859b00061b3418a827f0c9e0cbc06686050c0e00b413d84a30952035c26d84d713460ae4017803312e625c44b18eff048626dc0034033867e01841cc810f00ce0cbc0668c030eee00a41788273006625344db402f83b601948e8809c805b018419f8399021e0c54033832f0c0a181c01386930d3208cc0f18235007e09cc434802912e625e4454882502de0d02014c067065e03340858016804f01841cc831500ce0cbc0668923125a2e9c412801718061ddc174872d007e0c8a010c061074a22740c3894d04290076030800300b6173c2cd832f04fe03340188047113a2d8c07086648027018400186cd0b9e038c06383bb006e22740d8808717e6135c639401180c20cfc002827f001e019c19780cd000624fc0e9807f0b8a0c741cd810f073205441ac81af00521b1c25d84e509c603c4076865f043e1abc008832500160e945f48605125624b44928825178e0ba430382930066068428b88428023000c527827f006245c413e84530389003e030833f04fe03340018011021e00143278013062a007417780d9001e0c741cd804f00420d6436380230062010c19283a5029602243028923125624144728ea900aa2602011c33f00c2043c1b18045016a1b1c44e8187084a46bc7b788ab07ce238c47886051301008640380030d9e0bfc02f80210f05003e00e82ef00260c540028011021e09fc0668003001e0e940118359009a0d8c031827b113a061c2128f6e80470014001801d0026257c010c0a7149d00760308013000a201c0088003015e02941ac808b063a00ec363809901ba03a407980fd030e16641c9847d012a030c1d28088802700144038011021e000c0de8475063a0e6c05082ef00260d641b186c7003a0084192800b029624ac42d88e5039e383c2c3810d032e19ba010c003037a0c740098359014211d4040889d00c20bbc087827f019a1ea4246812d1d5e345c2df88b7097623840e7401d80c2001400181bd063a0284177801306b201143638011021e0d8c1cd864f04fe033400e83250016052c302892312562e9c42d88e50106383c4c0856100e623c200ec01306b2000c05081bd063a11d43278081091a09fc066810f113a10940c382ef008a0d8c2d1812d1d5e16fc25d81cf11be237447388b5174e2cac42e83b7010613f41618fb28027000c0de80a1009e11d440386cf05fe017c3c28783149e06cc3ac4011800603d4002801301b641d40a2804d004e02f2004c00301ca1522001c061000617dc13f400380c217dc0308011062a000c1cf800900ce0cbc10e8675019a00bc192800b07da00741ac86c307661d3c3028061067e181c01f82991116008402c401d843a0334004806700220cbc001802f064a002c1f68023062a19d401682ef0bc2261401a801d064500d64698035007f018419f86050c0e0a0201ac06100160c941978675136e0f844b4896100de250c5d3828f0dda34c45e58040803b0ae420e80d5003900b610e8009000600bc0058011062a03341f68fff063a019c192802300f6173c23b802c804719d4011402f80620012008c011000a193c2d180030012019c197821d0cea033423a8031005e0c9400583ed081e0e6420f841d00fa24c44b88d31088e15ac1008c0b0d8607ec1ac80e5069900be10e847500620c9400583ed003b3cfc03e8970800700740018359001200ba00ec0030012078403085f7043a0024197889d003a0014001835900ce1b0c33a809b073600d401cc061236e3e2a017c067065e2274030833f043a033430283150e9e0ecc30382810072008631186210645000e44e8009065e087433a80cd0006))) (q (ReplayFast.packedGroup 4 0x3c19780670006001c008831505de1784002800906b20dac0098019113a166c36680210946035c26d849b09ae002c00683c9078613c400d4001801e001400380110012166c00186cd0042128c06b84bb0952004c1d2800b064a0c5413f82ef00ce0cbc066841d003e259c4b48961125222544a18bff0b4a16a43de8001039a1bba010c061067e09fc066800f065e019c0038011062a0bbc2f0800906b20dac0098019074a002c1928333004200ac016896b104a3c3430282e904e500b6030833f136e181c302827280570f7c3e08973124e23f444a86990b42028c0ee80f68043004c1d2800b001e001c008800906b20cbc177827f00ce033418a85e1083a007c4b38961124e2ffc34c832303c600fa00fc061067e103c13f80cd001e0cbc0338003000e004418a82ef0bc200241ac836b0026006444e800b136e003430284270792157425b83c309e23e74084822313450066030833f00160c9410a841517e625a44b0896b0e560a845d388251e1a181405f401380c2001c177800f065e0014008800906b20dac18a800304fe019c01880a9113a0c741cd83d1008a1b1c05a80130e0a2d8c01c8241029e19e4302806480270c7400187350df60924745807500250046001800705de0014327827f001e019c19780cd0b46006418e801f021e) (q (ReplayFast.packedGroup 3 0x19c06680030bc200143668009001a22740188325074a3dbc187830d002a00b401483df066225cc1de84971d3100561cc810f00ce03344b38961115224a45d383410b52044400b401380c20cbc06689b7005a00942268bdb005100360308ae3235d002603080050b36000c366800f0e0a002c00a803101610006030800705de0014327800f065e09fc066800906b2004c192800b00020c741cd80450d8e052c302892b169623944b484f9136e00fc479400180c20cfc0098325000e0bbc007832f002200241ac836b04fe019c06683150bc200842578001001a25844b58ba7104a3c343e082e9026d0036030827f019a) (ReplayFast.packedGroup 2 0x3085f700c209fc007832f00ce001400382ef00220c54000810f07320c6406c8009063a0e6c006832500160e947b786050c0e0c3c186800306b2009c0a54003800608bc36780150025003618e83150c9e09fc0668031003a008c1ac4009867e004418a800705de000408780d9001e0c6413f8399065e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2456419 : (runProg 6 (evenMask 217) (s2456419,get4 s2456419 0) p2456419).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1594 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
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
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h41 h42 h44 h46 h50 h58 h59 h60 h61 h120 h122 h188
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u106 := (R u42 Z2117 42)
  have u110 := (R u46 Z2329 46)
  have u114 := (R u50 Z2541 50)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2456419 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u120 Z3307 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z903,Z3976,Z903,Z903⟩,Z1522,(R u46 Z2343 46)⟩,⟨⟨(R u71 Z309 71),Z3512,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1048,Z4057,Z1048,Z1048⟩,Z1625,(R u57 Z2503 57)⟩,⟨⟨Z526,Z3713,Z526,Z526⟩,⟨Z1210,Z4157,Z1210,Z1210⟩,Z1833,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u71 Z714 71),Z3897,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1411,(R u71 Z2003 71),(R u120 Z2909 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3335,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z939,Z3996,Z939,Z939⟩,Z1545,Z2399⟩,⟨⟨(R u1 Z373 1),Z3569,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1079,Z4077,Z1079,Z1079⟩,(R (R Z1687 u105 105) u113 113),Z2607⟩,⟨⟨Z574,Z3763,Z574,Z574⟩,Z1277,(R Z1874 u5 5),(R Z2804 u114 114)⟩,⟨⟨Z755,Z3913,Z755,Z755⟩,Z1429,(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),Z3098⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3386,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z978,Z4017,Z978,Z978⟩,Z1570,Z2424⟩,⟨⟨Z442,Z3613,Z442,Z442⟩,⟨(R u7 Z1120 7),(R Z4099 u60 60),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1751,(R u50 Z2650 50)⟩,⟨⟨Z616,Z3805,Z616,Z616⟩,(R Z1347 u59 59),(R u6 Z1912 6),(R u120 Z2839 120)⟩,⟨⟨Z789,Z3935,Z789,Z789⟩,(R (R Z1476 u89 89) u125 125),Z2254,(R (R Z3233 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3443,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1004,Z4036,Z1004,Z1004⟩,Z1594,Z2469⟩,⟨⟨Z493,Z3654,Z493,Z493⟩,⟨(R u71 Z1156 71),Z4130,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1784,Z2700⟩,⟨⟨(R u70 Z664 70),Z3873,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1381,(R u7 Z1967 7),(R u120 Z2891 120)⟩,⟨⟨Z856,Z3954,Z856,Z856⟩,Z1496,(R u46 Z2285 46),Z3280⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3313,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z916,Z3980,Z916,Z916⟩,Z1528,(R u46 Z2353 46)⟩,⟨⟨(R u71 Z313 71),Z3522,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1055 u69 69),Z4062,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1635,(R u50 Z2548 50)⟩,⟨⟨(R Z550 u44 44),Z3719,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u57 Z1226 57),(R Z4165 u60 60),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1842,(R u50 Z2759 50)⟩,⟨⟨(R u71 Z723 71),Z3901,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1415,(R Z2034 u56 56),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3351,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z948,Z4000,Z948,Z948⟩,Z1550,Z2410⟩,⟨⟨(R u65 Z396 65),Z3575,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1093 70),Z4082,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u50 (R u42 Z1701 42) 50),(R Z2619 u59 59)⟩,⟨⟨Z578,Z3780,Z578,Z578⟩,(R Z1293 u58 58),Z1881,Z2819⟩,⟨⟨Z763,Z3919,Z763,Z763⟩,Z1434,(R (R (R Z2194 u41 41) u44 44) u59 59),(R u46 Z3174 46)⟩⟩,⟨⟨⟨Z164,Z3415,Z164,Z164⟩,⟨Z984,Z4022,Z984,Z984⟩,Z1575,Z2432⟩,⟨⟨(R Z469 u106 106),Z3617,(R Z469 u106 106),(R Z469 u106 106)⟩,⟨(R u7 Z1127 7),Z4104,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1758,(R (R Z2672 u56 56) u60 60)⟩,⟨⟨Z625,Z3824,Z625,Z625⟩,Z1356,(R u46 (R u6 Z1923 6) 46),Z2844⟩,⟨⟨(R u1 Z804 1),Z3941,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1481,Z2258,Z3247⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3470,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1019,Z4042,Z1019,Z1019⟩,Z1610,(R Z2482 u110 110)⟩,⟨⟨Z501,Z3661,Z501,Z501⟩,⟨Z1174,Z4135,Z1174,Z1174⟩,Z1795,Z2713⟩,⟨⟨(R u70 Z676 70),Z3877,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1389,(R u7 Z1974 7),(R u120 Z2895 120)⟩,⟨⟨Z866,Z3960,Z866,Z866⟩,Z1505,(R (R Z2324 u105 105) u110 110),Z3293⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3320,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z925,Z3984,Z925,Z925⟩,Z1535,Z2387⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3546,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1065 6),Z4067,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1639,(R u50 Z2560 50)⟩,⟨⟨Z554,Z3739,Z554,Z554⟩,(R u57 Z1234 57),Z1849,(R u50 Z2770 50)⟩,⟨⟨(R u71 Z730 71),Z3905,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1419,Z2042,(R u122 (R (R Z2998 u106 106) u114 114) 122)⟩⟩,⟨⟨⟨Z88,Z3373,Z88,Z88⟩,⟨Z952,(R Z4009 u60 60),Z952,Z952⟩,Z1561,Z2414⟩,⟨⟨Z421,Z3581,Z421,Z421⟩,⟨(R u70 Z1100 70),Z4088,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1720,Z2639⟩,⟨⟨Z596,Z3786,Z596,Z596⟩,(R Z1316 u89 89),Z1889,Z2824⟩,⟨⟨Z772,Z3923,Z772,Z772⟩,(R Z1451 u61 61),Z2203,(R u122 Z3202 122)⟩⟩,⟨⟨⟨Z190,Z3427,Z190,Z190⟩,⟨Z994,Z4027,Z994,Z994⟩,Z1581,(R u46 Z2437 46)⟩,⟨⟨Z477,Z3623,Z477,Z477⟩,⟨(R u71 Z1142 71),(R Z4110 u60 60),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1769,Z2681⟩,⟨⟨(R u6 Z635 6),Z3837,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1372 u89 89) u123 123),(R u70 Z1938 70),Z2849⟩,⟨⟨Z814,Z3946,Z814,Z814⟩,Z1485,Z2268,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3489,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1032,Z4047,Z1032,Z1032⟩,Z1615,Z2486⟩,⟨⟨Z507,Z3689,Z507,Z507⟩,⟨(R u120 Z1193 120),Z4141,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R Z1820 u44 44),(R Z2725 u61 61)⟩,⟨⟨(R u7 Z694 7),Z3882,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1403,(R u71 Z1988 71),(R u120 Z2899 120)⟩,⟨⟨Z892,Z3964,Z892,Z892⟩,Z1511,(R u46 (R u42 Z2330 42) 46),Z3297⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3327,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z931,Z3989,Z931,Z931⟩,Z1540,Z2393⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3563,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1073 6),Z4072,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1661 u41 41),(R (R u50 Z2566 50) u58 58)⟩,⟨⟨Z561,Z3758,Z561,Z561⟩,Z1271,Z1860,(R u120 Z2782 120)⟩,⟨⟨Z745,Z3909,Z745,Z745⟩,Z1423,(R u120 Z2051 120),(R u122 Z3092 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3380,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z973,Z4013,Z973,Z973⟩,Z1565,Z2419⟩,⟨⟨Z433,Z3596,Z433,Z433⟩,⟨Z1110,Z4093,Z1110,Z1110⟩,(R (R Z1745 u106 106) u114 114),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z609,Z3792,Z609,Z609⟩,Z1339,(R Z1900 u69 69),(R u120 Z2835 120)⟩,⟨⟨Z781,Z3929,Z781,Z781⟩,Z1456,(R (R Z2219 u105 105) u123 123),Z3220⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3436,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1000,Z4032,Z1000,Z1000⟩,Z1585,(R u46 Z2450 46)⟩,⟨⟨Z484,Z3645,Z484,Z484⟩,⟨(R u71 Z1150 71),Z4124,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1777,(R u120 Z2691 120)⟩,⟨⟨(R u6 Z650 6),Z3854,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1376,(R u70 Z1950 70),(R u120 Z2887 120)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3950,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1490,(R Z2272 u106 106),Z3264⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3501,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1039,Z4051,Z1039,Z1039⟩,Z1620,(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨Z516,Z3707,Z516,Z516⟩,⟨Z1200,Z4146,Z1200,Z1200⟩,(R Z1825 u44 44),Z2742⟩,⟨⟨(R u7 Z701 7),Z3886,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1407,(R u71 Z1997 71),(R u120 Z2904 120)⟩,⟨⟨(R Z897 u114 114),Z3970,(R Z897 u114 114),(R Z897 u114 114)⟩,Z1517,(R u46 (R u42 Z2336 42) 46),(R u120 Z3301 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u120 Z3308 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z905,Z3977,Z905,Z905⟩,Z1523,(R u46 Z2345 46)⟩,⟨⟨(R u71 Z310 71),Z3515,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1051 u69 69),Z4058,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1627,(R u57 Z2505 57)⟩,⟨⟨Z527,Z3715,Z527,Z527⟩,⟨(R u57 Z1220 57),(R Z4159 u60 60),(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1836,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u71 Z717 71),Z3898,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1412,(R u71 Z2004 71),(R u120 Z2910 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3337,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z942,Z3997,Z942,Z942⟩,Z1546,Z2401⟩,⟨⟨(R u1 Z376 1),Z3570,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1086 70),Z4078,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1693,(R Z2615 u59 59)⟩,⟨⟨Z575,Z3775,Z575,Z575⟩,Z1281,(R Z1876 u5 5),Z2806⟩,⟨⟨Z758,Z3914,Z758,Z758⟩,Z1430,Z2170,(R Z3103 u123 123)⟩⟩,⟨⟨⟨Z141,Z3388,Z141,Z141⟩,⟨Z979,Z4018,Z979,Z979⟩,Z1571,Z2425⟩,⟨⟨Z448,Z3614,Z448,Z448⟩,⟨(R u7 Z1122 7),Z4100,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1752,(R u50 Z2651 50)⟩,⟨⟨Z618,Z3806,Z618,Z618⟩,(R Z1348 u59 59),(R u6 Z1915 6),(R u120 Z2840 120)⟩,⟨⟨Z792,Z3936,Z792,Z792⟩,(R (R Z1477 u89 89) u125 125),Z2255,(R (R Z3234 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3445,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1006,Z4038,Z1006,Z1006⟩,Z1595,Z2470⟩,⟨⟨Z495,Z3656,Z495,Z495⟩,⟨Z1158,Z4131,Z1158,Z1158⟩,Z1786,Z2704⟩,⟨⟨(R u70 Z667 70),Z3874,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1383,(R u7 Z1968 7),(R u120 Z2892 120)⟩,⟨⟨(R u50 Z858 50),Z3955,(R u50 Z858 50),(R u50 Z858 50)⟩,Z1497,(R (R Z2302 u41 41) u61 61),(R (R Z3290 u56 56) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3317,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z919,Z3981,Z919,Z919⟩,Z1532,Z2382⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3524,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1057,Z4063,Z1057,Z1057⟩,Z1636,(R u50 Z2553 50)⟩,⟨⟨(R Z551 u44 44),Z3721,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u57 Z1229 57),(R Z4166 u60 60),(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1846,(R u50 Z2760 50)⟩,⟨⟨(R u71 Z726 71),Z3902,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1416,(R Z2035 u56 56),(R u122 (R u121 Z2973 121) 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3352,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z949,Z4003,Z949,Z949⟩,Z1552,Z2411⟩,⟨⟨(R u65 Z399 65),Z3577,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1095 70),Z4084,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u50 Z1705 50),(R Z2620 u59 59)⟩,⟨⟨Z579,Z3782,Z579,Z579⟩,(R Z1294 u58 58),Z1883,Z2820⟩,⟨⟨Z766,Z3920,Z766,Z766⟩,Z1439,(R (R Z2195 u44 44) u59 59),(R u46 Z3178 46)⟩⟩,⟨⟨⟨Z187,Z3417,Z187,Z187⟩,⟨Z986,Z4023,Z986,Z986⟩,Z1576,Z2433⟩,⟨⟨(R Z472 u106 106),Z3619,(R Z472 u106 106),(R Z472 u106 106)⟩,⟨(R u7 Z1129 7),Z4105,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1760,(R u120 Z2678 120)⟩,⟨⟨(R Z627 u69 69),Z3830,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1365,(R u6 Z1924 6),Z2845⟩,⟨⟨(R u1 Z806 1),Z3943,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1482,Z2259,Z3257⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3472,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1022,Z4043,Z1022,Z1022⟩,Z1611,(R Z2483 u110 110)⟩,⟨⟨Z503,Z3663,Z503,Z503⟩,⟨(R Z1186 u56 56),(R Z4137 u60 60),(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1798,Z2716⟩,⟨⟨Z686,Z3879,Z686,Z686⟩,Z1392,(R u7 Z1976 7),(R u120 Z2896 120)⟩,⟨⟨Z872,Z3961,Z872,Z872⟩,Z1508,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3321,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z926,Z3985,Z926,Z926⟩,Z1537,Z2388⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3550,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1067 6),Z4068,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1640,(R (R u50 Z2562 50) u58 58)⟩,⟨⟨Z557,Z3749,Z557,Z557⟩,(R u57 Z1235 57),Z1850,(R u50 Z2771 50)⟩,⟨⟨(R u71 Z732 71),Z3906,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1420,(R u120 Z2043 120),(R u122 Z3089 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3375,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z955,(R Z4010 u60 60),Z955,Z955⟩,Z1562,Z2415⟩,⟨⟨Z424,Z3589,Z424,Z424⟩,⟨(R u70 Z1102 70),Z4089,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1742 u114 114),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z599,Z3787,Z599,Z599⟩,Z1322,Z1890,(R Z2829 u56 56)⟩,⟨⟨Z775,Z3924,Z775,Z775⟩,(R Z1452 u61 61),Z2205,(R (R Z3208 u110 110) u125 125)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3432,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z995,(R Z4029 u60 60),Z995,Z995⟩,Z1582,(R u46 Z2438 46)⟩,⟨⟨Z478,Z3625,Z478,Z478⟩,⟨(R u71 Z1144 71),Z4111,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1773,Z2682⟩,⟨⟨(R u6 Z638 6),Z3839,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1373 u123 123),(R u70 Z1941 70),Z2850⟩,⟨⟨(R u65 Z821 65),Z3947,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1486,Z2269,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3491,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1034,Z4048,Z1034,Z1034⟩,Z1616,(R Z2487 u110 110)⟩,⟨⟨Z510,Z3690,Z510,Z510⟩,⟨Z1194,Z4142,Z1194,Z1194⟩,(R Z1821 u44 44),(R Z2726 u61 61)⟩,⟨⟨(R u7 Z695 7),Z3883,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1404,(R u71 Z1991 71),(R u120 Z2901 120)⟩,⟨⟨(R Z894 u114 114),Z3967,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1512,(R u46 Z2332 46),(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3328,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z933,Z3991,Z933,Z933⟩,Z1541,Z2394⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3564,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1074 6),(R Z4074 u60 60),(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1670 65),(R (R u50 Z2567 50) u58 58)⟩,⟨⟨Z569,Z3759,Z569,Z569⟩,Z1272,Z1864,(R u120 Z2783 120)⟩,⟨⟨Z746,Z3910,Z746,Z746⟩,Z1424,(R u120 Z2054 120),(R u122 Z3093 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3382,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z974,Z4014,Z974,Z974⟩,Z1566,Z2420⟩,⟨⟨(R u42 Z434 42),Z3598,(R u42 Z434 42),(R u42 Z434 42)⟩,⟨(R u7 Z1113 7),Z4094,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1746,(R Z2645 u123 123)⟩,⟨⟨Z610,Z3800,Z610,Z610⟩,(R Z1344 u59 59),(R Z1901 u69 69),(R u120 Z2836 120)⟩,⟨⟨Z784,Z3930,Z784,Z784⟩,Z1457,(R (R Z2220 u105 105) u123 123),Z3221⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3437,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1001,Z4033,Z1001,Z1001⟩,Z1586,(R Z2460 u44 44)⟩,⟨⟨Z486,Z3651,Z486,Z486⟩,⟨(R u71 Z1152 71),Z4126,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1778,(R u120 Z2692 120)⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z3861,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,Z1377,(R Z1952 u110 110),(R u120 Z2888 120)⟩,⟨⟨Z845,Z3951,Z845,Z845⟩,Z1492,(R Z2273 u106 106),Z3267⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3505,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1041,Z4053,Z1041,Z1041⟩,Z1621,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨Z519,Z3708,Z519,Z519⟩,⟨(R u120 Z1202 120),Z4153,(R u120 Z1202 120),(R u120 Z1202 120)⟩,Z1828,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u7 Z703 7),Z3887,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1408,(R u71 Z1999 71),(R u120 Z2906 120)⟩,⟨⟨Z898,(R Z3973 u60 60),Z898,Z898⟩,Z1518,(R u46 (R u42 Z2340 42) 46),(R u120 Z3304 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3309,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z907,Z3978,Z907,Z907⟩,Z1525,(R u46 (R u42 Z2346 42) 46)⟩,⟨⟨(R u71 Z311 71),Z3517,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1053 u69 69),(R Z4060 u60 60),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1630,(R u57 Z2506 57)⟩,⟨⟨Z533,Z3716,Z533,Z533⟩,⟨(R u57 Z1223 57),Z4160,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1837,Z2753⟩,⟨⟨(R u71 Z720 71),Z3899,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1413,Z2005,(R u120 Z2911 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3339,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z945,Z3998,Z945,Z945⟩,Z1547,Z2404⟩,⟨⟨(R u1 Z379 1),Z3572,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1089 70),Z4080,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u42 Z1695 42),(R Z2616 u59 59)⟩,⟨⟨Z576,Z3776,Z576,Z576⟩,(R Z1291 u58 58),Z1879,Z2817⟩,⟨⟨Z760,Z3915,Z760,Z760⟩,Z1431,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3158⟩⟩,⟨⟨⟨Z161,Z3390,Z161,Z161⟩,⟨Z982,Z4019,Z982,Z982⟩,Z1572,Z2427⟩,⟨⟨Z450,Z3615,Z450,Z450⟩,⟨(R u7 Z1124 7),Z4101,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1754,Z2657⟩,⟨⟨Z619,Z3817,Z619,Z619⟩,Z1353,(R u6 Z1918 6),(R u120 Z2841 120)⟩,⟨⟨(R u1 Z795 1),Z3937,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R Z1479 u89 89) u125 125),Z2256,(R Z3236 u59 59)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3446,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1008,Z4039,Z1008,Z1008⟩,Z1608,Z2471⟩,⟨⟨Z496,Z3658,Z496,Z496⟩,⟨Z1163,Z4132,Z1163,Z1163⟩,Z1789,Z2707⟩,⟨⟨(R u70 Z670 70),Z3875,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1386,(R u7 Z1971 7),(R u120 Z2893 120)⟩,⟨⟨(R u50 Z860 50),Z3956,(R u50 Z860 50),(R u50 Z860 50)⟩,Z1499,Z2317,Z3291⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3318,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z921,Z3982,Z921,Z921⟩,Z1533,Z2383⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3531,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1060 6),Z4064,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1637,(R u50 Z2554 50)⟩,⟨⟨(R Z552 u44 44),Z3722,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u57 Z1231 57),Z4167,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1847,Z2761⟩,⟨⟨(R u71 Z727 71),Z3903,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1417,Z2038,(R u122 (R u121 Z2976 121) 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3353,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z950,Z4004,Z950,Z950⟩,Z1553,Z2412⟩,⟨⟨(R u65 Z405 65),Z3578,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1097 70),Z4085,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u50 (R u42 Z1707 42) 50),Z2627⟩,⟨⟨Z580,Z3783,Z580,Z580⟩,(R Z1295 u58 58),Z1884,Z2821⟩,⟨⟨Z769,Z3921,Z769,Z769⟩,Z1442,(R (R Z2196 u41 41) u59 59),(R (R Z3180 u58 58) u61 61)⟩⟩,⟨⟨⟨Z188,Z3424,Z188,Z188⟩,⟨Z988,Z4024,Z988,Z988⟩,Z1578,Z2434⟩,⟨⟨(R Z473 u106 106),Z3620,(R Z473 u106 106),(R Z473 u106 106)⟩,⟨(R u7 Z1130 7),Z4107,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1763,(R u120 Z2679 120)⟩,⟨⟨(R Z628 u69 69),Z3833,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1370 u89 89) u123 123),(R u46 (R u6 Z1925 6) 46),Z2846⟩,⟨⟨(R u1 Z809 1),Z3944,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1483,Z2266,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3486,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1025 u5 5),(R Z4045 u60 60),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1612,(R Z2484 u110 110)⟩,⟨⟨Z504,Z3665,Z504,Z504⟩,⟨(R Z1187 u56 56),Z4138,(R Z1187 u56 56),(R Z1187 u56 56)⟩,Z1799,(R Z2721 u61 61)⟩,⟨⟨(R u7 Z688 7),Z3880,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1400 u60 60),(R u7 Z1977 7),(R u120 Z2897 120)⟩,⟨⟨Z873,Z3962,Z873,Z873⟩,Z1509,(R (R (R Z2327 u105 105) u110 110) u125 125),(R u120 Z3295 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3323,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z928,Z3986,Z928,Z928⟩,Z1538,Z2390⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3553,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1069 6),Z4069,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1647 1),(R (R u50 Z2563 50) u58 58)⟩,⟨⟨Z559,Z3756,Z559,Z559⟩,Z1237,Z1851,(R Z2777 u56 56)⟩,⟨⟨Z735,Z3907,Z735,Z735⟩,Z1421,(R u120 Z2045 120),(R u122 Z3090 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3376,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z964,Z4011,Z964,Z964⟩,Z1563,Z2416⟩,⟨⟨(R u42 Z425 42),Z3591,(R u42 Z425 42),(R u42 Z425 42)⟩,⟨(R u70 Z1103 70),Z4090,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R (R Z1743 u106 106) u114 114),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R Z601 u5 5),Z3789,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1330,Z1892,(R u120 Z2833 120)⟩,⟨⟨Z777,Z3927,Z777,Z777⟩,(R Z1453 u61 61),Z2214,Z3211⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3433,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z998,Z4030,Z998,Z998⟩,Z1583,(R u46 Z2439 46)⟩,⟨⟨Z480,Z3629,Z480,Z480⟩,⟨(R u71 Z1146 71),Z4112,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1774,Z2683⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z3840,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,(R (R Z1374 u89 89) u123 123),(R u70 Z1944 70),Z2858⟩,⟨⟨(R u65 Z824 65),Z3948,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1487,(R Z2270 u106 106),(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3495,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1035,Z4049,Z1035,Z1035⟩,Z1618,(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨Z512,Z3691,Z512,Z512⟩,⟨(R u120 Z1196 120),(R Z4144 u60 60),(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R Z1823 u44 44),Z2729⟩,⟨⟨(R u7 Z697 7),Z3884,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1405,(R u71 Z1993 71),(R u120 Z2902 120)⟩,⟨⟨(R Z895 u114 114),Z3968,(R Z895 u114 114),(R Z895 u114 114)⟩,Z1513,(R u46 (R u42 Z2334 42) 46),(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3331,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z935,Z3992,Z935,Z935⟩,Z1543,Z2396⟩,⟨⟨Z368,Z3566,Z368,Z368⟩,⟨(R u6 Z1076 6),Z4075,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u65 Z1673 65),Z2594⟩,⟨⟨Z570,Z3760,Z570,Z570⟩,Z1274,Z1866,(R u120 Z2793 120)⟩,⟨⟨Z749,Z3911,Z749,Z749⟩,Z1427,Z2059,(R u122 Z3094 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3384,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z975,Z4015,Z975,Z975⟩,Z1567,Z2421⟩,⟨⟨(R u42 Z437 42),Z3602,(R u42 Z437 42),(R u42 Z437 42)⟩,⟨(R u7 Z1116 7),Z4096,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1748,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z612,Z3801,Z612,Z612⟩,(R Z1345 u59 59),Z1905,(R u120 Z2837 120)⟩,⟨⟨Z786,(R Z3933 u60 60),Z786,Z786⟩,Z1462,(R Z2221 u123 123),Z3231⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3439,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1002,Z4034,Z1002,Z1002⟩,Z1587,Z2466⟩,⟨⟨Z487,Z3652,Z487,Z487⟩,⟨(R u71 Z1153 71),Z4127,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1780,Z2693⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z3866,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,Z1378,Z1958,(R u120 Z2889 120)⟩,⟨⟨(R u50 Z849 50),Z3952,(R u50 Z849 50),(R u50 Z849 50)⟩,Z1493,(R Z2275 u106 106),Z3268⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3508,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1043,Z4054,Z1043,Z1043⟩,Z1623,(R u57 Z2499 57)⟩,⟨⟨Z521,Z3710,Z521,Z521⟩,⟨(R u120 Z1204 120),(R Z4155 u60 60),(R u120 Z1204 120),(R u120 Z1204 120)⟩,Z1830,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u7 Z704 7),Z3895,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1409,(R u71 Z2000 71),(R u120 Z2907 120)⟩,⟨⟨Z900,(R Z3974 u60 60),Z900,Z900⟩,Z1519,(R u46 (R u42 Z2341 42) 46),(R u120 Z3305 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u120 Z3310 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z913,Z3979,Z913,Z913⟩,Z1526,(R u46 (R u42 Z2348 42) 46)⟩,⟨⟨(R u71 Z312 71),Z3519,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1054 u69 69),Z4061,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1634,(R u50 Z2547 50)⟩,⟨⟨(R Z549 u44 44),Z3718,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R u57 Z1225 57),Z4161,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1839,(R u50 Z2758 50)⟩,⟨⟨(R u71 Z721 71),Z3900,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1414,Z2011,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3341,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z947,Z3999,Z947,Z947⟩,Z1549,Z2409⟩,⟨⟨(R u1 Z382 1),Z3574,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1091 70),Z4081,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u50 Z1696 50),(R Z2618 u59 59)⟩,⟨⟨Z577,Z3778,Z577,Z577⟩,(R Z1292 u58 58),Z1880,Z2818⟩,⟨⟨Z761,Z3916,Z761,Z761⟩,Z1433,(R (R (R Z2193 u41 41) u44 44) u59 59),(R u46 Z3172 46)⟩⟩,⟨⟨⟨Z162,Z3412,Z162,Z162⟩,⟨Z983,Z4020,Z983,Z983⟩,Z1573,Z2430⟩,⟨⟨Z459,Z3616,Z459,Z459⟩,⟨(R u7 Z1126 7),Z4103,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1757,(R u50 Z2663 50)⟩,⟨⟨Z622,Z3823,Z622,Z622⟩,Z1354,(R u46 (R u6 Z1920 6) 46),Z2843⟩,⟨⟨(R u1 Z798 1),Z3938,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R Z1480 u89 89) u125 125),Z2257,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3469,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1013,Z4040,Z1013,Z1013⟩,Z1609,Z2479⟩,⟨⟨Z500,Z3660,Z500,Z500⟩,⟨Z1168,Z4134,Z1168,Z1168⟩,Z1794,Z2710⟩,⟨⟨(R u70 Z673 70),Z3876,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1387,(R u7 Z1973 7),(R u120 Z2894 120)⟩,⟨⟨(R u50 Z863 50),Z3959,(R u50 Z863 50),(R u50 Z863 50)⟩,Z1500,(R (R (R Z2323 u105 105) u110 110) u125 125),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3319,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z924,Z3983,Z924,Z924⟩,Z1534,Z2385⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3545,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1063 6),Z4065,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1638,(R u50 Z2557 50)⟩,⟨⟨(R Z553 u44 44),Z3724,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u57 Z1232 57),Z1848,Z2762⟩,⟨⟨(R u71 Z729 71),Z3904,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1418,(R u120 Z2040 120),(R u122 (R u121 Z2979 121) 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3372,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z951,Z4005,Z951,Z951⟩,Z1555,Z2413⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3579,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1099 70),(R Z4087 u60 60),(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u50 (R u42 Z1710 42) 50),Z2630⟩,⟨⟨Z590,Z3784,Z590,Z590⟩,Z1312,Z1886,Z2823⟩,⟨⟨Z771,Z3922,Z771,Z771⟩,(R Z1450 u61 61),Z2201,(R u122 Z3197 122)⟩⟩,⟨⟨⟨Z189,Z3425,Z189,Z189⟩,⟨Z992,Z4026,Z992,Z992⟩,Z1579,Z2435⟩,⟨⟨Z474,Z3621,Z474,Z474⟩,⟨(R u71 Z1139 71),Z4108,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1768,(R u120 Z2680 120)⟩,⟨⟨Z633,Z3835,Z633,Z633⟩,(R (R Z1371 u89 89) u123 123),(R u70 Z1935 70),Z2847⟩,⟨⟨(R u1 Z811 1),Z3945,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1484,Z2267,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3488,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1027 u5 5),Z4046,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1613,(R Z2485 u110 110)⟩,⟨⟨Z506,Z3670,Z506,Z506⟩,⟨Z1191,Z4139,Z1191,Z1191⟩,Z1806,(R Z2722 u61 61)⟩,⟨⟨(R u7 Z691 7),Z3881,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1402,(R u7 Z1978 7),(R u120 Z2898 120)⟩,⟨⟨Z882,Z3963,Z882,Z882⟩,Z1510,(R (R Z2328 u105 105) u125 125),Z3296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3325,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z929,Z3987,Z929,Z929⟩,Z1539,Z2392⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3555,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1071 6),Z4071,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u1 Z1653 1),(R (R u50 Z2565 50) u58 58)⟩,⟨⟨Z560,Z3757,Z560,Z560⟩,Z1269,Z1852,(R u120 Z2781 120)⟩,⟨⟨Z739,Z3908,Z739,Z739⟩,Z1422,(R u120 Z2049 120),(R u122 Z3091 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3378,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z972,Z4012,Z972,Z972⟩,Z1564,Z2418⟩,⟨⟨(R u42 Z431 42),Z3593,(R u42 Z431 42),(R u42 Z431 42)⟩,⟨Z1105,Z4092,Z1105,Z1105⟩,(R (R Z1744 u106 106) u114 114),(R Z2643 u113 113)⟩,⟨⟨(R Z602 u5 5),Z3791,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1334,Z1895,(R u120 Z2834 120)⟩,⟨⟨Z778,Z3928,Z778,Z778⟩,(R Z1454 u61 61),(R (R Z2217 u105 105) u123 123),Z3219⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3434,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z999,Z4031,Z999,Z999⟩,Z1584,(R u46 Z2449 46)⟩,⟨⟨Z481,Z3644,Z481,Z481⟩,⟨(R u71 Z1148 71),Z4123,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1775,(R u120 Z2690 120)⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z3841,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,Z1375,(R u70 Z1947 70),(R u120 Z2886 120)⟩,⟨⟨(R u65 Z830 65),Z3949,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1488,(R Z2271 u106 106),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3500,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1037,Z4050,Z1037,Z1037⟩,Z1619,(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨Z513,Z3696,Z513,Z513⟩,⟨(R u120 Z1198 120),Z4145,(R u120 Z1198 120),(R u120 Z1198 120)⟩,(R Z1824 u44 44),Z2736⟩,⟨⟨(R u7 Z700 7),Z3885,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1406,(R u71 Z1994 71),(R u120 Z2903 120)⟩,⟨⟨(R Z896 u114 114),Z3969,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1516,(R u46 (R u42 Z2335 42) 46),Z3300⟩⟩⟩,⟨⟨⟨⟨Z35,Z3333,Z35,Z35⟩,⟨Z937,Z3995,Z937,Z937⟩,Z1544,Z2398⟩,⟨⟨(R u1 Z370 1),Z3568,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1077 6),Z4076,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1679 65),Z2600⟩,⟨⟨Z572,Z3762,Z572,Z572⟩,Z1275,Z1869,(R u120 Z2794 120)⟩,⟨⟨Z751,Z3912,Z751,Z751⟩,Z1428,(R u46 (R u42 Z2135 42) 46),Z3097⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3385,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z976,Z4016,Z976,Z976⟩,Z1569,Z2422⟩,⟨⟨(R u42 Z440 42),Z3610,(R u42 Z440 42),(R u42 Z440 42)⟩,⟨(R u7 Z1118 7),Z4097,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1749,Z2647⟩,⟨⟨Z613,Z3803,Z613,Z613⟩,(R Z1346 u59 59),(R u6 Z1909 6),(R u120 Z2838 120)⟩,⟨⟨Z787,(R Z3934 u60 60),Z787,Z787⟩,Z1468,(R (R Z2222 u105 105) u123 123),(R (R Z3232 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3441,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1003,Z4035,Z1003,Z1003⟩,Z1589,Z2468⟩,⟨⟨Z490,Z3653,Z490,Z490⟩,⟨(R u71 Z1155 71),(R Z4129 u60 60),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1783,(R Z2697 u114 114)⟩,⟨⟨(R u70 Z661 70),Z3868,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1380,(R u7 Z1965 7),(R u120 Z2890 120)⟩,⟨⟨(R u50 Z854 50),Z3953,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1494,Z2276,Z3274⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3509,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1045,Z4055,Z1045,Z1045⟩,Z1624,(R u57 Z2502 57)⟩,⟨⟨Z522,Z3712,Z522,Z522⟩,⟨(R u120 Z1207 120),Z4156,(R u120 Z1207 120),(R u120 Z1207 120)⟩,Z1832,(R Z2750 u125 125)⟩,⟨⟨(R u7 Z706 7),Z3896,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1410,(R u71 Z2002 71),(R u120 Z2908 120)⟩,⟨⟨Z902,Z3975,Z902,Z902⟩,Z1520,(R u46 (R u42 Z2342 42) 46),Z3306⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2456419 ok2456419)

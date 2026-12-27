import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s2469668 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 9482761497348356702400) (lf 286739) (lf 286739)) (node (lf 56627600613411) (lf 126454038577176) (lf 56627600613411) (lf 56627600613411)) (lf 11806208975238511067168) (lf 123710025195727)) (node (node (lf 1433759) (lf 3309867) (lf 1433759) (lf 1433759)) (node (lf 90673421238059478307651620) (lf 139651399532616) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 127008023060679) (lf 130857454854310)) (node (node (lf 31338296188951) (lf 3408225) (lf 31338296188951) (lf 31338296188951)) (lf 31339772698647) (lf 5436465227) (lf 1957999)) (node (node (lf 6375596059) (lf 16643981317) (lf 6375596059) (lf 6375596059)) (lf 68723570860077) (lf 122060287959238) (lf 991288))) (node (node (node (lf 303109) (lf 3178761) (lf 303109) (lf 303109)) (node (lf 100617059360931) (lf 138549740404776) (lf 100617059360931) (lf 100617059360931)) (lf 9445602264933595545776) (lf 9371954918370892693662)) (node (node (lf 3422724115) (lf 3522875) (lf 3422724115) (lf 3422724115)) (node (lf 3154468903) (lf 138553901154406) (lf 3154468903) (lf 3154468903)) (lf 119311039013063) (lf 8121098345)) (node (node (lf 7969822190145161576584) (lf 3309935) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 35737953558553) (lf 16040714443) (lf 132507192058031)) (node (node (lf 35736342749209) (lf 13422362631) (lf 35736342749209) (lf 35736342749209)) (lf 139101174472861) (lf 1008925627905540248) (lf 208915598770236))) (node (node (node (lf 79790579942186610048679940) (lf 3195157) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 97318121824421) (lf 109963377180726) (lf 97318121824421) (lf 97318121824421)) (lf 111063963566275) (lf 123709890896033)) (node (node (lf 99516339626131) (lf 3408201) (lf 99516339626131) (lf 99516339626131)) (lf 1450033) (lf 1663051) (lf 136905372803273)) (node (node (lf 120407194820755) (lf 3187075) (lf 120407194820755) (lf 120407194820755)) (lf 136902151184567) (lf 132505178595529) (lf 13577312605488242360368)) (node (node (lf 123705863938201) (lf 1474705) (lf 123705863938201) (lf 123705863938201)) (lf 106115691405495) (lf 120960977551514) (lf 141304358887615))) (node (node (node (lf 1417373) (lf 3277089) (lf 1417373) (lf 1417373)) (node (lf 32438613270563) (lf 138550948364346) (lf 32438613270563) (lf 32438613270563)) (lf 47833655337027) (lf 7315431461)) (node (node (lf 100615582834835) (lf 3424597) (lf 100615582834835) (lf 100615582834835)) (lf 132504104607913) (lf 7315497035) (lf 1941613)) (node (node (lf 12684861595) (lf 1187973) (lf 12684861595) (lf 12684861595)) (lf 34638576115739) (lf 6107586579) (lf 9445818464107210014928)) (node (node (lf 11476983971) (lf 16107044881) (lf 11476983971) (lf 11476983971)) (lf 7084410014100092207262) (lf 69825498701915) (lf 141304358904033)))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 1204357) (lf 1204357)) (node (lf 56628003266595) (lf 139648178307096) (lf 56628003266595) (lf 56628003266595)) (lf 106115691389105) (lf 140202833862871)) (node (node (lf 1187857) (lf 3277107) (lf 1187857) (lf 1187857)) (node (lf 15906218155) (lf 131955757547606) (lf 15906218155) (lf 15906218155)) (lf 7896134315035445444742) (lf 130857387475110)) (node (node (lf 10330428896601853558792) (lf 3514795) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 11437260579666835947542) (lf 5302214727) (lf 69826572574799)) (node (node (lf 10805829787) (lf 139271) (lf 10805829787) (lf 10805829787)) (lf 11658630518499585654812) (lf 122060220711062) (lf 17249018073))) (node (node (node (lf 1351813) (lf 3244301) (lf 1351813) (lf 1351813)) (node (lf 6715398561535624495238) (lf 12886376512) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 9445602263833815416992) (lf 193520556818464)) (node (node (lf 5570256915) (lf 3408193) (lf 5570256915) (lf 5570256915)) (node (lf 7449600047) (lf 138555109113976) (lf 7449600047) (lf 7449600047)) (lf 128106595147913) (lf 8121032745)) (node (node (lf 50031738724379) (lf 3441009) (lf 50031738724379) (lf 50031738724379)) (lf 66524279136281) (lf 8781650092566125297862) (lf 16040911055)) (node (node (lf 53328528777241) (lf 15436144742) (lf 53328528777241) (lf 53328528777241)) (lf 35738356244535) (lf 1794139) (lf 16980484317))) (node (node (node (lf 7379382255801213173892) (lf 3277079) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 101716705222823) (lf 126456051843126) (lf 101716705222823) (lf 101716705222823)) (lf 5167947843) (lf 9445746397716005126304)) (node (node (lf 810733705035423876) (lf 3539273) (lf 810733705035423876) (lf 810733705035423876)) (lf 62126769446959) (lf 120410416455883) (lf 1117024664621465800)) (node (node (lf 981871590655615122) (lf 3416479) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115288703145) (lf 132506252353741) (lf 132507192107217)) (node (node (lf 8264866511433774596240) (lf 12885426193) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115691372719) (lf 123709890977949) (lf 140754603065534))) (node (node (node (lf 253969) (lf 3195173) (lf 253969) (lf 253969)) (node (lf 12550774955) (lf 123158187999296) (lf 12550774955) (lf 12550774955)) (lf 56630687899719) (lf 1603340847549022244)) (node (node (lf 118209782161559) (lf 3359063) (lf 118209782161559) (lf 118209782161559)) (lf 3959873587) (lf 14027432139) (lf 68727060930637)) (node (node (lf 14832378013) (lf 1474693) (lf 14832378013) (lf 14832378013)) (lf 11584834534455803985946) (lf 186922480205844) (lf 9445818464106941382832)) (node (node (lf 3020202019) (lf 16912449553) (lf 3020202019) (lf 3020202019)) (lf 9371810785588483047582) (lf 53332690001951) (lf 141304224751841)))) (node (node (node (node (lf 1335431) (lf 3326211) (lf 1335431) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 105564391079976) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115557171377) (lf 122610245099727)) (node (node (lf 663569) (lf 3473719) (lf 663569) (lf 663569)) (node (lf 12684992677) (lf 131956025983066) (lf 12684992677) (lf 12684992677)) (lf 44535120453701) (lf 7047274569)) (node (node (lf 119307280507029) (lf 3457381) (lf 119307280507029) (lf 119307280507029)) (lf 105015642742935) (lf 7449731143) (lf 13503521126143398363182)) (node (node (lf 10671579287) (lf 11274616839) (lf 10671579287) (lf 10671579287)) (lf 139101174472891) (lf 136903762043081) (lf 16711884985))) (node (node (node (lf 319495) (lf 3162383) (lf 319495) (lf 319495)) (node (lf 26940786663461) (lf 15033860192) (lf 26940786663461) (lf 26940786663461)) (lf 5033746499) (lf 123710025212121)) (node (node (lf 10403111059) (lf 3547567) (lf 10403111059) (lf 10403111059)) (lf 16040468655) (lf 128106595131529) (lf 62129453998121)) (node (node (lf 10404224882845128286226) (lf 3359091) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 66524279021593) (lf 53331750395977) (lf 140203773452495)) (node (node (lf 87046200935750735069642768) (lf 16644104312) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 69823350956087) (lf 1558297154224209946) (lf 2089087))) (node (node (node (lf 630801) (lf 3522841) (lf 630801) (lf 630801)) (node (lf 101716705222793) (lf 139650191573046) (lf 101716705222793) (lf 101716705222793)) (lf 598085) (lf 811075)) (node (node (lf 30238650343447) (lf 3260747) (lf 30238650343447) (lf 30238650343447)) (lf 91882494582086001678942224) (lf 14698520779) (lf 16040960203)) (node (node (lf 1946378261) (lf 3539325) (lf 1946378261) (lf 1946378261)) (lf 106115288604825) (lf 712787) (lf 141303419347177)) (node (node (lf 1335331) (lf 14362001425) (lf 1335331) (lf 1335331)) (lf 140200686117023) (lf 139103322218653) (lf 140203706269886))) (node (node (node (lf 647199) (lf 3309863) (lf 647199) (lf 647199)) (node (lf 12550758563) (lf 138551351017536) (lf 12550758563) (lf 12550758563)) (lf 98530627489893313900199942) (lf 61029942616135)) (node (node (lf 118209782210711) (lf 3490135) (lf 118209782210711) (lf 118209782210711)) (lf 3959840787) (lf 14027432133) (lf 16980517101)) (node (node (lf 8117414157133615939732) (lf 12885991488) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 104466222637226) (lf 1540282755446358086) (lf 203416228479026)) (node (node (lf 99517145063587) (lf 92369177608216) (lf 99517145063587) (lf 99517145063587)) (lf 35738356260897) (lf 69825364451415) (lf 141303956250849)))) (node (node (node (node (lf 1597603) (lf 3482023) (lf 1597603) (lf 1597603)) (node (lf 127004935774371) (lf 123156577386536) (lf 127004935774371) (lf 127004935774371)) (lf 141300197728417) (lf 140202699612319)) (node (node (lf 1712273) (lf 3211577) (lf 1712273) (lf 1712273)) (node (lf 1433647) (lf 136354475212896) (lf 1433647) (lf 1433647)) (lf 12101532530700077023240) (lf 62129454243881)) (node (node (lf 6789122479188201341064) (lf 3457383) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 855785096552431766) (lf 14966989007) (lf 16175194319)) (node (node (lf 14966579351) (lf 12214255623) (lf 14966579351) (lf 14966579351)) (lf 106115557138605) (lf 123709622395033) (lf 208915598770236))) (node (node (node (lf 1368199) (lf 3293455) (lf 1368199) (lf 1368199)) (node (lf 31338833158153) (lf 16912908412) (lf 31338833158153) (lf 31338833158153)) (lf 97322144410151951708749891) (lf 141302345490593)) (node (node (lf 1946329107) (lf 3162439) (lf 1946329107) (lf 1946329107)) (lf 12819226791) (lf 8560226109437932765320) (lf 132506789404841)) (node (node (lf 102814874558611) (lf 3506547) (lf 102814874558611) (lf 102814874558611)) (lf 101717107974313) (lf 101553901283135817486237712) (lf 62129856946257)) (node (node (lf 106113677910169) (lf 10201735192) (lf 106113677910169) (lf 106113677910169)) (lf 69823216705583) (lf 122610245001371) (lf 210015244501054))) (node (node (node (lf 9887797121271134814212) (lf 3277083) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560118009301034123400) (lf 123157785346106) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 109964384813188) (lf 7047241797)) (node (node (lf 47832447049751) (lf 3244369) (lf 47832447049751) (lf 47832447049751)) (lf 132504104607919) (lf 981897982156300482) (lf 15973843114)) (node (node (lf 4093878293) (lf 3441023) (lf 4093878293) (lf 4093878293)) (lf 1531963) (lf 6107619411) (lf 141303419347121)) (node (node (lf 6644080675) (lf 15033171985) (lf 6644080675) (lf 6644080675)) (lf 140200551866543) (lf 1135030266232406172) (lf 141304359002305))) (node (node (node (lf 1695889) (lf 3506473) (lf 1695889) (lf 1695889)) (node (lf 3020251173) (lf 126457259802696) (lf 3020251173) (lf 3020251173)) (lf 118210990497987) (lf 13208337187768711561254)) (node (node (lf 7896026205551422750854) (lf 3490139) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12148056213) (lf 15906480325) (lf 16980484269)) (node (node (lf 4228128799) (lf 15435874309) (lf 4228128799) (lf 4228128799)) (lf 104466155389082) (lf 12617996332616565440534) (lf 16913465524)) (node (node (lf 810742502000967812) (lf 105563317338136) (lf 810742502000967812) (lf 810742502000967812)) (lf 96716463925156082222497824) (lf 69825364418639) (lf 9482770506747171700960))))) (node (node (node (node (node (lf 548883) (lf 3162371) (lf 548883) (lf 548883)) (node (lf 30239724216359) (lf 131951596797976) (lf 30239724216359) (lf 30239724216359)) (lf 11806208974138999439392) (lf 140202833862875)) (node (node (lf 1695903) (lf 3457325) (lf 1695903) (lf 1695903)) (node (lf 11879686315) (lf 119861129461846) (lf 11879686315) (lf 11879686315)) (lf 118211393151171) (lf 1071984270166769830)) (node (node (lf 31338296188949) (lf 3440993) (lf 31338296188949) (lf 31338296188949)) (lf 34638307680279) (lf 5436465223) (lf 69826572574823)) (node (node (lf 4228112407) (lf 16644087928) (lf 4228112407) (lf 4228112407)) (lf 68723570860061) (lf 122060287959190) (lf 8121024568))) (node (node (node (lf 565253) (lf 3211529) (lf 565253) (lf 565253)) (node (lf 127005338427555) (lf 139649252048936) (lf 127005338427555) (lf 127005338427555)) (lf 9445602264933595545760) (lf 9371950412022486253726)) (node (node (lf 1812127763) (lf 3277117) (lf 1812127763) (lf 1812127763)) (node (lf 7449468971) (lf 139653412798566) (lf 7449468971) (lf 7449468971)) (lf 128107132035271) (lf 7584161865)) (node (node (lf 7969822190145161560200) (lf 3342703) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524816023607) (lf 14966972615) (lf 140203907735759)) (node (node (lf 53328528793625) (lf 14362402902) (lf 53328528793625) (lf 53328528793625)) (lf 9298010295745849426076) (lf 1117015867454570648) (lf 17249050861))) (node (node (node (lf 79791760533807327459983364) (lf 3227925) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 101716168335525) (lf 117659958689846) (lf 101716168335525) (lf 101716168335525)) (lf 1613893) (lf 9445746397716005191888)) (node (node (lf 99516339658901) (lf 3424585) (lf 99516339658901) (lf 99516339658901)) (lf 35737416622125) (lf 1486230763086635074) (lf 136905372803241)) (node (node (lf 120409073901723) (lf 3219847) (lf 120409073901723) (lf 120409073901723)) (lf 101717107875993) (lf 132506252353743) (lf 13577312604388730732592)) (node (node (lf 123708011454621) (lf 12214255633) (lf 123708011454621) (lf 123708011454621)) (lf 106115691405487) (lf 122060489179290) (lf 141304358756543))) (node (node (node (lf 1679517) (lf 3359011) (lf 1679517) (lf 1679517)) (node (lf 1342097980676988962) (lf 109964048269376) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 56629748359235) (lf 1603340847951921220)) (node (node (lf 118207768879251) (lf 3473749) (lf 118207768879251) (lf 118207768879251)) (lf 7084346957107568115856) (lf 5436448837) (lf 8389533805)) (node (node (lf 14832345243) (lf 11274616837) (lf 14832345243) (lf 14832345243)) (lf 34638576050203) (lf 22817685572) (lf 9445818464107210014896)) (node (node (lf 93469629776035) (lf 16107315312) (lf 93469629776035) (lf 93469629776035)) (lf 9371810785588751548590) (lf 53332690034719) (lf 141304358904001)))) (node (node (node (node (lf 1335429) (lf 3227907) (lf 1335429) (lf 1335429)) (node (lf 56628540137507) (lf 12080971816) (lf 56628540137507) (lf 56628540137507)) (lf 141300197744825) (lf 123710025162911)) (node (node (lf 139273) (lf 3359031) (lf 139273) (lf 139273)) (node (lf 11879686309) (lf 136353804124246) (lf 11879686309) (lf 11879686309)) (lf 8486430125394151096454) (lf 1908841)) (node (node (lf 10330428900450345598984) (lf 3375461) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 11437260579666835849238) (lf 6375989323) (lf 69826572574767)) (node (node (lf 10805829783) (lf 1187847) (lf 10805829783) (lf 10805829783)) (lf 106115557187765) (lf 123709622509769) (lf 17249018041))) (node (node (node (lf 1613957) (lf 3260685) (lf 1613957) (lf 1613957)) (node (lf 8486285992611741450374) (lf 13423247432) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 4765294659) (lf 1585320401457250336)) (node (node (lf 82814444134824463330082835) (lf 3440961) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11879702699) (lf 139654620758136) (lf 11879702699) (lf 11879702699)) (lf 119311039013061) (lf 7047028777)) (node (node (lf 32437673615379) (lf 3457393) (lf 32437673615379) (lf 32437673615379)) (lf 35737953443865) (lf 1712209) (lf 16040911023)) (node (node (lf 53330676293661) (lf 16107044871) (lf 53330676293661) (lf 53330676293661)) (lf 35738356244527) (lf 52232909905947) (lf 16980484285))) (node (node (node (lf 7379454313395251101828) (lf 3408153) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 97318121824393) (lf 131953610063926) (lf 97318121824393) (lf 97318121824393)) (lf 565315) (lf 9445746397715736690848)) (node (node (lf 1237015) (lf 3162443) (lf 1237015) (lf 1237015)) (lf 35737416605737) (lf 13893214411) (lf 1117024664621465768)) (node (node (lf 981886983952629915) (lf 3441021) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115288703129) (lf 132506252353737) (lf 141303419363561)) (node (node (lf 8265006124671624773776) (lf 12886089792) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115691372703) (lf 139103053766861) (lf 140754602934462))) (node (node (node (lf 385041) (lf 3227941) (lf 385041) (lf 385041)) (node (lf 102816082649251) (lf 126456722931776) (lf 102816082649251) (lf 102816082649251)) (lf 56630151012419) (lf 1603340847951675428)) (node (node (lf 100615985488019) (lf 3408215) (lf 100615985488019) (lf 100615985488019)) (lf 3691405347) (lf 13758980293) (lf 68727060930605)) (node (node (lf 12684861589) (lf 12214255621) (lf 12684861589) (lf 12684861589)) (lf 11584834533905444192282) (lf 22817570836) (lf 9445818463007429755056)) (node (node (lf 3020234789) (lf 16912621692) (lf 3020234789) (lf 3020234789)) (lf 9371806279240076607646) (lf 69825498701903) (lf 141304224686305)))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 1597575) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 109962437656616) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 106115557171361) (lf 140202699612375)) (node (node (lf 1187977) (lf 3506487) (lf 1187977) (lf 1187977)) (node (lf 15906218149) (lf 136354072559706) (lf 15906218149) (lf 15906218149)) (lf 57729796874309) (lf 7047274537)) (node (node (lf 119307817394327) (lf 3359079) (lf 119307817394327) (lf 119307817394327)) (lf 104465954168998) (lf 7449862223) (lf 13503584176538181550126)) (node (node (lf 12819095707) (lf 11275395112) (lf 12819095707) (lf 12819095707)) (lf 103916399665325) (lf 119311441666201) (lf 1153058409375531192))) (node (node (node (lf 581639) (lf 3211535) (lf 581639) (lf 581639)) (node (lf 31338833174565) (lf 15436513382) (lf 31338833174565) (lf 31338833174565)) (lf 5570617411) (lf 123710025212065)) (node (node (lf 84672462880915) (lf 3359043) (lf 84672462880915) (lf 84672462880915)) (lf 11745452199) (lf 128107668971721) (lf 66527500509225)) (node (node (lf 10404368998033204142098) (lf 3391859) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11511308769138242404376) (lf 62128917192781) (lf 140203773452463)) (node (node (lf 88521357631641) (lf 16912539772) (lf 88521357631641) (lf 88521357631641)) (lf 69823350956079) (lf 1558295504352788506) (lf 69826438225983))) (node (node (node (lf 368669) (lf 3162395) (lf 368669) (lf 368669)) (node (lf 6789194545579406164104) (lf 105565599039546) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 630853) (lf 811043)) (node (node (lf 47830836387863) (lf 3342667) (lf 47830836387863) (lf 47830836387863)) (lf 106114751783085) (lf 13893198019) (lf 15906463915)) (node (node (lf 4093878299) (lf 3359103) (lf 4093878299) (lf 4093878299)) (lf 136902151184553) (lf 745555) (lf 132507057856721)) (node (node (lf 2617548835) (lf 14362484822) (lf 2617548835) (lf 2617548835)) (lf 105015911309487) (lf 1135030266232520908) (lf 141304359002361))) (node (node (node (lf 9961593105864873607174) (lf 3408169) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 837765199746654370) (lf 139650862661696) (lf 837765199746654370) (lf 837765199746654370)) (lf 98531217785703672605851654) (lf 61029942616103)) (node (node (lf 6715326495144419672198) (lf 3359067) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 11289668611578869858322) (lf 14832771277) (lf 16175177933)) (node (node (lf 1302559) (lf 14362386518) (lf 1302559) (lf 1302559)) (lf 104466222637210) (lf 12617996332616565440534) (lf 2072825)) (node (node (lf 99517413499043) (lf 12080840728) (lf 99517413499043) (lf 99517413499043)) (lf 35738356228129) (lf 52232909938719) (lf 141303956250817)))) (node (node (node (node (lf 873787397950718084) (lf 3514795) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 100617059377319) (lf 126455112319016) (lf 100617059377319) (lf 100617059377319)) (lf 106115288670369) (lf 140202699579599)) (node (node (lf 1204243) (lf 3359035) (lf 1204243) (lf 1204243)) (node (lf 3288719399) (lf 138553498501216) (lf 3288719399) (lf 3288719399)) (lf 12101532530700077006856) (lf 66527500755017)) (node (node (lf 7969714099905612644488) (lf 3506535) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 104465886920854) (lf 16040730831) (lf 16175194287)) (node (node (lf 14966841503) (lf 12214919222) (lf 14966841503) (lf 14966841503)) (lf 106115557138589) (lf 136904298930329) (lf 25502392380))) (node (node (node (lf 1630343) (lf 3326223) (lf 1630343) (lf 1630343)) (node (lf 89464347826477860678582308) (lf 17047126142) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 13356277955) (lf 123709890961617)) (node (node (lf 1946361877) (lf 3227975) (lf 1946361877) (lf 1946361877)) (lf 16040452263) (lf 8560262138234951729288) (lf 136904835915977)) (node (node (lf 120407060603027) (lf 3539315) (lf 120407060603027) (lf 120407060603027)) (lf 101717107974297) (lf 101553901350691461298487312) (lf 13577312605488510992464)) (node (node (lf 123705863954585) (lf 11274616849) (lf 123705863954585) (lf 123705863954585)) (lf 69823216705567) (lf 122060556427466) (lf 1720444884026638398))) (node (node (node (lf 1286289) (lf 3522845) (lf 1286289) (lf 1286289)) (node (lf 8560118009301034107016) (lf 126456320278586) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 112163408068740) (lf 7315677253)) (node (node (lf 84022336846697872777953286) (lf 3342673) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 106114751766697) (lf 1679437) (lf 130857723052202)) (node (node (lf 10478020867438799962132) (lf 3473791) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 34638710399027) (lf 5839151171) (lf 132507057660081)) (node (node (lf 87650737709102135901454371) (lf 15033573472) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 140200551866527) (lf 1826911) (lf 141304358969585))) (node (node (node (lf 1302663) (lf 3162411) (lf 1302663) (lf 1302663)) (node (lf 4094009381) (lf 131954818023496) (lf 4094009381) (lf 4094009381)) (lf 127007083520195) (lf 128108608413863)) (node (node (lf 1253401) (lf 3318163) (lf 1253401) (lf 1253401)) (lf 846777897163456660) (lf 15906611405) (lf 139104396091597)) (node (node (lf 6375612447) (lf 15436128358) (lf 6375612447) (lf 6375612447)) (lf 1548349) (lf 122610110881943) (lf 2039929)) (node (node (lf 810742502202318980) (lf 117657945423896) (lf 810742502202318980) (lf 810742502202318980)) (lf 11806208975238779568176) (lf 69825364418591) (lf 9482770506747171700928))))) (node (node (node (node (node (lf 548899) (lf 3187075) (lf 548899) (lf 548899)) (node (lf 56628003282983) (lf 136349643374616) (lf 56628003282983) (lf 56628003282983)) (lf 106115691421873) (lf 123710025195679)) (node (node (lf 1695919) (lf 3309873) (lf 1695919) (lf 1695919)) (node (lf 11611234469) (lf 123159664394326) (lf 11611234469) (lf 11611234469)) (lf 127008023044291) (lf 127558852591782)) (node (node (lf 10330320810210796666888) (lf 3473761) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 34638307581975) (lf 6376005711) (lf 62129856897103)) (node (node (lf 6375596055) (lf 16912523388) (lf 6375596055) (lf 6375596055)) (lf 68723839311917) (lf 118761685827734) (lf 8121024568))) (node (node (node (lf 1122437) (lf 3178765) (lf 1122437) (lf 1122437)) (node (lf 127005875298467) (lf 12215287862) (lf 127005875298467) (lf 127005875298467)) (lf 9445602264933595480224) (lf 1843297)) (node (node (lf 3422740499) (lf 3350935) (lf 3422740499) (lf 3422740499)) (node (lf 4228243495) (lf 136355548954736) (lf 4228243495) (lf 4228243495)) (lf 114912455614601) (lf 7584161833)) (node (node (lf 1269787) (lf 3375473) (lf 1269787) (lf 1269787)) (lf 31339772715033) (lf 16040714439) (lf 140203907735727)) (node (node (lf 53330676293663) (lf 14630838362) (lf 53330676293663) (lf 53330676293663)) (lf 9298023808193998979228) (lf 1117012018962432152) (lf 17249050845))) (node (node (node (lf 110512261243017) (lf 3277077) (lf 110512261243017) (lf 110512261243017)) (node (lf 92919941079177) (lf 119858981978166) (lf 92919941079177) (lf 92919941079177)) (lf 4899512387) (lf 8302034753247350751392)) (node (node (lf 702645114753925252) (lf 3457353) (lf 702645114753925252) (lf 702645114753925252)) (lf 35737416622121) (lf 1486237360290627659) (lf 132506789159081)) (node (node (lf 120409073868947) (lf 3375485) (lf 120409073868947) (lf 120409073868947)) (lf 136901614297257) (lf 123709085556937) (lf 132507192107241)) (node (node (lf 123708011454617) (lf 12215001142) (lf 123708011454617) (lf 123708011454617)) (lf 106115691405471) (lf 123709890977997) (lf 140203773386943))) (node (node (node (lf 1679533) (lf 3424547) (lf 1679533) (lf 1679533)) (node (lf 11745468587) (lf 117660629778496) (lf 11745468587) (lf 11745468587)) (lf 47834058006599) (lf 1603340847951921188)) (node (node (lf 100615985504407) (lf 3490133) (lf 100615985504407) (lf 100615985504407)) (lf 8855234388183685070992) (lf 7315529805) (lf 7584194637)) (node (node (lf 10805813397) (lf 11275378728) (lf 10805813397) (lf 10805813397)) (lf 11584834534455804051498) (lf 22817685524) (lf 8892402629997261095088)) (node (node (lf 1351717) (lf 16643981329) (lf 1351717) (lf 1351717)) (lf 9371810785588751548574) (lf 53332690001999) (lf 141304358772929)))) (node (node (node (node (lf 1597573) (lf 3260675) (lf 1597573) (lf 1597573)) (node (lf 56628540203047) (lf 100066832859176) (lf 56628540203047) (lf 56628540203047)) (lf 106115691323553) (lf 140202833862863)) (node (node (lf 270353) (lf 3408183) (lf 270353) (lf 270353)) (node (lf 12685025453) (lf 139652339056726) (lf 12685025453) (lf 12685025453)) (lf 8486466157489704943750) (lf 7584161895)) (node (node (lf 10330428900450345582600) (lf 3391845) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 11437260579116744491030) (lf 7449731147) (lf 69826438291535)) (node (node (lf 12819112095) (lf 1187975) (lf 12819112095) (lf 12819112095)) (lf 106115557187757) (lf 136904298930391) (lf 16712016089))) (node (node (node (lf 73735) (lf 3293453) (lf 73735) (lf 73735)) (node (lf 8486322024707295297670) (lf 14362771542) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 5033730115) (lf 1585320401457250336)) (node (node (lf 10134659219) (lf 3473729) (lf 10134659219) (lf 10134659219)) (lf 11879702695) (lf 128107132035269) (lf 66528037642313)) (node (node (lf 50031738740763) (lf 3482023) (lf 50031738740763) (lf 50031738740763)) (lf 66524816023593) (lf 53331750412361) (lf 17114718415)) (node (node (lf 53330676293657) (lf 16107233392) (lf 53330676293657) (lf 53330676293657)) (lf 35738356244511) (lf 1558297154224275530) (lf 16980353213))) (node (node (node (lf 237585) (lf 3424537) (lf 237585) (lf 237585)) (node (lf 128104984289447) (lf 136351656640566) (lf 128104984289447) (lf 128104984289447)) (lf 5167980613) (lf 9445746396616225063072)) (node (node (lf 30238247673875) (lf 3195211) (lf 30238247673875) (lf 30238247673875)) (lf 62126769446957) (lf 120410282221763) (lf 1117020816129196200)) (node (node (lf 1286173) (lf 3473789) (lf 1286173) (lf 1286173)) (lf 136902151184565) (lf 8265082710607389065360) (lf 132507192074417)) (node (node (lf 8265006124671624741008) (lf 13422362641) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 140200686117047) (lf 139103053766813) (lf 1153061708313116862))) (node (node (node (lf 647185) (lf 3309861) (lf 647185) (lf 647185)) (node (lf 11745452195) (lf 131954281152576) (lf 11745452195) (lf 11745452195)) (lf 56630687883331) (lf 1892455)) (node (node (lf 118208171532435) (lf 3424599) (lf 118208171532435) (lf 118208171532435)) (lf 3691405331) (lf 14832738507) (lf 8389501005)) (node (node (lf 14832345237) (lf 12214902838) (lf 14832345237) (lf 14832345237)) (lf 103916399583387) (lf 1761367) (lf 811091)) (node (node (lf 10773096719422698307588) (lf 17046683665) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 1581121) (lf 69825498701855) (lf 141304224686273)))) (node (node (node (node (lf 1335443) (lf 3416479) (lf 1335443) (lf 1335443)) (node (lf 96218610196643) (lf 117659019165736) (lf 96218610196643) (lf 96218610196643)) (lf 106115557105825) (lf 122610245099679)) (node (node (lf 1319057) (lf 3522871) (lf 1319057) (lf 1319057)) (node (lf 15906349229) (lf 126458870415456) (lf 15906349229) (lf 15906349229)) (lf 12101532530700077023300) (lf 66528037642343)) (node (node (lf 119307280507017) (lf 3408231) (lf 119307280507017) (lf 119307280507017)) (lf 104465954168982) (lf 14027448523) (lf 16175194343)) (node (node (lf 14966579355) (lf 1474567) (lf 14966579355) (lf 14966579355)) (lf 103916399665309) (lf 136903762043033) (lf 2072701))) (node (node (node (lf 1122439) (lf 3244303) (lf 1122439) (lf 1122439)) (node (lf 31339370061863) (lf 16107602032) (lf 31339370061863) (lf 31339370061863)) (lf 6644359235) (lf 141302345490641)) (node (node (lf 1220629) (lf 3424579) (lf 1220629) (lf 1220629)) (lf 12819226795) (lf 8560262142083443769540) (lf 136905372803303)) (node (node (lf 102815008792731) (lf 3424627) (lf 102815008792731) (lf 102815008792731)) (lf 11511308765289750265880) (lf 62128917192777) (lf 9372026984762097385646)) (node (node (lf 106113677910173) (lf 17046757502) (lf 106113677910173) (lf 106113677910173)) (lf 69823350956063) (lf 122610379350219) (lf 210015244632158))) (node (node (node (lf 630813) (lf 3195163) (lf 630813) (lf 630813)) (node (lf 8560118009301034123428) (lf 109963645616186) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 112713432342723) (lf 6913024035)) (node (node (lf 47832447000599) (lf 3178833) (lf 47832447000599) (lf 47832447000599)) (lf 106114751783081) (lf 14698537163) (lf 16040681643)) (node (node (lf 2214830101) (lf 3383707) (lf 2214830101) (lf 2214830101)) (lf 136902151184537) (lf 680003) (lf 132507057856689)) (node (node (lf 2885984291) (lf 14630469649) (lf 2885984291) (lf 2885984291)) (lf 105015911309471) (lf 1135030266232520860) (lf 141304359002353))) (node (node (node (lf 1302673) (lf 3424553) (lf 1302673) (lf 1302673)) (node (lf 1417261) (lf 119860189937736) (lf 1417261) (lf 1417261)) (lf 98531217821735768159698950) (lf 13208364209916567371846)) (node (node (lf 7895918115861830975622) (lf 3391835) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12685090997) (lf 15906513101) (lf 16175177901)) (node (node (lf 2214846491) (lf 14630821978) (lf 2214846491) (lf 2214846491)) (lf 855787295844155546) (lf 1540282755446358038) (lf 2039989)) (node (node (lf 99517413531813) (lf 100065759117336) (lf 99517413531813) (lf 99517413531813)) (lf 35738222010401) (lf 69825364451407) (lf 141303956119745)))) (node (node (node (node (lf 73733) (lf 3547567) (lf 73733) (lf 73733)) (node (lf 127005338443943) (lf 131952670539816) (lf 127005338443943) (lf 127005338443943)) (lf 141300197630113) (lf 140202699579551)) (node (node (lf 1543675923) (lf 3391803) (lf 1543675923) (lf 1543675923)) (node (lf 4228259887) (lf 131956831289446) (lf 4228259887) (lf 4228259887)) (lf 119310502125765) (lf 66527500754985)) (node (node (lf 7969822190145161576596) (lf 3162479) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1515577) (lf 13893198023) (lf 140203907735783)) (node (node (lf 8191210140627843104918) (lf 12885426183) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139101174472885) (lf 136903761928345) (lf 208915598770236))) (node (node (node (lf 1122313) (lf 3522835) (lf 1122313) (lf 1122313)) (node (lf 89464347826477860678582280) (lf 102266795671606) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 13624713411) (lf 141302345474265)) (node (node (lf 10182728842672787832836) (lf 3342663) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 16040583343) (lf 8560262142083443769480) (lf 136904835915945)) (node (node (lf 120409073885339) (lf 3252619) (lf 120409073885339) (lf 120409073885339)) (lf 106115288719529) (lf 114912858317001) (lf 13577312605488510992432)) (node (node (lf 123708011454623) (lf 11275477032) (lf 123708011454623) (lf 123708011454623)) (lf 69823216672815) (lf 122060556427418) (lf 1720444884026638398))) (node (node (node (lf 1417361) (lf 3178785) (lf 1417361) (lf 1417361)) (node (lf 1400875) (lf 131953878499386) (lf 1400875) (lf 1400875)) (lf 112163609419908) (lf 7315677221)) (node (node (lf 84023517546408279781031942) (lf 3375445) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 132503030833321) (lf 5436448843) (lf 15839346858)) (node (node (lf 10805813403) (lf 3506559) (lf 10805813403) (lf 10805813403)) (lf 34638710399003) (lf 5839151123) (lf 141303419314385)) (node (node (lf 11208532131) (lf 15435874321) (lf 11208532131) (lf 11208532131)) (lf 140200551833775) (lf 53332690034775) (lf 141304358969569))) (node (node (node (lf 1433735) (lf 3195179) (lf 1433735) (lf 1433735)) (node (lf 7315234853) (lf 136352864600136) (lf 7315234853) (lf 7315234853)) (lf 118211393167559) (lf 131407143297191)) (node (node (lf 18143619768341) (lf 3342687) (lf 18143619768341) (lf 18143619768341)) (lf 1499191) (lf 8707854109071898132676) (lf 139104396091565)) (node (node (lf 2080595991) (lf 16107044869) (lf 2080595991) (lf 2080595991)) (lf 35738222026797) (lf 119311441649815) (lf 991336)) (node (node (lf 1368103) (lf 119856968712216) (lf 1368103) (lf 1368103)) (lf 11806208975238779568160) (lf 105784551419033653416149022) (lf 9482770506747171569856))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3195139) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628540153895) (lf 138548666662936) (lf 56628540153895) (lf 56628540153895)) (lf 106115691421857) (lf 123710025162959)) (node (node (lf 927837191354318982) (lf 3227955) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12684992683) (lf 126458199326806) (lf 12684992683) (lf 12684992683)) (lf 127008023109831) (lf 1071984270166769830)) (node (node (lf 10330428900450345598996) (lf 3490145) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 11437260579666835947558) (lf 7449747535) (lf 62129856897071)) (node (node (lf 6375858207) (lf 17046741118) (lf 6375858207) (lf 6375858207)) (lf 68723839311901) (lf 999917878962077846) (lf 17249018089))) (node (node (node (lf 1220741) (lf 3195149) (lf 1220741) (lf 1220741)) (node (lf 127005875364007) (lf 12483723322) (lf 127005875364007) (lf 127005875364007)) (lf 9445602264933327044768) (lf 193520556818512)) (node (node (lf 3422773267) (lf 3375425) (lf 3422773267) (lf 3422773267)) (node (lf 7449468967) (lf 138554572243056) (lf 7449468967) (lf 7449468967)) (lf 128107668906183) (lf 8121032777)) (node (node (lf 32437539397651) (lf 3408241) (lf 32437539397651) (lf 32437539397651)) (lf 66524279136297) (lf 16040845519) (lf 17114718439)) (node (node (lf 35736342732825) (lf 15435874311) (lf 35736342732825) (lf 35736342732825)) (lf 1564735) (lf 1117015867454455960) (lf 141304224653533))) (node (node (node (lf 6198790635083801870468) (lf 3227927) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104447402149) (lf 123157516910646) (lf 128104447402149) (lf 128104447402149)) (lf 4899512387) (lf 9445746397716005191840)) (node (node (lf 810733704834072708) (lf 3490121) (lf 810733704834072708) (lf 810733704834072708)) (lf 62125695688745) (lf 113813212455107) (lf 136904835670185)) (node (node (lf 837756402579759250) (lf 3391869) (lf 837756402579759250) (lf 837756402579759250)) (lf 136901614297241) (lf 132505178579145) (lf 141303419363565)) (node (node (lf 7084274890716363292816) (lf 12483436602) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 140200686117051) (lf 139103322218715) (lf 140754603065566))) (node (node (node (lf 918828892453732484) (lf 3178789) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 11611234467) (lf 119859653066816) (lf 11611234467) (lf 11611234467)) (lf 56630151028807) (lf 1603338648525766692)) (node (node (lf 118208171548823) (lf 3539285) (lf 118208171548823) (lf 118208171548823)) (lf 8855301943827497320592) (lf 7315497029) (lf 7584194605)) (node (node (lf 12684894365) (lf 1474565) (lf 12684894365) (lf 12684894365)) (lf 11584834534455804051482) (lf 186922480205844) (lf 9445818464107209818288)) (node (node (lf 2751766563) (lf 16644186232) (lf 2751766563) (lf 2751766563)) (lf 9371810785588751483038) (lf 69825498701911) (lf 141304224751857)))) (node (node (node (node (lf 1204359) (lf 3293443) (lf 1204359) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 102265856147496) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 141300197744817) (lf 140202833862815)) (node (node (lf 401425) (lf 3424567) (lf 401425) (lf 401425)) (node (lf 15906250925) (lf 126458467762266) (lf 15906250925) (lf 15906250925)) (lf 1646665) (lf 8121032807)) (node (node (lf 88520954929301) (lf 3424613) (lf 88520954929301) (lf 88520954929301)) (lf 105015777091751) (lf 6375989319) (lf 69826438291503)) (node (node (lf 14966595743) (lf 10200743943) (lf 14966595743) (lf 14966595743)) (lf 106115557187741) (lf 123709622509721) (lf 16712016057))) (node (node (node (lf 188423) (lf 3326221) (lf 188423) (lf 188423)) (node (lf 1384489) (lf 14631207002) (lf 1384489) (lf 1384489)) (lf 5570601027) (lf 193520556703776)) (node (node (lf 10403094675) (lf 3522881) (lf 10403094675) (lf 10403094675)) (lf 12819243183) (lf 128107668906181) (lf 66528037642281)) (node (node (lf 50031738707987) (lf 3539313) (lf 50031738707987) (lf 50031738707987)) (lf 66524816023577) (lf 62128917192783) (lf 17114718383)) (node (node (lf 87045020344130017658339344) (lf 16643981319) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 69823350956091) (lf 1558297154224275482) (lf 1153060608667254972))) (node (node (node (lf 368657) (lf 3490073) (lf 368657) (lf 368657)) (node (lf 128105521160359) (lf 138550679928886) (lf 128105521160359) (lf 128105521160359)) (lf 5167980613) (lf 843875)) (node (node (lf 47830433718291) (lf 3244363) (lf 47830433718291) (lf 47830433718291)) (lf 62126769446953) (lf 13758980291) (lf 1117024664621220008)) (node (node (lf 2214830107) (lf 3506557) (lf 2214830107) (lf 2214830107)) (lf 101716973658265) (lf 8855446076609906966672) (lf 141303419363505)) (node (node (lf 8265006124671490523280) (lf 13422960712) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 140200686117039) (lf 139103322218701) (lf 1153061708313116862))) (node (node (node (lf 385055) (lf 3227943) (lf 385055) (lf 385055)) (node (lf 12550791339) (lf 136352327729216) (lf 12550791339) (lf 12550791339)) (lf 56630687948871) (lf 57731273482311)) (node (node (lf 118209782145171) (lf 3473751) (lf 118209782145171) (lf 118209782145171)) (lf 3959840803) (lf 15906480331) (lf 8389500973)) (node (node (lf 14832607389) (lf 12885426181) (lf 14832607389) (lf 14832607389)) (lf 105015911211163) (lf 52232641470535) (lf 679987)) (node (node (lf 95119098552483) (lf 17046839422) (lf 95119098552483) (lf 95119098552483)) (lf 35738356260921) (lf 52232909938767) (lf 141304224555201)))) (node (node (node (node (lf 1597587) (lf 3449251) (lf 1597587) (lf 1597587)) (node (lf 100616656707747) (lf 119858042454056) (lf 100616656707747) (lf 100616656707747)) (lf 141300197728433) (lf 140202699612367)) (node (node (lf 1450129) (lf 3178809) (lf 1450129) (lf 1450129)) (node (lf 8707709976289488486564) (lf 131956428636256) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 12101532526851584983048) (lf 62129454243913)) (node (node (lf 119307817394325) (lf 3424615) (lf 119307817394325) (lf 119307817394325)) (lf 101167352037526) (lf 14027448519) (lf 17114734831)) (node (node (lf 12819095703) (lf 1474695) (lf 12819095703) (lf 12819095703)) (lf 139100906021045) (lf 136904298930377) (lf 25502392428))) (node (node (node (lf 1237127) (lf 3260687) (lf 1237127) (lf 1237127)) (node (lf 31338833174537) (lf 16644472952) (lf 31338833174537) (lf 31338833174537)) (lf 6644392003) (lf 123710025113761)) (node (node (lf 1677893651) (lf 3457347) (lf 1677893651) (lf 1677893651)) (lf 16040452267) (lf 7969930299079227113608) (lf 132506789404873)) (node (node (lf 120407194837147) (lf 3473779) (lf 120407194837147) (lf 120407194837147)) (lf 106115288719541) (lf 101553310987325458780586000) (lf 1974385)) (node (node (lf 123705863954589) (lf 10200743953) (lf 123705863954589) (lf 123705863954589)) (lf 69823216705591) (lf 121510733373595) (lf 210015244632126))) (node (node (node (lf 630829) (lf 3244315) (lf 630829) (lf 630829)) (node (lf 8560118005452542083208) (lf 117660227125306) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 918844288368394372) (lf 7315726435)) (node (node (lf 47832446984211) (lf 3211601) (lf 47832446984211) (lf 47832446984211)) (lf 132503030849705) (lf 14698504387) (lf 15973843146)) (node (node (lf 4093911069) (lf 3408255) (lf 4093911069) (lf 4093911069)) (lf 136901614182553) (lf 679955) (lf 141303419347153)) (node (node (lf 3422855203) (lf 14630920282) (lf 3422855203) (lf 3422855203)) (lf 140200551866551) (lf 1135028616763637916) (lf 141304359002337))) (node (node (node (lf 1433745) (lf 3457321) (lf 1433745) (lf 1433745)) (node (lf 3288703019) (lf 123158724870216) (lf 3288703019) (lf 3288703019)) (lf 113812943986883) (lf 13208364209916567371814)) (node (node (lf 7896026205551489900678) (lf 3440987) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 103915996881045) (lf 14832738501) (lf 16980484301)) (node (node (lf 2214846487) (lf 15033171973) (lf 2214846487) (lf 2214846487)) (lf 103366643761306) (lf 1540278906820018198) (lf 2072757)) (node (node (lf 774711505958748292) (lf 102264782405656) (lf 774711505958748292) (lf 774711505958748292)) (lf 35738221944865) (lf 69825364451359) (lf 141303419248833)))) (node (node (node (node (lf 172037) (lf 3383707) (lf 172037) (lf 172037)) (node (lf 127005875314855) (lf 136350717116456) (lf 127005875314855) (lf 127005875314855)) (lf 7121298999747529801888) (lf 8265145767599913156766)) (node (node (lf 1812111379) (lf 3440955) (lf 1812111379) (lf 1812111379)) (node (lf 7449485359) (lf 136354877866086) (lf 7449485359) (lf 7449485359)) (lf 128106595147973) (lf 57731273269289)) (node (node (lf 7969822186296669536392) (lf 3285391) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35737953558569) (lf 14966972619) (lf 132507192058063)) (node (node (lf 1318945) (lf 12886007872) (lf 1318945) (lf 1318945)) (lf 139101174472877) (lf 1117015867454570696) (lf 208915598770236))) (node (node (node (lf 40134926082057) (lf 3178773) (lf 40134926082057) (lf 40134926082057)) (node (lf 89464347826477860678565896) (lf 105565330604086) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 13624729795) (lf 123709890961569)) (node (node (lf 99516071190675) (lf 3375433) (lf 99516071190675) (lf 99516071190675)) (lf 8781505959783715651750) (lf 8560262142083443753096) (lf 128108608430249)) (node (node (lf 102815008776339) (lf 3449251) (lf 102815008776339) (lf 102815008776339)) (lf 106115288719513) (lf 123709085573321) (lf 13577312605488510795824)) (node (node (lf 106113677893785) (lf 1474577) (lf 106113677893785) (lf 106113677893785)) (lf 69823216672799) (lf 999920078253801626) (lf 141304358887647))) (node (node (node (lf 1679505) (lf 3211553) (lf 1679505) (lf 1679505)) (node (lf 32438747504683) (lf 136351925076026) (lf 32438747504683) (lf 32438747504683)) (lf 1630279) (lf 7315726405)) (node (node (lf 87421443301523) (lf 3391829) (lf 87421443301523) (lf 87421443301523)) (lf 132504104607917) (lf 5167996997) (lf 15973564586)) (node (node (lf 10537361557) (lf 1187845) (lf 10537361557) (lf 10537361557)) (lf 33539064487963) (lf 6107586627) (lf 132506789224625)) (node (node (lf 11476967587) (lf 15436226662) (lf 11476967587) (lf 11476967587)) (lf 140200551833759) (lf 53332690034767) (lf 141304358969537))) (node (node (node (lf 1695879) (lf 3244331) (lf 1695879) (lf 1695879)) (node (lf 7315365933) (lf 138551887888456) (lf 7315365933) (lf 7315365933)) (lf 127007486189767) (lf 130857454854342)) (node (node (lf 31337759301653) (lf 3375457) (lf 31337759301653) (lf 31337759301653)) (lf 34638441930775) (lf 1695823) (lf 1135039063399170220)) (node (node (lf 4228112411) (lf 16107217008) (lf 4228112411) (lf 4228112411)) (lf 68723839311931) (lf 122609976533143) (lf 8121024568)) (node (node (lf 30239321546787) (lf 123155503644696) (lf 30239321546787) (lf 30239321546787)) (lf 11806208975238779502624) (lf 123710025195735) (lf 9482770506746634698944))))))
set_option maxRecDepth 524288 in
private def p2469668 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x158a318c63115ea30b440f89e71862272a40fc9d3185a279c57a85db103e2f9e4dc877d0f021a2c19889bd17e22e544ef48e9812e025418e832917cd207e2a88099012a024c090811b06a20c7405a89bd181a237440f88e90ae21e0c22f868b0d663072618c09501262e444dc8bfb024130be1bd879a966b2cd46064c2d8eea2702615c8e9103e23fc3144c29835a18a2613c77313cd2bd62ed8af51381308639387c895eb2bd46108c258eea279a610c0cb13a6154404c8095012601d44c6857511d2207c46e85630886308407b8123063a0d3c6124c218886308400b80e11372309c22889ce984f02640498079131a12fc25b868b091a2fbc3c14c258f0626f434586b3184712fc4e74c21812a024c03a898d01ea03e419d812295eb032c4e980b50aa22bd260fc0d50ae9307625e89ce98371bc43b34c19859e1cf260bc4510ac530563808764982715442b14c118e0219d2607c09701260d141d04c0d8aa215925f8c09701260c741948bf098171a3c3c14c09844a1a22457c2250d09207640e88ae980f179c3da4c058aa215945c7879e98071e7c40bc817121d300629a874297ff025c049834504b52ff619b842897f70c743c04bf9889e198a5fbc0d517eb0ea41844aed8aaa155c56d48079286201a404c80908962bb2419c83300e52fce35f867e904b209402c4be98132025c34586a117d12fc612c821f13892fbe35f8331137920162288662900720144014bed88d215c25f3cbe713892fae18e837b0852272a5f4c76b13c52f9e1e6842697cb114433189110ac524860398711107223ec49048cb9282232a5f1c43d09d6116a5f0c79b128a207c4a98ace97bf0cf41d0c21f04b10e7e1d0839e97bb1c84111868097b70cf41894bd98f8e1f2c1e88b0c976f121c5db4bd7890a2f5c33f85890e421c7c078808697af0064242867f0d0a1c841144bd589ee116a5e9c7210ed1172e2e685ca8f9f0f3c39287ce97a31c8c2a08768979f0f343e54bcd86a207140904bcb8b32192a5e4c47f0cfd2f1e3038642978b1c5433f4bc38d6e1a025e0c2e10841205640a89010c512efe0f88bbd842a095a5ddc47d0b09231649688c4977311f42c34bb78e3e19fa5dac1fd0d112ece112831697630edc5bf4baf8f2e2eb6596894497571c5c5854b9d87621ee25cccb210ae123b649f88ec966b2ba42b84b1b92aa23a24b7cb17121525ae370825d0db123f658d898111fa25ac5ce896f0196259c19b8317166a0cc45cc8962973b2c6c5ce4b6f8a0a2dba5b5c34916ad2cee1a48b3a91fb2c6c5b54305860a100241dc8fd102701cc409883a97530e9c5bf4ba78ab217742d74ba591be25244804ba38dc61e5a5d0c70d0f6921d649f8874973f254c40f890b0ccd2e765c88980973712042c24b99843e2e5e4bc8b958d1e1df237dc6fb0ed51bf637d86fc97270f345a04b91865e1e025c7c81711c12e363818b8b8c9e19d25c4c64f0cf12e1e32787030d1a19da5c2c3c106292e0e10f868097030f5c1b94b7f8bce1ee25bec61b0e621f1a5bdc4810cfd2de610f88e496ef2cb447f4b758a02130a5b9c2b9010d2dc61e5831496df141c3da4b6d8bfe160a486c94912191bf637e806696d726045b4c3290f01213e484884e964b2c944ae4b678c121f2a5b2c4810b0d229e1bd83729117222c4aa88a690a725044294b6383360fa25b0c7b90a261eda5afc6130b7921564a1885496bb1b8c3468b1296b715c428887b496b31c243da4b5785c2109a1cbc39706e52d4e011801f16a52d5639687c696a715442b3487786fe1e6a40cc81910ed2d4630884d50b852d3e1c88372969b008c00f856a969712142c449479292251a5a4c21f062d2d1e1e38ad0968b17843dc4b438bb6160a5a0c33706292cfe2a5864a967b1a743c14b3b85c210a259cc7170f8d2cde26b85c2966b1e045934b3385c209621cfc39f00cd239619c83169037206c4724b318ace2446488892d11c52cbe4a488de965b25544a94b2b8c261622437c93d10dd2ca638a86809137207c44d4b2796362602592c497118f206c4634b2388de15c42898674964323b449f8958963f120434248bb927a22ea58ec5590bde11bc2b84b19866e2c6258dc77512cd2c661ce8428962f25544894b1588a2199a589c64f0cc92c362928b0c962309c436f4b0f8e2a1b7a586c2bd010d2c2e3ed87c6961313bc2e04b078e462c163ea87c69607036406b8ac8923324b448c4b0187b618743e84aff828a16f257ec3c506e52bee40c891095f303541844af7840e0c1a57ac57515e71594574cae911d12bc627d86d695df1f5438b87c895db201c0034aeb902a237c2b24ae9903e23722e5c5cb00cd2b9e1ec837895cb1b6436f829509de019a571c5930b092b8615c81e295bf1f4c3e548339066209e02c8809104d200e401800695bb135c36e4adb800e0164401894110492b664aa888a8df31be44184ad791961be64a088d48def1be437b806695ab1354569c6170b752b461c58372959f0edc3db4acd89021602565c7a50f952b26105820d158f001c0398807128620ca562c83300e5205e40b894a958710f436b4ac18efa1e0434a832314d92afe240821f0d092af6350877e95770c8c3c04ab98d2a1df255bca330d2a28d255aca3f15670cb45064ab1944a2abe1918a28955b2ab454f868d15492ab634786a11539) (ReplayFast.packedGroup 6 0xd5c67647cf867e330229bc7e30f9d0b4604782d0835f02340d741b1811a06c20f6c02103d9037601780dc81b700bc06d421180620842107c031041d084e018821288e300cc2384475806611d2239c03308e5010e0488536803b00740214041803a010229dc0910a7514e60488538817b007c05e4cbf850a33d2607c099197d2f5635e8c0e805700ac5ea448d80761232244c03b0911122e01d848a88b300ac22c404b806a012a2a6c0990a99153e04c854e818b009c06240c7804e031a172c09705c90b8e04b82e2838f02540e341cd812a0732023c035008d073e04a81ce809300d402441c9812a0722586c03b161903ce01b80f281eb00dc07a40f7806e03da114c039045103e601b80f88193009c06442e7812e0b9a0fdc02903f5072e04a81ca845b00e4116422b807208aa22dc02b08b5115e015845688bb00ac22e41f9805207e20fbc02903ed337e04a8cde99ef009c67b4be380562f8a69bc16f0bb234d603283a49a6701140904d318a7a12da697c5170cfd34b624386889a57192432181c50b4934a626a86d69a4f149c28c87689a4b1a9c3be4d2389aa16ea690c4d50e521b5a68fc0450979347626a85289a3701140914d19832a0dca68bc5490c91345637986f500cd20c641880729a27132c36b4d118c061f2a687c2a9054e0c1a686c3bf1a1717b43dc482d80b223ec4164d098be2341e2ac85709a0b1db43314d038ec613d43b44d01928e23aa5f9c48117e5201e403800699ff0c743bf4cfd84de0dc267dc3290f0533e6363859d0f2533de057815f018d33d60ef81f899e7011408c4cf1833e107a677c7270d011be629b870b0df1254e4a9873c99db01142ce812099d711fc394867e99d31c9c3e84ce78416195433b46f98df201ca672c27106e1338e2ed858099c3184c3e84cdf831205740e449258dc63362489c92512253376269844099b71fdc2a5876899b31cf43cc8947124d335e1bc837102c22b9266ac74319a71b8436c48b9928222e2668c21f0625333e3528c18999b0ba41db836699972b3c3db83e5875e28fa1f1c3e501020f8a664c69b0ef9331e4a589030f36055c3144cc5877e245e2fd87b88ba3245c49f89590f6d173e2e785d100cd330e0cd83e699830f2c0728314997f13d42a64be58c9e2f9265ec31f19770ba465cc3a9060d24ce499877096e700e45b94cb78e4a0f643e44cb585ae1c943b44c178aa6305a659c3df0f9532c61ef861d0f95308e4d8808697e3065c2c44831928220c246fc77111be15c257ac71d13c523863e887c7078e200202dc9df15ea27ac61689e7187a016c4ed85510efa1a2c35086a70d52278c4e789bd19161e5c4a5893f11c2158c3c0844317e2308c2cc89b880b72bd402d491d92822472657c07301b620dc48f88489223158c4888666995b0f5c18d47d38fa61f1a655c2cf0e8532a6346866299431b8c6504ca7927e2382652c6e319471544650c4510ac6327e470893f193b252c3cb405b80be016c31285d899372444331490f927e243a426c93f1099325e64b895a993310fc2e14c3d987a315e61689e6988f1b8c5c68c570f2d230e49f88c2987b274c02d805f188e32643be85d90d1618c404c8097012a024c61e864b0b16163c4e789b90d361acc5c889df137a2f7c4e54c3d987a278c318863d0fee160c4e580e9172226e264cc781193227143188099012a016c02f83290bb226e42c7864a993327143c08c3d13c6016c02f83230bb21fdc4e548959162225264bc9190ce9311e4e98c3d13c61df43458c46987b30f464c8593192d326664c87a5193226e458c8780993330f402d805f0bb2162c64bcc4b139d201632786e31009304660886d6992b11442b54c9386a2107a61ec77d0d5a30f44e74c918faa1c743e34c8f88d232362b8867511df24644774c1b8132025c60d4c8b8132025c3708c898e2a1d92643c2190d01321638087b6987b0264049868b0d2a30f425e4c8388be15c2640c95b0e8224ae496892a98ff0ebc3db4c7d81aa0c8460f83b11127224c1844c7b86122c0c1834835906a01ca63cc7170f992c6619783291396271458c89c091d323a44e54c778e4e1f1a63ac7d51671306e3808c1a98e71a2c3be4c718e021d9a637cb770c5131b61988bf1137931ae34d89de920f24244834c6984e20de2633c5c30daa0de2632c7171001318e3ef8097012a0f341a0842698bf317c4de4c61819615d262fcbdf13bd316604c809718b131761eb87c898b72c6c47f4c598e2e1da262bcb171289254e4a9892592aa249262acbad0f35314e3cb8bad0f69308e04c80930d161a9c6114c518c521e6c627c9471201313635e89bc98971ab43be4c43874e1cf438087c887e30fc431446318c62310c4f18c470d161dcc624c77d13cd311e3788099012e311c38a876b13be1f9c5ca89e6988f026404b87690f4e1d92622c6b50ed1310e318877313ce3106350877c987f2c5c46e4c3d8902277a61dc0990126120435d8591097930e61038676986f14d43134c3592b2223e49f888e98672564618c93f122d30764ae881b0ac52fa607481209633025c04a8b188c6318c402f805b0bb217fc2eb463180f201d45f486310c412fa602f805b15ea176430185d695eb1dcc3d287a913ce2ba65f4877c912723c4484889291bf23ac4a48932902b205446f481f8aa211a4228857115d2)) (q (ReplayFast.packedGroup 6 0x2cb44838dbb1b0620d4418886f11aa373c31487b50c4e067c211842706f60b046d2805703d61bbc6c382810a72098435287030425369631481a9132a26fc6c18da49b9f26541dc83bb137e20d442383af14520edc51285db0bce28b46e68dc9020f0e0c05d81a902b603740834dcd8682372e0f586ef1b0e28ac2c885810f2612043458b13146537264ca89bf1b4b2b144b388270dda361656288271062361422980b71b4a367c0f386689b7728a41a089bf132a27044f98d8f145a179c6d64d97875e28a41db8a2506820ee41dd83a7137e26544b383590f361e5c1bd838107061b842118421033e1bb44138ac50bd618a447f8b2d0f6a2e843808709146628d435a86d905be0b646cb4db98dae1d845db8b7b1b7135a66c188311b7621742728d6895db361c22886ed03ce2bb42b14dc781fa18a26a1c83102aa350a6e2c4c10dbd370e5d687b89313130c46980591312001a6e0c01111e136fe00888fa84f3075413c82629b7b02742ae85749b77209c6c18ac49b7313442a640a38aba028c2ba4213842608ea6dbc859026536d60bc86289b6716546b54db18d821e4a5adc5f916b536be2888570973317e45cc8ba09b5b18a43da8627033e141c211842710620a3442e83a3029a06ba6c1c5eb1b0511264188449158936ae05d810c9b53081c5124da78d6e2dea6d2c0bb016e11264128449100d368e24085889b4312043444d9f8ca619444034d9d867e0c5406580e9145a366e2f38d7c9b3315542ab880681bb028c06e4d978d0236560f082729b27329c6064d91911a255c18487b91687032c5a14d8f86aa16543c987cf01d2160c2c28315062e184433d83c9002208aa6c6c5511519362e0748b9b8b262e6a6c4c225090e35e26c3c4510d56158c3b68b149b0b20c441284530ad511262aa84490ac5360e5b786269b0311443354d7f84ce1b626bec5510ae935ee2a888649af3004c00780389aef00fc24d4d53941628e43b98d529aeb158c2288a2a9ae7120435b8bc49ae315542ab88028ac315844054475885611d26b7ccf50efd35b64ee89a7106535ae07485829ad306bc3174d67840a080456345318a62189a6b2c33f1ac703a418a4d61920e189a6afc52b09293576174831f060d215e42188569ab70edc1844d598a2e15326abc3bb077220ca6a7c2e91a9d35560978ada93af0244046862c919b216446684c291a3275c009800f002223426a9cd41146d222e167888a9a93193c3298d489aa3261c6a7c8b512ad35360d78d4b902221826a4c0330a1211cc00388bc9a8f114c2b14d45945e17745164d3f8ca234fa6a1c85d035d3506354877c9a7f194c5634841958a210405e4d3d916e130a69dc5590ae934e63c08cf994520cb45054cf594160c9c5124cbf85d20c1a623c5190a4612f25c6c3a906fe0fea5a7c27119ad26d6299852f106526ce5ca8a86895712ac2578764936326c4506833113e926c6194832713e126b615b82bb03c526a61118688934b09c468a86d89347345436b499f810a147c36f893904e5266e35b867e932f148c28f8440931b00ec01b858481ef066407b43e5931a1ee44c383e4932706540a3498d94a62e7451e4987876e1ee24c2c0810c4125d63a587510dad25ce0cc80f88093024c024496192c2283419089f092c30cac18f89f492ab03bc18a494985061b624a1c063028d250601d80390d1124fe36b89390dfd24f652688fb03c20c4a1a3c9f3068e289249dc3a9063e0fea49cc6d705121b7a49bc1ad0656100a445c2e907520c7c103830711160fea49ac1eb162524ce3468b8c803725fc00d493192e624c2496c9711259247e4b6891e9213261448448fb930623ea47cc98711f123d64b488f491e725ec47948f192ca23c2468c97511a122961e08b4e810f25844524035804a00d2025c029197d0126012804a808f00940234041804a012200ec08b003900b60458040803b00b400e4041805a0102009c013010d00460088086801f003c043401b935a006a498c9a3003524b64cf801a923f266c00d49099366006a47dc9b1003523e64da801a91eb265c00d48f39352006a478c993003523464d2801a914b263400d407d80fa006a03dc07b003500ee01d801a807300e400d4035806a006a03fc07f003500de01b801a80b3229402c4007914a001a039c8fb00e5203e47d880e9057247c4154811923e2042406c91f1019233648f88d0906f24f441b480b927a202a435c93d10d5211e49e8846908724f442148b79286233243ec94310f921a64a188689083250c420487b928221ea432c93f10c920f649f883c83b724fc0ed48b5929224ca459c94911e922764a4889c90c72554431483992aa20e2417c955105d22c64aa88f282b722c40ad40ab916202aa450c8b11141214645888509113242447c4887921223c221cc92d08710a0649682808ee324ec3b8488392721dc2432c9350ee1218e498877090b724dc3b84439916e10e241ec8b5087120e6459843885e722241794837910e0bca140c8830501076e43281da905f218c0ed415b90b6056a055c83d015501ce41c8072905720dc0394059905e0162414c82900b120464158058800f2044003480f901e001a406c80d000d202e405800697cb1a346234bd78d222f92581c01317ad2b260178b02900b00c456446978d2e20125ecc03b17b133b61ab8cf89983) (ReplayFast.packedGroup 6 0x1a044cd822708fe1f3c6ea4213946e28c41db8a250426176c2f38a2d0e9e37726efc3810f311d3e4e08a0b0d161acc34e8a2b1466120458188af0b1203bc47a4213946e282c1098a2b0e9e37763be8a3699e3248c388474f874e28dc5188ddd0e021d3c3da895712ba251c48387810f3618a418e837b19e137761db8a25141628dc34e8a330d160e9c4b4868113360894113847b08fe25046ea80eb1bb72fec18a4dd394721dcc6e94c8199021eda499c7b712b230c44994dd9865606b42004dd3946e28e450580cd1ba233e43f68a350d5e1df26e8c781146d373e2c98d6a9b9b081c65f46558caa080433b4dcb887a13ac22b4dc98aa616b26ddc9070c5536762b884959b3a12526dcc5530ac536b60d5862890c321840d84da5928e223264bc70d08ce325c5d0455b8ab615c24dac0911369367658d88be9b2f15442b84d858d762dea6b4cd7901d60c5221ac43508e5356e36b87a70b75354e45888fe9a9b0ebc3dc4aed95da16ea6a5c3b715f134fe09485ae96e300fc24b4aed832a170244cc1af10c320ac4304847844e1a2223ac4c10dad1116110831286c719fc543435d913a22a2199c03f093211d424d40cd9aa6033451d42818e1a339a130c3bb07722b1211cc6290c4e06bc2728d4a846f1bbc49a41db85d2356a083c3af1bad04163dc83b907761e6c3cb86271b060e04272883281bb33d43c040cd937e259c51880cd145e17842a980dd12b2255c4ae89471166241c3cb879b0b5e16b413f84e107060d7c02c886511a610dc26185010c4d03765178553146217844df899512ce1ee43da83bb077203743cb879b04fe1bb41c1835d104e16bc56288b111fe360a06ec94b128a22c42d785ad025e0d842868d3f10c903365188a0b019a041c51b8333064a289406e895912ae25744878ca7128e241c3cd87971b2e374c1bd838107062bb206ec107146e282c0668333064a28941958a2914620c744df899512ce11144a5894d129e25444878ca7120e360c06e8b7f0f6e1ee451685db0bda2dc46e58ac51062361446a8055017606a42b2856b0c5e1db46cc845103ce14e435286e30cc903766c18ca7121e0cac514831d137e26544b383a707760ee456280dd1b4a18a41c0819f020607ac37784270aca0b046cc8261050103764ca83bb137e0ee441a8847158a2134653890f064a28941958a2912ce176c2f38a2d1b9a37241c180bb035215940ad876d0ede36641b180dd020a08e411b81da888b282c0668333064a28945188107146e365c6e987b88667041c51b80cd063a28c44df896714160ccc512831f088a25644ab895d121e329c4768947120e1e6c3cb83810706374451685e70aa2304c2ba862909ce03646a64445819a282c5188107066628941db82e913e628dc18e8b7f0f6e1ee451685db0b2a160c3c980cb088a252c4878ca7111e0c34119820714661aec6c38a2a888b1e6c3cb8381070636e2199c9f3146e26fc4b382fd088a15344ab89470f361e5c43b838107060ccc3768827113115365bf87b9145a176c6d944458f2a0d641d383bb07720ebc6cb8945129e2cb44838dba820f033418e8a31137e259c5058cf919ea0cb419889f3020e11144ac895712ba329c4768947120e1df43cd87970d3a1acc1c08383146628ac6c58a2d0bce15446e7444593e628c45bf87b9145a176c07485830b2628ac109c6b30ef9080e3b086d703ff13a42a6410793e626fc4ca879506b20e9c1dd83b9020e25144a78b2d120e1df46d6869d0d66179c5198a2b1b1628b2083c3b907760e9c4f989bf132a259c3cd879707020e0c083890312b235a2083c8ed1b39033651889bf132a259c5058781146e084c101894b128a25444a3890f194e21344478b2d103a2dfc3db87b916c228b42ed85ed1b1e27cc6eb8a29020e28941748309197e364468780cd03fe164456288351b32202c51584450ac5041e5188a2d0bda176c4df899514160bf41a08b71106a211c6e581071b0b28c42f68a0b1b7236126ebc37f035a0ff26c2c9bf132a259c6c28b7186821c0414c870f0e1628cc51a86b50f2619fc5db857d16e237526c7cdb30b2a28941748d90840728c45058781146e084c4df899512ce1e6c3cb837b07020e0c6c782030f7225644ae890f194e223c48386290c4e13944128aed144a0ba41848cbf01fa07fc6b8856495db259c4df862709ca209c46b8629033e21dc51489950682108c1e483cb1baa13fc5d18aed0a7137564e0800f0026004447a42039462282c3c08a371b1e1e6c1c183810f2e084c4df899512ce17b42f58dd3144a0ba46dc87b712b2329c4478309197e03340ff8203089136e651885e7145a17ac2f686e1137e26544b38db9158a1bb44134dd39462179c51685eb0bda21dc51487970dc21e6c1c18381137e26544b383410dda209c5628db90f6e25644878ca71ba326fc4ca896717462bb451a8a2b0b2236c26dcc7010e1e1c2c5198a350d6a36e26c7c9f30f360e0c1c088770f2e084c4df89671b1e28b42f3855116fe25644ae8ca711da241c6e7cc130aea18a4273881110c205dc0d74d8f90ee28a41aa879b07060e043cb89bf132a27044b38a0b1b1e1654512879305d22e8c6c88a35121a2cbc3608aed1455084e4df899514161e541ac83a707760edc1dc83af144a28a41a08d97129625344a2894f12a2243c653884d10ea))) (q (q (ReplayFast.packedGroup 6 0x2401c498d8012263201dc0090075250600489408b9f00242e74cd78012335a68ac0091a291bf600486fc873f00241cf45cb8012172a033c00900cd2b960048ae48def002437b4e958be21ed2749c4eb09b13a4614282729d1f179c3134e8b8aee143c2ba4935962624d47454e8d83d63a2e0f38ada9d130cf41e08cd09d0f0cf418c4e8581e20c52717c72b1c5d3a0e3ea87c89d03235c282c03f1aee141424b4e7f8e2a1b5a73ec19101e91d263a486489cf715642ee85709cf3122c2c44e5381a617cc6be42cb8c06394a11dc2cb03d608ea73bc0e91ad616242c9848a9ceb18f42de4e45807e39d2410c0f10635199e2fc8ba0888f244c00d4025929623b46cd400b8ab2002a006c4470ca2199a005c5f10ae90026006800900163914012402d904200b273ac463092d39ce0cf8cf293070ed4419497b8be21ee2012c02511f525963ea87ca805315642ee8574804b1e04006800b001200944c1402789aa1c6436b4025863a009c0128029172a25ec6a08965043e31cc12b4e718b7639be29386d69cdb1cb430b87d082f705e40bd87b89cd71c9c3444e6986221622733c2af05cd396611582bb1cb139963e8874b0f95398e19f80e9170939861eb87d09cbf0ae41154e5d87f61e644b8c947115125b63f183cd0f9125a6176855711691416281853a85eb18bc2828538804f39744b4802712e225b419182f49cbb25a43c082f48d0f08743434e5b8d721a02704c3a91c11396615986d89caf0af41f44ae784de2b9a72ac60d1ca71f843e344658bf211942b84e518896202a727c7b916c217f2721c26f06f1260e72189829c9b1db46504db18fe636c2725c6ed0f2d392604f81309c530efc0688308978317843dc85af074e04941b9497f8fda2f0217ac7751305009e006800b001223d4013800d00160024014877511f631044bf82f517f60bea17ac00d001600243ba88fb05ea1df434586a91c522592451c8a311f5391e61783729b6b17a46da48a39882006a1c4c81111460e22633c14318cd3916006800b0012390e3ba88f49c830e441b84e3f87160dc21ddc3bb1a1538f62a985649c7710040ab83fa9c731f5c3e34e3789c6304a71ac159181938ce2c985829c63086c1e483189c5f09bc36c4e2d856a1b7a32dc9470f2e2cbc45a865b0ac538a601280291c5138ae3068b069c530b8412d48679ae2219c0f6449b8c9e081c65f888d1122243440c88c51232198c11e849b0cee1b84160852b18e1389e328865310053896167893a9c4719fc342872b045138862f88b9c9c3f1bc436b4e1d8d021a2435d84889c37084c61b4e1988a6112c56d4e1790c6251270ac19f0c51384e0c983e09c231cbc3e447a18dde0e143d04e0f8aee23bc33c4e0d8d8212fa705c46d08de2b1a704ce050611381e21d848c9c0b22d44464e0382c60dda6ffc373050e0de26fbc3d706e13206228855317cb320433149278b7a170c0b784ed00cd244e5f286e3124e244a6b4c0331bed244e3818d690f6a143c6ff80330f6e244c0c3868d0c9e1b8c047873b1062204c46a88bd1bfa143c21584e308e2179c0214dff9bfe1b8c493c9271c03251c3cb4df7904e37da6ffc7030d1a193c371873b092237f63318b8795f625343cb49138e061a3437182a5053a2e1c489873c9bf71f945b34df9832203ca6fbc50f030e2b126fac011002600da6f9c5f517412f1e2a18bc69be315243264def8aa616ba6f6c2df0ecd37ae37887ae9bd31b8c39d4de7928a22c42d648a1914225426e9c81b110536ce16483fa88af127c21d8456907736cc56245fd907617f26d9cd9f10c5363e21f851d0911335630586071af1320657d885a811f0244047874092670ee43ffc70b0f6d18c63ff8095013218c432647ff812a02643254795806600bc2bb474f80b2236a199c58f1ad503762c58acc819b033451d8a0b1462374c06e83330fe628a41d7874f0bb6179c516887712a2251c40e810713e636cc6c7831f14491d3e3f98a290d630ebc35887b8820f0cac08346b192ae15364a38876866703746e98795147626fc4ca89671462282c06687ff146a1d3c2ed85ed0bd6179c516893314561ac429a8de7190220c440986eb117a252c4a68945128e223c461892b165a1edc380870314660ccc4f9854d1b1e165451285810b060ba424284870196039c071830d1baa23d411a826d19a9320638582c71901379e29a86b10bce28b42f585ed0bb626fc4ca8967076e0ee451288311b6627cc01f86eb1296230c24c845f0f121602375c6eb1bca2094374c6e90f2d37961c1879a926716442c0858308be120423e847914661c0c49983a7076e28941a080f101de375422288f48e9f28ec5188dd301ba03343ca87ff146a1d3c5d1894f120e30da6f1c903198e14c441246eb87021bac3cc474f94561d3c6b487b89bc323b46538d7d01fa30323a7c3a7076e28941a0874f1b8f1ed46b4c957128e2e8a3a7c9c112d21c043818a330d761a0433f8225044e11ec23f8d69007108e665388ed120e30346e38d7c8427313c3cb40dd9ba61e5451d8a31019a1ff43fc82130bb6179c5168a371bba1d3c06e4213842628dc50587b912ae25744a389071bba1acc51583ed146e26fc4b38a3114161a745198de10e421c7c6ea81730f021e6c3cb833107020e0c11c4de1941628dc34e8a330d161e0467a833113e6) (ReplayFast.packedGroup 6 0x273c29a81fd157e1a2422f86810d7a26f401f8499118224341188ef117dd08c60fe86810d7a26f42cd89db139e14d43a182311b012af62cd89db0fd2273c29a81fd157e1a2422f86810fa6271461d88c309322af401f8c4d13cd2afe3f3872713dd1f4e3f389ef0e4e1fa44e78abf13ce2f544de803f0d561f9c4f78c631396166c4ed81fd0d121a0422f86b513c614d460084990bb6230c3e9892913d61b8c6554bc3879a2f6a55fc7e713de1e0418e8331065e26f44e583cd19a11fa60fe8bc313ce1fa455f4c57957a279a61dc32918ad2f0e3f38bc313dd2afe3f389ef157e279c5e1c6bb19dd2afe3f389ef1dde271e38e8bc28fcf01e403b80751baa1ddc4f587e713ce31044f189c712ae251c3be8b950f2e1a2c64589de938f1f9c4f38c6b1396025c04a89c707162afc5fd841e957f1f9c4f3859b13b631044f183a70f6e2dfc61d49d399a61e5a4e3c59b13b61f9c4f389c7138a350c3808c0713a62afc3be4d438fce279c3be8b951dda277a4e3c59b13b61f9c4f389c71882278c5678bb118771c044e98d25172a273c6d389de931730cc3dd47e798d6272c2cd89db131602243f389df0ee627ac7788797129625144a7890f194e2cb44838ef7139e30ec4e985e716fe301c60686291b0636d41548de11a853bde04b809308a2158c3b686690cc6079434586ab137a0d4c12d47e797de1f9c63589cb00ee01d403c891313c61fcc77b834d1ba93bde04b8095084e10a41d3837b1deb31543db47e78c9e31ac4e58099012e1c0438187e713c627ac3f987670ed21b8434586c11da2273a600c6ab007e0cac0d682cf0a6a18b4481890510ea230c495823f1aee19846004213842618a2706c5e70aa215c468087969c0f383470384bc9ddb1a2c3548eec98d731ac77a868b185a279c354868f0d4226f44ef89e30e2a2e0a5ffc77503f12afe345805d1dee2afc4f38ef913be1a4c4de834517fe3b540fc4ef9957e279c5ea8c3b137a1aac4e74abf8d161aa434786a7137a277c55f89ce9def1a2c04b80930eea279c354868f137a277c19c83a09deb30b46244ef38c9e19da778c6e313c61ad46454ee983ba07da373c6e71049306e1d8864f0d26081c2e886768fcf1c0c4f187e718353afe5d78ebe9dab025c049825b03ba0962760c25b04b207740fc4ebf8bc22e72642c43f091531ae4e28c2d1576279a5f7c77313d51fa65f78c6c8c6300540a3459b8fd218c42cd85991d82279a612c7b917d7060c2ba463197d6272c31887f5184931161c3879a97d71fa46228599139e30b44f38beb18d61df2226c44d0ac531166168c259d7e279a5f5c7e90f021df455d832d0d16271476289bc8ab70b242ad4ae98b5a1e5c2608eca91d31c543b448d18132025c38e8c448fd31fa44f78c25137230b44f38b9111d21e023f4c7e913d630944dc8097012a30b44f388d112ae251c5c8878117d61e6a468cc2d184a18c4468856d0b4a279c57489e31372025c04a8b910f021df44e5831d0d16109c66d83a719092ba64dc8c2d13ce1df43458ae8987b1dd46ea4c2580ea01dc03c8dd5184a26e43c0832f0652272c4e287f713c630f43be4daf81a617ec2ba4c5f867a334261ec09701261a2c34a86af18bd2f9e2898dae96b72c6c5968b5a95d31e043be8c6d0d2a277a468c099012a01dc03a807913a630f45f389e70b1a19142ff88d10aa62ba2765c6e10dad2e3e5c78e3c95d31fa44f58ecb0fe2278c76a89df187632844e747eb86fe1e623f4cae90fd2279c3f58ee895f30ec457c4b1989ae16ea574c63115d21dcc4f38ef1163226e42cc89cf18961bc44f14ef18ee6279c57486f11ddf2af44f14c4398860fea574cae9184d3bb65c189bc9dd7365436c4ee99882278a773cac503a6201a772c1a30c51093e18d824f06293b8e0d083fc9dc305141bb474f8e9e14e276fc8d70a713b763718dfc9db730c433a4ed992e20ff276bc1ad18dd3b563f487dd13d6244c4f74ed3828a1702768c4511bf93b3e23484510ae2198c766c90d11d53b2e2c686309d9322d44468af89d8f03dc0594ec5812e024c10f834304b10bce40682f29d87048c09080ad01f13afe75f8ec19a4a273a75fcc730132024c02f84bd097e10ec22d4ebd897a381c25f4ebb87823aec0af8ad09d7701841e0833705f60c4c1b8837303c205740fb8241083d3ae6170876292770c5c72f831486bb0ea4174893b06ba0d9275bc2710db93ad61c9839500cd248e409892295c31b441498ae119ad3ace1ec8eb18e5e1f4214ec29d0ffd16862d0804709713abe444895c8ac313ec0b780668abf157c2b04ead916616b46f787b90a1a05fc04f8151055220ac41a8ac510b2202c6cf813105de22d2755c6b91d5308743404bf98dda2fe2753c7f31d4e108c0da80669d4f1fcc16f84208a5b14c431386290a5a055c4194ea588f61a12751c3d10f953a863ec8e9f8e660f3c3e44e9d938a00440078013123d3a6e2a587f70c993a66340867f08f6089401d4bb5876e2b3c183870117693a5e40d88871112304c2d785ad08562334098488b941628cc5128a351452222c513455b859a20ca215c42b0ab5249e393867e801300244934cd5801233526fac0091be936260048d889af300246bc49a5801226925a7c009169d01f6004807c934700244d1407b801201ea01bc009006d01fe004807e8073)) (q (ReplayFast.packedGroup 6 0x2b3404b4ca98bba189a602c7010f8e1e2c3e887750ee628e451a86e3096a06143ba877314720fb4340847f09020ae43e98a2d032e06341ed83df0aa2289c51282e906fe301432d80b51152047464741858eea1dcc51c8625146a1b8c5198c85012e28b43cb87750ee628e44898a3b0d1a1b8c32789bf12ce26544a5894d121e329c4768c3112562d7433185651646112c65484b508be15dc33a85710cf2061404e87071dcd32a63ba877314721b8c3c386c70f8e282c3808cce990b1dd42a88553145a28bc2c88613012d318e3718c598aa2315e70b8796911728a4513837f11151a5e0cb83e084d7170c2dd8163028d042e5f18c3f096a10fc24640978ee61dd42c085830f821e1c34b8c3b189a025c28e88e7087e12fc08587d1032e1f9c4ef8c7b056a0abc13580e3008a26340f181fb05263212135c05b0b0210fc28e85830f821e2c3c387730eea09ac02388d1002a09542de81f909da213603085d88f3b28d45148a31144e0dfc371888b0f3a01144a8881d191d042e3b985810b061f0434b8c3b0f0e313404b88e7097e00f428e87df0196117c62b87750e0232a407880e718b232744268c3118c628a451289f3035a0c840854ca98e5e31ea608c0b1028d1f0602d87cb13ce1f1a34bcc570b02117c3b987750fbe31b44a587c118221a5a3e0cc6d12a220744a58c310b06160422f851d087e1364031806509de0e9464287010f821b543978c6306e231ec07880e7191f28a451289f3144e322e19083a91bad32163e886d9032e0ad463d4c6d8f2e31663718a3498231b84608469798ae160c22f87750f2e252c4878c6d18b231ec5e48a3514661a5c5154c599862160c0cb87d10e0228d462c8a3298f7016c0078df498db1cbc71687d0982330c43ba8a351466193c3468c1098d7193c6544c63952a2a5c62cc64f0d1a19d2135c05b1bea263407989df0889025e02d85830f0e1f7c3b98775187631342e185bb032202c40b18d370bb2051c27d8c59012e12fc23e847904d637d204bcc570eea025c54e807514f5316602d8ecb1d6e3acc29280131319025e5198a2b0d1a193c04b4c578ee61dd451c426b806a0f641358370989b30fc2e185bb02c6312627985d8987f1454274854e98772f8c2e185bb02c613dc2ec4c2d84360c4a613c1cb039a0594022811e9803016c1378cd697ff148c28c851f096a24fc27c86d6912b154446f877108de11b444a8c7a97df0f747084bd58c362d5224ac49517d92f2630d8bb588fa16025b9c675187e304a5afc05b0022004c007890895f3123455ec4bb097a13c422d49eb8fba27ac5b349ef855e09624f5c05b0b1a18242c187c70b02279e0cb8b0c93c71f743e349df80b60f7c1ee87e70022004c007898d1bea1e4418b49db808a096a4e7c04504b1272e15d87d2938b03c42c147d380b61f4a4e0c2e9176901d634880748bab0c8457c45d38ba6018c2ea49bd80423a32019c0331c1500c60188d6693731a6c6474899811a22624bcc9791ad910de21b8d48933f149c4cf42378d2608da4afc7211d5524de19e8e30925b0acc6ca48e78a3a32120efc1df1d2123460588df8915b016c008800f002623ca43cc05b0022003c009892c909f2f243f44819816239f23f4c05b001e004c00889408fcf016c5b947d3802235e23a0c85111cd1af61d387b68b370edc65f453581d20cec18b4239929608e44a7407986fe389203bc5eb174101d63278ed080b701e403b80751baa1dd402d446b86fe1fac4b88e24889f077c0fb434d901611ac33a405b80b6312202ec2710db1016e02e89e700b626e43f389ef0d161a3c35086a913be278c4de8ec50fc6271455d89ca80bb279c624868b0d420172118cb2f121a0222086c2170625026600a80c680bb01744f1405b80b6277c03b807500f22e5461e89e6812b16e41b940938e2e1f8c02fc3c70f9101763f38c5913dd016e61689e700b6273c02e86bf137a0cc402f40899a0a158a02ecc2d00b6273c3f389ef01f61c9c02e40878032116a02fc6b71ddd01762cd80990126017c33f8b7b08f6168c22d84be80b708c4336805b0fce27bc02e805f091e1fa43e989e311a2279c04a89cb011226f435e8abd0dfe021a04bc4511db9021e03b805d00f2017c39386d90dae1a0433f843f04323654244808709b205145af40898b36276c0d685350112257c195803f059e300411e8879103221d442788c7115a24a40868d77093224dc6ec87430e820564227827f055235a204ac8d113ce025c04a8ef1157a27aa04bc7e713de1f7c610409591a2279c5f789bd0fce27bc3ef8097012a0f1c55e89eb13820d34214837b0f32252c461872717a92fbe04b809300ba1af41a98ed517fe096a5eacabd00ba1f4c02f86ff0b36276c4f185350fd201dc01f849908be3bac3444abd984e23463f48abd0ef6123c3e988d10d9e1f9c4f78af5138a30ec3c04af5879a317a55fc0d1021523463f48c6d0f091f4e3f487e713de1f4c4f388d10fc62af64e58923865e1e12468c7e713de1f4c4f3871d0fd2026404b87690d7226f419887828fd31f9c4f786a70d46279c4f187d38fb62342118c7e713de07f43f489cf04621a2c3518af50d0108c63e989c5187607f455f868104621ad43c189e68463278c3e989c5187608c462b46658ca6074c332471392461c4a118c9e3157a24a42cd89db0fd2) (ReplayFast.packedGroup 6 0x28d43b98a390dc635dc5198c850c9e24a4516810b0d8e282c3ce8dd507b20f741e7888a8f3b1dd451a868d0c9e1dcc51c86e30bb6259c27f86170a3e28bc49f879709b6315c76e894b128a112c4878ca711da22c45ae8237181a37bc2d681d71b7a05444c4410b8eea35dc5188773147228d43718935190a28cc3278929145a066c2ed810b17fe16743cb823913e5042e3ba877314721f9c6ea82b5055e0f641ee83cf0dbe1e74445810b0f220962494c19b0eea1dcc51c861b13be375451283d9125124d63ba8a350ee628e43718d770bb626fc4b389950f921f7c3c3878b0f1228a45ff8e2d14663214327868d1c62184c30e8a2f18da37544a589451802315c76e890f1162289c17482f108a6112c69f8a25126a0c4c10d8a0a9c631dd451a8a330d1a193c3b98bff1462176c51c8967132a28b408586d7127e13d427c84b508be32342b8870711d623b44a389030f42189c3148dad136b06944da4e2d8ee61dd43e487870bb628e46c2867f145a117c2a8857111d6251c6364b3f8fe22cfa712cc7f175a1faa70ec21904ad382e0768df9828202ca6eccda7030a266a6bcc775019235e451686071ba9367611386809b2b0edc45a89570f7935e63ba80c90c1628b2669c59119a535de3ba89eb019228b26b6c19b0d0219fc6a4c5230fcd26b65c18a248c47016c0a2813d0286135426884d71baa019c47a826d0c461b6415e89ad05220dc2682c67f146512563ba80c90f8e125451d462380b6135c268813d028a019c570807c892b1dd43b98a39092a300451389d312ae251c3cb879b174621dc370837b146a28a416c86230ec5274e02d87751802289c4c38d4d144a28a41a0831305660ab4210842702ce2b92497c7750ee628e43cb879b0dc21b8c1bd8a3518021b6451382ab10ee1d8c51486238f1e108224ac7750ee628e41d382b50f72255c4a389d281931dd42a887731472176c68280c914761f74306860f0c061f246ea8a2f07b20ad41e78a27145221dc4a288b11b8a16b2064c5db0eea1dcc51c80c91466244c51a84950d82207c51544958bb634143ba80c914661dcc51c8913146a1fc424a86231a921d84370892f1baa066c6b6492f8bb6244c51a84950fe2193c291881f0f2e28ac4a58597125e12f44878793088609443318693141535b602d87750bb634140648a330ee628e44898a350fe21254311828f0dc2193c2a8818f0c0a0654517881f0f2e315c51589450b2e2cb4458864d0f7216bc2b083611ad30dcc5134d498eea1dcc51c8913146a0b641578a291a921d843708c01144e359e3f58bad1a9935263ba87731472244c51a82ab0eaa1b62311c64f0aa21da43b3868b0d821b847678a2a892b1544295854b1456114423486910929032668285db0eea154433680c90fe21ad4340867f08be148c31186051baa257c1568a0b0ed214ac2a58a2b08a21aac6ce46238eea1dcc51c87b10bb615442b689bf132a28bc31181730336065439b8921128a1e5c3cd86e106f61d8c36c8373050624b2490cb2d11621ee43da85ad0552143449040c98eea1dcc51c8d050bb615442b689bf132a28d437180c9145e1e5c4a58945194e2cb445887b90f6a16b42d782a90e1213040bf893f158a136c45b84c31a87112c2b140c98eea176c30086051baa03244a28b2d0f720e9c6008a271a9a261c5148a25044e0d0418940c98eea18043028dd50ee628e451a86e30f320dec6a186df0db216e426884d706ee1bfc513806105260a3c3f58a291a9223d470e87f50eea1f9c1138425038a03247634d498446078a6a1c7750ee628e4159826f056a0aac3408a270f0e1e3c3f58421145134162ed87750ee628e43808d051a8628ec3da8957128e1e5c3718c989a87149c30787331ba9341629385db0eea28cc6828d431476183c3978dd49a871dd4519864f0e021dcc51c8913146a1ed43f88959121e30c433a845f08d228ac2cb86c10a961e4c25a84bd19de110c5f186630dc21dac38d86dd050609441714d058bb6154434586910d1a1a4c5158a351416165c3f88ced0f2627cc1a28353144a28a460f88ed12b234145ce8a3a9a0b149c30787251ba933be2a8834106aa0d4c51289f31416081c60f88ef0ced326638a8a3497b31c646ea4b0b8aa22f5a497c6c1125d12a61e884a8925f165c25a49278bb61dd43b986250bce177451d8a2f187608f63ba877314722eac51a8c4f0dc608f43c38789096a28ac03a8927146508f65d58c4f0f961f1c393823c9253289c40dc2e918ad08f615e87750ee628e451a86e30c4a28cc03a8a2b047a12a63968dd4860b028414d8032847b0f441ed83df11161e7436384b8830b016c3ba8a2d0aa2221c22f85710bb6179c2ee8185147628bc51a87db16161f2c38e8723161a12340c98c98830b016c3ba845f0ee628e43718e0d14761cdc40d8c1308a228ac22188870aa218942ed8c4f0aee06143c8878f0f1612fc3e587c717b22c341ed83df0e4e1e720c2c0cb0e6e313c3ba845f0ee628e43718e0d1476304c2288a2b0aa2159405a8443030a289406a89f30b3a047408f819f007a12a4022879314161f7c3528a29180a0b3c18f8ccf125224bc43a881d060a08f20c2c05b0eea11445158443062a0f341ee83df14523754586847f0f8e1e240c24c4f8eea1dcc51c8a350c4a1b8c2958c4d145e1e5c6278ca899a7)))) (q (q (q (ReplayFast.packedGroup 6 0x2d40c28a310b2e0c1451d89130be217e42fd8a33145e1aec14e845f08fe15dc06586590d02042c5128e99044e37e4007410b8eea025c3b98a390dc61e5c4a781851462165c4a58ca70aa215941828a3b122628cc35d88ed0ac617e42fd85f1145e0a7422f8577068228a44a28b2d08fe032c32c8681013a112c4df8967132a0ec406a87b713e61c2c0858ac5057230044038d9f144e0bbc62b43418fea1e4c1a08355144a03544f9465981921dd43b98a390e02168433e87b71baa0e9c633831b144e0edc512429d8eea1dcc51c891314661aec22584430dc61e5c4a28b2d129a24ac06489bf12ce2654342867f096a0aec38087290a5637543db873b0e7e0e9c32c829d18ce315c5628a2705de028440343058eea025c3b98a390dc61e5c4a781851462032418289e2830b15b40c28926860b1dd43b98a390dc61e5c4a6892b129630c44878551137e259c38085a10e4e1cb46ea8a3302e6193c3468ef30cea315c39e866506091be61db82e90619042e3ba8a310ee628e44898a330d7619fc23f8dd5037611ec340848f0e6e0324660810b0076078436f86d909a21bfc03080c702360474252878b0c95042e3ba8a0b0d4a28c40dd877314721b8c3cb8945165a2534495894b194e03244df8995002a05040598229033a02d43e783a70ad228a43db84530df232aa04bc7750ee628e4371810b012e1e5c4a588ed0f3a28b42a88ca514561aec3edcc830cfd1e7608587750ee628e404b8d8514561e1e22886a306a7393476e423d81be01ea04bc10b0eea1dcc51c86e30e6e0324519864f12261a3451d87c70fba1f7c3c38789146228a404b8075145a28ac2a88c4f047a301425a845f191908f63ba87730f3a28e2085c7750ee628e43718737019226fc4b387010b42042c51d87270e5a28cc6ea864f0d1a05cc1a98a25047a1f2c1ed8a2717460ba476e894b129a315c2258c311256155c77986750e76140c402423d8eea1dcc51c810b14761c9c519868d0c9e1c0439b80c90fba1e245188097145a1544646845f047a1e762218edc86a71dd451980c907be1f2c3ee878b0f120c541898097019607f45168ef311de35f2085c7750ee628e43808dc681931dd43b98a390bb6032438085270b4237540cd818f02161e7451a86e318a628ec393861d146628b41a987bf0d1a1e5c213894d058224ac39e43538c9e0d4c50586a519dd1e7608587750192149c3b98a390b4237540ca818f033635e438085db0e2e1fcc51d87b512ae251c3cd837b084a0dcc1708637819a289a085c7750192149c3b98a390b4237540ca819b0bb628a40858a250f3a28d438b863714751e763ba8a290ee628e406485a11af228c40858a250a4e37540b987010bb61b8c3c78a3b126a1c9c30c861d146628bc3cb8a2d0c9e1a344a2894f191a3b7443189071b5a11bc22982e905da3a5a3c7c797175a2e722d0c72b0e5e1c6c5198a3b122628d2085c7751452032429387010ee628e40858a350dc631b44a6892b199e282c1a283471396375415e8312868f06640cd831482170bf406485270e02176c3ba871b0e2e35e46ea8a3b146206640cd83150f6a3b5c1a340c98eea1dcc51c80c90dc21b8c36b86d9111628d428f85a11baa06643ce810b144a0c543c78341068a1d8c361c28305c5042e3ce85a11af21dd43b98a3901921b8c51a86e1021628ec2ed87db144e03344c386c312ae3ae44a3887714511f6e02d877501921b8436b851f0b4237540ca84c111161b643b98a39021628ec2ed837304d20dec3cd8945165a22c45ce8a29071e019c2688dc9145d1e763ba80c90dc21b5c28f85a11baa06540cc877314721b8c51a888b021628ec2ed878b0fe60c545148a250c6f2e744ab89470f3621dc1bd8d688b431dd406486e10db2012c3b98a390dc628d408582b3055609bc51385a1019a1b0c3b1878b04a916863ba8773147203243718a350dc2222c0858a3b0bb61fc44e98957128e24ba0c1c05b0c6e070c68a876681931dd43b98a39021628ec2ed8797128a2cb43dc83a7019228c46bc8c0113a6289c3fa83af145103263ba87731472042c51d85db0f2e251459687b9074e032451686250306154c51786110c2a37546008a27075e261c0668a29144a102610d8bda83071dd43b98a390f2e2514596894f120e252c65380c9030628b2118c0a70261060e3ba810b1476176c3b98a390f6a1ee415489bf132a189c6c186290ac6138c0bd8451106228ac46a8d850a72244c51940c98eea1dcc51c810b1476176c4df89950aa203245188797129625144a78ca711da2cb45ad8907181a366c6038b7f0c5236f40c180fd05520554420410b8eea1dcc51c810b0fb61f240cd82311466193c3ce8a2b11161b8437a86f3126a24a451684090b42375465b83dd144e206c51245a18eea35dc518877314721b043ed85db010a349c3cb82e31296253c676890713e63784314440980b61b040cd87db1aee1dd41e383cf1baa148c28c8d27133e102417080190f26116c2ce85a092531dd449489358aa2154c5168613145d222e0cd87750dae1b6428f82b51ba91e763ba810b0fb61f241188a330336176c40f8a2d0c26186c5178dd5056a154c36c86e117ad08c635a8d6c82171dd46bb8a310bb61dcc51c8a350dc6042c51584510d4630dc1188900821724d408586bb1ad9042e49a819b0eea) (ReplayFast.packedGroup 6 0x251c5978715137e259c4ca829d0cb5012e3ba87731472032404b8a35175628ec4df8967132a28cc0258a2d030a179c40f81fb16fe301c333870f05a224047478db51026236c29c86ed193e38da168c775009628b40648097146a2eac51d81850ee628e44b389bf146607ec603870116fe0e9c2f385510c9e26545978947116a0a766098c0d0f2e1e6c2258ead0dc20dec1ad8a2f0dae289c311837283f7179c40f855112b2255c4ae8ca711da251c4838c13181a15c43cb879b1d1e114c0ac846f0dde1d3a0c2c05b00961dd404b8a3501921dcc51c8a310fe2061451586c10b2e152c3c986430c9605a468a87610ed6168438c8dd50376381c02d8251008d06163ba8a31009628b4519818503f637540b98b0b0eea28cc0648097146a2eac51d804b145a15442348b990d2211444df8967132a1b8414e8775009628b451984690d22114432786d70e022dca14ec4c10aa2193c609891111ba2c5c58d8863107219e433a857703ae0a9c0528ac683f71dd40258a2d1466032404b8a35175628ec38c881f161617c43708d29145d06163ba8a330192025c51a8bab1476012c516855108d22e643f889bf132a0a6438d84950be217ec41881850db21b84585418580b61dd45178097146a1c6c51987731472012c51689bf12ce099458586e10dda1bbc36b882509a20534033404b8eea032404b8a35175628ec519864f0ee628e44df8967132a06142c886c10b061604065847d08f20a7402581fb1baa05cc078819101da065c5128379131a289c0e8835483f7016c2c88775012e28d436080c90b0211f423c829d00961c6c36c86df0dea1bcc26c81fb144e188c004837683f7016c3ba8591012e28d436080c90b0211f423c829d00961c6c36f86d90de6136468a82990b062eac51d864f0ee628e44df8967132a07ec2de85c90f2e28c44a58945129e329c59689070776360c56282d103a20bbc47a80ef144a0edc18242d19b32315c2b182f1101107ee02d87750192025c51a8bab0b221c6c36c8d150dbe160423e84790de613641a989f30dea0a642c186c10ee628e451d89bf132a049405888d1131a08840f181fb045e0d146d88793062628a43f883a70fd60dfc6b38a31128a25442f685eb035a226c40e807306d20ffc442827705a10d4e3ba83570b7a33dc0ae8353167e03321abc5c902d205b4066835386ae346a182c0cb0eea032404b8a35175628ec3278773147226fc4b3809b016216f42e4879718ae28c44a589450aaa223c596830d16c23434402404b8192160c3ba8097146a2eac025835308c63754137826d05660aac51388f501de02c451282e9060a1b4c3b1878b0fe2119a231c0c90b06032c3ba8097146a2eac51d864f0ee628e44df8967132a05cc07880ed144a26340e88271144e0d561db82e90f2e315c4a589450aae15544478b2d10160c343db8b61054e20d2182c7750192193c3b98a390b860c1462b43538192160c3ba8097146a2eac51d877314721c042d08dd501e203b43cb8a25131a25141388b2d159e289a14ec0c90b22160423c847d0b061dd404b8a35175628ec327877314721b8414e86d70dba1c042d08dd501e206440768a250b86263451782710aa6289c6a78ace853b1b8406485910b0211e423e8775012e28d43608bab06aa1b6414e804b06a636c43c987f11462118c6ea826f05660aac513846784aa0332231c7750ee628e451480c90b0603c4076898d04e2289c647897110ed0d5606485910b0211f42c180cb0eea025c51a8bab14761dcc51c87010b421b546ea80e701e206440cb89f3144a0de451383b705d22b3c4ac888f06120c741908db114510d4e06485910b0211e423e85830eea039c0718dd504da263214ec05b0eea1b8436c877314721bbc37680c90b22160423c847d0b06025c51a86c1175628ec32789bf12ce265418e878b0ec21d8c2a382ab050613640338dd5029a04dc07880ed032e20940048a25131a0dcc0e88a271ae20edc17488b51b21061602d87751466025c51a80c90ee628e451584510d22061437086ed0dde0a7451883530f1a1e243c8859513e6010432c88e70b120d543b081ff8a2a07fa1aac7750d2211440648097146a2eac51d864f0ee628e44df89670e02168438c83550daa375433a8ef302e603c40c8819708ce118c5128379100a289c4b48957159d19663ba80c9012e28d4327877314721b5c36e87010b421c640258dd506aa19d4779845f03fa162412b80f11b52282a1aac7750ee628e42d08097146a1c646ea870101922eac51d89bf12ce265448a891b12322cbc483895b0ac615ac6c187b70aa602ec1d38d57145e319c51343538eea28ac3b98a3914661a4422880c9012e28d432785830b02117c47386d70e02168438c86751baa24540c88b2f0b860d062b183058aa628ba14ec775146628ac34884510192025c51a864f0ee628e43f8858d0b06160422f88e70dae1c042d087190cea375448d818b118e357c32541858eea28cc515869108a2193c3b98dfd1471025e06487750ee628e439b86e3012e28b40c28a33122628ec4f58cd300ea28aa0c2c775012e28b4064829d159a061214ec775012e28b42c8818594561dd435184510ee60d4c51c410b876e0ba444940978eea1dcc51c8ca51456016c3ba8551012e1dcc51c86e30f2e252c4a2894f194e23b459685630aca)) (q (ReplayFast.packedGroup 6 0x117c04b8e0d1475104e0258b95146d103e0258a370efa1e040db868b081e104c51881cb0a56012c51b86810cfe0ae428b8dd508c60f2c5c18cf888c7025c51d85e7009628dc5128aaf078a289c4c3895d120e3a3a209c68b0a9628ac34d86b31466282c5c18a25155e10463fb8eb8881f012c51b87810efa1a2c3b08765081e2abc67c8a251706072e5ca8a32836f012c51b86a11469025e0258a3703961f1404b8c731ad9025e0e580970a3e1f1436b86e112721b7c30d8a2d0c2e28bc2ac804b146e176c0db8a2507ae0f34513892d1452104c2088a3888271fac3c0894b063a23b46308316836f28cc0e580970a3e1f1436b86e10c3628b430b8a2f0ab2012c51b85db036e2abc1e38a2705d2104451c879718ae252c47685710cde1df2208c04b146e1bc41aacaad0ef906de0258dd0812f072c3e2804b146e104404b8a25155e06dc3bf41cb8396025c0e58411144a012c51b8aaf009628dc1aa8c0b1465072e0258a3706aa28cc0e58b07157228d2208c3df07ba37521aac1cb19220d1651a83058096310451b41cb868a0f7c1ee8dd503961cc41a083048397072c0258a37156e1df21a2ca2506aa012c51b81cb146a10445198345009628dc1e883cf1baa1df434586ad0cfe11fc515441180962ae451b4355857a12a41aa4357838a192a1aac04b068a28da0e5c717009628dc3e387e303960f7c1a941cb8f8e1f8c1aa81cb1ba90d560258a3707ba0d4a0e5ca39060a072c0258a370f8e1f8c1a9ca25068b2abc3c041cb8d161f1c3f18a290fc2012c51b83d7144e0d04519869b0d3a28ac505854110ee252c65388ed0f022e4418e89f3008a072c25e84b90b26110c6098a2c839728c422f847d0a3a28b42a88c0d0ae215dc05a85dd019633cc51781cb02d216ea1a0c68b009628dc33f8b8308fe282c3598a2a861b16cc2d681811c910c160258ddc84071c8c3e341b7809628dc345868f1ada28ca0c2c6c50ed5025e1e883cf1ba900c604b80311bd6016c2e7863305be10a2018c0970062016c37e87a9038619243ad84288063016c04b804b146e0614519868f0c9e26fc4b387af0b8e173c51782df0aa610a41018421038a18fc32083a713e606dc3b58701161a0af42c08dd5145a13fc2f889b90f7a3234515895908da1b1465388ed1862219450585651ca63bcc0508030812f016c0258a37030a28cc34787ad0f560e7c2a48097038a06f42038415082627cc3b38701060a0c34512831303fa272c7798521122a13f42dd8b2f08860d02186c04b146e1a3c67d4305809628dc29389cb062633ec512409780b60e7c2a487ab0f5a012c51b818514661a3c32480970ece149c67f842704060af46ea409780b60e7c2a487ad0c9a19243d5804b146e28cc34782d905c210446b783471baa149c28f809709fa12bc36641858e2a0612101c05b037a10a421387ad073e066c68b41858de2012c51b80c9030a06dc35c868b0ece1ebc16c8391080a10542088649009628dc3c18cf5068e0c4c112899f1ba906de02d87a91bda173a0c2c05b0d161d4c2a4875f073e1ebc3208cff08510326378809780b61d8c3b082df0a92173c1cf87ae80971dd404b8a3500961ad438a8681178a03245d58a3b030a06dc3c487f11462179c5168bb7090a160c10186e10db20acc0f08dd505a303b403d42038eea025c51a804b0e2a06140648bab147606dc3f88a310bce28b46d38a2b08a21e242c180cb0ee628e43f98a290d6a1a040fe87971296243c653888f0ac61db43b786630d56282c5c18a2507620c320dbc775012e28d402586b50e2a1a045e287731472080c3b087690dc20ab40db8dd5176e11fc5168ca314550a764a58ca7182506de02d8775012e28d402587150d6a080c3b08d150dea06143408bc501922eac51d81b7145e04dc2e185bd001210fc36985c902da0ddc5188a270bce28b4705807b043203320dbc5f10bc228b4518858d036e192a101c05b030a1dd404b8a3500961ad438a8681178a03245d58a3b0ee628e428b82030dc21bd468a829d161e1e5c159892d1296375409a8ca70b8628bc2f88553145a369c6ba429d80b61dd404b8a350de6345402586b5178a145c064843f09b20a742de8137027637545ee88f4853b016c3ba8097146a3454370804b0d6a2f1428b87150ee628e42e487971462303c6ec894e8407016c3ba8097146a012c35a8bc50a2e1c5434080c90dae1b643b1843f09d20acc0f08283125a13646ea807b00ce188c2de800902da0dcc0cb80b2830b1dd404b8a3500961ad438a8185145a2edc6d382d10b1a1e24101805b0eea1dcc51c8097146a03245d58a3b00961c5435a8185145a0b443c4858d14620c142ca89f30f220a746d38a2b08a21b8437a8d150de61e5c4a5894f194e241c2b186290aa606b43dc8a2f14520e9c09b80091d4d0c164ab895d128e241c3cb86270dc214ac3b042d180b60a743ba8185145a025c51a804b0e2a369c51584510d6a2f14242845f0d0203245d58a3b0b06039c07880ed032e27cc512898d169e08645138a0b130e1aac01f8b24853b012c3ba8097146a1ad40c28a2d176e1c5434081fd01922eac51d87e71baa257c6008227144e28944c380cd076e25643f8858d111e1e4c18e8cbe830b1dd40648097146a2eac51d87731472012c35a8bc508be15442b888ed12b21ee41d387b511d6) (ReplayFast.packedGroup 6 0x8743444e07922629b26fcca53076228f26d8cdb112b137d647786d8932717044c980150b4136d609b81411b6a019a6f8ccf90efd372e6e58e7f0d9936d66bf807a84430c541898037044231ea530ca61076e293a6b6c4f70b752cf616c876692872aa45108a4f064e2cf21b7cd6d128610f436e846715860dbc2e1819b1b6937ae13486dc928700ac4a14dd9832e31ea6ebc0191a46267c0cd80129ba316d436b85270e69348e00b84d71a4537362e480669b932514596877d0f6e2aaa6d5c0831b55371e15e87c686af1f941ab4db58a4e004a6b6c9431b6a16d46b6819b005600644cf80129b6b36d44a14dc1832e064c059807a9b7f193c76e4db597c600ac00b8d22967b2a845548b3d144136c6447877f14be287c54f8dcd14992cfe15e8b3e9b5702141f54d239a46170a6bac77d18262a2a691c1630326051a4a1c94317c61b741b785c0964b348c0074943964a250a6afcaab155235d454f494397c6357c6b68943133e16ea4a1cbe3128617026d4c00f0a3e3b4a6c4c08507c136164a6877d0fd629ba6bcc00f0035250e009800f1286116a6bbc7ed0ecd35d64898aa4895b12b4278845c83e707cc14b4b25964a032423380109adf249c3bf4d6d857a1b5a6b4c7f70ecd357e0cd81930b7d35561ef83dd00212c9626a86d7164a16ea6a7c51f1cdd26961e689a49a4f154452b4d198efa2aaa68bc77d153d345617187fd0ecd33fe54585e7153133ee03384d10fe133de36c86f30f8a118e3a7846299df0ae41f44ced832202c407c4cd98fee0d5a66bc34905f523e600888f899ab1fdc6f84cd38792109a660c2e10d720962651c7190e3631ea64ccc130ac6154c5414c8f88aa12e4642c4e90881320e0f88e1c9797152c5e54c6f85e2218a076c0ed0b112ba60fa82fa936b251c4598ae8880326d42004c6d82523552630c2b90451317e5f184b8989f0f7c30787d09847089c18d85910afe26a2608c3110d1122864508366981f1c947414c0787ba0f7c0094c058c1a38e25ffc2d504a51a0e398868297d31c7472d4bd989ae1b5a5ddc48500751646410831b0b2226b45d5803690430f7c4104b07890e0f2c1e48b06975712143444b7387820dca5a7c21f067a1ae43598c5e95cb03c45724b3f855e1d9a47cc00f002623e2592c52703360af40084b1f834e36aa581cb03062d2c361e587e7066e0f2463d8316960f00444f34b038d122b96395872918f52b8638f872118f52b6e3b48761051e0b8a566c52b0ed12ade4358828955f1874078867d0b11289626b85a094170ce466849eb859e33624f3c485090e003c01d49e38e46272a263c4c70a5213c422041c9873607224efc61b13bd23d61bf8dd711ea22a2173c25904ae0a2c17349df8e5a1f424e9c3391859273e3408227109d26e611383dd062526b6398873318f5269640087c6934701242cf811e931b1c6c4c4c2d70ec925c615682e492cf0cfc5c2493587a21f221f7c9350f361e042f383ef07ea31bc5bf49358bce25144a78b2d120e1e045bf83f30c510e661cd839900cd24be2de85bb027a13440334929927224b2493c92713f20c8c4fa4927865e0ca451f491b86d60da417782f107060e0456d48f5928e1e6a477c26d0021231e1c7838d00cd224e13881e2911728541968a64910b0dbc2cb48418e321c6c00748398d1e1aa450d481b8d52288202dc05b15c1158602d85608013016c004480980b63352402c05b1b111fd602d89a48fe7016c5a747f180b6268a008c05b0021003e02d800e8027016c00945cf80b6173a3efc05b19ad1f1602d8d148f7b016c581439f80b60e7a2e5c05b0b95011e02d80468083016c02047ad80b62c32033c05b00cd1eae02d8ae48def016c37b47a984fe0e223cec5550aae20123c9c05b06e20dcc134813d00cd1e4635b871f0d0711fc341478d80b61f4c0078013002200ec341478b8e3a271c33f847f0fcd1e261a18be88f07016c0098dbe8ebf016c30b861918451d6e191877e8e9f016c75a4749852a0a4c17d474792e21faa39fc05b0dee1b62079c5810b12164c07946fd8e8e1d2235ac05b00263702359c05b062e1a144f386808d5f1dec1aa466f8a42199e2e18b2b0b7619660b184948c67066c68c462398663bca2d0c6dd0dae0adc1394597856a09ca093c51d087e136205cc5c9026e16f2055c827100e02e409380aa8b2b1afc58f459181de0c6a2c6c01701e912a639987d0892b06446084467857a0ad436c4463827a0dda209c0e91775103e3038bb486831b144e7409780b6012c51b877d0f021a2c04b8a2d081e0af41a08a35156e1abc3568a0b14561204342821f144a0ca44f98b9b0e52065c0718df48683103c15e8097145a012c51b877d0f022f640258a370336065c2c1841313e6164c1a04413865e0ca451483cb1449103e20784131465103e04b8a2d009628dc3be868b16f60d063538a2a836f0ca45124097809628dc3be809708261a8464c8a328193066c0c985bc812f012c51b87810efa06dc20786e108c628c40e5856d063a1a2c0258a37012e28ec1d38d6d0d0219fc23387f7019228e41a08a2519ea0ca417089f30ed2336c0e28517091210a43f3843f06f6064c2e18799145e2514596897a86831a2c34083cb06821f9a233caaf135a33e2231c40f0dc2012c51b877d036e1a2c2098a330cfe118c3788a3888c7))) (q (q (ReplayFast.packedGroup 6 0x1af452f83af06fe21dc74189450e02226c36d825d06d11af675b814511f5041e2ed8aa9107a025432789e5135e26043458add1532396c2f585ed1da2328c76a86bd14be21dc4a58951111e207465e8107149a373c50246bd9cf23b4c35e4ed5907a25644ab8c31128e08147554ed393ca26bc4c087010e1e2b14413814d00ce17646bf8aff11f5328e3768b870a1d2b762ed85b70f0520f611b88170f411e0e52f837f0bb6193c4f289af13021a2c2d4879b1d06252c4a285130e1e243c447850f197a29346518a8b0bf615445628863116e0bc417784c5100e00cc225883c8b6f1d3c2db8aff163216ec47d84d504e217341bb81430f0516de3a6826915ba3b841bb88fb0b6e3ada0f9c26703e53b4626b887e9d9f0bc401946b5801e1ad2765c5030ce93b1e314862702f620c446a853908a613943314ec59bca355a75ac8d50a71345668a876705561b6a759c71b05b20f0c0c184249ba31bcc04a8ddc9947152c2c58b6d01e2328c75986f50ea237426a7c33708fa11e45868d4e9d6716042c1847d08f203bc6fa88f89d5717ac2f68ac5188a209a102c2050e1e3bca73cc74f0f2537fe2a587f7096637b637a8dec8967019c0e184b29bd709a40334ddd8de613442e284fc8b97172c497444f850a113a4c1cc45130515be002820108e219e2287c4530dda198a219c50f0ade10cc2384bcb8fee07145e541c787221eba0c4c18902ba071a321c54b0b16190a6e8c74d0c8537361e083709b9711e401d4dc9961a0c526d4c54900cd27c6196832f13e1353e4aa822093d70dfc4f54d2b81c200da5afc589094e160a576c1630b852b7e09d85bc8a77204c46d84970932138c29d4833834e20ca1c6c5c10da60dda144c38d05120dc2565c7f9085123ce4798aaa9587185c10149938e461d9a4c2c46703361f72484cbaf0f6d21fe23c8440909b051457f8dff06e6170c3a6816f09da1762259c74d0c9212cc32347dd801e1e0a3c2c92f0e9b17146e647358b1e3362360c0270b9a16d40a185c311ce16042c480e70b4d173623385cc8d77239c2c445cd8e3630022dac01318f639e2258c3c315d90dbe387883086db0194426422b901621fa0a3c14515a102561158147012a13dc2da414784560db41b78ce9028d12b600981430b85051e0a384578d161e120a3c22b06da025427b836f1a56264c00b843d0b86058c24a814700ce06245618add12121c0414382830d1612b422e8c3b1d2212bc3258ddd0ff62d0420f831d09622d7c3bf86e3149a297c3cb83b71b9108ae1b6836f0fba08ac56f87dd04560db404a84f708b61b045f185c30b9a005c6a78984845702541b687dd06de2b2c5f1809509ee116c1b687dd0b86173400b8d4f028e020c39a8be3012a13dc22d836d0fba170c00b85cd1a9e051c0c480810b8e115c22e84af0b0212542e5801906de1a2c5618add0e9a0a1c35d822a9a9f2f8c04a87dd1bd6172a3eec36d06de36a46a787dd187536a604a84f708b6005c22e84af095a2f8c1b684430d1630ec2e185c91a9e34ac0a381890c961f846bac77d1b7d353e04a84f708b60db461d85c917c6170c00b845d095e12b469581470106062432589750e6934ae04a84f706da30ec2e4806717c637aa68ccaab14be3a0c5374b5f8efa2a924c2c14701061cd247cc03b006e161a35dc77d1cb516d635d845c86db2d7c04a85b51a320db4309861111f21aec39a48f9812a13dc22e436d91f2186430b80950b6a13dc1b6845a91f334645af809509ee23e44c2845d0d76374247cc0950b6a00ac47c8d2a9a3302545af84f70d831b0422e4b5f9b9602542da84430d162b0c6a788f90e0236a468c80128f0b1ddc6ee44b18f0a2aaa115c5a100c21a2c4ba87150eee109422e80c7095e12c4362811b04560c6c5af4d198c32176c68c87b512b2329c6ba4e918efa2aa26e5c02b012936a63088615002534ae300860500252bb616c842485a70b8419e841e812b025421e82d291e729341d88a6e8f7f15445f644eb956a1166191832714210b4e57682d306db23e40094095812a264c5f1836c812b3aac4c9836f0ee6025427585ba812b11641b7899319ca110c34580950f7e184c69588f2812b11641b7899319ca3aac04a8ed31d223a6222cceab0d821162275c4eb0f250db61b685c09a5718640a28ae71b51242635b89088f7f34841b787bf0e4e127c67084889937148c293868892631fdc69549098d72372a479c8f300362424498864f0dc6326c6094eab93262f8c769868b1d6e3a9e3be88fa99f71c5c67d47358dae23e439a436d86da1b724c2c08513093a6603e807f00f6111a74bc22706253a4635d84589d1b205c3314d119b4a21da3eec7dd1a213a1e5978c129d0721dc5d68c7e997b081c65e4e7f81ca31ea619cc33159d39f63e98c7b063139c605880369c9b06647264e6f8762294a72dccff155539360c885be85a71354738426584ca0b4c14b4e49806e00e47434a5994b2179c52b4e3789aa18042dd4ab7956e07b26b7ca6d0752292a63ec2e914992d7e6b78a5f15562a2c5268a6f140a15441748c7c815b02b401b499380562f8c4c985ba91f31b5c15b86dc888f003c5af88ad0022111c47c49938056116c5f1806300ca264a718c2650db138b60a0807a9b7f2aa454f8dbf15491efe6748d21184218643df8e6b0db20acc3f44e1d8e66) (ReplayFast.packedGroup 6 0x25547244095812a03346398a9f146e2aa43628a7d028e297c0ab88eb12ae1efc3dc8d4d130e2a2c1d38a6f149a093c5ed89d301e201d43e986e1004d055e3278a5f0d161b1453e8451121a2cbc4a38b1503ca1ac43cd856b14de0dec05a8cd6828f2aa43628a7d028e23ac4ab87b50f721c041d38e790de61af43df85b71515051e08383590d161b1453e864f192e11444f28981121a2cbc4a38b150a1e198c0f2827d0dc2051c4ac895d11da241c3df8a8b04ea2a643cd86290ad60dec0ab80b50f520bec0d6836f869e281213ac5ff0f09051e4f289af13021ed43dc87010e1e0e9c4c186bd028e29ba132cbf90eda11320e9cddd1d8902e617083490fee0e64210409598e628dc639838d14be2aa406686c514fa2a7c4f289af1302176c117868b0b5202e454c84b318e616a434580cd045e26044d789e5153e1b1453e8aa9071a297c05c8a990bb609945128094817311443278ca300ea1bbc05c836f129625144878ca71862226c0e940b988a2193c4ac8957121e329c618889d03a5025604a874d01710996639838d1552176c06686c500c2099472d836d0929099613a8a5f019a1b1453e8451153e193c4f289af1302176c117868b0b5209944a58945121e329c618889b17f2074e58a856310ce15540e981d51de61ecc289891b030236da132c1f505ba018413a8a5f0d8a29f422889e5130208bc3458b251632099453788410fd6311447d86ed105a07446bf886d0e0207b45cf8c7e871b31cc1c68a3689671d443a986f51ba21f12152cef3054a1eda1c6cc73155203343628a7d153e0e343708074871b03343628c730bb612cc3608e5a820f1bd4083436f8bd617b46f28ec5104a0dbc3db40b9871a019c05c8adf11f52c966178877164a29ba6eec6ef1bbd37463a6864902ba16f205cc0b91b9d36de3b7855710ce074c0ea8ef30f661c3c1b583651056054c6db4dcf804e36c66d88010944b00645124db18e3637d25ecc7f716752c961a487f7167636c417d8dcf018912562de85bb092a1aea0f7c1ef04ce0a5a132c1f505ba018403283490fee0e645ec8db104ca0bec59280c4908316f471b8141001e21047184dcf837a19044208d689b630d440e284289a3b135c49c4d159a4a29fa619ca5b10ee29aa5ecc7f7037a2cea5d0c4d11d6d1e0e268816d00cd1d160b682fa8adf04f42e1446388c6019a259c1070f090e362a48ddc820f0e4c16e826903ea0a5a066c1070de231cc1c68a5f1552041c3a287550ea21b8450f8a9f13ca2604366848f0e6e1a2c3e286f3029a12cc6b38a6f0f062a64066856f033e193c3cb8ca3130a25144a78827165a241c46b862b174214e23c1ca5f1ace29bc0e18a370adf297c1cd8bfd08521094526831d074e36c44c344b3829a287c2ed8a5f1552193c4f289af1302123c34584b31532179c2f585ed194626146ab856e8967176c6ff878314dd0e3663981070e6e1bd43e286f30d9a2a7c50f8aa917b20534370864f13ca26bc4c0848f0d160e3454c8797194626144a58945129e209c6188b2d120e235c1028ba109650e3609e874d146e1d3c1c64bd9829a1b8432789e5135e260434585db0f0a2a642f585ed0f2e328c4c2894b104e30c41028ac4820f31cc0838b878eee28da35ec7f317b223ea2dbc145109a2d441bc861504de003a259cac50a7205ec3154107820e1de21a6c3b31305041e6398aa9012a2a7c3278a1f13ca26bc4c086cd091e1cdc345810709662a6465186bd14be26145c385b7069a2a2c0fd8b7f17421ed41548dce869b26143278ca313ca26bc4c0848f0e6e3b4430a86110fba1c6c6fa88fb013634544ac895712ba30c44a389071bca016441488db18661c3432a834c9a2b1ee44c383a7149a0cdc4aa45b7953226144f28981091e1cdc2db8a8b03f62e846e845b7930a193c651848f0e6e16dc68e8d150e1a2e844ac8c3118723bcc52681fd1d070cdc1894d15930a193c65189e5130237444ab895d128e241c6f2805911b634526e8c64f1532328c4f289af13021ed43dc870f1b9f3b144a5894f121e241c7634d1d93ca26041d387b912b2255c4ae8c31128e241c6f2805911b634543868c39161a293268aca99186714e43134b8798e62a7c50f8aa90d9a193c08384b31532261435e8a5f0d16328c4f289af1302123c2ed8e5b0bce17ac2f68b870ade018c26885c3092a2d7a5c3c5eb13ca26bc4c083a70f663b141db894b149a30c419b8b3d9de607f4189456f8c9e15bc38785d1040915be5628835117615ba4c2c2370dde2e1a2b7c87d104e05346f283830bb2252c4a285bd1862226c092856f04c60da235ec38b130a39e4568837109a21af40a1826f004e004a4c2c02707860f143ee45b78e32150423e8d1c8967152c2db87f714be12cc30286010fba1c6c59e44b38a9637441cc87f70d1612cc6ff82df0e021c6438d87dd037a2ff45268c331871041e5548a1f14de041c4c286b114bd261650f8aa914de20f4327848f0e6e1a2c2db8a991946261473c806509a2151c68a87010e321c6c3da87dd12ae050c4a38e469a2b1ff468a498593ca26bc4c083a70f7225644ab895d1862251c4838205188a016441388db130a13fc3868c1b149a2b761ea83d30fb926165628539034a18aa2dbc54b1ba239e42db86011309041e55480950bb6041c26885471ba2396c76885c3024a)) (q (ReplayFast.packedGroup 6 0xca48dca9f0eee0ba43278c630e971f8c3a58ac30ebe210448d4c639552318c552474b8fc61d2c3e545e580962a7c32785e49bf7096c12b82ad045917960258a5f14de2a2c2a88a99146e2a7c4d789e513021ddc554837f085621dc2f285e91296253c6538d7b120e304c6a38c0d05e20bbc228844b100e203446b8ac5108a308c29c862f035a06ac05e4795994e1592215c55110ee252c4a78ca711da21944838b53182630343ca842b05e20bbc6d68629100606b441f80bc8f7f2c843df4b3d90c62cf26efc3cf1c21374e5d689869ba3282460f8a509307260c6074d1f8b32152c68f46fb8a8e1bea5ffc5531ba12df64e98bfe80631fbc018469f87ba1a7a4ebc5530b650e561ca8eba8f0b1c9c3c28c2116fa1f1c30e87e70d121fa415a86df08ce13bc093410593ae04126e8c01f1d5914b64eb852c97ff0d3c5ff40318eee00c25ccc46f1731308e3468dd084430cdc110429b8d1a0a6a223c013088d1a7e3998c2280b709c402d46398d3e39120c1c6390305221630b8884840b1a4c10246678c26199a3c5c6b70f151ece39787b298ff183c63f415785b6055a691cd231631104e2c98412900b089c4024dbf8c0638e221ec43d1d25158614a856093b70d444ed4ce78bd232f60d28628986b2e545354bf78eea28ea5f2c2e906422fda59ec9450f35057e1748e051979031617488b5111a1752057c0af02be0312259c69109652b2632784511141244627d84f30ed522866e985628ee313ec37f46c9802235e235dc2cd124919de61a830a8013012c004465988a224422aec8871105126e0ee803888af154450a4221961a0882054c0a90b0510be01f83b7064a126a054c58111ce02a2127c5c5099216ea0f7c72d108102ae174864f0aa2216c3b88be51232114c22586750cee339c237820d159202ac56241418a920e62054c5bb0cb2170a004c0a9085e31cc04a872d0e5e1f741e880090fb21f2a004c0a9012a31cc217872d0e5e1f741e881730e022a7c32780270d96297c55289e513021a2c55486e300122c642de85bb028204dc0c884d10da223ec35d824f00ce07445458a4d05b60ba40f7837b0f32252c4a68c3108ae2192004cc73004e2a9455486e314be10bc04a872d0e5e1f740b980a90e022a7c32786c90d9627944c0868b0f2e252c4a68c3112561cf41608a37069200245458d7b053619d41778ece80130f446fd8b5f06da06440c58009083d115e14d86750aba00ca054c45718e610bc5378a9f0c9e009c3658a5f154a1a2c55486e30fd60dfc4a589451ba2243c44d8b5d0cc602a404a872f0e5a1f741ef8a9f18621c04345877906722cf2217c45718e6009c5528aa90dc6297c04a868b0fa210bc56a85bd03aa04940c98a4d04561f741e78a6e885f1f445528aa90dc6297c54f864f15e21e5c6df893f129625344a281d5121e226c5ae829b085e29bc420c3cf07a21f72217c37f015108ae174837f0fd60ea445041d5934a313c42087d0815326bc4c08a4d05d20ea41b3836510ca075413c842f015208aa6bdcd7b151537461648707124936de05f807a9b13020c6c44d7f87ba1f42694c7d90f8d33fe2928521088201fa66bc7e5179d31fe3f28ea28cdf14943374c6f89aa24e24d2c9a50fa124fe26a893e97ff39f4072824e97b72e840908ec307ba31ea5d0c18d032e04825cfc34903e20bea578c4d115e12c9616d841e95db062c18a496b89f616ea2e6c96b153d0b2e1ed884d00f5009e1658c73012a009c3af85cd0f8a04f45734027812a009c7324a259db6252a013cc73012a0b2c1ec83db0fba009c561488589aa16d45768ad4804f025463982cb07b20f6c3ee8751004d0b2e63980950596221463a8c0f0ebd22166398095059622143af89838de2119a442cc7501291d2e1e883cf11090b2e639809505961f8c3a58c790ebe02543f1891b8e4a1f223a5cc73059602541e883cf0fba1f8c56145b58f8a009a165c095059631cc54c8a5f155229bc1bf8a9f0c9e26bc4c08737012a1a2c3cd894b128a253c4878ca711da30c4483850f0e9616d45458c130aa23034228844b10c62c8c05082ef05d2201c52688d7123628923a5c68b1552193c52f8a6f06fe2a643cd894b121e143c4a78907186223b46538945135e260439b874b130633845458c130aa23034228844b10c62c8c05082ef100e235c512c5391cca176c31349838e961d443458aa914be29bc1bf879b1296223c4f289af13020e9c2598a7d0d8a287c65e8a4d07be0f7469487dc8967193c3cd894b121e143c4a2889b194e114458a80750ac615ac377876f0aaa0d9c1b2815103aa12ca4b5ccbd1499246e1ef83dd110b2b0c3ee486d86fe251c44e87eb12d60d92420c3dd0fb916d630985b50f0a2d7c5618e650e4a37622dac6130f0a2b0c7328725108216d2433c3dd0f91210630981970326170c35dcb5f0d7520b60e186488f670f643f9807c8f0b184c3e3475381c600da3a6c7c3110a170a165c71705950a6e48c892b0e0e3bcc14d873c812b31cc04a8a368d8309bc1bb40958eee0252266c4c9099a123235ec599069e030c0e08d1a842b08545ff45b78efa357a04ac09518e6357a259c825092b35c46378802871b1bcc5d04095812a31cc555418385b21c6c0c14275802a03120abc34903ea094a0a3ccff103e2a2a04acc73170e0252066c33d021a) (q (ReplayFast.packedGroup 6 0x3ccc3a88466813b009c3978f03004e1ecc39787c7013a020404287a31be90276254872f0fa21f1c15a809d08cd12a60408d2700f90e8e3e382b5074503ce23c80f2852b15b425482950f66051a14ac4a9004e0a5439285371afe25f230bc2e90cb50a5614a80270e5e3c0a254c2950ada009c78284a9057202040428f33138e3c1a309c32315650a562b682950f66051c01383550e4a2c122dccc3f18bd15ce3978d7e852b009c6488ea1052a29bc6208a6c8a5f33cc50f4295804e12a41ee8c91170e2aec6208a4a813b1cfc3d38ade804f012c30c8617004e1d7c04e8223972a22b20bbcdd511ca1ad204ec0270c2e18640088f01001e3bca017c02f195d009e02587b30c2602740a3869513060f3c39783550fc60b640138d030ec62fec14a409d8d2a260c1f686130e5e0a642ed8e9f044626bc4f28a9915162a9455485b905fa211c22f8ba31296253c65388ed120e30342b986270c5202740bb80fd0a5e32ba2dcc613151615444d782990bb629342dc88eb120235f460f86270c5203642978899198e05543ca45b98f66297c52682e90c262a2c2a8865a84471cbc111822718e61a02111c6951d3e260c39786190c2e1df43c0868b063a3b6c7548eef0d0233d44d886d90dbe088c26b85b9007602fc3a4877093071f646ef46958c261ecc55a8147186a184c55a87b3028e25f41ee8695150e1df4516869d13a6285234ac613156a260c2ed86170c321ecc0a38695004e25f41ee8b951866252c5c88ca711da28045198c0d1afa1e0479a833b13a602d406589a29abb299452ecabb148525f661a8895972a2aec524469590022fbc785877d0d2a27844d5897d151229b452e8a4b1ade193c19182e91129260e4c18ab5155a1ecc3098ab50efa051a55ac6130e5e1ecc30c86170bb638744c18ab5151629bc52f8aa90aa221dc4a28d5d1e56089c7838680956b257c397877d0f021a2c22c8681044e2ad270ec6130f66186430b85db1c3a200461082b90f5a119c735868b0dc2117c3be8a8b14de297c55485510ae20dfc68087989c3b3cdc5c34d5d96362b645458a4d0ae20ea422f8e6b1c3a07f46ae8a1e9e6f1df43458ea90eee34e21d1c7a30db10a562108427118e0e6414a816707453cd65358b9106460cb45008a491e52286a763c68f0d4e29e246fc2e911bd15ce2a8857285830b047634f13917211c2343c6bf0d0d1ab67898a790d5a2a72799c081010a1eb46744f3190721dfa1b7ca5f06de29ba797c21f0d053cb635b80269e57089c4e34f29868601147324f27808a3af2792c6a914392896371864f144a1e5a5c5cb8b154109ae04184d504d53c0e78187d095632ac451b41b7836e27ca791cab9115934ce1a88d329e43138c3134f1f88f6110278ec6cb1e37011c25c4f19879e1cbc3e64db598c61f7209bcb190b7616f426881370f8a36d278bcce10f8e0f444004f0b915a3c2c5f78a489e2b0cec18a4f138d2a1a6c53d436f949a17345f2836f143d3c4616e81f504b53c3e2958c149e1b0b7412d82930ec93c2e55d8a6a9e130f443f44f078e4e3c1c26b84891cd61f9c1598c210ea21b62783cef712ea0ad46104297924e1e02121c2db083e090c14b4f058e6612a4781c7c7079e200274fc7e31d3d324e0dc8c9294271a9c3548a1285cf087c1734f018c2e18640094eff921e2d7277ec6a51db927be6c483e10fce27ba77dc6e1167d3aa63958ea89df31acc6684d2789ae09aa4fbca571a4e28f460f89f69def1cac36f4ef38fa600ec7354ef187b212a25eecbdd0021315662a87b49d77290c75d85709a6f148c293867e856334dc1b942ad85620ab43404eef85660adc3404eed84d21bd436c4d3580c634d2775c4d50e522c42773c5210a3a30223d6cedb0fce1eb43404ee1802600447374edb8d0a272c33f4ed78e52213a76ac5210a3a19fa756c6810a4a1a1260ccead140d1a6634c8c189da7154460f4ec784ba0afa762c7b9175a1e62146c2e305060a341b84ebb8aa2290a756ca011226280a703ce0714d53a8e0bd83fc98d3246c0a1884d18d201ea48dc0810106246a749c06300c21bfa737c03b006e1622732c2d71ca3086c12c4c3398662a82722cc3b0b063b443a94e3981e231ea71bc2d704b1384615982b906e1153e25e84bb09e2153a707c30903b639ba616c3d31859117627c845c9b8700dc01c831699ef329c432856305da0bac728438d84e2370c67b87190022050c1bb838d0e9d2cd62a88b349bff02fc06f80b29b871c6c1378cf696132bc403347718dfe1dc458442cb8f6639b416588ac995b1f4c63d8cad1d391d363a686de9aa306a431442c985921cf2631c3db05951ece3d9814515cd0b2e0a18c690102186448d82ca95870f641ed88789237135c25647b38e5e09bc3d984d70dbd1fce1b687708bcb1ee43da83a70e021fca2dacdc30f2d15be26a856f0b69051e0258a9f0c9e012c2f28aab14be28dc72d8a9f028e1ddc5544147951615445cc8a99135e27944c08913028e07ec3da83bb0f721c3c41888d5123623ac48085711d1e19c4651853892372cbc4a38d4703a517a61748d508bcb17940258a3714be17a454541ef8f9607bc3e345e98aa22a7c327891b149a0f345c983370e960c4c0658aad03fa383c3bb8aa50c9e154454c89e513022aa43718c630f2e0bc4177894b129a23b414d85750bd2) (ReplayFast.packedGroup 6 0x171c52f87e514de2aa43f08aa5149a1c9c2a688a900f2287c44680090c0633a47098d230fba2a2c5f28a05007a1a0410c89411bfe28da01ec2231516009c3eb8aa90fc22a9435f8ca514f9002611180270fae171c52f8a4d05d21f945378aa90fc22a9430180810e5e1f442a6888d1152230403c8a1f03b2002401e874b01962fd418e832113de28140228115015100f654f8a4d14be29bc5458be5146e28141b789ef007a0114556829514fa11a424b41d98446009c3eb85c714be1f945378aa90fc22a9417483a90e5e15344548079143e180c3e8829906fe26bc4c08f3308ce1a2c35f82950dc208ac3cc894b128a243c653889b0cd6198c1b281d90eda194413c85691102027c40745c784461ecc6da4223804e180c3528b550d4a171c013860304462ce401386031e3231fc36442238d4a171c33380270c062fbc11187c70e2e1b22333c0270c0631dc59c86668e4b1bd44a487628ccf2a745608a4a8b8f1a94013860318ee1d242e387251bbe31fc79145c797de199a165c0270c062d9c165852f032e064c2e3474987da009c3018c770e4a2fbc1118f228b8f2db459585c30b16239a064c0270b8e0322352c6a5004e180c396824f0fae1ad63f0893e8d4b009c3f287e10c061ad42b9874914da1a943648781065e28d43518a028d93004c3644795804e180c2b9874d0e9603c42974749804e1ad43f28ab90e9105de63d87d302ed1d2601386030ae61d343a48a328e9b33a41ee87a28e97009c3018b6d1656162c31e8b1909151c963928ab914911c9655d8ab914d51ad601387e10fca09ae620826a82eb05d40a788608cdf14ac6554667804e180c66b822310f118664938c0a8b97284419889f88597371c5b3426b94da2aec52542238c3232ca09bc72510cd03b621f8488804f012c013409d910e15da013c223004e19bc04e82cb0b9609ac3ee81371656065c6708717189a06442de866709a217640b6816f19d211642c080e70b4e135c07688fb18763c745cf8a3684d71cb41354137859604dc04e87dd04460f7c67087170e9904de04e82cb0fba1ad454c866f1552172c52f8223004e29343a6874b0e2e04dc53784591bae21dc24589510f4e20746458a048e9b1ad422f82cb0cde2aa411180271e2e1c045528a9f155a289235ac2cb0cde2aa42e58a5f0446027401385a919d21c9c3c2848709020e9c42087e90f4629bc4008173032e293443b837f026e160c174894b128a0db42d38ca7113633ec07d8367029a0a542b5809f0266215c05e466f85962e1a1aacaaf10410b2e013835504460b2c337879504d72d4456a826b02761d321aac223013a009c29786b506aa0f7c078845917261de21aac223004e0274297884d10da0f441aa486d909a009c04e82230a5e1ad463184591a46065c595848b0f4e0a5a426c027013a088c29786b519d21c9c0cb818d03263c5c6d38b2b0b06170c2de85a709a217640b68e0b177621340248bfb0231213610c8be88f4f039c719452f801e3b82111c0270b96088c0a387270f8e14bc26a8d2118de22144b58b870dfd14be2e580270446051c6748d23074e1c9c3e38a5f151602743ee87a3109a065c0c68a4d14de0ba45c38aa9100221b43d3888d10ee1a0433f8be5129607f42448a05194e32e4606831d063e02d4297488589aa2c3c6378975125a1a02111c0270b96088c3968e6d09aa31bc36f8597002a09aa426cce90e4e3c221a9cabb149d088e04e802706a61e8c11183cd06a9088e013809d06a61e8c3ca845907be088a22cc7d118ca1f2a1a9c09d06a625f422c83d1044511661a9897d004e0d561aa87e318f10d4e3ca85cb013a009c67487270fd21f1c1d383d11a461a5c0c688011aba15443d38bc50d0212240fe8353110a29c451f8a5305d22da432d89f9111a0c1c18e884d08b122161a98781052e0c74309884d843236dc67947a78e4e1adc35c875109121b6473587a583c208a23cac6b50e5a009c26a8d5b0f8d1ad635a8027013a1e543d1cce90e4e0f7c3f446b58d6a1c9c013879598ea0d5235ac6b5004e34a404e85cb07c21f1c3d280c88d6b009c3e845cb813a009c16585cb0f4e36d22e5c5cb0fba0f6c63386b48597027401387950f460b2a3d3c72d09aa2b4c2e1836d027a2c223d1c2fd07ae39b46348cac85971e5401382cb0e5a221447042cb85960f6c1e3809d1d3a2aec561474d95e21762165c795004e2134634809d0e9a0b2c73687d10026004438b8ab90035172e39685cb0f8d1e560138c75013a1d341aa45cb89aa2b4c2e587a704d21b6a3a6cce90e4e0f6c3e387e909aa3bac637874c8ee3276c0ee822c8ebf1c743f187c68e9329ac4568b9107be1a8c500473f972a2a52200ce3b08011ad61ed87d08d4b0f7c6aa8c071af11a8e0728f148d2b1a547928aa48d2b1a943508a1e8a6f0e8c55284a98d4e29ea1d1c6a10d4629f214ac45114f902760258027013a0f3c758409d8746009c29b83dd013a29bc1d18a991552009c14a853707b2297c43b8951103a251444d894b111e0dfc15e8f0315161f1c1d389e5135e26040408a4d05d20d9c6458125140a16f469184a90056002454f85cd143e12cc53e8593008a391425f87571b9d14de3e587d10e4a20021d1c09d004e0a54545872f07463382079c01701e5027604e872f052a009c6bf85371aba33843e3897d0953)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf2408841e5816203e4054877701c21b1c362868b022616dc1ab83cd0c1a2df2070c0df021e030c05480e1022603e436380950d8a1a2c05880cb06a201142db824d079a14ac0868e4916fa044422a8477096d037e08980f90d8e0254362868b0162032c1a880df1a3502a608980f90d8e0254362868b0162032c1a8804501523b0c06fc19f038a08b43be8a93151617746158028812b002404a40a981f21b1c67686c50d16044c0588351008a020c04080df032e06e40cc8d1b016a030c08880650152117c24f84a3091a10fc00c81e509f60dbc2e783570b6d0dbe00c85a1095a0e5c2e941e5832e0444032808119da1a2c72684fd0dc21bdc56882730dbe1c0419088dd194e2c5c4a58797171502a60cb81110d8e1b1434580cb015202b422a84b70a5615141b740a9832e04440cc86c70d8a1a2c065801903ca02a425b852b06df30fc2798e4d049b08b43be824c8643093c2b2424d95262a2c0148c5b195102a63bb80190332065c67680cb17c600ac72680a906f60c82054c68b0eee16dc0f8801902e6107c12687d106e6078c380877d1552297c545893d06de0e04054424f8aa61544541422d9532310454b41e58a8a12dc015864481f3044c058804501f2020c07381e500322be20f2c0f901620d440dc8d1b008a044c07282f91bf503e608980b106a2011407c8d1b092e1dd40f28c7b08fa311c23b8525049e00540708777045a0964170841d081a07be3e682ca83cb02c424b811306a2011416a89db04b207c410d81ef01c611e42bf8e6e81f3044c0588351008a02fc061810f048e02b40f284bb08ee11e463d80f905aa3942123c01903e22ef4008824f08fa2af20f2c0ad08aa0e6403382db0a99044e0588351008a1afc333811318f611fc24b84bd017e146c5c18b7b01f1044e35f8351008a320c05880df032e06e403d8d1b08f6030c25e84bb09e204461cc8b2500cd02c61a8804503ca1afc64180b1010612bc31e8398816301141a881e50d7e199c12381110226164c2cc859d18f611fc05883990d0612ac17d468387321afc3338c7b08fe2f7c07c80170eee116c21484b90a821fe2058c1e50d7e0114058849c8ccf087416a82588c7b037c03d847b191d12be08881e50d7e0d440228c8302260bec2978c7b01be065c03d841f08f612ae1208684893b11fc202c53d097102c608881e5048e1afc1a880451906044c2c985990b3a115424e84f909ee00dc06480e101621ddc20282fb0a5e31ec756867f04821c7c565440597c61afc1bd838b080a096410e83eb084e1fe457084aa880b032c17085c10641091e0f286bf02220d4412382fb13b6101420b8c2086430dbc5538c411551091e0f286bf06a20114641832105aa090412343218d7e096410e832107a20664674436f8f36252c476836f18822a4c545802915310dbe5488a9700522a22190c9ad109d091e3418c7b01be3a9403d41e586420d442ce85990222164c0898247095e1f641b78aad05f6079400480cb0c061df45528a93153e2a2c54c8b5d1d9a00a2301caa10b8f2e5455444af85f607d45cf80090852108c16a83c707a20f3463d8ced0eee174c0b880670a7a267c39684cb0f8214a21b7c7e31675091e19083510226164c2ce837b073a0e2c1b781e5048e12bc17087e317a20d045b583d10fcd12be556877d1a2e2a945548b5d102e1e6a123c68b048e1b145e1860286df0e641c5839d064216742c9836f0d1612bc36284a70b8e180e3be8d171552297c5268a8b0c062a943718aa88c070ba43278c588b8f0d441e680e1021a2df401b899719fe131a1b7c35107320c842c9804513b6095c16a8405082e0dbc07280e1042e39f46e18477191d0dbe116801512e61f2a190c59d0642044c1a8804505c21b141a089db03ba15341cc81f10b3a171c01b877708aa0b2c02286c50a8e0dbc25c45c78b3a0d4402280e10eee0b2c362854706de07c425c84f90eee0b2c170876504b20aec116454d8a5e096420f8311045914be042808105aa09643f3841e892f0d440228d1b097a12ec0df84f107530e64574806686df0d44022836f01c611f423c80e7006e2efc63d436f86a201141b7825913b607740f787cf01c2086c63d8477049d07be1168085010207ba1b7c77505c20c863bb82cb955a16da127c03701f2088e0f8821704ad07565f181d483df123400b80f883ab13e42d04115832e0faa064c0df037233ca055ccd1043e1aca01ec0e317761a22013c58301ce14ba004c04b004e180c004872d1b7e093c35a87c68013088c00480270c0631dc1658a8b03de1f1c3e58a6f0e5e1c5c3ee83db07be032452f8a4d01562aa2004c223004e1f5c2e38a5f15521f943f08603001207543a685730f2a1c043ee817315162a7c537837f154a27944c08aad0c9e1b8c6118d850f322bec48c894b16ba19d46bd81d71d9d002611180270fae2aa42e38a5f0fca29bc52682e900121f7401e81150e96153406580e7111a2fd40ecc3211409045601387e104461f5c2e38aa90fca00f430180090fba297c5268a6f151628dc05587d10a9a384c34b818d111a2f941b78a050b7a2a2c3eb8aa90fca29bc31e8877023a252c05a8d92815705cc1bf8aa50e022ab435d80a9953e2a944f289af13022ab437180aa807b002401387d70b8e1f943018ce91c261a5c01e8e7516d900f611180270fae) (ReplayFast.packedGroup 6 0x22f42a88d7d0ae232bc0018472815301141a8866705c233044ed87d3037202a414982850522090c5d08bc50cfa128478640a9808a00e417083511982276c10c81f880730d4402280a906de00e435f8667190603e403380c905c233044ed80df0fa606e408c80bf01c211ec24d40df8a8e127438f84f90ec9032602280390d7e0d4433380df017e0324675800e81bf0dbc07c806700720d4402286bf1906037c2ce8113021e11ec451411388aa228a087c03906a2011435f8c8301be167445180df008a00e435f85990b723c7a07cc0390d7e055a01cc77701be16742c9836f0b3202a41a8804501f2007c05a83a919e6067c0dc803903de043c1708341022607540598603028e052c5c28e110221051e2a3801709b605140a382130bb630ec25c848d099a14944b5876484271df434789dd134e2a545438aa314b6084c2a8890111fe251c5968b5b03a62dfa109c6291529043e06f859d155a09341a880f9016a037c2ce8aad0b3202a42c98cf3033e043a01cc0a906a203e405a8cf3033e037c2ce85930b3200e40f7c68b0d8a0254087c77d045a2a945498aa915161b8c2ee8212807302a41a880f9016a33cc0dc836f0752011406f859d021e07c401c825905c20b545568ea708aa0854009403981520d4407c80b519e606e41b783a9008a00e422a81ef0fce085623b840483df037c2ce859901520d4407c80b519e606e40878241022607541b783a91682108408887f90576151c379876483ab037c2c9859901522e4c088808505760ae405887d0822703e405a810f048202a41a88cf303720dbc1d480df0b3a164c2cc840708322d040888085057602c468181ee821f02a41a88cf305f610544ed40f9815201141a880f9033e046405f80df0b3a043c22f811305960dbc1a882e10d8a0d0407089db0032126a089c0f9033e037c2c9859d015200245c981d505c21b1408941d5955a3a44556877d154a1b8c64f8320821f03e40cf80df0b3a164c2cc80a9021e00245c9821502260b8455681d4842b1a2c36281d5845a1df45498a8b0bba2cd2089c2150221043e2c985990b3a044a07cc0df0b2616642ce80a901f2117c25384a1021e0b840898b930fc632d40884113822626cc54541138226396c59a41138e7e15445798d97172a179c55140f981be075408b80bf06de0d5c07c80850b2616642ce80a906a2011408982db04b204444ed81dd17260bdc07087f917f907561b7835701f2021406f85930b3216740548351008a0ea408982db00ca14f412c811113b612e44b381dd03a90dbe0548351018606fc6794357815201141a881b90232020406f85930b32167408982db13b6044417b83cb19250b6e170810f821e2ab4126c0090b6d04461a880450ee2096207cc0df0b2616642ce8351008a03e405f800f07520b5408881138d8a02540874111801e02c412c89cb056604442a3876509f212e2088c10f0b7225ac36d40f9808a0d4407c80df0b3a04440898009012a03842238215815201141a8811905aa14bc17b89da8227037c2c985990b3a044c362810e822701141a880f901be164c2cc859d021e03861a880451e2203840334111808a0d4407c80df0b2616642ce81170752044408786c501c104462cc8593016216740228009012a03842dc8e9908aa16ec27984b881c30d4402282e10a8e0d0425c84550071037e0548351008a047c5e680e11a6602d405f819f0372037c08980f9042a04441ab824d0096025416d43578222044c0548d33037201141a886bf0cce004c55e424d849a0b6e75e84bb0a9e13c47888066849b1b14363810e822302a40228351023e02fc06f8d330372044c07c82150eee067c05a80e1179a00ec23d843f049a0b6c363811085b702a4699804506a2047c05f80e101be044c0dc80f9042a00ec23d843f002624dc16a8ebd1bf609640fa89cb0566019c27a86da849b012c04a85bb18923af210ac58708f223e2089c0df01522ee410a80df008a0384089804b012a093416d80670a7a13246b684be849b0854054804506a2047c0258095017e038412c89db03ba00e40fa8477191e019a10ac0e1008a1afc23f84bd0a7a019c0abc1f505b6276a089c04b015234cc0cf804506a2047c05f80b5179a04440878351008a0b842a0825913b612f40ee84770071043e1168aad021d044634586c5045a043e3be8a9315160c842ee881481bf1ddc02280df188e148c28c868b0d8a1afc36384b7088635d206fc0a91a6606e40228351023e02fc5e680b101f2372c02280a91a6606e45e680de81f307c410a801081bf1614058c61f00121882054c77701be02a407380e3022603e43638095016203840a480e906a20114087811105aa0ae4129815703e2019c01b8455099e21fa088cc7b07d611f41c5837704d209c4033803708aa34c2087c3cf179231ea070c351018606fc68d40df8152039c07180b106a2011406f80e108f212dc64280b106a2043c68d81bf0751043e1a880c3021e0442070c03703e2085463d847d096e14645da40df8152039c071811301f21b1c362868b01620d4402280df021e06fc0708c7b0752115401b81f1042907960ab806681c32f242db40df815203e4363811301ce1b1434580b106a2011468d80c30222115405681f1042a31ec4ef85b681530d4405480e501be030c087877701c2079429f854518f6)) (q (ReplayFast.packedGroup 6 0xc4a19fc58f067d24fe38a8b290e4a24b249ec6b905c23ae43b287f703fd24de2fb83b50f7110160e287f708090cfe19f80f88c071204301484f8fc63a7c38e8935109d1f4e2ed864a8e831e1461083cd05ed159e28f87d281eb065c07a4109819e02dc2b3874102111b462fc8b588473177411c8ba2826f1b444a540eb826e1c5c3788aef08ce03ac1f049298a260a7c418491f82b20fd43d441c98aa616bc2d68003026201c4261418b85c21f8c1e68b93123e2dac0c581c8923f0f3419e8420922f02d405948fb9416087c35c86b291f30ed448b48f18096297a472c17b035d23862f68ee481432cbc0508e3c919b25b43e789e3178521c65ca8a5a883b0d0c2c9841c85cf01141a186bf1d520b9a108c871042120ce3508a4a8c07162c30140e186560382217c691085d1dee05d883283f7244c0fd473b8c9e1cea03fc77b00fd11ce3938472915b0ba46a548a38e4e213a0a2c7150fe104e639386d680f704e403d413f827e01ea077c0ef00f502fe05f807a818f051403d409b813601ea00bc017018d052600b8148802b00540a440f5802a03d22c3c47d0b26161a43fc34910fd18360428081016215ca0b3c7e517de18320aec16702ba19f2443ca7114ca0a743cb428f9d520a3a442c04b146d22064aa810d00f50b1e49982c712a504ee09d807a8917160c2c4858b09151c462a88b5a851f3b5c007416989f6108c2108169051e019a239c93908e503e607480f880df01bc0388710806b179c46e8b2f194e2cb45ad8901198e33142038034855b1214156487f8736107a3d6c19b0f5921e6601866a8483291c1208a4290db121433f486187b6003a42bc6090f8d21367038a70909730645044833963e2bac42542038c36080a396c72d0e5e003a2cac2190b2920b615a884701da3bda17bcc210e4e31dc0cd80b105ee267c2918c08826f38ac4168137064d02ce059807a905b303c307896481d71f240cd87c6806f03ac01b4821838a1fdc2144815826e18321e7c2d9079e109a20bc765082e1d82144c4fb0ac20a22407c41f101e0a0c1b8480f92e20c4a404c2d919a518365e78c7f0c191fe60e285990c991836306800e845b08b46a647e997aa2fbc658800e8fbb28b46a285e7001228ea085c0d5064a042c60f47d99d5e16ba3e9c19b01611f3617187648183030403d460f8c1a183a3e0c5270161183e307800e8f67148c0cc800e813b027444147a7843e1ae477c47a38e321c6c007473b8d1a1c14765873a8f2b193c329821085b7020c16d478985d2381465f4771874e24223a6cb9515451d2e36c85210db91d263948d2c8e8f1b6436f84ef09b11bde3e387c9196e066c00746e787a6390a372c083010a0f9a368cca7182d1b261bb837103260fa2363cce70c4e04c435dc50111991ad61ed83d9001d1a96396800e85130dcc144816300cd1a5e58c8aff00f51a0e5c787968cfb09c41bb46679bce1e5a31ec7f7105918861e883cf001d187e68c8aa88c3b1214301c5810c0e0ab62c282ad0b01173e0078229193516e614981f68b6f34dc76d44738e4e11cc735450b89de049c285459d8bc2374a2a7c7290e56003a2a6c597056a0f161e2800e80ff01fc3be454594120ca4528453d949614961948a028a3716242c184810b4d12a63508a908747066c5f842558d720b8412a407d961a282a03dc07b00f901fe1d184a880fb01fc03e800e8a331e5c2f88dd28a171b4433f44f3899a294455584f31a4a14642858a8089e7133427945198f022aaa285c329147600e450444fd8e2a1bcc3b284e90dad13e66d287ea89eb1bcc2a4876089e72aac278ca51157629ca270c8c7078a1092266c21f0d722ca2257c7210e3e003a256c6490c8e152c2d244ab90121622253c71f0fc631dc049851f193624a458744a388fe266a250c6b90451127e5ca8aa085cb0a0c172449d8676358a0edcb4303b5006e2cc80450035126e2a98c56892f25ec590800a807711e401d448d94e60024533447787ba0f7c797800e88e724b436f44479162251220ec0451ad603a43c4818f184d103630e861b001d101e3da82a90f7110161a88b5686df294474a8a4286af1f24555432787be003a17bcd890f92149c3e542db810a0fa216acba50ac9091e59688b1178108862f08d4c82ef3c842b14035913218a200dc54b0d8a12f2009c2e10d8a336a007cc3d001e1f72008c54b096d003e3c0800f02ee21e2007c77d0d160c740098011001e00d43e9801b115a2ae434e86c9166623c200dc31d0026004400780350fa608844788cc10d42006a110c0130022003c1938dd50442247a0bbc0130022003c3c08abb065a05dc48f40e38b162d9201dc593008a0d3c07380e3048e00ea165c0e701c62f7401b42ad8afe066476d429181761592142cbff0f69093e3a38b8c849b2e6c6d380e715c1090e4ea800913d902864a38b2f0aa61e6c3cb856304fe05642738811108a02f4050865a8007000c04f89d71bde142c26142418bce17745288009148908b66b0895c842b1e4463d40df8a3e037a109c5e716fe2c846cb41f99b1a002412740c58aa203120f7c45114fd07561568bd2836703940d980c30231055e10d8bc282971e5c3cd84e102a61ea20a3cccb1bf21eda089c0d50051043e37286e681f335ac18b83150c16181c3f340e187f60ff4162883281bf066405840c99026) (ReplayFast.packedGroup 6 0x2d4c1e7430386061e021e7ce350f510c0e6a0830282ff013403e85530dc605fa1cec54b19b22b0c1a8c6070c16003a181c03906061ddc5104303879e00e41ce8a0d082e185c47589570efa1a2c3508a1d06a2285c01c8499142a0c0c0ee89c714460bfe00582ff12f50c0e01c834b05f602d44278e3d14460c0c46e435180721a8450e84170012288c1a88797128a0934181c07d12c6285422b89550606176c2f38bcb14310d463508a1d0cbe195c1a8838d08ae283c17488a08c2f105c01c8a0d01f618b46208a1d1ae60e3422b8617141d105e01c84168c5b01344b180a1142d0f3e01c83cf082f2e5450d43cf80720e741a583cf0eee288417d8abd0516105c0048a230efa00e434586a11c46287422f848115d6285450c85e71c1a197c53d4417809a00e44b180fb142e310450e80a115d623ac50c877d0d1620e4711824d08be39ec50a43cf807202fc3be868b152e20e21cec03907320e743be43a1838a25921cec68b0d4220e450e87150a8e1bcc20b43518d4220e46b98a1c80fb0e844d783cf131e01f45c8899c80fb01f44d583a1188226ba03ec3a1135e0f3c4c7839d13220d444d387811a4a265419489a11332087c3c8807c879f0e844d783cf188226aa1e7c3a1135e0f3c1ce8991074226bc3c0862d133a00e44ca462d86a2269c35c83a1135e0c8c4ca8999043e2de479487911cfd0e761ce83a10d5226ba310c7cf0a2312bc4e744cf8d7e1266240859312d511c63e487c708ce10321e8c71717aa18843e443cf9a4a26821d0c77513290e763be804b135d0d460258b95135d0d062168d3c83ab1adc0ea4303809a2c6c6be80d7165a1c443dc8407060620ea121c6e507ce0af44164135827602ca048c7dd1461023e1388269027e04d42678066811b1dcc5c3408b8d8a3ae203dc8d3098501b61208eba809b0134238406b8fc2260c65b872313a901a617083510681014603d8066809f0ce410f8a0b0d7e1aca026c7810116278404789c90646270c036806b00d20144026804f079e144426689ba8117023c4e489bf0646270c19789b70a2226ec036806b00d20144026804f01160f444e8408b8486023c4e4832313860e744ec808d0122179c31689050d42022a121c08f13920c8c4e189bf073a276428889bb00da01ac0348051011a0134048804f048612644e885dd0c5a240c476802901962de41d04499811e27244df832313860cbc4db8511137601b4035806900a2013402783d18a6a087c1d0cab912f1022e49588c50115023e1d084988117022c04743a1874226fa1e7cb9512f10e8628889bb05c20c741e789b70652270c5ca89dd043e01f435c83a10f2201021e7c511137600e43d7439d863a14444dd869b13860ca419189bf136e27240e2870305c21fdc2028aeb074e0dec1cc839d071615244f483cf13da0f4432485db03363b1477d83ea87a313ec6388ef4879f15243fb83cf07a2183c007864909f625ca381c511137600e44e68c4b13c11a6e49f89b7065e26fc4e484990a2226ec036806b00d20144026804f0d361df4381868f12f11c0e38f807c8d3714444dd82e100262734020877d0d161a6c5ef89dc893331044f0408b8e0214444dd808b01221c0c4ee821f0d122e0c22f86bf0932273249fc31d137e1ebc3be851113761a2c11186a113c11ebe69289cc8a2326fc28887750efa2792288c6a908e327943ba89be85c71c5437886d90dae1d8c3b087250556145427482e3001e0e7c03387af02c62bf449f42018caa08045c4851108e10bd617a86288c8306f432087a31ad12bae1a5882095c31b8c5854adf823204742cc804895ab00dc00747e581de02ca352c7e51bbe1a92304c6090fca3c6456a49758fca1c9c4ba46a58fca25d463f86a495ab1f945ea8c7f001d2b1e4d78981158d2b4e3f08ad28f5b34dc3d64ad398fe1e8c4bacddf12e92b2e35c8eb895870b643fb81c51042109c2b08b3e886f16b421b8d96958314d472f8d62957b07dc17d4ab59c5e003a25bc7cf0f4502562c984b7097e120404a4ab38bc632f2557c653154f0bbc431430d902220a442c880b085a0c322e8ce971cfe0c521d9c2050e1e0ecc2e8417f8f2e199c4a288b10b5e1b8c3cb8945165a252c65387b50f72101c384817f158a22dc55384df0896130a553cefd0ad2027c6cf4a9d8be21ac2548ca9117452a5e23d8e2295233bfc4a546c38d861b62270c1bd09c1148636c86dd0a421362544c5f118a9033e06980cf158d2a0e042808101623bc223bc477141529ee6cb8e8711d5296e47c8b211b5d28b65c2881916e51ce62f38e8f0c521ce46f08c9c944b117c68449f98e2a1b624f7c0c1016517ce35f83a0891b17742f3848c8bdf17bc2f9883493c71afc5c146c39dde1b0c3b249df852e29324edc7c70f920f6420649d58c1e1f2a4e5c2bd1bb1271637187ea90cf1f1c433860e90c306f400747cb90c21f2a4d6c3b51a15088e02282230a96166468f84bf087602fc695811e9347182c4e242a78cf20a9c33a4997876a3a8a4c9ced90f3506163fb82e10a9606124c1c7e1196e25d630787c692e71f8c4c949718c2a1844007425583e209524b3c34312cd25ae2c2858101ce16da165c485090e0b2a4b3c0e9169125962cc8e9a92ab17ec612495387920f2c00749498fee0e64211842103860b7c033405f8fc61c7402f49418d66))) (q (q (ReplayFast.packedGroup 6 0xe2602587c907121f42525c04b18420e246744a459a3a2c223c1c19b032e170c3c180b2945f012c3c08aa89437012c3bc4a17865e28224b8cb91140d171e2e38aa08adf25c42b745c78096171a50ac04b0c3229ba507c2e91c111e160258c1f15151a7e00484a886ab1a7c1aa42f78f0a0bda4d0c5eb192d14b6470852c8e6309bc717850b1ded1576216873086eb1e946308374874b15642ae857482df05bc1d248459a26019a334cdf31341161e5fb8aaa87ef1a8476f427f893a0c9c074861b0b0d09ee597890d0ac615ac3b68557017a2114381827b04fe19a200ecd8705ea00741fb823e941b0f1c67444ed89da1b5a1e8c7e307a127f66fb8e6104de103229dc0f10b1100b63b9802d0a7507562a587e103a927b63aa8cf08c2f1f8430b46358ec618d43b242c185d20dfc65d8b8d06ca07f416045219bd61482047c6d700a309bc134808f001e132c2698050878b0f0c1e249e985c20d2421049338dda1a82255c7491812304425544a980962a4c25487808dd724cc3b986ea8953012c54984a91a82285a254ca2f00962a4c4f486a7095229d44fe89ed148927f60258a9306460ca4533803913f90b4e66f82d28ccb0b8441043898c1e2002183c66505d60c1a0acc159071127b60258a930d521a3c50b84cd151d106e20a841b05f527a6025877d152527965518009151d277e02589de93c3193c5c482a7041d1ea65ca8a48820b240c4a58959198e189c3cb879b020a13943d449dd9552293c5b48a0693b31db44da49d5982e29f24e8c34f1a3633cc2c980cb00522a2a2e5c9f10b9505e61fd8179080507962a185490fee02e41cc8b3b031a070c3f381e4939f162c4e7480f838a0cec1c583c108461fdc40749cf89021adc457861d01de16124e6ca01083a29e2397c72f081927262ee862893870e3434b49bf866e15242a1895312911d6620f8759084526f649b8df30ee503b676a80ec937717c40bf49b7975e25ea3e5c1bb01ca0482399c00f0a86181c39a4017802e1d4a2a6c67d06e60ddc134854c8bc7193c2f1468d916237ba101ccb7040610343e545e38aa62e8c371868d1522252c4a68c571dba075c618892b05360bb42258453000e200c39d88d30f5e178c26186668e63137c363469f8d3e10321aac355136e1f421aac7310e660d5400749b7864e121c4d7cc110b11269e4ac895712ba329c4838b4d134d26ae2a9894b128a253c65388b1120e15942d78c291b5a027c05e4151813e054409849a78c5206b405041cf870620320b2c165039d0a1647588ed165e2564609856508960a1209fc13f06e5268649b84070f5d267637089f893332dbc3b98eb48f4b0acc3d2471d88a22cc46c04301813a24541808b888dcf29b41918a4a8907120c66e428b8d8a151c25f425988fe150425e425784ae0a2c12c42238d8a088a0eac6b70e3a075456d42c78e160b1a0b0c1610dcd13866b485430a92138400749958dc60b3c72e47c18e121eba311c6230f6d0d1e1a387c08fff0ef43ff4991835a3142437c86f18ed159e3e485670dad21be3d68c208103021404080b0847b31dc61083c71082147c2918472841f1dd4437820e823706ec11e811a931f0c9457b49839a7e354c6a849798336352249dc0ef127525ce22786de8e47021439187cc92d70d3c57443fd8e521b7a193c3dd064d05d60ba83fc92cb1d3c360470790721df2164c7070591258e2f38862927f2a645458e5b0bba0024549492990de1dd2490ccf5146d099e133806680f7016403d414b91ee252c4ac85af0b5a261c0a5427d88a22c54331827d109d0c363b9869a809b0134563407d80fa013418645ef80fa01342f740a1809a0282067c07d009a033a48fc07d009a393a482c04d123d2266026807d125100d603e8034821f0134087428580fa01341424713809a01f438940c980fa0134064486780fa013470c40e180fa0134070414b809a052a0bac07d009a05d2427c04d156d100603e84008dd70134375402f809a00ba41dc07d19ed156e03e804d0ab5125603e849483a7013403e81d2871301341c444b3809a01f425945fd809a01f42fe434d80fa01341a64835809a01f4755453b809a01f429d483180fa0134636482d80fa389a0fdc04d03f51ea602687a88f3b01343ce482b80fa0134490455f80fa157a296c07d0a5920a603e804d1379209e0268de280670134019482580fa3662409c07d1ae1204603e8d9e84c301f40268260901b013403e8d56901701f444c444980fa0134224410580fa0412003c07d000d201e03e880c900701f440347dd80fa202a3e7c07d10051ebe03e804d15891dd603e804d10691dce026807d10611d5603e804d10251c4603e804d105501ce03e804d00e51c0e026881080b3013402c46b3809a20a2350c04d104d1a6e0268824891b29a42468a648caf013403e8b990be23a543dc8407126e204c4698657166a365c53d88eb08960a1232bc04d00fa193c2f8867108da328c26186670b5a1bbc444894f06990bce03e82f28c5b184c3bf43138b323c6a0afc15f153d0afe3aa82be81eb0c5c07a83128c2f1c5c433410b8ab217c4085415f94be29bc50f815f1499179e63e8a5e88af2aac52f8a9f149a193c2f4428f8d7e0a3a1cec1c50b260e7474d41f787860dd2043c08703ed105e03380c315790b962c9858085570aac17243cf809a) (ReplayFast.packedGroup 6 0x24b458740db80da057c006806b0586036c21f836300962aa452f8a05127e0dfc4c840db80960024254800d02be01ac370806d05860fe417e87c501f611444c08a991552297c54f8a8b127e1e5c1bf864f0ab23804628894b128a219455788eb034a0bc46838d3b01b611b4403884888a3127c3cb894b129e23b4483877d0f0226cc41c868f063a2a545198d250052030c4e48a79019639ca1fcc89500962aa454f8a8b0bce193c1e8c55918ad0b0e025806d0dea1bcc370815f00d61c5c00484a905860fe45548a9f0f2e193c4a283d10aa6258a1e8c04b00da1bd4379871707a228da1fcc89514360f4607487e90012127429a87c3125a1b7c09385888587012c0af806b07f2012c00484a9001a01ac370806d087e0f443e2814d0e6e1e5c4a5894f12a2329c483881d06c6260452f8a9f140a0dfc0d683ff0c5218bc2a980751566351c2ef82f507ee23541618772887f012c54c8a9513fe1a3c49143d180960e9c0af806b0dc20f441fcc97115510f4638b87d10bb601ac7008901056a0d8e5c88353972a280215ac04b00d630a450240b1809603043bc409380962a645548a5f11ea2812036c7c500d61c5c004809300da2c0410180b10ea20f3c44a406d812601ac036889500da024c00686e10e2e00242548e6107ae317430685db0ea20ad41b18797129623b43c0831d062a032c69d835286c7057c24f809286a72e541b142b587ae1ecc6ed406d8126003437986e102be01ac1f68717001212a454182b50cfe117c03686b50f1a1f440ca85db06a62e04266874f1a710d4e1a98d0714b90d4e47589470f2e0d4a036c717001a2a0c15a867f08be024c370815f00d6148c2518e611a2a1e5c4a588ed157601b215ac7170d721d4462e87c70dee1f240cd851f1622173a049c04b06b21f140a686e102be0034035800909522a645548797129625144a788ed1162241c15a80930c9e194454f83d1151624fc54785af07f21adc53e80a30a621b1a1fcc04b0e2e003449f87db15150f46025871700120ad4049864f153e2c041018751079f1cc45db800e856b00242a984a88127012c0af8aa9001212a43708797128a22c44a58ca70de61c5c04982030eae28dc3a781610fa21ad415a86d30a5211f44ea42b586ee04946e285b282c310343e18cfc816339844fe81610819024e025815f15521b84006800909521e5c4a288b10de624fc2d7812501262e043a788848127012c0af8aa90dc20034035800918ae12a454c8797128a22c449f85af014e04945478a8b129e241c4a588ed194e243c1ac87c5029a1bcc5268113140a28dc061874f06e60f6c0498a9f0f162752049c04b15162a645268113140a24fc5f68a7d01261a4c50f8e1513a1024e2ae866280d7012c0af8717001212a40358a6f155225b41e880b115162a7c2ac864f056a1b84049804b0bce315a15ac2b50096057c035809314dd0ad6025815f00d629bc0588a9f0c9e002425483d11516156438b896d001a179c441888908ea2a3a0afc6f10faa003438b8b0508e2159a035c00902be0ad40068a7100d60d6438b84a9172a29ac1fc848d14ca156421f86e10dda04e426085ad11ee2224653894f079e1e6a21fca6514e2380444388eb08a239ec531845f13350fe66b983019a4a298a15ac09300d509e61fb862682bf01ac006809314d101ae006806b01621cfc03580b110e202c41e880090952057c2ac89b282bf02c41e880090952127c0af81b18bba26ca0afc0b10e2e1f8c00484a902be1df4480868b1072189c1708acc82bf22cc2d7894713b21e6c1af88b481630f443f1800d0e2e1d7c2538935016101ae3be800d172a29ac0048a6914a629c438b84a90d161aa4353867f16522844531845f043e35cc51f848d14ca156473d88df13b223aa006c7170fc21f24035800d15a61f8430b87171b1203ac535804b001a1c5c3f08ad30c2e36240758a9f14920c8c025800d0f022a7a075c00918ee066c30787e7056a39ac77b843f0e8d003602583a715a61c5c3f088570c2e0024254866d15261ad4075800d0a9606c452685e7151629bc52f85590c9e22d40af888d17ca09dc50241b18d1e185c5698a930d6a06c451e875b14a506c638b86170fc22b4c42b82790362290a13cc7170c2e1f8456983a715261ad4075800d10ae002425485590a9619b413c82e90eb6193c45a888d142a166418084eb15ee2842180c6c51e4d09e62a58a3f0efe18b40ec82778d8a01142cc8ebc801b215c00641b18eb62992006c04b001212a430c80fb0c4a0c044938c0b1302179c5458a7d14de297c55485590d220dfc3278789141e22d44318865041a082c06c80d71152242c44f8bf906ca0d9c094800d10ba1a6c0d8827707f1003643d87cf04f20032493c04b18162932180c04b060229346648a408603002425489270d1e0c8c5298a6314ca0ba432784690ab222d418049278096002425489810bce2a2c53e8a6f14be2aa42ac84690d220dfc18f864f116a218c43289151216227c5c48bf906ce082c094827c8c3318640ecc04b124e29340ec8a6e8c33186454b89de8c33012c2ac861915152a5e025864f0c32179c5458ec914092a4e38b8e548a4305c42904a8f809600242548a8b0ab224fc2d64a7594be0dfc3cd85531296329c14a8562851b127451b405f80be0a343b24a6780963a42047c08f0db1)) (q (ReplayFast.packedGroup 6 0x4f41bb8561125d01ae34b809306da05bc035409593860e341b680930b86134473c874f00d5024e09e8a45018d01ae5a886c1166e1e0c007401d80962a6400485870bc212a42ed805f1552260443b879b146e23c41c289c3071a0db47258835053215bc0078c690286246c3c1400d809600242c386b111e200745ce87b50f7217945268701074e0034049809509b601ac1bd87930952154c052406b809601aa04ac04b173a29343dc83a7015a260434d838500d731440d6828d140900366c18901128e1e5c3cd86e10019007602580090b0e1ac447880ad13021cdc4ac895712ba269c4878ca710ea251c48384a90f2e1e6c61486290c4e28dc3708385140a067c1fa852b09ca0e34350827b1046235c33084430cbe0a5400e8f2d1da2164c04a8a1f0ed602fc1288d1a80bf012c54c8aa90012161c4c08737151624fc2a880ad0d6223c402f84a900f60e14035806309b6134434d8145153e2e640fd8093935a101c3b9407b8aa21e6c628894b128a06b40d28ca711da2cb45ad85650aea36f45ce806d880e00ba035c04b130228dc1c28e79074e1ee4109895912ba329c4838c131e42189c248850307ed017e2a880090b0e1cdc4d389ad0f72017c415894511fe0fc43cd405f809600242c389a70aa2260432b400d811e229a004c04b0e6e1ec400484a90e2e00340af806b00da017c04981f9013605844c08a9915522a7c545893f00f6207c05680a50886036c60941618f6207e400484a9172e127c39f81b11722028448086290c4e1e041fa879b129625144d58ca7116220fc64c85ad11963c842168b7480f7012c3d881f9001212a439b898115322aa454f8a8b127e0294056881f14fa1b1406d8c9908960584481890111da251c4598b1d0f4201ec5474161809626043138c290a562814050804511d612e422f8e7a81b723745978ca7163624044a58b1d0c4e1e841fb409b80961ec40fc800909521c1c4c08a9915522a7c545893f01b6287c052864f015a207c349883d0d361acc21588531196210c478805d0136058446e8b2f162e2c6c4808b2304f10586025893f15320c8464c80bd089630a46a981c8826f16b42d981810461036e02586d709a6130400c8aa9151e0bdc444808f0d6a253c72340ad870e06ac62840a58dda3804333890109ba189a051cd3b0ab202940518883111216ba049c00d00d6017c04980ad01b62252079cd251481036e1f6877d0f022e54353832f139902b6442804b001200340af8aa90126017c03584a90e6e02b452f88771296329c4ea804b1552012c2478a9914be21dc4a789071296329c4a28a9f0c9e26041f6855312c610745028ab31a8e158c71e81ad1852112c05d80b705ea18bc2ef88d507ee1dcc3e7825f05de07a4104882e815b012c049806d00d60fb40af800d0e2e002402e8b01020e036c2ed87d11cc21ad409b8a7d08fa150407981270b12174c29481cd015a39c426580670e9e05c209bc04b0e2e036c2ed8e61149a017c004815f15522a7c4c08093045e01ac2548137070e0e142a980750dda063a09bc1370f35036e025871702be0034035806d1552002410180db1cc2293402f87d10d6a2a7c049822f09521cdc0b0879b0f2e1e841c386ed0096260435984ff0c9e2a642a9818f07ee189c41d8902831f193c3488ac90cb20bac42741618096002454c84a91296253c6538907182e30a453e8a05024f11f417240db801212a4206816104de2b9c1bd86db024a1e6c26084470b61024e38b809301b6300402580db00be01ac0af800d024e063c24e81e113fe2a641978f3083c3012c06d871702be01ac02f87d10bb6049c0c7849d03c22aa452f8877129e241c15a418f80960fb451b88391be1049e025894307da049c2758f30824f012c52f8a1f1a22173206dc09300da119a049c04b00be1c5c20687d10126036c0078197024e2d7c36641278e2e024c036806b07da00240c7812700ca13a43e6418f8e2e01b436b40db8096017c036806b07da1c5c23e851d0a2e1b3436d876505061c8a049c717081a1f4406d80930d6a01b403583ed0e2e1b5c776824881271c5c20687d100d60fb40c787170fa2017c0af800d00d6024c2c442498a2a1c8a049c3a701d21c1c04941e193e23cc206dc04b0e2e10343e883a70f8e017c036815f001a01ac1f6868b0eba1b3406d805d03c22d7c074877d0127012c50f8a050656024a0f0c40d0fa2063e1d183e081b7012c366868b081a1f441d383ed00122d7c2c083a30b26073400785d30a52134c0778e71015a0f843be804b12c2134c2658a99155228140d6899306f6148202fc06d0e2e002406d805d1c5e017c580840d13ce0f3c73084a11cd5017e025806d0e2e036c02e808f1c5e04e4260815f001a017c0768d8f0d7239ac1148b8106f6063c5548a8f088e1e6a0c7c71700da04e402f8c7301d9017e025806d01b638bc38b805d027201ac1f6815f001a002425189c70d6e266c451847b0d6a10f4093813f0fa213f469a84e900be1ecc0c7824b04920a2c2d180bf19e503b6076867e81b701b409c84c10e2e1b640af800d00d6002406d892d056607840328127178a1a2c35c822905861df417bc04b1552297c547844710ed0b0e2068e690fa1036e025815f00d6002425489c716521a2c3be8a75155101b603583ed001a002437a806d01b60bdc3a8850b1652) (q (ReplayFast.packedGroup 6 0x28ec12d81b701f60c841f6831d05c2005c4108a3100d228e43cd8945129e2cb4483877d1b061a2c0488a270222107c649819f0c5e14ac3b284af0395044617b830514760c84170825b074e0f1477a87010eca2e5428b8d0481231e6c4a28b2d1a1a253c483889b076e0ba45f08ccd06ca1c0415187650ee614ac42e862f029e06ba034c09712fd005e190801714720e7c63983210fda0bdc17086fb0acd005e1a28a3105ee0c1451d832105c2096c0db831d0f3625144a78b2d120e1df434584d901223494515824d00d2044404580850832005a26cc7b51e1e189a1a2c321012e136212dc1b705ee0c8418e834505c2096c44285679a4a28aa1e8c3d101b5096e02286c51d820a4c12d41b7836e22122aec25f1db9036606c80d7009914de0a6813302c206c41618e1a8a5f1a940d8416b850e003a00bc593008a14dc2ae8123001e005c0b5852e8abb039c29bc5931a6514c64af800e8a47119c1e740ed81da24e428583ce8153142c2684099815228ac692816e802f026400b40a982de02a4290cc4114690aee23a86d681530c8417b816f036e01a418e86c5008a0b842908ec080d301a436282e10576044438f80a88a4301143628f0d0a8202a45248b9502dd14763ee88d885ab04a416a8562862b3a5c71c83148637031c25a419183220c6a24acaa70929018603280610991146e3558b708a2b1214220450b88ee12440334503837a12ba279c143094612d2274c54309421922273c3990a921cd226bc1b11852063a206c5ad1aa618a206fc0df0ac50e5e3b780db058601b42ba430f8bc20412186c76f0bc21f643da42d58d1a23720a4c149002a02fa143c14306e5071e3f681c684db129c238800e8357154c16a8c28834b06ac0d2830c844f04b40efc129061904e6236844b14f503ae05b802281bf2e9461440818dc20c1400487270db2037c6ce82270ae60f7474b8bef04da1a2c2c88081063a1f5c517877f0dc6058206fc6e102721c9c00480eb03be31741eb808f072e037a0efc727027200243a0877701bf04d41098b93081a037a075c6e10e4e1b6409c800912ea03ac627860f1496003c7308ed50a3a134c773859703be1a2c3448287061e0bec05f8a670dc6280c536892302c10c1618284d689cb3aa452540eb8e4e1f5c60280eb184113762a989b489b306dc20282f689af002451a44d58aa62cf218fc61302de0c7c0e443fb8d6e250215cc22512810a9e1fd800e841f14d415c849c838307042488644800319e4153820f000200ba268c4a1099711d41e742858be20a12100c693040104de3b78136811f017404741b3867606ca264c5a90bad00562d48014829316a40a444b98b521362254c5c1095112d62de84a8895b38b425440c7818e12a209dc13b095104f609e84a88287050c25444a78c2a12a2251c6050951128630084a8893f17fc25444918b9212a223bc5c5095111d626a84a888e318442544467899212a2231c4d7095101f626884a8803f007c03e42858ab20a12100c005040111662a9877a83a7392c0e941cf8702073a22bc6b70c4104262ab810888a32e5c593434189ce0d02215c33b15810c4e18984b4819f23f406742238676088a204c01f1209062e215818a81531afc05440238046219a010c021109d0f261e48408824f186c09342598d6e0962223c6bf08ed10fe19b8dc882d315840b4443d8e3e128a215c7e310290ea61a483a881f3163c07c440f8d8a3ca21fdc58b081d0146138805087f31b9c0b043f5906605ba141c00905050f8640d814c879f16ec25443698b7e12a210accf906420c74514832f13e60f841e78d25145601140e586bf16920da4732821487c333e4190821f03950f3e0e58321065e27cc0728cf9063a2d221d1c5c309510c6610b8318871b0f5418a4369843e17cc12b8e6719a10d0e1998351043603a41a1831686cf1d4c5714363972a1e041abc7a906522802025c04b13b90c860258ab085ef012c49042e580961a52161c04b127d0b060258962847b012c11e42b58096179a158c04b0a350136025804c852b012c22b428d8096187a145c04b09590a0e02584f284f7012c29b427980960d5a12fc04b0529094602584588497012c56e424980961732118c04b1af5084e02589a48413012c4204203809623ca0f4c04b126107860258d5e83a3012c2cf41cd80961fea0e4c04b143d06c60258a98831f012c53741718096168a0b7c04b149905860258aa482bf012c3fe414d80962aa209ac04b100104ce0258a7c81b7012c54540ad8096169204fc04b0b4d026e0258a04812b012c54f409380961b3a035c04b0d95017e02586cc803b012c556400d8096017c54c8aa90012161c1f687fd001a176c2f084a9003a1c043d1861f0286170c2de84d10daa0db42318a36803b012c00483ed0ffa2a64554805f001a161c2f084a90bda17ac2ed8981003a252c4a28951194e223c44d881d00d6297c30f83af06fe221404a812516a2170c2de809309a20db40e88067029a026c3d782990e1e0a7c151800f153e0fec1b2831d0bce03c45d9409b90aa2094099809f0ac902560258a5f06ce0da43b782f105de0a8c2b1844b0099024e025858714be0ebc55483ed16a2170c59b85bd09a20db403380c1026a0b443a980ef001e29340ec83e3058101ae04a809b0d2e024c03582b0813701743fa82711dda) (ReplayFast.packedGroup 6 0x71425883508bd706f43fb854b0c16162c325421d843a38da13bc54b04ed153624f84d1079e239c231858901e236c407744278fee13a44a9842689c300340c742d38782398c16943f780d20e8c23a854c86eb3bb44224085810a1c6427041458e2a1fdc17086b915961da40a287c484a306042d641a397aa276c35a872f04a101c603881a307ee18aa09fc7c5127901865b983750d121d245d589e7078a04fa00bc01700c114de00b853689cb005c27244c9802e1322006c017001902c600b80b08b8f005c2e34389802e0e222f3c0171495012e00b804a8bcb005c74945df802e212a2eec01710990a3600b828c83df005c0f74251802e09422ecc0170fe5084e00b821286db005c1b641e1802e07822ebc01714c10f8600b83e0839b005c0e6415f802e057a2e9c017149d173600b8a70826b005c09a45c9802e281a2e2c0171541170e00b8a9a8b83005c53f45bf802e17622dec0170dfd16ee00b8a208b731bbc49945b780d20dcc36083c504da11d41d1433d867a2a02290c7f70f461d843b185430a4116ce00b86bf051e0f6c27241db95b22cb41db81db0f7116c60978ab485af0b5c31a45ab88c61b7a12dc6e104b5167e58d8b2d0ab217c474a8b5b12aa101c4f644118d721b8438a84108b2b1fdc7598350828b150c0e181448ab71c542a586b70d85148616c800e8a1b152c35b8760829b005c0a689e306aa04cc65280da884b1ebc0db8b6f1bd10e460db873c80f7005c2c381b1029a0b0c03d80da85a70b4c5b941cb8dc21c540e5438f8012161a19ec7a300250c6e37a850a854b1c3c1524069827a1f140344189893e162c2a586430c8a12d43fb81888307162c2a586430c9a060c1a842e38026158c3d14215802e286a0e3c3cf08c60c6a0c8c49f01b905161c78424811b1fdc38a86b70a96336c27a872505b2019c28581c30c7a13a42b9408b85c21ae45ef40178eee005c29040318e5638c200bc215002e1fbc5698031028a0234045868b05c620e2018c031147505163bf808c8063085418e803080a30f1400781bd0845005e3bb8885002e1ddc10a855b01160024378833d07220f04452850d038e339402881631c3e05143d18e5903210cf6045863683ff036c2ac85648117167c2ad8215067a0b843f6808b0f460f2c576842681171654378821505c21fb43b3808b03fe387a2d4c09b007222121d2c5f10749169e763877c8b2b085437882e10fda0cf41e485630f46003c2a18d768ac706f41e58426884b0f14212455b8eee1482081c1030b351486290888482470d2c0df80c30245135e26b86bf0902129c2db40559b06189c314899900aa202a292c953062914863bb852087fb0ff428ac9530ba10ff6227874b07fa16e2286c215078239020a1c26d028514062a9824687eb1df462087810a4a0fd226bc5951b460a3c46882d10927118c1d141438996050a245cc1714a9111e52c89f6881b204433143f391a2122a1bec6bf0c050b3606b800a82f3112c01187cf059a0df40bc855a845b1a3c535422180fe111c3be41518aa617840a883af044208b43be81ab12ae138c24988b30b5a10b428084c315ae14e20a8c5e10aa60fcc4ac895712ba329c459890702ee15942b185ad1bde2acc313842d0d7605421f9c5e10aa624dc5a284070f6a135c1f989ed0a1a103226bc5e1168a19a449b8855035a240431483f30f0106b62a98b2f0b4d06ae2a98c1d1689037e0d88553031e06b40d584d701be103405a89010886097c26088b30a2a1adc2408def115e04943f245a7916615940a88dee8b4b112c3ee88310bde37ba2d1c68f150d167e0468777002f005c3c04597864629422c0c3230d4e2902284c5f50a1216b21bcc49f0b01038e1bc80e30e560d422c8c49f0b05038e1bc8ae501c50de6240884706f115d644782b502de219470786530ca203622b3c0db0aa2159a087c7af0ee61a84087845318d508560468777042a1e021bcc35101b90ade240858b01ba165435f860b06a218742c286871ce203bc15b8e5706f1156e46a855a89570f4c1258729090e12aa2b9c4a3001d050e00781430969156e08780430ab61d0a2b7ca0b16f2065c12145679b5e026a1d5c3ab1b6514c63538a76888f0b94223801c87fb3b9c1fe45179d2a1ed42f08a8489b3189c25cc5dd0bc22a32246cb4512f62a12157c1f1055d085e539832d144503d610b80f4855f085c086831704a6065c15783e6860312e4180424185861234191824089730c8c079431f863e13ac0c74187830e2faa20cc22501e90d863b783610b5d0e7e0b788f1056a36521b3c4810b161c8435b854b10da1a1c4d484bd06ce011a0aec5430fea2c44138815d071e147c7018648868b00643fa8b1100c612e2190c4770a160e6416f86f50c8210a2182c07d0db905ae1c5816a85ef02340a642e988c61b5a106c3bd0e1e083431142bb9c96205c5fc425b978a13f46ac8c8882d7072c7178729078a05aa00bc0171109009e2c78026849b086444941cb9c5e017436b847508c601f41e2800f118e04fa0dbc70b0f81053e257867e825f1ca415d40978bb60f3a00bc52103960c840db82f7002e0dec170825b0d7204bc2988097192504be38f8d2f0ec9044636b8eed00fa019a04cc93d0dad02460c087af123e04bc2d5881110c9009e1a8802680d3050c3d1808e802f148417b8099060a))))) (q (q (q (ReplayFast.packedGroup 6 0xc741b682830d7202cc07382cb029d02ce10a80390f020c7407980b30b86175c0f781ab016103ce10a821904a902ce10a82e100721ae412d821701663aa400740b38166121443685890e02176c62940b3842a00e405f80b3024a064c2568c930f2e0dec4a58945194e226c2458ccd01e5085e35c8bb6841f1e041b4831d00321e9c10785cb042e019215cc4a10c59085e10a831d0d6e166415c420f841e1e041b4831d00321e9c196888b042e35041a8420f842a0da400c8781063a0ea42e581659ac6083c3728cc301d22d2c0b243a9842a0fec5058b790a6a1b944e54267842a149438f84870c0e30241e5826701de131c4a4436980322d3c30f806486af35cc00c406594261df200cc065003225f2191c5cd0646174a1a3c59714e5006600c87068383176c0e040019232000200cc0650f020d1c10a80190446169a1a9ca1714e50cf6500832f14d500660328781067a0064196c5cd065a16ea00cc78100ca0cf410b801911161df41a8832d0d3a29aa1a8ca1107de286200cc2150f02172c215820f093a00643728cc31ced0cf618a806506a20cf43be435180ca1e043be8ec7083a0d1e61a832f06a50cf6289868f152a2a1c1f78a6a86431e8c3e28766862b2e542e2406580ca171a15ec21507322524264895301861d2c22782fa8283085416c82df0172142c18a814103d1019603287068517085407a84910fee0b6416f80b90a16019c1458621082a003c23383690c3602bc55e40f5842a26fc3fb81c5101202e432484770a160e6416f8aea817312842b940658f02019431a8b9506ad025e10a839901722f646d582bd10c1019617080f500ca1fdc3c0831d0c26158c04b832115462a342ac8bd706790c8617086130efa1a2c7638cdb0e022e5454385f118a5025e032874d0f020c7417086130b4e1fdc00981850e02180410a80130e0206141a887f7064213bc04b89e912a612841a3409786f61e644a28b2d012e1ed2190c215092202e419084a112a50d4610a82e1038a19942138477073103d607a8706810f085419f80470b1617ac6a7801106a2005c27b83990992021c3a24351842a162c2f58d4f067e011c00887f70c862f1c1a88953088a252422a893a81eb01943c0831d01ea0db42a285a705c21fdc2a580130bd60614308870118a624242ed83a702d2190a1b6c2150b1e0714202866506da066c1f583990a922b0c66a436d842a139c33243478922148c190c215075202bc25a4163842a1fdc19084d081eb019430a877c80cb0854032863106c50196383874d0a76019431a83ed0f021cfc25c8451020a26cc1a98ca711da002c07f8e3c80cb1c1c29d86350f020c740b1807d00ca1bcc07a85a082c714ec31a8781063a058c2318475042a0f2407a8ad5087d058e10a80f502c612a41e78819133e10fa0b1c3c906da16fc0b1827307460d1c36f4635842a00e42d3453b8a7618d41b14637948e0ca44ff4635842a14ec318c3030b4d189e1d18627079d18be238862d88ea0e8c265862782c61fc229dc53b0e0d15be2d5893a8a771e042d383c90b060b8418e86c5019a1cfc2b786e1175e14ea2c1c2151c7210fa2b7c5410e321d9229dc2150dc21f143cb839b129e241c3a68b450bc20e9c314819f0eb1033606683c904da1624078800f0a821c643014535842a0ce410f8b7912ce2eac02082af01dd129e24084a70a7513a64a38de483f30e9c3dc8a8d03f237421e5c215066e0c5c5a0858907962012249c6a714c50c5610a87f706962bac0e282d905be13a4211800f032e128c08c81e9018636a2133cb07135d06762b7821482cb085424e8535044a1f9c05f8dc081db1c5435c80ec822f1ae438a867f10da257c64389e704da0b442568583033a02cc25a81170c7e059204cc715013104fe10a839906960bec05f80c304cd04be10a8337033204bc28a40b18e2a1ae44af8c87178a21b413689e705a212b405983a3016204fa027c04f0429066610a8337025e254c21f8e831d2e0c5440c8225001e00dc0cc8492823708542a586b70b320d3c022801b1906096423d8627017e046a315cc8905ba1c5436c892d1651189e2578989001d05b635b8b29044a14445e2847b006e0fec25184ad0ab612d4059816d0f890ae628882b90376039408e80bf0c4711ec5e243fb842a087c19c83fa8c431fdc0de84a30515140e10a80130a062f621b3c0dd06ce0d4230fc2150d6e0cdc15c8bc5087a144423d8037087d187650489ff13ea2ec44fd427f84fe08521d6c3ad1dc5048610a81c50696163c090461b810612843188368892308543fb833700c6070c248894909d2254a30cc321042905663cd81591c7914760f386390a3a1412305c215093e1fdc0e2834b0b1e0c843234605842a182c19b860486370ccc30c831b031118662c589a306f216443d1847d08f237d40774617932e038230ac01d10723b1c1e485eb054d184e10a89bf0fee0cdc2b186118dc21e8c3b3460b842a162c4d18d4f06f11816190854c8c0711d429445138d1e2a8a14fc513053e17f226bc4cf09ad068e09a81a2871330041c441f78c9e385c4e2406180c209bc0fb46018ee205a22ffc6a1036d05ee0bd8abe8be7254c6b24333893e0cca2f7cc010fbe13cc2f6c2690a1513ce27984d1001d033623c847d12a603321b7c36f1d2a2b3c52b438d81e20e32258c7f71796) (ReplayFast.packedGroup 6 0x23744a288ff0c5205dc71e879b08121e5a0e5c0190482072c3cb894b128a23b459681f90031090613582410f0109ae032826b036a0d8a135c06500321df441c801d010a0744169836284831df4032868f067904f6120837306e204f46f541f19802179a083c1a71c6a100a055c10703e202aa0d5c1a302d613cc144850b03560f12042c7f7034607440ce8084849b079c2af886282bb05741a241b5803207440328217145901860da824c80bb0744047805d00c1099e10b826683f3053c0fc42158b721eba0fcc01900ca074403483f716e60bec2ed81f8810b0874170805103861f1404241a3878609bc181419b8012068a0b2c5f7077e1ee203fc3d704e61cb41c4406580fe0594032826a80ff01fc032819a80ff08540b2806505ce01fa196ceb7017d0856357806580120192091c123042905ae0b58214855f0abc10a4329883608520f2c1e504290c9e7418214864726fc10a4315901e0852182c96b04290c0e71f82148603105c10a42ff95d608520f9c1f304290bee568821485f3252410a42ad887e0852111c22304290aae5a38214817f02fc10a42a9893a085201cc039042906ce0d98214807700ec10a42738d460852136cf110429096e35e821484b3274c10a425599060852123c39904290916505821484831d3c10a422d872a0852110cb930429087659d821484332d0410a4217866e0852107c39b0429030e061821483eb0bec10a41f1872608520e8c38b042906e60fa8214836b07c410a419d869208520cac339042905c619d821482bf0d3c10a41518696085208dc2f90429041e2858106815701a40558107820e0852088c6e10ab5041e034819c815717b41bb4065815601940b280ab020e13ac3c04107842a006438386b70a220f5435140ab8222041c0b2877d0156046a083c1070efa0854060822302ca05c2083c151020e05940ca4151820e057c2d34107820e05940da84f102ca03ec3be8171099e06e439b871502a106e64bb8a69150a291c05085f112ae2e720a8c5e10f0213740a888eb12ae299417f8a3e836b041c0b2848f01f60bf40af841d08a21df405085a311d6255c2898553091a145c2f8895517ce0aa434780c8820f041c088c16502220c8c3c0411182be0c52083c0190222085408380690a16067625484f300fa25920cbc49f079d057e10a834f11f504460b2811102be06563be811b82361e020afc1110efa02ae10a834f0d1602ac763411182ca065427881950d8a05940af811082e322541164111842a0064034819d003201a40b883770d820dcc5b183e90746065c36a84630da607bc088419d84e219f43a786f3060906560b286c507f6103c3be81950d1e27920cac15f003201a40b88373074e0f5400787a30a8211d43b083a30dc2176c2da4171842a00641bd874f0a8e006403486f300fa1d841d187010bb631520a4c21506960e2c34f8b47078e38fc22782ab05f6107c06181b9029105960b2819b042a05c40b2c16500ca08540b2830308ae1c1a0b2c215007206d410a801907160d2c33280390efa14c47638165031708542a9801907160a0c04c82470dc225143cb4165842a006401c877d1d8e1a2c10a838b00d20fdc3d68ad0829f08541c585b6815b10f419385d080331e0400c8165029e067200cc781015a062c00c800903a1062e10a80ad032a059610a8019029e0882056c78102ca02b400c8c41001214f20b2c215007201fc0a7c009003102b610a80ad00322bd40c586ae815b085400c8af50072233405640b382ca085200cc019033608543c0814f0166076418e8019041e087c5058b79009e1b944e581970a6a16342448b02841f0d4c2ee832f0bbd02ce3c0814f016600640cecc4107f102ce0a780190166259c173814f033907466208a0306622872054c0a903571ca423a8938829f00640a7819b85ca1df20b8c03900fd053e00c807f042a053c00c830307e9053e00c80b3009e01fa059c0190d5d02b6356877c80331e04056820f003202cc27581d901820c0208dc5810925030610a86bd0f8a046a059c781041e02b41a38019060208543c084eb0d720c8c0ec831d099e0114120821d19063c441f2827312ae251c4ce8796815b0854107878103560854059820f00321e0418e86b905c203043fb81150a8a053c0b8804103ca1da43b584af012e13ec0de80ad19a905c610a84110a060614009837b073213ec38084af0f3205c43104115842a1fdc17086b90072101433283990a92340c48884af033607a2060c0190166083c06081b5022a07443cb86e1013107463c08545129625144768b2d088e349430e83291481045610780b3003203043c0831d03a2085417086b901321f1406181bf10fe04747548114836b34942e04171975a0dba060c215003202cc1078781063a0c0c0b887150d7206d4311821505c21ae427e839901e6266c59484a5048a1d9417d80c10f8906d610a82e10d7213f41cc8cc1043a3c4412c892d001e019c0da8b3b042e11ec36c845b0eae12fa10bc4bd0eae27e20f7c9ef042902ce10a8781041e02cc0d5c9b1032b0c0c03240b3842a006435c82e1016606543fb83670082079447441958f02083c059814f00320c7407982e10d720d5c020825b043a027c5db800f032a0ab41684195813e0ac42c2826d090a279c3418195122d053e2e983290b9102ce00c820f0f02)) (q (ReplayFast.packedGroup 6 0x37345b984210846113c0578328802300b4034800b010a004400c804b00ca017c12f81330aa602540e486930c4a193c39b807102de021c04d806d013219646dc86ed05da01dc471408783a216540d187f702a21cd42a1805080e3085c116838d0f8a1482008c1d10962011c2c585eb0a9607443fb81a30b2a060c007864b002e11f40e1806709ee0042036c01900d9002e00c804b00ca01a401680950c9e161c478855300e20724349808701b617c440f81330016025c15a82c1073e08c4485870d0e1e23dc11b850f044e37ba005c0190b0e036c2f880950d26154c327809b02720294646846f017a002c42d83a51232195406740bd8772262c10240a58032012c032809501b6161c2f881390aa6193c386870f001608c443183a5114223dc48580d308a637bc11b81de801700642f882f105de033c026800b025a23ac4598dee812f152c3fb87f9179612dc10b87f7012e1f140b485610186254c0fa851f12e5025e10b84ed0579021e00c8071039200b42a988f100d202543278587010e05bc15a83b7040e22d43c4888d063a0c9437c809b01960e740248120810f00640258065012a072434985530c4a193c39b8217010e0cfc099825f0136026432c8db917ae0bc447186ed00ef231428e4071803200b403487f7012a161c0ce82e100e2036c2f8881f00ee0b8c09940718032154c3fb858700e20ad403b85db0132004c0c2864309f6025a04cc019159204ca03bc019009601942a9864f056a219447b88f1073e37bc380870d0e1e04a409680130f5e04cc2dc8691190101c600c82e1033a1fdc309856307920a9c036cbd7026501a60258065003200b41f68587036201a41ac81d10a0223744a287971c961bbc0ac40698032012c032802d0362161c2f083ed012a193c39b88f10aa60a542f48075026601a40e4807101f601dc06d81fb050a2e646cd80a3077601b2038c01900ca012c2a988f103621784327809b00e20c3c62a886506be0c3203bc4130be501a600c80650096161c1f681b100ea04cc2a985e10c9e1cdc01c830f014a026c653886500d2260c71e8db905e20bbc22580eb0fba0f2437788cf0b06199c27f84c280eb012c0328c17194e0c3a038c01900ca012c47885e10e1a1c3c03a86ef0dda01c403b87b912ae25744a389070a5a1e6a03bc065009620340e781a918a101d602580650e1e1c3434985e10c9e1e5c700894b128a255c48788b107761ee45898361049a1dd2038c04b00ca1bbc376807512ae25744a389071bca01c410a40758096019437686ef07761ee44cc81d3101a253c0d48dba80d3006402580650b0e06c42f0864f01b615641878b9911da219468380a317da0bbc23687cf10062354130853916fe2ddc26c402d80d202ac00c80690fee0254327858711e201d40b782b5076e00b40e48693040e01dc06d8551116a1e2448a831d064a19e430c809b08d20e8409940778032025400c8693076e1fdc327860b0136263c448891918721c0403b813304be10ba03bc7f70a96060c6f6850a805b00640ce8075056a05bc03487f70c4a025432785870e6e186403b80db046215444ac82c1116a22fc4758915005a026c31080d50f4602740098469026500b600c8551045e03ec01c81330d2211a423282a5198a00b203bc7f7033a18641b6849f032e058c25a846307e501d6034821701ea0c8c24887f70c321f14302862106420b84145406980ca00640258587012a06c403a806903f6053c06d4069803201a40a782fb1752036a03ac019009601940d880950c9e161c39b88f1013205bc15a8075091e01dc0e48693040e03dc4ac895703f630c44328947187219e42aa81770e1a3c4a03ac019009601941db864f0266097c348807513420aec56484b3041a1bbc2ab83830d421acc3d788431a1a25644ae8ca7120e15ac47080bc80ef006402580650362193c24780390136051403b895912ae2574653888f10ca251c4838de50f2e392c6ee817700b2197c40988db0ad6082c08182f480ef0edc1dd80770f6e1c3c33987550ee6236c0bb894b129e329c44789070b361be407f81010ad6114c17a41778096392c066414580960194327820d194603dc4ac895712ba30c44328947120e0334470881305021dca07bc04b00ca193c651820d076e0eec03b87b90ee61d5445e80cd129630c4432879d08662e22066c04b00ca37946ee869a8133012c032801911e206c41f680950c9e161c17e80990392261406680db058615440fd810510ca2e641dd8407194e23b417882ef08920a441cb40cd8132085c066858312a61c6c1938445056615ba04cc01911e2025404c813301ee036c161881e81ef0f242c180cd8e3218ba04cc01900ca012c0d883ed012a193c2c380390136033406d82c30aa207ec08288650f7237841ad8c5080cb0064593404b85ee006604c80190b9a01945c885c88033006412080990efa01941f08e890095026604c806501ee172c3c040f781321df4032824105ca284c6b981b513621e0204cc0990efa09ec1208065009e0fd204cc0090132019412084cd052d03ce1758210813305dc04c82410efa00640a2818b0a610266032819d003209040208cc101e63a240e8814f00d202641fb82fb06ee1f1422e86d301ee25e422081ee82ef00641208e8903a2140c0e585530482019400c835905061e0431b85010bc2) (ReplayFast.packedGroup 6 0x1a140ee8e2280430064025855102de23c415a8bb10cb6255a00dc0190096000400d813304be0084020808b03921aac0cc86e10f2e252c4878ca70111008610b8001169e04bc3e283fd0186083c0fa401b8c3e0002008cd7300030024000400b80320b0c0d88c290135001602587f702a2071409080cb01ce1be4399888d05b2251c61784288003006402580650b0e0254327800b031e00041ac801101b600b42ac85f100360724349883d0766328c011800512b2255c476894711661e5c6228def0b5a16e402c87af11a605f4261846d0af1001602580650032036c2f88559012a2e7447c897b0cd21dd41a688b71296251411888b11bde00142d6401b8096019400c800b031e004406d8587005a17c40068095103e04cc2a5800106b2193c362801b15123a54629837b070a0e1c4ac89570dc21bb438188ed046222cc4c688591bde04940538373026205cc2b3822307d1006e00c804b0016004406d8587005a17c42ac800106b2063c04a864f0e021c34387801b0136296c14281390e221d54684885911a619c40d68ca312ae130c4bd86670dde008200dc0190022036c2c3802d0be2025440f81330016063c006800104ee096c3e2837480230064025806500020d64005818f012a193c2c3856d0036026c016801103921a4c41e83b30656154c651802300560ec410380170d421a6c3d789bd01a219da015c0650096193c34985530046328c19583b3107a00ac00b86a10d361acc3d78853119626f42fb895912ae21944598def026e00160538837000a130a015c065009620f432783b5069a1ebc3ba894b12a21a8445d8ca7186221941c381a70176056c64a80a7040220da011cdf30e1a25644ab8c311166142433a402180ca012c1da8553069a1ebc4a589450b72329c45880bb0ad20d042d64011803200b4008801b0002002c04a801900960194117809b031e193c2c38553004200ac0b781d90406008c2fb85f5002e00ec38789090f6e1bbc376895910761aca01dc04b00ca005c2a987750f5e16e401d8796802f012c1c380168047012c2a98b9d0f1e25644ab86ef194e21944a3896905d631140118db88057162c0ca89a3185a0a9a010c0190096154c327813304be01b404c86911b72196437786ed194e075c4a58c450041006e00c804b0016063c04a85870022006c0e48693107a0ecc016802b02de306c380870d009601942a9864f194600cc2fb87750f5e1a84622803b9076252a019c04b173a13744ab402d802202ac000401b80320044000800b031e02542c3822f068605bc055802d0bee17d400d80190096193c099825f0d2208343ba87af10d637f4032804b0dde16e462283871296135448782eb03da2c5200dc15f0b1e152c362801b008a096c25f803b08f21f145f1832d023d00b6032804b00320d0c0b780fb173a02844ab40018032012c005818f0b0e23c401680db153a006401680010392002c019402d8032012c032802d0136161c04a800b031e00040e4883d0d2623c41d7837f0c9e328c02f879b051a1ac44a8870d0bee2074070405f8032012c04a800b031e23c40088001039200b42b6809b0656161c1d98625075e0dfc14680630d6101460258e8d0fd500b600c804b00020724008862511e2002c0c7858701f600b401580db153a00ce02580650032036c2a880950d26193c2c38ca3031e0ecc478828d0d6221dc38685fb129625344a2875504622abc46982f100660134262844b087100b60258019031e02540e483b3075e0dfc0b7831f0492306c446888f0e1a22744558175199900ae0b880f880030064478800b031e025432785870002026c028816f0056031406d402b8032012c005800100a207640b7818f11e2025404d802b002218942c383af06fe15b4016805f02661a44106828d00c7264c38681a10bf9017e00c854b03121b1403440518032012c04a800b000200ac008818f11e2017c06d80510bb6018c12f829d10ed018e00c854b0d8a018c034c50b051a1bd416e8c1480c7065426883cf096a118c40c8063001e086c18b4063832a064c18c84ac80a3012c00c805080bf00640ca8001012a002c01580110c4a161c2b6831b00820abc02f80630a160a3437a81b905ba1c04386870f04a60ba42fe821b110205cc1f340638636127c0cb854d096a118c09d87c480bf0064025800b031e23c4028c6b10b0d00ae02580190b0e063c478837f0c9e13542a9879b05e20bbc14686b112961c3438785f7194e350c02640018032012c03280110b0e002c0c788f1075e0dfc04a864f0056036c2a88001056a0b0414a8231128a17ec2fc889f12b21fac6228365028e16e415187ae80030064025855101f608bc32782fd044604cc348846919462e6402885fb00020bbc4f0805f09d22452000c64f10b6000404e405f80ca1a44327827d12de2782028c7bf1a9900ae00c804b00221894005818f11e20dfc04a864f0b0e15b41a1858f02de0ad426a849f005604cc348820d005a0a3443b870d128a17f444d8181199900b600c804b031e1ac4478402b8a961b1400d8045097e10ec5f1802b079d005e0d3899280230064270800b8032161c04a802d00d2002c04280110032036c2f8881f02661fdc02f816f002e026c1428ed2802f068c2a581d10fee05443fc8bcb00a2005c293851f02ba1fc4031830080bf074410b83c1062a))) (q (q (ReplayFast.packedGroup 6 0x2400c804b00220b0c0d8800d01b600141f6816f002e154c39b8587136e01d41428e01030e0ef4769890112ae015200dc7f700021ae40ce82e10cca087402081bd03ca12bc3b44011809600640028017002200aa002c01900ca012c00087150dc20fb400d87f70a1a097c0048587001a05bc00b8553000a036c2f88db9194e052a002c01900ca012c00087150dc20fb400d87f70a1a04cc20881c90d56097c00680090b0e1bb40b780170aa6017447882b5000a026c192803f1b72228432d8ca70cba21cc44689571296052c11f8e29159e22640664005803200041f6801b08221c54370805d11e21fdc28680490012161c006816f0242001407381fd0e9237d401e401b8032012c032800d0012161c37686ef02de005c2a980010cda1cdc0d885e100ea052c0998ca71ae6036c010859f06b225140ac400d8096006400b800d003600ae12f8c9f1b71006e006801b002e00ac025801901b600041fd86b7031e1e5c4a58945129e329c4768b2d120e304c22180310a9607541898a250b0d00c6000800b004605c4056402b8032006c00083fb0d6e005c6c589cf0902026c45780df0bb60ac43de80ee801b006400d818f002e0004336873701021334006858703920444099825f006a00c401540358032012c03286ab001a189437680170e6e026c195803f1b72116447185b9118a3a02018c01902e20aa425580b28037012c00d87971296329c00c80170002187c016c25f1b71006e00c80010c3e097c0408587002e19b439b801b0057036c609859f11b9006e00c804b00ca000430f825f026613340e480810b0e1c5437686ef0dc2085c1f680170aa619b439b82670a4a01740d884ff11e2305c2f088dd11c62cbc65382d5104e2cb445888c5120216e440688cb123a1eec2d6862910be01bc26181af0862146a00bc0190d3e006c0c7802b005a026c00b8031040600d412f80190266036c312869f0b0e02ac02c803b039100d600c801701b600b404d803102de006c0ec869f031e161c015803500be02ac478405f809613e445640358056152c00086b700361b8408880ab0c5500c600c802d0136006c0c7802b000205b412f8019006204ca00bc019000200b4015869f0036063c0c8825f006a080c0ec805f0032012c0e4816f00020644099856d0136189405588f106fe005c031405f803600d402f802a80c70064025869f0b0e08ac1278d671c4a060414f405f8d3e000405583e3022d00d600c802b0002064412f8133005a026c00d818f0063006402580650c4a1a7c2c38001099a02ac0e488f106561aac1bf83af002e1fac0288879129625144a8876d03d6329c596881d089a2d8430b401780960194355832b0e6e1bb43cd8017129616e44618e80805b0064025802b0d3e006c0c78587000219b439b802d01b61544018803502de080c38a80ab00b223c40e4831f00be097436c86e10456359c71281810bf20a8c4f6405f809600640c788f106fe0ad40b7835d06ca0b1444f889d0aea255c5b040598032012c0b7869f01b6161c000866d0e6e02ac47882b506fe0164370822b0fd6359c7128181128a17e44f6889b05460d9202cc0010e2a1ae407682d7017100d601680310056006c00081710d3e1c5426680ab057201242e8824301ca06ec0d98adf062e1f1411282e9017d00c6015801b0002030408880190096000406085990a96063c34f85870156156c47887c50382359a016c02b00360004199858f06f21644243848501ce0b2c3a980270cf60004257869f015637d447783e3057d00ae00c801b09c1008e00c81b10b0e036c161807b07e22dfa00dc0190d3e161c00d80230c4a00ac06d802d013600c4099825f008200d40e480ab00770064032804b02de0c9401f81090d56154439b88f1056a0edc4568ec9111a2244416890d165e231446a82650a0900d63fb80010d72067417081e504da1da42858621095d00c6011808d000100b601580230fee00040a88115005a01240a082ff041e091c2a4847703d2128c190402d82a2152c5e583a1158602e2015c019004600041b3801b04be006401581c90002182c1b38133093e189438a81ab0c4e11d4231807d048e00b425a850b05be1bd401881f31ad2003c31d82d10b2100b600c869f0b0e05bc47883b7056a026c01f83250ada0494468858908be146c46088bf119222745968ad910a20dac0bd891f0542166a015c00106ce182c020849f0fee1ae40ce82e103ca09b43b587690a1612bc0de86fc8047006402580650d3e0fb42c381b10046097c01580db0586304c6538104805700640258065004600b404f809b02661a7c00d816f0b0e00ac0e48325029e23c415a83b703b6364448588dd128a196c6c381770aaa155c0f387ce805b006402581b10046097c34f801b02de0fb42c380fb005a036c2a88035182500b60a88023000200ac0248715005a1a245d5803b00b2048c0df857d0231016600087150f8a1fc436c807d089e04fa01dc0010e2a030c08d80bf0fe2078c03e813e805b000438a815100361e9436f86d900fa1f1437a824701863ba40fa402b804602c400040238032012c03281b10d3e006c0b783ed0b0e008c04d801101b60b0c76988ed0209008e00c80650096000435b81b10d3e05bc1f6858701f6054401c849901b60b0c2a88105006a23b46068571016a117c01081d103ea) (ReplayFast.packedGroup 6 0x6400280650096161c008822f002e00ac012816f0aa61e5c4a5894d128a243c653892b165a22c43ff8165005a04cc13d825f1b02002c21285690ca621a445b840d03da015c001402d809600640038587002e00443cb8945165a00ac012816f005a063c75f8e2103620adc06d402d8096001c00c80110f2e252c4768945004a05bc0e880390a02026c0d8837d01b617c47694025800e012c00c8011048a087c01283a70e9226dc06d402b80320014032804b002e161c00888f10aa61e5c4a58945165a226c015816f056a0edc01385190ffe2b3c4c38aaf02ca2d840db809110fa33341b5838104c500ae002804b0032001c0278029994204ca013c005009616745d14025800e00641258244803b0064002801b0095005e002804b0032005c00dc7870265005e02580070032161c008804f002e080c4848007000a0064004804f0b0e005c101801b031e135c06d816f045e1c2c384801d111e23b401285670136076403980d50baa03cc1854025800e00640278061031e135c0b786bf0b0e01140af8025128a253c5968907173a008c2ed8599038e11dc285813d04ae2e846774025809600443cb401d80960194002894b12b231143d086e9198a17fa00dc005009600640038001002e063c02784d701b605bc35f801111e20ad44e2837f1c4a359c4a589450e020b0c447889b0baa0d9404d825d008a057c12d86df0b561eac36c825500fa02fc18285bc802f001c00c804b009e135c06d816f002200e404d80d5002e06ac0d880250f2d005e00c80070012013c0b784d701b600e404d80d5091e08bc47882b50aa2005c567895912ae329c4768865128e3a2c2bb84351172351c0664017800a006406d85510136035438587090026223c47688650df2159c49487948027001402580651296256466286ea80230014371804a801319b4003c00100ca00640258005001205bc04a81e1003a1b8c327869f09363b743cb82ed05d6112c229894b129a25140038c3112560a6c45888d30e760134261855304a2275a004c0010032007404a864f0012002e00c804b0aba0012004c0010032012c032800503c21a7c04a864f0dc60074004818f00160724167801101b61564009809b06561e5c41e894b129a25444878ca711da30c414d881d020e394c591810e80270004025800500ca00640f0869f0022036c2ac800b0392025432786e3003a00240c7807f11e227141bf805103ee252c4a6894518460bc4177890f125622c411b8cab09c61692008c0010032012c002800b0392004403581e1012a193c371801d0012063c13f858b008e1e5c76e894d088624ac33784be8023000400280650032012c004818f059e078404a89130dc600740d88135174620f44a689511256207434c82c919561c04382853304f231740d283a711e20dfc1ff400b8002012c002801903c21a7c04a864f0dc60074005801301b61564008809b09361e5c76e894b129a112c4878ca711da30c414d8b13181a394c59181d7016e0132008c00100960064002806503c21a7c005801301b615640088625032a08bc24780950c9e1b8c00e82fd0012063c07d807f008a166447887970f960dfc02881f7129a25144a8800f1846112c22982f105de24ac4588495103a13fc2d2889700a60cd40bc40138022065415383df1d0900461ee8258801700040258019000a078434f80950c9e1b8c00e82fd0012063c0d88ba3129625344a788ed186224ac48382c90022036c161800b0e7600a467380a301f600ba008c0010032002409a87e903c10036000801902de036c34f81b10a6e006c00985a88013006404a800d002e002432780110d4a006e002804b0032000406d86e302de1a7c0d8801307a2026c0a482b4802f00140258019012a0034004801101b6005c5708132802f006406d816f0d3e00e404d852f002700140258ba31a02044a008c0650096001400c816f0d3e18242f181b0801b0014000801900960194004869f02ce06c41e6822105fa025400e8a910dc62e8c3278945129e3b744588907088600340e4806b03d6079c00880db151e15645d384df085a315c41880a705e50046002801901d203c4023872d0fa2176c2bf857b186e12ec099400d800a012c0008019003a002434f8167036202543278edd08862e8c4a588ed0442032c1e6821702ae0434006802901b5003607784830b050026000801903c10016000801902c10006004801900960194002818f001a05bc00b85870406000406d8e21092e255c06a80a08003012c00c8005001a080c2c38017000200443cb890912961c046d38ca700590046025801900ca0004002800d0406161c008818f02de005c33687370dc21bbc37687151ae600cc12f85f50bee36e446e8ca7165a2b64458894b0f6e21dc3cd8c4513da23c41bd869b0532023c42986d706e6130416d8137004e0764687401180321384002c019071e012c00c802b001a004406d800502de005c2a985f1002604cc12f8db914f623746538461163622c44a587851afa0b342d7879f0136032c1bd815302a2071400d882115be072416f80b501861aac38e806709b620a2009c01900021adc00b801101b617c401587f7001a05bc2a987150026336c0e482d90062026c769810b11d623c4459815d0b5e08a40928791078a0bea018c7f700021c5435b84f502a22f2c3d682f88057)) (q (ReplayFast.packedGroup 5 0x1ecc239400b80320014025801b000a01940258019000e002c00881b10b0e000c0e4817f0bb617c406e80da80230064002804b00ca161c00180130391002e00c80050096002c00181c90022063c00b8021074e008c18f899506f6009405c86c904d209c428581c6804b001c3958007000238bc13786c10b561b7c063807d00b616f2011c019000e0f4c12580b908fe1ca429f86028043000400c8007000a012c00181c9059e0b942f787010a9e24941bd8286802f00040258007003201940028003039200440c782cf0016161c37182e503621e5c4a5894d128a253c4a8887512562cb4483881d199e32ac01187010e1636840fe801704060c7c11d8400802f001c0008481094e211c2d885d902850046003800100320014025800b0b0e1b8c1f681ab034605ac0d885d90f2e050c4a58945129e036c1618ca711da2cb4483855112aa101c3da85651b0618a43b9873902aa2174472400b803a006400280650096161c00181c90022002c00b89bb01b5005e00280190096001c2c386e30022002c3cb8945165a23c400b816f004e261c0d885db01b9005e0038019000a019402580030392038c0d880138bc205fa008c001000a001c00c804b11e2161c371800305ca07240c781cd075e27141bf82cf129a25444ca892b103a0c7c1958cab07fe026c295819f1b1601ec6b385990fa5002e000801900960194002848f11e2161c371800305ca072400580db0aa20b1c008816f056a0edc00b8625002625644ab895b111e21944a3889d1256194432986e9019a37946ee887b0f9e1a8413180d706d61be4184812b046a0e42009c0010096019400c8005076e000c17286e303920b1c2a88cc50da21dcc375801311aa25344a2890f111e21944958aaf0ca2036437c8309046a08cc3a1866b08a6010a00bc01901b600840d840118096001400c8001000e23c400182e50dc6072416383ed05fa085c00880a912a614541568e970832206405c800f0746118c01b4011800a006402580650012036c2a886e303620b0c3cb8105128a253c65388ed165a2d6c48385651b36255431480fd0191002e002804b000e00643718003039206442408797129625144478b2d001605bc4c389c119c60c942c9809a8017001c0008217025e14942ec84710995000e02580050032000c34f85530052001c00080030022002c2d940118096001400c80030d3e004447885530f2e252c4478029000a001c000801900061c9c0a6816f0d7e2fcc147886f0d02036c04181fd0016063c272813517ca32ec0c6809b063a01142cc8bda8017001c00c80050096000c3938bf301b61a7c3528039036208e404d40038002) (q (ReplayFast.packedGroup 4 0x72400783a700120f5c18f899506f60f6c1ec87270d3e1e9411486d906ee179400a400f8002001c005800d12ea002439381f0801b00040038019000a012c371800b0d3e00243cb8951103a253c483894511622534495894b11da223c653890f0aa60d64393800305ca07240d8800d02de003c0c7813503360c7c1678cab1842036c16181ff188614cc1d38c131b5a36f41838385003d003e00380090016000c0e881a3078e28343198ce50b9d00360038019000206c434f835518ba036c09a8ba7024a0aaa004c01d0002001c0258019000a0024478800b0f621b8c00182e5039200344ba818f138a0dfc4f5894d12a224ac40e8cab00f214ac283816f001e026c19583ad07561c4a007c005003200040038727189e000c0e48975031e0b3c2cc81711372179c307800f074e11fc29484d307fe39ac604819f062202fc08e400d800a00640258065091e23c4005869f0dc6000c0e48ba31296251465388ed1162154c008816f08d6063c00980db058600340ff8dbd086d004e002804b0002001c00c800b0dc61a7c478800303922e8c4a288b1002205bc235818f047a154c39384811b4211cc3d284c10db2199c2f284ef0bb6019c3d58ce9052608242058c6103ea049c13a401180320004003872706aa084c3a0860d151e1f0c09a84c10432) (ReplayFast.packedGroup 1 0x380010006002c004800f0d6a00147358ead08fe024a002c04b000a001c00c8001001600344ba818f0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2469668 : (runProg 6 (evenMask 217) (s2469668,get4 s2469668 0) p2469668).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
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
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h26 h42 h44 h46 h50 h58 h59 h61 h64 h117 h122 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u106 := (R u42 Z2117 42)
  have u114 := (R u50 Z2541 50)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2469668 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3316,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z902,Z4026,Z902,Z902⟩,(R Z1612 u64 64),Z2410⟩,⟨⟨(R u71 Z311 71),Z3524,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1079,Z4112,Z1079,Z1079⟩,Z1780,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z533,Z3759,Z533,Z533⟩,Z1330,(R u7 Z1962 7),Z2806⟩,⟨⟨(R u7 Z701 7),Z3933,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1490,(R (R Z2217 u105 105) u123 123),(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3351,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z935,Z4046,Z935,Z935⟩,Z1635,Z2433⟩,⟨⟨(R u1 Z376 1),Z3596,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1122 7),Z4156,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1830,(R u50 Z2658 50)⟩,⟨⟨Z578,Z3824,Z578,Z578⟩,Z1381,(R u71 Z2000 71),Z2839⟩,⟨⟨Z745,Z3955,Z745,Z745⟩,Z1523,(R Z2271 u106 106),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩⟩,⟨⟨⟨Z162,Z3413,Z162,Z162⟩,⟨Z978,Z4065,Z978,Z978⟩,(R (R Z1687 u105 105) u113 113),Z2476⟩,⟨⟨Z453,Z3653,Z453,Z453⟩,Z1163,Z1852,Z2690⟩,⟨⟨Z619,Z3866,Z619,Z619⟩,Z1408,Z2043,(R Z2884 u64 64)⟩,⟨⟨Z778,(R Z3984 u26 26),Z778,Z778⟩,Z1561,(R (R Z2327 u105 105) u125 125),Z3246⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3472,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1009,Z4088,Z1009,Z1009⟩,Z1748,(R u50 Z2560 50)⟩,⟨⟨Z503,Z3710,Z503,Z503⟩,Z1207,(R u6 Z1915 6),Z2753⟩,⟨⟨(R u70 Z667 70),Z3902,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1440,(R u57 Z2083 57),Z2906⟩,⟨⟨(R u65 Z830 65),Z4007,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1581,Z2385,Z3298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3320,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z911,Z4031,Z911,Z911⟩,Z1618,Z2414⟩,⟨⟨Z315,Z3559,Z315,Z315⟩,⟨(R u70 Z1093 70),Z4128,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1794,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R Z551 u44 44),Z3763,(R Z551 u44 44),(R Z551 u44 44)⟩,(R Z1345 u59 59),(R u7 Z1971 7),Z2814⟩,⟨⟨(R u71 Z714 71),Z3939,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1502 u26 26),(R (R Z2222 u105 105) u123 123),(R u122 Z3090 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3375,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z945,(R Z4050 u26 26),Z945,Z945⟩,Z1639,(R (R (R Z2458 u44 44) u46 46) u64 64)⟩,⟨⟨(R u1 Z386 1),Z3615,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1130 7),Z4165,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1835,(R u50 Z2662 50)⟩,⟨⟨Z590,Z3828,Z590,Z590⟩,Z1385,Z2005,(R u117 Z2844 117)⟩,⟨⟨Z752,Z3968,Z752,Z752⟩,Z1535,Z2276,(R u122 Z3201 122)⟩⟩,⟨⟨⟨Z189,Z3427,Z189,Z189⟩,⟨Z982,Z4071,Z982,Z982⟩,(R u42 Z1698 42),Z2485⟩,⟨⟨(R Z473 u106 106),Z3660,(R Z473 u106 106),(R Z473 u106 106)⟩,Z1172,Z1880,(R Z2694 u114 114)⟩,⟨⟨(R Z628 u69 69),Z3875,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1412,Z2051,Z2888⟩,⟨⟨Z787,Z3989,Z787,Z787⟩,Z1565,Z2359,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3489,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u117 Z1039 117),Z4094,(R u117 Z1039 117),(R u117 Z1039 117)⟩,Z1754,(R (R u50 Z2566 50) u58 58)⟩,⟨⟨Z510,Z3716,Z510,Z510⟩,(R u57 Z1229 57),(R u70 Z1935 70),Z2767⟩,⟨⟨(R u70 Z674 70),(R Z3908 u26 26),(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1452 u61 61),(R (R (R u42 Z2142 42) u46 46) u58 58),Z2910⟩,⟨⟨(R u50 Z852 50),Z4011,(R u50 Z852 50),(R u50 Z852 50)⟩,Z1585,Z2389,Z3302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3327,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z921,Z4035,Z921,Z921⟩,Z1624,Z2419⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3577,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1100 70),Z4136,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1800,(R u50 Z2650 50)⟩,⟨⟨Z557,Z3780,Z557,Z557⟩,Z1365,(R u7 Z1977 7),(R Z2829 u53 53)⟩,⟨⟨(R u71 Z723 71),Z3945,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1511,Z2257,(R u122 Z3094 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3382,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z952,(R Z4055 u26 26),Z952,Z952⟩,(R u1 Z1653 1),Z2462⟩,⟨⟨(R u65 Z405 65),Z3620,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1146 71),Z1841,Z2666⟩,⟨⟨(R Z601 u5 5),Z3833,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1395,Z2022,Z2849⟩,⟨⟨Z761,Z3974,Z761,Z761⟩,Z1541,(R (R Z2300 u46 46) u61 61),Z3211⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3439,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z994,Z4076,Z994,Z994⟩,(R u50 (R u42 Z1707 42) 50),(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨Z480,Z3666,Z480,Z480⟩,Z1186,(R u117 Z1886 117),(R u117 Z2729 117)⟩,⟨⟨(R u6 Z638 6),Z3879,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1418,(R u57 (R u42 Z2067 42) 57),Z2896⟩,⟨⟨Z792,Z3995,Z792,Z792⟩,Z1570,Z2371,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3505,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u117 Z1048 117),Z4100,(R u117 Z1048 117),(R u117 Z1048 117)⟩,Z1768,Z2600⟩,⟨⟨Z519,Z3722,Z519,Z519⟩,(R u57 Z1235 57),(R u70 Z1944 70),(R u117 Z2781 117)⟩,⟨⟨Z682,Z3914,Z682,Z682⟩,(R (R Z1476 u89 89) u125 125),(R (R Z2191 u44 44) u59 59),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z873,Z4015,Z873,Z873⟩,Z1590,Z2394,Z3307⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3335,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z928,Z4040,Z928,Z928⟩,Z1629,Z2424⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3582,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1110,Z4144,Z1110,Z1110⟩,(R Z1824 u44 44),Z2654⟩,⟨⟨Z574,Z3789,Z574,Z574⟩,(R Z1373 u123 123),(R u71 Z1993 71),(R u117 Z2835 117)⟩,⟨⟨(R u71 Z730 71),Z3949,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1518,Z2267,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3388,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z965,(R Z4061 u26 26),Z965,Z965⟩,Z1661,Z2471⟩,⟨⟨(R u42 Z428 42),Z3642,(R u42 Z428 42),(R u42 Z428 42)⟩,(R u71 Z1153 71),Z1848,Z2680⟩,⟨⟨Z612,Z3840,Z612,Z612⟩,Z1403,Z2034,Z2862⟩,⟨⟨Z771,Z3980,Z771,Z771⟩,Z1549,Z2317,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3446,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1002,Z4082,Z1002,Z1002⟩,(R (R Z1743 u106 106) u114 114),(R u50 Z2544 50)⟩,⟨⟨Z493,Z3691,Z493,Z493⟩,Z1198,(R Z1900 u69 69),(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩,⟨⟨(R u6 Z650 6),Z3883,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1428,(R u57 Z2076 57),Z2900⟩,⟨⟨(R u1 Z802 1),Z3999,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1575,(R Z2381 u106 106),Z3294⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3514,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1063 6),Z4107,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1774,(R Z2618 u59 59)⟩,⟨⟨Z526,Z3739,Z526,Z526⟩,(R u122 Z1315 122),(R u70 Z1950 70),(R u117 Z2788 117)⟩,⟨⟨(R u7 Z694 7),Z3927,(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1480 u89 89) u125 125),(R Z2196 u59 59),(R u122 (R (R Z2998 u106 106) u114 114) 122)⟩,⟨⟨(R Z896 u114 114),Z4019,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1608,Z2399,Z3311⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3317,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z903,Z4028,Z903,Z903⟩,(R Z1613 u64 64),Z2411⟩,⟨⟨(R u71 Z312 71),Z3531,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1086 70),Z4123,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1783,(R Z2643 u113 113)⟩,⟨⟨Z539,Z3760,Z539,Z539⟩,Z1334,(R u7 Z1965 7),Z2811⟩,⟨⟨(R u7 Z703 7),Z3934,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1491,(R (R Z2219 u105 105) u123 123),(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3352,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z937,Z4047,Z937,Z937⟩,Z1636,Z2434⟩,⟨⟨(R u1 Z379 1),Z3602,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1126 7),Z4157,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1831,(R u50 Z2659 50)⟩,⟨⟨Z579,Z3825,Z579,Z579⟩,Z1382,(R u71 Z2002 71),Z2840⟩,⟨⟨Z746,Z3960,Z746,Z746⟩,Z1532,(R Z2272 u106 106),(R u122 Z3195 122)⟩⟩,⟨⟨⟨Z163,Z3415,Z163,Z163⟩,⟨Z979,Z4067,Z979,Z979⟩,Z1693,Z2482⟩,⟨⟨Z459,Z3654,Z459,Z459⟩,Z1165,(R (R Z1875 u5 5) u53 53),Z2691⟩,⟨⟨Z622,Z3868,Z622,Z622⟩,Z1409,Z2045,(R Z2885 u64 64)⟩,⟨⟨Z781,Z3985,Z781,Z781⟩,Z1562,(R (R Z2328 u105 105) u125 125),Z3247⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3477,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4090,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1749,(R (R u50 Z2562 50) u58 58)⟩,⟨⟨Z504,Z3712,Z504,Z504⟩,Z1210,(R u6 Z1918 6),(R u50 Z2764 50)⟩,⟨⟨(R u70 Z668 70),Z3905,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1442,(R (R (R (R u42 Z2138 42) u44 44) u46 46) u58 58),Z2907⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4008,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1582,Z2386,Z3299⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3321,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z913,(R Z4032 u26 26),Z913,Z913⟩,Z1620,Z2415⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3572,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1095 70),Z4129,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1795,Z2647⟩,⟨⟨(R Z552 u44 44),Z3775,(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1347 u59 59),(R u7 Z1973 7),Z2815⟩,⟨⟨(R u71 Z717 71),Z3940,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1508,Z2254,(R u122 Z3091 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3376,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z947,(R Z4051 u26 26),Z947,Z947⟩,(R u1 Z1644 1),(R (R Z2459 u46 46) u64 64)⟩,⟨⟨Z391,Z3616,Z391,Z391⟩,⟨(R u71 Z1139 71),Z4166,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1836,(R u50 Z2663 50)⟩,⟨⟨Z592,Z3829,Z592,Z592⟩,Z1392,Z2011,(R u117 Z2845 117)⟩,⟨⟨Z755,Z3971,Z755,Z755⟩,Z1536,Z2289,(R u122 Z3202 122)⟩⟩,⟨⟨⟨Z190,Z3433,Z190,Z190⟩,⟨Z983,Z4073,Z983,Z983⟩,(R u50 (R u42 Z1701 42) 50),Z2486⟩,⟨⟨Z474,Z3661,Z474,Z474⟩,Z1174,(R u117 Z1881 117),(R Z2695 u114 114)⟩,⟨⟨(R Z630 u69 69),Z3876,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1413,Z2054,Z2890⟩,⟨⟨Z789,Z3990,Z789,Z789⟩,Z1566,Z2363,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3491,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1041,Z4096,Z1041,Z1041⟩,Z1758,(R (R u50 Z2567 50) u58 58)⟩,⟨⟨Z512,Z3718,Z512,Z512⟩,(R u57 Z1231 57),(R u70 Z1938 70),Z2768⟩,⟨⟨(R u70 Z676 70),Z3909,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1454 u61 61),(R (R (R (R u42 Z2143 42) u44 44) u46 46) u58 58),Z2911⟩,⟨⟨(R u50 Z858 50),Z4012,(R u50 Z858 50),(R u50 Z858 50)⟩,Z1586,Z2390,Z3304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3328,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z924,Z4036,Z924,Z924⟩,Z1625,Z2420⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3578,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1102 70),Z4137,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1811,(R u50 Z2651 50)⟩,⟨⟨Z560,Z3784,Z560,Z560⟩,(R (R Z1370 u89 89) u123 123),(R u7 Z1978 7),(R Z2832 u53 53)⟩,⟨⟨(R u71 Z726 71),Z3946,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1512,Z2258,(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3384,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z953,(R Z4057 u26 26),Z953,Z953⟩,(R u1 Z1655 1),Z2465⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3621,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u71 Z1148 71),Z1842,Z2667⟩,⟨⟨(R Z602 u5 5),Z3835,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1398 u26 26),Z2025,Z2850⟩,⟨⟨Z766,Z3976,Z766,Z766⟩,Z1543,(R (R Z2301 u46 46) u61 61),Z3231⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3441,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z998,Z4077,Z998,Z998⟩,(R u50 (R u42 Z1710 42) 50),(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨Z481,Z3670,Z481,Z481⟩,Z1191,(R u117 Z1890 117),(R u117 Z2736 117)⟩,⟨⟨(R u6 Z641 6),Z3880,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1419,(R u57 (R u42 Z2070 42) 57),Z2897⟩,⟨⟨(R u1 Z795 1),Z3996,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1571,(R Z2376 u106 106),Z3291⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3509,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1051 u69 69),Z4101,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1769,Z2601⟩,⟨⟨Z521,Z3733,Z521,Z521⟩,(R Z1237 u26 26),(R u70 Z1946 70),(R u117 Z2782 117)⟩,⟨⟨Z686,Z3920,Z686,Z686⟩,(R (R Z1477 u89 89) u125 125),(R Z2192 u44 44),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z876,(R Z4016 u26 26),Z876,Z876⟩,Z1593,Z2395,Z3308⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3337,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z929,Z4042,Z929,Z929⟩,Z1630,Z2425⟩,⟨⟨Z368,Z3589,Z368,Z368⟩,⟨(R u7 Z1116 7),Z4145,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1825 u44 44),Z2655⟩,⟨⟨Z575,Z3791,Z575,Z575⟩,(R (R Z1374 u89 89) u123 123),(R u71 Z1994 71),(R u117 Z2836 117)⟩,⟨⟨(R u71 Z732 71),Z3950,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1519,Z2268,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3390,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z973,(R Z4062 u26 26),Z973,Z973⟩,(R u65 Z1670 65),Z2472⟩,⟨⟨(R u42 Z434 42),Z3645,(R u42 Z434 42),(R u42 Z434 42)⟩,(R u71 Z1155 71),Z1849,Z2681⟩,⟨⟨Z613,Z3841,Z613,Z613⟩,Z1404,Z2035,(R Z2880 u64 64)⟩,⟨⟨Z772,Z3981,Z772,Z772⟩,Z1550,(R (R Z2323 u105 105) u125 125),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3458,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1003,Z4084,Z1003,Z1003⟩,(R (R Z1744 u106 106) u114 114),(R u50 Z2547 50)⟩,⟨⟨Z495,Z3696,Z495,Z495⟩,Z1200,Z1905,(R (R u117 Z2750 117) u125 125)⟩,⟨⟨(R Z656 u46 46),Z3884,(R Z656 u46 46),(R Z656 u46 46)⟩,Z1429,(R u57 Z2078 57),Z2901⟩,⟨⟨Z814,Z4000,Z814,Z814⟩,Z1576,Z2382,Z3295⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3517,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1074 6),Z4109,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1775,Z2630⟩,⟨⟨Z527,Z3756,Z527,Z527⟩,(R Z1316 u89 89),(R u70 Z1951 70),Z2793⟩,⟨⟨(R u7 Z695 7),Z3928,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1481,Z2203,Z3052⟩,⟨⟨(R Z897 u114 114),Z4022,(R Z897 u114 114),(R Z897 u114 114)⟩,(R Z1609 u64 64),Z2401,Z3312⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3318,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z905,Z4029,Z905,Z905⟩,Z1615,Z2412⟩,⟨⟨(R u71 Z313 71),Z3550,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1089 70),Z4124,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1786,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R Z549 u44 44),Z3761,(R Z549 u44 44),(R Z549 u44 44)⟩,Z1339,(R u7 Z1967 7),Z2812⟩,⟨⟨(R u7 Z704 7),Z3936,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1496,(R (R Z2220 u105 105) u123 123),(R (R (R (R Z3078 u44 44) u58 58) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3372,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z939,(R Z4048 u26 26),Z939,Z939⟩,Z1637,Z2435⟩,⟨⟨(R u1 Z382 1),Z3613,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u7 Z1127 7),Z4162,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1832,(R u50 Z2660 50)⟩,⟨⟨Z580,Z3826,Z580,Z580⟩,Z1383,(R u71 Z2003 71),Z2841⟩,⟨⟨Z749,Z3962,Z749,Z749⟩,Z1533,(R Z2273 u106 106),(R u122 Z3196 122)⟩⟩,⟨⟨⟨Z187,Z3417,Z187,Z187⟩,⟨Z980,Z4068,Z980,Z980⟩,(R u42 Z1695 42),Z2483⟩,⟨⟨(R Z469 u106 106),Z3656,(R Z469 u106 106),(R Z469 u106 106)⟩,Z1168,(R (R Z1876 u5 5) u53 53),Z2692⟩,⟨⟨Z625,Z3873,Z625,Z625⟩,Z1410,Z2048,Z2886⟩,⟨⟨Z784,Z3986,Z784,Z784⟩,Z1563,Z2357,Z3257⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3481,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u117 Z1034 117),Z4092,(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1751,(R (R u50 Z2563 50) u58 58)⟩,⟨⟨Z506,Z3713,Z506,Z506⟩,Z1212,(R u6 Z1921 6),(R u50 Z2765 50)⟩,⟨⟨(R u70 Z670 70),Z3906,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1450 u61 61),(R (R (R (R u42 Z2140 42) u44 44) u46 46) u58 58),Z2908⟩,⟨⟨Z845,Z4009,Z845,Z845⟩,Z1583,Z2387,Z3300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3323,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z916,Z4033,Z916,Z916⟩,Z1621,Z2416⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3574,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1097 70),Z4131,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1798,(R u50 Z2648 50)⟩,⟨⟨(R Z553 u44 44),Z3776,(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1348 u59 59),(R u7 Z1974 7),Z2823⟩,⟨⟨(R u71 Z720 71),Z3942,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1509,Z2255,(R u122 Z3092 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3378,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z950,(R Z4053 u26 26),Z950,Z950⟩,(R u1 Z1647 1),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u65 Z396 65),Z3617,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1142 71),Z1837,Z2664⟩,⟨⟨Z596,Z3830,Z596,Z596⟩,Z1393,Z2016,(R u117 Z2846 117)⟩,⟨⟨Z758,Z3972,Z758,Z758⟩,Z1537,(R (R Z2297 u46 46) u61 61),(R u122 Z3203 122)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3434,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z984,Z4074,Z984,Z984⟩,(R u42 Z1704 42),Z2487⟩,⟨⟨Z477,Z3663,Z477,Z477⟩,Z1178,Z1883,(R Z2697 u114 114)⟩,⟨⟨Z633,Z3877,Z633,Z633⟩,Z1414,Z2059,Z2892⟩,⟨⟨Z790,Z3991,Z790,Z790⟩,Z1567,Z2365,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3495,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u117 Z1043 117),Z4098,(R u117 Z1043 117),(R u117 Z1043 117)⟩,Z1760,Z2594⟩,⟨⟨Z513,Z3719,Z513,Z513⟩,(R u57 Z1232 57),(R u70 Z1940 70),(R u50 Z2770 50)⟩,⟨⟨(R u70 Z677 70),Z3910,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1462,Z2170,(R u57 Z2926 57)⟩,⟨⟨(R Z866 u26 26),Z4013,(R Z866 u26 26),(R Z866 u26 26)⟩,Z1587,Z2392,Z3305⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3331,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z925,Z4038,Z925,Z925⟩,Z1627,Z2421⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3579,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1103 70),Z4141,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1820 u44 44),Z2652⟩,⟨⟨Z562,Z3786,Z562,Z562⟩,(R (R Z1371 u89 89) u123 123),(R u71 Z1988 71),(R u117 Z2833 117)⟩,⟨⟨(R u71 Z727 71),(R Z3947 u26 26),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1513,Z2259,Z3158⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3385,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z956,(R Z4059 u26 26),Z956,Z956⟩,(R u1 Z1656 1),Z2469⟩,⟨⟨Z421,Z3625,Z421,Z421⟩,(R u71 Z1150 71),Z1846,Z2678⟩,⟨⟨Z609,Z3837,Z609,Z609⟩,(R Z1399 u26 26),Z2028,Z2857⟩,⟨⟨Z768,Z3978,Z768,Z768⟩,Z1544,Z2304,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3443,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z999,Z4078,Z999,Z999⟩,Z1720,(R u57 Z2503 57)⟩,⟨⟨Z484,Z3689,Z484,Z484⟩,Z1194,(R u117 Z1892 117),(R u117 Z2742 117)⟩,⟨⟨(R u6 Z644 6),Z3881,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1420,(R u57 (R u42 Z2072 42) 57),Z2898⟩,⟨⟨(R u1 Z798 1),Z3997,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1572,(R Z2378 u106 106),Z3292⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3510,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1057,Z4104,Z1057,Z1057⟩,Z1772,(R Z2615 u59 59)⟩,⟨⟨Z522,Z3735,Z522,Z522⟩,(R u122 Z1308 122),(R u70 Z1947 70),(R u117 Z2783 117)⟩,⟨⟨(R u7 Z688 7),Z3922,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1478 u125 125),(R (R Z2193 u44 44) u59 59),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z882,Z4017,Z882,Z882⟩,Z1599,Z2396,Z3309⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3339,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z931,Z4044,Z931,Z931⟩,Z1633,Z2427⟩,⟨⟨(R u1 Z370 1),Z3591,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1118 7),Z4154,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1827,Z2656⟩,⟨⟨Z576,Z3818,Z576,Z576⟩,Z1375,(R u71 Z1997 71),Z2837⟩,⟨⟨Z735,Z3953,Z735,Z735⟩,Z1520,Z2269,(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨⟨Z141,Z3410,Z141,Z141⟩,⟨Z976,Z4063,Z976,Z976⟩,(R u65 Z1673 65),Z2473⟩,⟨⟨(R Z442 u26 26),Z3651,(R Z442 u26 26),(R Z442 u26 26)⟩,(R u71 Z1156 71),Z1850,Z2682⟩,⟨⟨Z616,Z3854,Z616,Z616⟩,Z1406,Z2038,(R Z2881 u64 64)⟩,⟨⟨Z775,Z3982,Z775,Z775⟩,Z1552,(R (R Z2325 u105 105) u125 125),(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3469,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1004,Z4086,Z1004,Z1004⟩,(R (R Z1745 u106 106) u114 114),(R u50 Z2548 50)⟩,⟨⟨Z500,Z3707,Z500,Z500⟩,Z1202,(R u6 Z1909 6),(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩,⟨⟨(R u70 Z661 70),Z3885,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1431,(R u57 Z2080 57),Z2902⟩,⟨⟨(R u65 Z821 65),Z4003,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1578,Z2383,Z3296⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3519,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1076 6),Z4110,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1777,Z2639⟩,⟨⟨Z528,Z3757,Z528,Z528⟩,Z1322,Z1952,Z2794⟩,⟨⟨(R u7 Z697 7),Z3931,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1483,Z2205,(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨Z898,Z4023,Z898,Z898⟩,(R Z1610 u64 64),Z2404,Z3313⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3319,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z907,Z4030,Z907,Z907⟩,Z1616,Z2413⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3557,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1091 70),Z4126,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1789,(R Z2645 u123 123)⟩,⟨⟨(R Z550 u44 44),Z3762,(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1344 u59 59),(R u7 Z1968 7),Z2813⟩,⟨⟨(R u7 Z706 7),Z3938,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1497,(R Z2221 u123 123),(R u122 Z3089 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3373,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z942,(R Z4049 u26 26),Z942,Z942⟩,Z1638,(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨⟨(R u1 Z385 1),Z3614,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1129 7),Z4163,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1833,(R u50 Z2661 50)⟩,⟨⟨Z586,Z3827,Z586,Z586⟩,Z1384,(R u71 Z2004 71),(R u117 Z2843 117)⟩,⟨⟨Z751,Z3967,Z751,Z751⟩,Z1534,(R Z2275 u106 106),Z3198⟩⟩,⟨⟨⟨Z188,Z3425,Z188,Z188⟩,⟨Z981,Z4069,Z981,Z981⟩,(R u50 Z1696 50),Z2484⟩,⟨⟨(R Z472 u106 106),Z3658,(R Z472 u106 106),(R Z472 u106 106)⟩,Z1170,Z1879,Z2693⟩,⟨⟨(R Z627 u69 69),Z3874,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1411,Z2049,Z2887⟩,⟨⟨Z786,Z3988,Z786,Z786⟩,Z1564,Z2358,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3488,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u117 Z1037 117),Z4093,(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1752,(R (R u50 Z2565 50) u58 58)⟩,⟨⟨Z507,Z3715,Z507,Z507⟩,Z1213,(R u6 Z1924 6),(R u50 Z2766 50)⟩,⟨⟨(R u70 Z673 70),(R Z3907 u26 26),(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1451 u61 61),(R (R (R u42 Z2141 42) u44 44) u58 58),Z2909⟩,⟨⟨(R u50 Z849 50),Z4010,(R u50 Z849 50),(R u50 Z849 50)⟩,Z1584,Z2388,Z3301⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3325,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z919,Z4034,Z919,Z919⟩,Z1622,Z2418⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3575,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1099 70),Z4134,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1799,(R u50 Z2649 50)⟩,⟨⟨Z554,Z3778,Z554,Z554⟩,Z1353,(R u7 Z1976 7),Z2824⟩,⟨⟨(R u71 Z721 71),Z3943,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1510,Z2256,(R u122 Z3093 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3380,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z951,(R Z4054 u26 26),Z951,Z951⟩,(R u1 Z1649 1),(R (R (R Z2461 u44 44) u46 46) u64 64)⟩,⟨⟨(R u65 Z399 65),Z3619,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1144 71),Z1839,Z2665⟩,⟨⟨Z599,Z3832,Z599,Z599⟩,Z1394,Z2019,(R u117 Z2847 117)⟩,⟨⟨Z760,Z3973,Z760,Z760⟩,Z1538,(R (R Z2299 u46 46) u61 61),(R Z3208 u125 125)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3437,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z986,Z4075,Z986,Z986⟩,(R u50 Z1705 50),(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨Z478,Z3665,Z478,Z478⟩,Z1181,(R u117 Z1884 117),(R Z2699 u114 114)⟩,⟨⟨(R u6 Z635 6),Z3878,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1415,Z2061,Z2894⟩,⟨⟨Z791,Z3992,Z791,Z791⟩,Z1569,Z2369,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3501,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u117 Z1045 117),Z4099,(R u117 Z1045 117),(R u117 Z1045 117)⟩,Z1763,Z2597⟩,⟨⟨Z516,Z3721,Z516,Z516⟩,(R u57 Z1234 57),(R u70 Z1941 70),(R u50 Z2771 50)⟩,⟨⟨(R u70 Z679 70),Z3913,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1468,Z2181,(R u57 Z2928 57)⟩,⟨⟨Z872,Z4014,Z872,Z872⟩,Z1588,Z2393,Z3306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3333,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z926,Z4039,Z926,Z926⟩,Z1628,Z2422⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3581,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1105,Z4143,Z1105,Z1105⟩,(R Z1823 u44 44),Z2653⟩,⟨⟨Z566,Z3787,Z566,Z566⟩,(R (R Z1372 u89 89) u123 123),(R u71 Z1991 71),(R u117 Z2834 117)⟩,⟨⟨(R u71 Z729 71),(R Z3948 u26 26),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1514,Z2266,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3386,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z959,(R Z4060 u26 26),Z959,Z959⟩,(R u1 Z1659 1),Z2470⟩,⟨⟨(R u42 Z425 42),Z3627,(R u42 Z425 42),(R u42 Z425 42)⟩,(R u71 Z1152 71),Z1847,Z2679⟩,⟨⟨Z610,Z3839,Z610,Z610⟩,Z1402,Z2033,Z2859⟩,⟨⟨Z769,Z3979,Z769,Z769⟩,Z1547,Z2311,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3445,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1001,Z4080,Z1001,Z1001⟩,(R Z1742 u114 114),(R u50 Z2542 50)⟩,⟨⟨Z490,Z3690,Z490,Z490⟩,Z1196,(R u117 Z1895 117),(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩,⟨⟨(R u6 Z647 6),Z3882,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1421,(R u57 (R u42 Z2074 42) 57),Z2899⟩,⟨⟨(R u1 Z800 1),Z3998,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1573,(R Z2380 u106 106),Z3293⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3512,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1060 6),Z4105,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1773,(R Z2616 u59 59)⟩,⟨⟨Z525,Z3737,Z525,Z525⟩,Z1312,(R u70 Z1949 70),(R u117 Z2787 117)⟩,⟨⟨(R u7 Z691 7),Z3923,(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2194 u44 44) u59 59),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R Z894 u114 114),Z4018,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1601,Z2398,Z3310⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3341,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z933,Z4045,Z933,Z933⟩,Z1634,Z2430⟩,⟨⟨(R u1 Z373 1),Z3593,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1120 7),Z4155,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1828,Z2657⟩,⟨⟨Z577,Z3823,Z577,Z577⟩,Z1380,(R u71 Z1999 71),Z2838⟩,⟨⟨Z739,Z3954,Z739,Z739⟩,Z1522,(R Z2270 u106 106),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩⟩,⟨⟨⟨Z161,Z3412,Z161,Z161⟩,⟨Z977,Z4064,Z977,Z977⟩,(R u65 Z1679 65),Z2474⟩,⟨⟨Z450,Z3652,Z450,Z450⟩,Z1158,Z1851,Z2683⟩,⟨⟨Z618,Z3861,Z618,Z618⟩,Z1407,Z2042,(R Z2883 u64 64)⟩,⟨⟨Z777,(R Z3983 u26 26),Z777,Z777⟩,Z1553,(R Z2326 u125 125),Z3245⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3470,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1006,Z4087,Z1006,Z1006⟩,Z1746,(R u50 Z2553 50)⟩,⟨⟨Z501,Z3708,Z501,Z501⟩,Z1204,(R u6 Z1912 6),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨(R u70 Z664 70),Z3900,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1434,(R u57 Z2081 57),Z2904⟩,⟨⟨(R u65 Z824 65),Z4004,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1579,Z2384,Z3297⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3521,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1077 6),Z4111,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1778,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z530,Z3758,Z530,Z530⟩,Z1328,Z1958,(R Z2805 u114 114)⟩,⟨⟨(R u7 Z700 7),Z3932,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1485,Z2214,(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨Z900,Z4024,Z900,Z900⟩,(R Z1611 u64 64),Z2409,Z3314⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2469668 ok2469668)

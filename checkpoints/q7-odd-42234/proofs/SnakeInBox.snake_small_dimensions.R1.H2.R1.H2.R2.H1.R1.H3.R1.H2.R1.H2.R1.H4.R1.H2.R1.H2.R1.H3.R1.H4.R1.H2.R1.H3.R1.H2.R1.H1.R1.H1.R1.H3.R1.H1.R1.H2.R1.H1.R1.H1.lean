import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2442715 : Store4 := (node (node (node (node (node (lf 1597587) (lf 14161584323) (lf 132507057823949) (lf 126456051843126)) (node (lf 7969822190145161576584) (lf 16040730831) (lf 206716307161144) (lf 7969822190145161576584)) (node (lf 126456052433063) (lf 51133398278219) (lf 3482023) (lf 126456052433063)) (node (lf 855785096552530086) (lf 126459139875010) (lf 3441003) (lf 855785096552530086))) (node (node (lf 1695919) (lf 125358017388738) (lf 8523735143) (lf 131955623329876)) (node (lf 10537361557) (lf 6107603027) (lf 1040507) (lf 10537361557)) (node (lf 12685025453) (lf 1810525) (lf 3490073) (lf 12685025453)) (node (lf 101717107974297) (lf 1062977070778040484) (lf 3449251) (lf 101717107974297))) (node (node (lf 117108257235091) (lf 1477229061658411016) (lf 1657386792661942320) (lf 138553901154406)) (node (lf 10805829787) (lf 121510599237829) (lf 141304224522429) (lf 10805829787)) (node (lf 132503030849709) (lf 139103053766869) (lf 3277119) (lf 132503030849709)) (node (lf 12819259547) (lf 1071984270166999206) (lf 3506559) (lf 12819259547))) (node (node (lf 100615582834835) (lf 15906513101) (lf 1007699) (lf 100615582834835)) (node (lf 10805805208) (lf 1777753) (lf 1153061709118554334) (lf 10805805208)) (node (lf 103916265447589) (lf 14967070927) (lf 3440993) (lf 103916265447589)) (node (lf 139100905971885) (lf 1117020816129425576) (lf 131952670539816) (lf 139100905971885)))) (node (node (node (lf 145138219417609) (lf 14161633475) (lf 139104127590605) (lf 139650191573046)) (node (lf 10537361555) (lf 14966972615) (lf 141303956185305) (lf 10537361555)) (node (lf 128104447402149) (lf 138003676373211) (lf 3227913) (lf 128104447402149)) (node (lf 855784546461073558) (lf 23891583044) (lf 3441009) (lf 855784546461073558))) (node (node (lf 12013707411) (lf 6912860231) (lf 132507192058063) (lf 125358956118106)) (node (lf 12684894365) (lf 14295916691) (lf 16980599003) (lf 12684894365)) (node (lf 15906349229) (lf 6241869853) (lf 3309873) (lf 15906349229)) (node (lf 136901614297241) (lf 1892455) (lf 3219847) (lf 136901614297241))) (node (node (lf 99516339658901) (lf 120410416439491) (lf 141303419347177) (lf 139654083887216)) (node (lf 10671579287) (lf 990910679573217428) (lf 1139548160517701820) (lf 10671579287)) (node (lf 131953275027628) (lf 139103053717709) (lf 3424585) (lf 131953275027628)) (node (lf 137451705696410) (lf 132506789404901) (lf 119856968712216) (lf 137451705696410))) (node (node (lf 10671546515) (lf 8707854109071898132676) (lf 2056371) (lf 10671546515)) (node (lf 125906229502117) (lf 8120901717) (lf 1148555359906676926) (lf 125906229502117)) (node (lf 846777897163571364) (lf 140202699612319) (lf 3375461) (lf 846777897163571364)) (node (lf 69823216672799) (lf 909421) (lf 1474612) (lf 69823216672799)))) (node (node (node (lf 17985798172) (lf 5704884293) (lf 1080994217999302828) (lf 1884262)) (node (lf 120407194820755) (lf 1712209) (lf 140754200363224) (lf 120407194820755)) (node (lf 101716705222821) (lf 122610245001371) (lf 3260685) (lf 101716705222821)) (node (lf 66524279136309) (lf 130307497681093) (lf 3359091) (lf 66524279136309))) (node (node (lf 14161240211) (lf 15503777987) (lf 140203773452495) (lf 139652607492186)) (node (lf 14832607389) (lf 14698569923) (lf 2056411) (lf 14832607389)) (node (lf 16040468655) (lf 6241820749) (lf 3473717) (lf 16040468655)) (node (lf 136901614182553) (lf 1612353545167495238) (lf 3441021) (lf 136901614182553))) (node (node (lf 810733705035423890) (lf 6241755211) (lf 9445818464107210014928) (lf 810733705035423890)) (node (lf 14966579351) (lf 14967054535) (lf 14093884496544902529086) (lf 14966579351)) (node (lf 1499315) (lf 1135028616763703452) (lf 3424597) (lf 1499315)) (node (lf 68723570810909) (lf 132506789404841) (lf 136349643374616) (lf 68723570810909))) (node (node (lf 1253401) (lf 5302214727) (lf 137454121795762) (lf 1253401)) (node (lf 125356406571173) (lf 8120901657) (lf 141304224751857) (lf 125356406571173)) (node (lf 846777897163456660) (lf 6376071249) (lf 3506533) (lf 846777897163456660)) (node (lf 17114325175) (lf 8389533805) (lf 131953475846196) (lf 17114325175)))) (node (node (node (lf 13691617436) (lf 125907840311491) (lf 8523751535) (lf 2080894)) (node (lf 4093911069) (lf 925777) (lf 2056315) (lf 4093911069)) (node (lf 8560118005452542083208) (lf 9224371956933029675162) (lf 3244303) (lf 8560118005452542083208)) (node (lf 66524279119913) (lf 130307766132901) (lf 3252619) (lf 66524279119913))) (node (node (lf 46732801187861) (lf 5973270597) (lf 1080995317645164718) (lf 138553766936676)) (node (lf 4228112411) (lf 12544200349672429731908) (lf 1711436586065559612) (lf 4228112411)) (node (lf 1071961176731410598) (lf 8389369885) (lf 3424567) (lf 1071961176731410598)) (node (lf 1116994424494424216) (lf 131407143526567) (lf 3383707) (lf 1116994424494424216))) (node (node (lf 954862087519273109) (lf 14832738507) (lf 9445818464106941382832) (lf 954862087519273109)) (node (lf 2214830105) (lf 122060287918278) (lf 141304358985951) (lf 2214830105)) (node (lf 1387141674337476628) (lf 8523604059) (lf 3391835) (lf 1387141674337476628)) (node (lf 12685058205) (lf 136904835899561) (lf 100066832859176) (lf 12685058205))) (node (node (lf 119309428007063) (lf 7449862223) (lf 8523800679) (lf 119309428007063)) (node (lf 127005875364007) (lf 136903762026649) (lf 141304157634800) (lf 127005875364007)) (node (lf 1396180759429439510) (lf 1585318751787155488) (lf 3424615) (lf 1396180759429439510)) (node (lf 140200551833759) (lf 68727060930661) (lf 1490998) (lf 140200551833759))))) (node (node (node (node (lf 1589394) (lf 15235326147) (lf 132507057823917) (lf 131953610063926)) (node (lf 7969822190145161560200) (lf 13893198023) (lf 1693419988264353848) (lf 7969822190145161560200)) (node (lf 1384489) (lf 104576584825608357357961290) (lf 3514795) (lf 1384489)) (node (lf 855785096552530070) (lf 1876069) (lf 3285391) (lf 855785096552530070))) (node (node (lf 13825851550) (lf 1026937276964839618) (lf 8523735119) (lf 136353669906516)) (node (lf 12684861595) (lf 1745107) (lf 8523833435) (lf 12684861595)) (node (lf 15906250925) (lf 6241869909) (lf 3244321) (lf 15906250925)) (node (lf 136901614297269) (lf 1044961022799544484) (lf 3473785) (lf 136901614297269))) (node (node (lf 99516339626131) (lf 1663051) (lf 141303419363565) (lf 139653412798566)) (node (lf 10805829783) (lf 121510599237781) (lf 1153060609606910172) (lf 10805829783)) (node (lf 132503030849705) (lf 121510733455517) (lf 3547567) (lf 132503030849705)) (node (lf 104466222563482) (lf 1044962122311188646) (lf 100065759117336) (lf 104466222563482))) (node (node (lf 10268893331) (lf 14832738501) (lf 203417839386706) (lf 10268893331)) (node (lf 99517413531813) (lf 729173) (lf 1153061709118554302) (lf 99517413531813)) (node (lf 103916265447573) (lf 17114587355) (lf 3473761) (lf 103916265447573)) (node (lf 139100905971869) (lf 1117024664621465768) (lf 138549740404776) (lf 139100905971869)))) (node (node (node (lf 11275534473) (lf 15235375299) (lf 139104127590573) (lf 1736788)) (node (lf 120407060603027) (lf 16040714439) (lf 141303956185273) (lf 120407060603027)) (node (lf 101716705222823) (lf 122610379350171) (lf 3178765) (lf 101716705222823)) (node (lf 1515577) (lf 130307766132963) (lf 3457393) (lf 1515577))) (node (node (lf 10403111059) (lf 179227241070663) (lf 132507192058031) (lf 126458467762266)) (node (lf 14832378013) (lf 1794259) (lf 2072827) (lf 14832378013)) (node (lf 1062952877965025444) (lf 68725718605909) (lf 3375413) (lf 1062952877965025444)) (node (lf 101716973658265) (lf 1612353545167495238) (lf 3375485) (lf 101716973658265))) (node (node (lf 117108525703317) (lf 113263389532354) (lf 141303419314385) (lf 138555109113976)) (node (lf 12819095707) (lf 972894631594852500) (lf 2089087) (lf 12819095707)) (node (lf 12282405043) (lf 139103053717661) (lf 3457353) (lf 12282405043)) (node (lf 137451571396762) (lf 136904835916005) (lf 125354526933016) (lf 137451571396762))) (node (node (lf 12282159251) (lf 1695823) (lf 1859795) (lf 12282159251)) (node (lf 98967590600869) (lf 5973385241) (lf 141304359002361) (lf 98967590600869)) (node (lf 846777897163571348) (lf 17114587343) (lf 3391845) (lf 846777897163571348)) (node (lf 174826577117214) (lf 1630370142700273738) (lf 116560312827956) (lf 174826577117214)))) (node (node (node (lf 1417373) (lf 6778691653) (lf 1135039063399170220) (lf 1966192)) (node (lf 14698143899) (lf 663631) (lf 140754200363192) (lf 14698143899)) (node (lf 128105521160357) (lf 120410684874907) (lf 3293453) (lf 128105521160357)) (node (lf 66524279136297) (lf 130307497681061) (lf 3391859) (lf 66524279136297))) (node (node (lf 7748434236364146507923) (lf 15503843527) (lf 140203773452463) (lf 126459138850916)) (node (lf 8117414157133615939732) (lf 14698569875) (lf 2072701) (lf 8117414157133615939732)) (node (lf 12819226791) (lf 8389369941) (lf 3506485) (lf 12819226791)) (node (lf 833265998702641304) (lf 128108608643271) (lf 3473789) (lf 833265998702641304))) (node (node (lf 954848893111279762) (lf 7315529805) (lf 9445818464107210014896) (lf 954848893111279762)) (node (lf 14966841503) (lf 14967054487) (lf 14093884496544902398014) (lf 14966841503)) (node (lf 12282388627) (lf 1135028616763637916) (lf 3473749) (lf 12282388627)) (node (lf 173726931255324) (lf 136904835915945) (lf 138548666662936) (lf 173726931255324))) (node (node (lf 84628054252196339615170568) (lf 7449731147) (lf 8523817079) (lf 84628054252196339615170568)) (node (lf 100617059377319) (lf 16711885013) (lf 141304291885304) (lf 100617059377319)) (node (lf 1499191) (lf 6241853521) (lf 3539301) (lf 1499191)) (node (lf 17114325167) (lf 7584194637) (lf 136351522422836) (lf 17114325167)))) (node (node (node (lf 18120032286) (lf 125908377182403) (lf 7584211023) (lf 119860995244116)) (node (lf 6241394717) (lf 132505178595533) (lf 8523849851) (lf 6241394717)) (node (lf 8560118009301034123400) (lf 9224371956933029609626) (lf 3260687) (lf 8560118009301034123400)) (node (lf 66524279119897) (lf 128108474179749) (lf 3375481) (lf 66524279119897))) (node (node (lf 1243039678521868309) (lf 5973352519) (lf 1144046262788145326) (lf 139653278580836)) (node (lf 4228112407) (lf 12544200349672429731860) (lf 141304224768221) (lf 4228112407)) (node (lf 1450033) (lf 68725718556749) (lf 3522871) (lf 1450033)) (node (lf 12819341491) (lf 127008828350631) (lf 3408255) (lf 12819341491))) (node (node (lf 1237015) (lf 15906480331) (lf 9445818463007429755056) (lf 1237015)) (node (lf 1297054836638056472) (lf 122060287918230) (lf 141304358887647) (lf 1297054836638056472)) (node (lf 169328817668149) (lf 6376087583) (lf 3318163) (lf 169328817668149)) (node (lf 16980091061) (lf 136905372803241) (lf 1376296) (lf 16980091061))) (node (node (lf 6789122479188201341064) (lf 14027448523) (lf 8523800631) (lf 6789122479188201341064)) (node (lf 100067236446375) (lf 136354006204568) (lf 3219847) (lf 100067236446375)) (node (lf 101717107957911) (lf 15504023779) (lf 3457383) (lf 101717107957911)) (node (lf 1144019320927797406) (lf 68727060930637) (lf 116560447045686) (lf 1144019320927797406))))) (node (node (node (node (lf 1122313) (lf 13624729795) (lf 139104396091597) (lf 136351656640566)) (node (lf 1269787) (lf 14966972619) (lf 1693419988264353848) (lf 1269787)) (node (lf 162731479343112) (lf 104576584825608357357961242) (lf 3547567) (lf 162731479343112)) (node (lf 828762948696850582) (lf 195720318328900) (lf 3375473) (lf 828762948696850582))) (node (node (lf 10134659219) (lf 125358554316997) (lf 69826438291535) (lf 138552693194836)) (node (lf 14832345243) (lf 14698586323) (lf 1007707) (lf 14832345243)) (node (lf 12684992677) (lf 6241869901) (lf 3277089) (lf 12684992677)) (node (lf 101717107875993) (lf 1062975421309026468) (lf 3506553) (lf 101717107875993))) (node (node (lf 117108525670547) (lf 120410416455883) (lf 141303419363561) (lf 136355548954736)) (node (lf 12819112095) (lf 121510330671253) (lf 1153060609606910140) (lf 12819112095)) (node (lf 132503030833321) (lf 139103053766861) (lf 3227975) (lf 132503030833321)) (node (lf 137451705696434) (lf 1071984270166769830) (lf 1245208) (lf 137451705696434))) (node (node (lf 10671562903) (lf 15906480325) (lf 2056419) (lf 10671562903)) (node (lf 125905692598437) (lf 8120901717) (lf 1153061709118423230) (lf 125905692598437)) (node (lf 101716973625493) (lf 14967070879) (lf 3490145) (lf 101716973625493)) (node (lf 1135011022027194524) (lf 1117024664621449384) (lf 139649252048936) (lf 1135011022027194524)))) (node (node (node (lf 1245321) (lf 8338874188302428700867) (lf 1135039063399366860) (lf 1785946)) (node (lf 14698127515) (lf 16040845519) (lf 141303956054201) (lf 14698127515)) (node (lf 128105521160359) (lf 121510733439131) (lf 3195149) (lf 128105521160359)) (node (lf 31339772813353) (lf 128108474425541) (lf 3482023) (lf 31339772813353))) (node (node (lf 12013723795) (lf 13893165251) (lf 140203907735759) (lf 131956025983066)) (node (lf 12684861589) (lf 1728707) (lf 17114816731) (lf 12684861589)) (node (lf 11879702695) (lf 68725718605901) (lf 3391797) (lf 11879702695)) (node (lf 136901614280873) (lf 196820501119079) (lf 3391869) (lf 136901614280873))) (node (node (lf 117110136316053) (lf 119860593524939) (lf 141303419314353) (lf 139654620758136)) (node (lf 14966579355) (lf 990909030104334484) (lf 69826438225983) (lf 14966579355)) (node (lf 1482931) (lf 1135028616763703500) (lf 3375445) (lf 1482931)) (node (lf 137451705614490) (lf 128108608659625) (lf 126454038577176) (lf 137451705614490))) (node (node (lf 12282224791) (lf 6376005711) (lf 1859763) (lf 12282224791)) (node (lf 125355869667493) (lf 991321) (lf 141304359002353) (lf 125355869667493)) (node (lf 828761849185206420) (lf 17114587295) (lf 3424613) (lf 828761849185206420)) (node (lf 12819292335) (lf 1941613) (lf 125356405981236) (lf 12819292335)))) (node (node (node (lf 1679517) (lf 55531042086981) (lf 1957999) (lf 2031736)) (node (lf 14698111123) (lf 663629) (lf 140754200232120) (lf 14698111123)) (node (lf 6789194545579406164104) (lf 9224371956933029675210) (lf 3162383) (lf 6789194545579406164104)) (node (lf 66524279136281) (lf 125909316706469) (lf 3424627) (lf 66524279136281))) (node (node (lf 1220629) (lf 126457663250626) (lf 1144046262788341966) (lf 131956697071716)) (node (lf 4228128799) (lf 1744981) (lf 1711436586065690716) (lf 4228128799)) (node (lf 16040452263) (lf 6241820701) (lf 3522869) (lf 16040452263)) (node (lf 1116994424628740264) (lf 128108608643239) (lf 3506557) (lf 1116994424628740264))) (node (node (lf 954862087250813074) (lf 14027432139) (lf 8892402629997261095088) (lf 954862087250813074)) (node (lf 8191210140627843104918) (lf 14564253847) (lf 14093884496544365527102) (lf 8191210140627843104918)) (node (lf 1466515) (lf 1135028616360984732) (lf 3490133) (lf 1466515)) (node (lf 173731159187484) (lf 136905372803301) (lf 139648178307096) (lf 173731159187484))) (node (node (lf 84628054252200188107210760) (lf 6375989319) (lf 8121147495) (lf 84628054252200188107210760)) (node (lf 127005338443943) (lf 14564368537) (lf 141304291885296) (lf 127005338443943)) (node (lf 1396180759832100919) (lf 1585318752055656528) (lf 3359079) (lf 1396180759832100919)) (node (lf 17114325151) (lf 8389501029) (lf 138550545711156) (lf 17114325151)))) (node (node (node (lf 1433759) (lf 125908377247941) (lf 69826572574823) (lf 125358553464916)) (node (lf 4093878293) (lf 14027440332) (lf 1024123) (lf 4093878293)) (node (lf 8560118009301034107016) (lf 9224362949183415074970) (lf 3227925) (lf 8560118009301034107016)) (node (lf 66524279021593) (lf 130307497435301) (lf 3408249) (lf 66524279021593))) (node (node (lf 86321931657363) (lf 1477229061658427460) (lf 1657386792662171728) (lf 131956831289446)) (node (lf 6375596055) (lf 12544182333624451366932) (lf 141304224653533) (lf 6375596055)) (node (lf 20401496104) (lf 68725718556701) (lf 3178813) (lf 20401496104)) (node (lf 12819341467) (lf 131407143297191) (lf 3441023) (lf 12819341467))) (node (node (lf 30238650343447) (lf 14027432133) (lf 1007735) (lf 30238650343447)) (node (lf 10805821596) (lf 118761350283414) (lf 141304358887615) (lf 10805821596)) (node (lf 1387141674337476628) (lf 8523604047) (lf 3375457) (lf 1387141674337476628)) (node (lf 16980091053) (lf 1117024664621465828) (lf 116559507521576) (lf 16980091053))) (node (node (lf 7969714099905612644488) (lf 14027448519) (lf 7986798647) (lf 7969714099905612644488)) (node (lf 126455515512999) (lf 1794139) (lf 3416479) (lf 126455515512999)) (node (lf 105015777091751) (lf 15369789635) (lf 3539303) (lf 105015777091751)) (node (lf 13356277955) (lf 68726792429645) (lf 119858981978166) (lf 13356277955))))) (node (node (node (node (lf 2751668233) (lf 15235342531) (lf 139104396091565) (lf 138550679928886)) (node (lf 87421711769747) (lf 16040714443) (lf 206716306915384) (lf 87421711769747)) (node (lf 101716168335525) (lf 122610379350227) (lf 3383707) (lf 101716168335525)) (node (lf 855785096552431766) (lf 23891640421) (lf 3408241) (lf 855785096552431766))) (node (node (lf 10403094675) (lf 1630279) (lf 140203907735783) (lf 139652204838996)) (node (lf 10805813397) (lf 14295916739) (lf 17114833147) (lf 10805813397)) (node (lf 15906218149) (lf 8389369947) (lf 3457321) (lf 15906218149)) (node (lf 136901614297257) (lf 1062977070777794724) (lf 3187075) (lf 136901614297257))) (node (node (lf 117110136283283) (lf 120410282221763) (lf 132507192074417) (lf 138554572243056)) (node (lf 14966595743) (lf 990910679573217476) (lf 1153060609606779068) (lf 14966595743)) (node (lf 97318457409704) (lf 139103053766813) (lf 3375433) (lf 97318457409704)) (node (lf 1126004373065187482) (lf 1071983720075411622) (lf 116558433779736) (lf 1126004373065187482))) (node (node (lf 12282175639) (lf 15906611405) (lf 2056403) (lf 12282175639)) (node (lf 125906229469349) (lf 5973385241) (lf 1153061708313116862) (lf 125906229469349)) (node (lf 103915996881045) (lf 140202699612367) (lf 3514795) (lf 103915996881045)) (node (lf 1564735) (lf 7449976907) (lf 100067638165556) (lf 1564735)))) (node (node (node (lf 1376393) (lf 1613893) (lf 1135039063399366828) (lf 1867876)) (node (lf 10671579283) (lf 8781650092566125297862) (lf 136904835801273) (lf 10671579283)) (node (lf 128104447402121) (lf 121510733373595) (lf 3244301) (lf 128104447402121)) (node (lf 31339772813337) (lf 128108474425509) (lf 3506545) (lf 31339772813337))) (node (node (lf 12013756563) (lf 127007486173379) (lf 140203907735727) (lf 138553095848026)) (node (lf 14832345237) (lf 1728659) (lf 2089211) (lf 14832345237)) (node (lf 12819243183) (lf 68725718605853) (lf 3424565) (lf 12819243183)) (node (lf 136901614280857) (lf 196820501061702) (lf 3416479) (lf 136901614280857))) (node (node (lf 117110136348821) (lf 119860593516738) (lf 132506789224625) (lf 139654889193596)) (node (lf 12819095703) (lf 14564352199) (lf 14093884496544902529118) (lf 12819095703)) (node (lf 12148170899) (lf 995415378645057692) (lf 3391829) (lf 12148170899)) (node (lf 1548349) (lf 136905372803303) (lf 131951596797976) (lf 1548349))) (node (node (lf 819742003801809042) (lf 7449747535) (lf 1728691) (lf 819742003801809042)) (node (lf 125356406538405) (lf 729113) (lf 141304358969585) (lf 125356406538405)) (node (lf 846776247694688404) (lf 1144036915530023070) (lf 3457381) (lf 846776247694688404)) (node (lf 12819292319) (lf 7584194661) (lf 126455917625396) (lf 12819292319)))) (node (node (node (lf 1679533) (lf 117111747289283) (lf 7584211047) (lf 2064508)) (node (lf 981871590655615122) (lf 7583965261) (lf 136904768684216) (lf 981871590655615122)) (node (lf 8560081976655523119240) (lf 8191345281055680184474) (lf 3211535) (lf 8560081976655523119240)) (node (lf 31339638497305) (lf 130307766132933) (lf 3506547) (lf 31339638497305))) (node (node (lf 46732801155093) (lf 5436399685) (lf 1144046262788341934) (lf 136354743648356)) (node (lf 6375612447) (lf 46734814781461) (lf 1711436586065690684) (lf 6375612447)) (node (lf 16040583343) (lf 8389369933) (lf 3359031) (lf 16040583343)) (node (lf 1116994424628641944) (lf 131407277777095) (lf 3359103) (lf 1116994424628641944))) (node (node (lf 954862087519248530) (lf 13758980293) (lf 9445818464107209818288) (lf 954862087519248530)) (node (lf 1318945) (lf 14966907031) (lf 14093884494345342271550) (lf 1318945)) (node (lf 1482805) (lf 1826911) (lf 3359067) (lf 1482805)) (node (lf 12685058221) (lf 132506789388457) (lf 98967321215016) (lf 12685058221))) (node (node (lf 119307280507029) (lf 7449731143) (lf 8121147447) (lf 119307280507029)) (node (lf 127005875314855) (lf 16711884953) (lf 141304291852528) (lf 127005875314855)) (node (lf 11437512784544570728470) (lf 1585318752055656480) (lf 3408231) (lf 11437512784544570728470)) (node (lf 140200551833775) (lf 8389501005) (lf 139650057355316) (lf 140200551833775)))) (node (node (node (lf 1695903) (lf 116561924366530) (lf 69826572574799) (lf 126458065109076)) (node (lf 6241624093) (lf 16107839692) (lf 8389615707) (lf 6241624093)) (node (lf 11879686309) (lf 9224371956382669815962) (lf 3277079) (lf 11879686309)) (node (lf 101717107974313) (lf 1062977070778040516) (lf 3424633) (lf 101717107974313))) (node (node (lf 99516071190675) (lf 1477229061658427400) (lf 1657386792662171696) (lf 136354877866086)) (node (lf 6375858207) (lf 12544200349672429617172) (lf 141304224653501) (lf 6375858207)) (node (lf 97318524526761) (lf 121510733455565) (lf 3277117) (lf 97318524526761)) (node (lf 12685041819) (lf 1071984270166999238) (lf 3473791) (lf 12685041819))) (node (node (lf 152834129723415) (lf 14832771277) (lf 974931) (lf 152834129723415)) (node (lf 10805821592) (lf 122059885166742) (lf 141304358756543) (lf 10805821592)) (node (lf 169328549208084) (lf 8523603999) (lf 3408225) (lf 169328549208084)) (node (lf 16980091037) (lf 1080992019110461608) (lf 126455112319016) (lf 16980091037))) (node (node (lf 7969822186296669536392) (lf 14966989007) (lf 206716307161176) (lf 7969822186296669536392)) (node (lf 126456052383911) (lf 52233044189259) (lf 3449251) (lf 126456052383911)) (node (lf 105015642742935) (lf 15504007363) (lf 3391851) (lf 105015642742935)) (node (lf 13624713411) (lf 139104396091621) (lf 125356540198966) (lf 13624713411))))))
set_option maxRecDepth 524288 in
private def p2442715 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x422adc1e906be134a289c0110ab6144a3fac46f038d1fce24e87f187e212da30dc3270c351fbe1ec8496870f0e1c2c4458d8b1a12123f6c49b096d16362d1857b8b1a15ec3c947eb864e1d923f4c61f0842189a2b5c59d0b5e15ac3b947e7806a05723f2c0270142015a3f1c46508da07123f0c49f064e12d2287c50f002116b62d785ad096d1e5e0aa87968fbf0d8c27447dd855611c23edc50708fd1f6638f85768faf12c40e647d587b2124a3b3c43d0aeb1d9c2ba46e98d7a161a207c4030dd110362068017081d1f4e24e84b68fa303dc0c04411802a004c20847cf862a04a4051825b00311f3606780d30d2d1f2e2d88561067212e404c83768f930d2c1a480188f8f13bc24847c58532105c1f8843c8f8705b40b480ad00a50986130829c8e2b084c15082e30e2908e611c823706e91f0616887bf8db60f123ddc7bb09de129c3d887bd885e07cc27147bb894e0dac34347b985c61ede15087408f6b0f541d347b385460bcc16447b180461a241b684e48f5f0bcc24847ad819e0b7a104c3190636082412547ab83fe092a3d4c0ad0da1169e27c84e08a2b169c28a801a8aa70ae42a983888f4f13ac3c14789893a1e223d2c49b09691e8e27e85768aa316842a847a182a211c22b6c5a10ad91e7e102824a8a93134427e85ba8a8716842a4453b8a8614ea3cec001046201bc16f479b829611c23ccc05b02f11e5e01581c68e770004015873a8f031a9c26745798b4215e43c047958842133a3c9c47d07591e462cf84868f1f12d43c6c5b1070f16842b683868f171afc243478987ea12d23c3c3cb07811e1635384808f07129c270474f8e9e133a2c5c58d0b1508f614c823c8f030eac113877f85460b623bec3cd073d1dee3b286bf08fd1de61e4839e8acf076c0e545658ace159227ec4fd0b5a1d923bbc1cf03951d9624e87648eeb000404a873a8ee70fbc1c34771873e0edc106476f82a207c425781c48edb118425c476b82a207322c9c4fd0b26118a3b4c69b0b551d9e2dc85848a831504267476587e212d23b1c3cb09ea12423b0c1a901011d7e20b83aa8ebb0a6417683748eab00d43aa475b829a07123acc0670d691d5e33484808e431c8424041b5836a01340db4755841e0b2a39fc4a10e7d146628c801a8ea70b9423f475185c60a641ba46b188c60eb435885928a73168429c474f875a16f43a6c5a10af11d2e0ad87498d521a623a3c5910a991c6e38d84848e8b019c040474380020e023a0c21305711cfe20c84ce8e7b06b424946fb8df60e1a39dc24b063d14b625384ed098505660ac852d09fa16742434739870211c239bc4af09c51986330856c8e6b0a6421e473388ea11fa398c49d07ea12da397c3cf09e2124a396c3ef070919be337801a8a0f166c28385750e5710841d64729882a0eb2285c50b00211c9e01b815e89ff13fc297815c8e4b00dc15d472384260e12390c59d0e3f13f42b583868e3b0fd41c345918a0e1644231471b8b4a140c15d4719870a198e331856c8e2f084c38ac3850aa60ae2111c1ff04ae088a389c2a506311c4626384c506961b42387c02d00dd1c3607b811a8e17098412e839e8def08cc37b470984c6087a383c2ad04621c141df82df085610a403680228e0b08c4381c3bf078610ac07d47018856116237fc2f30c4d19c61a386708dfb109c1df46b585ea1ad237dc68508fd1be62de859f08fd152e2c6854a8def10a41df46f587da0e7a379c125003115062db85aa83d7006c0f5851b0b061502378c0e707ae0e82137c26d04dd0de614c83788a9f153c2d7855e8ddf07f411a442588f2109426746ed8346125a375c09503991ba620080188dcf16dc2b442bd857a1a62368c4050da11b9620e83aa8dc70dac370c43109c11b7e26786dd8b6e157236dc13300451b661e784908daf089c1d5453d83461252137c26f099d075629e81d48dab16bc29646d38b5e15aa368c40700311b3e2d285218ace14821d8c4210761167e27f859e8d9b107c26746cb83b6071a364c21d003114c60a581a30305149e29881050a03140429346c788c614ac2dc85908d8b102c00c46c3884e138a360c4b90d7f167435ec5af0b591aee17984968d730bcc24a46b78796125a35ac2a305b91ace25483188d6313f42bb46af86b2134a29ac36505bd141628285348adf16742aac5af0a5a057a281c5030aa90af615e85538ade16342a946ad8b5e153a355c1ad092d1aa633b85308d4f166c2dbc5b90b6d1a9622086a38b3e16842c446a186c60b7a34fc5a3090d15161e584908a3314642cc85448d071a0c296469d8296068c0c2469b8b7215d234cc2130711096e12c825a8d2f0a8c17982da8d2b0e8c1d0826508060062349c3a30742099410f469185161a32347c47309a11a3609b80228d1713bc270425b84b6130a344c1f503e6008a343c42d09da1382342c56b0d0716bc2ce46818b1a15ea33fc1f506da13a233ec0b1038d19ee04a83188cf3168c1c286778a0215ba33ac2e105b119ce1d2839f07b203aa338c345003119be28b84fb802213ec286466d882e0eb2335c1750b3614de2dc85368cd3166c28385750759199e124820c8ccb145c00d4663896a198627f85b08cbf0b7c32ec227075d196e03382dc8cb311d4240465781ee0f0a32ac6530bf219540c980e70bb519560c581690ca717e4328c1910bd1) (ReplayFast.packedGroup 6 0x8d2086c189021a060a46ec8dd08fd249e25084ce8ebf089c3af4925812a072a491c5b70f292486176847e923f11cc43e471987f21c6246ec8dd0b3924762de874d1025246e246811a92330dbc16d466387ea198a48bc09506392456080811689fb1f1419984fd0b0d0a5e14c843d052e1c8a38bc33305c6198e1098717070a11843314913840608822bac5750f2523ae10188ea922306640af490f809a0b22486c3db034e124a485c1db0eb524260c288cd0305240e0b68169015a240a483c14d02d224160eb81d90031240e09480189203055400148ff87a61aaa059c08d01651c8e1f7872291fb0a8c17982c691f7099c058801891f3053444f48f783ba131247ac4ab098e130c0ef86d091e715b41c448f187a203d41e04099852a0dd41bb8293013219ba477c37d00051a1624086850e59228e15288a30e2523b605880a5039123ae132822090f721ec2d148e9882e1cd2473c20f070923960528096911b09b444648e382d605bc0d680ec857b00dc15e483f80da060a2aac83f0aa915be2b78486857b084c15e48e18542164a46fc06d03112376369838891b70ccc3c748d98b3a235e369869891ab129c27684e491170f4c44540b7816a02dc26948d3850e092a468c4e9088a1392467c4a108f21342466c13301f9232e25384e29193076c0b748c7893a164a195c2a106560aea462c1f30389230e04981cc90bb0bd442e48c18956132245fc3d3092d118e2528462908f0bac4234749806e1d2245ec0fb078d20264578808817b11ec0f48177017a134a02ec47b03d201740bb47698ed2204a41fc83f0b2522ee15182cc91730d0445bc2a50599213619d84b48a7f1afc42641d3895e13a2008c0110a7e074a3bdc2ed0ef5229e00e88a68eaf11f40c98756916b11f420b86b0916711d43ab48b1885a0dac27048af8b461a0440948ad81a603340e447498e92057a455c2f7115306c424a40c3810601fc06180dc914f007c21c48a589fa157a2c8c5910b55228e142831c9143031c06e489f809a05aa0f1c1e103c60062379c4c509860e8405886f2913b07740ef87c900320994261489b8682131c26181dd03be22661328018912f079c0e348958542223e1918724900302940e547d990be0732351c43d0d4612021c3c0e707410a5e3698586846f0fe423c841d046e1f641d54237883a11e424d83f9046e133c2de85bf0ada162c4008384846f08dc1fc8386846f107423c849b07f210f414b8237070a15a433b85b70b66134425a84b7111e027c27d489386d610c42744891819201ba447c275111b02fc332488b81ee069c08c488985920b2c05886c8910f0e641cd8268910b0b7414486ee910708743bc488185420c1243fc1fd044121f639686e78dce1cfa43dc58b08791b1620486c490f30f3c24b422b85de08aa43bc5610f960a54285487583fe095c110487385ea0b22438c2a506820b22437c21f074921b603f8081014e0372435c2f7092d1d8603382f70ec12186430831490d30f241bd83ff0741219e144836e87e70a5c1f9843c90cb0334019486390be0c72430c0cd0639149606d801b0a49217e050802700a108ae003822b047d186e199861a90bb0a8c1654075817602d403a481f903e00ea14ac33705291ad617a806703061ad40a982c703fa000a42dc21b058d1a0e341848290b302d41bb426f86ba09ba42bc4a9098e1314205867090ab0dec41682310d25208617b882090a7054c001485186c2008a427c233004509be1378374909b0b94241484b883218d2424c4190c25211e10982be8483001c120484586f60f241d047cf8952131c26187cf0631210e14287aa90830494075483f856e0e22354c6a902bd0cc61988294907b183c1e5861090770a6417783748e4b0b9c39247558da61b541c4875502bd20e615182f5106f019c16d47818f021202192c325052b0a541ba483587460e7c09380ea8e171c2c14e483380ce060a36fc41d0dbe1d42418c4210b2620be2dd84ce905b0dec1e583be90570a9c10d820c90530dec1cf482788da060a412c3cf0925208e24a81a90b8920860d48494903f1474287481d81b6004429245d98bb606642f445d78bae064c0cc85e68baf175c0c885d890370b2c0fe82dc90330dac40bc36d0045205614482850419204e23c872a9017202c408c3f50c75203e3248643101b105c1f5480b870a18ea3cec3f507091dd61f883f50c69174617682ef0ba11c1e1bf83be8e0b1b2c1a982c68d970b2c05782c68b73053c15484708b5f01ac0c145a182da05ac09280ec8b330dfc383459786fe1c122cac2ad0f39160e2588774876311e41d8455989561b2a00dc583003500462c180108a3b166428e45098b321422288c5a10a21155e2d785588a3716e42ab44638b2e118a288c59508c5006e28d801a80231444008478f87f21e3a3b8c37f0ee11cee159873a8eeb0acc3ba455b88f6156a372c4790dc9202623984808d9705343654687894e1a1a403c49b0d1d19fe257867e8f57095c3d5480581620d54401c01703c90a06229828108b5200611b843c8ffb0dec37b47f7883210f22d6c2ab05b115ae2b5847e8b5307f41e1457f8b5a120a297c5a10a5d145e2d7857e8a1b126c3fd84230036145c2d4850d0ffa1fda2d6c5ad0b391ffe06681c68ffb0fdc00847fb86721fe60e884b88fef12dc25a81d1066e)) (q (ReplayFast.packedGroup 6 0x202e405864e944716f42b683850c1d286e18d8a170c32134c50d88f30b790c6e18d860908fa190a510c0d301961eac03f4a1d8eea287431c4a1f83f211ec3024a1d87de191a50dc633123a233a50bc49d142d175e2eb84809433179432685f70332190c326866b0c11285e250864e863711e423d8600862f0b94313407f862e119c18d405780fe02040538056942b105c3ab4a1386661872508c4210c65283e2ec8486941b11fc31f48dd83f223722f1c6390c82178c30381750be91be637c84d2941713dc261491f8c8e193c325891f0c71282630e86270c42247c3114a078c061f143004a058bea17cc2f885eb0ef70ccc3bd4685896a0ccc30546518be607e42f385f10bda19443424a0384ba087a4bec90512f91bf623283cf0df9280604187ef001d19ee159867a93ff11ac1bd82dd05b60a2449448c9829a2322451c2a511461eac18e468383f20b34163803505c21a0c0ae49fd87ae1ba24fdc14d128927e60a780028a0b0a6428249f788da05b24f8c37b13e127d6157806905bd27ce1bd843113e30f1c1df83cd01f527be15182f5121d27b627384e9094e13e24c8c37b079a0f0223bc2a3009a26420fcc47703f217e24dac5b10d351d0622f8740934f26e41e34475894e13b44d3447380c600ca1b5c0cd0ed507e62398475095e07e41b589b509be136c40b89bf86da0dac4ef80f9137e11b44de49bf81f226fa4efc153004603e44c049b5936a07c427149b583f20dac219881683f307e44da89e683f3274c4ef81f703f2213a4efc9d302a613a41de8980936b26d4274897f136e26ec4ef49b583ee07e426e884f00060dfc4da817f078d279e0f884e491ab23540fb88d50d0e279a4f5c4af039927a6079818893cf07e401149e585961b2c02849e3894e11c24f0c23110a5271e4e9836d138d11d623a8610936b008c11689b493bf26d400149b780da26da4e3c9c713a526fe4ee8981136e26fa4eec1f911bd11ce239861893b707b40f780228caf0dec32b49d984620f1a4ebc20d102a09324eac06b13710bc60978456820b0bc4082468d81a60a3434649d380d60abc16f49b3855e26ca4e8c45908a2048c0a349cb86da01b400e83bd1395273e2078454939b052c0cf87d0939726d416f82af000527260a5819f1355271e1b58022938b03e44e1c84f05bd1f7e25687de938310bc4d7411b8236046408f8148937f26e44dec3c7137708c400149b986fe000a3c5c6bd0fc11b3e3c587e080e7067400384870d9e01ca082c19d020926de2188433004526d640c82ad05bd26ce156800283a707c40e949b18f7a138c4d7c42d004526b60ed894102d6012436849ab81ee0612226c44d089204aa44cc7b311fa02b444c49a985e61dfa0cac5c5032a17e24d3c71113461314261834903c5269625584708e9f10843a749a3880a078a4d0c43309c5267e0e580cb012d26760ef899b83ba00624ccc4c70986077c3624997932a1c440ee87c8932b13b447a41b582d206d40b748e58396071406588e48cd711d433584808e8b06943a2499386860cfc00c499185ea0b2a4c7c04d015202ac44f846f0591263609280f093170694419493183c61314481c12702dd1ffe271885503111ba6073838707460994481469b86661e222b9c2b1003219c412383148ad306141e18931078114161f8876507131ba421e429384ee0b6c15182af00a509de012806e8453034c3ff41d584520a4c11f4175831a11f41c485690ae61a6c29b8505075a0ebc0ba817902b6057c13b80bb013a14540ea498988da0f0c3838987826a03ea4c2c01701e1260e4c1864f093e18c24c1c49b094618ba4c0c06b031125fe21984e88f3f0c6412c879e92fb02340e5497b894a164a4bcc095000525de24e88e092eb10b4270497380d2000a2a0c49b0f4a11ec2a0471988ba1c624b8c0f9078125be3c485b10ada1c724b6c5f1083217da4b5c01306a908f610982e3047925a612c824a92cf088c18f8315014a098c1aa4965882e0cf20c0c0f30301258e09b843892c312943584931819e1a4242ac13500451d260cb8748906311e441845af8796215221bc1530b5d10d6050801886a310d40108436869b0d3400a83509063128441848d985d2236240dc2a71035220e20088828d6b0a8c35a433185c60cc2467c421119d23c621588f08f7b12bc3de490b8956242a415c37d105523ae141893087230e444754891805622423b6c2e50666121c2ce86ad0d7a1db415c495f89521f724aec2a308e1256e05b809892b30d64193837492af0bdc0d784968d3f168c23f45018296019c0d08184820b001c08285010d3d255607583a48a4f001c293872692a7052c49589088d9b11cc1ae86cc8a7f0ccc3d284730a7d1fde14c858b0fed25461728486929f00dc0c7815c928f0f644a3494d86ba10924a5c2f500a125263d980250d2d251e17c81b1092d25162578470928719dc2d987889283076c26446a185561a8238dc4610e3524fe0a581a30b411aa60c686a8927b0004028493b86661e9249cc56d0d3124de1ac84ce926b12ac3d0493385561e82498c20504690cf61f7829686770cf425c42118676084415c492f8b3a1c7e1fa871e925b0f2c24946f585660254258831884f316f42dd85510d7a0ae425a820f0de909b613682790879195e1e6865691b3236423f492b82da00943e14929840e) (ReplayFast.packedGroup 6 0x45400c825d0f421ad4512c42b08ae263609683c68d6b1ad401141158406045401181c502a21ad607d8aa8821320f40ff82b109620c744308ac1021205345168a1709620d5c089820f07c20d840118143038a073c4828ab9157a097410b8457082a133c2de859f08fe0ba430e87310c4904560a0812a821328b441e81ff056212c418e88611582285c1ab8113041e0f841788109039e263455c8361004628d40a18457082a215426787810b7a16ec0c5859f0d7a045400686b5042e289425c873114251ad60e7820f044a1ad45634109841e2b0417883e1145a285c04684b106ae080c0898109003209741b089330046050c561845682130d5c0a2827f004607140958151021109fe13f828d08ad2b1e55e8ab9145a285c51b8ac58f0210843084109821204e4561c4150c2a28dc3c04ac1811a12c4158839b043200641b08023028204ac0df8a9a8eeb13bc3de472d942e2af40de872d099e292c23c87310c651cb62de85bb0ada1af43ba872c957f11e43a74abd8c761cc43274abb837a133a55cc64b0e6218da3b6c76d0f012ad651b84810b461a0455a81bd156f0eb43084ab58c862aac1d64ab38bb21e02551c6451546192a43bc51510ed2ac651b86130c2a0a6420c86a295530a2414683c6907b12c441e8979114520f612b8aa887070f541c1883d149a182a557c10902712ab632384190c9d2aae4248618952f2a5c3104aa9922e000a553c3f50c1d2a8610e8a548f3b053455047318f3a19843984aa5829a1f72551c49d0fe216c43a6866d0c212a8648281c4953f011c0014a9d8d3e242254dc38d08e12a661b184e4952f0ccc3234a9586661902549c16f02d206bc0294a8d8b5a1f7c14582348edb1084320876d0c3d2a2614482348fef0fc43fb4a158c92193432185e5142a182229ac2ab0a692a0e0a5819f02d129de0db85a094db28dc2404a678056000a531c0e302d1286e11b8612936b0a1c3d5494383f21e02405c2dd0d3f009400141bb837626d2178c64d101607e433b82ed0d3d088e31d864f1286202a0ddc56d0f39044e111826309620bc453382b103fe080c53281130736086c1ea83cb0f4228840dd8a6d03f506f620c84210c7906ee18d82b109620c840f386710032285c046831f14b60d5c26985c10aca182c3a88612822712c453382b114ca080c0fe81ff05e2088c1078a6305820d044c981bb1442281425887a1026e04cc1e384f507be06f40898494837b12c40f38a77143606f41ab831e8377088c531899309620bc453382b1040629940fe8a0507b604bc23884470375281642889a8888f053407742f18962088c1318a67056207fc0fe8a6515060e6c223867103ba215c53b802305e20a7c27b84dd951a137414742f194ce12c41588a6515060e6c11184470ce2077453b802303fa07fc1b082f0888f299c541821b073612c41588a65040607f40ff822304c6111c5024a77825e04aa510c2b109622a345104a0787e2184a502c2b109620c840f38355011a02bc058831f14aa2a441ab8a8d142e287c3bd8a0514ee134c2de85bf14ea167c2c58a0685e30ac4258831f037a04ac22782f0888f2a0c111826314ce07fc0fe84b10562299410d8a8906aa02340588447152305440e54a89856212c40f98a89004609fc547c31f014a0d52541ca67040607f41118a8314c60b041ee82b114ea0b62546c1f306ce008a510ca21063d2a2e2ff81910bd92a0e1118a630682299c0fe82c109620ac453285ad04061e84223c4f3150607ea178c44d02560bc4223828f00452a260f981f500460d9c216828e94db12c409781bb08e1299e53682a50962299c543c38d150b24042384a83804228d41784a6581a62992540c3630b5a1a4427045ad86c616b252ac14d14a929fe33881dd10ad06ee0dd812a94fb24140e54a7b85821c2253cc1930cd529de311864d0c8a134c36ec6dd0ea129d606983610db6008c09b83c694e7189c467861e94e302bc058816e947f067c51f4a6f80d6000a536c709044529ae16082d885e304dc1784a6990fe0b6229ec4f50a79299e11182630441299600f80cb0f560c7a531c22314c3098c1124a55920a05ba510c1c108e1088e111839b14aa288252fc5bd0b3e1d4a523c4b10cf6290418a4a21871a291c5108a5f03f529562588021025e28ac3d58917063a000c0de808d04322952142c023050a245a52fc38d1265245e25882b3122d24ce2588932946312c433d8a411461291e1b18a4694bb204c3204a5b8c9e189c32484fd0c85296616f82d905ee2242529c62314a6192a503ca2509020644503477b8c9e189c326877b0c91287e0fc8a1f0c99095e12b81ff043d295e2ec848094ab04ac00c4a538c7e13f43224a51808600ca527c3f10c91293627e86129497193c23c86409493233c3084a47895a0aac2388319062a00bc5204223844612c445180950382000c1018a45854a11c2521c1ed10a129060ff8002947f052c0b64a3d884217ba510c01f144128ee2108640947306ac0b54a3584ba0a7245ec3d31179088e258822314560c7404a81c1146a000a51bc6530c2928d6101847094670d9c518ca2b062928be31d86270c9e236c3244a2d83f218fc23c864c94570ac415980028e5b18e439686468eeb1dd425b4a2988f2187c2ef86330bde1d242e64a278c76189c32788110e2d28960fc87530c49))) (q (q (ReplayFast.packedGroup 6 0x7140468256890b03bc1d243518642090c18a433184b20d52183c00707c50a5607f8306827f04fc075407583ce0722039c8eb05bd001e30c835106ae285c1eb8a2d01de01cc19884770ba2181423b835708fe166c2d2859f0b6e14842b284cf09a6108c21086410bbe17343e58295033a001c03a866e866303bc51683d7142e0d441ab807302ae1814176847f0b3a166c2d2859f0d7a16dc2b284cf0842190430f87cb152a0cc400884b880e701cc30240bb83da008a039c66905561b9c32085df0bde066417684850f0216742cd85a50d7a16dc2b2850d09a61a9405d82c7059a0bd401a80730b991b9e2108ab28d4b0c8425c895b06ed19a62f186058e9e18fa2f1c2ed08fe16742cd85a50d7a16dc2b284cf09a628f421086410c3e143454a88588b5b03a452a439b812a0e6c33d458d82aa1baa2bac2ed0fb5111e12480028883092401143b7802e25aa1a8c3d701de0aac1a8867b062a0c6404682f1076e23bc1d243b781d20064123800286a30aac1eb82f1029a11c41be897907350bc630c8a2d05e218fc1a8881287370c7c12c8a7c871b21040e243838562000a178ca570b3616dc2ec8a490b461a0408a8611099a0eb212bc12503c904fe09281c882271a9c46740ef81de098c09f813b02260f2c17881be8227044c09d813f04ae12b427489b508620edc4bf80ef058229ec3bf870885830ac40118093063d095e07782570682098c11280ef04ae19c40ee813b0792178a12bc4b107060a9409f80ef04c6095c43f8a6a84af0e0c10d82a5150d04ee16080ef04c608941cd838d058204fc0778263022612c4373813b10de139412b82b109d62a3a1f2c4b108de0c340e6413b87ca03bc33886e7088e0e6c1c682c1027e098c089821f03fa12c40ee85ad1266257c17084e9029a1054095813b088207e431f847d0c0911062c68441141a0a6435244418cd2181414c8575088119a633489208b1b191431e8603146e16321c1c13f01de098c12b83828dcf12c41cd838d058204fc07782630dce21bc12b82b103fa1e8438cca59063d1b9e22380ef07ca1a1633881dd0bc713dc42b444d940e12d2223c4b107360b0409f80ef04c6095c10f82b1063e029400c83e503ba113442b43e5858203bc13184b104ae04fc1c1c21f05622a3a1a8c6810b46295c30a43078272008a178c87f13510b0607782c1054a04fc1318a6901de0b04152813f043612c41788979063d0bc647582d884470c7c0e68155148106fe1e58224827f04fc077830b0612098c08982f102f723b41aa413f81de0d0416081bf06c60d44184830706ae098c190820f070621fc48982dd08e213d424a817b044604fc13f860f08f6180c38c8606870703bc18483071536086c4804351837e03bc1858309060e098c089820f07aa0f6c1e78913044a0d0423887a1029a178c0e481cf0e62183a0dfc11301de0c2418581bf05e319c414bc1dd039106fe0778263037e0d54058830b0612044c0e441bf81de0d040df821b058207f418583090226083c0e6814d02a20a5c50e85ad05e2287c5584297822603bc184830b039a05440a68341058206fc10d81fd06ae083c2d681c9039e2b1c27983e4837f03bc089830b061206ee48081cc81df20f415881ff040605040778a46828312a4264831d037e11c2084ca1d0376191a077c363107a07fc15884b1063a02340a0835701de044c14b810906a212c41ab82030562285c1078a2f143a285c3d0813f0c1e09fc1c2847b0cee181c2d9868486a3080c1e587a114b60c6c13f85bd0e9a0e0c52e429783fe0ac4258886110a106ee31282970c7104fe50e8a228213080c0fe820f0436085c00c81bb07a604fc1a88109039e1cb20ddc3df08e206fc223812b026226320a0c0ef0962050427884c2828303bc1ea8141107a0ac42588203079e0f6c10789330c1606ec35ac14d08e106ee30781bb0bc5050641e81ff056212c418e808d042e006410180ef10c20f6c1ea81fd096228142388141037e111c09540ef907a03bc1588a4687cb080c0fe836106ca28d45128022852f106414b40ef907a12c40ff82b1063a03bc10184c9037e257a12ec4c9042e266a08ac4a1158903be1b1883d03fe080c25882b1063a21841ab8113041e03bc12e8115143a1ad450483e50eda273430c8a1f04fe297c373476d943a18643d08a1f04fe28dc3c286e68d6b12c410182b10d6a1e8450f46b5822a083c1ab891f143a285c3b681cf096e186435a85aa8edb023410b8019022a0f941078a1d142e044c30c83570eda1b9e31b86450dce0e123b6c4b106ae0d8401180f5027e04e40e2841502a21e040a68a36822b12c410182b10226086c1e682190f421e7450f877b06ae1db432586230c0a19141f8841902291db650f83570bae166c35ac5b704ff1cfc309425d81de0f74516883d03fe12c40778351142e0ac418e808d10c20d5c089820f043608641f183610032008c09f81090272073c48280f3154628dc3b68a5a81df13cc077411586661502084caaf025503be41e81ff040612c4158886103fa044c08483d101de05340e2890503ae09745128114832717e40c985da822b008c0a3827e81df04241e8883d03fe0ac4258831d10c22b04046811301de200c084883d056207fc2588861063a023456083d1022603bc1b08023085600640908a3508ad03be077820303fa) (ReplayFast.packedGroup 6 0x12b415583630cba10fc468842f00460d8c256866b819e032c334c073063d19860fc89208cbb12b41b184e08c0b018c00145df868212a40ed84c684770b24294885f1145001e003823b07b911ce152809502aa11ca2bac19102ed15561fd83370f4902a605380a902d508de31082370c4908ee11d861886630c7c0578330889f12a41a0871109861b443d480a3114622da1ccc6d30aa90d463a1815508e108ee30a800706a228b42278357047618cc1cc85e284770d5c11d82a5068223d422480ef0c220b1c170865c847724842ce823b11ae187a11dc3570475113e0038a2d0bbe001c1a88605145a15d4254867b089e0a9438983150f9e023443a8449058e22dc4a0894a8cbb11fc11dc23b0b3515d651685748c0b28b41a082ed08fe168c34086050c6628441d64605915e113a2f1c4a10f29113e46c861e86a3001c227863706a2192a239c04108e508561ae835f042a178c49c85b08bc7126c0e8866e889f001c516844f0bbf15d43194529854a0b1a289c1d701c605340b442e985d2182a227c6690b4624bc3408a5c889b0ba43ed43fd829a25f400c4351827a18fa10ac3fd042a198449d433b83c613220e8c1d10675085610a83fd070904f638f85771025001e2588006822b011c45b4007800e186203ac2f510bd001e09e80070d8a077c1a3808d022a0fb40de8a2d06a219142508299087a16142db807509a10d462508351073316f42cf892086a30d4455d835703ce1fd4359427586fa29ba030c061000509b613682750b121d341d8413b872e04ea1c5cabb0936185a09ec13d029a001c1c587dc86a306f4347413d800e0e2c4998007022a0fb41a883570c2a285c5168a370902166c2db827f0c9e04f42fb43518c2e18541558a17073211341908315048628b451b84810b3a145c1a881bd07d50e6651685b10b3e29b430a4115800e0e641eb8401022a103a178c14d0395045604682f1022a053453e411586ae28b430a81150c310bc604682f1029a29c4227448593261c4a227c2ab06310c4e1eb851303ce07c430a85d9090909f6125891681ff09f400380ff03e607d409c82850cf504e6223802281ff03bc1d28529029a09f4003875b120a04e42258269039a2414122809501260c4c3cd80fe8273001c0e680950126111c3de802281ff0f5c07f8023085e000c09c8247089e221a294c0ef074a09f41eb80eb000e049418384470d12144a290c1f50045111e2238a328a270d8c46844858c2219ac2fc44578616073221fc36712e909f600380ef074a09f455283d701d60f5c09283b7087e0c1c15284df03e607d4001847100460704124831e84fb03bc1d283d7000e09f40748485120a097c28981f303ea051c4d784568a2705340e6830b012627042734485829a072c186847084fb0f5c07583d7000e047c09283b7060e10fc0f981f50006008c216824908ae09f4415443f827e0c2c468438f94fe130a0ccc1dd0ce1001e0cc80070d0a282a11dc4a11245066600383d7033211b41be838f0476000c21f8003012a12140e681e701a6290c50c44858cf619c40ee8306847708ec30a443f928223241a0869f007e0bec4ff423b83320e3c236800707ae28b411d894103b62324190834102d200d4176818b090e166c2db843f06ae0c2c2ac81e714e61c6c269443f86fa11ac0018095007e0c7c0db88eb13a508ee0cc800707ae28b411d835702290c5e4ed81cc822b176408a423b86fa11b4235823b062e19ec0014317868a160c477423b803e00840018095063e23ac0e689d303f506660cc8007145a19341eb80ef074a0a5452b85a30d02190c075812510ae0c1c225844500060ac411d8815062d08ee11d81e713b6286218bc2490cba0a3a0ccc61507ae001c07783a5052a176451680eb024a0c1c0cc835702290c1e0aa8924852b25040748670833303bc00383a507ae03ac09288570896111400182ed033208ec507859b0b6e079c524423b81d6049408f81c5027e0544049829483330924116828e800f001c5168a17060e1934327813d0bee05340cc837d071e000c11d859d090211fc0c58317008e05b211dca4f0c921af428b8765101e0c841218916833328b4326813d0bee03bc1d280e71266285209ec6430c92105c527823b0d7a145c3b287f1101e027c12885130a5219b4340874d0b461624240843f033204f211dc5770b0e16741d5843d047611fa1a8ca4f0c921af428b876506a2203a183ca17000e28b418384850a420d5c3028a1706ae2aec2de859f071e0df40a681bd0f0211fc0c582e102da1a7c4ff452188d60e6c4774485860e03bc1d2800701ce0f8a1cdc14d07350c1e50b8007145a03bc183846b06fa12141ab8abb0b7a16fc2cf858b0bbe148423f82e10a9327fc34f82ca890b11b40de8a17145a1214322864b11de1bac33d81e706421522242c46d08d606f450b88ef012a1bac18f81e711d613442de859f0cea11fa183c307000e06f450b8a2d01de178c24281e709a216f42dd859f0d7a145c33486450c960fc43b282ab06a20faa334ca2d1241178e50b8a2d06ae2aec2de85bf0b3e162c2ef847f0a420b8415282c7074a03944c945df8c7e19143e2864a8a43285c1ab85e2890b0c1c00380ef090a11bc0aa83a501ca19a400185210bbd19a60a88a2d1569177e18c8315011a091c00c45219326294a242c485039a)) (q (ReplayFast.packedGroup 6 0x1844305829f006e0ccc30b40378c2e00dc2dd86bd0d36183a01bc49b0bf2183c2f4855b006e08542a8842510ed1f8e27887f48e5701541ed81a7092e046417083350c16185c27ec60f0666198a19ac4f11219046630c81190c210a7e17182ef0b8d0a1615582d905b623ac4d8411980aa0cd414283db101e003408c807380e616f43a6831b0e5501ce2f1835700aa0cd425882ab0e76201446781e70b1a1f8c14f82df00e6000c18f81fd011a0cc6207839e850b12c41558151034e24cc059837d000602540358437006607bc4ed828506c20cc202ac05509f928064778a01073712c4155839a89fb182c308861309fa185a14fc891053d25a618f8969063128061ab8140867b183c305833d0c251e563ca85fa853f01bc06781c8851f0d940114181862a0a3c1a2829e816705440f6818080ab182c02a80b3037a17924e9c4b1061626fe26081ca8f2b17fc30089650c051796309833d0c1d0a563ca85f08167190c31d89650c910156059805506fa11b414a82f7000617941a28857933a0c1a2f2c09505561bd448b836105a6092c019801500b1086607283a6816701541be84b10006025410c80b2897f000c03189fe8627025425882ab134601ac0f68033038e02b402c41978bc61842059c2ab05b20b6c1898283063d015630582ab134a055449a82950962015405982f7097e0d5c0cb44bf85561cec1a2899d10ae122441a8a41043e0c7c0fe8a58832f05042fb85e5032e1752059c05509620a541558935134a0554059821986ae18640a0c9230c21037e25881410992091c4ce40b38556000c16c82db137e07f41028065106a0c5418f8345068e26743f280dd10ae122c5004055855626940aa8935052a12c41ec84bf05ee015448089d30e760d9406f82190d8a077c0594219873e132410c899c93a70d1c33886c5139b03941d044bf87b20aac4d28155126a12c43f78491000606c402a89bf06ca037c03782dd03fa0e7c36284bf097a02ca4dfc2ab05b20b6c10289b191220c7a4d7c2ab05b223ac18a49ad825207924d1c15100ce06a4484499b8db606124cac219073d26360468354928312c44a049818c6a18cc27e863892fb059c0e54237846e187a4bac0150026104a4b5c01301d21a524adc3d9035a1ba23bdc14d120a241c0b580e90092006214ac14d09621dec0ed895b097a0d1c14a83071525256e437840908160ff23fac7f511e925061b481f509c924ee27586eb90ae1bac4ce40d981b20dda49cc3ef0879066625884c303321312498c4b101260c6440281ca846f08dc31347439436183a296c7430a591a6634c85f888b30444075445388b2098613084528de71d1c392433587aa1bca01cc039066a0aea26ec24909b921461b2885091b307dc46c492581a60daa46bc4ab11ad248e2508abe8b1b12c42c648d184622342357c1f90d5d226642c88989243054c4c04727831e1c9a26ec1f509b9088e2588222923f285c517452783ea28820cbc1970a4d23ee25785a68f03054c3c0425d89560972476c1f914ad175e0fc85d691b310cc4df46a383f21a8a390c1f90e41235e0a689ac8df7005c498457f83f21bea22bc1f90afd0f8625783e086130c2422b42c189620b023cec0170f3923461bf8a7485d712b454042bd85d60af2357c4a30d5d15ae0fc856a916f07e446c489b8952226a2bac1f90ae9178e23c85e287fb12c41fe4447895a111a14bc4ab052d0a1614286f4913304a444c4573895215ca44ec4ab1139221e07c884e8ea707e43a9448383f2120a23fc1f908fd12060fc84808a530d0429446eb89521baa183c4b1060d220e0ab8a3690df12ac4a0486b86f6220a42cc12911f5211e319861f107b0cf431e480f836221aa2f0c6350be2173c3a485e08edb1db431d46f389e212a442b83ff0de6130c1be8671024a04843da8a0308b51fd62548345068e19c436884c50fe304843eec45b05020a72379c4a90dd60ffc379411d81ce2a0a08cc0e7035a047408c814302011f6e08f845a8f9f12b400f88a709d2032c5328319063e0edc12c841304960df41cf466b8346124a21fc4ad09de139421f868b085e12b4155866b004508de11b861c8f8b009c0508052806f171401b88468e9f084c3a747a984ce097c22d479587de17b23c2c0010566234c18f478180d624223bdc4a910ae1bac0f1476d8bee17943a485d48eb70814001474f8e8e0ae23a1c9a3098d1cee1558319062a23ac52c473182660402396c647083a193a1c4c38909691c6e000806e8e13284431d46eb88120d1426146e781ce28fa352c96309c91a6620b87928bcf17ec2f387250b850e3e1458287041a000a189c02b0e760c7c12c8318827312b427c84e481ff001c1b18139000e19d400380ff095a0ffc1c740ff800e12b422480ff08d60df4189839b00050e3e276838e8cf7100c207808d0909111612c831e8273001c09c84ed095a2654338840711ed04e60038363000e12b446880070272192c31b84ad03e607d401184450cf6111a222c32112dd04e600381390ce90f860f889b08273001c1b183e1000e1114256867b0cfe1f7c0f9813887c3001c276832107c219842ce86bd0da6183c3c486990c490f8622480ef088a001c276833f13260d0c19083e1000e19fc0e986a508ee038c52a82c305251a960fc8a3709021a3e2ce86bd0c2e1a163c4860e8ceb) (q (ReplayFast.packedGroup 6 0x10ac0e580bb02c60f1436d858c82c70b5c168803302c6125a05dc17b100a09f202cc03701be055402c83b5137206fc1b080bb124106fe01b805901be26e404a846d0962072c0df873b0c3106fe0e7803701be0dec4dc83b307a611ac0aa8357096206fc0ed899d03ba090c48b825b09120b74031860b0bc20cf2121c671100908960fd81cc837f285c50e872a80b300dc06f837b06fe11b4235815506ae12c40df82890006025416b82d1039600cc2488497039e00d40b180ad09ea274c0c58059122e01cc1218619044a09fc2de828f09fe25b2147c4a104fe16f42dd851707d613fc14a42258e76189c2fb874b0c7506fe01b80df06fe05541b0828f0db608941e240df806e055406f8365079e042418781bf051f163400141bf879e0424000866682130a2414683be81bf04241588383006e042415883e502aa12c43d080df003a000c21d828f037e22f2147c4b1021205541f280df006e0ac40018743037f08144308345133a22b206fc037096205541588667000626ec46880df052e0724338828f1339037e01b830b0622037c1068265037d0a3e123831c821328ac01b828f0796055450b8a1d081a247c077810906ca00dc1e584b107ca008c160823115090b0601b84b107ca05541ab82c10b1a000c1068311039207340e78151096e111439dc47b0bf10b0611282c08e57185c22284b68ccf26ec33945eb87f2183a147c3e5006e1d0c147801d061e16344dd428f87ca0a3c0aa4583826204b41e044458b6216ac2b685b704fe189c32487230c750f961b08154871f1c8c2f541c1909618ea0aac4b1006e07041fe815508d626e412cc0950dea085418f824506a90856258809507ca1bd2104c805041205ee00a880282ab00dc0e083cf096228ac0aa84290cd20efc18f822f12f105560e083fd02f600dc1e7830f019e024c258838f063e055400182050a6907062588037038211ac1bf8003012a1bd418f8259042a0d561aa80b1060d085625881c108d600dc1bf8003012a0c7c37a825910ad07060bd81c1096228ac010801f0f4207ea0e0c4b1038211ac10a873b012a0f962228582871f12c435a8930838328ac01b817b044a070404980950db626f20e0c03709621ad40bd838f044a070418f831904b220141258a91040a0b04395438f838205ec01b830f0e8628ac04984b10d6a24c418f820512010c3e33986db0d220f020e0c03703821cec1a2830e838305ec0e08036844b04dc21d41c185620e0c1588225096226943d081c1063e000c102872b026e0b0609983c685630acc0aa89a4844b12c400182b1134a070418f82050e8505ee01b817b079e16344dc86f707fa163401b83cf0962000c158838f044a0814160831f085602341e08355025a099c12f8454871f12c418a831901261d6c339422587fa00dc1e784b107860efc00188550562024c35a88050391088e1178666842b26e401b417b806e0aac111858d13720854258896707ca000c4dd820d04b205ea111c03707ca0aac10a84b1068a2674111823305be1e5c4dc822484470d14111830f8b0626e2111c345055612c44af858312020e3c4dd8223061d0f9625882ab0dea0c644dc838f8f4226ec52c4225806e008400f84b1068a08941f2847102aa24041c7822f088206023a4c021003e0ac422083148e870f0c1df813508751cee01b86f513710c3e33883e5061e0832395c43b117917863b684190bc10c3e18782968ce70f0c42a83be842b12c401b837b07960aac499847102aa000c4dd83c3077e08544c480f5050e10ea334c28705060efa331c31f012a070447784708afb075c0e544fd860e000a08dc97513590406080811a887f1f140e543a38e8618421cdc1bd09a10c4e1d18127073d04660f7876a806f00dc1b1843f006e0c4c08c839b143a182c308871712ca191a1dbc8a70cfd0e6e4c0861c862712b41b184eb0f4e13944a081f112c61a441438214823300dc27e857d006e0d8c49d84ad0e760edc08c831311de0e6c40283068afb00dc1b184fd055612b449d83d9101e0a1400687cf0afa0084080811b091a1974143828b042915f62568363004607cc3ef84e510aa04c448d44fd855612b40f887a10b1a23ba210c9230c3d0c4e15584b108e2053407583a1027619ca08cc267082501ce03381a9133620ca02ac3db101d00de30c805507fa0c4c01b807302320aac258814d08e2185c500835108420d841b2892900de0b7417084fd0c15108615584b1023205342388421070114ee22d84510262051a210c20b040e08521cdc37d0736000a189c07300aa0ff417b81af092e0f5430b8a270c1e04f609e861082330aac258814d08e2268c0d1878112a6000c1be893f0f8a25f2039c61908420464305803700aa184418983d500e50466210805507fa24cc305803709620aac30b829f0666198c307837d0006046404a806b0cd1108601b82ab05ee268c18d86110bf2176c2f48421031a1e4c0a084258afa0d5c29d879905b50ff6278819911ea0d1c36843138b8a176c30787490bd104661b2836102a2008c1898002806f046402a83db0fc6289c02a83db0fc6046425882ab0e5600dc0a681ad101e11c450b83510f86038c1fe8381002a082c103805302d6073c30b821506ae109438cc5ab0b6e065a212c4b90fda0fd4509421585561c6201bc72b023201541ed87e3101e) (ReplayFast.packedGroup 6 0x115203bc363014201dc0df84ad012a1f7c272842d09f102561558363095a198c124809482730dec1e483be81430d8c155817f05b20b8409c8077037e02840c08415085a149c122418186c60aac0bf81bf027212b41a880770fbe23ec27080a1095a000c223824909ba0c7c14d898c82ff01dc0df82ab045a025209cc4ad01420aac03b836312ce06fc00f8139044602561b180a1095a0964001407786c606fc03b817f055612b40e98151050e02520bfc363055606fc03b828305b20b843508139095a05fc343823d00c623bc00186b50492060420a86530906168c34081f9156d0a0e15584ad05160a0c33187de82ff08cc4f9407786c601dc0df82ab095a07c40e984e5050e0c54260876e80ef05fc1b18077047b028425682fb050901de1b181bf0d0e05fc05082ab05da1e5423f85a30b36152c3408537048a0c1c0f3823d0d420b6402d807900ee15d421d81db029a05aa11ec3630d0e07e411383af04790c1e0df83630d0e05fc05082ed08fe168c34081f90fbe10541d68846848b187c3108417060d05fe0df8139095a224c11984310d4209144e3817f134d09161b181bf04661a8412284ad003e04e421c806f11221c3c4df86f488730aac11986a1003e018c21c423d8c7a08f43194527943a149c32387170c69149e50e847f0a43168c217c58b0e6906fe09c80a10a4206fc1b181390046024c25684e5055610ba222ca1d088a12d20dfc1bf004514162c8869a89ff039c1d344e983f2231a04ac471063e0254477445781ce06ac0b4444181ee264221dc651042617b221cc003014212b43a48a61044510be18c84c103910c1e31182990872187209cc139042b02840aa4139827218520b1c7230c1d04e60f98139085e1f7a09cc16303e60d8c09c416383e60d8c0b18151042a1634220416382c6115c21d81f303f2194c17284830b461a04183416386c612b40b1861088af0284305444f8d2a039400c43f387e619ba220c1df03ba15cc001443b829a076c10a43d1853218821dbc99d0991029e053807c85d70bac18f41f783ee27a2175c2830f3d0b0e45380cb09d1085625688c4840b0dec4a240ff8676078c48140ab8e161152050c0ab01420b0c325820506c612b417580ff076e0c844c9833f042a25bc31b43b7840a0a942568315063226bc475809305ea0b7c44889c103a50b0e1b18205054a12b41a086b3062a23ac4d782df05ea224425682a506820c5435981d303e2242c4da885f117102861e884ad029a2574050833f120a0d044c98363040a02ac17580ff076e08544898477050a0b0c52a816b01c606da1e8c0ab01420d0419f899306420d8c10284ad05d603fc1db83d10ca6085434283f58b62167c2404215854a19ec10a800306fa086c18943d181420d0430b43b783e20f42183c7290fbd0bae05582a5095a13e447d83b709ca07c44b1869105d60a1c16f82f51361085604a82150f0a0c7c13d845502420c1a1e8c4ad02a2074c0e6842f085a024c01140a186c6081415284ad062a0c6447580a105be00ac06484470045028610284ad054a0d8c18a88eb0632028421789af05be0bd43ef81f7112102860108363040a02ac25680a109f21a9427040a1804212b41528363062a1eac18c88b90a52028401381f31216252a1dac6790e650e0e44e84c686d3127422b420586c60a941b4837b07ea109c1e487df0dee0814187436987ea109c055843b06c60a942568163070619fc011823305be0b6417a859511220c642428321076a0cf41e883690d1e175a048c9690122000a1fac0ab08820d042568363089e23ec21883f488830a94256836306320c540b186f50126110400144b7832a120a102c01f040911ce2cf847e889f10cc2d344458d7e11fa21dc4ed089d10e61f7887b08fd088e1bf822300450fd601184f912810fae1f886a287cb0dec10d8a8486d318dc32583690f1a1e221dac003012a0c7c13d8283078a03ec0a2845502520c1a1c1c4ad02c6074c0f881510862230c01143698c6e0fd432540f581ea26421b3c56b0c1d02ae0558363135208c411982a5042a000a1aac48b01de226c206433d829a15f2102c4ad09d2032c4b4831f040a1c1a188c4ef10490b06213868a84fb1dcc30740ab86c626a417980ab054a12b40f887a1040e2a3206ec151061102ae13e84eb0c2e0d8c13e84eb09de26a417984ad050a26bc4758473064202ac47780030a4e1f7c20a85050c2502ae50e86110c260a6424e84170711029e06e80a701560b22159c8e7059509f6256827d003e00841b384e509c21a4450242b185f222a214bc1ad0a2509f613e82970872197214bc6750f5d0a3e1c880ee84fb197425681371531091625683670dc1090e0a78470844b1a4c41a80eb002e087a104c0f7034e15a43e8415580b205544a084eb037f024c0fa8369003e12c40e6814d041207220aac05906c606fc1128154815302a406e4225806e0f2c0df89b9037e00dc258805902c6008c02c84b1006e10c4515800304461e9c4b341bf806e12c402c81630566025437a8023063e10c412287a706a9058e0f9897e82ab016425880371372000c05d830f12fe008a05dc431045e0efa02cc4b1006e055406f837f00b2024c06981ba80b3016401b80df02aa0d844dc802303da277a02cc05907fa00dc1e780df06fe11b42358155096226e404a82250042))))) (q (q (q (ReplayFast.packedGroup 6 0xfb4228829106ea157c2ab827905421ebc0454279893e12e40e78305010a0534121c4af039508e63e382e109de01dc2d885510f5e183c30687b70c1508a6009835280d7010c05580e1034612cc265806b0452011c154860f154e1e242d8856d05e60aca114c3cf01c206b40d189b913761c0a10fc64f06b218ba070c0e10c16087c02180ab0e5e185c2a885b10d09087e02180ab10f20384170821f0426183a10fc2b9054203ee0aa860c81c30bcc43c40ab879e02ac37682f30156068c39780e081570f3c05581ad0d561cbc17980e182aa0a6a06ac37f01a902ae19080ab079e165c54f87b281ab07f438140ab80da0c8403b84ef0536129c296406d80da01ae1e789570086055414d89830c2e02ac31385d50c620b9c15080d500d612d206ac6270b62154412282b88157010c30785f90c16183423d82a10a09022e3c4861c80db053427884ab11ea076c26288010da101ae408864e8087010c0358231105901ae0358043088601b2035c043079e19ac39e859680d3160c3804043879e0dec001814f0dee0abc03580690ce6008c18788550b0602ac207804308a613bc045848d05aa05ac051803281170f3c021888712ae053c045889103b2070a045c2af00660b6c045836e80d30abc1e7837b0dee053c4ad896b003a01a40a380fb01c21c2c4e7406b879e0dec00182af07820f0c20a84270856213c034869d01c2103c1cf80d5041e01aa070c14f010e294206ac37b079e0e7c4ab80d5045221e206ac06905e60b4410f801501c2023c06a406b80d20dec15782430932053c0f387cd01a6032c25580df05b600cc170829b00d600d430c847b09a216f42a882bf0c1501ae14d85fb0c1217f4303806b054209e426a40fb80d20ef407d823913e901b61bd83cf073e10ac214838703fa008c1e180fb0b3201b411cc0d30a6108a64fc837b108a1bdc0b280030452008c2158583015508a6157806910ca0b6a10cc3db0d55043e4c1864f0e5a133a037c4b10e2501ae1ac85fc804b0bcc151802505920b2c1318221000207f440d806f00a3034416c402585e60a8c035835713521a5c01289e500a207f400a822080d700b430b806b0a5e16c429985650a5614dc2db861910be0bcc24b818b093617142fc80bd05de043c04cc0990971043e1518321064e23f4306887509620c72035c2f3092e062c01a815f0bd100b617982a3056213ac035880f0d56043c10c823906920d0426084bb005a11b41bf891305961a7c4058697046608a41b7402d85e60a8c238802d02120dbc06882dd04620884165802913c900b617982a313521a5c118802d0442279211cc21900d6203c15884eb05e6125c0d3810f001a1aac1a882a311fa1ecc43a843b04720a5c0fe82330442005400b8051129200a41b7801d0292045c1dd89a4852f0a8c16e82d901a20d8a11cc107130a088448985a8843301ac158810f04320dec10e821b04721ecc14b80e5008a006214bc21b06f60e843628045808a000a11cc7c9097a2732087c2f300d6125c0d3880f0562043c10c843904721ecc124c3af04ed08e644887c9098212ec25e80e5074211b40e5421980d60ac447e87c9097a0862087c06b101e0bcc3558497034e0bcc1948403087101ae15884eb06a20bcc15183d909160f4c035823900ce20e4124843905121b2c29488a106de1d843e6810f030d08e611c87c911fa1ecc025804108b6006211cc4eb06360bcc151844705b20d5c11c81bd032e16fc2c58613052e183a11cc6490c76190c14c841707de10f42c4858f0ada1d342b283850756083c11c84ad864223f2223c01709d60c6c179822710fe14a422386490c76190c14c841707560fbc3b34447863606f430784470942133c239c3590c19111e2de85bf0e9a162c1d5863d052f0a6449c406b87a60bcc03588fd06520a5c3e4406b87a60ac424583d90872100c223814b00d61f242608a6280d70ac424583d3087201ac0a587b3009e116c0f18a630031116e10b8002888f0a8c17983d907a610e4201845b05920d24223445b80d6014400a8447922624d221dc871068212a4431443985e60a8c21c42b185e60a8c3d7849505620f641e981ad034e0ca42018439910a1a5a201c2f305460d8c1d7c01f01a20eb637789a886c709dc03782c900020d24110435187b613c43d7432985460b2c4f2802500020c1e34b8a8905b90ade31d824511e5036619480d88537186c31783230c490a1e1e98492850b12ac2b3400780ee001a141c2b50dfd020e02781af05f2263c041413185020084098870b08a10a06140870b08b5096e0a6816b120e013c093801884930bd432d423d86f611c20ccc7910b79057623985bc80eb18540ae861700ea0d5c0cc8223832e16f42cf87530c15066603b861882bb185c0ae807709ee1baa0aec6130c2e088c03b84f709520d5c0cc83ed0492131c0ed84f7098e073c11e815d0c6e18ec0e08a8b04b312844a1415d943e0964311864d0be61cfc25088830b7a16ec2c9852f056e057212cc6530e410926254830b10b2072c0e488d11201091631382130c7508f630c8a1f10fa183a116c1cf0d05088e30b807580ee13dc25882a50682177c1c184c70a5222e44ce825b00ea0c7210ac3cd070d06fe0728694833b0fdc28741818bb606742e2417f87f6213203bc21500ed02864e589dc80ef01dc30a40958806) (ReplayFast.packedGroup 6 0x183c2fc86a90ee508ee1a082a5095208ea21ac4a903521e8414784968817102c03b842a876f087436283b68857128430c43f3893a0fca205c4a50c19077e10987c9081623da015c15103e2279c271828d114e1ffc3b781cd03be00ac04b44038aee1e4a15fc29f0e4a0ae415f85ca87fb0e8c30b43f3894a18ba08ac49f02290e3e2f8838f0bd90b5623e86b0850f184423c861884d711e41ac86de842712ac4cc41758b9a18ac44785ee82c712ac275826a829f11e436f41478296053c4dd815a82430dec0b14111850e004c088860f05aa0ad427881211042051a090c121079e184409083db022212cc30785db0bf217a4109817485ab0ff421a8287850e182a15ec5c705421722143c4f109560b54388412189560482140c3230e9d0486278812111e9051e2e285e9057a182a019c0330005048609084070f9219c42788013050e051a12fc4e301a61e0a0a3c01309e212440a382f70366124a0a3c1210da2029442c8a90824313c426184c5016204843f88018824313c400b834904be00e429d411189e20f541ff8281028e119424984c3098a02c4090801904c6097c3da81110a75051e14083d507fe0e8408f84f1028e1164249428187fe0f54278828107fe0f54278846509861ea43ee43c7810a070a15fc2130b8d056e15f83be828f056c1ff84f107aa25ac098c2810262051a1e1c37b0ef10ac615884c887770e54166439387ca20d21a6c9b304790cd602580b105910b564ce84f1069223d215bc233021226a2122c461054218b431788db0c5100e60aa834d002617a40aa834d007213c4306861302aa0c841a680390c160914275861908e60b52122c60b02aa0d3401c84eb09e20c840d882f70fde22fc15b839308e618c412282a105c6154a15bc155066a192415b85610ea10cd630684a3066a0eec23c8aba877718f41dd8632866b16f42e085510aca1d443dc86348197072c0e280cb03f500e60aa834d002600e4143c60b0f7622ac19a85e90c1a17e42e2861905422254251847b0e8d00e61438039034e17e201cc1551156182c01c83210faa183c1e3860d0786184a1e3c5cf07761722143c8ab050e182c01c8155069a004c1908173078e17a40b984350e4a140c21587250d5a157c3a843c78b9e172415087510aca0fca143c155069a0a1c0d8860b0072004c190860d0c2617a416ac5c505aa1d42135c6e30d121b8c27289a1102d00e6305835702aa0d3400984ab0642100c3c189e709ca105409b81f5004609ac2188687078e22ac01c84358542183201cc0390a0617a421a83f38b92170c1f985cc886b184430685f908fa1294379442b8c5a180c31e83f388fa118a01cc5e70bd21c9401c85c90b9e17341ad847d12f6161c1f944038c320f460aa8472878f0b84454829e85b30d64418410f821e1902062c2dd018a0b62159c3a1073e03a4364405186f608f42dc805085530aa41538002850b0f34142405180a20aca1c9c63b06b218a21a7c3d106e90abe4dd83c7055e1b6a159c46f13760b72157c0d30f590a161bd86e884cb10ac214802284b70684419415f88ce1dfc16d806380c626ea0adc3ff0de102760af815b013a207a0cfc19f0a261f24437412788820acc07b86570d22033c4f08184822b0a64193838881ff105c310405384ca0b1a009c01303b60534029843b055e269407f802b004e05ac24689fe81ff05341424013829a100c0ed84ab022a10fc02c814d03b612ac471801700260d3c07f4115824e014c1578059087613ac0a681db0956011c179802d0f9a24fc0fd81cb004200ac48c405980a610ec275805908a21bd448b88430229049e029814d03b612ac2ac80270f3a238a029c43b09e2100c0a681db088e21bc12d8393024e05ac2088052824f10ec1c9825b088e21bc278814d03b606b40768411152503b609380ec87270e4c0ed814d04b6100c255843e87270534223886f095623241c98003055a11c212dc43b08b6111c43781db095610d412d826511f910d60a681cb091a0a8c16382c904ca10d222dc44710de10ec0a681db002e004c205825b07ee1234152852912262692223c43b09d605340ed84ab08a2239221dc1db0956131c223843b00ee11461a08058888f076c25584c5098e099c1d7814d088e006417880270df5111e00980af11c510ee0ed84ab098e05344724403829a076c0d788f902d60554024803f07ef05340ed84ab07ed0fe626b845d09a90eee1dd875087ef267c48543c3864620ec1ddc54f0f710ebe0ed84ab098a131c36280a505e10e1e1fc87e086c70fdc3d243518f26133453c42e78b3a07e44bd414988fe167415084e88247048c0a442d78942156a16ac5610aa22252130c495092e0f6c27a41c98596098c3d941c3839211a40e1406980d2160c2158260818b0b5c068867280db03840d1806c80a3052c38789bb00a1020e17981af0106013406140a9835e052c3b08833018a02a2160c3d3029627244ea8208857f261c1e142b38cae08c407b892100050ac6131816f14e20b141a74297834e1fba148c6c1090109e6153821b059a21641d2423985461ecc165821d06a5022e416823106f60f2c2d78107044901ae045835700d612bc16040ab93a2114c14e8017028d01ae0358618811701ac30c80ab00860f3c03b823901161e24314408b879e010c05582390f8e0b8421384ef0fc2)) (q (ReplayFast.packedGroup 6 0x1e921bcc1e1059a087410d81e306f1054e15182f902a50e3e1ac8aba82130424223435b88f21842184c4970592062c3f342db87ea12d2167c4b106120734448869685070dec3d041bf93260d0c0df427787d21e4a122ca2b096228c4421831c84570e7c1898412807f0df401f420580820b2a043c973010d05c6026817082a701cc0a941f38d6e010c0d940d185460bcc4d482dd01a209da0e0c4370aed02be30880af116906c64ed81c4835b05544c1415388a220e43b086cb114104860d483f6814f11b41bf8a9f0b41022e2708849038210540a984e10382105411d808b014e0484496849d09e904860e0808b0d76102c2498aab00ee13ac14d8a1d024219dc2d9822a82430704270808b0d7606b430981210c1506b627081c1082a022c053823b05b62aaa053c46b077e0b3c24b408b936607cc27081c1082a06b4053837b01160f02053c1ad155606c403b81f30536029c2058a1d040a0e3c141860b048a0afa141c5510b6208ae25a8616840b0a6c2b886770a0616cc25a862f0bea174c44a8624835b2aac27081c1082a06b411d89f9040906b60d68aab00ee06c4309841b045613820f9caab09c2070420a823b0f5e07cc232846d06f6097c013869f0d2e137c0e6425f85460bcc3d9850f059507ce55582a309c2070420a823b05b5054e30c8153094e13ac3d382a704be1b8c3e041b189c2058c55540a78382212417b80a702a61862053c8490c32105427081b1001e06bc0e0823b0c26102c03b835b06f60f0404582a3014d070642481c1082a186427584a703e5070627083cb08820a0c27083cb088201dc0e08aad0e3a106427083cb088201dc556840d01de287433b85b30f4a0c8447e8a96888313841e5840b0c260d6e1ad860d070f0c9c30b435b8c1e1e3c30b422b8bb6287430b822b064e1832115c00f0752183c3068441070e0a6430585b10b6a020c2a185650b8a20ec115835b0a31138630984170c210a0e270807700b210340778155054a0a0c16344e180ee070419080770c920164327840b0f1d136e1e58828824f049c26d862d0eca136c318862d0fee16ca26dc61305c2049c30c8299114a2562093c2f302aa186a078c12701e109e61be846b0a9105c60b680e911120b2c0b5821b13f105b60b6827902e112f62588a4502a91276480820487771b0423f41d7816221641dd83a503ae1b221ddc27902da062c1dd86150c2e0a4624e81cf05210eee235827902da241442c801704c6222424783a684f311b413c89f883c31f240f0834b0f921b1407483bb02de11b44fc821b07490eee3e480e906961b1416284da856312ac0ef814d07761f241a084bd01d20ac40b784db88b60e921ddc14d0956077c154886f07fe1b1420484f7009e29541dd89e289b3005c204895485b712bc54240a78c0a0bdc2a286b706f60b6c1b684db09b21e1c11e808b0052029a0f9c4e109c607cc40c4529923a134213bc2770e36088416545278c221e8c34c44ad83ce070a180c517060220321d8c0310e710e161c285bb0aee0ec21c2c6d30d7a0e1425a820f0959144e25888a28a1f098c48945058342227a278c4ef0eea12bc274c8b10f6110be17981a903460ca2012c3db085e01540124113822611fa197c32f0ff10a46190829089cb11f4363894e89bb0be436c44d78366209226ac4270cfd133613287be8977023c0e1449988d2237a070c1a301c1025e04b88cd0a01125610788dc89231a9c35743cd94ce03240004191879a001a05ec191017911ce0fc8483058325dc2ce40f1858203c2093c1a7024d11be17988fe88c711c4230c37f153d015e17b805688bb29bc21c445b86fa2a7a21ac439059509860d3826087ef0be424b437993f205ba17fc35f016e0dda043c08700650b0e40682ff09690a9e27588ca80af01cc02b402b80ee00aa054c2a90151096e06682c2844b10d4003421f85da0de20ddc08f037508064d9880a812f052c12d4089854e216a001c0890005021e0438002811f023c001403d807a000a020c041000500fe01f8002805f00bc00140298052000a018c031000500060008096821f292c10f810e815f1834150860a81530894100883480fb012c17c807c808f02bc1a0804707ed015e03381a9001e1e04054805688b3003c041445180ce10e221bc18d0ea90abe38e863482a713ac24840df81be12c415b8a8504620312039c9b303520bdc41b865b04660abc069815308da01ca157c4371375054e17b865b046620dc06980730d22054c157444781a60c3a220c3230e2910fe24b805900ee12541ea84f4886b10441ef44038e3e100a217c2f304311046208815500b2103421f80ef00ee016450e840b085e23f419084b50b6216cc2d5874d0b1616dc21a864911d2190a21aca1d037a1cd431e83b18bc610d41d8443f80b2055403b843a885f016450e842e804f009c001443b89ea1eba217c05900ee193c525843b0c8e28ec39f842f0b7d10ee02c86470c8201dc3278a3b06ae26a411386e50e9a162439a443586ae089c4d4441182aa0bcc20843c584ca0f12048c4b1012110460aa88bf034e23fc08f83d300ee009208fc2f9036222fa078c3d3034e0034445870d023e03c20a3c46d028d0ede00a84110675016602c8154847708c438340598682044430980590bd212a4152802d05e623f43d985db047600d402583b7086a) (q (ReplayFast.packedGroup 6 0xdc3058157054a12c403985f90f42054c194820308b901ce2ed8611031a186423c8141084a204a02ec0370c1601541ed87c700ba183415284b304c203bc0398279037e0b1a077c037004a182a039c0370c16015410d83db101e00341208439096224040df899311220b3c1ca814500ca04cc08b405d896601541ed87c704c217e430c849b101e1714193835900ba065a02ac05500e6186205bc18b031a1fbc2ed407380ee1834309808b0121015630984b3006e182c26583fd09ea0a6415182f30f5e0f642ed80730bf2015416383210a4d015625983fd006e182c09d805480e71ae43d782f30996208c077842e80ab18340de86130c2201541f8847909362aec4188541060216ea02ac47906ae15e41614037829e01540398603016e18f423e803700ee1834150808b12c101ce0a7808b00e600da0a7c4f1006d03ee28d888081731ef427440b7816e00dc0858612816f00dc085808b00e701dc048860c80ab015401b807311b22062039c03700aa074c2188433136e008c4e589b313ba278416f405580aa022c01b80770c1a01cc31e809187e20452039ca4d00ab00dc27784af04a2032201bc619016e11e43088619056a01541e8803680ab015403980b9066602dc22f84b3056a06b414f80910b62154415f87410bd900de02a8073006e0f3c07d80b9066602dc22f84b3056a06b41bd8075053e053c10782b90a9a154428d85b10972073c0aa81ef0c1a0f1c182414f86f60f3c41a40fb8c32015405b835b01e301cc07840b98c32015401b80b708f2038430840b7856a03ec30c8359054201540b984b3056a06b419980b902a215342d584b9039e02dc2f481a302d600d417182ba816f0ccc30c85ab09660ad40d6855d0a9a0d6415088950ff60b8c108897706ee16ec05b881c817316dc28d84d3099e0c0c18280b904e607aa01bc055006e12cc15e826c806f0ccc15a80370b6a15940aa812785f2186201bc0550966049c01b84f51041049e25982b5035a0ccc15e8127012212cc3b140378c320ad401b860d06b20a8425981ad0666184c3a885610aa2053c0ba42f98c1a184c1ac875080ab0ad407d83110b7a154419c805505f10ce618d82f9862216f425982b5035a0be2188c61906b20c440cb431386360e2a188c31106260a84199805506720fb426d820f05c60ae219cc4b3056a06b4036c7e105f216c202ac31106f60f2c30c835905420ccc15a847b05c60ae4107839f07da1f842da85650ea2180c03685e700aa0262189c61906b20a8425982b5035a0ccc2a685510a3616c418183050f4a12e404281cf07ce12b41fc43118c320af430682a109660ad40d68333012216c42a8831108f61442188c7b90bfd0af615a815485030a7c2e385cb057a0a0217cc2a10a210a6e312829b0f7107060e08792821f000c01940ef841e0e5c077810f0c190bde3738908821713bc1e7842706221b6417b810b08ca1a2c458836d05a21332085c6f7078201a4229810b01550bde27784270db21b0c27382d10df908be11789f083eb12bc0fa81cc855b0df415689fa83ff0df40ff839e85df0dec1e5839285870fc424f85810b620b0a175c0a30799032625789e6814f05341e583d302aa12f4152828f08c2029c24782ca818311ac1f44081818203240404297866e0ce43374271883e1992136c1270a79090647e82410f65049615182f311fa1b2c1a940eb85ee0a5c007815300ad010e021884501d6049413681ef097509b61bd83d500e909460f8836b07c1092617987628483092421c410f85de09042a3854b0b6e158c4ac810e848f0aa41798191052e09141be821b0f360ca2122c85314de24220d7c26301a321fc068408385f206bc041422987de183a105c36f075906460c8821b085d064622e842e831f0a8c4394171882e15ea00bc017045105b60a5850481070aa40b8405181060a8c1798050825300b40d986ba819f08c441540ad809a06ac073816c803f087400f409986f620d203ac6f704ca25c4011406f80de128420e847904da133c2de85bb0e9a145c1d58271101901be250841d08f201d439f806f0b02145c2cf858708fe0dc421e406f80de02fc33284a1101a1da43f684b5013e094427d40758b7a16ec2df859f0d7a162c23f84b506e610f2037c4a1083a11e4294401f88020e9a003c4b10126001c0a681cd01a60cf42424007803e024c15284b1000e12cc1a0805910c201bc1228247124a01d4056899d080e1322003c093003a12c40038065854a214417589a8800f001c00f8093003a0a94258885100de0c7c175832104161e8400e885100ee285c29a877f00ca0b8430a84b70b3a1af430b8091954e12d200fc9010126007c152809101a61f5a003c4b1019e001c0dd821b06fa033c0038093096207340a68099015a121204cc4b10626064404c40ad854a12c44c98861059a22b4123899d015a0792067c093054a12c40678993090a21840698513059a06ec1238019015a22b2067c093054a12c4067821b120229940e640cf8962024c3e681cd08da053418983d9013304fc1d281290385001e258809301a6121415283f50132001c15280cf031d0fd625882a514c9063e2588535047a08c44804099803e0c4c1be8090810f11a4233808680bb0bbc0c785bd0b76170429c86bd0aca017404c43e986fa0812065c01d003e06c406543bf8bd6) (ReplayFast.packedGroup 6 0x4ec21f82cf00ca257419e8731025e0e5408b81b280a30bcc151800b060d009617982a30016009c53384348017015c02883ed00160dec02983cb09b6086c03581c312020a8c4d2806300060092035c2b70f9a0c3a012c2f3004e08e2005c05300a22a9c30b84ab00ae0fb4264834906961314012800705460bcc00582cb00d6122c0d7800f018501ae17982a30596097c11081fd02b5002e255805305460bcc02b805107da13241a480590016001c162806b040a01d4094406b85460dfc11889d70efd015e02883ed00a6015c5538617095626741a484c300d6122415188fd002e085c03ac20107662a12035c05100ae2a9c30b84ab07da014c4ce83490986001c2fc84eb0c3211ec205811101160164306800b06b2133c2de852f052a073c15182f30611015e02883ed001600941bd83cb10820e82028c40b000e17e402880630c1a015c045806b095612bc30b861908f600a2035c05100a6002c01282a905dd018e005802500a612c415282ee80af042c088802500a6014400783cb06f6002c00380990436240415182f3047a0adc0f980c500c6057c084836f018e033403e80c90d29014602883cf00a6015c30686bb000e009402883cf0b2e001c012800b0366014c035848d054a044448084fd040a12f40bd891280d7137426b405788160144088861700ae12d42d8856d0e3a183a02bc05102220e1a028c08b00a21b4c2c3808e80a30144306807700b2185c30c808b00a613d402b86b90f5e161c1aa86bd0c2623f419083be80a3022c02881630c2e1f842d885b30ada162c02bc735055d014600385f90c3211ec045840b06b2133c139861280530d643c5882e8017004c30b8053001601ac27a80290c1a029c3d7402980a6004c0058617000e01ac2fc861908f60d6413f82490b762a9c3c5400b895e001c0128053029a1164005805112ba118403a402580a611bc02b802900a60f4c3d782f30546001c27a802506f621ac37b80df11e21c14011821b07ca113c043c045010d00a602983d30f5e0a8c02b861700ee1834085808b005202a655380f0811f1cd4309407585e60a8c00b80d1059500a61bd805707a6014c08f84f5095e12741f280bb09b608ac3448267023600a202bc02d00a7182c01b861702c6001c2fc861908f6182c01b861702220554306861304fa0d6436e827e8057099c029401785e60722003c01702a212c401582a508e2015c00381a9034601d43ec825e80eb001c0d1801700ae06a40a884b100560a9423881ed00ca217c12f4057800e005c0a884b100560a94238837b0321001e02b8151002e12c401582a508e21aec14788fd000e081c1d98244800f00ac00b8007140a26a40f680dc80af005c01581a70d760f641ed83d30449010e1e680a30edd005e02181f1095e00ac0a88075002e0a9c02b87c9051a071c0ee88c50045005e03a804303e2054400b876f0162023c29883cd13d5023e05881e480eb010c257802b02a2257403a8a6f040623f203ac043095e00ac0a881f10a62060c0d487d90f65010e0218617095600ac0a8895d00ea0dfc15482f314de1a5c16e892510cd01d601582f30086185c015802d0086185c03a802b02220f7c09084ab005605444ae80130702080c19440758086185c0a8802b095625741bd80eb048d010e03a8619008618341ac8619015211e404786328153183430c84a3154e1e2c2dd84cf0e12023e30683270c321c643c44075808601d425980a900e501d601583d500860bcc376807380aa17a2021c02b00e60f2c047815100560f2c1bd886b02ea08240928075019e010c44c84ba811f12cc21d407381c212cc08a802b079e04840a882a305e60494039808f08ca09942148499077a0312092c3cf00561aec0f781ed02fa07d4011408f879e08ec015812105e60a8c0a8807308ca01d40478125024e0882092c02b024a049e0bd81c2822b2a9c306808b01e3045430940e1896600ac0d180e109ea1ae2064c257038502a61368616805700ac15e405789d60322015c40b00ae058c015405780ae044407881550c3202a44d98611126a0df4537824513fe123410983210c161834135861280af03c402b801302220554306840b04f200ac30c8a2906b22aec2e08565024e09f6191860a824f18643068359053e049c1a7427984f2182a078c155057a03c4015827c857f20640e942bd8c2e0aee01b860a84fb183430c83590842186430683590222022c2518611064611e426785c10aca049a13cc0370c2e02a4088808b0bc902a60a884ab00260dec1e58471041202a2015c4ab022213ac01542738b7a15b413e426188b60982095c145025509861668379043a0e7419d41bb82a21e841bf81bb14de27140c4406188b60e54550403f86f600fc03081a105ed094e0268a38845b08b4264424189da265a119c37b079201d2108c59d0b361af42db850d099d07d611983c4838f03340fa41bf920a08741d28167117506c60208a9f037106b60a881b1031b0bac0e640298552005410e82cd127a217c01481c682eb19a412641538b4a1594077826f03d5053e24d85610b621f2c1ba84b50972094c00841418b3a1af43e94133807e27da024c049007e1a52077c5a50aca166c2db82fe80e71f6416482cb04c60d4c052867c80bb0cdc1b14055806e182c179805509e2186402e860d06b2050202ec05d001e)))) (q (q (ReplayFast.packedGroup 6 0x28c4ce405f82f21c9c02f40fb86fa086c1cf40f387ae03ca07cc0910f4103ce07386f100c20e9a019c0b7006503c6257804d12ba018442e40eb813208f2054c0b701520df423840e1813212ac437814d08e202c4051837f003202dc19e40df8142026c0114041842e010206bc0d701bb08a430940d781ae004a06dc2a105cd035e27684a704a22352069c0e5025503460fc86f880df0fc403740818862020201fc37d007d032625581de818f0bf41a9400185fa0002062c2fd0499030e18e860c81770c5430640b98632183205bc9790c1902d619f860c81670d0c30640b1868e1832057c30b0c190236046860c8127024c30640a9861a1832053c3410c19028e1a2860c81430d94306409b86c2183204cc2ab0c190246152860c811f12a4306408b89621832016c3f10966105c0168299087a0244005861907520a1c2c285b7099e0d7c4a6829707110226259802d0ff501a62598444804300840344029893e00a2042c2fd0535005e4d9801681070f5c2274081804208ba032c1db00c900fe4fc803e80ff0c8c3dc407d89560e0a03dc4af048101d61bd8214801307f450140058bb201cc0c585e903361714002861100ce26cc03e400580e600140a885e9033617142ec8073131601d40f38080800b17a40cd85c50bb201cc0c5800502a202cc041898a800b002400282ed08fe166c2db807300fe185c46a807a80ff0024176847f0b3616dc03984b3002601ee2f18618801317a4176847f0b461a040cd85c503f201cc1ab80671366197a002c5e905da11fc2d18681033617140fc80730c26019c4d9800506ae1d7c16f400580e617a40cd85c50c26019c14c82ed08fe16942b285a30a960ea42ec818b043e1d7406b83210012089c475823f000a1d1403d82f505a21f9413e807f0c1900262f4861305da11fc2d28565043e1764081819b0b46152c3ae809b001202d42e280730102054403a400981b6148c284800903aa1492041c0d30512008a040c5d900e603cc03389b305be206442886610c321244306407d81ee26ac0c3846d10a608c44ec868d05bd01de18f860c80eb019c0d28184802f181400b4007800e06c2039c007146d01ae0038a7680cb001c1584063800e06d202dc00713d9016600385d080af001c0db4055800e06e2029c00709ed014600386448087001c279403d800e192a01cc00707c500de003863e804f001c1ee400f801e27ba012c007032a1852009c01303e205442578077004a0074013818901f207140e683b101460002013c039004b054403b81f1004a12bc01e4025804e20640a881f10306062407b818b002601dc30681d3004a2a9c3f085b10b3e12040184025804a1902018c0070c29009e0a881f1031212bc4d9847101fa0ee415f40138ede009c0a881f1095e07340518037031201dc02181f701ee096c009800100460a34145803105bd010e013803702a207c425781cd031201440218021112603f2028c151095e096c050867e8087001c0a881f1095e13e43ff402782a207c425781cd006e06240218051000e12bc05c8617006e010c051840f010a073c0a881f10306062403b8021003a04d409680f9000226cc0e98027049e0d5c029805508962a6c11a82dd05c2015c0d0890505f6075c1344057800e01dc306802d03721d6430d84b9077616ac07d862280ab115451a83a680a705841c64051895e03f4213813903a60a2449280228087028c207815103e2060c0c481f701ee043408383a7103226cc0e982df085a1bba01ec18d038900de0f88151095e00da01cc1f1095e01dc01081ac806f073403b8042805b0fcc03b8a16804b001c20a864b0306062c4594017807a00ca009c00709f21cda007c47704c62414129400b80ee1832003c00f0c1e001c00780130222185c55384f10c32102c1c2800b0c21001e00780130222185c01b800b000e13c42fc87e90c3e100c30e4013804a0bcc151808b002e002c00385f9005a185c00980390c2217a40e085da8073003c307402d801e00b403b8114805b003c00583a30c31009630580070016102c0aa860d0542022c2fc82d50c21005e0078017005a0094208860d0c2e022c0544025804a005c17982190bd1009600b802d0c2e002c02a40178c1600dc30b81110116003c0058017107a18ca00bc0370c2e00e4255801302aa003c20580070bf2005c27588ab098e073c2f4847d0c1a0a842728280802f055430682a105b21862007c017001e0554005840b000e17e408880af0c25005e30b82bb001f002c00382a305e6005c1be821b0d9601440418947106a0f54007802500b212ac0ef86c509d6122c1d286190636014c04087cd027d014e0058007081617a42fc800110da04fc02d81e7073616f429c80b702ed009604180250c2d014617980170546086c16586cb06fa001c49e86b5055a12c40288293102a0dba028c01704360df415182f30d960b2c49e86b50962004c04487cd00a61a5c066805080a71ad425886cb00260b2c003889100a30d4c01583a502ce070a012c00b00e5005e012890105e60a8c005800700a21a7c4b982cb0592005c1a180b10486082c01081fb0385005e15180510d3e005c00c85ad0546014434f80170032014c17982cb0c0a24040038057153612ac11c405785e604a411c405380a21814151869f001a0bcc16482cb004a240400580070962) (ReplayFast.packedGroup 6 0x5fa034c40b00d1023e00082368103102c0e8407f80020c4a03ec001152d01ee20586cc80ef102c13740438002010a01ec001007901d600085d280d7000431240658002193a031c0010c71017e0008a5c80b7102c1fd832d05b501563078481125e014e0008616808f0b044a840138002004a017c59d0816164a006c00d0bf5009e02c848280370a8c231400180620bb4000400d8c3e177407f8756800311fc000800b01b6009a000c03105da1864006800102ba014a000c00102a212ac1a6801a80030bb400d802f0b3a00340fc8001094a011c4708626808f003400d802f0b3616dc2ce86ad0002182c023805386b2065a023c2a100a6006c1ff83c3041e0c8c15c402f80a60ffc24184b70316001409088d70ef6098c08d400d85da00bc00d808f013205443d0837d016e011c04d800c808f016c26080a8805f1864029801b07fe00bc02380050906168c2cd86810b6e065c2fc8611012a0d442ed4047805e184400d814d03b619544578482805f023c029801b07fe21a41e4837b0786015404c80470ffa1eac01780a101be042413280f5015e04fa017c37b011e0ffc05d80770162028c017808301a5015602983ff079201d40a38046804f0004305401b8062000400d8627116e18ea00dc125003600042ce86ad0c1601fc307401b80360004111860f024a10ac000860b03f2014c2ce8055000a0e642f4401b86b207e4000801b0c161134308401b81320d7c1ae808f06ae07e4000860b05ca018c00285e9090616742cd8537004e1b5400d851f00bd009e01385f880c7014c02ac08f01c2076c02086d080a700c4330859b0b6e018c30c805503f2014c02d84a3071d018e000860b05ca04d202ac0530956018c109837b075e0194262899d04c60152032c05300c60ebc10986c501620bb430c84a3000a07e4241859b0b6e212449b406381ba0bb430c857f0c6a212c086405b842603f405886c480ab045c26c4047811e03aa020c08d05e1003604c8106800300c400686110002010400282ed0906168c34081f900f619b4309400d80820004002800d00aa0104023800c80ab0aa403d85e9094e0a0c24e821b00b608b2023c4a708120aa40058283093a086c04080c501a9010600680c900a6010430886610b461a044098618808300341e483ff01f612ac480834c801b00c430782ed001a01ec2b58612801b0aa4006401d8b7a167c25b400d8c3200c400680470002001400e8071056a17a417686610b3a169436a8565008100760238001000a07e400684a309560164241859b0b6e134c0f3806300ca1dac42f81730002001402c8483094607e42cd85b709a601ac0a884a303f2000400280590906166c2db84d303ce0b2400e82d30306062407b805480cb12ac000800d008e128c00280590906166c2db81f909a6079c03181730376019400e806b8642054a00ec1f90946000400284830b3616dc267801d142101960a884ab0fb1018e0028059090616940fc84a30b3616dc26784d30aca108c19285c50bf203640f4866e808f0d6400640278f4206ec1bf81ed03de29bc4e1401d892a0b32006c0310956029c00e82e100b20b2400682c6803b12ac053801d059a21d403e81110216014c3688026803b000402385e8801b012c00e800c808f00d400080050add0106192809c804f097405b401d8082267200ac2cd10ea030a000c1db00010036263812b0991000600081e106920054253800d08ee244c0a6895c801b00040f080150062016400e80d70019005600081e106920d2c3e480a7002a11dc11084ab029a032c19e4015802a000402c80310f92121c2cd85b7014e12ac3ce81e70d5e186200ec001004e07841a4801d0f91009e0238000803b053452a80e300d500060188129094e019426483ed000205b402c800d8afe183a000c12900ca129c23a83b7099205344f782a312ba00340938391004e22ec000801d01da018a00ec12302ca0402000c00b003a072c00083808247048c48a4129895600c44f7806500b20a8c00a84c70992014c1f681290da210142248443041e21d4110823b025e04b4085412f8c760ed4321412d86b206640cb4129854604b41664127872211841664015825e0d240948031024e0aa400a84a70296278c130847500b204d200ac031024e06040978349002a04a425581db033e04ac263413586ce184a097c0310252052c0c581e302da05ac0b4804f0032038c0c0412d809e04ae36880528197032c0004129804a049e0c581db11f1049633080308243064c018411f89460d644a1411b87ae13fa08bc37b0ef90456267888d09a1044605c8843018500de0168036821b1484330410b811a030a083c08b016e02e2081c3c90fb6211206ac37f046226cc106400790a6001c54e40c788ee086c4fc82a305ea11dc4878263018e029400b405782d605bc0738056819b1d64544883880b70324005834b06921304154849d0102086c34480c503861dc400080cd00b5034e1bd83c901aa0e7a04ac099099603f402983d7012a037c0a180af020602c405184c101a60062081c08b1182030c4ce81ff04aa240422a8137039902be05780b711820df44ca899c812b0f5c0458095011a02dc1be81ff073e020c13180ba812b0f5c05c80770162028c0ff824b11a6006413d81450129026e04d83168153022c0a880a9039503f60458213098a)) (q (ReplayFast.packedGroup 6 0x64c0068a070a7d00e6014800f0036019404381cf05da00b404d83f100f900a6007801b010201340008009031e21740c9803901660c8403080a107da01ea007c00f0082003c00d800b011e0ccc1728068801f006c032800f00120374028401b80b2019401e80550076004c0c9800b03f2023401440038036000a049c0f300050236078800281130474001405780ae000a000c001000501860308002810f115c0014085837e000a041c28500050206056800280ff116c001407b8566000a03bc6e7000501d619e800280e7295400140718a02000a037c92b000501b644f800280d7241c001404f809e000a026c04d000501960a6800280c703a4001405f81ce000a02ec1a100050166001803b001600f40a680f1009500f6001803d0076018c257800b029a19842ce86ad00b2021201ec00300762a9c257800b029a00f402cc04d031e2174287895c80a3000c026814d001e063c0c9832101410106553803c8077014c30c800300760144000804a8077000c0a6805100aa01641bd83c912d600ec001808b081e076402040598006053402880550116026401f86110326202201fc003007e1e8202ac0030356039c099801080a3014c022802185da2a9c0104045808a005e001804d00a211fc2ce86bd002d014600180910116053417082c9059602d44898470802f013400b818e80970bb40a4860a8093000c0a6800e808b0bb4021c47f0b3a1af4342871f142500f60fc806d0c150086010847e805b050423f402b80061b9c154845b043a00ac016400f801e000a01dc043026100de17686ce802327f40014007800e0042017c00301ce1b9c024829e805b000c15983a501ce00e200bc3210d09002604b8002800f055c001c031000617a2002c37b000d000e02980030c260014240859d0d7a00b401780170bf2001400184810b3a1af4309802d0c1600242cd85370b6e07e40058619013a00ea00bc0050006184c240859d0d7a00b400b802f84fa1d9200bc0050116054402a80eb002d00b600284810b3a1af401680030fd6184a016c00500aa005c00184810b3a184c35e859b0a6e16dc00580450c3200bc2fc4017806e18440018613002e17e4039865902e2168a00bc013002d009e308806f0c25008e4098610802f00dc02985e9002e000c30c80050902166c2db807f0b3a1af41af8022802f014c00180170bde00b42f84017800a012c013859b0b6e186400b880704b202fc00280270b3616dc2ce86bd0047008c01e404b8c320a1c03380050902168c34080170c22047c12c809906ae1b5c16f403d8006184a01bc03d000600dc028404581160dec07c403b84e202ec1f5402f813a008e044807b0cca155427d4017800606f2004c095010213ea001c031000a005c01880c3000600ec1e484270bd2002c11d802f00b2120c2ce86ad001201d444a806b05461272004c6bd01860f24001842704760dec37b813900161f8425784d512020fb4011895d0b06002201dc053005e000c009800b00b2120c2ce85a30d7a1a043f085f904ee1842017c0530006002c025802f00e2000c2f4800b056a23b42ce86bd0daa1f84058819d0a3a00ec48885da805f000c00580c3008a00a41eb802e808b000c00580450097182c1748472808b030c1eb8003005f0a8c17a80c1043a086c065804b066a063c0528901048500a603582a1005e2542010c78b0b3900760f7883e80130f2422a80090785000e001801783f200c2003c099011611c2001c031000e000c02982ed002d000e30c80530186000c435800700860f241bd86f700420a7400e80ab082a00a41f681030a7500761e482a910d60dec04186f711e2031401180cf1202021c11e40078c32014c00182ed0906030c003801d0465001e2f480070bf1007604580930231005e241859d002e25dc3134017864e167c1ac80a70152053a001c0310c32000c17684830b461a04305805f090617a4199859b0b6e16942b28077014e292400381ea8007000c01840078b3a166c35e85b70112005a001c6190006030c24080530b3616dc2ce86bd008a001c283801d0bdd01162cd85b70b3a1af41ac8327124e28f428682ed014d001e0a882a301161e841be8275000e00ca00ec0890c02005e02e80bd0a15000e069800300ca19842d1868100bd000e30c80c30086011404682a300060fb420780d106b21e2c2dd81968007087410d890105460f5c3ee8145003203440018359002e065c02c801c811b0a8c1eb80c100b212dc2cd85b7032e0d5c1ac808b0146103c04680b30171028e04580fb074e240407280c6808b186406183d700860334241859d0d7a0a8c051821d043601141f6840f0fc20342022c15105460f5c3ee8a6f028a0064022810e81470f5c0608151019a120c2cd85b70b3a1af40b980a307da103c1b487e1011a29240e7808b112d028e241859b0b6e03ec1cf83a708ca039406386af064e028a066c2a305c2016432d80cd03fa0302069c5ef0bee22bc33040d1811a022c0598110819712fc04140c7816e031c064c0b3016a0062063c059117600d43bb815881830a8c17a80c10d960cc2061c055006102f616b850d124e0d7428a40bb88160452036c40b00d9000600080c68163102c19740af88160342054c40b0421029e20580ee810b000404240a38816054a050c40b05b5027620580bc8137102c1dd40958816) (q (ReplayFast.packedGroup 4 0x9400284af000601944ae82a300c201fc166829100ad0016029800300020194002818b0012001c00286190c22009c001818b00ca00040c0805f00de009400883d7104e00bc0f38112800f00140c5800300020194003800981060602003c007000a062c00180010302009402f8077011201ac027807f039e087401583a505c20032003c005000600040078180800b001c0258004800f001400180090902167435e80070c25002600780010b8a04142ed400780b61fcc0038764800b000c00480650009003e02f83d70126007c207804f00e5002630c84810b461a04011400380a60004001829f0085000e010800900ca022c007800306fe02dc00a4007813e001a004caa7001200040098025006e002a004c60f027a1862000c0530002012c0048065011603ac02240018032000400b4019802e007402481930902167435e87e10036037200bc04d0012024400b837b00320b34014821d073a01ca00cc0b5016601cc031801880530244026806505920b34042821b00da01e40194015811601d4064809100290076004805d00ca01c44198067003a221c0f381f113660b7c30c82ed06ae02ba007c06501160244238400d87da00b2004c01b03f200a401c800f0012064c023800c801300e4004400f807200a4007801b0016022c04c8619007e) (ReplayFast.packedGroup 1 0xc40298001000a004c01280070016000c032829f09061674356800900ae00d4195860a80130004003829f039e001400583270135001e00280130002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2442715 : (runProg 6 (evenMask 217) (s2442715,get4 s2442715 0) p2442715).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h17 h21 h32 h48 h52 h53 h58 h64 h96 h100 h107 h112 h122 h123
  have u17 := posOk (f:=f) (i:=17) ((cell (p:=z) (x:=16) (s:=0) (by decide) (by decide)).mpr h17)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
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
  have u43 := (R u107 Z2170 107)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u93 := (R (R (R Z4077 u29 29) u32 32) u96 96)
  have u36 := (R (R (R Z4090 u32 32) u96 96) u100 100)
  have good : Claims4 f s2442715 := ⟨⟨⟨⟨⟨(R u65 Z32 65),(R u65 Z1675 65),Z2791,Z4071⟩,⟨Z578,(R u71 Z1994 71),(R (R (R Z3074 u52 52) u58 58) u64 64),Z578⟩,⟨(R (R Z950 u67 67) u81 81),Z2281,Z3335,(R (R Z950 u67 67) u81 81)⟩,⟨(R Z1370 u123 123),(R (R Z2537 u81 81) u117 117),Z3805,(R Z1370 u123 123)⟩⟩,⟨⟨(R u71 Z313 71),(R (R Z1742 u66 66) u100 100),(R u53 Z2817 53),Z4119⟩,⟨(R u70 Z664 70),(R u57 Z2070 57),(R u57 (R u53 Z3116 53) 57),(R u70 Z664 70)⟩,⟨(R u70 Z1097 70),Z2329,Z3437,(R u70 Z1097 70)⟩,⟨Z1404,(R Z2589 u122 122),Z3861,Z1404⟩⟩,⟨⟨Z451,(R (R u36 Z1825 36) u52 52),(R (R Z2884 u52 52) u64 64),Z4156⟩,⟨(R u71 Z714 71),Z2154,Z3200,(R u71 Z714 71)⟩,⟨Z1193,Z2361,Z3610,Z1193⟩,⟨(R u93 Z1466 93),(R Z2642 u123 123),Z3885,(R u93 Z1466 93)⟩⟩,⟨⟨Z503,(R u70 Z1947 70),(R u57 Z2924 57),Z503⟩,⟨(R (R (R Z791 u72 72) u96 96) u112 112),Z2223,(R Z3258 u123 123),(R (R (R Z791 u72 72) u96 96) u112 112)⟩,⟨Z1306,(R u107 Z2419 107),Z3760,Z1306⟩,⟨Z1525,(R Z2697 u100 100),Z4044,Z1525⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R u65 Z1684 65),Z2796,Z4076⟩,⟨(R u93 Z612 93),(R u71 Z2002 71),Z3095,(R u93 Z612 93)⟩,⟨Z981,Z2305,Z3353,Z981⟩,⟨(R Z1374 u123 123),(R (R (R (R Z2565 u18 18) u49 49) u52 52) u58 58),Z3828,(R Z1374 u123 123)⟩⟩,⟨⟨(R u65 Z402 65),(R u36 Z1752 36),Z2838,Z4133⟩,⟨(R u70 Z673 70),(R u121 Z2100 121),(R u121 Z3137 121),(R u70 Z673 70)⟩,⟨(R u70 Z1103 70),(R u48 Z2333 48),Z3550,(R u70 Z1103 70)⟩,⟨Z1411,Z2594,Z3868,Z1411⟩⟩,⟨⟨Z459,Z1889,Z2896,Z4164⟩,⟨(R u71 Z723 71),(R Z2166 u122 122),(R Z3209 u122 122),(R u71 Z723 71)⟩,⟨(R (R Z1213 u72 72) u96 96),Z2372,Z3654,(R (R Z1213 u72 72) u96 96)⟩,⟨(R u93 (R Z1478 u85 85) 93),Z2674,Z4023,(R u93 (R Z1478 u85 85) 93)⟩⟩,⟨⟨(R u107 Z513 107),Z1952,(R u121 Z2941 121),(R u107 Z513 107)⟩,⟨Z889,(R u36 Z2237 36),(R Z3263 u123 123),Z889⟩,⟨(R Z1317 u122 122),Z2424,Z3775,(R Z1317 u122 122)⟩,⟨Z1553,(R u53 (R u21 Z2704 21) 53),(R (R Z4050 u32 32) u96 96),Z1553⟩⟩⟩,⟨⟨⟨(R (R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8) u22 22),(R u36 Z1704 36),(R Z2802 u117 117),(R (R Z4096 u32 32) u96 96)⟩,⟨Z619,Z2011,(R (R Z3099 u122 122) u123 123),Z619⟩,⟨Z988,Z2317,Z3376,Z988⟩,⟨Z1379,Z2573,Z3833,Z1379⟩⟩,⟨⟨(R u65 Z412 65),(R u107 Z1786 107),Z2849,Z4139⟩,⟨(R u70 Z679 70),(R u121 Z2107 121),(R u121 (R u93 Z3150 93) 121),(R u70 Z679 70)⟩,⟨(R u71 Z1146 71),(R u48 Z2340 48),Z3568,(R u71 Z1146 71)⟩,⟨Z1421,(R (R Z2620 u19 19) u49 49),Z3876,Z1421⟩⟩,⟨⟨(R Z468 u66 66),(R u6 Z1914 6),Z2906,(R Z468 u66 66)⟩,⟨(R u71 Z730 71),(R u107 Z2201 107),(R Z3233 u64 64),(R u71 Z730 71)⟩,⟨(R u121 (R u93 Z1255 93) 121),(R Z2378 u112 112),Z3710,(R u121 (R u93 Z1255 93) 121)⟩,⟨Z1500,Z2680,Z4029,Z1500⟩⟩,⟨⟨Z527,(R u7 Z1971 7),(R (R (R u121 Z2945 121) u122 122) u123 123),Z527⟩,⟨(R (R Z896 u66 66) u81 81),(R u36 Z2243 36),Z3301,(R (R Z896 u66 66) u81 81)⟩,⟨(R Z1321 u122 122),(R u48 Z2440 48),Z3782,(R Z1321 u122 122)⟩,⟨(R u93 Z1573 93),(R u53 Z2755 53),Z4059,(R u93 Z1573 93)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1725,(R u53 Z2808 53),(R (R Z4101 u32 32) u96 96)⟩,⟨(R u6 Z647 6),(R u48 (R u36 Z2028 36) 48),Z3105,(R u6 Z647 6)⟩,⟨Z1001,Z2325,Z3385,Z1001⟩,⟨Z1390,Z2580,Z3854,Z1390⟩⟩,⟨⟨Z440,(R u36 Z1801 36),(R Z2855 u117 117),Z4151⟩,⟨(R u7 Z700 7),(R Z2138 u58 58),(R (R Z3181 u58 58) u64 64),(R u7 Z700 7)⟩,⟨(R Z1158 u85 85),(R u48 Z2345 48),Z3575,(R Z1158 u85 85)⟩,⟨(R Z1427 u96 96),Z2633,Z3881,(R Z1427 u96 96)⟩⟩,⟨⟨(R Z473 u66 66),(R u70 Z1940 70),Z2910,(R Z473 u66 66)⟩,⟨(R u48 Z752 48),(R (R u107 Z2217 107) u123 123),Z3240,(R u48 Z752 48)⟩,⟨(R (R Z1290 u18 18) u25 25),(R u48 Z2385 48),Z3735,(R (R Z1290 u18 18) u25 25)⟩,⟨(R u93 Z1513 93),Z2688,Z4033,(R u93 Z1513 93)⟩⟩,⟨⟨Z563,(R u7 Z1978 7),(R u57 Z3010 57),Z563⟩,⟨Z942,Z2265,(R (R Z3316 u96 96) u112 112),Z942⟩,⟨(R (R Z1346 u19 19) u25 25),(R (R u48 Z2460 48) u64 64),Z3787,(R (R Z1346 u19 19) u25 25)⟩,⟨Z1579,Z2764,(R (R Z4064 u32 32) u96 96),Z1579⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81),(R u65 Z1676 65),Z2792,Z4073⟩,⟨Z579,(R u71 Z1997 71),(R (R Z3075 u58 58) u64 64),Z579⟩,⟨Z951,Z2297,Z3337,Z951⟩,⟨(R Z1371 u123 123),Z2541,Z3823,(R Z1371 u123 123)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R Z1744 u66 66),(R u53 Z2820 53),Z4120⟩,⟨(R u70 Z667 70),(R u121 (R u107 Z2093 107) 121),(R u57 Z3117 57),(R u70 Z667 70)⟩,⟨(R u70 Z1099 70),(R u48 Z2330 48),Z3471,(R u70 Z1099 70)⟩,⟨Z1405,(R Z2591 u122 122),Z3862,Z1405⟩⟩,⟨⟨Z453,Z1852,Z2887,Z4157⟩,⟨(R u71 Z717 71),Z2156,(R Z3205 u122 122),(R u71 Z717 71)⟩,⟨Z1196,Z2362,Z3620,Z1196⟩,⟨(R u93 (R Z1475 u85 85) 93),(R Z2644 u123 123),Z4017,(R u93 (R Z1475 u85 85) 93)⟩⟩,⟨⟨(R u107 Z504 107),(R u70 Z1949 70),(R (R u57 (R (R Z2929 u25 25) u49 49) 57) u58 58),(R u107 Z504 107)⟩,⟨Z882,(R u48 (R u36 Z2234 36) 48),(R Z3259 u123 123),Z882⟩,⟨Z1307,(R u107 Z2420 107),Z3761,Z1307⟩,⟨Z1526,(R Z2698 u100 100),Z4046,Z1526⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u65 Z1685 65),Z2797,(R (R Z4091 u32 32) u96 96)⟩,⟨Z613,(R u71 Z2003 71),Z3096,Z613⟩,⟨Z982,Z2306,Z3372,Z982⟩,⟨Z1375,Z2568,Z3829,Z1375⟩⟩,⟨⟨(R u65 Z405 65),(R (R (R Z1772 u3 3) u33 33) u43 43),Z2839,Z4134⟩,⟨(R u70 Z674 70),(R u121 (R u107 Z2102 107) 121),(R u121 (R u93 Z3138 93) 121),(R u70 Z674 70)⟩,⟨(R Z1105 u85 85),Z2335,Z3563,(R Z1105 u85 85)⟩,⟨Z1415,(R (R Z2615 u49 49) u52 52),Z3873,Z1415⟩⟩,⟨⟨Z460,(R (R Z1901 u69 69) u117 117),Z2902,Z4165⟩,⟨(R u71 Z726 71),(R Z2167 u122 122),Z3211,(R u71 Z726 71)⟩,⟨(R u121 Z1246 121),Z2374,Z3656,(R u121 Z1246 121)⟩,⟨(R u93 (R Z1479 u85 85) 93),Z2675,Z4025,(R u93 (R Z1479 u85 85) 93)⟩⟩,⟨⟨(R u107 Z516 107),Z1958,(R u121 Z2942 121),(R u107 Z516 107)⟩,⟨(R (R Z892 u66 66) u81 81),(R u36 Z2238 36),Z3291,(R (R Z892 u66 66) u81 81)⟩,⟨(R Z1318 u122 122),(R u107 Z2425 107),Z3776,(R Z1318 u122 122)⟩,⟨(R (R (R Z1555 u23 23) u29 29) u32 32),(R u53 (R Z2721 u49 49) 53),Z4052,(R (R (R Z1555 u23 23) u29 29) u32 32)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u36 Z1707 36),(R Z2803 u117 117),(R (R Z4098 u32 32) u96 96)⟩,⟨(R u93 Z622 93),(R u48 (R u36 Z2016 36) 48),(R (R Z3100 u122 122) u123 123),(R u93 Z622 93)⟩,⟨Z992,Z2320,Z3378,Z992⟩,⟨Z1384,Z2574,Z3835,Z1384⟩⟩,⟨⟨Z417,(R u107 Z1789 107),Z2850,Z4147⟩,⟨Z682,(R u121 Z2109 121),Z3158,Z682⟩,⟨(R u71 Z1153 71),(R u48 Z2341 48),Z3569,(R u71 Z1153 71)⟩,⟨(R Z1422 u96 96),Z2623,Z3877,(R Z1422 u96 96)⟩⟩,⟨⟨(R Z469 u66 66),(R u6 Z1921 6),Z2907,(R Z469 u66 66)⟩,⟨(R u71 Z732 71),(R u107 Z2203 107),(R Z3234 u64 64),(R u71 Z732 71)⟩,⟨(R u121 Z1258 121),(R Z2379 u112 112),Z3712,(R u121 Z1258 121)⟩,⟨(R (R (R Z1502 u22 22) u29 29) u32 32),Z2682,Z4030,(R (R (R Z1502 u22 22) u29 29) u32 32)⟩⟩,⟨⟨Z551,(R u7 Z1974 7),(R u57 Z3000 57),Z551⟩,⟨Z929,(R u107 Z2252 107),(R (R Z3313 u96 96) u112 112),Z929⟩,⟨Z1322,(R u48 Z2446 48),Z3783,Z1322⟩,⟨(R u93 Z1575 93),(R u53 Z2756 53),Z4060,(R u93 Z1575 93)⟩⟩⟩,⟨⟨⟨(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u23 23),Z1727,(R u53 Z2809 53),Z4114⟩,⟨(R u6 Z648 6),Z2040,(R u57 Z3106 57),(R u6 Z648 6)⟩,⟨Z1002,Z2326,Z3386,Z1002⟩,⟨Z1391,Z2583,Z3858,Z1391⟩⟩,⟨⟨(R (R Z443 u2 2) u9 9),(R u36 Z1804 36),(R Z2856 u117 117),Z4152⟩,⟨(R u7 Z703 7),(R Z2140 u58 58),Z3187,(R u7 Z703 7)⟩,⟨Z1163,Z2346,Z3579,Z1163⟩,⟨(R u93 Z1455 93),Z2636,Z3882,(R u93 Z1455 93)⟩⟩,⟨⟨Z474,(R u70 Z1941 70),Z2911,Z474⟩,⟨(R (R Z760 u8 8) u32 32),(R (R u107 Z2219 107) u123 123),Z3245,(R (R Z760 u8 8) u32 32)⟩,⟨(R (R (R Z1291 u18 18) u25 25) u58 58),(R u48 Z2386 48),Z3756,(R (R (R Z1291 u18 18) u25 25) u58 58)⟩,⟨(R u93 Z1514 93),Z2691,(R (R Z4035 u32 32) u96 96),(R u93 Z1514 93)⟩⟩,⟨⟨Z574,(R u71 Z1988 71),(R u57 Z3012 57),Z574⟩,⟨(R (R Z945 u67 67) u81 81),(R (R Z2275 u100 100) u112 112),Z3320,(R (R Z945 u67 67) u81 81)⟩,⟨Z1351,(R u121 Z2516 121),Z3789,Z1351⟩,⟨(R Z1585 u96 96),Z2767,Z4066,(R Z1585 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨Z141,(R u65 Z1679 65),Z2793,Z4074⟩,⟨Z580,(R u71 Z1999 71),(R (R Z3076 u52 52) u58 58),Z580⟩,⟨(R (R (R Z975 u18 18) u19 19) u52 52),Z2299,Z3339,(R (R (R Z975 u18 18) u19 19) u52 52)⟩,⟨(R Z1372 u123 123),(R (R (R Z2562 u49 49) u52 52) u58 58),Z3826,(R Z1372 u123 123)⟩⟩,⟨⟨(R u65 Z396 65),(R (R Z1745 u66 66) u100 100),Z2823,Z4121⟩,⟨(R u70 Z668 70),(R u121 Z2096 121),(R u57 (R u53 Z3122 53) 57),(R u70 Z668 70)⟩,⟨(R u70 Z1100 70),(R u48 Z2331 48),Z3472,(R u70 Z1100 70)⟩,⟨Z1409,(R Z2592 u122 122),Z3863,Z1409⟩⟩,⟨⟨Z454,Z1880,Z2890,Z4162⟩,⟨(R u71 Z720 71),Z2161,(R Z3206 u122 122),(R u71 Z720 71)⟩,⟨Z1202,Z2363,Z3645,Z1202⟩,⟨(R u93 (R Z1476 u85 85) 93),(R Z2645 u123 123),(R (R Z4019 u32 32) u96 96),(R u93 (R Z1476 u85 85) 93)⟩⟩,⟨⟨(R u107 Z507 107),(R u70 Z1950 70),(R u121 Z2939 121),(R u107 Z507 107)⟩,⟨Z884,(R u48 Z2235 48),(R Z3260 u123 123),Z884⟩,⟨Z1309,(R u107 Z2421 107),Z3762,Z1309⟩,⟨(R Z1533 u96 96),(R Z2699 u100 100),Z4047,(R Z1533 u96 96)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z1687,(R Z2800 u117 117),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u93 Z616 93),(R u71 Z2004 71),Z3097,(R u93 Z616 93)⟩,⟨Z986,Z2309,Z3373,Z986⟩,⟨Z1377,Z2570,Z3830,Z1377⟩⟩,⟨⟨(R u65 Z408 65),(R u107 Z1783 107),Z2840,Z4136⟩,⟨(R u70 Z676 70),(R u121 (R u107 Z2104 107) 121),(R u121 Z3143 121),(R u70 Z676 70)⟩,⟨(R u71 Z1142 71),Z2337,Z3564,(R u71 Z1142 71)⟩,⟨Z1416,(R (R (R Z2616 u19 19) u49 49) u52 52),Z3874,Z1416⟩⟩,⟨⟨Z463,(R (R Z1902 u69 69) u117 117),Z2903,Z4166⟩,⟨(R u71 Z727 71),(R Z2168 u122 122),Z3231,(R u71 Z727 71)⟩,⟨(R u121 (R u93 Z1249 93) 121),(R Z2376 u112 112),Z3707,(R u121 (R u93 Z1249 93) 121)⟩,⟨(R u93 (R Z1480 u85 85) 93),Z2677,Z4026,(R u93 (R Z1480 u85 85) 93)⟩⟩,⟨⟨(R u107 Z519 107),(R u7 Z1967 7),(R u121 Z2943 121),(R u107 Z519 107)⟩,⟨(R (R Z894 u66 66) u81 81),(R u48 (R u36 Z2240 36) 48),Z3292,(R (R Z894 u66 66) u81 81)⟩,⟨(R Z1319 u122 122),(R u107 Z2427 107),Z3778,(R Z1319 u122 122)⟩,⟨(R u93 Z1571 93),Z2753,Z4056,(R u93 Z1571 93)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1710,Z2806,(R (R Z4099 u32 32) u96 96)⟩,⟨(R u93 Z625 93),(R u48 (R u36 Z2022 36) 48),(R (R Z3101 u122 122) u123 123),(R u93 Z625 93)⟩,⟨Z998,Z2323,Z3382,Z998⟩,⟨Z1385,Z2577,Z3837,Z1385⟩⟩,⟨⟨Z421,(R (R Z1795 u67 67) u100 100),(R Z2853 u117 117),Z4149⟩,⟨(R u7 Z694 7),Z2117,(R (R Z3179 u58 58) u64 64),(R u7 Z694 7)⟩,⟨(R u71 Z1155 71),(R u48 Z2342 48),Z3570,(R u71 Z1155 71)⟩,⟨(R Z1423 u96 96),Z2624,Z3878,(R Z1423 u96 96)⟩⟩,⟨⟨(R Z471 u66 66),(R u70 Z1935 70),Z2908,(R Z471 u66 66)⟩,⟨Z735,(R u107 Z2205 107),(R Z3235 u64 64),Z735⟩,⟨(R u121 (R u93 Z1261 93) 121),(R Z2381 u112 112),Z3713,(R u121 (R u93 Z1261 93) 121)⟩,⟨(R (R (R Z1505 u22 22) u29 29) u32 32),Z2684,Z4031,(R (R (R Z1505 u22 22) u29 29) u32 32)⟩⟩,⟨⟨Z552,(R u7 Z1976 7),(R u57 Z3001 57),Z552⟩,⟨Z931,(R u107 Z2253 107),(R (R Z3314 u96 96) u112 112),Z931⟩,⟨(R (R Z1344 u19 19) u25 25),(R (R u48 Z2456 48) u64 64),Z3784,(R (R Z1344 u19 19) u25 25)⟩,⟨(R u93 Z1576 93),(R u53 Z2758 53),Z4061,(R u93 Z1576 93)⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),Z1736,Z2811,Z4116⟩,⟨(R u6 Z650 6),(R (R (R Z2059 u72 72) u100 100) u112 112),(R u57 (R u53 Z3110 53) 57),(R u6 Z650 6)⟩,⟨Z1003,Z2327,Z3415,Z1003⟩,⟨Z1395,Z2586,Z3859,Z1395⟩⟩,⟨⟨Z448,(R (R u36 Z1820 36) u52 52),(R (R Z2880 u52 52) u64 64),Z4154⟩,⟨(R u7 Z704 7),(R Z2141 u58 58),Z3198,(R u7 Z704 7)⟩,⟨(R (R (R (R Z1184 u8 8) u22 22) u23 23) u32 32),Z2348,Z3598,(R (R (R (R Z1184 u8 8) u22 22) u23 23) u32 32)⟩,⟨(R u93 Z1457 93),Z2639,Z3883,(R u93 Z1457 93)⟩⟩,⟨⟨Z480,(R u70 Z1944 70),(R u57 Z2919 57),Z480⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),(R (R u107 Z2220 107) u123 123),Z3246,(R (R (R Z789 u72 72) u96 96) u112 112)⟩,⟨(R (R Z1292 u25 25) u58 58),(R u48 Z2390 48),Z3758,(R (R Z1292 u25 25) u58 58)⟩,⟨(R u93 Z1516 93),(R Z2694 u100 100),Z4037,(R u93 Z1516 93)⟩⟩,⟨⟨Z575,(R u71 Z1991 71),(R u57 Z3014 57),Z575⟩,⟨(R (R Z947 u67 67) u81 81),Z2276,Z3331,(R (R Z947 u67 67) u81 81)⟩,⟨Z1353,(R u121 Z2522 121),Z3792,Z1353⟩,⟨(R u65 Z1670 65),Z2770,Z4068,(R u65 Z1670 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R u36 Z161 36),(R u65 Z1682 65),Z2794,Z4075⟩,⟨Z607,(R u71 Z2000 71),(R (R (R Z3078 u52 52) u58 58) u64 64),Z607⟩,⟨Z979,Z2303,Z3341,Z979⟩,⟨(R Z1373 u123 123),(R (R (R (R Z2563 u18 18) u49 49) u52 52) u58 58),Z3827,(R Z1373 u123 123)⟩⟩,⟨⟨(R u65 Z399 65),Z1746,Z2837,Z4122⟩,⟨(R u70 Z670 70),(R u121 Z2098 121),(R u121 Z3132 121),(R u70 Z670 70)⟩,⟨(R u70 Z1102 70),(R u48 Z2332 48),Z3512,(R u70 Z1102 70)⟩,⟨Z1410,(R Z2593 u122 122),Z3866,Z1410⟩⟩,⟨⟨Z457,Z1883,Z2892,Z4163⟩,⟨(R u71 Z721 71),(R Z2164 u122 122),(R Z3207 u122 122),(R u71 Z721 71)⟩,⟨(R (R Z1210 u72 72) u96 96),Z2365,Z3652,(R (R Z1210 u72 72) u96 96)⟩,⟨(R u93 Z1477 93),(R Z2646 u123 123),Z4021,(R u93 Z1477 93)⟩⟩,⟨⟨(R u107 Z510 107),(R u70 Z1951 70),(R u121 Z2940 121),(R u107 Z510 107)⟩,⟨Z886,(R u48 Z2236 48),(R Z3262 u123 123),Z886⟩,⟨Z1312,Z2422,Z3763,Z1312⟩,⟨Z1534,(R u53 Z2703 53),Z4048,Z1534⟩⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z1693,(R Z2801 u117 117),(R (R Z4095 u32 32) u96 96)⟩,⟨(R u93 Z618 93),Z2005,Z3098,(R u93 Z618 93)⟩,⟨Z987,Z2311,Z3375,Z987⟩,⟨Z1378,Z2571,Z3831,Z1378⟩⟩,⟨⟨(R u65 Z411 65),Z1784,Z2841,Z4138⟩,⟨(R u70 Z677 70),(R u121 (R u107 Z2106 107) 121),(R u121 (R u93 Z3144 93) 121),(R u70 Z677 70)⟩,⟨(R u71 Z1144 71),Z2339,Z3566,(R u71 Z1144 71)⟩,⟨Z1417,(R (R (R Z2618 u19 19) u49 49) u52 52),Z3875,Z1417⟩⟩,⟨⟨Z466,(R (R Z1904 u69 69) u117 117),Z2904,Z4167⟩,⟨(R u71 Z729 71),(R u107 Z2198 107),(R Z3232 u64 64),(R u71 Z729 71)⟩,⟨(R u121 Z1252 121),(R Z2377 u112 112),Z3708,(R u121 Z1252 121)⟩,⟨Z1481,Z2678,Z4028,Z1481⟩⟩,⟨⟨(R Z521 u67 67),(R u7 Z1968 7),(R u121 Z2944 121),(R Z521 u67 67)⟩,⟨(R (R Z895 u66 66) u81 81),(R u48 (R u36 Z2241 36) 48),Z3295,(R (R Z895 u66 66) u81 81)⟩,⟨(R Z1320 u122 122),(R Z2432 u112 112),Z3780,(R Z1320 u122 122)⟩,⟨(R u93 Z1572 93),(R u53 Z2754 53),Z4057,(R u93 Z1572 93)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1724,(R u53 Z2807 53),(R (R Z4100 u32 32) u96 96)⟩,⟨(R Z628 u69 69),(R u36 Z2023 36),(R (R Z3102 u122 122) u123 123),(R Z628 u69 69)⟩,⟨Z1000,Z2324,Z3384,Z1000⟩,⟨Z1389,Z2579,Z3840,Z1389⟩⟩,⟨⟨Z437,(R u36 Z1800 36),(R Z2854 u117 117),Z4150⟩,⟨(R u7 Z695 7),Z2126,(R (R Z3180 u58 58) u64 64),(R u7 Z695 7)⟩,⟨(R u71 Z1156 71),(R u48 Z2343 48),Z3572,(R u71 Z1156 71)⟩,⟨(R Z1426 u96 96),Z2626,Z3880,(R Z1426 u96 96)⟩⟩,⟨⟨(R Z472 u66 66),(R u70 Z1938 70),Z2909,(R Z472 u66 66)⟩,⟨Z739,(R u107 Z2214 107),(R Z3236 u64 64),Z739⟩,⟨Z1269,Z2382,Z3733,Z1269⟩,⟨(R u93 Z1512 93),Z2686,Z4032,(R u93 Z1512 93)⟩⟩,⟨⟨Z557,(R u7 Z1977 7),(R u57 Z3003 57),Z557⟩,⟨Z933,(R u107 Z2259 107),(R (R Z3315 u96 96) u112 112),Z933⟩,⟨(R Z1345 u25 25),(R (R u48 Z2458 48) u64 64),Z3786,(R Z1345 u25 25)⟩,⟨Z1578,(R u53 Z2761 53),Z4062,Z1578⟩⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R Z1741 u66 66) u100 100),Z2814,Z4117⟩,⟨(R u6 Z653 6),(R (R (R Z2063 u72 72) u100 100) u112 112),(R u57 Z3111 57),(R u6 Z653 6)⟩,⟨(R u70 Z1095 70),Z2328,Z3427,(R u70 Z1095 70)⟩,⟨Z1403,(R Z2588 u122 122),Z3860,Z1403⟩⟩,⟨⟨Z450,(R (R u36 Z1824 36) u52 52),(R (R Z2881 u52 52) u64 64),Z4155⟩,⟨(R u7 Z706 7),(R Z2143 u58 58),Z3199,(R u7 Z706 7)⟩,⟨Z1190,Z2360,Z3602,Z1190⟩,⟨(R u93 Z1460 93),(R Z2641 u123 123),Z3884,(R u93 Z1460 93)⟩⟩,⟨⟨(R (R (R Z496 u3 3) u9 9) u43 43),(R u70 Z1946 70),(R u57 Z2921 57),(R (R (R Z496 u3 3) u9 9) u43 43)⟩,⟨(R (R (R Z790 u72 72) u96 96) u112 112),(R (R u107 Z2222 107) u123 123),Z3247,(R (R (R Z790 u72 72) u96 96) u112 112)⟩,⟨(R (R (R Z1293 u18 18) u25 25) u58 58),(R u48 Z2392 48),Z3759,(R (R (R Z1293 u18 18) u25 25) u58 58)⟩,⟨(R u93 Z1517 93),(R Z2696 u100 100),Z4042,(R u93 Z1517 93)⟩⟩,⟨⟨Z577,(R u71 Z1993 71),(R (R (R Z3073 u52 52) u58 58) u64 64),Z577⟩,⟨(R (R Z948 u67 67) u81 81),Z2278,Z3333,(R (R Z948 u67 67) u81 81)⟩,⟨Z1365,(R u121 Z2528 121),Z3803,Z1365⟩,⟨(R u65 Z1673 65),Z2790,Z4070,(R u65 Z1673 65)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2442715 ok2442715)

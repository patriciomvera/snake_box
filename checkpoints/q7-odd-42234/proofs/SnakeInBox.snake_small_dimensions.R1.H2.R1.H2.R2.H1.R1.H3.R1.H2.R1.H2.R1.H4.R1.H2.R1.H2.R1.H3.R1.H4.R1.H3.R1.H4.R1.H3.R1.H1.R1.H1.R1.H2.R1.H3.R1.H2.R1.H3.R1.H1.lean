import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s2302511 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 141303956119745) (lf 155653) (lf 155653)) (node (lf 88255274378863047984037892) (lf 16643981319) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 141300197695649) (lf 69825364418639)) (node (node (lf 918828892453732484) (lf 3309861) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 4094009381) (lf 109963377180726) (lf 4094009381) (lf 4094009381)) (lf 7969930299079227113608) (lf 6778560549)) (node (node (lf 118207768879251) (lf 3490135) (lf 118207768879251) (lf 118207768879251)) (node (lf 4093943829) (lf 138553766936676) (lf 4093943829) (lf 4093943829)) (lf 8781650092566125297862) (lf 68727060930661)) (node (node (lf 12684894365) (lf 1089543) (lf 12684894365) (lf 12684894365)) (lf 103366643761306) (lf 6510288969) (lf 132507057660081))) (node (node (node (lf 1335443) (lf 3350935) (lf 1335443) (lf 1335443)) (node (lf 96218610196643) (lf 13422362641) (lf 96218610196643) (lf 96218610196643)) (lf 13356277955) (lf 140202699612319)) (node (node (lf 1695903) (lf 3506485) (lf 1695903) (lf 1695903)) (node (lf 7449485359) (lf 128655343566906) (lf 7449485359) (lf 7449485359)) (lf 129207314784459) (lf 1612349146315407398)) (node (node (lf 84626873552489231146975240) (lf 3408231) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 11437233557518980268054) (lf 132505178579145) (lf 132507057823949)) (node (node (lf 6375858207) (lf 13422362629) (lf 6375858207) (lf 6375858207)) (lf 1135012671898730652) (lf 136903762043033) (lf 206716306915384))) (node (node (node (lf 319495) (lf 3211535) (lf 319495) (lf 319495)) (node (lf 6789194545579406164104) (lf 16912621692) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 125907840344261) (lf 1585320401054597152)) (node (node (lf 1812127763) (lf 3522875) (lf 1812127763) (lf 1812127763)) (node (lf 16040583343) (lf 119860189937736) (lf 16040583343) (lf 16040583343)) (lf 14027432139) (lf 6778593321)) (node (node (lf 7969822190145161576584) (lf 3482023) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3825541145) (lf 5570600981) (lf 69826572574799)) (node (node (lf 10625756950164884652048) (lf 16912449541) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 106115691405471) (lf 122610245001371) (lf 1153060608667254972))) (node (node (node (lf 237573) (lf 3162395) (lf 237573) (lf 237573)) (node (lf 10994736881380318609451) (lf 139648178307096) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 927851487757353094) (lf 7181475939)) (node (node (lf 86321931657363) (lf 3244363) (lf 86321931657363) (lf 86321931657363)) (node (lf 8855234388183685070992) (lf 123159932829786) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 5302214727) (lf 131407546245323)) (node (node (lf 837756402579759250) (lf 3219847) (lf 837756402579759250) (lf 837756402579759250)) (lf 1531963) (lf 122060287959238) (lf 1144046262788374734)) (node (node (lf 6644080675) (lf 1572871) (lf 6644080675) (lf 6644080675)) (lf 9371810785588483047582) (lf 1135028616763637916) (lf 141304359002337)))) (node (node (node (node (lf 286727) (lf 9482770506747171569856) (lf 286727) (lf 286727)) (node (lf 774711505958748292) (lf 17046683655) (lf 774711505958748292) (lf 774711505958748292)) (lf 9445602264933595545760) (lf 123710025195727)) (node (node (lf 385031) (lf 3162411) (lf 385031) (lf 385031)) (node (lf 11611234469) (lf 125356540198966) (lf 11611234469) (lf 11611234469)) (lf 972891882211803272) (lf 15906676901)) (node (node (lf 118208171532435) (lf 3391835) (lf 118208171532435) (lf 118208171532435)) (node (lf 1387141673934684180) (lf 138554169589866) (lf 1387141673934684180) (lf 1387141673934684180)) (lf 53331750395977) (lf 68726792429613)) (node (node (lf 14832607389) (lf 1089553) (lf 14832607389) (lf 14832607389)) (lf 4094124061) (lf 5973286937) (lf 9445818464107209818288))) (node (node (node (lf 1089541) (lf 3514795) (lf 1089541) (lf 1089541)) (node (lf 783718705347707014) (lf 14630469649) (lf 783718705347707014) (lf 783718705347707014)) (lf 1613893) (lf 8265145767599913156766)) (node (node (lf 139273) (lf 3424567) (lf 139273) (lf 139273)) (node (lf 4228243495) (lf 139650460008506) (lf 4228243495) (lf 4228243495)) (lf 129207314768067) (lf 827433)) (node (node (lf 84628054252200188107194376) (lf 3260777) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 105015642742935) (lf 8855378520966094717072) (lf 139104127590605)) (node (node (lf 14966595743) (lf 14630469637) (lf 14966595743) (lf 14966595743)) (lf 34638576148527) (lf 136903761928345) (lf 140754200232120))) (node (node (node (lf 1368199) (lf 3326223) (lf 1368199) (lf 1368199)) (node (lf 828759099802173576) (lf 100065759117336) (lf 828759099802173576) (lf 828759099802173576)) (lf 1630279) (lf 123710025113761)) (node (node (lf 82814444134824463330082835) (lf 3350935) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11215841098488869093392) (lf 131954818023496) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 14027432133) (lf 13282196226605524254760)) (node (node (lf 50031738740763) (lf 3473779) (lf 50031738740763) (lf 50031738740763)) (lf 106115288719529) (lf 186922480205844) (lf 7449960495)) (node (node (lf 123708011454623) (lf 139271) (lf 123708011454623) (lf 123708011454623)) (lf 140200686117047) (lf 120960977551514) (lf 210015244632126))) (node (node (node (lf 630813) (lf 3178785) (lf 630813) (lf 630813)) (node (lf 129205167038635) (lf 109962437656616) (lf 129205167038635) (lf 129205167038635)) (lf 44535120453701) (lf 811075)) (node (node (lf 1237015) (lf 3178833) (lf 1237015) (lf 1237015)) (node (lf 417827) (lf 136354072559706) (lf 417827) (lf 417827)) (lf 7449731143) (lf 130857723322538)) (node (node (lf 1286173) (lf 3441021) (lf 1286173) (lf 1286173)) (lf 34638576115739) (lf 122060220711062) (lf 1144045712696787118)) (node (node (lf 6644129827) (lf 14362001415) (lf 6644129827) (lf 6644129827)) (lf 141300197744829) (lf 53332690034767) (lf 141304358969537)))) (node (node (node (node (lf 548899) (lf 3187075) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 11274616849) (lf 1368103) (lf 1368103)) (lf 4765294659) (lf 140202833862871)) (node (node (lf 9961593105864873607174) (lf 3309867) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 12685025453) (lf 138550679928886) (lf 12685025453) (lf 12685025453)) (lf 58829979639883) (lf 909411)) (node (node (lf 7895918115861830975622) (lf 3342687) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 34638441930775) (lf 139654083887216) (lf 34638441930775) (lf 34638441930775)) (lf 101553901283135817486237712) (lf 132507057873101)) (node (node (lf 2214846487) (lf 11274616837) (lf 2214846487) (lf 2214846487)) (lf 8389107757) (lf 66526963769369) (lf 811059))) (node (node (node (lf 565253) (lf 3227913) (lf 565253) (lf 565253)) (node (lf 3825541157) (lf 15301640209) (lf 3825541157) (lf 3825541157)) (lf 6778560579) (lf 9371950412022486253726)) (node (node (lf 1187977) (lf 3178809) (lf 1187977) (lf 1187977)) (node (lf 11879702695) (lf 15033958496) (lf 11879702695) (lf 11879702695)) (lf 1679437) (lf 991305)) (node (node (lf 119307280507017) (lf 3457387) (lf 119307280507017) (lf 119307280507017)) (lf 855785096552431766) (lf 680003) (lf 9298240007368015970476)) (node (node (lf 12819095703) (lf 15301640197) (lf 12819095703) (lf 12819095703)) (lf 69823216705567) (lf 1794139) (lf 25502392380))) (node (node (node (lf 79791760605864921497911300) (lf 3227927) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 32438613270563) (lf 117657945423896) (lf 32438613270563) (lf 32438613270563)) (lf 5839069255) (lf 123709622460577)) (node (node (lf 84672462880915) (lf 3227973) (lf 84672462880915) (lf 84672462880915)) (node (lf 106114751783081) (lf 119861129461846) (lf 106114751783081) (lf 106114751783081)) (lf 15906480325) (lf 59930565173323)) (node (node (lf 102815008792731) (lf 3375481) (lf 102815008792731) (lf 102815008792731)) (lf 136901614297257) (lf 47834326425623) (lf 8523735087)) (node (node (lf 123708011454617) (lf 10200743943) (lf 123708011454617) (lf 123708011454617)) (lf 105015911309471) (lf 123709890977949) (lf 141304358756543))) (node (node (node (lf 1417361) (lf 3359011) (lf 1417361) (lf 1417361)) (node (lf 129205167022243) (lf 125355600674856) (lf 129205167022243) (lf 129205167022243)) (lf 5973286983) (lf 1876069)) (node (node (lf 47830836387863) (lf 3391829) (lf 47830836387863) (lf 47830836387863)) (node (lf 3691405331) (lf 128657893703776) (lf 3691405331) (lf 3691405331)) (lf 14966989007) (lf 1941613)) (node (node (lf 2214830101) (lf 3359103) (lf 2214830101) (lf 2214830101)) (lf 11584834533905444192282) (lf 8120901719) (lf 7584194641)) (node (node (lf 11476983971) (lf 15033171975) (lf 11476983971) (lf 11476983971)) (lf 141300197744817) (lf 69825498701911) (lf 141304224751857)))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 1597573) (lf 1597573)) (node (lf 3691323431) (lf 12482723857) (lf 3691323431) (lf 3691323431)) (lf 5033746499) (lf 122610245099727)) (node (node (lf 1302663) (lf 3375413) (lf 1302663) (lf 1302663)) (node (lf 15906349229) (lf 117660227125306) (lf 15906349229) (lf 15906349229)) (lf 113813212455107) (lf 909351)) (node (node (lf 31337759301653) (lf 3490145) (lf 31337759301653) (lf 31337759301653)) (lf 30239992635415) (lf 123709085573321) (lf 130307900350637)) (node (node (lf 4228112411) (lf 12482723845) (lf 4228112411) (lf 4228112411)) (lf 139101174472891) (lf 136904298930391) (lf 2040037))) (node (node (node (lf 1613957) (lf 3260685) (lf 1613957) (lf 1613957)) (node (lf 101716705222823) (lf 16107315312) (lf 101716705222823) (lf 101716705222823)) (lf 97926681079912863791333380) (lf 12986944728738332016672)) (node (node (lf 1204243) (lf 3359035) (lf 1204243) (lf 1204243)) (node (lf 12819226795) (lf 16644571256) (lf 12819226795) (lf 12819226795)) (lf 5436448837) (lf 7584129097)) (node (node (lf 6789122479188201341064) (lf 3342701) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3825655833) (lf 5839151123) (lf 7584211051)) (node (node (lf 1318945) (lf 16107044869) (lf 1318945) (lf 1318945)) (lf 11732696719070832476190) (lf 1558295504352788506) (lf 17249050845))) (node (node (node (lf 7379454313395251101828) (lf 3408153) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 58827831894059) (lf 128653061865496) (lf 58827831894059) (lf 58827831894059)) (lf 113812943986883) (lf 9445746397716005126304)) (node (node (lf 1946361877) (lf 3227975) (lf 1946361877) (lf 1946361877)) (node (lf 132503030833321) (lf 131955757547606) (lf 132503030833321) (lf 132503030833321)) (lf 5436465227) (lf 13355938164705535475786)) (node (node (lf 102815008776339) (lf 3473785) (lf 102815008776339) (lf 102815008776339)) (lf 136902151184537) (lf 12617996333166656798742) (lf 140203907735759)) (node (node (lf 8265006124671624741008) (lf 12214255623) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 140200551833775) (lf 139103322218653) (lf 140754602934462))) (node (node (node (lf 1679493) (lf 3522851) (lf 1679493) (lf 1679493)) (node (lf 1417261) (lf 138549740404776) (lf 1417261) (lf 1417261)) (lf 119311039013063) (lf 59930162520101)) (node (node (lf 84022336846697872777953286) (lf 3359063) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4094058533) (lf 139653010145376) (lf 4094058533) (lf 4094058533)) (lf 16040714443) (lf 59930565189709)) (node (node (lf 10537361557) (lf 3506559) (lf 10537361557) (lf 10537361557)) (lf 105015911211163) (lf 53332287348761) (lf 132507192107185)) (node (node (lf 6778298403) (lf 15704342535) (lf 6778298403) (lf 6778298403)) (lf 141300197728441) (lf 69825364451415) (lf 141304224686273))))) (node (node (node (node (node (lf 286725) (lf 141303419248833) (lf 286725) (lf 286725)) (node (lf 95119098552483) (lf 16644104312) (lf 95119098552483) (lf 95119098552483)) (lf 141300197630113) (lf 69825364418591)) (node (node (lf 253969) (lf 3211559) (lf 253969) (lf 253969)) (node (lf 7315234853) (lf 117659958689846) (lf 7315234853) (lf 7315234853)) (lf 936859236700815496) (lf 59930162274341)) (node (node (lf 100615985504407) (lf 3539287) (lf 100615985504407) (lf 100615985504407)) (node (lf 1387141674337452068) (lf 139653278580836) (lf 1387141674337452068) (lf 1387141674337452068)) (lf 1712209) (lf 68727060930637)) (node (node (lf 14832378013) (lf 1106053) (lf 14832378013) (lf 14832378013)) (lf 104466155389082) (lf 8120967257) (lf 1153054011731837136))) (node (node (node (lf 1597587) (lf 3416479) (lf 1597587) (lf 1597587)) (node (lf 100616656707747) (lf 13422960712) (lf 100616656707747) (lf 100616656707747)) (lf 13624713411) (lf 140202699579599)) (node (node (lf 1695919) (lf 3522869) (lf 1695919) (lf 1695919)) (node (lf 3154468903) (lf 131953878499386) (lf 3154468903) (lf 3154468903)) (lf 120410416439491) (lf 925797)) (node (node (lf 84628054252200188107210772) (lf 3424615) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 11437260579666835849238) (lf 132506252353741) (lf 132507057823917)) (node (node (lf 10805829787) (lf 13422862408) (lf 10805829787) (lf 10805829787)) (lf 1135011022429847708) (lf 136904298930377) (lf 17249018073))) (node (node (node (lf 581639) (lf 3244303) (lf 581639) (lf 581639)) (node (lf 828759099802173604) (lf 17046683665) (lf 828759099802173604) (lf 828759099802173604)) (lf 918844288368394372) (lf 123710025212121)) (node (node (lf 3422740499) (lf 3162431) (lf 3422740499) (lf 3422740499)) (node (lf 8781505959783715651750) (lf 123158724870216) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 13758980293) (lf 8121098313)) (node (node (lf 7969822190145161560200) (lf 3359091) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 8120639529) (lf 186922882973764) (lf 69826572574767)) (node (node (lf 88521357631641) (lf 16912523388) (lf 88521357631641) (lf 88521357631641)) (lf 140200686117051) (lf 122060556427466) (lf 2089087))) (node (node (node (lf 368645) (lf 3195163) (lf 368645) (lf 368645)) (node (lf 102816082665643) (lf 100066832859176) (lf 102816082665643) (lf 102816082665643)) (lf 963883583378350214) (lf 6778806339)) (node (node (lf 83572884127876) (lf 3260747) (lf 83572884127876) (lf 83572884127876)) (node (lf 8855301943827497287824) (lf 125358956118106) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 6375989323) (lf 130307900137643)) (node (node (lf 981871590655615122) (lf 3375485) (lf 981871590655615122) (lf 981871590655615122)) (lf 34638710399019) (lf 122060287959190) (lf 1144046262788374702)) (node (node (lf 2886000675) (lf 1572999) (lf 2886000675) (lf 2886000675)) (lf 9371806279240076607646) (lf 1135030266232406172) (lf 141304359002305)))) (node (node (node (node (lf 548871) (lf 9482770506746634698944) (lf 548871) (lf 548871)) (node (lf 1026913085091496068) (lf 17046757502) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 9445602264933595480224) (lf 140202833862875)) (node (node (lf 647175) (lf 3195179) (lf 647175) (lf 647175)) (node (lf 12684992683) (lf 128655075131446) (lf 12684992683) (lf 12684992683)) (lf 1663051) (lf 130307497435301)) (node (node (lf 118209782145171) (lf 3440987) (lf 118209782145171) (lf 118209782145171)) (node (lf 1387141674337337364) (lf 139653681234026) (lf 1387141674337337364) (lf 1387141674337337364)) (lf 62128917192781) (lf 110016382146554406048989228)) (node (node (lf 8117414157133615939732) (lf 1187973) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 8389107771) (lf 8120901657) (lf 1153054011731607728))) (node (node (node (lf 73733) (lf 3547567) (lf 73733) (lf 73733)) (node (lf 819750800968704134) (lf 14630920282) (lf 819750800968704134) (lf 819750800968704134)) (lf 42336097181763) (lf 9371954918371161194654)) (node (node (lf 270353) (lf 3473719) (lf 270353) (lf 270353)) (node (lf 7449468967) (lf 13423345736) (lf 7449468967) (lf 7449468967)) (lf 981897982156300482) (lf 991345)) (node (node (lf 101715631349911) (lf 3359083) (lf 101715631349911) (lf 101715631349911)) (lf 104465954168998) (lf 8855446076609906966672) (lf 139104127590573)) (node (node (lf 10671579287) (lf 14630821978) (lf 10671579287) (lf 10671579287)) (lf 34638576148511) (lf 1008925627905540248) (lf 2072701))) (node (node (node (lf 1630343) (lf 3490067) (lf 1630343) (lf 1630343)) (node (lf 828759099802157192) (lf 102264782405656) (lf 828759099802157192) (lf 828759099802157192)) (lf 47833655337027) (lf 123709890961617)) (node (node (lf 10134659219) (lf 3547567) (lf 10134659219) (lf 10134659219)) (node (lf 11216124826914795126800) (lf 136352864600136) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 14832771277) (lf 1925227)) (node (node (lf 50031738707987) (lf 3506547) (lf 50031738707987) (lf 50031738707987)) (lf 106115288719513) (lf 186922882859028) (lf 69826438324303)) (node (node (lf 106113677893785) (lf 1187847) (lf 106113677893785) (lf 106113677893785)) (lf 140200686117039) (lf 122060489179290) (lf 210015244501054))) (node (node (node (lf 630829) (lf 3211553) (lf 630829) (lf 630829)) (node (lf 102816082649251) (lf 117659019165736) (lf 102816082649251) (lf 102816082649251)) (lf 4899528773) (lf 811043)) (node (node (lf 30238247673875) (lf 3211601) (lf 30238247673875) (lf 30238247673875)) (node (lf 417811) (lf 138553095848026) (lf 417811) (lf 417811)) (lf 7449862223) (lf 1071986469458493610)) (node (node (lf 2214830107) (lf 3473789) (lf 2214830107) (lf 2214830107)) (lf 11584834534455804051498) (lf 1777753) (lf 1974385)) (node (node (lf 87650737709102135901454371) (lf 14362402902) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 106115691389089) (lf 69825498701915) (lf 141304358904033)))) (node (node (node (node (lf 9518817198302440767492) (lf 3195139) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 2751782947) (lf 11275477032) (lf 2751782947) (lf 2751782947)) (lf 5033730115) (lf 123710025162911)) (node (node (lf 1302673) (lf 3178801) (lf 1302673) (lf 1302673)) (node (lf 15906250925) (lf 139650191573046) (lf 15906250925) (lf 15906250925)) (lf 58829979607107) (lf 811079)) (node (node (lf 7896026205551422750854) (lf 3375457) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 31339772698647) (lf 138555109113976) (lf 31339772698647) (lf 31339772698647)) (lf 114912858317001) (lf 132507057873069)) (node (node (lf 4228128799) (lf 11275378728) (lf 4228128799) (lf 4228128799)) (lf 8389107741) (lf 66526426767385) (lf 679987))) (node (node (node (lf 1122437) (lf 3178765) (lf 1122437) (lf 1122437)) (node (lf 89462576903014139050622984) (lf 15302008932) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 5167980613) (lf 1843297)) (node (node (lf 1319057) (lf 3211577) (lf 1319057) (lf 1319057)) (node (lf 12819243183) (lf 15302393956) (lf 12819243183) (lf 12819243183)) (lf 5436448843) (lf 991273)) (node (node (lf 119309428007063) (lf 3539307) (lf 119309428007063) (lf 119309428007063)) (lf 104465886920854) (lf 679955) (lf 9298226494919463764140)) (node (node (lf 14966579351) (lf 15301910628) (lf 14966579351) (lf 14966579351)) (lf 69823216672815) (lf 52232909905995) (lf 208915598770236))) (node (node (node (lf 110512261243017) (lf 3277079) (lf 110512261243017) (lf 110512261243017)) (node (lf 58827831877675) (lf 119856968712216) (lf 58827831877675) (lf 58827831877675)) (lf 5839052867) (lf 9445746397716005191888)) (node (node (lf 1220629) (lf 3342661) (lf 1220629) (lf 1220629)) (node (lf 132503030849705) (lf 123159664394326) (lf 132503030849705) (lf 132503030849705)) (lf 15906611405) (lf 59930565173291)) (node (node (lf 120407194837147) (lf 3408249) (lf 120407194837147) (lf 120407194837147)) (lf 136901614297241) (lf 12617996333166656897094) (lf 140203907735787)) (node (node (lf 7084274890716363292816) (lf 10201653272) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 140200551866551) (lf 139103053766861) (lf 140203773386943))) (node (node (node (lf 1679505) (lf 3391779) (lf 1679505) (lf 1679505)) (node (lf 837765199746654370) (lf 128654135607336) (lf 837765199746654370) (lf 837765199746654370)) (lf 5436416069) (lf 6778806341)) (node (node (lf 47832447000599) (lf 3424597) (lf 47832447000599) (lf 47832447000599)) (node (lf 3959840803) (lf 131956428636256) (lf 3959840803) (lf 3959840803)) (lf 16040730831) (lf 62129722712165)) (node (node (lf 4093911069) (lf 3383707) (lf 4093911069) (lf 4093911069)) (lf 105016045559979) (lf 5973401625) (lf 13577312605488510795824)) (node (node (lf 93469629776035) (lf 15033491552) (lf 93469629776035) (lf 93469629776035)) (lf 141300197744801) (lf 53332690001951) (lf 141304224751841)))) (node (node (node (node (lf 1204359) (lf 3260675) (lf 1204359) (lf 1204359)) (node (lf 3691307043) (lf 12483436602) (lf 3691307043) (lf 3691307043)) (lf 5570617411) (lf 140202699612375)) (node (node (lf 1433735) (lf 3391797) (lf 1433735) (lf 1433735)) (node (lf 8707709976289488486564) (lf 119859250413626) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 120410416455883) (lf 581671)) (node (node (lf 31338296188951) (lf 3514795) (lf 31338296188951) (lf 31338296188951)) (lf 34638307581975) (lf 132505178595529) (lf 139104127639757)) (node (node (lf 6375596059) (lf 12483338298) (lf 6375596059) (lf 6375596059)) (lf 139101174472877) (lf 123709622509721) (lf 2072805))) (node (node (node (lf 1105927) (lf 3293453) (lf 1105927) (lf 1105927)) (node (lf 101716168335497) (lf 16643981329) (lf 101716168335497) (lf 101716168335497)) (lf 112713432342723) (lf 1585320401457315872)) (node (node (lf 1543675923) (lf 3391803) (lf 1543675923) (lf 1543675923)) (node (lf 16040452267) (lf 16913006716) (lf 16040452267) (lf 16040452267)) (lf 7315529805) (lf 7584129065)) (node (node (lf 7969714099905612644488) (lf 3285391) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 8120639543) (lf 6107586627) (lf 69826572574827)) (node (node (lf 53328528793625) (lf 16107217008) (lf 53328528793625) (lf 53328528793625)) (lf 11732696719070564040734) (lf 122610379350219) (lf 141304224653533))) (node (node (node (lf 237585) (lf 3424537) (lf 237585) (lf 237585)) (node (lf 58827831861283) (lf 131951596797976) (lf 58827831861283) (lf 58827831861283)) (lf 118210990497987) (lf 9445746397715736690848)) (node (node (lf 1946361877) (lf 3342663) (lf 1946361877) (lf 1946361877)) (node (lf 132504104607917) (lf 136353804124246) (lf 132504104607917) (lf 132504104607917)) (lf 5436465223) (lf 13355938164705535475754)) (node (node (lf 120407194820755) (lf 3506553) (lf 120407194820755) (lf 120407194820755)) (lf 136901614182553) (lf 12617996332616565440534) (lf 140203907735727)) (node (node (lf 1335331) (lf 12214919222) (lf 1335331) (lf 1335331)) (lf 140200551833759) (lf 1135030266232520908) (lf 1153061708313116862))) (node (node (node (lf 1417373) (lf 3178789) (lf 1417373) (lf 1417373)) (node (lf 3020251173) (lf 139649252048936) (lf 3020251173) (lf 3020251173)) (lf 114912455614601) (lf 55531981545509)) (node (node (lf 84023517438318590189256710) (lf 3408215) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4094058517) (lf 128658162139236) (lf 4094058517) (lf 4094058517)) (lf 14966972615) (lf 59930565189677)) (node (node (lf 12684861595) (lf 3539327) (lf 12684861595) (lf 12684861595)) (lf 104466222637226) (lf 66526426882121) (lf 141303419363537)) (node (node (lf 3020234789) (lf 15704580202) (lf 3020234789) (lf 3020234789)) (lf 106115557105825) (lf 52232909938719) (lf 141304224555201))))) (node (node (node (node (node (lf 548869) (lf 9482770506747171700960) (lf 548869) (lf 548869)) (node (lf 125905424130211) (lf 16912449543) (lf 125905424130211) (lf 125905424130211)) (lf 7121298999747529801888) (lf 105784551419033653416149022)) (node (node (lf 385041) (lf 3424553) (lf 385041) (lf 385041)) (node (lf 7315365933) (lf 119858981978166) (lf 7315365933) (lf 7315365933)) (lf 972888033719779464) (lf 13134568224772871192612)) (node (node (lf 118208171548823) (lf 3227993) (lf 118208171548823) (lf 118208171548823)) (node (lf 1387141674337452052) (lf 131957099724906) (lf 1387141674337452052) (lf 1387141674337452052)) (lf 53331750412361) (lf 68727060930605)) (node (node (lf 12684861589) (lf 139269) (lf 12684861589) (lf 12684861589)) (lf 1548349) (lf 6510288921) (lf 1153054011731837104))) (node (node (node (lf 1597603) (lf 3449251) (lf 1597603) (lf 1597603)) (node (lf 100617059377319) (lf 14362001425) (lf 100617059377319) (lf 100617059377319)) (lf 13624729795) (lf 140202699579551)) (node (node (lf 927837191354318982) (lf 3359031) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4228243499) (lf 136351925076026) (lf 4228243499) (lf 4228243499)) (lf 129206509461699) (lf 991333)) (node (node (lf 84628054252196339615170568) (lf 3457383) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 11437260579116744491030) (lf 132506252353737) (lf 139104396091597)) (node (node (lf 10805829783) (lf 14362001413) (lf 10805829783) (lf 10805829783)) (lf 1135012671898615964) (lf 123709622395033) (lf 17249018041))) (node (node (node (lf 1122439) (lf 3260687) (lf 1122439) (lf 1122439)) (node (lf 792726454291169416) (lf 17046839422) (lf 792726454291169416) (lf 792726454291169416)) (lf 1026932878448541828) (lf 123710025212065)) (node (node (lf 5570224147) (lf 3277119) (lf 5570224147) (lf 5570224147)) (node (lf 1450033) (lf 125357748158536) (lf 1450033) (lf 1450033)) (lf 14832738507) (lf 8121098281)) (node (node (lf 1269787) (lf 3391859) (lf 1269787) (lf 1269787)) (lf 8120639513) (lf 186922882973716) (lf 8523735147)) (node (node (lf 106113677910169) (lf 17046683653) (lf 106113677910169) (lf 106113677910169)) (lf 106115691372719) (lf 999920078253801626) (lf 69826438225983))) (node (node (node (lf 630789) (lf 3244315) (lf 630789) (lf 630789)) (node (lf 129204361732267) (lf 102265856147496) (lf 129204361732267) (lf 129204361732267)) (lf 963883583311200390) (lf 6778806307)) (node (node (lf 85771907383428) (lf 3342667) (lf 85771907383428) (lf 85771907383428)) (node (lf 450611) (lf 128657491050586) (lf 450611) (lf 450611)) (lf 7449731147) (lf 131407411765419)) (node (node (lf 981886983818403986) (lf 3391869) (lf 981886983818403986) (lf 981886983818403986)) (lf 34638710399003) (lf 118761685827734) (lf 1080995317913600174)) (node (node (lf 3422871587) (lf 13422362631) (lf 3422871587) (lf 3422871587)) (lf 106115691421873) (lf 1826911) (lf 141304358969585)))) (node (node (node (node (lf 286739) (lf 9482761497348356702400) (lf 286739) (lf 286739)) (node (lf 1026915284114751620) (lf 10200743953) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 9445602264933327044768) (lf 123710025195679)) (node (node (lf 647199) (lf 3244331) (lf 647199) (lf 647199)) (node (lf 15906218155) (lf 131953610063926) (lf 15906218155) (lf 15906218155)) (lf 58829040083011) (lf 15369543845)) (node (node (lf 118209782210711) (lf 3490139) (lf 118209782210711) (lf 118209782210711)) (node (lf 1499191) (lf 136355548954736) (lf 1499191) (lf 1499191)) (lf 62128917192777) (lf 132507057873125)) (node (node (lf 1302559) (lf 10200743941) (lf 1302559) (lf 1302559)) (lf 68723570860077) (lf 66526963769417) (lf 1153054011597390000))) (node (node (node (lf 172037) (lf 3383707) (lf 172037) (lf 172037)) (node (lf 819750800901554310) (lf 15033171985) (lf 819750800901554310) (lf 819750800901554310)) (lf 4899512387) (lf 9371954918371161129118)) (node (node (lf 401425) (lf 3506487) (lf 401425) (lf 401425)) (node (lf 7449600047) (lf 14362869846) (lf 7449600047) (lf 7449600047)) (lf 1053955576194228418) (lf 925769)) (node (node (lf 119307817394327) (lf 3391851) (lf 119307817394327) (lf 119307817394327)) (lf 104465954168982) (lf 712787) (lf 9298240007368016167116)) (node (node (lf 12819095707) (lf 15033171973) (lf 12819095707) (lf 12819095707)) (lf 69823216705591) (lf 1117012018962432152) (lf 25502392428))) (node (node (node (lf 40134926082057) (lf 3162391) (lf 40134926082057) (lf 40134926082057)) (node (lf 1400875) (lf 12886147096) (lf 1400875) (lf 1400875)) (lf 4899528771) (lf 141302345474265)) (node (node (lf 10403094675) (lf 3178821) (lf 10403094675) (lf 10403094675)) (node (lf 11216124826914660876304) (lf 138551887888456) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 15906513101) (lf 61030211084363)) (node (node (lf 10404224882845128286226) (lf 3539315) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136902151184567) (lf 1761367) (lf 69826438324271)) (node (node (lf 123705863938201) (lf 1105937) (lf 123705863938201) (lf 123705863938201)) (lf 140200686117023) (lf 123709890977997) (lf 1720444884026638398))) (node (node (node (lf 9887797121271134814212) (lf 3277089) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129204361715875) (lf 119858042454056) (lf 129204361715875) (lf 129204361715875)) (lf 40136939708425) (lf 7181459523)) (node (node (lf 47830433718291) (lf 3342673) (lf 47830433718291) (lf 47830433718291)) (node (lf 3959873587) (lf 139652607492186) (lf 3959873587) (lf 3959873587)) (lf 14027448523) (lf 129758144315562)) (node (node (lf 1946378261) (lf 3506557) (lf 1946378261) (lf 1946378261)) (lf 11584834534455804051482) (lf 6510288983) (lf 7584211053)) (node (node (lf 11208532131) (lf 14630469639) (lf 11208532131) (lf 11208532131)) (lf 141300197744825) (lf 53332690034719) (lf 141304358904001)))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 1204357) (lf 1204357)) (node (lf 30239724216359) (lf 12214255633) (lf 30239724216359) (lf 30239724216359)) (lf 5570601027) (lf 140202833862863)) (node (node (lf 1433745) (lf 3244337) (lf 1433745) (lf 1433745)) (node (lf 12684992677) (lf 12886425658) (lf 12684992677) (lf 12684992677)) (lf 12175256455500821782594) (lf 811047)) (node (node (lf 1253401) (lf 3408225) (lf 1253401) (lf 1253401)) (node (lf 34638307680295) (lf 139654620758136) (lf 34638307680295) (lf 34638307680295)) (lf 123709085573325) (lf 139104127639781)) (node (node (lf 6375612447) (lf 12214255621) (lf 6375612447) (lf 6375612447)) (lf 106115557187757) (lf 103972048137830297584074776) (lf 203416228479026))) (node (node (node (lf 1220741) (lf 3195149) (lf 1220741) (lf 1220741)) (node (lf 97318121824421) (lf 15704342545) (lf 97318121824421) (lf 97318121824421)) (lf 6778593349) (lf 53332690018385)) (node (node (lf 1450129) (lf 3227961) (lf 1450129) (lf 1450129)) (node (lf 16040468655) (lf 15705047146) (lf 16040468655) (lf 16040468655)) (lf 5167996997) (lf 598057)) (node (node (lf 101715094446217) (lf 3195245) (lf 101715094446217) (lf 101715094446217)) (lf 1515577) (lf 6107619411) (lf 9298240007367613317292)) (node (node (lf 14966841503) (lf 15704342533) (lf 14966841503) (lf 14966841503)) (lf 69823216672799) (lf 1558297154224275530) (lf 208915598770236))) (node (node (node (lf 6198790635083801870468) (lf 3293463) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 32438747488291) (lf 123155503644696) (lf 32438747488291) (lf 32438747488291)) (lf 5839118407) (lf 8302034753247350751392)) (node (node (lf 1677893651) (lf 3162439) (lf 1677893651) (lf 1677893651)) (node (lf 132504104607919) (lf 125358687682646) (lf 132504104607919) (lf 132504104607919)) (lf 8707854109071898132676) (lf 61030076801099)) (node (node (lf 120407060603027) (lf 3424633) (lf 120407060603027) (lf 120407060603027)) (lf 106115288604825) (lf 12617996333166656897046) (lf 132507192090831)) (node (node (lf 8264866511433774596240) (lf 11274616839) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 140200551866543) (lf 139103053766813) (lf 140754603065566))) (node (node (node (lf 1286277) (lf 3424547) (lf 1286277) (lf 1286277)) (node (lf 1053937981860438178) (lf 131952670539816) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 114912455614661) (lf 6778806309)) (node (node (lf 47832446984211) (lf 3490133) (lf 47832446984211) (lf 47832446984211)) (node (lf 4094107699) (lf 136354475212896) (lf 4094107699) (lf 4094107699)) (lf 13893198023) (lf 68727060930667)) (node (node (lf 4093878293) (lf 3408255) (lf 4093878293) (lf 4093878293)) (lf 105016045559963) (lf 53332287348809) (lf 141303419363565)) (node (node (lf 1351717) (lf 15301640199) (lf 1351717) (lf 1351717)) (lf 106115557171377) (lf 69825498701903) (lf 141304224751809)))) (node (node (node (node (lf 1335431) (lf 3293443) (lf 1335431) (lf 1335431)) (node (lf 3691372583) (lf 1572881) (lf 3691372583) (lf 3691372583)) (lf 6644359235) (lf 122610245099679)) (node (node (lf 1695879) (lf 3424565) (lf 1695879) (lf 1695879)) (node (lf 1433647) (lf 123157785346106) (lf 1433647) (lf 1433647)) (lf 129206509478091) (lf 7449894983)) (node (node (lf 48930482233367) (lf 3375461) (lf 48930482233367) (lf 48930482233367)) (lf 11437260579666835947558) (lf 132506252353743) (lf 139104127639725)) (node (node (lf 4228112407) (lf 1572869) (lf 4228112407) (lf 4228112407)) (lf 139101174472861) (lf 136903762043081) (lf 16913465572))) (node (node (node (lf 73735) (lf 3326221) (lf 73735) (lf 73735)) (node (lf 101716705222821) (lf 16644186232) (lf 101716705222821) (lf 101716705222821)) (lf 125907571876035) (lf 1585320401457250336)) (node (node (lf 1812111379) (lf 3440955) (lf 1812111379) (lf 1812111379)) (node (lf 12819226791) (lf 17047224446) (lf 12819226791) (lf 12819226791)) (lf 7315497029) (lf 8121000009)) (node (node (lf 7969822190145161576596) (lf 3408241) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 31339772715033) (lf 6107586579) (lf 62129856929839)) (node (node (lf 53328528777241) (lf 16643981317) (lf 53328528777241) (lf 53328528777241)) (lf 106115691405495) (lf 122610379350171) (lf 16980484317))) (node (node (node (lf 368657) (lf 3490073) (lf 368657) (lf 368657)) (node (lf 10994520702001000833058) (lf 136349643374616) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 118211393167559) (lf 9445746396616225063072)) (node (node (lf 204821) (lf 3162443) (lf 204821) (lf 204821)) (node (lf 132504104607913) (lf 138552827412566) (lf 132504104607913) (lf 132504104607913)) (lf 6376005711) (lf 13355929156955920744490)) (node (node (lf 120409073901723) (lf 3539321) (lf 120409073901723) (lf 120409073901723)) (lf 864792845495894168) (lf 122610110881943) (lf 140203773485263)) (node (node (lf 2617548835) (lf 12482723847) (lf 2617548835) (lf 2617548835)) (lf 7084410014100092207262) (lf 1008927827197264028) (lf 140203706269886))) (node (node (node (lf 1679517) (lf 3195173) (lf 1679517) (lf 1679517)) (node (lf 4094009387) (lf 102266795671606) (lf 4094009387) (lf 4094009387)) (lf 119311039013061) (lf 7315693637)) (node (node (lf 84023517546408279781031942) (lf 3424599) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4094107685) (lf 131956697071716) (lf 4094107685) (lf 4094107685)) (lf 16040714439) (lf 68726792478797)) (node (node (lf 14832345243) (lf 57349) (lf 14832345243) (lf 14832345243)) (lf 104466222637210) (lf 48934106505241) (lf 141303419347153)) (node (node (lf 6778331173) (lf 16107044871) (lf 6778331173) (lf 6778331173)) (lf 141300197728417) (lf 69825364451407) (lf 141303956250849))))) (node (node (node (node (node (lf 155655) (lf 9482770506747171700928) (lf 155655) (lf 155655)) (node (lf 125905692598437) (lf 16912539772) (lf 125905692598437) (lf 125905692598437)) (lf 9445602264933595545776) (lf 123710025195735)) (node (node (lf 647185) (lf 3457321) (lf 647185) (lf 647185)) (node (lf 11879686315) (lf 123157516910646) (lf 11879686315) (lf 11879686315)) (lf 972891882211819656) (lf 15906676933)) (node (node (lf 118209782161559) (lf 3359067) (lf 118209782161559) (lf 118209782161559)) (node (lf 1387139474911428628) (lf 136355146301546) (lf 1387139474911428628) (lf 1387139474911428628)) (lf 62128917192783) (lf 68726792429645)) (node (node (lf 14832345237) (lf 1187845) (lf 14832345237) (lf 14832345237)) (lf 4094124077) (lf 8120901705) (lf 1085498367919390896))) (node (node (node (lf 873787397950718084) (lf 3482023) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 100617059360931) (lf 14362484822) (lf 100617059360931) (lf 100617059360931)) (lf 111063963566275) (lf 9371954918371161194702)) (node (node (lf 1187857) (lf 3408183) (lf 1187857) (lf 1187857)) (node (lf 7449468971) (lf 138550948364346) (lf 7449468971) (lf 7449468971)) (lf 129207314800843) (lf 827465)) (node (node (lf 84628054252200188107210760) (lf 3228009) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 105015777091735) (lf 8265082710607389065360) (lf 139104396091565)) (node (node (lf 12819112095) (lf 14362386518) (lf 12819112095) (lf 12819112095)) (lf 1564735) (lf 136904298930329) (lf 16711884985))) (node (node (node (lf 1237127) (lf 3293455) (lf 1237127) (lf 1237127)) (node (lf 828755251310133384) (lf 92369177608216) (lf 828755251310133384) (lf 828755251310133384)) (lf 1026932878649892996) (lf 123710025179297)) (node (node (lf 3422773267) (lf 3309887) (lf 3422773267) (lf 3422773267)) (node (lf 62125695672361) (lf 128656283091016) (lf 62125695672361) (lf 62125695672361)) (lf 15906480331) (lf 8120770601)) (node (node (lf 50031738724379) (lf 3424627) (lf 50031738724379) (lf 50031738724379)) (lf 11511308765289750265880) (lf 1531272257321074708) (lf 7449960527)) (node (node (lf 123705863954585) (lf 17046741118) (lf 123705863954585) (lf 123705863954585)) (lf 106115691372703) (lf 122060556427418) (lf 210015244632158))) (node (node (node (lf 368669) (lf 3277083) (lf 368669) (lf 368669)) (node (lf 102815948431523) (lf 12886278184) (lf 102815948431523) (lf 102815948431523)) (lf 1646665) (lf 876643)) (node (node (lf 85772108734596) (lf 3457357) (lf 85772108734596) (lf 85772108734596)) (node (lf 483379) (lf 131956025983066) (lf 483379) (lf 483379)) (lf 6375989319) (lf 130857723322570)) (node (node (lf 981886983952621714) (lf 3416479) (lf 981886983952621714) (lf 981886983952621714)) (lf 33539064487963) (lf 999917878962077846) (lf 1144046262788145326)) (node (node (lf 6644097059) (lf 13422878792) (lf 6644097059) (lf 6644097059)) (lf 106115691421857) (lf 53332690034775) (lf 141304358969569)))) (node (node (node (node (lf 548883) (lf 3162371) (lf 548883) (lf 548883)) (node (lf 1026915284316102788) (lf 10201735192) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 9445602263833815416992) (lf 123710025162959)) (node (node (lf 647215) (lf 3260715) (lf 647215) (lf 647215)) (node (lf 11879686309) (lf 136351656640566) (lf 11879686309) (lf 11879686309)) (lf 58829979623499) (lf 129757741613220)) (node (node (lf 6715326495144419672198) (lf 3318163) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638441930791) (lf 138554572243056) (lf 34638441930791) (lf 34638441930791)) (lf 101553310987325458780586000) (lf 139104396091627)) (node (node (lf 2214846491) (lf 10201636888) (lf 2214846491) (lf 2214846491)) (lf 68723570860061) (lf 53332287234073) (lf 811091))) (node (node (node (lf 303109) (lf 3178761) (lf 303109) (lf 303109)) (node (lf 1384489) (lf 15033573472) (lf 1384489) (lf 1384489)) (lf 5167947843) (lf 9371954918370892693662)) (node (node (lf 663569) (lf 3522871) (lf 663569) (lf 663569)) (node (lf 11879702699) (lf 14631305306) (lf 11879702699) (lf 11879702699)) (lf 1053962173398221003) (lf 925737)) (node (node (lf 101715094462601) (lf 3441003) (lf 101715094462601) (lf 101715094462601)) (lf 101167352037526) (lf 745555) (lf 9298240007368016167084)) (node (node (lf 14966579355) (lf 15033475168) (lf 14966579355) (lf 14966579355)) (lf 69823216705583) (lf 1117015867454455960) (lf 208915598770236))) (node (node (node (lf 79791760533807327459983364) (lf 3211543) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 32438747504683) (lf 109961363914776) (lf 32438747504683) (lf 32438747504683)) (lf 47834058006599) (lf 123709890896033)) (node (node (lf 10403111059) (lf 3195205) (lf 10403111059) (lf 10403111059)) (node (lf 106114751783085) (lf 139651399532616) (lf 106114751783085) (lf 106114751783085)) (lf 14832738501) (lf 61030211084331)) (node (node (lf 10404368998033204142098) (lf 3252619) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101717107875993) (lf 52232641470535) (lf 8523735119)) (node (node (lf 123708011454621) (lf 1187975) (lf 123708011454621) (lf 123708011454621)) (lf 105015911309487) (lf 139103322218715) (lf 1720444884026638398))) (node (node (node (lf 1286289) (lf 3293473) (lf 1286289) (lf 1286289)) (node (lf 129205167055019) (lf 123156577386536) (lf 129205167055019) (lf 129205167055019)) (lf 5436416071) (lf 7181459491)) (node (node (lf 30238650343447) (lf 3375445) (lf 30238650343447) (lf 30238650343447)) (node (lf 3691405347) (lf 125359358771296) (lf 3691405347) (lf 3691405347)) (lf 14027448519) (lf 130857655943338)) (node (node (lf 4093878299) (lf 3539325) (lf 4093878299) (lf 4093878299)) (lf 11584825526706189451290) (lf 5973401673) (lf 7584211025)) (node (node (lf 11476967587) (lf 14630838362) (lf 11476967587) (lf 11476967587)) (lf 106115691323553) (lf 53332690001999) (lf 141304358772929)))) (node (node (node (node (lf 1335429) (lf 3227907) (lf 1335429) (lf 1335429)) (node (lf 3154452519) (lf 12215001142) (lf 3154452519) (lf 3154452519)) (lf 6644342851) (lf 140202833862815)) (node (node (lf 1695889) (lf 3309873) (lf 1695889) (lf 1695889)) (node (lf 15906218149) (lf 109963645616186) (lf 15906218149) (lf 15906218149)) (lf 12175328513094859710530) (lf 909383)) (node (node (lf 18143619768341) (lf 3440993) (lf 18143619768341) (lf 18143619768341)) (node (lf 34638307680279) (lf 139654889193596) (lf 34638307680279) (lf 34638307680279)) (lf 132505178595533) (lf 130307900350669)) (node (node (lf 2080595991) (lf 12214902838) (lf 2080595991) (lf 2080595991)) (lf 106115557187741) (lf 123709622509769) (lf 2072825))) (node (node (node (lf 1351813) (lf 3244301) (lf 1351813) (lf 1351813)) (node (lf 101716168335525) (lf 16107044881) (lf 101716168335525) (lf 101716168335525)) (lf 6778626117) (lf 1585320401457315920)) (node (node (lf 1712273) (lf 3277113) (lf 1712273) (lf 1712273)) (node (lf 11745452199) (lf 16107700336) (lf 11745452199) (lf 11745452199)) (lf 7315497035) (lf 8121098341)) (node (node (lf 101715631349897) (lf 3309933) (lf 101715631349897) (lf 101715631349897)) (lf 3825655849) (lf 5839151171) (lf 1957999)) (node (node (lf 8191210140627843104918) (lf 15704563818) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11732412989545260630046) (lf 1558297154224275482) (lf 17249050861))) (node (node (node (lf 7379382255801213173892) (lf 3375385) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 58827026554915) (lf 125354526933016) (lf 58827026554915) (lf 58827026554915)) (lf 98530627489893313900199942) (lf 9445746397716005191840)) (node (node (lf 172051) (lf 3211591) (lf 172051) (lf 172051)) (node (lf 106114751766697) (lf 128657222615126) (lf 106114751766697) (lf 106114751766697)) (lf 1695823) (lf 61030076801067)) (node (node (lf 120409073885339) (lf 3449251) (lf 120409073885339) (lf 120409073885339)) (lf 136902151184553) (lf 12617969311018801217558) (lf 132507192090799)) (node (node (lf 8265006124671624773776) (lf 11275395112) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 140200551866527) (lf 139103322218701) (lf 140754603065534))) (node (node (node (lf 1417349) (lf 3457315) (lf 1417349) (lf 1417349)) (node (lf 1053944579064430763) (lf 136350717116456) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 119310502125765) (lf 59930162520133)) (node (node (lf 47832447049751) (lf 3539285) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825623061) (lf 138553498501216) (lf 3825623061) (lf 3825623061)) (lf 14966972619) (lf 68726792478821)) (node (node (lf 10805813403) (lf 3441023) (lf 10805813403) (lf 10805813403)) (lf 103916399583387) (lf 66526963769431) (lf 132507192107217)) (node (node (lf 2751766563) (lf 15301927012) (lf 2751766563) (lf 2751766563)) (lf 106115557171361) (lf 69825498701855) (lf 141304224686305)))) (node (node (node (node (lf 1597575) (lf 3326211) (lf 1597575) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 1573009) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 6644392003) (lf 140202699612367)) (node (node (lf 1433759) (lf 3473717) (lf 1433759) (lf 1433759)) (node (lf 4228259887) (lf 125356808634426) (lf 4228259887) (lf 4228259887)) (lf 120410282221763) (lf 6644359207)) (node (node (lf 48932092846103) (lf 3424613) (lf 48932092846103) (lf 48932092846103)) (lf 11437260579666835947542) (lf 123709085556937) (lf 139104396091621)) (node (node (lf 6375596055) (lf 1572997) (lf 6375596055) (lf 6375596055)) (lf 1135012671898730668) (lf 119311441666201) (lf 2039929))) (node (node (node (lf 188423) (lf 3162383) (lf 188423) (lf 188423)) (node (lf 101716705222793) (lf 16912449553) (lf 101716705222793) (lf 101716705222793)) (lf 125907840311491) (lf 12986944728738332016672)) (node (node (lf 3422724115) (lf 3506491) (lf 3422724115) (lf 3422724115)) (node (lf 16040452263) (lf 117661166649416) (lf 16040452263) (lf 16040452263)) (lf 12249124497688531386436) (lf 8120999977)) (node (node (lf 7969822186296669536392) (lf 3457393) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524279136281) (lf 5973368853) (lf 8523751535)) (node (node (lf 10625473221738958618640) (lf 16644087928) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 106115691405487) (lf 121510733373595) (lf 16980484285))) (node (node (node (lf 630801) (lf 3522841) (lf 630801) (lf 630801)) (node (lf 10994736874783114616866) (lf 138548666662936) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 118211393151171) (lf 827491)) (node (node (lf 237589) (lf 3195211) (lf 237589) (lf 237589)) (node (lf 7084346957107568115856) (lf 139652339056726) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 7449747535) (lf 13355938164155175485482)) (node (node (lf 120409073868947) (lf 3187075) (lf 120409073868947) (lf 120409073868947)) (lf 1116994424628641944) (lf 122609976533143) (lf 140203773485231)) (node (node (lf 2885984291) (lf 12483354682) (lf 2885984291) (lf 2885984291)) (lf 9371810785588751483038) (lf 1135030266232520860) (lf 141304359002353))) (node (node (node (lf 1679533) (lf 3227941) (lf 1679533) (lf 1679533)) (node (lf 3288703013) (lf 12886392886) (lf 3288703013) (lf 3288703013)) (lf 972891882211819716) (lf 7315693605)) (node (node (lf 100615582834835) (lf 3473751) (lf 100615582834835) (lf 100615582834835)) (node (lf 4094107669) (lf 136354743648356) (lf 4094107669) (lf 4094107669)) (lf 16040845519) (lf 68726792478765)) (node (node (lf 10805813397) (lf 1105925) (lf 10805813397) (lf 10805813397)) (lf 855787295844155546) (lf 66526426882073) (lf 141303419347121)) (node (node (lf 6778363941) (lf 16107233392) (lf 6778363941) (lf 6778363941)) (lf 106115288670369) (lf 69825364451359) (lf 141303956250817))))))
set_option maxRecDepth 524288 in
private def p2302511 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x200c5f6431992ce226a08fc061130a00b4015800112fa20043f489ad138a0ecc1d6814d10c6205442080910bea2fcc4b8882d10ae2d4c094411d800603a4016802b023a047c189831911062ebe09488591046226c5d248a58b2e158a451c6070ac5220e44188a3137a16442c989ad134208644c88baf17b222925d7c7370e7e26e429282dd0f15229644c8ba4914715ac3d483571815047e00188a5023e2eba42ec727010104760018197005a00ac451831316a604a442b885d105a20a44b8895b183a26b45e789c50fd204725e7c061130a00044be87cb0f9217d42f582ab179d3076400811c9147000c45188a498371e84094895b17ef246c42e48a5867200c4016802b0252215c42c882d104622944788bf69147065c074811f114627143f48c198b1626f2451c56b11452d4e2c585851831228e03080010ac615942f284490f9625dc41288a912460c743c882ed11462d4c0a64c19935a20044de48a3930a25f445186a0982f0aec1c148839106271260ac38506f9304e3a286a0910715ac2c2888313593036412895490c3257c4304c0b84322642602c7cb09d61f225fbc31d0f26151a5e7c091029e2d4e420882792c2218a08ec7a11379000e0cb80e9023604740018b5301e626744ca81b9181a26b441383a707922714443c5f10f9625c441688ef17e9209e4ce8995104e2fdc4de4827933a2654017802d00561e844a989591046209c44d8887179e0c2c1c2840908160d241628c04979f26544ce8bcf028a302c4cc832d07f20df25e7c145179e0b9c5f08998982320b44b88c0f8e7e1f1a606c061130a000431981c110d22044430814d180300bc01682e71801302e60589c089d3154c27487c6981700bc5e58b9698131d043e34c0785ba1032600cc01060d3016119899098070d441964c01914220a447a8bff806200b45fec52d0a8d2fee413888697f31e5444c897312852fbe30c84a70b952f861cc837c8e571cac0404b5397c20e9c4d280e917de26745a9899517ef0d341964b53823a046c0cb80e9062e2d4a5fac031005a152a5f9c7ff0f8e1d044dc4b53874e05140308985005e00b4000897d16a627141d683b3029a21844318811102a21a442081c101221d3c2fa8307173b226441689710f8d2d4e0dc802f005a2d4c5ce89a897df2f844de83a701d22674359899117de26545f8c34906592fbe08d811d062e2f3c4de4b53930e25fc30d85c70b9615a40db87dd084a131427a8b5309592fb635589b897d7254c5f4c96712c92f9e4a98be5904625943d84be3976a22625f0c003023a046c0cb8061000225f45d780fd109e2054431814d029e00bc01682e7173b0c1c450882911ea2e72451c74f11452e76018802d17392f7e1e4832c97bb2d0c44c4baf85ca00bc016831d114a20b444c8306975317ac3e54ba38bca158a441c6110ac50da630e8568843f00c40168953104623c42a34003823a046c0cb80e917462ebc0798ba9132a26441088061000600044be83a70552087c441881510c605341b4836506620d444de802f17b72f2c1814ba981d22e8c5d780f3132a26441088ba9137a2f5e1a8832e975303a40cb811b023a2ebc079899517ae08440308985000225f419982e7133205345d483d310c6135c4e2881510821e84048895105562f6641689710f912f5e08d811d179d2f4625485ca91471d44048482b9056228a5d7c211023a046c0cb80e900c200044be8bd1132a03f4427881510c605341738bcf137a2ebc4ce4bd1823a046c18c8bd097ab0d5c5e9c2dd04912f46018802f005a0c1c450882911ea152a5e4cbc911e12f3e017802d179b0c1c5e5c89b1793208c4a987a0978f0e6c0404bc5976e1e825e1c547178320a447a4bbf860e2ef647a8bbb923622825dcc96711e12ede4a88bb592e625c25d9c61b0ad12ec628e8658975f0d341974bad8f3226c25d5c82d11712ea6199898712fe0f441e780a4974f0b9c5d2c02f005a0c1a5d1c6a90d6626c43cc89bc974323f44ab897691b3253c46c4b9f8cce1e525cec52f0a8d2e6e3f785970c22196a5bfcb7f11352e66433888f9276223a5cbc2e707160c0a5cac413096a125421c88dd12be23325c5c4fd17152e4e13886ee9723198437b86d8971f258c5c6c97312552e2e16080a497131f943ea4b878cc21b7a5c2c75917071f7c3ea4b818f361e5c58f4b7f92ce254a5bec0f701ea2cd25bdc0dd14a924964a0892496f30f5c31287dc96ef057c2e34b7587820df25b2cb6515e52dce0fe8a6e96e303cc18f4b6f8ade150a5b6c21906392dae06e85550a8a2da65af88f896cf134c3734b658d462bba5b1c56b0ac22c625b0c7530fad2d7e41688ee968b004c0ff8b4496bb174c0404b5b87aa0e0a5acc6e90dde0a64263808096af0af40f94b558f2e2bda5a9c75f0eba02925a8c841169f01b440a8834969b203c0094b4b89521bb25a4c0df168f004c5a2c06d101e257c4194b4392e622925a0c83f12be23a238ec71d0e36020259fc4a7167b187c2e14b3b875a1f2259cc43515852cde22c84a3084d2cd610d821d1667004c048881312c22102598c84101212cbe3d68b2d904a25a2595c34f02812ca60838564964f1aac5794b258d562ada591c33b14fd2c7e58f8b2195fe1a8c5864b1f8d4a1aac57e4b1d95aa15dc5774b1996322c6e2c1857115a52c6656d856d15e9) (q (ReplayFast.packedGroup 6 0x2d32414c5e501d2289c2968829141e15cc5b54829816602c4037898b105203fc1a980e5028520a60748a270a5a02dc05980b10126273c50b811305ca032c0a1833506b6284c64988ad105224042aa855b0ade11246584cb5910e2542659c0f30aa932c62438a22995f23bc079882d11f21552652cca5060932b621a854299571cdc3c34ca98a5a150a653c5e70c6d3296443889899471cec3e34ca18a5a151264fc4ad0b951fc63f8878c993b17c43e34c9b8a5a151464ccbaf0f65325e19a87a0992b14c42998b46992708641904c9185da1e52236c55708da0492409c96110252d465a88090991f1a8c51c4c8d85ca0c7a645c6df0db612dc24a4c8981b20c125fec0dd17f920ce419806c98d302dc05a86b718d1321e3528a3c990b02d40598335067610141de8a1699071ec4640cbeb0f4131fe2968c7d81ba151263dc6a5146531e61a287a098ef0e9c1bd4c758852120a639c5a5169b1ac4511481190222d32638c3a7070a102a637c4510aa531b637b87ac98cf319c50b4b2f965e23ca635c335070a103c50f4c698f1a28e2633c3c90819319606e830498c7094c12d85b70b6a051c0a58493091e2d1a46ec95f11b90e8621184c308890e7e1d0807b073d31863d88963105a25c459d4c1b8a46306a5e3c39d178d317e1a4832a98bb1f543ec83cd1715316e26980810bb21cca62cc4cf0885315e577859915a9315662a8ac30b322afa62ac59d0b462b4a629c4cf0889314605980b7144e28bc2cc865a989f1a8c56a4c4d989a29d43568a68989b1ad43578ac8989701c403980b70e661e32624c341009a04a2623c6a70d5229a2622c5eb15d111e62b184790ad1310e0d281b108152d762ea8b5c925713e4276878a8b671ecc4b1882d1256250c36c85b30f2931063ac851b0f1530fe1e487d8987b0d540e881409877169432d4c3985ba101a61bc57117fd30d63c682b50f0530c622e8564985b088c1974c018c1e11742b3491d875a0012488c9b50dee26c2441cbb912a5218e4de886312220cd43d487970ad627046168001131a16844d2856b0b4e26b44ce833501d224741c2838b1332047c4ca8311066e220c4c889c505ba0f0c2034bdf8f962f3e3d68bcd976a258a48ec56d17bd218e4de89110002263448e89a510c62674074802f005a1ea43cb8bcd138223d441488a1060e2e5c1728999023e2652431c353132a0b944314bcd8ad62ffa431c02f005a0c1c44c882d1286218a5d6c75317112476000898d0b4224743d44911937a24445d689ad100226725d6c99d0fea1ffc4e089b90ada2eb248ec001131a0d644ce4911937a2694000898d0b4203a43cc87970ac626c44e085e5006200bc32f899d0fd21ffc4e289b90e7e1c043e3891d0d0923f65d08552918b255c47e489b96d2154a443c97311f1220e2d388871359087e04883b7108a24ec4624001910600044de8345005e00b43d089531046226c1838793043d22e6017802d05ca2f32424c84d12be21a2412c4dd179d20864888815812220844244001904a03cc4ca8883000203a46008335133a047c40a8999105a22e41738797186130ce1d3800498630cb44e083a7185f0e2c1b64c01904a03cc44180e91801308629a85e70b6d30064ca899d069a047c6008998983b0e9c1964825934a03a44128c1d0b3a26843cc86a71361307619a8c1d06722652412c883104a3084017802d005626743cb87a717ea270447888f5104620a442c88a102522e941858b9703720e14172899908120ef44ca4c21934a220c074802f005a2674610899505ca0c1c450882911ea2fd2412c883006200b44ce87f50ffe270441289b8985b26e45d6c031005a20962a588f3104a25a43d68701175930ae41188f10a9530a62248568984f10842304c2582be0e0a611c72101013066416897116a71f1c39b878a910730644ce8b53110530861a68c1c910b255c442491d976a2472032c74f0f8d018659687b0800717d43e64001800600042b9806500c226f260fc7250f19306e390878c90bb1c9442e4b2d965a22725efcbed17fd2ebe59688f280cb03a4001800101e626542b98065066a267408f8999102a20b44a182e710c71e644d8852d0cbe1e5240ac8ef17fd0196015802d0252019442c8823113600bc4ce834d023e26641b38306823f0ef4196411d87a60df2002c5f10f9500060018001000a01861a2802d0056306a002c58b000301840cb800112fa047418680fd109e2054431814d000603a400283a706ca047c0328985866a0cb240cc7c70c732ed44894065805e00b4015812906160c6442c4005937a01840cb800112fa047418680fd109e2054431814f029a214440c884311be269400180e9006200b408f8baf066a267460e8599135a14bc2a588ef11e220b4411890712e224540028bdf138900160328985000a25f42f585b50c72136404884970e9a1f3a60ec98712fe158c2b2832f065a06d427d8c0b857a02925f9c825122d2fb647a87b1105225b25afcb5f12e12ebe016802b02522164411889b174d047e4de811d134a03a44c3897f0ad626741a685630aca0cbc19684fb057a0f1c052411d934a000c0cb802d005626544ce811d06220c5c08f8baf137a162c60d4bd98c7e2f3e26f87c6975f00b40158baf133a220e2b587a90f320d5c4d886a91321047e016802b023e26f460d8591135a) (ReplayFast.packedGroup 6 0xac0284d5b8512356a692c0b71a4922b62d088ac984f012c6134c5980723162629c03918a51196025846488c7012c23144618096118202cc04500b1149e05b85268a5702dc2954529816e14a2071c03501c5039601a80e485c302d417042df816a0b7a171c0b505c5074e05981d283b302cc0ec4055808a015202bc04500ad075605981d49717012c5c5410f808e043a088c047022108ae024822a8227011c08944438072110a073c03501cd083e01b820e83af02cc0eb422d809208b2114c0490451111601c8444888f00e4223420d806e0832105c0370415082601b82089a8b02cc6a240cd806a0332688c4c31a210e8601c83a0901f197c334866b00260804407895f10f536860c485e31b3f01fc1d24d9d80a605025cfc6590ca607442d6494592ce25145cf4d9b894e1b9a6ccc1cb081d365e27f84f10f1536563c284f30f19364e02984869b230ce45b84931928224c24b2c9650f41363e02981429b1b081c1254d8b8e2e1a3a6c4cbc5193922764ab889c925b259c496484182ee102241acd790e9602444208961106a1eb437f86fd00d9361e21e84269b0b1104347496592ca254a6c1c1af06f9360629186589aff1c443898080907f20fc0484d7d851a09d26bdc6110fb135e61c987b09aef0ab4155831c9aeb0ed46b9c5f70f95036606c8393060920ee036890f107535c62fc85350aa535be0c386549adb1bd43d746518ca21e326b5c785099a1e2a6b4c1a90819359e5f488fa9acb328c5e68ce69ac703a41904d61839e102a409c813002523464a788d09abf09bc1bd4d5183ea3542467c8eb12c2233a6aec5a90f510336066817901c9356e0f7820c9ab3014c09c4d5783e20dea6aac0530b5205024b2c96712ca1eba6a9c7370fb93546378868e9a9f16743d44d4d8e8a1f1a5a0cb410121352e138837a9a93116c2b24d478c361f726a2c1a302ee07526a1c8010f51350640185250f1534fe4bb87c69847116421e848496b30e0c1bd817b16b11cbe3918c228e5b1cb403f872e91ab257c46a4d3d85da0eb41b64d3b967629fa69cc969122e1ec40b9863a9a6f0ed430187ca9a6b03cc2be85569a6713f43c34d31857609d2697c5d70bb20202696c5ef0c7e136c2a943e987f20fa41954d2b8ada32a2694c3c71a4f040c1964d25899a149a691c9450f2934866238ac50d6a29c2605c0491815347e3ad83d50fad3476169875b0f1532b62c0852f1959346e1ed87d89a330b9c1728a7c9a2f0f6c31287d89a2b280c0524d138d4e2afa648c1b10ad12fce6488bf3196520fe4af883e9a23108c2564d0f8f2a2fcc2a94d0d8fba1f541e1880c9a0f11246834d0b812203e4422893b10a5342617383029a0f03a42ab4d0587a60cca681c117194133de4b487b280e7190c03780730f2e1e642f18a33191e1e6451980b70166196c2d18cf69a031c0421a8cff8f5a33f65d7854291e7255c479491f92ae247a67bc6a7144531ee3538a3298a31ab451c4b4d969a28f43cb8c5090b7255c42d4c51969a28f43218cf70c6631444008a1e969b289c037807318f6178c32180b701662d343558cfb9472200c50f4cf992a6259c4b28cef8f5a1bc43c648af919622ba63dca2719de1aac51c87b918f533be3558a3919de33dc3558a390c8602dc05987eb169b196c2cb8b4c99ef01bc03985e2993f008c0678c9e99eb03742a54cf386aa101263dc0b7016a1e3404a80970e1e1da463d4c8f8ffa323a5ddc7370f9124fe4a0893e9107220c2a147f18e3e02dc05a87f091eb23d45dd830499e31cfc22888fd0f8d20b64168cda96fb0c7c5be831c9087210c04848f991f2287a677c7df105b02dc05a882c99db1b0c51c46398c7218ea675c9170c8133a63f18c3e9233246c48c4ce78dea1eb2672c02302be327a671cb8f0db533863f387eb19bf336c51e4cdd87161ec266dc6ab147133661e987d699af221c4894cd583e209d2669cbcd0f6133463d68ccf979a1f1a666c6c51425332e31d87b1198f2fa448a48ad816602c4083882986a60502321c07300de190c41486110c361772414c829198e28e4456870f016e02d43c687f9143d31ee05b80b50f161eec3c348ad915a31ec05b80b5012e025438f87690f0d331e663882899931d9c3734cc78d5622b2662c0dd060d330e2c0850d0c6d330618e8cbf92ee22a64ab88a8997b25dc491c957124532ee2c58cb181ba2f265e4854498d3041c1a5814098cf041c0a048298c8601cc03785e30c0e1782321c0970126319c31786431052287a633c07300de319c2f1860b0bc1319e3cb879b0f721ef451e8c6914652fce47d896712892dae2968451086a25c62a98b690a8520b63c6871f18f520a65138971147a20a42f2882d141e2dac513857118f12dae2b888f192a6208e41188f118fd23e605a80b3066a0cfc633482d8ae214b405b80b30162050409d835501a6284c65088ef105a23e42a984490d8e32c24aacbf312a925c651380b1105202cc5b58141141e15cc29685e500e601bc3cb85e30bc203743058ca1148a23bc41688f912e232cc50b832d19730e9c3e54cb7870a1ec25b5ca270bca2dac5078359143d226e44d8ca096d714b42b980dd194223bc41688f91966285c1a68a1e939f23e441689130c7522b63cb8a3c905303a4513852d0bca02dc0588829147a15c42aa88f9105a23bc2a184290912))) (q (ReplayFast.packedGroup 6 0x7ae0f58b1908d22bfc4d88a7113ea2bbc56a834305ce14b43d0895312a2256c5dc8907110e138648c85531bd618da234cb1908d22b6c53589a5144a27a4568834303fa14bc27044698a5a085429684691b6f26a44f68a2914da2ba4431c1fd068613863d08dd512a511a6173852d08d229dc32f887310ee244c4a8887911ce18ec6db8c790aaa16dc19d884888d31afc431421594de2bd41a182e71ba107ae6f18df1136229c44fa8aef15aa2b8c173852d03d62ee448089070a8a150c2da841f01ae12d410a8553110e244c31b84d91b9d107621c801311a508562a184b50a8a035c20f89f5136213846e741eb8a5a0b9c51889f5136223ec48a85530aaa18dc31d84db03221074439887710e223bc47385450a8616d406e80d7082211a425c8439119a213446e883f102203e424b821503ee095c0f5441d8c6e136c4fa89b1083a37ac47788cb0b6e16d40a584b31b9f19ac3338dce9bd710742a2854301ae11a425c8dea9be337946eb8b550f3e218c6f7c79714f137b617389069bd710e4466866b102137a61d78d0a9bcf21444214de39bc637963cb8adc9bc715b45aa4ddf94163766483897490c714bc1738dd911f624542aa86370c76218c0c88ddf066e0d0442485b71216378632f8874909306440a3814b037e212407c4ddf8cbe02bc0fe852f05ce21d443b879512162f0441585b70b6a32846848147096603741c38ddd837e376e40f886c9bb314bc1738dcc91c706fc24b88e310d9375e3cb8aea9bab0b9c5dc8319120e0c1c68486630cca037c06b8387102220cc6e9c4370a8537463d08dcd12a5373e24b881711c1373632f89069b9721a40df4dc98a5e18dc31d8825107221b40df816b02e216dc2a286b791e6242a339c99314261f1c39b86b714ea372448b88f310ea19cc2a14dc98c6e18ec28181b90f0610241ce885c9b8f254c4ad8bb91202241c48c85450b6e16d433186650c6e02f426c8b329b8b14d42aa4dc38686299a6e0c3430676298a6dfcdbf1b822b842fc8ad29b8317ac2f88ad09b7f2be456f85e715d936f6176831c9b7713c427d84869b7309c45ac4db78f422c7435f8a6f0aee29aa6dac9bd15ea280451d8b0d14ba18ec31b81bd037636ce285850716a111f623e87869b632a2c37b8a889b5f06bc0b14dad85760afc0f94dab951e2a945058b149b5309c46bf86e89b4f35fc3734da5814613dc37789ab04e5368e02580470ac9356e27d84649937326c54a4d23875a29fa64dca0b14fd2f8658586f716052dae39c86d893ef27dc58286f715f9282e1d687ca940f027c3b3462b813e18ba313c62b0142189a501c09d013218ba4f3c1b30221277e4f389de93ff06cc08949fb816201624fbc6f50e022bea4f9caef0b22295a4f7c9d31511279e4f38ad30afe29524f5c10b0659279e2bb859114a1278e4a6857712c1277e57a8adb0af229724edc38b0e02274c59687ae8aa3154419049d78dce26ac39a498b83de262a4e9c1fd172d2736254842693571b9c14686ee93170a2410449838ada326a4bfc56f16d5009e4dd802692c3269c4b0495f933e257a4abc99712ad253e4e1894e929b26bc4a6494b937e252a4a4c9c71291251e4db89469287268c4a14941931e250249dc9b3127524d64c989349253266c49449279356249a4b9c3bd17c102964c580a4921f262448740458066011201dc9810075232601488c892cf00dc6ad40598066016202ac03300a9015e0198056809f02a4027405181520142027c03d009d014601e8050814b260c052401f803e029200ec01d0149006e00d80a4804f27fc013496193d6009a4afc9e3004d255e4ed8026929f281c013494d93e6009a4a5ca03004d25265058026928f27ec013494393ce009a4a0c9d3004d24ee4fb8026926b275c013492993be009a493c9ef004d243e4e680268137026c01340998132009a025c04b004d01260248026808b0114013403b8076009a464c97f004d027604e8026808f011c013406d919201b2009c8c9002502464878090903b243c40e486f921e21ba42ac90f10a920e649d8838903f24ec40f481b9276206a48dc93b1251238e49d88e2902f253c40b490d929e249a482c94f120922d64a788b490ff253c43f4851929e2142418c94f106124264b0893491bf258446f488b92c2222a43ec96110f9230e4af88c29113257c444484d92be213243ac95710e9211e4ab8846920f259c691484b92ce212a480c967121122ee4b388ba90e725cc439483d92e620f2465c973120d211646588449183232c460485f9196217a064c91b0191239e48d890c90f3246c48044bf928212fa0f5c94103d51e564a6879490ef252c3ca4875928e1e52439c9430f2921c64a48794897f239c25f41eb90ee07aa425c87303d5211e43a81ea908b21e40f5483d90e207aa064c84b01910246423809090732114048406d907a01b241bc83700d9207e41c806c8027207c009481d903a004a40dc81b0025205e40b8012966b010459a4c5d80963172407c02f101d312e05a8c4a9827199c6094d5586b63572694c35b1aa922e61a58d2885970cec45c40fb807e03ea056c0ad05950b3605682cc837f02ac0df41c181560702164c0ad05910806017820081fb00fc07e40f9807e03e222bc04308ad10e60188438972b00c45ca450f815e143a027c02b009d1446057851080a3) (q (ReplayFast.packedGroup 6 0x79c58983591482270451f8a0505ce1e645808e8106c611cc56e85a11d062a446e68ba3914e25d418f87cb01d22e8a239c56d000a11cc4ba4e8386b216844174363938228fc50283a7075a0d8c5488add065a17c42b680e908e623ec2aa4e818b6229e40f38b1306b214b456e8bfb8b421ea2417c8b9020e158c196832f0c320f1400e822886c70e9c1d68e071521079e55d85830f42254c18c8115138228fc5028e7f1a12270451f85830f42254c18c8e05140a045473f82a1075e0ec44a88bb512b6246471f8e5b0bea20fc419882f1cc60eb4548834b074e25645fd8bb905ce0e141b18907080e079c16282330a8610cc0274e7f8b061e844a983191c0a38fc4ad891912a22ed40fb8e691cca0ec41d787c51cb50d8e2968add0f1e160c3d089530632381471f895b123225445da8115138228fc50282e705420e9c1d883ad075e0d8c72d8a910bea0d2c0838e630662084441e45098a1207aa736c6a9160514262848e6c9cfb14b456f4e6d94f61acc3cb8b148a131e5c2848e6c9cf729c41a28a470bca17c453581070ac6167c35e8a688a1314243cb83431cdd39de7038b188a131e5c17385b11cda39dc73785830f42254c4ac895112b60c645fd8bb512322e9471f8e05060e035c06e86bf1ce639d415083b1075e396c2fa8e63107e00444178869112620cc0df86410a12142c02780ad042e08ca72dc5830557396c0df863a85430b9c2c187a112a60c6418380dd01ae381471f8ba512b624644a88bb512b22fec45d87c90f9617dc2fa82a11cc620fc598882f10d2224c4198827037e053c32083710a12142c0f1804f015a08ca150c2a1054e0aac1198371029e1b1c4328831009d39e639f8b0c9cdf1aa47374e778b6200bc0fe81f703f639bc2c187a112a625444ad8319176a246471f8e731cea399473487c507620ebc72c8e638b061e844a98bb91cc539d63cd89f49cd3160c3d08951176a1f2c2fa85f70f92254c18c8e3f11762ee40fb802f05ce39a2739c79b146139a672f8e690a62150c738c417120d39a640d881710ce210c0a78e689cdf1e6c57f4e6d94ee1e6c735c6a514e139a615383709ccf20fc41984370a9539962c187a112a60c6471f8951176a2ee43e387c90bee17d41d78e63907e210c419842f1cbe205a730c5830f42254c18c8e051c7e256c48c8bb9133a278450e82e70f9234ec1d7883f108621a4419842f1cbe205c0fb830701ba29340df81070c82158c284859f1555397e29980d7179110be298842f0a85379e18f8d771bce03ea72ece1f151d396e434883f1cb3209431b4e578f362aca72ac5830f41394e722825e915b285c50788ad144d394639f8ab69c9f198456b4e4d86b20d345244e4b886a152a724c2151bba18ea723c59d09113916298866d10e9390e29685549c8314b443a4e3f85ce0e2406f83049c7b06a42054e3b803e006c0244e398db612dc36f4e37904e222c12f836f1c6b02f40a74b55837e18f20f5c1eb16aa3852718c6690cd62cca6eac6b314dd2d560f58b549b8f1cec59d4c978e7e2bca0f5c1eb138a28245218a7b162e2bb42978797162a0d0c2c187a112a611cc3cd8b0288e707f46ea41eb83d611cc64b8dc70bd638c2719c3431c0b0b9c7024dc788e60d0c2c187a112a625444ad8bb51232371c718c6bf15c638be3cd8aea9b8f1f2c1d783b1042a1f1c4808bb905ce14bc1b28dc9120e16d42a185450c76002c04586d5096a037c4714c979b8e2bac58985eb192e1f2c50583a706ca2a4455d8a5f069a381a64bc5eb0a5e270450282e712ee25d44bc88f310ea240448c8c7d0b6a16dc0a3814b0292325c713c7991601371e6e38e270bd638a2716c73f167538ae0fb81fb1929389e7138e298f2e2ba2713c7cb074e0d843cb8dab15720d9452e8e25820e0d2c19643658a5e0b9c1a080dd18fa23bc47b88cb105616dc1b283049c470d045dfc0dd177e31f26e3c2e712ee25d44bc88f3120224643cd879715fe26f45008ae90a5e17ac43a8c7d0b6e16d40a3814b0292325e20f86610cca204c009886b11ca06fc31e84b309b2125a339c5310a662042239c2e714f229b429785eb0f2e29dc23986730f3629c2339c5eb0f96299c1d783b1074e160c29789d5132228446e38c970ce511ce2c1897712f223cc60689190a8a150c3d08c790c6e18ec0698473066a370452381b914d2167c083813c98fb161463e4e218a7a205a70fc1070ac538763598ae89c3714ec4834e19837e190210bc21704262cca70bc6b314f538565378e138d662bd2708ca791c1f1acc5894e0d8d6a2b2a705c1b90815382638f87829c0f041c1964e05870e07ec18141eb9b7e07ac338879b15d62bdc5028a3f13822b7453c8b170a5a15b417384e10f960ec41d7879916260d0c3d0895312b62ee448c854501ba3722270c56d0a5a25dc4bc88f3118a138443a4e0386861e82700c8bd1216318c1b54dff8ada15bc5614dfd97421f1a6fdc3ad16d937e61d6831e9bef199c3a289071beb25d43e34df38cce2bea6f8c74515f5378e1d883af16a1375e0028de112ed37463548a7a9b6f03a41964a2b82962d1a431c813109e03e210ac0af015618fa0f5c1eb1b9e28ac58c821515a214b46db42158a5e08542f38adb14d6269451289e910c5373e5778ad50bce2b8a515cde516aa179c6eb44699456007c00d801d124d) (ReplayFast.packedGroup 6 0x53c2f9818f0c750eee2b683bb0342064c31d43bb8ada328406f8d2b082e39dc29682e707760a941b7814f10ca2184428881710d203e433281bf0aae37ac32043bb8776231c4378091037e34b2748ccdd12d2303444e8e5513a62c54417c799160507fe0f381ff105e28bc5378e151d223ab419b8341150e2ac452a8e8315a6180c757ce350f953ab675787cb1d5a25da757c2e70716066c1b688bd1d5b22744e98e9a9d233a443a88e350f913a4670a8a6f145e28b44f885b11d220cdc1a08a87156229547418ad30a5a38d44f88a2d07161f2460288390122219c4488cdd1d570b9c4b48963113a21d45d5836d06d607a436b825f00ce07ec754c14f1d43035c1844e91915a301471ace8512e922b61c5883910ce3374173896912c622745d58e3506d920be2d882e7071633744b48963113a2eac5da836d06d61f243e582a70bee17d473d882f0ad622b450889d51072219c7488e34915b15ac4b485b1071622b4748c3350f513a3e7528aac915b0a9c44e82e71a1238141828e3503ee14fc4338875111e1b5c12f482f99ba258c5da87cb0bea17dc3e4838b05ce2eac1b582a706da25b448c8969113a23cc5f485b117ea39dc4178a1113aa20e45988867029e037c184854503be37a2417c8f31cee1f2c2fa85f70bca1f241538005113a16c41738e8f066e0d044178a0d13a23a82417c8ad1cee16c47488a7f13b2285454188390b42219c417814f03fa3a9e06f83089d2339dc2d88e911d4a2894750c8391662219c7504ea58b42387a748c9e11d0627a2747c8f31cee1f2c2fb85e50f920a9c002889d0b620b9c6848e3f1c0a0c1471a81f701ba21944338e8f1d22223c2d0825f1746158c722810713b2205a73dc5f50bee179466e8969181a227447985b105ce0e2c72e8a1113aa29dc41f8b310b06395443d88271cee37040a78e7b00ce037c33883091d47077c1004e5d99ba25a444e85b107163a8c2b58b190b0616145008a3b14ba2cc44138e35066e397271ac2e71c7e38d41824ea399ba25a444e88f305ce0e2c5fa8dd70686280451d8b31104e39dc750c14f01be3a7e18485451d3307dc6f44e778a66035c2a24dd799ba25a44798bf512da24644b18bb5181a2274173838b1caa342471f8e05060a280451d81f701ae375a0ffc1e7075a39dc0ff8a2f14de2a1c5588e99068229547418ad30a5a1e6457782e719ba37844b44e9d81ba23f41824e9b8f322bba74cca6f1d2f1e645778e9393a623f6415896f19b913a630084e888e7180447e806483ff0ebc1d683b1071633744b4896312da23cc44e88c5176a24642398a1314c6299c0ff8e8d0ada16145358e83148d3a364ea899114221e7c173842f107e2cc4458834701ba31f41848de903f21e6453841ff94ce0eb4531834d13aa26445098a11075e0ec41738d091c7e0c1406b80dd148e07fc2b68e8314d507fe5da8e8d03f207fc6eb44739d260cd42398d5d8ad61ea2239ce9306820cd466e896d1232258c5da8969113a23cc1d783b105ce0e2c5fa842f08e628344e8883f10d21e6452b81fd0d820c2452780df037e18ec2f88d4f14a111ce4b18bb512da24642178969118a227447983ad05ce3a340fe86c10612035c6ae85f10a5a155410a803f08e535765fd8d5d157d3a3674685f10a5a155431b855310e600fc6f54e9399ba25b448c8963176a25a4462889d11e60ebc1d683b105ce0e2c4e98ba51a1238fc702830503ee035c06e8e930ad615b474a882f0f322aca74ac79914ad20be72688ad0f322b544178a889d273a547498a1d13c2375a74ac5f10a5a155410a803f1bad3a4e74788ad1d221e647418a889d2327a45128dd69d1f28344e88dd69d1b1e643d485a115a939de1d783ad07620e9c3d583611cee29bc50889d514ee298c533858319ba25a44b1896d181a2ed448c87a118f20cd45238e811d1717942f88a6b020e158c2cf8e898d6229a273bce771c253a1e4a98e8597d2337273bc3af075a0ec41d387ab06c233744b1896d176a2464732833506860d045008a3b15722a3c52e8e771cce3a0631d87c70c6e06e426f8409081a20fc1488869074605a40df4e678bca17c456d81070ac6167c7064e6599ba25b448c8963176a25a4606889d11e60ebc1d683b1074e0b9c1c58d091c7e38145d2830503ee035c06e8e55140228ec5478a5d1bae2ae472cc34b1ced375e6eb842f8bea396206ac583107e2cc406a8de91791035606d80d5106610bc4094bd98cca198c40945098be2390a0f3c1e715ee1e5c70a41eb8e8a2bc20f3c1eb0a1229e458b81e717b2297a731cc7d1bd314c4299881297b32f6458987990d522c026ebc83f1086205c217883297b303741a08585138228fc50282e70b6231e44a9895106322ed471f8e05060e07dc7348e6507620ebc3e280651cc50d8e0f8827283cf29e452089c1140a0b9c2d881e7066a0cdc1a18a9116262aec1b187991d062c0456e81fd0be215b42968bd9000a25dc4ba889d118a21d445d83090aaa1994331836d01be035c40b819710ca053a5ecc52d05ce0e9c19680e90aaa373447d4473876237a21b1ca7903ce0d0c589833715222aec19a8a41138228fc50282e7070a0e241c382ff0f323a0c5808add0a5a375c296856d0be20e9c1d883af08120cb40dc80e90aaa23ec43c8887177225e44898bd91ccd079e55d85b114f2)))) (q (q (ReplayFast.packedGroup 6 0x388c44c85331bd22eac128836f00ce053a6daca01137a0d042c280dd022a36d448b88f3113a398c0fb83069cd30d042c280dd17f631e406a895b123210ba4aac95514f229dc5338e618ff2396e3558a7499130b9c1c48c8892ab0d042d8858501ba2fec4aa87c91cb2022606e8585068217d42fb82e718f203544a98089063239a41834bfb815e02ac05486410252216c48b4955875e17d42fb8bfb01ab03742c2834105ce31e4437895312b62ee418c8bf7174e0c1c0fb80d5007e00f4092406383ce018c53c8a7712aa1f1c53387f90e7e29d24aace8b148d018e0f380630f960e9c7098e5b1476255410a4e5b8f8e1b1c72ccb131bf32ae43fc8e788d8f1f2c1d783b1068621bc6eb8e0312a6256c18c8919174e396c31d8637140a27840df87f910d627f42858b4e80c717940f38d0900c61f2436380af015628ec675c64112ab255470140638bca34240318e59015e02ac6754d098ad6160c6848b188d8f1b1c6068e0317f72c4c55c87f90d5e2c32363c5f10bca0b9c45e86c70712375c1b68a5d15b6051408385cb0ac615a421284f50b3e1182363c5b10d8e29744c689d105411b1e48b85f10b621b1c56d89a513d20a82363c5f50bee17942d881070ac6167c3638b1314022ae456587f9161a1d0c286883f1bf11b1e1a18e0312a60c645d382a10d8e2792150c3431cfe0a82031c3a71c2639645fd80629cb330347018e6714b9384e2c18ab91cb229725fdc5f11bae29745fd8ada9baf0d0c3d08b7f1c7d2fee1d38e07066a0d2c6eb4063922e17c45fd806300d6384c56d8b1b13d20d0c1dd4e138bca39842f2886f1402297408385630b3e384a437c34310dd384e48b83af0bea17dc41f8869037e1904709834316262b2c2868b0d0ff22ae2709c06b00c60eec7334bfb875e17c42fa85f717f62b7456d8b1b134a27a455687f9107e384c56c4e819b6638625fdc5e517f639862b585831a13158c0838a5c97f72fec018802d137a152c1a18bbd174d2fee1d785f50bee342419a8dd7069627445fd883f1c2736cc6fcc8691c31375e3e285f50bee17947308ab89a1334245008a0513c21fe436289fc9a130ebc1d385f50bee20fc43481bf0c8236cc7038bfb94be29343fc8a5a915b0ec41d78b308dab0bb46fc44d98982149a0ffc35917f5079e0f3838b05ce07fc36a8a7b15da33744b18bab115a0db40a3814b02921362471c1170c75136666e896d1232258c465896911e62bb450489c515f20b9c748852f066a0cdc1a1834110ea2a4c58a8a611a1216d46ae84d8915b29ec1d38cdd12da24644b188cb12d223cc5768a09138a2be41738e910a5e0cd419b8343068221d45498b1514c234242da85b7028e052c0a484d90ada381c56f44d9883e18ec31b81bf09b221a4471866f10211b560ff836103ce1eac45686d514de28444ea8a6d1d7e33741d383b1075a0ebc4b4896312da299c47988cb176a24642f587c7066a14bc63e85b51d0213942c1883f11620d1a36ac8ad03fe079c19b834306821b547098a8715ea375c52a4e139d7e2a145748a531baf342475746d5915a0d041a1833703fe0b9c0f383b1075e1b544f889ad145a2b845438af514aa34242978cdd12d2258c43a88cb176a16d42db87c709ca052c5988bd91d351b56456834106860cdc19a81ff03ce0ebc1d883a706c21eac2598cdd12d2258c4b688cb176a24646eb85eb0f8e17ac47983b105ce14bc43a85b50b6e139436a841f028e3574471c5430c7618dc25c88e29baf27b45148a85155e294c6848e810ada381c5684d098bca3a946df44b3875e0ec41738ae9140228ec29785eb19ba25a44b1896d10ea232c5da89190b6a16dc3e384e50daa107c0a38815107223944368497037e12cc31e48ad83fe0b9c0f3838b115a29bc508899113aa29b42f58ebf19ba0ec41d7896912c622744658bb51a120c143e38dcb8a5e035c43a85b503c23af2456c1e7115a3a5c70948ad83fe22b40f34171842a10bc31d883f02e2372a456c2e70716375c75f89ed145233744b18bab176a0dac3e487cb180a0a9c2fb88ac9d7f17ac7574c4599ba25a44b18c0d176a395462287ca9baf375c1d783b105ce0e2c66e896912c625b444e88cb176a24645d28d091c7e381418289d303ee035c06e8ebf0bd614bc3e385b510ea139436a841f1d86272624b88e500da27240094ec380be12cc31e81bf10d220fc760c79913e93afe3cc8ae29baf0ebc1d882e70716375c66e858312d2258c57489bd140228ec44e88cb176a17ac2978d09060a1f1c2da887503ee035c75ec4e5083e2cca0cbc1970182053a75dc01d12693ae600e894a9d6f164463c42cb8596265207cc96d123218ea062c5590aa6031407c4eb59c0e29aa29cc0bb0a721552759cb4f085e2cc2758c2db0f193ab63a28b069d0707ec184423184620c22246c3af07620b9c1c585f50f8a210c5988817169e38dc24686fd0cda1b62000c02d005600040924e33820e04fa1ddc3af07620eea696c1f7168d2f2e29c80c10aa90eee3d08953063238145a78b310bea25dc48b886b07762cc2437cbcb1c650eee41281bf0c7d07fe2d882e703ce0e2c0ff8af9138a28245218a4514f633744b4896312da23cc4628bab12323a4419b834306822a4c58a8abd14c23a0c56f856d0a5a34ac6508e7710ea105c06f83bb06da0dac0f4881710ca) (q (ReplayFast.packedGroup 6 0x112c0624067817603ea031c1e700c6019c04481718ffe2ac2044c06703ce018c0b88af715e6022412882ab8e7e1f22128c38b12ea2fa4128408983ce018c033817115e62bdc53783ad150e0aac2f2853f14aa33744b48635011222741638ad28113168404442c793e226b451688ad07160b9c2968875058e3a6a31ac5e51d4a1804569453f8682276c74d42ab80ce018c0f3817115ee0aac246cc1112c50b1e0fe8ea117b10aae1c582518f5e1c0474d41718fea2ac2033c06303ce384c1c5806719ba25a44b1896d11e622745da891902e21f2439f8a750ffe299a0b8c2e707620eb41d78a6314ce1ffc53a8c0f0bca17c45358ea5148e03742c28e8d0609019e709806303ce019c75f838b05ce39fc75785e50bee17d42f88cdd12d2258c5f488a9176a1f241558171141a289412885a1066e2e8a155c03f008227444f483251d4a27620b8c2e712c62eac1b582a706da25a444e8e69012220e4598889110ce3aac2998de9029e07dc753406787160b9c1d383b1075e019c691899d143a278466e896912c625b4479889d176a24641188a4d055610bc4568e9f02e217942f88e8e85570d4c2b68e07155908c61a08c6480cf0eb43ff80670bca17c473f8251046227444ec8ea513d109465068a151d4a2892118c3ad0bca17ac2f884df05ce0e2c66e8969113a39a44b18bab12d624c449f88f30f8a17d41d783b1115a210c41382ab0462035c06f814f06de123438282c704a21dcc6f488170c6a21d420b8542891b0b9c66e896317560e2c1d880df0bea22b441385eb01ae053c1b783af107221b44b4889d1cd225b448c896b1262123474081e90a7e21d226fca8d14b63a9456c42ab85ce0e2c73485eb172e0c147028e3f03ee035c246406b965a0c12033ce7f1b9633744b18bb50f8e255466e896d1232399c4b18bb50f8e25a444e83af07620aac033806b10fa05c42c0874f102a33ac476863d0ede1442155ccdd12da24647338963176a0b9c1c58969113a0aac06f823085571f1c173838b113a39a41d783b105562d540fe830901ae14fc43a8bd910d622b40df84df0c792d567458b551d05372e66e896d1232399c4b18bb50f8e0b9c1c58969113a39a44658bab075e0ec44e98b97060a38140fb89551b960e2c173889d060a037c3e382e70716227473483af0762035c74588ad1c6e39144094e8b8e823a0e3cc8afc9cff0e2c17383411d3939ee4b4889d18c939e629b85529cd300b401783089ccf02bc055863c9ccb337466386369b6702bc6d94e619cc229d2731c13f028205fc0eb4e618f3239763518a709c27018c6f7806303ce1e5c7098aba9cb303a47214e158a5a154a414c1070b4220a25aac83910da2d52709c7ff0d5e2c3a6d5c8cb122531161a08c891c0a2d3a43ec2e7070e3a0a259c4f5095905ae6d585c280c7018c0b58a7715ea21f41a08337151e311457484b31d7d311657a8cdd12da24644b18bb5175625a444e88f307160b9c62287cb0f920db41b58c050bca17dc1538e5c988b297451d8a01137a2bd417383a707620ebc7338e1302e210bc18485451d3222b243ecaf514ee0e2c1738e65188a33744b18bab176a0db41b587c910fa1f2a1ddc813115905ae70a81e700c61eac402876b07160b9c72c8343068a28444ea8a470b0633744b4896312da22745d58bb5123205ac2f58a6d07761f241b6836b10fb0a9c73d416b8f960ebc1d882e7085e18dc31d8171115a20fc184887d10d223a40df806700d205ac288836f0d7a3a8a72cc0631b933a1c72a40639c2a018c0f38e5916262ae43fc8dc89cb325dc6068e611cb229e2730c977181a39642c187a11cc2370a72cc5831c05388e583866115fd376e31d8637032206fc2858dda9c3313ec3164df98d66291a6e4cb0d0d5e29da6dac1470b6d36ae0d785c896ab36cc5aa4ceb837e20e44364bfb844e0caa150c2a10f411b1e3628ad886cb1acc53c406380c63852044c3ad1c3e2a1a031c2e703ce018c04487cb0f8e0ec41d7836514f228444ea8a6d14ee299c29785830ff229d46518741115a237c5fd834519610d9636387cb06ca36d2363c7c70d8e39625fdc52f1b92245c48a88f310ea24042a185b5082e12d424b46c78b06380c36382a192b6246410a40898bd617dc2fa89a913da28a45368aeb15d2160c044886f1c06375c150895b075e246441c8aaf10da1fe40df8ae71b6619024aac73f13f90eee1d68e8b14c5035621284f508c1018e2d881e706c2018c06a8a0b1b56298c50a85831b6a1b1a06ac2e70bee17d42f880d5142226444ea8a7714c6160c6e087a1075a2cec72f895312a22ee418c8b431bce36f46bb80dd18fa2cc418381dd1bd103561dd83410b62161406e8bfb12aa02262fa85f701aa0ebc04443bb877602bc0558a3b0b0633aa1ddc5b1077625565898a8f1bf22cea1ddc2e70b06375c701895116860eec150803f00820c944ec42a18686160c701895306322e9c15043bb8686380c4a98319174e256c48c8c0d0bea17dc1d683af1a462a444ec87f9107e0eec54688690a163862031c5b105ce079c03189550f960ec41d78db514f228444c889d514ee299c1a2858318f203743fc895312b629d418c89191c7e0c1431b83871b6536d61a087cb075e0ec43e382e70b0a03745fd8e69162626f45008ab90ff22c343a088ad104e36d41c381fb1c0a) (ReplayFast.packedGroup 6 0xd401981c5020604e276ec1ad07b93b6e23085689db31c6438b80809daf0864334832101ea205a76ac07d00f61cca769c45308aa2cca768c52f18f92136296857310993b3e386878291eb14b42b980dd11ea151a766c525090d3b2e21084649d93149432e4ec7920e229a762c57318fd3b0e1be828b07053aae15181e304b93a9e3c883029d2306a40e94e8d87a60dea4a6ca2f003a006c4a64e838b8e172c0c484c501012d160fc8b449cff0e4438487ae9cdf199417489069387010c5a789c29cc32d0c439831f063a19a407580ef1669389e1c58bbd860a2ef42a24e138fde35ea6ebc1ab021d270e27381a1166121be18f82a906410226029848480b3022443e825110de01642b583610f560e7c40183ad074e375c5478e7f14ba16942cd81d1069627ec20682910746061409c80e91386258c66e4ba5803a007c02349c395b614b4565888708a2155a02cc87d04a20d8404487ab10de0e7c40183ad074e190c4e18ba50d7e01645474ba5938621f4128836101121eac437839f1006190c1d683a71512016670980591749384e73f8088938721f4128836101121eac437839f1006190c1d683a713861acc547805914b938160e88142988b17f4032486f811221f41288c451cfe0eb41d3886f1baf15ac7464c4581120eb41d3887d04a2311473f8dd70d7e21ba6ebcab310063a9a622c3ad074e21f412889c30d6621be55c880310dd270e044838b10fa0b9c128811506822dfc4df8a3d157201544e18e0c974b297435f8a569387200c321852509121a1c22087830f1a1cdc16d8081039e196c2f28ccf19b921be5478c1114b91e062c9857d15b502261d6887d05ce0944044879715222aec3c0838510de15ac2d385990b46297c56e8acd01ba08c429688a11782151c21a8e2690df1ff41dd47818f2e1ff41d68a9115760d3452089c1138628fc50283a71cc2102420381b9039e0b6c04084b101ba0eec2b585990b462b745668e91189225dc42c8319188a22b4225c60100c90eee1a687a881130eb443e82e704a21e042b58e05070a02245028a3f13822a4455d8b130686380c4a989510632221c181830503ee034c5bf80d714be16942cd81d1069627ec5668add027214b40748e430aae180422583ba811339bc3fb83850ad60eb41d882e70686380c43786bf12a6254418c8887174a0c0c18281f71bae037406b879b156627d44d98a311466295c1cd8bc70b4a166c0e88d2f0962148c5628ad50cb220cc2f280889c1f17f43e34e059c1e39bc3fb856b075a0ec41d382e70c660d0c701895312b62ee418c8bf7174a375c35f879b13ea3a9c06e8e04973b17e456a4781875a0e9c43e82e704a23a0c4df8a3d16262ae43fb8781070a2f1c2eb85230e4a194c32e85e507f607443c48a5d0e6e2e7411847818fee2a3c4df8c1114ba0d0406e879b0f022bfc2e781fd15d20c1c2978e129d070eb41d382e706c20d0c741838516fe3aac5208a911576297c401805983a20d2c2068291074606240c2865d0286149402c4eab85ce0d0c1c28b7f0d7e0eb43cd87f70c862acc4d98a5707363aac0e88d2f1d7b148c32e4eab978e00cc01a8997131e07441a581429d070d0c1d683a705ce3a0c35f8b7f1cc21fdc3cd8ea795662a246088a569d070d0c1d683b1074e0b9c31983891d0628144e08e610b160374701895312b62ee418c8bf71c0b0c1c0fb80dd0b16397c63f8bc91bd23812741c6bf074e1fdc321879b156626cc3c087bd1d051e063fb86430f8221740e787809d3f0b6c2054e998a5e16da741cd2f05b6102c327878c9cc32a4455d8a5f10063042729c2db0f111e0620587810cb93816427886b01fa0704091487d854e21f25bfc58b01ba31e45bf83049bdf15c47214d4383be09ec12f487d9cc23a0a0f0c1e1040112362b8852d0aaa32d43d042a79bde094443e86af054d049606e8124854f12344fe89b9146e350c70285a714b60d041534e05946e26e44fe82a706822adc74c8a5a854f0e2c1738cdd12d2258c44e8bab176a2e5c1828e0506d60db43e48c0503ee035c0cd82a71086024440b88911ca5350e51b89b913fa350c2b585a70b32168c52d8ad915923a444b48cdc891b3a7c2b585a70b32168c246838b05ce296c56c8ac90462037429688991142221c5e0855308d6151a74fce9f091b123466e4ea38cd221d2750c79914613a7e7578d43875a2a3455b834d1a853a367438e029d17258c46585b492df23044b74def9d163a346f74e9d978221da74dc66110e93a66400882186b21ea2302c8210c093a5e6ec87c89d23013429680dd06820b9c479885b113a21d42a38125060e32247028433082e03b46964e8d9d161e5c74687990d762c02747c66f102d3a363cb8b0e9d1721f4741ca750d5629da740c6130c1e38ea734c0b3016e2d3432c4e67875e1cae3a187c88e531ca43954c1183a20d2c2044643982202cc05b86430cb938de0e8859b18d1384e44c8dcb8cbe21ca681c52f05ce035c0a580c8982302cc05b865a96ab010c01f8556965b01b4476495585ce0e2475348e3870a102243ec6af0d662c32426c0dd0a8d0e361c687f58e0a1eba3b7c8c511e6340c721463592ee25e447988c5123232844718e428a7f0a0c3d7425180c60942163ccc70c79094653d8e6d14f61acc3cc8b1483cf03e466e40bb906220da044c84d1022))) (q (ReplayFast.packedGroup 6 0xe63fd89ff136600a41de83c51336029417385190ca6173c03c40338bca32e4014803900660054196832b0222157c3078481014a1924158840c806b268c4cf80291dbe3dcc01a80749ee700a41e48ce90fc60cac3eb82bf1ee501d64d7899f0052271c03a832d01d2041c28489a69e8b0afc7a24f818a6a3e024d1c9a313fe1a9c4d94f878e8a1f22779c9ff1de53e1622e84829f071a944a54f818bf215527bfc7370dd13df62d187a89ef7279c3ec4f798f2631f260ec0e918393dde2fc87ca9eeb1f7c3ec4f238a6a179c2aa4f079e0e252a096c12d0051199679d895e825b1684719407580ea26ba03bc0291dbe0f2419687e900ee1ea409687d7081a19947914f7389fe029277cc017002a006478389bf1df224d41a0895f131e27fc4d98f290d82268a77cc9ff1366006400b80151dd20cd477c899e9ee3129c3aa86e69e4b17943ec49b79e4a009a03ac0291dbe01d400c8017002a0e9c1e483bd078a271c0b080a50f9600143e485eb12c2249c5f78745136d3c1e4ff8f069edf14b42ab4f2593fe3c9201ac5a500693db62e184ff0dcd3d763ae861f0fb906560c981950f9527fe00c8017002a1e644a58f2f133e006400a80170f32252c7ae89fe9ed70d2c7b4c107023d3d9e1e987dc9ecb0ccc1a581109ec70af41144f6181d2047a7afc7ed1eb53d7601483491df13d6e1e487d69eb31acc4a54f578c8213742884f558f423d4e4a98f5197d21eb27a7c573196500a6014899e9e9b1d4c4064f4b980a379a7a4c26f07053d1e43f820092bb22bc4ae8e549e8b0adc3744f4384de1bba696c2c107c12d6e1378b5a83f707ec696444f8c02113c2a94f418e761f22780c03900663c0279fc7cb180a181279ec3a506f923d633388769143048c0dc865688db14b42b980dd11ea0c1444c88a1110e2fdc2364e4b81ba15cc18288a1178231fa657c5891c9526ee297857318fe17e46574029937626cc0148799137d3cee77c8ee89e530d6400c8017002a16a47748f0d8ffe1ea24ddc029137626fa702c06b0f5d26ee35189bb0d52264c1ab8ef8932f1afc49a40298032005c00a802913fd1d2e3a5883e93130ed418f819f0f95260605e814c8feb0e443fa43fd876a03bc18f40378f4232d42ab40299e760ff44e389970066006400b8015006e3cf416e8029135e1ac44a182451a820afc11640299e7a00a42c88e05131d00a619d82e51312260401487a112a625444ad8be9176a2d0c48c87b10f5a35e46ba842f07221bc479489b30e0e3c3279ec019002e00547974f3b8032005c00a894f0f363c1a33ac8770f2a2f0441585470d020c1a03cc0150032005c493852f01ba162c03a80790bba3c8447788f710e620ac33a83069e6717ac3e585b7074e05141be467b8cf6241a61cc7f918713bde35f894a9ddf15c43d04e0586aa3be2700c65f1a1d36be38387ac806b00d40198e0493ff1acc49a43fd932e006400b80151dde3ccc77b83fd074e0f0c1e583cd014a188c30f861513fe249a6d2c87519ed27fe4d38535002a005c00c894f13360bb42f28989130200a46d289b713fe26fc3cc89b30716198443a8e0093ff26bc00a801700323cf44a749e38e661e0a1fec015002e006477b894f1e66179477789970fae1fbc3f487ed135e252c0138daf0c42186c30f89a713fe278c05283fd1e753b8e209849487fb00d40198019002e005479f83fd07f204e47714f3f86f609bc4db833b1e72339a79dc015002e00644a7899b067632066408cdc9b5f26bc00a80170032253c03a8daf1e763cf6798899a9e770df41c2833b0f623ce64b48f15981a395277bc9971dee006400b80150f2e0cec4a54ef7932e3bbc7998ef7134e1f8c2f28019002e00543cd87970fae26cc4a583a707860f2c1e682e51e2a15c40528da5136e19844838d0f114e1a6c18e4ef78fc63bda799ceef1e66265a795c52f1e553cde1f586569e6b03dc2aa4f33802e005400c87dd0faa0f0c3f787e30fd2266c4d7894f12963cc619d8dc89e5f1aac0134f2d82ba3cbc2e54eef8032005c00a89971dde3cb44a5809f006600dc35589bb045a1acc4c982dd04893cbe37283829e5b0f3400c8017002a1fa43ec85e50c2e18940d981a9135e269c771803500660d6409c4f2b81ba389a777ceef0eb60ad415f8019002a005c0138033006e091435789349e5300e401b868e9e4f21cc4a84f158032005c00a852f0a5a3c52777c0a50eb213f42798019002e005401380390066006400b80150d5a3bba792c6a313653c8e15a82e09ae70ec46b94b7f868a2dfa790c019002e00542e789271e3f14bc2a24f1d8ae2328278dc7e10fa93c6625c8ca89e2f167c2b14f1592c2186c4934f138c161f62788c38b12c93c3e11283c506613c365a78b311e170ecc6bb87c89e1309bc3744f078d4a26ca33bcbe90f5a2ee448386770a853c1618386830a953c0e28881bd0c813be601980371df13c0629284889dff06d40d7837e9dfb18545c24efb9c66258277cc2dd049519963ad87590149198e331866510213bde3eb86250c460f2c0524e33806a00cc7194ef58d5224d2779c6a913653bc643b88791a693296296857301ba32946594cd78a5a31bc66b8cc29ddf120c4a14eed87861fa43ec4eeb855a2d42774c6a3004d3b9e21b8431168d3b9643989629dc72504770c56d0a5a32cc5b48c7c9dbf) (q (ReplayFast.packedGroup 6 0x4665a98a1f0232291403987f1148202dc05980b10c8620044018a3d14723be45a686550bca1db42a280d302860d54666476d91de23cc5da89690f8e1db43d64b53943e15ac32188011006337a47cc4330a8501be05980b100de050c0a080cb01c90466670811891e316d43d687f38916323a08cc0730c86029e2d38c73147901ce08c8a450fe6283c053857311e201cc51e88f90f4101ce3f98643014e14b45078573016e02cc03985a30cb2288c2f2882311f631ba411c57310451b0e33b843882331fcc05b80b501661b0c51c8c6b0cb217945a980a7016e02cc3f98c6b0cb21794321852d141e15cc4bb88f3118a30342aa8553089204642d18f72823314b450785730a9a02dc0588a3d0b5a1e8408c8c750a8d31ae3f88a41014e1fcc5078573016a02cc0398a3d19f225dc4ba8c0d17d21e8463587b099f31fcc03986c314721fc45208cf90fe6190c053854d0b5a28f43618a39141e15cc05a80b30f42287c19a840d1a820e9c5dd4cf9816e02d467c4d0183e20e0a67dc74319db0ecc3e440f181e2180c2aa44e9910e2ed427447f38fe633ea4b8c7510f911fce3f986c38d86288c053852d141e15cc05b80b10d5628f403985a31df612242438429089225c2361c0a70a5a283c2b987f114821b0c6808ced147923c60538a0f0ae623c23f9cce11489029e51380a7147a1fcc676c7991465323e37886e698f72ebc78f47f3991e3cea053ca0f0fe6162c5a68a270fe229044e580b70166029c04a8093130e025c67685970caa17943088607148a11a429787a11792254c4a880db17722fa44808bb50a861ec43d68e990b6a1f1c3e584b518f533b650787f31cd2288c50f880319d939a62c58b4d144e1fc452089cb016e02cc05380950126261c04b86430cb239a42cb85e50c0e291451184690a5e1e845e4895312a2036c5dc8be912022ed42a187b10f5a3a642da87c70f9610cc63dc2850332139477547f3868a283a3f8c7f10fe63d8c51e4c518952170a416c05102511fc63f8882d14791fc632185a3144631ec51187f118a13dce6378a229ec71fdc66d41bb837618ea7acc15f07012cb6596851099ff1bd467f4f4582be172279dc5990c8539a651386111cd13ca648388a716e13c8629a8dd91eed3c1e1d987430f993c060a181410196044a77dc0b7016617942f88655145d3be62a680b70162025c3588a231d97121c76584889def1c5c21f86e709fa109a77ac2dd0f0915463c98550806700cc1974ef384e21bb25abc6e1052e2d5c4ff472b8ebe1f7214fc29f0e553b7e3d687b10e060e3c4194ed99d8a3932741c61d02b6171a710c4d30312020229dc53b1c412f6648085b51d321f2c2728199017a05b4156883910862cc4433881717b2053417989069d030e2c1c883b7118620ca73cc6251c770f343ec4e3387961f5a700ca17003a006c00f89569b731fe46d4c2dd0f19369e29288030cb9368e03689390e152506507801d003e006c4a04d7f85ca3802285c50b133510462088e78802b00547414d2f802a3a025d2c01517491ca600a87289973005476c4c7f802a38ea62dc0151b512f1e00a8db88137005404d4a03802a280a5aec0151b4d026600a8098808f0054023409d802a0272024c01500912d6600a8da280970054025472f802a1cba5a2c0151a5d27fe00a8b58938f00546bf49bf802a316a42ec01510b926de00a8bc6936700545ae4081802a020238ec0150e3926be2fc87c6934f130c25549a3851209ca4cfc18303a9266e2f88636932f10dc2188b449327155c2738554931f0054024804705ca0b9c4ab8d05125123f60fc82e9060d04b61a4833080673d8c19640298b463c3200cc10d0659005e1e48e12802b27fc4d98019002e0054096894b0066162c4c780290ad615c44b08e33069e265a096c0330ad600a400c8017002a04b44d78ef313260d4447e89431e0226da096c0290032005c00a85850ada263c4b08353025923f62b580290032005c00a85890ade3bec4c748a191fa2e5a33dc7df0fad19960d581108bf717e465140a58eee196203cc45100ef14d42f38552806727fc4d98019002e0054014803300ee0d447c1407793fe26cc00c8017002a3bd203ac0f10bf6390a01cc10d066500ce4cf8019002e00544d18033138e00e478387e900520f24196801500ee1ea42ce8f7a807327fc4d98019002a005c3324033933e00e44ff89b30032005c00a8ee90032005c00a8033126900d67a28228806727fc4d989a3133e006400b801500663ca47ac40339346267c4ff89b30052006400b8015128200cc494811f01d23bdc78685a30b3a26bc4d3850916d231fa019c0331346267c77c8035137e3c342ce82e70716392c4d34035806627fc4d98ef90f42254c18c89d28067267c77c89ff1366006400b8015129e1e5c4a587a112a6254418c8bb5110e00d44a0803313360b9c01c893503fa331201cc9ff1366006400b80151e7500ce00c8017002a267c3cb894b13fe26cc77c8039138e1e844a88bb5110e00d44ad8bf712a600a41de811f12e60e640d580331a8a10243fc8ee8807300a41e48ce91ee606cc19640338032005400b894106322ee44ff89b3133e268c77c80290066165c4d381110a5a037408f854713360b9c33d83068067267c3fd8019002a005c4a089a31df200a40198039065a03a406e8f211141) (ReplayFast.packedGroup 6 0x89462f4fcb818e05327e4c59d01a90426084815b01a13f1e2cc85609f8b0eb47e1c90712ea1f3a7e0cccf18d93efe2ce8f989f7b13ec04b4fbb852a0dea7dcc06f095212840ab815f01022d5c04d4fb780de14942d18f0d0ca60d641ab80551f6b1224243842118a53ece4b187b29f6313142564ca78ada329a7d7cab715662ab432f87011f5b14b47d5cee50f593ea655186a3153d3e9e54f81fd14c927be4f78a629f4b172c2e1817d02c13e8e03d85e29f3315842b18f9919093e865518701153d3e7e0678160990b01bc3ec8c850fa93e763808ab29f3701bc00d8ba49f331fa43cc8ab30fd23e5e3518ab69f2b040407281429f271e647c8cf391f1f2bf47c6c6ad15893ce63518f158d4e2b22058c7990f2e2c0405887e51ac53b6676c85cb0b8605f426585e29db313b4260852a87430e842e585c302fa389e26785e29bb704142b14dd7844a0caa0ebc1d703b205fc029813e9a0f01bc13789fe81631e5c6eb8af70f322c0432f8a3f140a3c5405887d70fb213fc3ad85e51e72342456e81b3035206bc296856d12fe2b346ed8d070f2a21dc4158bc118fa32846958e7714be034c06f89970b520c0c19a813c9a0f1e5c68481af03660b941738a91154e341c1968deb86a20e0c0f882289bb714b41c2837d154e0b9c55d890710ee102447d8bc106b23b646598a5e81631e5c3cf879916022bdc7c680b11bb61f5416087591c4e34226edc2e5074e197c2f281b51bb6342426b862315ba14b42b687951afe25fc45784531bd62b325bec52d0ada343c3ca845508a622bc5be4f8d8f2e0f2455d4f83836628f27bdc3d91e553de63118f638eba1f5279cc7970fb231fc3128d089e571d7c3eb4deb85ca28fc50289c116fa1db419b8deb14f13c563cc87971e1f358c5804ef785821d92715c45d0ac137ae6aa8a5e9baf1e5c3cc8b010fce375c6f587d5058238ac68487591ac53b4e2d1847e9d030b9429680dd0ae60ce45b888a717721512715c7971c4f0f3455d4e038d4e2b326f5c7970c2a06d46848ddb87962aea6ebc7970fce1e6458087d70fb2185430b8d090eb6358e3518b0e9a1301bc00e801f0036253a683c7970f322c04195835119d71aa453c4cdb890a121c264844499271f9c6498d7a994b1bc437389f6992701bc2cc86110ac61f542b08c8583622e2a63fc6230fb21f743d184fd0ac131ce214848498572b54605c6a914d52916029824a9483014c1244a3d857e025251cc10d0ac50256037809494471e3c6f542a7845e0a9a509c52f144521f63e1887c8ec70b94509476180de05e404045df8ec2028c3b145db8bb601f42ef4a33842a376a517c3931d0101661178058854f1f0c1534997805e265a513c0431da5288e1738e268edf15cc3b74a1f805e38aa031c7c300c5286e2c28d08842f010410b449989323bda50bc2e71e55284e19c8ca4941f02ac67549a386923c3a1b1c2b706c5257e0f789a290bf033c6eb4665885211fa05bc48509de122205ac06f003a006c00f895e8167033c33240b195221e5c547409780de302a04ac01d18fd01ce58b850915b901c642f88f680df02545198a3d143e01c4509806f14823ce466d406f80e628bc2c18f7b144602d405980b11a0e1bc4037895312a22ee45f483191686025c05b8a1705ca286c5078355049609240fa8211060e034c6b18d589437025451980dd198a152c4e5c1f5130f10a434740b799ba286c65b8c72812f01bc4a98be919ba286c65b8c8480df341c3788073145e160c04a8f7b1446272c05b80b5130e1e8419a8345141e01bc2cf86ab144e28e4296878d0f0e1fb439b8a45193a17c44bb84e111e60bdc2a24071943e01cc51783431ec629042c18e0300e628bc68386f1045e3dec5118095146602cc058895312a22ee45a180710d1e10a46158d2b0a86034c06e8a270f26283c2cf8c690276324c50b40719ef6288c04a8a33016e02c4038809703ea1a341048483004a3de45078f1508c93de618c8bb900e628bc7bc8cc49ec7287c7c18f39816e02d479c8f629f170e9c3e44f89875a36f27c1c6c514713dee04a8a330d6228f63cc8a3c9ee717ac31b4f638ff21e3279dc3d306553ce604a8a330de21c7c6838a409e2b02dc0588efb8b3e1222683c09514661e646838efb12d21eb277dc073145e025451987991e2a28f277ccf390f59341e19a8073145e02dc05980b1147a160c1a28a0f00de3be44b488f3118a1ac4511859f144e14b46508d2b01a610a409c8d0709053be650f8cdd0f6a286c1c28c84992703a46494eeb81ba0ce41824e698bea01926c8c38b0f5d15462a88cb299f309c43744ce184460caa66fc02101c9321e3a987ed18970f0c3eb4095812a1e5c64340958d4628e404a8a45190e1f9404a8a450ce202dc05a878b0ea6312a666c2e50641331e1e48c5e812b02546434c73816a02cc1a483bd08091db61728d90812b02546398a1f0d4628e43ff8cc706ae1db2663c0b50166103420783a7191f0e1463accd30f9131ce50f80b7016a1cdc39f8a390ffe1e2a635ccc70f592d4e2f8852d0aa6359c3d64b4d89761902284c56d0a111fc64bb88c51c851db63548a12814f092c12481ed041902563cb8a40812714d42fc8c6e80e7029c03980b70166025404980970a5a14bc5138b4d08d2166c30386548c871f2c08cc19d0aa9029e08c80a700e5))))) (q (q (q (ReplayFast.packedGroup 6 0x161452e512d875a2a3a895caa7075a2a42894c2d50f11449e00d8160a24b2acc6368ab4a2471cfc3a28b04a2431824280511f8dea2ada88ec33b1511446e13486ec9c9f393c56a51198c36445c5c587d4a22f186c2b05115a15609a437486ed094e1d9a889c1b11f3543f61c590fd19b9444666e8aa4a1f3008c25490f8a21f29ec1188a60a21b1744040510b957e1ab456c51098a5a2b721f1c0a107c5441e6738aa0a20b0b043ea43eb87d60fb432d51038b1615c45284fdd8fde3f72880cadd15223a0452f50ff95b62a3c7408a5ca1fb25bc1b550538582414a1f1c0a307c543ee57b857715b943e62e5817d035a058287bd097162143d6544833f14ad43ce16086e6997b32f47c350b5954a2c1c58990b5161943c63588acea0db0b9c83650ef8ad215842d0885ea1db2a9458a82a714ed3cde1f68f368987130c2118442a1d72c4c874c6ab161d43562b190d50ac1439e5528b07161a0b9c37a906ca1cb15bc678400180022632871c6b514c937663338dd91f0d2e9e5d38998a1c33e1c55a50df81460f7286ec7450f9d32fe5848a9115ba297c3a2876d197e1f3a86dc33b1525436630c801f00362d6286bcf9b21ab042c869c45f009543460678110a19f1d1458450cd8036009a865c58115a543265918ab8a18f2c0c56790c58d722c42861c4512081430658c8b1315b614b467f4179819e217c0bc8142a17f2c0c3538acea17b161c56350bb9ba22c0a85ccb0d216f1ab456550b58dea3642857c9f7215e2c02859c26b03e542c61ea83d7003942be58486f3161d42b63e587c90e7e4252855c2c105721ba2854c8030f11429e1288fa8a14b1a8c551417982f20582851c2e7185d05fe09f814102fe0392850c52d15a62b6c7988a82a13f14b456c5015a02a29ba823c3c9208d42762968a98a13733ac5805099962e2b742f88af6a11f423c56a50978d462c0a84acb1115b217c4579509388a22b226f9c65f1be533fe5868cff160d424656d85f115e92c7658e8afea11f17c4577508da11a15b42b98a54a11b2b4c2c28a50a1170cd419d832f1c0139860ab8185070138c67308873076638c2774cee91275422604084a116b9421e0d881ab0705421615e83e0822706ac0678112a10701f403f83a2a103200c7ee507f87520eac5984949803a252275ec8031d7941f6168907b878a10322a8c8fb114e154283cc7550eae3e6a83bcca90a8614bc5685075813e02843b24c3b8a4a30ea839c5350bce15dc2a94a2b828e28aa838c7ed0fad41be0d783831b060a2c13a506d871636444b7836ca0d7041c2cd85671af61f541ed8b8aa0d321840a65067828a0472832c10706960cc233dc75b0cf541761128332a0a34144312905ca0c7088c01c506182060cc282fc0dd152a284c55d505da0a2188c00d505b8b16161c527403987b600e282cc7010f59415e1de837ca0ab26dc3e0505385661e224a4c01b003e2522828c10b0ad1413e3c5878305260b7a43fc87f106d3ffe2548ffea09b06040e94961803e006c00e8960a0971d743ee504980fa05fc2948654a08f20343ea504593f605027f9c60d1fe5410e3ab82d30f0d206640c863ca08314b4687474b8e9a1d2a81fc34b023d40f668f87d70eb23e6a81dc58b18f140e62e385c302ae1284040503786a60d4402a5035949a0cfc53f4e918cba3a44329503385661e12136c26d003940c63558ad8a05f0e5c1ca8080a05b123c5a84a078142281a815c3d31e761f74199834f13cd40a61de832a96af1a943598a7080df01bc5ab4e2180de388200ac06f002934be0378d2e974b01bc5d2472980de1ca265cc06f1971316e0378c5a978f01bc5e34b5d80de2d7200ec06f0039006e037801a803f01bc00f472f80de1cba5a2c06f168927fe03789fe938f01bc4e349bf80de26fa42ec06f10b931760378c5c936f01bc4db49b380de26ca02ac06f00a9015e0378056971701bc5c5408180de020238ec06f0e39409e3cb8b0f14be2b3455d8a790b523fda812d02316021e5c57f50238f361e645894f278a5a3c9c77750218a6214cc59a501f80de0dec1be826902ae0202633c34f18cd407614a820ca0370d3c70350198fd635ea75cc06f003e3ae268ac06f0c3e188468a50178fae28f4199501584322a1a809c6570cb6132c294501180de1c74374500f8ac215a42cf810e814b1dd40524ebb80de007c75d500d89f2402e2e58bb30b8640260be8f9ea00f2a3c802c6ab1519400e065810e9b0706d46c150018aea31ba7ffc6ed0dce0aec1394ffd8d6629927fdc06f003a006c00f89289ff30ae41394ff786ae3c327fac4f5084a12aa7f9c06f094202042e881530b8d3fc608583329fdf08146d64fed8cae19642cb85289f3f06ac7cf477d8cae1df432a4feb836206b47f585689fc706d47f14feb81aa172a155c3a705553fa60ab83809fcf01bc3de89b304d21ba2618c10718613f9616e8d409fc706b42e34fe190063bd27efc2dd1b2d3f760e8865a930316e42da819b13013f6e3ac87d48c8b1f64322840a9fb30b6c2074fd780de1e143c182db0a462d144db87c09fab06c40684b2d8be225fc2b6852d12ee25d44bc88f3118a2fa448c8ca91942154c3d687b1133610dc0ba84550e122cb2635c78b0f0a140c3788c6b0c6d3f4e7658fd180de08fc02a44d989da13627e7c34d1f9b06cc0da832c98bf) (q (ReplayFast.packedGroup 6 0x1f62951cf271559437e05090dea54305ec0404b999732053a94fca8718fa292294ec4fd09f2109c04e529b8fde30fa94cc6b1152d4a5e3f78e3a8c9b19344514d9b8eba366a8fec6672479403627e900c993f19a421c40cf819e327c2e584c50b8d3ffe7d184a918a247f47ff4b6b8cce2daa883ccdd220e450a4d5c4a71355411e82387dc9b970b041e68ffb003e00744b0801b1c0224ec176852d1b9549ae3ec82c124d54a5625389d6a527069c0d88140a523427c93c8a8c96cf12845b3528f87960f34684528d85ae1012945cec515b94a263ad83cb0fb54a1e1eb91d901314a1626285caa5070e2c7fd4beb97d645fa940c5bd1d8547e6253927b23f22cfa93fc70f215549f63ef9262a4f7271c7b8527985da241a93bc57115b940f61e9903d202d49d600e801f127549ce562919f15a949c655f852d247949be05080a30eb20f743ed526d87b21f5a935c3db1a1149a60e78658a4cf0d54206526587aa2f1c04d52638ea61f52930c61b0fa9497e0808046946728cc721525d8a5a37d2924c6072491496e1a28a4aa4b309a47ac5257856e07c41164df59bda37d292ac15f0139494e3c98544a4a32bdc2c88a5ea49f158422d8349249b27ac6708ee8991b0cec646524b8e061eb2924c5970ac1491e2e6851f0ca549163518ad8a2af0e641df915706f9490e2f28607039e2b6c205852d074e3f0a71ec1b51c7949067f48157247f0ae41be523d85ce21ca8cac8ef1d89449e131837aa0ab1c3c7b890550f8217240b5919522a60e7489350558e1e128482a523b8e4e0e6c3e0494d803e253291cd02f077e102a91bceab191548be1d383ad157248bc5475235869233844f5812ca4670b9c54e5231815e02ac320522f936e0d2461c522d877a48ae817901ea453027425652279ee2489c00e4fff804a3ffa913c757226d489666e8a9ca4470d540e8840ea44312a44d5521f89423bca90ec18701013f568ec8fd50035486e2548f7123a6470a90cc1570b95485e0af91d917de0e0c30e826f003548567798d4b094240ba909c3bf07823ae28edc4a923b53aee00d8eba91d323a42885211842a160c5164f0391d23c0a907c0e90245483613480809c7326cc81c44199c72106422b84950a9f237c46b441b89ce153c20d8456a417200c904c1d11875481e1cc87c08347068c0bb81d2a40b14942cb8652a407042c22d804aa403161c54b51ff8e8a2a828fec5cb02fa32e28fdc0ff008d47e60be85caa3ef0cec54051f5917a25dc1b587c91eff09347bf51f387160b9c1b54ed78cd63b5a8f8c6030f9d31861c58c60a3df40bc82b51eda2461f22146c395051a0dea7a2c4ad1e8947ae213809aa3d3187c7ed51e7959a114456e51e58eb21e228f1c3830586057400e51e18952109c37384fd2195477e779827103e6129c37482bf0ecd47765e787c8a3b7116c21351d982be2ddc761837d0b9644340c484c50bc5475e76191d6a3170e546ab918aa3af00541be4b37966e027275cc01b1d71357e8558d5ea21b173488651d58b3642028e9d0ab239d3eee7dd8208a3a303542b451cf8eae341a76dc01f1f363b6a8e6c3bf2361472e1c887b0907b07dc174821310794726251801e9f4701fc7d151a18b0646828e3c295074947162e5815f04ce098c025845f2387007c0ae85caa34b469411451c19a462af274fce9f010146fe327840aa37b012c0238566a37740bc1bf51a5856e46928dcc7451f8146d68da8b0ea36f186430e801ea36b2b3435c8b00a3670dec1578406a2db40bc8b68080a3630b5420551af8ade15cc52751ad958a162452b51ab958a430c56a51a985ba0d2420251a78a5a2b6a8bad1750f8d4696158829aa3470e548b6c26322d946862c38ac2a33f14b4637519d89e213fc3c4519b95e62b645468ee114b5464e1689192a3331f9468f4a0396b2280a8cbcef30b82461a8cac5c906ee1bb28c9c221058546463a28a72a31f14b46fb518da2461f1a894c75b0fda44a24abc04700920cd419d833112ad462e13381f29adb448c6674ce38dea338c6b6518984ce02028c3c2710705461655986f71569460e3a28b2d193942ce859801ca1971b9c8a987668c57028c3154f6d90fa3ea2664d1531eda33226ffcdff21962afa789c7e71e2546065dc8ca8a2ff1ec48bec38b152945ee0818f9aa23f1eb488f8ab4a2f3181c2e151779ca21f1a898c0a304511e0689887810afe2afa8bac745156945ce04a8f9b066145c643e8aa2a2df033c0235091a1222c528a6d14d0f8d3db62538f6ca2db0b3c14d426d84da07ca096c047009204b28b5ca9d0be22a628b4c73f004d459e14883a2a2cb129c30485c2a2c732a4556516195a62ff452a5103a2062b6c2b98a5ca2bf337454c515d8ea61f6a420c17b1081456e6378a80a2b3089c1994215842a28b28abc40708160d546a2515585da2a3a513c0f5144d032e0658046a2a71b9c15d86eca2a30cec1a28a48a29f2a7c59d8a88a29b1cfc5468a0b1545452e00d801d1dd1452600d801d0d4a24ea8a3cadd17fa297a8a2c20303e5450e66e8aa2a2831d7c13286e8974b2e94868c22506560ccc1a790d0a27f1f7489c85c2a27b2a243518a8ca2770b44203513989f234421b7c38b06dd44de13686e8a26b2b746378acca2670cb41958047044e3e6a898ca510af6293a5d2c01b174a0254199512f95ea) (ReplayFast.packedGroup 6 0x1e343c587130ed10f763fe8f1317121d6c1ee838b1a32069c32d85251c964c2a4f1c14f1f5e18cc4f185a30b4e4c2c32f8335248a348e7788d23244d491619a8f13074e489e68c852d0cbe241c4538b710d4e2a027d7c14f0ffa1ea47d785a70b46015c690865185ba092412581ed203a083420782970ca13ebe7d7814e9de339f45678adf14c22a4c2288ef09f5f1ff43d485a325f1137e1c5865f05ce137a6e5c7fd1e262eb45c491e907b20f6c0b04c658672293226fd30b01ba0c1444c86a724e1053e26f814f1e1d27be44c8cc4829f053c7d787e90fb20e9c96684df1b960cd41ab83591f52346466e8969113a22a44f78dbd0432291c1c58c649b97053c7d792cd0fd2346426f8dcb153e3e84967865f255e3eb454c4dcb829e3ebc1c58dcb244b258c3d84dcb8fd21ea43ec83cb074e1f549668bab214605142e584f91fd6372a7d7c4df1f5e3c3a8a7c6a3213d3ebe7d7814f09be42ee7df92f89f5f137c85d87911f5d42ee26f930505ce3ea2853c2ed14fd3fae2ce8feb1db5137e0a78b890eb61cdc5d68df30fca47a43ec80b102c206b40d883cd07b6172c2e38d19091613149528425176644944b4896b10ea24c42968ad517222b5a0b0c01b003e3e94952807d098a05842e3414f829e137c80a8635956e1a8c55944df829e2d9426f8abb029e2d9426f880b0f524c240a78b650c6a42ea80ac357214d137e0a784df1e1d2e6658b8add2132497226fc14f214e18d45cc90f7029e3ea426f8e7b0e7e33743518bcd229d39ee68c8a8d14b6450c1c583391cf52e662d086852575137e0a7854d214e0c345cc84df0d463e325ccc59d0ac61584927810d08ba116c1e2914a8c6b3ea431a8b1116062b7c380865f05ce3eb231ad2cb0d0a3ea48468635248a1a8c2f88a5b2286079c3b789688d0b16a402983a11db2122231ad2d715aa295c84786351939053e3428ab1029e1a145cc4d3b95661aa45334c5584a22a520a7c685029e2ac24f1c6a718a915063538ac2829f278c34285412612158c2b085c70b863e7c21284f500fa05a40a784ac97bb37b44ba49e3a60e1a162a08685066a0d5c1a6835913c62bdc5778a9d15f229bc543901513a60eb45ee8dbc93c74bb44f1856310be171a4f1c59d25e11a162a089e3244a15044f18684985f1cdc64e49e38ffe1ea42ce85c70b863db406a8569021a3e7c03e807b10820f147cd84a709f213b44f1488f86722df2342c5410b8e170c3ff87a90f3e1a144478aa7204a2b7496982e725a1223e6a2888f15522c0c56f8e7d14c20b9c32f891f9d3a3b12447c1450ffe1dac447899914322a6454f85f1165a1f2c6a687c7074e2a8439b840d10820b6c844488f8ffe0944173838b19ba0b744b1840d17560e9c1b646858ad61ffc3cf85a90d0a4c0481246858d0a2aa45818e7d159e0b9c97d4685a58a051412882e70716337416e896312562eac1b68d3d074e4b0445c8ba48a834bfc3ff8ab125fe1ffc98687a30f4a4aec2b085631c56116c80484c5095a178c0b4814f952a09445598abd0cbe1a1455d8d230cbe0b9c36585b122fe43f44b48963049a21d45da8bab0a6635cc69d8c2f029e1cdc3a888670dd2223c3788d430a811a162b1810b021a46f489983df012e489c16982430de207d455d854185ce45fc1c58fab12d2247c44e86850a820c22988ca7b0daa298a987c6a715554c3697f87ff260d4bfe97f930d0f522ac45ccc5b1152a0cd412883511566197c5cc8abca61b4c1c984c59d0b422acc55d917f12d223cc984530b8d4e293a984caab149a0374657522595ee2bbc5699233244a197c2968ee4a60f2a541738ab30cbe2aec982d17f12d221d4981c52d15594c0656e909912fe2b3297fd2ff06ae4ba297fd2f505ba4ba612892e8a5fb4b7454f4b999576348c68c917f071625a44b1889d10ea2ed45d585331f0e35cc3e4836b06da2e5c3a88d431c7e2e6297dc65f086a4baa97ccaab0d4e2aca962d2c5153d4b065498a8115064b0454452f785ba4bd697992f50bc54bce26992f2a5eb06240c1840ea5e7132c3c652f184a24bbe6238a9ea5db3464128909d1f4e2efc52552eb9d3a150a974ca9f25cf1aa453252e595de4b8e3548a6ea5c30cdc1a08a48a5bf006c49d52dd8d4e2a5a26fcafd15922bcc26f9143086a160406e896911e6152a4edc9db1f513db62e385c301aa43ba4edcf6d160629ec549833713b542ee7d4887d217545c68b88b10a5b73c5457e42bd857a08b296ccb0f0e7e2c5a96bcafd0e7e2c0a96ac801080d4b4e9458a5e8e6b134c39a52d18cbe14b474e4e939eda2c5c5548b031d2629ea8a7d14f1605433600e90cca4eb006c93a52cf8fd21f643ea83cb079a1d747fd52cd8fd230fa965cdff25962b1457e8aef211e335c56a52cb8f8649143518ac9212a25fa964c6c114d53bc61768ef0a58f07b402452c595322a5c9608a9ca58714b453552bba576158a960c5f112fd4afe011810ea57b166445192bb8ac2035480452b995be1d1456b52b7958e1d1456752b59be22c0a147c28f052a102a957c7d5255e1f62959cb851d714ac61ed80b4973f148c2e68b9ea55f403477b464da2f21934804c5c32012172a956c0f3067a0c82955c20705354aa61e583cd1d7139067208adaa3fb427c8fe8b04a54f331452652a589f212b278dcf1b0b9e1f842e184f91dee))) (q (ReplayFast.packedGroup 6 0x1bc46c8896912c622745da844b1cce1f241d888ad1086204c45a80d7068e0c125b7c38b16de3a4c54790b718a207441a485a500a619546c78c3d0a32040c0658f9b1fde44da5b7c52d0ba244343d88cb905ae081c4b4868f148a23cc2148b6f15952d265a48aa4973f2c3455287ef169207445cf86570b4a42da5cfc5d1221a32e48a08d9b252e3ae25a4cadb175e29720cfc65f15fe1e6c589819f113a4c720cfc65f15fe199c583930d162a1c344018aa50f362c4c1c5866b0cd20b9c56d852d140228ec4de9323109a29749048acb173e15bc47c8473169231442e38443028a1a3c0fa830901ae204c45690a323ea22ec0cf89750d222cea5a4d10d0a8a39dc13c8b48a64723cc98ec96922214c260a7930915fe1e6c0a78aa505ce2b6c2968b1310e6258c88849cb85ae081c522484d81ba21344e58308a6133b7c432814f154a0b9c56d8671263a4c2458f5321926221c2984c5cf0ff614b4984905510ea1a9c58a8b070b8624bc56587450916149436c86590de21f0498fc3fb0f194c7633882e716260e2c5908adb0a5a21cc44c88ef10061a9c565920914ba0374426868106114c6e2d281c70cad4c66220808089d71a443b944dd89d613743b94d938b4a14946c9530d8fd6498a432c14f154a2b6c2d88b19261a197c57f88650f364c1e5868667160e197c57f866b0cd22bd45008a3b137a2c4c1c587b10a0a25a44b68cb911e624640b48d2b1cee204443488cd260e12e4286843890cb197c57f879b0cbe2bfc3338b070e1a2bd45008a3b137a16c45898505871619ac334865f05ce14b43d88baf12d2258c4b688f3118a2eac48c8d2b262639dc2148811102e204c3478869119a21940fa93070972288c21c8557033e14140cb907f21454c360a78b19154a4c3476f4c1f8a42307a986cadb0a5a3b94589930d262f1dac98253158e7e37d2989c0df0a894c3656d852d1dca2c4c1738b0d26122c548488df50d2e410276fc14f15712f662978bd8833f15bc0cf48358e9a20d21c6c38d1dbd42b63e190aca1173e6c84550d98c3a4362837c1b520dd4c2e29785b897b300b45ec4a338ada28ca8a4c01f2291194640186509fab057c7ea4a238086288a8abc2d122ad43f617390fca2c342348b0508b812a422a02cc7c300b1335e2c08cd688e7115423951b3877e46ca0bcc1ab02f1434604f90d0a297007c8a5506f813e41ba824c18720913ee63718fb88c8b1fbc3224fb78ffe3eda037c27100dd142e2b6850aa3f3187c8fc500b8c36402a7ebc8031fad286e3198a1aa0ab1fe482a519f8ade467a932c75f24c94a5e30b9296907b19ac41e528987aa19ea1b7c2e706dd43e687c8c50a0fb0d2483e506b8c2241aa03cc57500f130c62cf8c309da714947694c478c0e311a91dc7f924753b8e3f692888f031e7c3c049a7896a3b8a211c423134d388614c8e20a6131fe48f492a91ee93b961738ee519b929161aa8a44a60f14b463e86370c8217cc0df53058f362c7a980caa525ff1aac55152ed964a2ae296bc6a515654b4655292cf8d4a1e6c54f52cb8be2353272bc6a51cad4af6352879b15a94a8e352879b15f549c63488874a4bb1c347b8524f9dca45fa8bdc7dd065a1d6c3ac917aa48b4a8c55c414f8f2e053a79ccf391589489e6f989069f93158c7e48568a40716742b192030ac1453e3c68d950a4d3f4e3518a569f6b0c1491e8898829f1e640a74faf8faa1f648f4875b1fd53df612d8c8a9e6f28f41244665889219925d7ccdd175e3b12778c3571ef93a4e39f8c6090c7169c4314dcb88a6304a431c35b0f51067e228852d113a231443a8309233e155c334866b01ae067c4314d238cce3b92689cac30d5a2bca4edd15312be1bb21eeccfd22fd053e0a783dd1602276c2cc8d1310021ea41ab8cea9a2716642b18b011ac64af40d2c7fd0a4a06943d449db87ba2c040a789db1c0620045808fb71ac5276e1ee8b01029e276c6b18b011c06278e3fe85a30f52348c77849db81620f760a783dd13b6166462389e310021ea419a83571d25311e2cc85631f8e1f9c6424bfd8d5229d24edc3dd029e278c4ed8afd153e3e3440085a317fa1ea4581835710f9276e1ee89db1f51208640085a71041276e0a789e310020f744ed834d0f52168c79c49db87ba3ce432f814f13c620041ee85a30f520cd41ab8d1917fa453c3ca89db1056274c53a4bfd9002168c3d4835906ae01547898c5d252e0f2c79b83eb090a146400f8c5293c72acc1ee8f9689bf313c56c446d8892140c23f43dd829e1ff47d7833507ba0d347db835706b24af468c8c47153e2a2456a8a57158a03cc1c5846c87bb3ebc0a787fd07ba16642b192bd0a4a0696691865b0ca6060c0d281d287bb053c7d783dd06a20d4c26f8a9f14ca1b0454b85a31b963bc226fcab31f5e0f741a9814f066a278c6e58ef109bd278e7d783dd06a2053c2d18c4687bb053c7d783dd153e427453e89e30b4e0d6c6918a650d822a5a4f1ca990ffa292c4f18a970b461494778865b1e262e248f481a70eb63fea4f1c573086a114469a88fb17722ff21eecab3029e3ebc4f183dd1a260d6c69192c9157d344e68987fd0a4a3bc432d8f13171247a40d3875b12c10f761ee930f1a471ff42928c3b0ca604dc7da43dd8cbe0cd41ee8ef11a464c2a778c7fd0a4a196c3298183221a074c050809f1fa6) (q (ReplayFast.packedGroup 6 0xe9c5ef8aba9a832ab43cb8a27132a1e7c0cf8c2b157a1dac619cabb156637945584c2b894e486493d4ba585ca3eaa4caca270f2e1e7c0cf89950c5e18ac6c181af036606d46d083831d8617241d2807d030a03446a049958f2e289c3b5879f033e359c4ca8ddf18660f3c70691d7174a30ac764cceb204930ae6158ab325c637964ce8a1d23062ad2619cd09003602547cd801f003a25344b08333127623244878b2d1865377e6b3894916060f3c8eb8ba51ba126563cf819f0f2e359c3b58ddf016a383455d8aad0a5a37941728a87132a28545449183151538368e98713138e40e46d092409bcb37cc43989632249377e5138abc9acf027c0ae85c70b9613146d08fa30bc60e040c38fd51a833504256802504e9350625482710131289e3cf819f23321f9405891e9144e188405a4a278fca46643ec8bad21620f5c6f9801b003e25844c7893b128e14b437b8faa81ef03dc5134bf185da377a597c7ed165e47a468a92a9226d2cbe3f687d923d24aa2417c24b048e0ac411647bf9c1a29da282c3d92281067e0cf85e501da2a94282860d0c12182c75c8b15105e1efc32f866715fe2c1c3cd8b1310ca2c3439f87c712ea2fa4888486590060b5438687570f091efe1738adb0a5a17946f68e4111f625a48cf8acb10ca1e6c58f87fb0c162c5430686091d720b542928d410f1a1cdc42e87bf248521963058b150c1a182475c852d0bca2c4c4329315161921961c5852d1bda23ec8cf8acb10060b54292878d0de21eca282c0ed154a2b6c2d88b1910ca197c57f879b0cce2c1c32f8aff15ea280451d89bd16264c1c386850490fb1d7c3f682d50e1a1e12432c0ed16322bd455282e715b614b40cf85e5105e21f458a8ded208223ec4ba850910ca1eac07490250d2e1aa43e78a77074e0eb45f88a8e90fb187c68a92a910fa1e6c33d8b1e90fb2b6c29688659dca2c4a417c0ed15710eee93f867a81db067c07683bb105e197c432482f8c1618242f28b2f0f2e1e4432f882f10fa359c3cc865f0f1e2b5457e90e51589359e410879900ae2c0456a8ac514ae0e2c8cf88fb063208c43288a7090fb20042d1869f10fa2f761ab87a8905f197c4174b9990e648921ddc19f01da182430685e507762a547fd8a9917322a5c228856f208234641a683c5065608948714b998d3e2d221ddc7970775191e2d18ec887770b9c0cf80ed0c16182430685e517ba20043238add162e14b443b890710f225d48cf8acd0b461a7c96c87cf077644aa34fc8211acd191e30686090c1617945ee869f100217944108b9906ae1ea42b586470b46015c6f2896105a2103404b82489bcb0b9c2968d0f08a2424c98a8ace97330e2c173887d1cfa2fe4887469f97ba0b9c410869f1732359c29691af10ee21e43cc92729acf168c2928ff7199f0154765469f8ce21a7c6678abf00ae19449644ccf8b463fdc605465186ae19447fb4bdd955a14b41738abb10ee21cc43c8963233e364405a86f1155630d45ee8b110e0220ba61ac7fd0a4a30d2627c2d30f0903b60cf80ed0cbe1e5c4328c4f165e3f7c2f28d6715be2b6456e873f199e457a6b3cc4f0cbe09442f28de5216e1e646b34de58f3237927efcf2b04a1359e6ff8b0124e60e2c6b387b09e571ffc1ab82dd1b2e18bc0da8d689bcb2c045d78a569a4b1e6497c4c4f8c3e188459787e90cbe03e41e587d70ebe1e646f94b998f322b521eec78f0ada45fc1ee8e6512d200c447988c51446154a597c7990a6d247e3c58d250f0914de32f8ab281f3006c00f801d0f3224ea076c19f0bca14dc07680f9123e2b7c56c873f0f8e25d45f4915f1bc9247e0768b4901f203b43cb869f25b22e6207cc7e90c42187c07685e5123e2a645518a9d1ff615b41e587d7056a1d7c5978359081a06e43cb8aa1153a2a9c37a80f90f592cbe3f483cb0fae1d7c525879715422a9c37a8b2f1d89247e076891f183b2b643cc8c4e923f1a7c058488f87963caa076c5e501da2a6484e8a9d111e2aa448f8a4b18321e64962491f8ada31f477088ef14fa2ed4443834d000a3074721488f8c3e18848fa8ffa81db1e5c3ff85e505ce03b44478c191bfe247c173869f21862b3260cc3590b523c32447c3590bca187c31091f500363e6c00f894d12c20074022856d0a5a05fc68785a908a23b7a076c7970ffe17948469303111e03b448fcadf15a62b748af8e6504a2258c28182dd183103b6173852d01da247c52a40ed8a5a1e6484682e70ffe1a7c51f8a0514be2c046f6879510e623ec41588ef00e6451c98980ed132e33147e783410c5e3f7c53c530d9d8a2982447c88f15be2b74541915f179a282a447c88f14aa2bdc543838b0ec5223e173869f138228fc5028b1714be44ac4478a90a61329846598a92a60742342f2861f0c4247d44b08941260638041a683c922e54c0e2968bf2a3eb0f2c8a0c7e5226f1d6c3eb50b78b52014c6dd862f036606a46944bdd97ba45da76fc01b003e00744a14d9b8d52298a61ec797154d2e7e38690aa8a6f14dc3cb8aba96df2a043538a8896931e647d448b5899a14aa29bc537152921963cc8a9e8d3f14b47724537a6063b92225c53708a6343a153cccd0d3e155a0cfc14f10ca3b7c984819f161a2a9432f8aff0cce1e6c589838b160e19ac33482e715b6280451d89bd173e2c54876873f054e3a4c5a4811516de) (ReplayFast.packedGroup 6 0x42aa912c3df22e5487e1698225049118ae3158e06a4331a9c58051b9957a2aec64d89751e872fa48bf4a27944e1e6469d4e0da47e0e026e9c4a9236e1d5c7a14d258f1a1e0c15a82de944f2af43cc82151c06349470687971ba6289c2f291aba2c22aea513c7970b3a289c71585610ac60d6c6b3845b02023e6c5ac82d3044229028b0cab323722ad2706c2151c0634942ce87971c1a179430c861d157602d48e791d3074e434a706ce0d1c56158c6b38f9a9ba716741a88dd11ba633047159137821a3e6a6a4cb59021e3522885c799217d436687785caa1a71bc45ef5079841a20ba6e9cdd106a22f5c2b48fc9065a088c2e583d1012e057c8694dd186a233046e883511982374a7e0c0dd02513ee603688d308713cae2b08563196611747954fb18b021614527452b8ac2158c06a8c2e890b121c24284c90a55202e6aa879710153cae42f8ed78b963ec42e34e038f3218d2513c5631c56033c5134deb86a2353a6e9c6190c3a157404a8bd69ba3186430e801d21b133061e78dd6996715842b18425185f217c2e54c2d879e0f448a54c1da3be357c14a820e9817377c2e385c302ba129c7dc8eda965b158406a85c2944f158c7158d67021d26861bd899585320e924c1c107185918ae04b832e8093011c024832e842b1e7c0cf8995042a18ac3f483c3244a1f643cb91250fae2b6430f92190eca442c15a86af14d60d5c6aa8903881a101c0c081d48c5708545698adf132a240c3cb8add0f322b5432f89e9144a26943cf819f13062b5c95c86f718da3f04353896912d6258c2fb85f5157e23cc44e8931176a306431586db0f92294454182a501ba0ce463e8b3111fa37a24c1c215132a240c3cc8ad50f3e067c6178c0a9207085460e47f199821f22035c06b0f611ed674e8c7c8a83106c6094215932a1ed43ff876b0f321e7c0cf8215078647d48f487d9224a17946829275129a25fc7708edf183244da10acb2d132a1ed43cb8799042a37cc2968541135a28b45778af915e22bdc9728a870e8a3fdc17286a70ad62514438879510e62b0c45388fb126220ac4778c191722458452a84b5067203cc6598eeb16e2036443785570722270a2a0c52d1be6380c481854115260b943538873159e23bc60c930c8a8314b43b585f112fe268460c8a270e8a4b6210ac79f033e26543da8b2d0c561e6410a854115dd18ae1de834d065a0cac60c80b323ae0e0c761862b19a908563cf819f132a0ef41a6832d01d20c343da8b2d0f3237443f8821517c21a9c5678c1914c202cc06e9057070a260a10ac56d0a5a142410a88fb1772374a3f8c56d15f61fc45814dd1932a1ed43cf819f077a0d3419680e90f2e1dac3cc8b0100e623ec5dc86a70d524a2c81347f18be21fc2596c79f033e26543da8799185e4b943cf819f132a1ed43cc87971bd630bc70189031ba2197c2b6852d0ffe1dac2f8897f13423064513873718d60b6c844807d072e2cb480f4c2f8f2e1ffc16e83571e564bd461590390b8e01fc03d8713072a05748e9878d081e02542938a4103a9240e2b687ff136227d45448b0312060b942f882dd09c230bc6354b2d874e4b7c002802d01ba28345964a27993a25dc479887505ca4a7a4d0d2c1159e28844d08a26920715b429689b113ea28c45448b0314e20b942f8833708e613847708c9d1a6e295c3a88843183249cc8d58903115e3b5a701cb0121324c0c60c8e029bd726543cf819f077a0d34195832d245601f403f8711243e422401a90791e563cb23dac799132a1e7c0cf8deb250e1fa41e187d90fae187c3b2829d05761e5c5b290af0fd20f0c3ec85e501620dec1c2856d0a5a1ed44b4896d11e6231448c93131d8a2d5472185530c76064422a8a0ea6072a447708a5ea50f1e646f58797215e2d9478787ad12c62ed498190f69bd71e644ca879f033e1e5c98387e907861f6439a8b5b224a37ac2f29287003e25347cd8d05003625fc77080451dbe25041ac85a902fd4c1e3cc89950f2e2d94787879f033e4c1c87b913d262a2bf451b89b9144f2cb45138c9ca62b17c439f86a3193a26c44fa82e509c14c1e5b2830d077a0d3408f922b01d212c487b82158ada17c428488fb118a2ee45f4891712ee2ffc3d882150c7632740028195055a28ba787c7991e1d4c0e2f8918ca5bf17c43e58b5f19414b6652c8ee115151fc63f88d4ca1c7438c5fe8afca1c71a8c87152c987a63382962d0e315f9226e296889aa50f2d6c00e90b1212549fe5b38080930f1bc44c35265856e090a921c07d00f61cc2912d1990fca47a48928960a4332d6c7ae909312c1460e3568abea2bf0ba420e5147a3d23422682c0951f36341470051419d8609d289bca5b23321f948f48941224b1884887c3d70fb143961728874932b1e644ca41bd837a18ea871c6af14e1430e1eb90929bd71cd485b909324ea2d6e6f5815f16b5424e0ae9187212542de1ea90b107ae007c96f5093813e18847cb92869fbf0f541eb80b49f2f12a48e14deb8ebe09bc93284a90ddd1cd630f8f5d094e1d7459e85cb1f461cd41bc86ea9ac7358c8124de5972a2daa4cacab3132a3e5a6efcfa30e6935061ea875f1a0d30ce1968deb06652f1e3e587c7074e1cdc5e34a278be214b42b686971afd26565568797144e35044ca8abd09ee17943b5879f033e30cc93d8f7102ae1bc42e48da106fa)))) (q (q (ReplayFast.packedGroup 6 0x147c324902f059e490404049a192ce02048c591a31dd235b48a5423f847e02d43c5878d05763b544d04a279a5a289c1f04dd3847e02d43ab878a9ba3199c36d4dad97d2447a6b6c51908b247248904d67955a29fc5268d638a5a3d3a4cad2431329352659b843d0139341e28e86090f160b6c1f7910d0cb132ce3288d2098ab358439746518ffa1944431805698570e1460ec7cb179a1eba605c0b307052fee14b820c97af449c0404b59932a449a5a8c09f01460aec51e838306f609140ab91c6944f0acc3c54a038e1a474a4ebcedf139b1ad475d42cf859e48e24a1c3572275247e1348cb90dd9240e1a88bd7012e0cb2101c0570bbe240c817808123660b5c8e4824b04063ba2481c07f093641e48a583bf04d6464a3b3c52d1505111e8da85cd221a40bc22383c1077e452c1d39115252a1bc439b91dd217d111e88692591a96111a388c2e51dd518ae7e98a5a80df2ddc2e191652072111c00e806f1abe0a548ef44cba21a40e2223cee9095231442e6844713ae273494e8462842b08540ae91d9230e026210ac09f01423e5a065c2150196186c0a78eed0f2e132c31587e51f5e44643ec468587861f62265c61b0f2e3e6434287a324c21f641ea83d31716132c7f5468581422de41eb909320e918ae0508d66899713e486c40cb842a289c065814f0c3218743cc84cb0b3a18ac7fb92e88c571e643cb85e50f3e40548a5862b21ee45344ba8be91ac633747d4462b8b3a18ac1e2832d0656157c11280550909132e3cc82150196053c30e8619144e3e4c97887ff06ae3fdc16e85a1123e015c79b422b81ba0c22087c2d5078a240a067c2bf0ddd032e51382150f3e132c34287970196043c2ce80cf0bca186430e879904561ffc60c80550ece352400e826b077e0b541bd902f072a1c446b547678c3a1864011815f0036336c706855f238508ae8578ec921ee35b43d640cf842a043c2ce879701961a142658a270f3e3cac2b08563183204143cc844908ba116c0678f9b1be642bc77483bf04d60dec1c28395041e42cc1088ec921ee1ebc891896912461a82087c7970d0a289c10a810f0bca186430e8c4d0ffe1e6484d8a03045646dc1df82d5123e1cdc15d876706f508ae4a1822a9407313400e83bf05aa09ac1bd8395041e36b448f49438ffe057c00d83bf05aa0e0c15d891e8ecf0e1485f83a199a61f1a115c9430d6a24d2087c7970d0a132c51382151eda3e8c3cc820f0ece00841d083c1077e08ac0f983790b963f2406a810f0b4215821d0c767004a132c3cb8a271f261ffc10a8f6d23ae055c87785e308c213f427783a0936b26d44fc8a3516a124ee4d889f514622d423b3c797042a132c7b68fa30196289c3b383c1077e3b6c13a893b008e472422f90d89277057c00a8f588ecf032c2658797144e3e4c3ff82151eda3e8c8ec8dd123ae011c0ab90ef0bc6117c00f82d525e50e862698782851b134c39840478096011c2b440cb8f2e132c5138215074216741468c190196186430e8dd312762fec5ac40cb8ac638ac659885f0196475c01083c1021d0a3610a83a10b3a1e5c3428a27051a186430e893b0f32452c1df826f1a0e48ac51e807f0942083c37690b309a2476c501428d8b3a15842b1845d08b6032c13890870f32452c1df8c1d1a0e0a34388c20f1b59032e8de80cb242e0efc7ea43a18f2e1a142658a27042a1e641d087110c3218746e9893b0ece2fee00e83bf239d24ee30e8619242e0efc00d4767926a250c360893a8e2308547b68fa318aa1c4401282711856083c23081f321de08ac00a8e0c8e2308545fd84a10e22436490d804a87431e5c3cc8a27042a1d9c3cb83a097f708545fd8f6c8d0b0854513835709961e6434286190c3a302c869859d1e1a177c8a583bf05a2377c761826b0442478a761cd4902be3b0c1c1820d24c9377e0298a450492259c0f68ddea1a70d5c7c88ff705ba168402b82490496025c04a82b70442377e80e837a98170854342861d0c3217943cc8a270f2e0d5c3cf8c0b0b3a3c348a583bf1a0e48ac39b84a121961bc46b18cd121ed302e10a86850c3a18643cc8a270f2e0d5c3b38ff705ba374c2d080570492092c04b9217258d1d9e30e86190bca452c89983bf1a0e434c8cb46858f320854513879706ae132c3428ddf1ed91a163cc8215144e1e5c1ab84cb0b3a38ac78685630d0a217c8eb83c1077e452a1d0c799144e08541d08c0b04e23bcc90a86e9094e0efc3b351c381a20e5c07351b995220b945488a5f23570ce46625133a2960efc13792171dd212a45a586ef21a71bc439b91b519a2431a6efcf910ffe4bda6e8c0a1013e057404c91c304ea13148dd43a1842a0e842658a271eda377c8f08ee918ab485c0af83c1077e2fbc76d4bfb8bc6055c2e58fc90952011a265ca27077a08541a6811f021a27ac1958e070f32132c30c855f22e644cc15882b706f60e0c81785c11a8a109c206843b0ffe3e42265c4cb144e0ef43cc834d042a047c0868d210b3a480c7158bfb0039132e10a8a27069a047c08683bd13d60cac6e88cc119c2025409684a308be172c2e181570f2e178c26584cf09a614044e685df0ffe36a2513ca27029e17943cb91b9144e434c62a462b820e0d4c31550d38f2e1e6410a8a27029e187430c85e506a24894112832b21a646ac55e50d3874e489455e8abb21a6) (q (ReplayFast.packedGroup 6 0x606203840d205e0a640c083a29c17254c4ad8be912321ebc31f83851c15405630d8b19053a17945ac8467260a1aac51b89fd15e62c145878feb11f624544a98def1c2a18ec31b8eef08aa064408d8815141e23b403485109fd714b45dc8be9128a3284789c2fb0f612f5e9488aa28e671f8c1e5839906f60aec3eb446380de186c2318aac822f064408b8a0e88c72f5c30d8463033e3fac58c875b0a5a3c4c7cb8eef066a2c8c399926c9e27254c4a88be91e262a8466e8b089e27199c8bf8f1297af186c231819f1fd62c643ad87df24da2c8c3d08ab50c36118c0cf89510f362f5a7f4d23d15292f5e2968667247a3f52231cab90c36118c5564b418d4a2b52231cfeb0c362c64310861f08c63e5c777833516461ccc81e44638bca3fac3b5861b163214b42318467053a254c4a8895b1772221c48c8e151bde2d549088ab11a5618dc31d8f2b09b614440c88b408a571ac456144638c36118c6e9819e88c72ae47f5861b0c3e17042958feb0c362c643ad84631f2e3bbc80a8b2288c73fac94485e50c362c644a98951110e118c7f445c18d622afa231cbe917720f5430d861f08c6179429691351a561ec421485c1070a2f5a80ac225205514ae01183d502be19ec2958e0c97e72fcc52e4feb80de4bb27f4cac3233e2b4a58ecb1d0f413f563528a9e9fa71dfc15786e8824f049c5064fc9933e102a7a2cf450b953f1e3528c7914ad3ebe13a8e8c9f330f5c3ee4b1d8d4a2c727cbcdc30f413e4e1ec91589edb0d3c029921e9287014c76548958142129c7d243ab92861f721d4c3d920b90dbe5528b0d160e28ec50089bd21ce0dbc1d383a90756096c3ee88170e6e225442182c90a0e1dca7a2c4f5084a3b5a6cec3551b393cde37a896b12622daa795c4b90c6d3c4e91e8aa69ddb01542414bd7a4822f5a774c3cb0ebe1f6a76dd0c31d713b0e62885c708c206ac5d9444b8cd2112a752c6ab1609377e83a81ad0fb9375e40692ae9b1b0b5c6c64cab8a0632aa6e9c6b115553686804832c9b3f1a9c57d4d6d8fda1f625acc6ab16b134b61f48e8c99e71a94672c6b11589313e3538aca988f1a9c57f45c180fe082c30f8621185a0f54706815f06fa0dec2e091eb04e90b6616c824b052e1e1a616c01d04d642c41bd4b598d622b225a8c6b11dbd278e42f8568934340d43d049438faa0f2c4064903838a33ca410c5270f0d1f465838aff0dee2c4a256d009095a3b5c03e8f9e8ec70f643ee47338c3e18843e88dd722e51cb630f8621003d1c4e00d801f00891a7e0ae85df87ae0faa295c20b1b423d12223c9b31b410fae04f835c86eb0a1c13a435da2820e0a171cad515121db452b42d3904220042d1848717ba015214dd30d15bd08fe13487130dd106960af81a516ed082e03e8d9e84072bdc2b68adc834b4a14672414f9c1a3f52089c01f003a011a065c2e5151101be065806f0fce182c789814f1dda03b48f48fde81db01bc3cc87970196182c0a78f1307ae1f9c3ea8b8b07a60f547768c4701da168c9238fdf0a321d7427c86530cb61cb42e5910d02be0de408983750346377c171829b04160094222847e81db01bc3cc80cb0c16053c77692f880df032c3cf806f01da181c0a7406f8f321e5c065806f0c0e16647e3856305a60694400823f1c563edc9238f9b077e080a11fc6070ac60b4c59680d50b9a443481791c506f60ef41df852b1db60744277865a834b032c03786070b32158c3cc823f034a380a169c15d0362475a11fc06f0196181c2cc8799047e14ac31a88631a4108fe065806f0c0e3f1c06a85cb02ba166459685d10f323a940e9823f0ffa196c28e89031a4108fe065806f0c0e3f1c06a8599165a44348e285630f3208fc616832921aa4514690423f8c0e3f1c06a85cb02ba1e6469083511206117c926406f8f32032c11f880105a601bc2f286090c1a0d7434f8d6d22950d763cc835d077e49d44b08e011dbe208429691af08a235fa1aec7991966200489e914b1042137c3158763070a250c690406f847e032c40087990f2e01bc2d18fb7248e080c1e083bf07d6452a101d02f23ae4764101837b02ba055c2ef872d1341080e761922a80df1e64690823f05a61e643cb80cb0ca244f41728203074e0f040378df3218e137c29688751dd101be223806e8407032c11f87970f3219441ab82d31002475c8ec815d02ae2084101902f01020b5c96a42038b9a3b0c10185c285a7032c40083bd069a047c195835d05a61824306917286bb0adc1588383081a074405942d3869a0ef406588211e5508fe3cc87970196380c3fe89e30c12183479b82d30b4614943d48ecb144e08fc1ae81370c8e4a04886423f944e374c11f42d38f32348479b80cb13c6183430485e51c061ff43cc879710c6015c05a82d31eda2d4451390851a5a148c1228c4f052e1cca5a8c2d30f321e5c5a88b591daa313a7b6d1cf23a609bc1d386f1138e440455e8c2b1fd13cde06589e30c12380c3fe8f370b4614943d490371d953cde06589e30c1218344818eeb8f323482481ceeb1205278e06587991c06278c97c4b5985a62d443c28d6b16b21cca795d1d701660cb2481cf9b1205218e3fe88629e1b1cdc63a4eeb86a23302774c97723d93b263cc90e29d8701fc2e690389bbf014c1ad817e87d714641f587a89adb35b4667c8010b462f744108cce9adb) (ReplayFast.packedGroup 6 0x2a547988a7e9b431f747a687d89a932c7c59ec7ed22b92ce60b080b907762ce42f98b3d1db517ce2f98eb907ae3cb47cc4b3d8eba129c59e85cb1f46055c93f4d05861a0f4c7ae82151a092ce63dd816107762ce43ae91f91a192ce659c83c31fbd2d9e5b385e296731eec1dd91d902c2085405c8f5d0fba007c00e87531e5d17ce3ae85f30fa91eee3cd83bb02c21bae93e8b1e8be7129c59e8e390f7609a437541619a922ce40b085b1165e2c4c5838adb161a43042f98ce7011e25ac4988d6d8d4637926a4cb3902c22c6405c83bb1ada0f2461f87dd0fda1d9427c8d491dee1e8419a8da09def0eec61f87ed12a62fa488383bb187e1fb48744d49967235b41dd8c3f0fda0f243ee907502c2476477b80b90eca2c7c3558b590d6635241118a749def0f247b28f3a9adb05846b68ef715a62b745418f3115313fa63598a6a9def35b40b08b191c163bdc5788a8b1e622a8277bc52d1dee1e84333833b1dca29f27b7ca41148a07b41164ef78a5a254c68c89449c172c245488aa70cce0bb419d8f269adb2ce41dd83c31c1635b48184e0b87762c640b08b3907863bdc3558f6f1ada2c14546833b1c153dbe1e183bb1ada2bca77bc3c307761aac6b68b0e9db30cec5414e8f86762a32705c52d0f422f244a9895112b600b45f488871232339c3d6861b24622a341728e5f01be1bf437f8f27106e19b47474b1d86762c7259ccb391571379635686f51bc92ce65568e0b167214b48bf8963156a199c7f44e0b82c22aea59cce0b061a058405c83bb1ece0f4c3ec880d0eb22ce46824e0b94fe2ad43338b2305ca491259cc15d23ad058605c83bb16721f8c3cd8d2d163e1f543ec83cd170a0582696c7e30d092ce659c80b907764c5c55b8f75170a4ac268acf6707a62dae7ba876496b70a2413a4b3981720eec59c819f262e2c343ef912525652ce695192bd16722c8c3338d191e4d2ce61dd86a5260a1e6c7ba8b85216d17be22a85ee963b0b94793461b808600fc7b789e88bdf17bc70a43ab959610d457f436f96722bba05cc06f013e028c1dd8b5b07562bd456d861b16262c741e58b2f0fb21f74586875f147a0aec58390b919ce1bd44b5893116d6122c05c8d2d1fe23e9205ccb2f161a0f2c3ee875f160e1bd4673896b12622dac24585cb028a1cdc6e88963175624fc4b4809f151e1abc53b8d15154a3e941768253017239141b74d15813e1d8c05181a501363fbc58f4b1d87562ae23b1c0231a2914e62c18a9c875714e41d5875f16b60eec7718aad1a8e2e7c96b43ab877614e43af861b075514e658e8b5b01460eec7058c2d0a721d6c77187631e6a14e458e83bb0c363b8c6ebc95317d245fc55d45398776028c58e8b5b0c36382c04f83ab1bae3bdc51e901520ca3fc47d28d110a72028c2568f93013514e676c85390ac216bc2418cc700a9405658e861b25fe1aac5798b0f1e622a327f5c6b314e9382e8188ee3155930b62b591a1222e158c22d84ac963b0eec1ea8b1d0c360f545ad809f01460eec8188d470fb228f415d880d1a5a0f545ad861b20620eec8ec809f01462c9c3558b0f151a0cec72a895317d21ec41c28c2d01362d6468ac45b201d2d6e14e83bb0b62153430d8d15033e2d6c1ea8b1d0be72c4c5838af5147628042a68b0d202a430467386f50bde17cc4b58815126223944d38b6a9a2b153430d8b1907763454705875b1dc61d8c55d8beb1e6b2c8c3d04e0b8776186c705861b1a2a14b487486ab15462c143338ee49d9f2fa46734e0b8ebe0eaa68ac3bb07aa2c7430d8b5b0a9a2c6435586b3161e2c1453a8feb12a61e8419d833519822a3258ec75b0fb921f610380808e5b17cc79a461b8776186c982461fa3fa254230dc75b170514e62128fa4877701bc310861f07760074396801b129a186c4b085e51a2a21f468485391c0234147fd80b50792255c6e445398ada007400d80b50d56009c3f686a524ea14e419d87a08a7315b4464803b12a625444ad8bb9123234ac65086370a06342c44384110a72251c8cf8b1c9a171d4c7674b1d8ada14b44a9895b1772251448c8d2b05de3cac20e487d8776345430f862108c71e6c8a443bb80de0eea1eec03f1a150eee231875f16b6186c1dd819f10fa3d7c81883bb08c61d7c43e8f5f16b6186c0cf8b190bca14b458e83dd163e19c497f8cdd1dca39944b488f3118a2ffc5118e1487bb118c30d83bb07ba2d6c0cf887d0ebe3d7c8744b1d8ebe3d7c593487d88c62d6c30d819f07762c743558ad910fa2d0258ec46316b6186c0cf83bb07ba0f2c58c875f0bca382c81c87ed05aa21f46b587850f1606042818335163a256c48c8636a0730a74874811720571e8419d9006822f14b44a9895112b630345dc8887123234e46508e151bde2d5431b863b09b6045a705c46316b6186c0cf83bb0d561a94579887d15dd03de296895312a2241c443866b1c2a03dc6f743dd8fc6223a1ddc61b08c62d6c2f2819f07762ac45568a95157614b435283dd1dc90eee23183bb26091cce0c88d0a88c701bc231861b0bca16c4705819f0e662cbc80acb0716262b6c58c8b0d21821bd467386ad12d225ac46289311c2a2dac35184551729382e30d8b1908c60f2c2f2901515a640ac33d875b0fda0b5456e8d6b0f0a1e2c37881810a060cd470587a0a057186c818901588c60f2c80a875b20e1))) (q (ReplayFast.packedGroup 6 0x8f611a80390c160f543ec423580721fbc55c816b80721fac3f78b2482c300e43f087eb21d104c60e292668213188468d41018eb649b201cc06f007102e643c855680730eec0b08101021205ac01c875d026100e60b5803902122c4c0808aa502c202e41dd8eb9046a04341ed838b05ce08f464a8a5d01ba2614035423d807208d405c8eb902c20da40b5423580722a3c11a823d163d08d601c8101154a0bb405c8eb902d6042458981610776325452e838b0672069606e806a82d700e40848b1302020584583816b2016122c0d2823d1619069679b8ce682d705841dd8101034a40346a38039021202e422e84f521722b2c2e58b2f0d4e3b740b58afe834b00e40b083bb01723ae434f8d47047a1d92084c10907761e6c3754109807204040b083bb021240343ea87e31571042601c816101720eec75c869f1355040601c8af502c202e41dd85b102023d9c50d81091626341458381a509ae1d6427e8b0d1766339c083896912d62974479893101ba35b42a541a5877602e40808039021234140d2410987a61f647b385f31a2a13e43dc85c2820300e405c83bb0202042411a8c8d1db508d601c8235047b2cbc55c4235820200e40b083bb1a1a08d405084f909fa42e42e5815f201d08d61dd8d0d01721d92084c1010072058405c81091db61d742538bef1eba1cd45c9815702be0de45a5894a821300e457f810102c20eec5838109165e069405082350d4e2b2c3b1900f0042100211acaff08ba313a084c03902022c4c636896b1262058405c83bb161a343435c873715962e4424585cb02ba057c75c84fd201d040601c83bb1a5a2ae201cc16101720eec01c8109166e40346a38101208e1eec223816b1766402c82881070652126c27684a324521dd411a81f304ee0a1c3918786846b1a341028eec82d70eec8068d470792028405c845d09ea117c2778fa50b86172c8048fa318b2055439787870d1e0b7c11e8235065d04061dd803902c22cdc8068109020204c65f78b3f112a05545b34101985a0eec0b08039166e40343ea816b0fda04246938bb30ac215ac080859f10be171c7d1828d2056254c5dc8be90632441c59e41018776058401c8b37201a1f540b587ed1a4e402c251849b0ac22ecc6168d4707e20fb43ba8131020248a462682050495349e59b83bb02c200e480687d502d61fb422e8b58985b0eec0b08039166e40343ea8d2702d52cde084803902c20eec61683d31ece47643ac84f909fa170c2e58bb30ac2055c083856b0bc616bc25884cf08ce2c7c3388b3703b61aac4fe89b914b6037481d83451792254c72f8531177210742a54c2d821200e41dd8447185a32363ae925d1a1930b62238c2d02c200e405083bb021232341e191d9201e351c3ac8b58991b05841dd8447185a15842b58bb301d2042401c8c8d1a8e1f643ac880c991b0e9c59187a112a22d0c6468a7e985b042401c816101720eec22e84fd09ea117c2778d471a1a170c2e583c31f4631640ab84010e5e1a3c3c3820505bd2d2e4e38b4a888f04243ce440181720eec04e8b771f4609d42238f5882131e6c084416ba01a437c6a3410980720eec5c28b1e8073058405c83bb022600e40b590c302120f6c08687d91b422ecc2b18369192a1dd423b832d06660d242008229036e07b40a98cb90d1d0da61ed83691a8d2cf652f91b903ea03743478b398852152a084c161077602e4089803902d6430c0848c2d079a2cf464a92ff0d562ce264ad0c3020a056c5d98ec31ffe1182616c039077602e40b0811302d6430c6d090f903622ecc2b184610ad6056c6eb89a096d7162c2c18a548213058401c83bb0172044c08483cd1a912ce673d8b0e8eeb16bc95d43698ea62c7a084c16b02c20eec05c81130072430c7ea8161077602e4089803902d636840d885630ad6430c87c8bb308c2056c81a89a112b62fdc00081ad0b8e254c2e584a10bc6061c48c8169156248c408481db17d2278455d8ab30f5a429c32f89070e121c1c64a4109a1f20424023416b8f360eec375803882b7041478b4039877602e40b081130d3e351c3ec8b390eca1dd41b4810d1766158c5b580391f4605ac22d84771dae1a3c0ad92c7066505ae61384610b5e1a3c012901b041100e60868bb30d3e3a0c89f816b0d1e1094963803896d705841dd80b902260da40868bb319e6116c76b815b0096418c5ab436982c20eec05c81130d3e351c3ec87650eea1fb40d28b39185a2dac8058369227204144d0895317d20c6496b868f03ea45fc8dc4b6b8776058405c81130d3e2ce43ec8d470eca1fb40d28c2d0eea4b5c6e9845b095a3b5c2b1815b08ee167c025868f134208144a98f431c211a7e0d881ad1e8a2eca089c01b022506960b080b907760694089815d0d3e009476b4b3982c202e41dd89ab96d6351a0b0cb3902c2067a3ddc4a70eba22542e5815516b905861dd816116721eec3ae8f5d094e02844d586ef1ff200847d24d278fda2c7a3ddc7bb1672058405c83bb1bca38e41e48b3d206243a459392ff1e5a1aac5d78d2714b53cb68b983351b91349e1a58d269def034c6ac4e39877602e40b08de50f764ac46d04de58172058459c87bb1bca38e477b83cd1ff625347988e009def058459c87bb1bca38e41dd8b3d164e3bdc79890069def2cf497f4e3987764a3c59e90e89bcb1eec59c8abb1562) (q (ReplayFast.packedGroup 6 0x1f1c1d382ad025a38041728989141624a44c7894106aa2f644a78399187245a25ecc5eb12b624644a88bb512a62fa46bc8b93885e2d46507863a931f012475c8bd30f42254c5dc8ed088d3009c4a6801d003e006c0228095007211a45c9823d05ba0924122833506aa07d44a0898f009714bc5df402780923ae45a8801d003e006c0258045012a009c16e88030a4a0914241878d0d1a2f62013c01f003a006c0138b9380922e4a5ecc4d10889275e7c085f91bf9273629a85f919e1012600d801d003e01245f040f991e63b42024c0b5009238045e9801d003e006c025804513ae00e423482e5139a25842978bd91dbe4bec07c4bd98b3a2f624e6c9d7007211a40248e01003a007c00d804b008a273476f8bd7183225344a08c2d8bce3b824ebc095003e007400d804517aa275a4e6c095003e007400d804517aa27324ebc9d7129201bc234801d003e006c0248e01009601145eb8c190c5a25044dd89610b3a46f2024c01f003a006c05a834d00912f5e2d18ecc97a715ac00e801f0036012c0228bd71d721ac43558bd297c3009c35180f897af2f5c76f856b003a007c00d804b008a2f663cc8cda97af1a9c07c4bd3847a3b7c24385250b06253249ac335003e007400d8045012a1aac359823d17a624d25d9c07b04d240425c9c6ab1d71011e00f801d00361f2c00285e5008e25825c8c1890bc12e3e26484cf0cb12d9e5ec87c6969701542444b3f8f260d141824b3d92ee1f3a0e9c6530cb6060c0e94b3789fa121a49cc8011de11b0e01c8a85155e2b9c57287531ebd198e51480391485003e5f48bb90a5e1ec43d68543050a05d425e883300da234c49c8b3d001e0bec59b8663120d003e00780bf0d852cf65dc852f0a8610b459bcbb90a8612f473b8b2f8ec62042271c00f017a4c2c74c84e3092d286e2f885e7152600e454249ab8af2295a4c2cb170bd62baa1b7c36f0f72150a4a5c52d15a5251e2f8800517423852470ce7d007217ca44ad1c1152920a66d88a908fc72f8458b47e195c62bac37b8ae480e301c4094457981e615e479143f390520fcc70347bb910e01e2185c1f506151ee67d88ac30b1229523bace1f065e0cb4309860f012d198e331866d0e151d8e73782e90e161cd633789068e2715b42f3897f159216a40298713151a25fc564865f0a6a0b946bf92eb0e47112463947138bce15b41ad87230f2e0cb458780e90e251c8e2b683530bce18cc3cb8b0f12fe1c4c56480e91aaa16a469481a707e6075a389c5350cbe390c47d8bb917d2241c7898f1e819f0d8c067469f8366182a326c9cb263118be124824705ae0832289c43d090510ee21d801f08b2144a314c3551edd182e31480390c5d17ce297852d15a1144e2898482888f2b9c5798f2315b10ace051809f05a2092404b8404846b13cc27f865a832718cc56f8dbf19ad05ae01c8a9a8213064c0c8831e81ab15c4556403980de00e4305810902d603543ae84a7088e1f542f9819e81ab05ac11a80390c16042406a87d50fb21d7c75c83d7033d05ae08480390c1605ac7b1810902d61aac01c860b0566498c01c860b1dd24a5c11e42b3821205ac35580390c16498c55b40d58072182c6bd82b3022606c40d688a31766172c2cb80d48be700e4305864c888f129c3ae80390c162e4c26585cb2442495211ec01f219905864a98eee821304240b08447161a47a411e4447847a058405080390c161dac2238d7b0faa4abc88c84f909fa0fc42f944478212058401c860b088e0fc40cf44478212111c5474463971e3742223c109160e1dac22380390c163c6a223cb1315b60b94333852d0dea3eaa11ec109047a00e43058eb902c2111c34f8d7a888f042411e8eb902c244940cf4161821200e43f78ab8821300e4305816b088e04240b0900d0fa905860b0816b08c604220b0c16b021205848f4903082c300e4305816b02121c4c0b087591a0e1f6a34dc0f306421a6c2ab41618072182c389929b200a058422387130676199c01c860b25363bbc4a98ecf17ad1c4e0b5810902c247a4333911f12d223cc6068eef0a5a187e2b8854505ee21d2084c16b047a00e430581091af61a7c0894109847a042430f8ab48dd71acc539461f87da4a5c01c4109847a00e430f8447047a05ac08446218e22292a084c0390c1604243ea87650fb2188494b8ffb012a007470082ed0e26199c79386b3066a2f4c75d4621816a2a5453f81a705da199c79390351876374a084c0390c164a6c08480b48c3f258494b8aac8be72ecc2cd8c2e88c747a4752444782d61aac01c860b088e47a43428ab6888f05ac01c860b047a449434280b488031bf437f883687e30f4c3ec43ed803e006c00e894686d315c456b4161847a00e4305816106d235ec3ea869f02262e2c27c9119201a2ecc2e5859b07a6217a1b4c23d02c20da41f683f10212451c87443f19c162b721f6c23d02c20da48749125228d0da61b4823d0072182c78d8efd08c50da601c860b0fb2173c7f14277911a238491b423d8072182c11a8369056608f413b819e86d30f643ec42b3a20a35ea13bc0390c1609dc1598b051dc62ad2159c0390c1608d411e827705663b8c5518a8d15b2187c19d8eee85672c943ad87db05661e2c29283690777161c2b88abe86d32ab479a8a7f0a5a254c4a282ed253109de11a80390c161dac59283cb0fb1) (ReplayFast.packedGroup 6 0x23145da84e9123239dc72182ad0e6618ea633cea50fad26466e183351b820d1419d89911006396a5d0c2b70451264672d8a4703a2264476e8a791db635c4023851d18ce03a40838a6b174201fc03d82db0bc2103c2068039070a38841d38a7b1e1a394a5d0c5711dba29e48868a6d174210241c281890f620e8c4b488c51f0237bc53d85e50eb23d9a5d0c3a707922e8453d4edd9de22d12633ca4703a23b6c6b880470a3a264453c8c670812103c1d383c9077a0b6c53d8a65221a33745368963176a3ddc3e58a6b0bca4752633ca79148e074476d8d71008e14744c883851c42319c1d383c907ca29ec78690a898cf062452381d118ce10326b8ca47132207441e381031dba1024206818918cf0a4481f83a29323074476d8c671322011c1e3810308120cc46b885a513f604e40c280e51d3700841144d7183a2369c822499194f207444c88a110a3a3b3c32e865914d215ac2cd85e50c12185453592c314da29ec6b8890b12d225dc2db85b50f621eb47bb82ad096e06645174d7191e623142a1846b1ae1319e0e88edb1dba011c28e865d0cb2166c2f2861509ee13fc9618a7b1d36102463383990e4a299437382e71bee29ca74dc5e5074e0ef476f87cb14ca1c7c387897705ce29c474d8a729de30e6c7ec4edf8f820f948ce4edd83a20f1c63385d70a463f3432c4edb85aa41ea75dcc3f252e3aea76bcf5f0eb21a7c1964ecf83a2169432e48bf86e222fc2dc4ecd92e62a3a761c7fb0f813aee30a80469a2f3de47bd8d17008d335e2f38cd69d7306d43054e878c2a3a1a752c4ff0c153a1e30b8046917f239c45f4e8389f606cc02340b9817221da73ec34f20c139ee3aa8757008d209e05088269cf31a9458a4e398dd213e43764e1b836a011a705c349023d34a61e78f48832701bc0c941d780de36fa0bfc5a900a605fc694802303ae028423284848e3714bc38d4e01959232b457e43e187020dec0d683e09bfb1cfc4d74de5955a29fc7708a4c96d32b4c52a8ec516d23d3a47aca4914b20b9447a4dbd8d4e315a6d8c2e50f6936862f58cd09aff0e641bd4c5185ca46aa5bbcc5116ee026263dcc7b0f5935b613883809a931d441d787c89a8f3a2c3d64d2d900649a2693c6691c351e061e683cb008d0f9e1f3904c8afb1e0456d8a5d0afa2b2a68dc58b14b52dae5b5912e9a2b416c52e8589159534363d68b169a132b0c2f58ace9a0f2c0c57785eb15c5326664c8f1e9a0b06cc7804cf18782011a676c0810bba0b5c911473b93e61cea648c1b519211cee87a87a081371cec58640998132026a04ec8690381026e04e809b008d332681783c1081532560e885a51b3932364708adf05362da49844c898cb2195c29285ac98e70d2c7c5832c98db22b48f88b3098cf1fec4db840898b32c4c1d08b14985f1024206884122cd0b8614382e0978b2f145054c078d66299a5f0c52f1f552e867bb8ba11f012f6655e8039155d2f4e465896296e3014c70f810718ce06a40eb498f8f1e2fa448087ad12c31b442da494f8c4a188c023494d807e010466689d8855b1f1c15687ca92930e9c0cc84090b6e0e14473896d0f6125061aa8c06926b15dc31d4929a52e1f9c4478927808e18547b1457f8afe1e8248eca0d142228ec6aa8a20921f0f6c02348c9956607f42968bf9254d14de29b8874904f028c1f0471b95ce2b8c35c8ac088d310d452743ed976a232c79942898d722a2212fc7e9111e3de4120ce79009108f637f83910f5d04b637e87ac803f3cac2a1401b803e007400d8e871251011e0238ebb00921acc75c41138b7212dc3d64047816a00ee0248eb9126a012475c8bd30f42254c4a88319176a011c700812d00760e14388404589421c6c2e99055199100ee096803b004e2534234894900923ae45e987a112a22ed43e385e50be2044c4b0403b88d2252401d874507d900ee0248eb908d225245e987a112a22d0c5da80471c020b946bb8737003e006c00e898f048224a44a98be9124e0ff418c890f008a232401d809504be0e9c413823d05ba0a24684874f048a35e441f81f506060e4441984b1203d209e234873f12910a267f3905484bf012475c8bd30f4225445a18b7112c22ed43e585e5022509060248eb917a61e844a88b4305ca0ff45da895311760c6400f801d0036243c01d8b3b0daa0eb46448dbd1aee301459888271116065c7c3821b06e234f413e825e825b012475c8bd30f4225445da80471c020b9400d801d003e254c18c80451f3602544a0828906aa0e14181830503ea034c12083fb0271011e013894d08d2252400f801d0036011c0964289803a007c00d8289129e25041aa8045012a1e6c3174289804e25340248eb908d225245e987a112a22ed41448047874e011a144c4691292009c4a680491d722f4c3d0895116862ed44a988bb0632007c00e801b121e00ec0968e0105ca2624144892925062f8459d83ad123a0c1405e8f4a851325041aa801f003a006c022809506f62f6413a82d7051209025ecc01d003e006c0968e01004e25340248eb908d225245e9898f124e407c25884a117b12f8600f801d003624a49418d3c97b30b943d08951176a2d0c4c4895317d235e44ad8919121e232401d8ef90f621bc41c886e71d661cdc676498f804e25340248eb908d225245e987a112a22d0c5da801f003a006c01d85eb1752)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c56308880c82ab1c543cc8154900f1fbc7bd8eba8dc7014c59546e195d62bdc2f38adc88f703b452d42c384de0b0a024c94f221e01221c0c7e9111e1f543ec875d079a0122140d15b0aaa31bc0798a4e844f3dec1ed892682f31f9c3ec87d70ebe3a1a0aac70d21d503464f58ce10131007600e879900721c5438680d119721bc40aa8179161e2c345518ad9213e15c48b88d91068a0b9c4b48ab714b6231443a81cf0d262d642ab85a501d236720bcc01d01a205e20aac6f10e1a1c540688799003a05540bcc6ab033d05565878b0d15b23d4c777401d8e32443465c91790c0e00742e384a9029f055404c401d8f321c6488680d1007232e438b87150e1a45e430391651fe61b8c2e3801d02ee3fb4403814f0c0e171c012803903e6217c2cd8b2d0ac2195423d817906aa43b4355917083e7158c2b4859708c1053e113868903e503463cc814f0bca32e40ab80390e321c341408607221a1834304804704de172425486e113fe34a4730809707022c4458a8adf21b62f7c04c8b7701a12f7e85982050d8a29ea1c0c14f050218343048cb902ae1c6488680470b921c5c706902f0e2a17941c08aba96ef03a424642818e1a053c2f286f105022ddc58687ad12c62ed401c8c0f16292dde14080390e1a053c2f28cb90e2e1bc45bb8bdf183a2f425efc0390bca1bc45f78c1517be436a60ac5e502ae00e437891ef17be2af25f7c1570de230540da83851c1a011c5f78c2a96ef32e40ab83a7182a2dda615cb191ea92dde3868717029e179401c82810de22ddc5e8c6ab16212dde3d78963176a1f1c5bb8ef9164d2dde19d8e51245a401a1c0c6f10dc60e0c1c083a718550a0638a870d029e32e438b8b0f15ee2c4c5028039162e27042f281690b062ddc5e88a9106761e844a9895112b60c645da8b4312323c1c172863b0c6e04242838db3050231445074bd182ae2f425bbc5e502ae2ddc5488bd1a3de2aea5bbc583140a00e458b816905ca0cec5bf87a112a2256c5da8b4312323c1c31d86370212141c507414f9972055c38c814f002a35b20a7ccb902ae2f4438c871516ee3d9404c8e21030e053a7b2cb77094e172c0be815f0102126404c4f638a5a15c42744f5d8ae214b44418eee9c3307442d286549803165c6004cb78f26160c2a2429389a61024203818305260202389c54d0c66179c3899094822f15dc4a88117176a0ab20b9c173126903b60768bfd95921e643538afc8eeb041c3ba471380722b9a076c71301d92fc61ac87e907920cac3ec87d7117213fc51e47138f322bf45fe879915fa2adc6aa89390fd22bcc1f9871281db03b45734b519e760f4c3f387d90fae185c30a8a3c968f16dc2da816d08262d1a405c5f111de2ee44798bb509d2245469c8d37055a2d42030c06106050fce65b8b110c660d6c3cc8afd00de2b9c2f5852f1c32202c6a7805307e62a34172865f1bee241c5f88877160a25d455188e7178e3ccc80e882e9c3301bc573852f0b421e6457e86331c0223bc5e0865f10e63a6c1728aa3151a406c5948e1f07a2386265bc797161e296c588879915fa01bc32f8ae71da214bc47788f31dca2ed446589691f5232dc7994f59a1ca2a32389c71315b107ae0f58af89e9f0b9489e420d97f6083403f914e98cb319453f4a1b950e286c54145ab9fee19442d5499f881e101c0d3899e85130a245404f4d87ae011a7a5c8f31e3d2efe1728bbe97a72f4c2db4f4994de1b045774f459f6231f42a1846914ad3cde16d828b1c793cbe05081c90c26404a796ca4d0682299a78dc6231fb53c5e5588c7d14993bc67788af09e27293482f8aae9e1b1d743af804680970b940254e9d9da214bc74e4efd8bd63532778ca591da22b9276fca9b1da2292a248c49120593a6e173887693cf0cb41958e9b13cd3b762eb89b69daf14bc5714eb58a5e294a735c07f00f6177491d48c994ce2ab454a82e71191396e050809f0ed136de06880988cf719ec7438f748c43188453e4b89808e182c3ad8b8898970f342054c2582fa0df25d0c2e715512d7e5af8c7c973b0eb486e49d7973a2b8a4c8cd190a6d255e3f48c4a90930744401840e821f027c087473382023aea313c2d50796103207fc991068a291c19d8dc31b820cd472d873314da03fc532825107923ad41e48a6f0a9a15dc3138a791dae33a2313c5350bce079c66e896912c623144658f23109216da07fc73314da26445378345148e370c6e08335077a381c53585770bce14d407f8d7f14f2140447d8db71e4514065f489010f6216dc1c2814506fd03fe19a8dc1068a291c6e183bd01fe26445378e0714d615dc3998a6d13ae140413881f10c4d14066e18dc1077a1ccc72d8991068a291c19a850112ad275e15b826f0c4f0cc479d8a7301d229ec3a289d68a0329bc5368e0714d615dc11483311e7603a40818a7b0c4e1ac40238a690a3611644eb87370e8a14042528a7281ff008407f8ba08e6726441a28a471b86370419a803904a229941de8733004203fc6128ba197420cc2399c991007237046e1825114ca0ef419a8e5b0e66415c1bd8157131639ac5ab86b10d1e29a421e832b1aae0262735c72f1cd51cce4c88a6f007229ec6e08dc304a229941de8335068a291c7038a6b0aee0cec1c283990e6629e26b8ca730dee29c2399ca6b0be228444ea92c30f6225a44b1896d11e6) (q (ReplayFast.packedGroup 6 0xe454d85e71b660234553416b953a006c4e78174801f15cc552854d001e2aa40b5801b152e12b47ea46898ae61a9455244ad80360c342b98aa5153a266450c89dd0f3614e468c8aa71caa3be43448e5f12a625444ad8be9176a2d0c48c8d790f6235d42178391095a0ecc7598a0f169912b66f387c882d72a540b5830d02ea1e6c68c8aa7095a2fa4451c573154a1aac3598aa314ca1dd6401852505ba33ba256ca970b2e003c5548573154a254c5d1903b0d560e9c3598a4b1546299419fc1d1100625020bac5731cdd05ae53e8573154a3f542cb8a9502ea292c2b98aa502d6254c5dc858b01ba3c7c54d92490c0e228c22e845b021a12b47fd886525fd05d61a5877482d715cc552903b0d66292c532834f0ee9003e2b98aa5067e003c30885610ac632143f592fe801f0cfc01c8a9b003636cc54b8573154a14e454e801b0a5e2a9c1868999143227743d08bc912a625445dc8be91202003c5a1808d24961eb43d885e502d617b414281750ac62d3c0748b311a3221ba19fc039153615ac2cb859f0036292c2b98aa5067e14bc6584a978ae60cec55249cf8be215cc552879b154e0cec08b8eee882f14d42b98aa5133228644ee8a9f0f362a9c2b8833b0f422c744a98bc91eba2fa406f84170f621eb436283910e063ee24a4c4f71d71233e0d881108ec7180460445738f3215ca310c5e7139e01e22b9c5730c42006a2b9c62114fa15cc46792fc8ae715cc3b1806f1536292c3cb8aa722fe25a406e8f4a919f0d340148fa88ae71d8c5258585153a15cc54c8589152e188453e8a9f25ce37ac3fe8b488c431d8c525806f153614bc54f865f061a233c4a48589152e3464439889918a218847d3893922fa30f24a4c06f15361d8c54f8a4b061a14bc32f8d19126f03744398bde919f0c3454e852f0cbe34643da4763952a2a7c96e8a9f183242922d5c1d1069610320b5c5f50bd205ac554408d933214bc2a287b102ea150c3d684bd14320a1441d89371066237443089dd0b6e16d405e8413168e0534046818f19ce18ec3b1891489c710e44678510811b14bc2db85b509c60534046849685230f2401dc349080d009e16e85251fca1e34387871f0e4e21744df8d2d039e13fc71e840b058200ea00ac5ab154a15c42968473002a28644ee8c11043d00562d58aa50a5a2a540ce8603091a0cd40c683a7154e006c53e925b06860744532894908121034617907d004e2a6c1488609002930461d385ab154a2a5400d82ad0bca17e454d8c11066a496c0e88409081a30bc14880149cdf3f545524c118b562a945538eef12a62fa45dc8a95003629f43d88ec5070a30445254e619dde254c5f48f5d097a1eb2699c01b14fa040474387d90faa0f6c3ac8ffa98ff1f9c1a68ebb079249b415f832a8b5715343cb8aa70f32006c53e8c7f14963b1447989691cc22a541a680290b564bba63fc01b14fa0d4c2d38b490ffa1ea200dca7d153a377c00d8aa50f322a7c699897712ea23cc5f48a9518fe2a647628d2b149610d454b8c191cc33e843d64c7f953a31fc316806f1dbd34ce6ef801b154a2a7453e8d3318fe2a546a8c7e9259a0f243eb8fcf1d4931fe63f83c9152931fe3cc8a9f18fe354419687a70f4a158c31290169aa300e4083810d1dbe3fec479850512d241645514d339bbe006c5528799153e2a7453e899914322aa46998a990c5a292c2c280dd00de2a6c76f85eb18f62ee447987cb055a1c1c48a89690f6200cc517462d86a616840838e0700de159470f84fb036a18b2699caa90f322a7c4cc8a1913ba14b42b685f1000a0e9c6998a4b06a60cb4074850911f623145dc8be91cde39dc6958e7f1a723b9a699c5f10ada3b1454a88ef069a221c72c832c98e706540df4c318bee06ee0ca863a806717dc0dd401b9bbe2a7453e803300361a2608a85830f3e1eac3ce925b18f203744a98bc917722fa418c87930a961eb466284291aa1006e2c18a4b0f561e7c3ce868912a2221c4a98be9152a398455488b90f5a1bc45da89991432277435586b115461b1454b8a9b1eda006c6188f71165f2a648ff8c9c8d13160c3d08a9511724bfc35882dd152e29147b680530d121a34845851b1a66120a019ca650686377c0198a7c8d8b2ee40078f1e80672a742c187a112a22ed44a9831917d22ee45328a1913ba2a5436287930a5e42743d68d7915361bc40198a4b01ba33142a584bd143d00ce01c8aa90696041c639832f0e6e00cc8ff81f10dd11b162c187a112a62fa472f8bb91792150c3d684bd0d8a2cba730c34b00720f2454d8e07065a2a640748f22965f2ee42a1931317d2266450c89dd0f621eb41c882fb106620ec4838937082e2cba728c1011ebe0d241e48c3f0eb20cb40d9803a9bbf2a9c6d9c79725a131be1a7859f16e130ae17580d7060d089e1138f7b182b3a1c3ec496f9b2225bc8f94bef8b36387a5efc8ef0a8901c60388544968f00b45a340f78ae203da464cf2d1191251e2b68946808b00e40224b53835e377a2f7c797245d0fae2b685ee837b0ad47e9416781320faa0afc585037905662b68b528133056404c410b82160262070c0e10131038e0af80988047008c07140e5804603920b1c02302c505960118166804300840b24b778042058a088c02102212cb61ed809696571aac52d49ff840a090a4f5c6ab1fd5249e28c845d08fd) (ReplayFast.packedGroup 6 0x185415d88c90fb217943e188e1050223ec5dc88791d8a23d2464cc0b202d20a60bc87c30b3223842d185a70ad615cc41482e70d5a2b1c5278667126d20a641485a317f920a60bc85a310522b1c3cc8d9e9147037452948298fc6199c3f385990b4e168c41488a3045e16642d3879918fe2322451c7970ae61f8c2d185a700ae1f0c2cc88e10ad61f9c01c88a311c6487c60a48e3948e48f48ca48a3866a0d3478948298cce1f0c470856b1a3221dc43c8f2505011f8e2cc85a30c662afc3cc8dbc8fc31f9c8cc8c148def25a44bb8d7510691b067a687d8817f02fc8c24511966e1da20adc15b008d106622e848686b3051474c42418c2628e2024c7e523323c6c024417380fa148c2678e90817f1eac0b987d100de1f842978df313ee0d643f180bf185e0904772857284831ffc8cc8e870d0902fe3d581730fa20d643f1806f0fc214bc05f89f70ffe37cc31989410ae6255c8cc83c30d0a1d641208b89139e1a7c0d7856d186620a477082e51146343c60c845117bd0d663e18419185e1eac0b987d100de1f8405f89f70ffe37cc488876b0de2144439b87450f0627e451a85030d8215ac2c287a906b2228a360cf730d8a2452288c52f0f8e0e844bb88f310ea3b4417282fb1c9a357478f44198f5605cc3e889f70832144449c865088331eac0b987d1005227dc60c84188a2335c43d581730fa200a44fb87ff0de201543608bdf0a4a30d42d18fb70f0636ec3b440bf93ee1eac0b987d10bca02fc3f1806f0fc217ac28840bf93ee1eac0b987d10bca02fc288cc2f00523edc20cc6a717bd02fe3d589f702e61f442f287ff0d0a02fc2b9417399e6274c6178df30f56119c47187e302e61a9457d89f514624ad4288895312b225444ad892d124a2ed448c8e691a9a3e1c2f585f70dee228c4f9893505520a9460984190dbd153e645854f08ad24d660489f70ed626d441f8f028def274c61787ab11c61f8c3528afb0a2225445da8d4d0bee39a45a1895317d22d5c0b989cf181227dc475911d019620a46bc8f0b0ded144635289d3185e144488e8e548a232d5c0b989cf13ee14447e388eb8b3e014c7b68c69038a387c6dd80468a23274c2c18c2e862b0c54483417393a61eac47187e3187a30bc2bb8467122230244fb876b16ae1a9416e8afb14624ad437f8d4d169625e419a8919223a2d1c1c28173133624d45a781b911d6101428884d7152d2d1e3d589d30d4a238c3f18c3d15f6334c6a643678bce0d9a471c9f70fda1bc45a389f711c61fb428d87810fb1238e4e98c2f13ee1fb43788d890a0613c43c088e3139e34cc4a748e38bca15342bb860b0c6e06a448b8915181a2fa43d087b1066a238a6c4c9f70fda36221b3c95312a2256c5f4888712321ec414289010aee14d42aa8173126a48c448385b70322030c419836720d136ce40182dd1b5314943c64d898de22d1a4e9c9f710061bc45a389f70a4a274a699c2d50eb61e12677c51d169109068fa8f1b04812fe61728bf90e2132ce341854899631fac68f8c4b9d0e1f52604c7070dfa2bea5d1c7a506592d2e2bb8d888aff15fc5db89ae96931fb48f249419be61eac05f87d107160b9c4fb86f10b063cc45bf8ee519ba2d5c41488a30a5a14bc4b69185139e1f8448c82dd020e268c4a087870a0618dc2f2847913a7312c5ef494180721da427e86190ad1163e3c28d950ed102fe8c287ab1692250431980bf11462d2c01c87e113a6163c5ef4b4b8c662d2412840bf8f5625046b8825113ee1ffc0ff89cf0f5600e405f87e0969346143d58b490fc627dc37882dd0ffe3fdc3c6856b0a0601bc3f085eb1cc92d263d580390fc237cc2978ee48b1f163c50b49d393ee306445187bb8b0a285a05fcc2f07160b9c4fb83610a6a02fc3dd8bdf1832392c45147bb85ce2d244e987bb11312d2629a8afb00f2251447d40bf9be6493a014c9f70f5637cc05f88a300de1f8476b80dd0052032c43988ef1e3e15242b591ad08523fdc2928b4a805327dc1a6802919652d1e6d48b5683cb013403840bf956602fc4fb8ff7169102fe6f98afb0dfa1bfc51889f50f5615ac2d385a10b5230bc4e7806f17be32c429684510fc22e8c604889b11f623fc05f8bb91202249469585b5168e1b340f286a099cb1b342da4cb18be2373c01c87e28e6b0d3408f42ef85de1cd2625c6bd19c930be6178aee936b1bdc57d870913691bde37f86f7127530f62a685f1185e423a4a0c94116ae1f42617c6f715e130462d28da68c87180c32149cf95ae1bdc56a4941939e25045a490ae981337fc2f992eb10ee10d443c8ba297bf2b1c37b8ac49747373c9394b499832348254bc3c5078e011a4e7d185157525064a088a3068235c24a0ca790682297a451ca590dee295a344c5eb178912b625681ab16ed12b68b781ab02c5105e0e48c4a82eb42048948e86801f15cc552800f253102362cd8b2880370cec1728988802b1fb43a987d70faa1b9c27b8780801f15cc552800f259e2a9a007c00f003602340b587ab15522a642b98aa5213a2a54401817512d2258c60680151dde1794904925a82eb006c4518a94802b221c5da8573154a15c43e587c70aa6005434e8b1c82d715cc980408d8036003c54c84670ae62a9401c8a9b0d12105c97f87eb1a65006e0078a990ae62a9454e801b0aee2a5c3d0895317722fa4480816b1552))) (q (ReplayFast.packedGroup 6 0x134c5a44c3d987a0d145064c3d985e0cd450e8c0914222dd616e880316e930be3558a36981330243598a3a982b256c48c9230981703742c48c489813020c042805d010e016c02f87990d5224ea147c28f04112ff642084ac85930a7c1644bdf9eae18ea5eac1c90c9e39ec854499b8b062be244ac193133520a6581826d9cf2064e88581930b4609b441441939052064c136c26d1fee2af20c9cabd032616a4530859d11c215ac57c8799160631f44778bc1110e09b41ab88e115be01bc32f8e9b15da22545548f611e45064e5ea85a103252f5602b8abd0f322b3c1368b03218a08361ab87ff05ba2f5412581ed0419064e0c98ace96eb2dd45e18a9697b3166c8d34bd78c26011a5e8c139027a16944fd4bc383a22124052c51d1b2a1e2c6cb8e2101492dd616e88030b55223e3f7888f16e92d4630887ef1dd22d425bac7ef168e4a5c3ae804696a31fbc7bc9297008d2d2e32f8ad4966728044de8b32968f1f5c1e58c4a967b1d4c3744b3785ba0d241254afd8ed62d6257dc6ab15cd21fe141887f03c128e69708a630672291a518c6bd1441289e94b8e7b111e312a501c6a5127519e63588a2083c319e40f04415882a39c24fbc2d510060744424840d1c42414a4f9c07f00f61782073c0e701ca47ec19649d785f632da4e9c15d16e9085692e8a03008e0f046c182148bd3141c2f48636939f497c6db49b597d235e24cdcbd11629264640f883710ce205c209898092831d5c3748265211124de2d4846c82e72ab40b98d66926b275c52b8a891ac62b52494c6a313ad244668386a315ce17ac57948f588f62b9c54689bb15b1238e28f857588821222236cd2b0ada10a431b846d1c29142e4bc891912ee23144798d2b0ada2ffc28584111cee457c270419395f215d45678af903262c422bac797162e1dac56f857514862714504806f15da01e436288fa912b238c549444583923322136ca7b0f3239b2107c6e90dda13e425541738bf22aba09bc0cf1c0504d61bd83d1079e011a097c5a30912121c21088f4819f1ff429280cf025e01fc2688d24825f033c0b985a30ffa1ea4292812f0c8e194c09b81c7039a36ec5eb8047084230d43978444825f033c2d187fd0f5205cc1a985250f2e00a43cc8c53084201bc5eb8b91025e04dc2b2865b112a028c11a904e819f1ff429285a30f5205cc24481370cba24443cc8ed30cb613ec097813506a61e5c014806f1fea2e442f0807b02fa34941078ed5112a116c3098db7008e289c8c380cf04d922562f285f30c62027c6c1904f157a1cdc44a491180fe134c6924895912a264459e41738a4a1ff42d1805517ae1224210817311eb1e6422248e385ca21ca414cb110f32425a3e9ce15230223ea25fc8f312d21eb455d442b885612fa3ddc7bb0f321a8c3e947e7870a419a3ddd1230e6e2c443dd87e7156d1eee8918b110e6e1e5c587847b151a0ce455b802915e600e4573847b12ae1eec2b947e78fd23d6a3f1c8ef110e3e023e9cafb0e722bf23cfc38b0e211d7e05182212165169e1c8853f1d4d12062f385f117b110d62288aaa87b71f543eb83d5129d0a2674386c085032b9c768847a82f31dac0bc86a3258905e635586af0f3229da014c79902f202c40148e870fa61d7c3ad82bb1be602fc1768cf70f86324c470828110ea0b9c1728573086a0a247ac40298f86324c47080b1050200a43f387d907b61a8c96d43db82f20b043ac8bad0b4e011c6f980bf07b60f5c68c87e2850305e41408e870ebe37cc15d875b0fa6179464980390f861e5c05888e1215e0bb43d7896912c621d446582e705ca15cc21a838306b22a12176c38507160dec2b9428182f20bb43f3828117ba00e43cb87d9252e317416080470a3208d43298fdd039e01542f084cf09010bb60bc82810fce00e417682c10f2e1e7c1eb8b8b008e146411a865303061784267847e8fc745f46d2479f8ae602c48be879f0fc325a43d8479f85ce1f0c64988e11bc200a2176c7e70fb10ad6160911282f31f9c15a802902f2324c05887d70faa1794743865f079600e42b9838b0f86238443a890b12d22abc2da87b309161bc487980be82f31f9c15a81791a310ad63eb87d507aa3a1a0bcc43505ce15ca014c7e70fc21f5c3f0817915661f9c3cf8c7f1926409417687d901962a2456a80290bca3a1c6f9890710e647d415a88fb12c62bf46b186af0f66295c538838524451f8655982810fce0e9c1e183cb07920f3468c8e871512011c1c087e1046a13f417681d10ac237cc52b8ad506723ca23f0cab307963a1c3f387d48b4f0f2c1e680471d0e1f9c7ed44358fce0f4c5a883f10fae35ec1a986171d0e185415d88c885db00e476b42818fc215cc3e1859911c2168c2d3856b0c660a0455f8a5101ba0bb43cc8c5685db197c21a8bc31d350a0614082ed07b20f6c0238e870fce168c3cc8fdb1f210bb63cc85990fc215cc3e188e10b46169c3f18ac51512295c22882ed1a6a23ec913892915651f8e2cc87e10ae60a041d387c311c2168c2d3856b0072197c3f18bb9105210d483b4829a4f22a023f1c8a70d4e293c3b68a808fc30a041eb83d5008e1f9c74387d50eb20f4c1d385a70b321f8456c8a5b1d022a323f0c5a30b32460c35685a305020f4c1d385a7149e3a0454042818b32168c2d3856b0fce05e43f188290fae1f843ec90751d0e) (q (ReplayFast.packedGroup 6 0x243cd8a04801315c429a803f008600dc78f82ff0f61001e0218041003a27b429a803f0bf2156c47f8925182623ec4808be90116002c004800712fa1e5c50285b50b6e067c3d687b10e121c1c0b789c8833f00744f68535007e010c2fc855b118a25dc47f8925181e1e5c5028041182623ec4808be912fa049e02d87ad0f6216d42db8285096e05bc6d140bb8bf2179c0c9802913e100760378a01003a27c42bb80391412010c01f85f10ab221e44ad86a513ea010447f8925182627e44628977181e27f492e86b10d6627944ea87a11d6e0cd419d89d113c2276402982dd05422a5c59b8f6d03da011c0e28103120635640c280e6815f1ac44f2401d80de280401c8a090a9a010402180af13fa1ac44f285710c361acc35288ff13aa27d44928c1313f200746d989e0815f01bc3558a0080ef15c454140458b363f7201ac333065a0d3c01a40218e1e1e5c3fc817f024e197c05787c1002a2c5405d807d00fe011426285d7099e38a437386ed22a62bd429787370eaa39ec2f5802104e2484c1be814501323a64213845b1216112456d8b19118a01da010caa504e60b9c0108fc3045644b205dc7f90e1e05fc09380af0f8207fc37386ed1cf60dbc4d980bb13a63cdc0cf900908f10dbe3fc870f0f2e05fc09380af03fe1b9c73d87370dda005458a87c10cbe38a41b782db1cd63cdc5ea840f081636cc61d83c706bd0dbe2978b4501022bd40be85eb04562a3c1728fc3074e0eb41be8aa4845725cc45c8aa514ba0b9c3da41ff8f2e1c3c3fc817f024e02bc00a8b150f82197c24581ff1c523fd4297822b168a020457a817d0bd616d448588e710ea3a6c1728ecd154908ae3fc870f0f2e05fc09380af0f820b6c7358bd50a4a42a42058e7b074e06d464883c7187643fa0ffc7f90e1e05fc09380af0f8226cc2ea927b128202ec2dd82db008e310c4e98479033d05fe3d59024824f1e5c62740bb8ff23ac44d940af936e1c3c3cb85210f362bfc3548db914ed02ae73b80f50fc502a62f9908d253e4b4c17286771269021e66e838b12d2227411540858e363d141b7408387e62bca02fcf9d0f5901764b38bfb0dd100ae02d802b0176014202dc0a91476016c0378a2880b7049c0ff8a25015602bc02d8a2d10aa18f407c891680b7049c0ff8a25015228ec0148a430bf2016c2b585a31442114406e889a80b702a451d8083010a0174043805b00be3024508817f142a0d443cc87a912761ff42c6417f824e07fc51280a9147600a44dd8a42824f02a451d8c09142228340bf8a2d10c6049c51b417f83fe28940548a3b141a01bc514817f148617e46048a11015602bc2b68ca70c42245c51088f3118a16a40298d2b0e4638520bfca0d015228ec0378a29181228441ad81ff144a02ac0578029145a21542b68ca70c42245c510891d118a1fa43f28e5902fd07fe50e80a91476020c042805d010e016c02f8c09142207fc2cc87991fee24ec2c6c6a3146d07fe6048a11015228ec2c68a371fee1ffc0ff859d0f32015c106458d815228ec093c6a31d4102a604380850106017c02d805d140602a461740c592a625445f48bb50f5e31c43e440a98cf23024508858d024e031405487a10b0e162c5108a0d143a0b747f28129857e18a2054c679181228442c68211024e285406280a9015625444ad8b4317ee287416e88031836198c7c48a19205e488c50680dd0b1604a2331c6791812284450e880305ba254c5f48bb91486198c20b879b144228fc2c38f1f0f620e1491180dd141919e651680c50b06305472a458d8b1a19e220bc5251a3a3a1c7f28db305ba1d6402381c9082e388432c458d8b1a2872144c7eb1962347c3ac82888b1b30bc6048a1105422834062858d0b161e822c6c95b17ee302450882a1141a162c50680c5015202ac7e042a185ba0a82013cdb3004e0ede39289b685430d545204127943a049c51283b70b1a28b442a80c5054116366048a110b1a19e41a486ab118e28dc51f82dd1006306c6d98a310301189e0e883490b4a32540298d8f1396040c4718081030a061c15980470a3236ec70c43b7824e15c451241278c4e28b42c18c0914220d2406280a901560edc51f8a350f4228644ad811f1ed22fdc0748126876f189c51680c50f42256c1db8c2e946b03146404627981228441a488c7147e28c46048a1119c20cb4195810b021a0894697804708be189c2b04a318b1a302450883a7077a0f2454b8a1914863a143558975146e3e1c16e88031b2a1c3451a48c78b1a302450886ab0d6228dc510871f1b65163602e805f01060214043805b14050ede48c80ab015e231c50683b70b1a18fa463cbf7018a02a405585911f8121562f385f10cc5189e2cb8678818b287461780c5147e1a9473943b7810e0214041805f00b601742f28ce9148617c45128e1f0f36167c518893a818b0cec50a8345141a189c51683351692290c06285f1144a3da450c838b187903163138a2d068a283419d8a151692290c2c680ab015e18fc3138a2d067628541a28a0d066a02140418917122a244c4628e85176a28643e587c71ed20edc51288c70aee215434b80c48b1b302450885770b1a28944758a20987b02ac05787b112da24642c186409693302450882dd015602bc3f68c3f052217941c282c70f61189e61e833b1429134e29188030c4e0f3474380470cb2) (ReplayFast.packedGroup 6 0x27d64fa8a6d0f321aa457149f593fa294c4fa8d5514022b024fac9f515ce1ffc55749f58f3227d2500c7990d4e2b8a4fec9fd0b1216145608ae112722aba4fec79715d62abc4fe8385071615cc500896906ae2bac3cc8ae30f5a2724378870115ce0b743ff8ef5080e0f0473d4a01955e0d5c06e879915c623cc7628caf15a22b045008d4e93fb1e5c5758aaf01ba1e6457189fd06722a143d8896911e63b146578ad1158237ac500c9390fd21ffc351808293fb1e5c57580dd0fc223cc44e85450f260c124fcc98b1f7527de1e987d709fe141481e81b3035e30ca4a4c7d712921b9a4fac6a315c527c63558ae893db028c04f860a93d3240447d49e5936e3b0a4f0c8d90e35277603688d293b306d47de490f921e125a389c71315b126ae57189ab151127563058047220a1f62487c8df0e450f661ec890e8f772edc59d409b8f76026a4e9c9d3008d1cee352873a93a70f441ae49d1960e0cec54549c9817e1eb204dc09b160d270e8a88bda936713843e549978fda0f243ed49918dfe1bf430d498395ea2b6c84885e700722ba2248cdb5092125f66e08a77066e2a3a4aec91908d915e64bb897510ea2fa44808d270cd61eb43d885b5101e0e4c1c884b70cc5065e48b8196815702ac29a847305ca112c2bc880b17ea19ac32f84e1101e34dc156871a8af314d4790890710ea0ed447d891512ea15e40cb48139026219a4a6c7e30c352506384861a87c3357c1f0493ba05e101a494c4df0bf224a4573405b80b62cca43fc05b10fd247602d8da291ff016c6ee4007800e016c4c8450b800e142a467c00700b63cfa37bc00700b61bda248c05b000e124210fc00700b6087a405c00710151b16003805b0d89231e02d800718d907ee02d800703f522b6003805b16cd03de02d80f6871b016c1c6440180b610021eec05b07b91076003841c8c0b016c00386049157016c003907e9137001c02d8a2a8e97001c02d874a90ab001c02d8e309087016c0038b7c907f016c810453b800e14ea41dc05b145d20e6003805b132d20de02d89c2906b001c6f44673800e19ca419c00700b622b240fc00700b6287a40ec05b000e378a40dc00700b63aca40bc007141d2056003881c8027001c0094813800e206a408c0071025203e00388168fc7001c4084723800e016c598471b800e016c421470980b6001c41f46e3800e016c40a46c7800e016c41c4091800e016c048467980b6207a33bc05b107501b602d806c8cc7016c41b462180b62d3a30dc05b1065138600384e0842f016c10b45bb800e203a2ccc05b000e20d22c6c00700b6318a2bbc05b1669156e3548a4689032ac42408aac826f218c60c813687e711442b7889a86df16947764323865e233c19542e1a2aa2a92139c5e50c26183c8c687cb008e09bc63b403f83a2167c01f8da684570714082813c80131fb478d8008842b0abc17041ff8ae22b620cbc007055a34e45c940bb89fe1e0a057c36b06e205bc0cb408b9dde1b1c53540438a5e160c5e440418fde184432b403f8a4a42044fb803d8c1e2f5a01bcf8106223dda005c1d1182100267718046800f002c004800713d201bc4f6852f006e00f44fa86a70d5227944ea8deb1aaa16745ee89d918ca25341728ec6807b1e6400540378016197c760401d8fae1f54855894e80172804004800713d20104021803d1412007400589d113c200fc4fc8667006e022c35989d506aa0b744a688ab124a1a8439b86b10d4a3bd43c58d6b13ca27d438f851b0f020602045c34b0792381a01bc0370686275201bc00713d2002401b8107011630fa005c00b140100fe3a9803e8117268c4a7403f9ef21e043eb403d803a00f404589d9015e27c419d80410116276401f895d199902be04589d90012010401f8043015e1acc35289d513ea00dc05d8323115622a44928977182627e43868bbb0f0502ee1d3833f13c102be29280ae811702bc00389e9007a041c2cf80bb18021acc4ea86e3038e022c023419f869e260a05dc03d000e27a42cf8b2908ba1acc4ea834f20362a5c5b8408b8d561acc4fe8f6d13a900f64e8800b8b160d1401e803f18f2256c5fb812480130024500808b14121aac00589fc8117022c49289590175022e0048a01000e27a4020804318261aac0cf8be90d621acc35289e513aa27d43cd8a051d0a27744f0805b140a35e44fa89fd13f21f0c500897d100627c404585830f5a256c3d8828512320e146d1821509763dcc4f6419f92a602ee0048a010d5627f43e1800713d21ac435986a513ca27544fa879b0116200c4f0408b940240ec4e889f11012395447580378676276200ec6ab13f900263cc89f500121ffc4f040098d4627f2003c0071412002400e87e913c1007600e89ed0a6a00fc02180090176156c47d8bb9000e282401489f1006e27d435386a913ca27546aa8c7d13a100de3cc8009803a27b429a8a01001215c45aa400994021a944fa86ab13fa001c504800b00121c344fc8667006d002e3f689e08013002450286b313aa1ac44f286ab13fa001c0058a08806f00744f68009140a001c50485350082010c47d88ff120e3a1449282e513ba1a844ec873719b1002e2a685710c3623ec5dc8ec51d0a27844e889dd1dea0b741e182a10eb204c451e40098d4a39d2003c01d13da14d401f80430bf2156c47d8bb917d2001c50086a513ea)))) (q (q (ReplayFast.packedGroup 6 0x39445f8810f13ce1f62054c05d01521f9404280390f561ea419a8353211a3c4a042c11f0f32017401c89f50a5e05c43d580850f46167468b8f451be602fc477887305ce15cc47484be810b01741408085259a158464287e521750216193805d050200e4311894f0abe0f64282832b044a0adc02a82ed0f6212144b488f301090c9e02e828100721eac3d2834d206e0c9c68b87d9017e188c4a7855f0a0a121425f80848503158c311862507b22e8c80b411f80ba0d4c2d081071c3e381c1978623165902a63f287b880bb02a402e81710326047c03789f50bd60a041f04177976a232c3e581770f8d0f860c9806f13ea17ac2978799061a2acc0cc88ef12263c5c656862d15562ab42d4856d086211b20ccc5eb176a232c3e582ad1cd216dc0cc821e850315cc03789f50a5e0c343ff89fd070a1ec41d08963176a232c3e58177855a16d42db819909ca087a08fc1711d0a33744ba8963023e232c1738799032635cc439806f13ea17ac2da85b7055a107c0a58e690cbe19ac38d89b1101d02a6054811f8a5e2232054c17100ba02a44b488f318fa11ec08f85730716258c46581930f320f847338d7300de244431589f50f8e36d43168741102e137c2b68cca823f05c402e80a912c6232c4b488f303261e641f0830d06c201bc4fa82810a5e17ac2db87cb0f8e0ab40cc8741043d02a60c9879907c21ec466e83850ae601bc4fa852f01520a0435b8f32815333742b9806f13ea17ac3cc89c90d961ec41c883851af21eb402f905924960d3408f83bd20ae27f41768145019a12b43d18e9902ee242c480840511e6245410a8ed10152363c52b43e192ee25d44798be912023a143d88573070a01bc4fa82810a5e17ac2db805f028a415a1adc9791232330c2858abe84e30374527405d8f3201720b6c0bd02da053202ec05d00de27d45b78171032617ac297827112ee25d44bc8be9120224643d689c90f6216d42db84b70d9605bc142862f015109c60b881930bd614bc3e3873704e223bc47988cb12d216d43d687f3139109c60c981710bd61f1c39b852f04e20f841ad890b12d223c21f0c73f1c010d6e0b881930bd61f1c13886cb1aea0ab4297876b06b62b142c088f91cd2150c391842d11be242424b85b51a8e239c385896d050a1ec21adc52f0c5d09c695b8cad1be102ae5408cad151102a656289b11986247202ec79902e2017403789f50a5e064c05480ab151229c452b833d04a2032c2b980dd18fa01ac477838507d9083619e81fd177d02ae02e80a902e2017403789f50a5e366c32f82e50f6a156a054cec90107306469d405d80ba05c40c9806f13ea17ac3cc8083015244f426f856d137602aa054c05d02e2064c03789f50bd61e643d58ff705ba1ffc60c856b18d61cdc3e3897712ea23cc46280a8810701740b881930e6a01bc4fa85eb0f3208342d4835b00a645842978083004a2f1c1388cdb12ea11944138500810720bc80e8bfb12ce0f8202ec17103261cd403789f50bd614bc3cc859d00ba25dc4ba88f317d2240476887ad13921ec42da86f1070a122c77980831fee29fc559862f8cbe4392041c62b0c6a0d6c029862f1abe08b202ec59d02e2064c39a806f13ea17ac3cc87c70ede2f1c02e873f010501760c985eb0b3a1dbc3e387371fee2acc32f893706b6014c02e882e926f14bc5268db114fd1dbe8c68ff722e91cd60b881930ae63a144ba87350ede17ac446476f8b3a064c3b78ff719351dbe8a681928e6b05c40c98cdd12d223cc7428975122a23ec0eb8a0b0ece4a7c49b8a82841b05c40eb8de482e31e645b2820d0e6a16743cc8aef00de197c4fa852f0ede29540b88a8705ca21cc44c8ab118a21ffc5ee8b7282e305c410687350f322bbc6f592e28e6b1e64577865f12ba252c0eb8ad314aa42345b48ec5150e23bc44388731c8648cc074873515612576106876f98322ac2106c7990ede083455885a10f322bbc4ae8ff725c525763cc8b64841b2ac46898799041923a64ab87e9069a0fc4814811f09fe3e0a446c06f13e9083602b8ac3041a3d223dcc9f707e11dbe5618aef15a6075c4bf47398f72293c52b8eb525f502c63cb80b08407203c44640b18e723c3c3cc8b010162168c55d8ff719d502c63cc8b0119d608bc474820315ba01bc0588af7130a27d4297879916021ce4787876b08ce2c5c218876f00e60014074895d1522358c813495d874e300a474cf0f0e7216744ea8ff7157522b63078e2a8edf25e448c89770e7223a431d85a90ede297a218c8fb118a2ee44bb8ca90a8a10c445648e992ee25744bc409981320df2412c8250e1223a2287c50f00da23b204bc4fb065e06d404b49d58f32426a39ccacd0f3248621c0cb13160e2c34333873919c5075e3cc84810bca075c50f81930fd21a142b9838114121c4c01c8dcf0cc2339c4b188e12479075e4ea87c303ad27560c98039090217941c08a090ffe27545064a1f943e423a1c0c5e509020e040eb4a1f8d461c4a50ec88b0e451c4e3898af2943305ec2564a158fc621ea508c0d701be2532507c709132128362b982e70d961e642f980bf1be63eaa504caf115ae17c42f38193007227d24eac7d90faa0f5c3ac89d4940b1f643ea87590f01280e1e68130940308b492b87570dd11116854851d0a46111402349fd869a047c1de8bfd20ad257647988c512b9) (q (ReplayFast.packedGroup 6 0x2c20c8c0290f2e2a420bbcbe9120223c20b9cc67187d05c60b6870f0ea625243ea41378a5e2512089c90b12d2044a097cf470cc50366496831913ea2ba406e86bd15c60d143c787930a6214cc59f80d9060e0e443568ae7026e2ee4097413783ea26a421484330d1e198c03686f10e1a203c4728ae503be1b6c36e84e5134d04be4fa8ae901ba161c2a540f58e3e1af457140418b36074402040ed87960f3402387eb0eb22d1a067cdb3067e16b205ec2e510dd02ae24785b481530d546cc409392b624644a88bb51861021616e9222810710143bf840880f3200c16e8c551de901be6a68a7280bf0ab410f405d81ba2962024c1c702060502015c0e524bd00a60158eeb009200a43cc802b10c603b402e86b91e710176014804910c603b43cc802b1f1900a63cc802b009200a40c9863300ba01bc4fa852f00be2b1452b91ad01ba31ec2a286f1017e23bc4798bb5110e25a466e87b1012615cc1c28ab315aa315c6af88010ca23cbc13980470ac213f427a8ca480bf1e6402e806f13ea00ac02f8079010631ec2c48f390f3201bc4fa804918f6162401586511555020e3cc87010056012478a8651261d01e602f879900ba01bc4fa852f00560124234854911e625a43d68a4d0e02194452d405f80561a9c138405d8f323484015c7990092168c014819300ba15cc04281370ffa1ea474288fb00be033c1a8802b00de05ca02fc525026e24e47db80ab00aa183c30980a91c8d017602487ab06c201bc01580bd00be24e402e80f512722004041807881eb012401489f5032623d407a89690f5a1c0456a8a891376295a07ac89d118a24d407a85f914a229ac54181fd18a103d638087ad12c614bc35d817714d626ec523405d8092017c49c88010f5600a401580bd00de27d4297819301da24a426f8e5d00ba020c6fe86a3227a25dc06589b1066e0864454832101ea15e202fc7ab009200a401580bd00de064c55b805f12c62ed44949176817b01bc2d181370a4a1ff405580bd0ca6196c0e989f30346060c0d38f3c817b168c09b87fd0f5202f403780290c62360c0d4820b1722191a05ec5250142074c6cb8fd11b7502ae2928fb705a613ec667402b80de27d402485a3010a04dc29287fd115a00ac5ee8fb700aa184c24480a9825e011c2688c34805701243fe80290152168c3d48335026e14bc23381930c66033c1178a7f133a2acc52682e50cbe03745fc8873120e0e441c988ef1132215c4538549254e0ff421b88390c4200ac075886b03820482054c5a30ffa1ea46f5834d019d021602490e3127218d2041c34d077a27f4196832b072e12b48c38d2904510176024880100de27d4297805d00f30d341de89fd065a0cac1ca8397095a0e0c15b8cd480bb37cc05f8ba5227901263cc805d010a012403c87e91566197c7a7805d007227d429781710f6a3eac380847a80f30124042805d007227d40b880791f1e14bc32f80a912d241645468ac905ca020a054c52f11e621d417280aa80f302a403c804900ba00e44fa852f0b3a2f747df85e5129e2acc32f8ee50ae60f6c6a083d5057627241c18963028a232c74c40a980924b14042805d007227d429781710d462a340768a75041a296a024c079010a017401c89f50a5e02f402480a882db347c78d894f0d8101260248d18817b1f9401c89f51be6097c5d687530bca253c1ed801d0fae0ae48be86f10dde1ecc2458e8a8153017401c89f50a5e21d44b480490ae60e2c3d987e50de202fc3a9801c8107160497d407980ba00e44fa817103ae02a408a879900f21dac26f856d0a5e020c4b4896312da23cc46288cb12322fd42a28d2b1cee3c8c2db863b0822047c0c888751dca05b41748812810741644d88cd7017901e63cc80a9010a017401c89f50a5e05c4076807915062b545a58aad05ca21cc60c88ef195a2afa03cc0a901da1e6404281d700ba00e44fa852f02e2020c03c897f11f6032c5598e85128a15cc6438d9e81071f940df8d55010506fe3f28ac515561aa453482dd140628146cb8b88817b15b429780bd17722fa448089b50a861fd492585b50826277421c40bd8ada14bc47d8915017a1514479818f92d234e43fa8a32817b15b448a863b11f63c8c0c88e1508a6037c06b8a33037e0e4443480bd0cd61f8a054c0a9211a02140eb805d007227d429781711da223bc47b88871056359c3f4818f1472285c2b989570d0a3a9410a8d6314c61e643548a88842b2a0c17287110f6a0e143338e3d1dfe2b5c3a98214831f017401c89f5015205c476888ef110e02143cc818f13562b520c7c05d007227d405481711da223bc44381d7010a359c1ab87e90a5e197c35187b52336346416e8a0512ae0f0c6b48ea4815302140eb805d007227d42978a4905ca02a43cc8a570e72197c483887511f625a482c919b1ace1f9416e8357188228143c08d690c1502a652386a91d29021605487a3010a1e9c054408580ba02146a8803913ea14bc0c783d30ae61e648be82e70a6e1f820c7c05d010a043a05ec52f0f62332c4b4896312da23cc465891917ea15142a185b50b6e17a47958cc3017a104c0c78439083a233443088dd0e1205b424b873d04aa338a140c56d1c2a2ffc5118ca6823f15b470a8bff194e197c51140a98f3201740428d51015218d2087c7d91f9a319a054c08500ba1f9405483c9069a) (ReplayFast.packedGroup 6 0x1204556832908921a5c24187cd085225dc47991628653251c55e41c380523db42d28ab115720d841ef84330f36372455d413f8b3e2ab429685a515621204050813f074e0f641e88abd152a251c34b86931be904fe1a7832c81cf014c7b68329086e088c2108e63028204fc0e180e68843040c210443780a6091c1988e7d040a108605a8c2323f50ca67b68053252602d4731851b016e0ca42438421048e08148fd44338d4a2acc3cd8abb0052432401c80151562370c19a86ab0d4a1ac455b8ab3155631bc0298f6d155a10cc1c2917d07a60474964917b035e0cb43058e8309e2144c8fd44338a6a1ec44b488c520e61a4c17644319bae0cac63c8a4c865700a455c410f8792043c3ec843106560afc4a744318faa49b44a7441f88a214d468743ed807200521f0c9770dee32720f7c1ef16b5097650e825c87ab13fc2798654879b0d74256807b02f63eba1d2c18907490f2e0f882151aad0ede2b98aa48327064c58a439b8926123c4a6430188ba011a0b8c7df02e109c6175880e802b0054557420d92a625445f48bb50b321f1a091c7f907320f0c7ba87d71b063a9200ac9f515d209c400a8e2e81b3278420d409d8552087a03cc6e709b21e1a00ac30113ea2ba403c8ae1002a39544a98bb917d20e6c2c1820d15ce26a43d88391076e17cc004809d02460364542430193ea2ba400a807915c239544a98be91772160c1068ae70f5a1ec425e854b20ee0c04004812393ea2ba400a807915c239542c1809d02450ede5dc89070a8a19ac3348a108737275c3d8438d876625c21b3c74b167500263f68009129e1d6c71940098fda38ec004435182f62dda19bc1af0bbd0c860ce81a11bdd01e603c8aae83a714942cb81d2826b04d410aca190705083e906820e80f30cdc03c821506a20c8457543518eee1de4401872510ba26dc2ec81cf0816196416081b509fe011a190c01500f208543bb87790de2200c4fa8ae90f5a25a460687a10ad60c8432e82350cb6388471e840b0582011a190c21513ea2ba40e78320842b27d45748351158236cc10a4327900636044f2425f85ba306a12ac6d507fa03ac2bb40f585ca3c2a03cc327041a2b9c07a825500f2097a1a9c5250f050956571820d15ce27d457486bd0d7e2b047f28a6c81eb083457380f50a4a09521a8c9f50d622ba207ac38501ea2bac00a820d15ce200c4fa8ae906a21bc4710835315c61cbc0e783970cba2a6c2b58f1086a7083457380f515d6005419389f515d21aa4536833f1fca294c560859312c90d461068ae710061e0a193c9f515d20c9c00a833b06860d145758a8514da294c3fd8a9706a22b9c1b383530a322bf21b3c7fb0bb22d142eb839b19d90d4e4fa8ae91d9e2bf21a8c7fb05ba147485483b701090c9e1d3863313ea2ba41a88aed01ea2bac193820d15ce14742928a9706ae2b045428a9b1a323a14453895312ea006c78587a10af6233a193c35313ea2ba41938afa86a727d4574880315f50c9e193878a81eb0c9c3fd8353041a2b9c4fa8ae90a4a2b0407a8fd686af0efc6784351864e0f341e580470fde0d441a9c78b066d0d464fa8ae90a3a14645ac434d8e06250219bc20d15cd0c9e4fa8ae915f60b7412f43218e5e09c218dc10903810c0e733870907190be64768bde85a735148d4425593ea0954574401593ea2ba41a28a5306762a141a18a6d155e00544fa8ae90d561ac457388eb1581005600a833513ea2ba4557834314da0cec542834514a62dd457d429185ba212200ac5f315a227d4574833b150a0d0c5368aaf15c20054572866705da25a44bb8ce70f624b2c573838515da0b743f68290802b27d45708ae915a215c455782f9118a0bb435286ab15c61a4c573855305a600546df42f98d9627d4574833b12d225dc3d882ff05ea3c7447788730d561a443618c9d15d90bb6479861e85a727d457486f10e1a2b9433387ad1f5625a417b88f3196d097e12f8a6c85733a1c40642739eea2e141ec40d985f20c0455789531d0a2a6c4fa8ae917d235e418c8bb913521eb472f82730a8a152c7828531097a3dac3318a5311a2036421c4123950a048c4a98e8515360c645dc8c2b17ce09cc7b588a324a60c1a139c9f515d2254c5f48d79177225444d48ad10be641dc7308ca10cc60bec4398415025f19ac407412392a62fa48e5409d92a60c645f482e5025e02741c8853f060502765578273043608444d489f515d22bb43598a6d12a22ed45a1801b05ca2abc4a98be91af2256c5fb86ab0d621a6434a8ae715821f2443982a1063620fc33988a314a6048c734809c84e726a44fa8ae915da1acc5368951176a2d0c1728f0b0036254c5f48d7912b224945dc8ccd04e6019473484e70d4a1aac3588ae118262b8c5738ac110062b9416e870d1b5109ce38486c70c36214c73087ad1cbe12f467a80fa825f27d45748aaf042a25445da89f515d22bb45a1801b05ca3c2c2b88583119e0e9c2c58a5315c207442c38ac10ad6254c5f48d79063226a41178355192a0cfc6c780e915ce034c666924b20b21fd4183821b025d09c63528ae284bf27d470e42558d622b0210ac6b314d908364fa89f083fb2b8c01c8b0283af1e844a884e91cc2250209cc35501c204e20dfc95b1232024c217821e832306443588a8e8353254c4808be90f5a25841b340b183221a9454740298052))) (q (ReplayFast.packedGroup 6 0x1c343738167003a008c04484d9042a1d4c38681670dce02244a787dd02ca011c0d891d082cb1d4c3ee870d02ce1b9c09a800909ea437c0838568826b2de467c826f008e253c10540238e1a1d4c00e87df00121b9c0b3803900461f745cf813507a60f5c1bc8373008e076425284f5093a15a42ed820f2006062a09ac7530e1a00743ef800900522dac21840238e1a1d4c00e87df00121b9c0b380390c4a253c31181d904de06f413287870bb613042558081073e008c0b2818a826700a40998029026a297457a87530e1a1b9c2458039002a2b6c29a82290d6e31f209ac029026a342c3f68ab8826b00a43a9870d02ce1b9c09a808915b62bd42458039002a140c1148901122a329a044c0390012167c11b84c109da3fd4211808913161a3a11bc59f0f0e0abc14382df00a6121c244845d084504d63a9870d0dce04d40148acb15ea122c01c801515b6260c29a900113d208a60148039002a2b6c29a89830b6908560de87868417129427a925f0ad1059e3868b3c826b00a4099c00915710476014808b0f39031e28f8482811700a40458e8d07a6031c19982b703de355c6be832d066a1f0c08e828904520d3c705868f16d610a409988e11572220c3d0411d8052022c74683d3018e0ccc6ab82b704ea01ec03f81ef1afa04741968335026a00e45a991a502c6011c705823b0d1e0ae455c844309fa13cc243856b02cd022e1e980c70666022c0f882b706ee0d72045c08b04160f4c1c180c7065a0ccc5a989951c160fe481f821504ce2322045c20b07a60e0c1c280c7065a0cd4199813501160ea41a78e0b046e2d4c15c868f008e13fc27e84290ad200a43e188e12206320c0148cfe8117082c1e98383070a031c1968333042a099c5a9901707f20f4c063832d066a04d4045832a84cf0f4c01c80a101460d44114421587a60e0c199803916a60d44898802907a60cb41998a3d202e3d9c1fc871484170f4c1c1817b070a031c199813500721cbc10a820b04ce08a44a7802503da0d4434780a10ad2158c23b846084cf04d4063821502f61cbc14483d30666028c7c982bf056227e43c3868f0992099c29384750ac9099e264847d0a4d082e14483d30666082c11482bf13da3d9a105c02905120f4c1c18333007200940f68351014206bc232868f08522d8c1054215805205ec3978289070a0f4c196833307520d3c11b868f085204cc4ef820b8f86238467e87b08267253c2b18f670ad211dc3ac8c26818f0f4c01c80c7042a0dea063c0c707a600e409980a305760adc1578f6719b2099c1be83e904d632c44f6810b0abe082c2578427087a1a1c410426b805200e41e980c702660aec66c82b704ce0df41f483851e760cd47b3824d026a2034308826b069e0e048818c8284d700a419a838101172f9c045426780720f4c063813305763d9c15782b7014645bc256807d095e099c4f6855f020e109c346843d0d0e149c02b8787048a3132133c0c7007205141e98133056e3cec19a82bb19b23d9c2f280150f860a2430887ef21a22384195808b12a624042db413386ba09d403d84ac818f0f4c01c813304d6031a099d08706a1031e12680c71d0e4a6c7b3826700720f4c1e58f3b06ca040c0958133074a011a1b2c24d018e0a24743929b1ece00e41e983cb1e760cd409a802920ea1d9455c811109fa059c2b5856082cf1e846d68952818f00a401c83d307963cec19a813502ce3d9c1f88737018e043408380470eb22034663836500522dac01c87a112a62ee477887a112a62fa46738fea86cb00a45838b0d19ce1bd423140c7826a059c7b3823900720f4c1e58f3b066a076c07480c70f42254c4a88be9110e0f341b28ad6879b03a401c80151e462bc41b2c0e900721ec46738385088e04743ac81ab008d031e0148039002a26f45838adb13062bd429a8dc511f623144808f510b6e16d437f86d1120e34e4063839a847300a458c4167805200e41e983cb1e760cd407485e50366253c088834b157200e400a8b1b0f4225444438dc5155904d601483d300720054589816707aa3d9c09a835104d607c4743894f06663cec57b90fb15ba0444074834b069e3c8c65a8f96826b0f4c09a833304720d7415b8382847300a409a8b1304720ea41b2423987a604d419683d519b23d9c0b380471d0e13c41e6837b02f60fe415c872f04710f361ea8f671d0e059c02384f107a604d466c8d7d047104d61e98039079a00a407483d51ece179458983d30072028c09a82b71e760cd421b8029162600e400a8611020e2bdc52f80dd008510de2468adc87ab059c1e983d5086e11a460b835c88d300e4256807b02f634c4746443780522c4c1e98333147a1d6487443d582ce0f4c01c83d506a30dec1a8838287ab059c15d80470eb210ca1d2c3d5074a30945bb811c886700a4875433785d60e6a0b3c3d30072028404f8167036606ac7b3926b13a60df41e583e91575059e1e9833302ce3d9c83781af1a01059e01483d306662c4c19b816704460d9219bc0a1004a0cdc935809f0eca1fb455d423980520cb419982291c1608e43c3880c884303846db42b980521f5c15c87dc87bf1d6c023432980a600e429285a51d0e196c32984890306133c2f041c3805226f45528b070296051c1cd40b580522ae43598a671eda014c1d385a50b3e15ac05a81c3152a0f4c55e851b1562) (q (ReplayFast.packedGroup 6 0x198437d84910df214c4296823b065e13d441a86731166186c354835f0b7e1f3c4bb88f3113a255471f8683068e16142a5432f8cc207e42db825b0ff20b742df87cf12ee25d442388bb125a084436f848b065d16fe1a482dd0ff20e9c2f7840d00fa406c196810d03a90cbe1a4837106d605141c28015065e267a248c52f10ea3f0c48583af076212442da45bd81d2041c284823a85e70b847e2415b8d4e0992080c67107ae0bc43ef83510de2040411c83e90b0209940ad87d50fae40cc4a7415b8fbe3c6c3ad894f02b504061f686710a5e0b7c1eb82f10fbe1984179823b020205b4170867d25d516de354835e85e719c4178835107da15b429a82df07ae1bec330854d08c619f465492eb11de232c2da8e9905e6048c19542f3876e0bcc0e142f185be0ac4379821485df0b7c37a82b082031f7c1398101129d076648082ef128a0bc41cd81d882ef14bc0bb45b1a2a20cfc23245af8a3216947ee41a98a6a254c0d486fd1ea116b63ac89968b530d142478e8514bd12262978b9888b30d54207818502790ca61738fb4811b12dc0234049812a0f346e18345149a2c940248aad059a3db46e94049812a0f346e18345149a2c9404683350a9a1ac455580531b26169429284891d9613f422c8d5b00920b642148329157a16a42a680d50fa516a652685250b4a014c24485f9086a020422092d6886b07342958654811b11240468d93086a2ab2166c03d17dd0a062f3828085930b2416641d98f26076208bc5f1022d048e00481228b4701ec48f45a18b6218c22cec5b10bc1164e2d885dc8b1316c45bb41638b62058a00ac5c9002915f62e180148af7171c00a40e381c600520a7c14f0029128e25180148af3175400a45778b7e00520a9c153002915ce2de801482af055c00a415d82ba005224fc49f0029157e2e980148ab7187400a453f8c1a005229cc609002914de30380148a57174400a45278b9e005228dc5cd0029129e25380148a27186400a449b89360052254c4a90029128625080148a0b1dac1074007805a001a07ac33b01e914061bc8c8c82e70f240b9408785ce021a271c803178506c60d88238897312e427140ab8a5e02aa27bc7ed140913d60168a1086df0dbc23f441d8bd6263a0fdc02f03f500c6018841c89e30f1462f41238512048a272c02f10fd105e3f6841689bf027c3af42939c420a4a265c597124d009e3fd802689931fb472844c18fda1cca167c07f059d12fe9288266896f165c45642cb85960b8a03bc077056d078614181e0895f346c15844ad8a560d42255cb2706a1127676c823a81ab035419544938a720eda247d25b076d123693b8266890347dc13243e7a23a08521ecd201076d0cc686d8192840b42f416f413f834e0f9a07fc0ff06bd039e61b82e2812b02546e940b58b8a005204acdc3079a0d145268205044a088c04a81031f3647ec22c8053164a146c241843d25ad025659280951b860f341a28a4d066a02840298e630d4a2acc05a832c812b08146e183cd044a02545928dc3079a0d1452683350d4a2acc09f80e6840b370c1e68345149a31bc2408335164a3db41028331074e12341ec8047157a395c1e88abb1d5e2a52246c335079a370c1a28a4d040a0cc459280530142398c05a92d6840b2c947b68053048e040c7cd851b25ae014c10291fb08b2144a242c5cb0029012602480e725ad01267b68053009214946c987f7008e13f427d87831c120b64329870f137d11f6265801488f72fbc01e8225065d0ca67b687eb06510cbe083834f065d11de356826484d71e1c3c182d504d511d63d68a908843497c210446d9c6a282a014c0291d59033e01480ce88d300a44e84465805225f2231c02913050e060148380888f00a43df42e180520b8202dc02900b5110e0148bd8886f00a4711443180523222211c02918b10fe6014857c87e300a468a43e980522daa1d5c02907550f5e01487d087ab00a472043d380524aa21e6c02921910f2e0148b20875300a485a43a5805238421cfc02921710de6014910286ef00a48884373805243b21b2c02921410166014805886bf00a453b435180522bd2171c02913790b7e0148b06857300a41af42b780522a3a158c02916190abe014880484d700a4404426780522c4a132c029159508ee0148ada846f00a42d742298052297210ac02915fd083e0148b1e8417268c12841d98b6a16e40cd8fca8187371429a80c3179621dc47385b6836300a45b58c6f2341008e29a8faa803b0074011817180521e72044c6a514ad007638787df01121d4c5c1801d1291022601480891572008c04492d682cf014c2d28eca82cb00a45478adb17e62a92099ccf3006902263f58a26807325445a189531a32373417140358052311c565402380461fac3a98035173e312a01ac0230fd62d82011c7530e1a1b9c2458039002a1f0c3b5813300462c6c044817119f2321c0b288e102ce1f742f284f70d3e16d44858c0d006a3cd20b3c0390f86238458d801507a62c8c16587a112a6240436286e10b6905963a9870d011205c401181330dce2c6c2458039002a1f0c47081650bca13dc3058d830b6a0e1448588e711e625b43d892d282cb3d9c4d0895317723c5a044c08902ce09343a9879b001e1f743ea83a70fda43f455d408980461d4c38686e702ce00e427b89ed0846257c34740238ea6) (ReplayFast.packedGroup 6 0x3bd402b858f057e0912077c6b51dea0d7a009c0ef00260bbc81243098d5a0ac2109c46304ca08ec6ff841e80bf051c0a48a0e8027004c0c980ef05be017c10942338b6a36ac31d41f786a214bc11d846307aa08e40fb844b122e343c653845108aa12e2109c32b07da14bc81286fd0cce0b8c27b80090bca08ec11c81f71a1e112c439845111de10e498988d1080107de11c92ea8273072c09c41df86a20b8c11d84631365076e2ad857a8027004c195404f8b1e1e1416082bb06f5004e07782150f3603bc02f8013009e0b7c0fd81db045e00a41a8826703be0adc1de8349065a3304670810d0216156c1ae80470946055c22f857d1c4e109a0efc66705c607dc4ba8f871cd235d41d986e30e121c8c47289911af20e4c06f896912d62274722887512620c2441a81df191507de37e86ff0dea0b8c5dc8be9128a35e44c884010c4219cc48681f71f0e39a46ba83b30e4507de10d82e312ee25e4491891918261b24238846f08d6152c31b864101ba17dc47f41db876e03bc10a805f009e0b7c333802906a21e6c13383771dca0e2c4b585330a620e8463a89310bee17d40afc3af0dc6016c4728f7c809f16fc16f40138656018c1db835f05be199c014805f01de08541a8804f061a0ef40fd854d1ed608a41f482330a5e14c40098d4d12ee25d44bc8923125a24640af821318261ad40fb808f03b6153a109c2e3042619cc4c8902483ef0b7c6a68979123225dc4918c1303ee136c31b41f788ae236c01986e2802714c4299830d076e0d4417185f70bea085c009821f0e363e1c46c89771246304c35a841a802714cc17183510bea14c42fb821703f63dac11483bd053a076c35a801283b709341528d7f06f6323c133401384ca179429785310a66199c17181f71826248449686df1916122c4728485002605740ed804701c611746c341f78a6214cc171841b11ae204441e83eb03ee27ba119c6671bee21d42f585f70bea24bc4bb8f87043e0a9435a86df172a4baa0fdc23b08c6463a027c2b701de017c2b283b3076a0d7c10c82df06a20b8c35a86af08ca40940fd804f015b037c1c9806a809f1bf437f8991080219dc3848831112e17d4734804f015a37dc4bb881f110a08ca0fdc0dd0cce1bf403587b5072614cc298899103f61c246628be31cd115961af82b7043200a423287f087371ad41af437584324ab212ec2a504b907562bc81d480bf017c19542878d6a09920f7c2e5076e047415b405f80be05fe17383b680bf07bc02f811501de0d447b5834b077a118c11c828707da064c0bf8267065a16f4462891712ee06ec0cb428781de08543cd835100be3dac11c846304760c3408a87930f220b7c1718267023a1bd40c986c511f624544ba80c31c860ab4217864307b9017e02f81ef85ca0ada080c5210ae9017e1f481ef02020b9c1db811d03260ef4133830d04521e4c1a882df00be31f417383b70f220d4417188ef177223cc5da8b8d122a25a401987b10b320e143e3837b0bca093436f848b0af907be08082e7076e04740c983bd04ce08a43c980ef042a0d4416f82e30de20fa463e88ef177223cc5da891512d210bc01987b11af20e144c8905706f61c240be829d0bc607bc0fcc4cf0d1d017e0c982eb05d20b9c13386ff0f260b8c2f581f9073616d4480891512ea00cc217805f0f9507e613387931af20e4c4b1842311963392080c17f01df0d44378867107ae0bc4080819303f20edc077879306561fe41cc832f05ca0adc4b983bd028a05f41bd8325069608a46a28c7d081623bc14388cb0102157c2f58e98864b0ef41bd90292366101c6ab837483ab157c040412b8ad6387c11c40ef8ce20f5c0fc83b705be04040c982f10de216fc2e2852d047603bc1d3832b0ff20e641978d7f06fa15e42af896702ba15cc040916d23160b6c02380e3080e102c22f81d5025615a2077c5c50a5a08ec37882df0ce20f5c080819303f20edc2df82f101de0adc19587f907320cbc7b58973077a15e42af8d451d3d03be2e28101032600a40fc83b705be19c417883d706a21bc418680ef0bea1f3c4bb88a9064a0c74354835f04ee0f32192c3b704320d7c19582778ff20b748ab858e81df14b411d85310a6619842df86fb06a20b8c2e385f70f9e25d449680ef0436203c13b40ef86a217dc3e78977124622a41928c130d4e03a4077844904ca08a42cf85648b8f16fc171883f197a14b429886f90cc2304c353867f08ae235c46d88df106a1b8c24a8257170e211449945c58202064c33883d703f20b7c17886610de221d44bb8f87076e19c41d3832b05be064c2df87f9065e35fc2bc855f12ce02048b682db0b1d16fe1a885eb0a5e37da197c7f9240d07e633882df02020bc41eb86fb0df21bc4173832f08c60d440c985f50bee0b7c19587f903f225dc7c383ad056e16fc12841f985be1984195889d10ea391429981f9053a1aa41af82dd0b1d170e11b856083f30b8c391805b0c4207e44aa455b8ab6144c02343eb866a0d047038228865f0b7c08082e7032600a419782b70cc22e744bb889d075a3f0c4bd86fb0df20b8c1f586730c3619fc4aa43eb8cc2096c0fc821b10890cbe33883d705be198437d810103261be417882e700520cac1978e9b1f862f0443c83eb0b7e16da248c34104510fae1a882e3047608e41f5931310390cbe18682e306a2))))) (q (q (q (ReplayFast.packedGroup 6 0xdec0ab811101020b6c1318445008e13fc0634111877a02cc1bd81dd1006148c0ec80470a72126c2be40b3865e04741de8803205e148c088838302ba058c059853703e215f4101849b008d058e2918803065a0ccc1fa83f7040606ac32c40719006097a026c6f1065e017c1eb801302c60cbc08e8803009a0b74278858e809b40bc291880304520d7c1a0816f03e2080c01e86590ca606e42b5859704ca013406e852f00e1080e16a82bf0f1107c68178523077a200c814833307ee3af42ae865882df40bc40182f1205e148c197811d100607c432c81c907f605ba0f8d02f077a200c0d583f513cd06ae2918789233a1da2088d02f0a460e541de880303b209d40d581f106460ccc1fb8111036619620ecc2d505761e220d5c39504ea00f40f8865907ee40a20b1c01300be1bc41de880320ae0dec0b182db05aa09d46ab832506660ffc0d580b3008e00f45d84163877a200c20581cf039216241de8803081607240e7816f0f0a028c51e82bb06660dfc0b1916e82df200c6ca8046828f146c295816e818f13e42be40bf86ae102202fc32b0026017c05f80c70f36099c17786f1028e146c295902f02df020416d88031b2a1e341ab91be828f0adc05f83ed03260cac009805f018e1e6c133802905be1bfc177836105c605bc1d381d9040608a4388889f124a24c43338bf90a5a08ec29b857b028e217c6148c1285e30b5460d42b982ba14fc2bd4203900607440f28203008e14fc0ee86590a4640ba101c1d110060b5460d923883cb147429c865883b302fc1f68193056e05bc1da83b3074e0cac009805f018e1e6c13382ef10060b7c17186f1070a0e4c4c8870909ae07640e891cd008e07760ae837c83b3200c0ec804705c2072415c840883b30fb416a804e82df1bc4009805f0656031c05f879b04ce0bbc0f182b705ca0fb40c9802905be1bfc171816f03b20e141c987c90fe226444bb88a91c8a0c7c0f2822918a203ac0ee87e283cb200c1f68193010a15920f1c803056e119419c82dd045236541ab833e83b30b94401879b04ce1bf437f83ed032605bc3888305045207440ec81e30a5a110c11d85370cad078e1728e9683b319b4235416f87da064c1b082e3113e22644988bb516861f3c18e85e5028e199c43941478f1e14cc298857d09161b7c75581e30405031e19580bf00be004c37883d705e2149c19740bf8656017c05f82670a5e0adc00986f107321fec3cd87c1042a10dc1788b450bae048c17282db032621cc4778899018e074411480dd19663142063c2e5120e229c8e6840b1992011c22283a71716467439b8fc3093e17e411d40bf8a5e017c1b082b700260b7c17186f1017e0bbc37f8147032605bc1af832b1006031c4c8886103ca073c10c81d91242304c35a844904ca14943c6836f05b64c620f2c2df00be0bbc37f814702de031c171899110c20cac00986f103c90cf61d9870883cb0b7c15b83610a5e064c1af880305c6079410c81d9205e24848e68c130d6a099423283530ed213fc11a920b0ad6165c114823b0bf21542063c14706560bbc009816f06be02fc297805f056e1bc40b483670102031c0f2c52310060d7c3c6878305aa396c02384ff09fa2e3c06dc36f050d031e291880306be06e40e481d10452015419e80db03ca11041a9878d018e0b5427e804686cf200c297807f05b60d9c0dc81d104520cf406d8da903cb08a413283f103c90d9e40192390b1d0b8640182dd0392306c664416f85de02fc0a3805f00261bc4195880305ba36cc60d858f205e47341f581cf10f9051e177805f0512004a02fc2b700260b7c17186f1076e0b84195844b02de099c0a383ed0a5e199c09b887310ee248444c88e700be0d9c16e8cef07a61e7c19f822886cf0fb4297880306be086435086b508920994292835306de44a43ac84291d0e011c975920b03922e6c1bc405f8e8e1d24366805f2615051e16f816f04ce1bf437f82e1076e0adc1718193075a0d9c20f8977028e0e3c59d8a0b180a26443a685ff0e110dc62b58ddb07e10d9e1b383b7056e064c1d682df05c237621b3c013056e064c0b7826708960cac17086f106ce14b411d853710060dc4242857b0a3614ac040842505b615a42b08c430b36192c95f92a51ca50dc6296823b0a6e200c15b837100fa073c29586570afa166c21289e286e30edc1d6837086cf0edc1d6836689670ce411443678a5a08ec29b8267076e420c74288a706ce06241b88485084a127e2b085690b3603a41148339063d109621284b286e30edc0a28f9f2146158c45e859b113a1e7c11443678a6e15f42bd817b1f3e22948e8416f8656004c225880305c20edc15b82df0de2136c10a843706ce05bc1f6852703261f044f28385073a0dc4296823b0a6e15f42bd849f09363e7c0f943718f2a23041b58d3d0d9e05147e185e50af505be1b3852f02dd0d9e1d383ad0cf6064a0b7c87512ee1e5446086fb0df20b8c37884b906e20dac0b78149070a186c27b8367032513de40187c1168a0b6c67783d30c8912e63ca88af0de212e40c9800904761a9c3b68265045214942d2817489b71eac81144b990ea25dc3678b3a88d719bc27a444b85e20bbc811441f8a5e391443a866f0da61b4444d88be828f22f44bb836d06d605240a386cf04b2186c3e785fd0e1102e6333845101710fae401808505ba) (q (ReplayFast.packedGroup 6 0xb440238e87263619642668528808b1bc40588465079a135c0e1807f07da0cec172833904521e6c13381630c2a07443f785af04ca07c429783090fb60e9c1e183b707161ecc4b4896311e62eac1b6836b0296052412683251fba01142b5823b1942150c47c8875085a07a427a824f00b50c9628a84ed0dde1cc2184c6150eba13cc146865883e30b5c14c922282c702c419d826705620d4423b80b106760ce411482e5079a0fb433884650a5e014c3d6896d123225ac49f8969118a23cc05186291f560b1414084eb0476140c22e859f090d01fe0e180b108ca0f3419a833100fe07c419c8229061209943cd8162819b014c051845d0b3e18a46c784871b760b14066850309da1dcc05a81371279058e02989cb0c661bc413382af0f5a258c5da83250e62058c26684d11f090c9665c81cb064a1f2c50583a7076e0e5c20443258c66179423185eb0b3e129c6c781870af90c260e181f106110c7e1d382930af907c60e181f080ff070c0f8807e8617014c28c85a51b1e36ec6b7407f8662070c0588465079a0cd41588351067208a40e8830b0e5232e4133846901360c7c03f8081051a145470c847680ff1bc403f82d705e24772191c5f91ac90c7e2f28d6486170d441e680b1067208a40e881c305620cc405086f108ca0cd403e807b0f361cc4133831f04760c8c780856b0b4a09944e68e930a5614e4253830a8647014c23b431f86a21e6c13380b106720b9419884d70a9a1cfc8ee83b3076a1c6c48282bb0a5e1eb44b48fab11e619ac334805b0d5a165473b40a9873a02a20e1c6f1016211941e682dd0e3e1cbc390870d02d211a40e1833108ca0f3416e80a301620c7c8a886290d62120218fc33504ce0ce411481cb05e200a48ee430b816a055c1db42f1874e0eb4202902f076d070e26b86f1066a0fb43f6875906760604620878b05c6099c1d383c304ca140c1db87ad12de41b44b5825b04a609640e1814b02921c8c02d842b0c4106463f682dd1dea36541ef40b18162064424042bb829a09c625385390af9098e250857c8463200c4db839d0732217476e852307c6414c70d83268283050468286568057337c01540b1856e07c415b91510462119402983cd066a0b74150824b03da02c4138872f0396098c15e808284c70adc8a8823108ca02c419a83cd04e21c7c378847512d2231439781cb1522098c0c283971b1e356453e859f01d20d9424e8a1b0aa909c64e581290542014c16e824b03da098c5438ef50f0e1fe428185211522020415e81cb080a06141cb8d8f14fa167c50d8e64816302c41f3412985420b740944263950e160c15b425f85ba028c3144231856e07c48a88465079a16c49058d9313b20a82101c157002907c63558e8e83b3014c21e81390c9906261a180fe82df0d14595416385be0ac413384631ac9056e548811d154d04fe1ab837c8223114c3f1404d809a112a06dc2e904e1033e2db8214818f056c81240c38d4e4092059c37b076d01d62fc919e80bf01fc03d859c809b0cac009c0b30026200c02f86f1022201d43e082670186196432b85230a3a15ac54b840b08120b6c16a8335069602040238229009a10c41db810d142e054c0db40c382221bc4009880300ea1f041eb80b300be074402683b701860f241e283ef0b1d030e16f866703a208a40e781b910061f041338e85071621640618653018e0d7c6058265027e08ec2968162818f05bc06740c383a208a40e781b91006149429182650102302c16d803b06bd01d6088801300be1bc403a8b4505b6200c3c68d950c9e031a03ac1110026017c378807504ca036c061414d8a3614ac04040db8a3a193c54b91a90735030e401878d05ba0e6a03ac0b30026200c02f82df0de214941a9920b0f1a0b5409f823b06f201d4260876880eb482c11487370de236cc292866704ce1bf437f82e309ae16b427e819306de036c21481690a5632a44c886210bf223bc4308bb5110e232c3e7807501863a64419814c827f200c292878d05aa36cc905805506a613042cb8510822302cc009880300be1bc4088813f1dba0f5c0c485250b2e1e341fd865a83130624223816f97de0d246d9807100ae3634040413f822202cc009880300be1bc4260816f027e2fbc1a482dd035736cc02b921f0b1d05be1e283e50b1d04fe02f81110026200c378813f0f061e1428e82d507ea0064023413f8de2004c02f835f0982200c72d813f05aa1e342928286827f0444059805f00261bc40238e25009a0edc11482df0cce0d7c1c288030a3a34b432c813f07ee0fec19690a91f3e13e405a852f02c703741a08328822302cc00986f1022214740b186f1002604440c480db8a3a200c6ca878305ba0b6c27e835f0102133c06d411185be199c11d852d0221058e401931f0cb1044611d83850166004c3788111076e40bc1cc83d700e20d7c0b18229009a03741a084cf1d8a23dc415830b0d1d058e40181d118760a1a088c23b070a017c54b80b30026200c378836105ce48f4477889902220f5c426822903a20d2c2d58edb05b6011c1d18103108206da088c385100626dc29185d70cb2194c0e880cf045208c41af40c7952e102a059c05f0de2004c40180bb0166011c16a878d0a4a1924132907d073502ee28e80ba8167200c30b8e5b1dea0d4c223404d8026200c02f86f1077a013405981dd20ae) (ReplayFast.packedGroup 6 0x3a4c0f440cd88ce0b94171859f01b20d440e88d8f019a05260c3814881b3199c67385f70bea25a48ee8fab107e248c1d980d918250336066807e816f027c1e5819b0532096404f8045019202c423283cd139619c413382b10f86014c23382e3066a1cfc63083b7058a1f241d382c706a20abc23185eb0b3e0b5c0e5864d010202dc25090ca85af10241cb8148858f272c02981d10b4a238c11f80811bfa0c2c03f823a858b0b944bb897512462fa43fa8d7924961ec430d866305fe235446882bb08361e3c339821b0d41066e365809f0532099c15887c304b2119c05882e505c6066c2a683cb0ce21cfc3e3897712ea248c5f48e850fea35e4925861b0cc6222446a88d108460bfc17e82bb0f1e14c4339821b10961a84130808f08ad0aee4798875193e15220cdc2590192066c2d2846500a60cd41e681d11e02027c14c826705621f0c02280b105761c0410a8a070e7e31843e383b712ea05dc11f42bb813e0a6413382b10e7e33420cdc09f06a208ec14c82670562032408a80b1047214b4405854526260bfc66587b1179a066a155ce39052d05262cf80531f2a052214cc09f05621e6c282429784d2446c1ab857723750a3629d8ea3101d096604f839e849f0b5c1ca8269255508fe0e881f106ae08fc1ca928c847f07440a6823f094240bc05a8080847f454c023853f0af907c625385a30575077681780988387070c31e8819122a244c3a1874117d22ed43fa87ad1aea0d320e1c2c71af1066e67d8d750f8e1d0440b416982d21b9a0c5c817169905ee373823f02d31284040415382523bd2070c1d1005716946c78c9500560c2c03f40b98f8e32ac31b4045819211941e68335008a0f9c05c82dd01c2054c35e84808047008c11d4153866a0f3423280c9008a02e416e80e10287099435383e681530b7442e87f90151038602980a7052e092a064c0b122a212ca05fc5350ada390c2a280e91ded02e6022809f079502d60ab8d6d031603842548014813f0cec058404581620cec02240838e5e072c1cb808280ff167c02981490296050c023802b030a0aca022c045016211941e6833505ca0ce4114807f0662027c16e871f0e5e1c84386826703960bc4234822905c61bc405a8357076e3a141c58d9120da25bc4ba8c1d12d2066c12d82590f92301439186d7106a21d205ac1cb05ba1bc420283850f5e258c5da80290f91027e03f833101620ce411482e5008a1bc423283cd066a0ac43cd8267013e0d4415780b5038a072c0238cb905a211a404d8da1017e258c5da8d75194602e42f281810526131c2be40bf84ce1ebc1d4838506ae101a05ac79b00fe027c1578267008a1bc41e68335016a25d45f48e850f5e0edc1c280be816b1e6c03f809f055e0d4413382b1066202c417280450de211941e683351aea02d4168804701720a4c20480c9075a0edc1cb902f1972131c234809b194636842f2831e81930d447a087cb05be17942f58cb902a615ea05cc6f1074e0d5c7a087cb0f9230141db82df0bd61d0c363872307163644836896f1972219c44589691a8605a444e8ea8816b0d44207840d1c420a641d383570f960e8c2f285eb02f615ea04fc79b04ce01fc158833101620ce411480450de211941e6833503a2027c02382d1017225d405a82ab080902d619a83cd0de21e6c03f826701620ce411481d1008a027c023846505a202e44ba82b10662070c03f879b06621bc413383850f5e25b44b189691c420cd41e680b1067208a40e88045013e011c23282d1017225d414e82b105ca0e5c8178cb9099a131c2348f4119460c441da85e50caa15ac2cd8443047613a443a8e45064619bc05a805b028a035c06440b997d23a143d783b7070a0efc202409f81620f343cd826700fe0ac419886f1013e0e143d78963176a02e438b902f038738b41db40b980fe1e6c19886f104ce027c1c287af12c62ed414c8e2101620ce411483cd03a20ac417284690e623d0465184cd0622179470c865504ca15ac2cd8443017208ea04fc3cd08ca02c40228339045201fc19882b10f36099c0e181d10de20cd4946809f19720204234828d099a2f3c6e38ca3076e17940ee86550bf6166c11d409f879a0cd4058833904520744232804500fe0cc4158879b04ce070c04f86f11ea225d40f8859b007a052c824822a83e308ec39f8b3b135e07a60ee83b683870d5c74983b6829704140a4c59f1b3901fe3cd83cd008a0f4c232833500fe0b7439087ed030101fe1e6804507a602c419c82290de2119419a82b100fe0d4445a81490296253c16886ad04ca291434581628297052c37882b1066a0f34232804501620ce411483d300fe0d440a482670f5a25ac49f88b503860b1416b82d10806011c08281b703d213440b182650a1a354c3b941e98ec235641cf41c38de20ac419a83cd08ca0114058833904520f4c03f83510292070c0f480470e561cc435689cb04c907a60e28903020a0a6495081b683871bc41588335079a119402280b1067208a41e9807f06a2052445a84d108ee058e0298efa82971bc41588335079a119402280b1067208a41e9807f06a205243ec82670de21eb44b6891907a617944a7862505a2101c20681810372420c31e83db0a1a28f452082648293099c1f687ad12da24644b488c511e602c41728671047614d41408faa80ff07443f7840d0526))) (q (ReplayFast.packedGroup 6 0x1ee13081511abe026c2ad8d831d4a01ec5d981408137026c2bd815d008d06b65bf8a4880f706441cc807b02ae080c0d684a70441054613081910f6e1c748ab81510406129c0234261832215e42af871d010209a4155425f94b6164457942418b0e2b22046c241011905460c8839907821f041be81510e39096699086da848f17b4084863a8463213c39180fb017904be693812f120d08ae48386a5019508866c1860a842f467c2088030842717ac297895312a2256c0498bb912022ed448c801f0a8616d41568c450826243a0d6c1ad0af615e404041f784a23ff20f4c6b314c5078e5da8d4c838b353457841b7907e0c520d6c55f04c5039e07389a48337160c55841979eda0b320c8ce570655063e39b8353256d061680d83cf059905a678c850e8293147c2208148829714dc2b040f1847614b41bc80f0813b14b43e48643163a02720a4c4a109a9050e534847b1501050638e816881e303c4114401589420054022c04502ba39ea098c3d1036d04664d787c70bd62b4a072c6370193179c2f58ade818f2ea47bb8ad28187068408c40b385c61c6c10b88d90d421ad422b40b18a5e1b2c02682e310e221d4498890b0b1a1b6a053c2b705e60eda04fc7ab018e009c1af879b0d52085204dc4a70af9009601280a3093209d2025c229056e0324025407d89421bb2022c157026a316c07140378166029c11c809f0166029c2318351006e0fb41988465079a026c16e8045019202c419a807d00a604a4150862902a61e1c11087f90a06148413380c3140200a2061c7c718c225e41db8919205e18fc0dc82b280fb00dc1f68331013e01f439b826501ca02cc05384630476030c058407d813e099407280b3014e118c01b83ed066208ec058807d0052030e2288d3f118a248c061855880fb029c01b83ed013e0f3404d8331008a0324058807d08c9039604f80b3014e118c01b83ed0662026c05882e5008a032423283cd01ca1e3c09482a124ae37dc37482de81cb0394053803707da027c132878f0166118c1a8833104761cdc3e38977118a4002072c09b079a011423280a705ba1e1c26c86e70cce11a2053c03707da02cc04f823b013602c41728045019211941e6833503a236cc148833f04ca0e141188267014e053414a828b0ade14b40728ca925d623cc4b487b3009a1bb4261865f0d1e0852072c4290d1e0eaa053c3cd013611940228fe1013e0f3404d833508ca032414881d1006e0fb419f823104ce029c81783b71d0a25d41f183a706621cdc16087cf008e17940d6857a81870c4c35040a79006146c84181e506ad00de23283cd01360b7404f804501920cd401b82670ff2054c05381d105220cfc4db84d30461029e04f80b3079a026c01b8267004211a433380b105ca084a01bc0b308ca0f3404d82dd0ed602c404f80450192045405f833101860edc0538131006e0a8431482210cce280416f403786a208ec2fc853505c637fc07288c50e5a00dc4ba897917d2240420e8f51123235e48e581270e0e3922098c09b013e01140f183cc81cb25dc11d85f906a237fc6ba8196814f027c06183b7079a011405882e5013602cc3b580a70ce2078c0fb40a7813e02c417280b3047614d443a897712d2030c1e684650192011404d80bf06620b74171833507ce03940298db30c52092c0538351053a07d413c83e11af236bc734813081cb08ec29a82e5120e23ec03a82648187027c059823b079a119406480450162026c05f83310bf211b205fc2dd017d02ce23283cd01360b7402280c9016602fe3f68a03032102ce0598465079a026c04f804501920cd405f80c30286166c19f880303a20b7477a886509c639ec15a803d0456159c22c80e508c1030e04f8335079a11940648045013602cc05f833105ba02c4061807c826b12a437341318cee198c31088910e4609846ba897712ea21d429d821b109501f616e807d0f0d030e010835104ce1cdc73d875518c2071408283b706ae10141c280c3036e05742f5842281871794211407d8042099c16e84d9018601f428b8131076e318439b8b5c82630b741ab8b5d1cf61dec09840c389b2453c3bd86e6817f0cc404f80b3016200a405f83b718c2027c06340bf813e02cc13280c30662027c014809b079a004c23480b304ca01140648115016202fc0f18350817f2f3c6d086671aea39a43e4830f07661c8c38488df10d21eb44b589310db22fa473489151242304c238846f089a19046398069092902ce23283cd01360b7404f8045019202c419a812905423bd43148a450f0e495c11082bd0fda1fe412f85210662099c03f901d0dd200a463080b280ff272c04081cb00fd026e058809f05ca01140648465079a0cd412c80530532099c04d819307da14bc05f80cd02823b947d583b7009a3c3437481350dcd050633382df1e1a1ba4373813524ae091c12482d112bd03360e2814a817f0a6419a83cd08ca032412c809f0136064c020835107da099c15882e3022a08ec2318239016e3c7c17f87b119962fa40dc88fb017d02de4778bb911e6221c48a818e80830fb402981d10b4a1fbc6c7804102823c040c3859d0c2e147c7ee40418b4a07446c781490081026e04f83cb013e02dc04d804d08d20a6413382b10192119412c80b1079a0cd46b289cb00a6033411d8463064607442d288e31b1e3c040409293030a) (q (ReplayFast.packedGroup 6 0x1e844a9895112b6084c18c88bb176a2d0c5fb8e691ae6352404886c70e3622044338853106202bc1a4800d00f21d5473d8a9700310036117846700a20032057c28b055e1b5459d8f7f015d0036173854d045e0c34475827d16fe0494662838701fa003410043279af204b4193431592a625445f48bb51af20c5219cc6b304a90c5611e812d062a186a0dfc951176a17ac5d482ad037d0cc615e8d4d05290cbe3588262864f08f430d4325877a0dea18fcbbb0f090c566ba85990f8e1f242fa833c86273a144538c610d323e2202fce0b09e244da001c00300bd010600180408623000c2ce430f800616a2184c003086509ae001826a8603000c25f411d80060472045c00301150bf6001838085e7000c8f342f180063432169c00308450b4600191088303000c0c042cd80064b4a163c00309190b160018fa2857b000c84c42b58006433a159c00307490abe001912a8557000c65f4073800601ca14cc00313810a560018b088523000c157428b80062a42133c00304cd09f60018a5e84ef000c587427380062bda136c003162d098e0018acc84c3000c56e425d80060e8a12ac00314f107be2f581ee8457179424242278ab6121210ac00305ce0b945538a91044e0472101c45301b506464018e7b0f061e1428e819082b7000c4a98951120e48f4172815a83fb000c55d41ef92b624644a88bb512a62fa43d686f10171076e04c804683ab0e9c6b041a3839e025a0c8c2d5008d04be297812e83070b4c82b417f94aa3dac54e417387d223ac11c417185ee0bd45f68cb682cb200c0e88edb059904ce17382e5076e3dac15b412b85ba3f944018349052e090c1128a3d007a38aa091c00305ce07ba067c39301be2ef2065c10713460b32022c157138e0112061c5370b2e149490286550af6200c0d140bf800605c2058c52d2082199497540a9955a221c5a18bb50a5a39847b186430c421c8c07a8a7e814f1e84165809f8d8a254a04bc39704c501ee1a5803e80071e6c001403985be00a433380b0806b15ac1f4812b1652041c1a580971c49000e01a800316ad00d600180ce804f03e44854021847614d411c854480071e6c5c08191053200840c88b810ff2000c013803504762b7c5698ad515060fb400e82e51c9e3a7435e8a5100f62afa01ac03919e62e0401380350072027c3528aef151230b452b409f83221fe403dc0a902a500e65c08021004e00d401c8535000606440c98463086e048c11c8165015202fa01cc1910ff2000c00e870f16062be4064850112fe054c567403580420fb413681fc804f00840018b8103220b741a4882903221fe413983c91ad205ca010cb81006a06440138cf3004100d603d80391be600840018b1b006a00dc3d089530a5e08aa03dc0391be600840018b1b006a1f0c5c080370f42254c4a88bb500f606441cc82dd0ff209dc42e87bd0406055c495813e80f700dc3e18d19001e241c3b380a725722cea01cc1911702008404f819117021c3c01a802105ba1fe40018b1b007201ec1978cf3183e36542c98183051501ee01b86a5052100e60108003006a00dc03d800f0072029c5a0403980f62e04007803503220084001870f0ff233cc0a9873b12a600e45dc83ad253d029e58d894b0ece17c45e24035804206445c0809f0042029c5c080cb014e2e040618021000600d2065c7c319e60644278834905ba1fe460f858f136e02a461c840f152e35146cb892b0909030e0c8834907320ef461c40a780422e04387819106920b743fc8d951b722a5c20389b70a4233ca04fc02719e500d65a08df30f8600d435292b4806b17e429a86a51bea2a7a010c1911702008410a84370186000c11d852d1702064401082df00261f0c3a2809f08c6029c13b80a90069030e5c08191004210dc10a81910692000c11d852d1702008416f82dd0ff21d14353809f04ca118c60f89b718720e9c1de817f1f8500d615b8037047608a407982e506f2037429689070f2a3ca412c88fb1056030c1d6899311fa0c1413e825c80071e6c0c88b810ff2000c05480cb19e6000c0c88b810ff202a401a80cb82a2054a001cb81056620a45c082b3055604cc15a826110ba1c9c0c882dd0ff2307c4db80cb03aa076c12a800f00061a945448df10f761cea001cdf307d20854001822884ab0d24278840f0ab635142bd400385ce00a41a882e3006e0adc6d8853104aa000a0edc19102ae455c0ed425585ca03745dc8319060e1a042a54003875a229c4ba831d00060952130c19105ba1fe460f89b71dea163c3e08e5b05823f22065cb8102660ad40c882dd0ff2307c4db82ab07d20a546f982ab1702064416e87f90a5e032c1a48261081e30e40dc83a7057a17ac31c8ba8857b2bbc9198a5516f60d1433a40cb9be61a945778a5701963a7214acb8102660ad46f982ab06a208a414a8e9d04c205fa15ac19105ba1fe460f89b70e1e3bd46dc8e7b188638f423c42b380120642155cb8103220a660138cf3013f027c0c8429783920f1c2064295886e0adc1a8822905ca3a72148caef15121a2454f428b83220e64131c357081502362cb808c84c306441a48399077a25cc6608ce11afe3514946827480d310bc31b863b104a01a440b4125868a0492110c297094e168a0a8c10702a203344d1830082a3167c5944141868a296203dc191073201ea04dc55b0135) (ReplayFast.packedGroup 6 0x40bc0bd84a10eae089a04dc09b01b502be734830d02fe14bc2f581990f960ab448981bb043d00561a882e304ce08e42c283e90ada04cc7b5801512ea2fa405780130f59005615b826706be0b8c7348d75002a0b7c00980290aca199c3d683b31f5625a42988533124602ca00acd751cd2086405680af114e2db466683b30e121b1c42980fb00ce14cc060806b070a0e4400a861b0bd6044c93887c6815f1b2c338876b17d224043d88385002a14bc2f58126802b005404dc0af05aa156a047c08f157a00146ea8005011e094419c858301362a52047c0051c2e00146ea80050672001412885830f4202fc77c81f712a62fa43d88385050a160c5dc8bf512b62464338876b1af200344a98bb917d21ec44eb8d79050a160c4a88bb512b6246421780930ce2023c0c181370249023e4a98be90f620e142c18bb9064a262c4c385430a9601fc7b586b3258501fe06e8df8800b00140c9832b06a2099c05f807f011e0d8407e82df002600a433387ad23ba36844b4896b12c624c45da86db0db239a46a682a5091617942fb821f0e4612142be82e511be055c1628e45010212c424a40fd85ba0d4413382e30ce21c3405182b705ca03f400a823b08c6077c27087c702030e9c39b813481fb1dac07e86c512e903f62f587c701721cdc0bb8914802b1c3406d8385205e018400a81f503f1036e02280af1ada144c2ad8a0106ae1d5c16140a38e1a0b741a882e30ce2009411d84630a5a01cc4bb897909c223cc462891905d20bac695801f042d01ce186836100e602e40cc8912811f0b741a88267017e0edc1bb82e707163a14450896912d601ac45388fb122a25d40fa893101ae03746b98e6904520d54522824304223e2415b85bd011e0b7c01486671dfa3e1c722815e811f0d4438680b90bca118c2b4832d11722e2c03c407f85ba0d442b582390b020fa4132835505422914029817303da08b4051810100fd001605f8671000a09b457c89c51336372472a8e5f1552254c4a8895b157a2ee45f4892d136a2d0c48c82f10f620a141c289d7001a2c2c33389910802251446188dd0ce604bc29888e101fa2a4c10d831d199a06741dc808f0e92095c645400d8ed61b2c48e84bb097a18dc2a185e50a5e02ba002c00515620014006858303fa026e3d080bf0ce23be44a98be90f620e141428951176a256c48c842f01262ee45fa892d06c226d44eb8117155a026c55a90e10cce1d1477e813e8137256c48c895317721dac3658213123a011425d84bd1ada18dc2a585e501a603742428a4d0952273a006cab10b061e844a98be922fe07f2002c0bf0ed600341b0809b04721e844a9895912a22ee45f48925176a221c073800504e62b4c4a58d791cc23d8c36280f7150e05fc0f58af10cce08f44a2809d0cc6372c06d417f8e1a01ca07bc7a112a2221c5da864312a62fa46bc8319071a2c742d381d680e70ef4022813507061cdc372822b0f8d001604d82390f4225445da800d06c20b7405f86710ed605fc002833103de060a002c2390f42254c5dc80e712b624644a88887176a2fa4365870d042606dc13082bd00e60a2c00282ad062e03da0dbc7b101720e142f280ae82ff003404d82390f42254c5dc80e712b624644a88bb517d202fc3b583bd02fe0cc477c81170f620a1456b8385072604b48d4806d0d6206e417c417f877a25445da86cb0e1a084c09a80450e6e47bc3e384a10455026e006836105ba02fc0db809b12ee30343d0903b095a0fa40ed817f077e18a204dc00d036e026c57881eb135a09cc05f81c50f9206841d381db0f42254c4ac895b17d224945fb8d79025a08f433c861b10da07041068a8705ca0e344a2883704d719cc10d8c12841b0d847b58e0b02fe2dec90741db86c20b742c591a107d205fc1aa86290252020c051826b0a4201fa04dc1b704e602fc3b5870d041a1e844a88bb516860094543838d0036029c2a68045119e0e9c09a87570ab6026c15480ae826b01148c386e90dce05ec09a826f094e0e5c0ed40258e1a093c1de805f01fa48d471c8025205d08361b082dd0b1646841f4817f0c5204a478441b78a9a0b7405f86710b061e844a9895912a224945da8b43041a0a6473482af052a199c6a68efd1f0e17dc1d3832705160b9478581b7120e1b8c609853111b61ac422b432780be03f491a902f0946117c21f8426855f256c48c8951176a160c365870d0426011405c85e5015e15ec154c485098a40ba106c95b123225445da895317d2160c1b082dd0ed607bc3d686f10f6202e41c285e5015e03f40c1c95317d21eb43d882850b0625445da895b123210bc0498bb917ea24b44da89d7024a199c3a28f87027f251418a8327043e14c446e82a5191504962c18bf5123a2a2c25e8b4d071a152c06e881681fb0ef47b58182815f011400cc485094e04fa006c019001a08e43d0809104721e844a88887176a0b9c6e48261057a38543e3869d1e4d02466ef8117153100661398a9d1d0a254c3d084ad062605cc543400d817e19c400c80af1b920a542c187a112a625444ad8319176a2fdc7348d731a923e1c04886c70e360abc358888110a620c40068262815f377c249899915423954049866712a625644a8820d17722fa44928bb50bea0c9c3d88f8711aa1c244eb86b1055215044834019817e1c3436582dd0ce2003c1738dc90b06)))) (q (q (ReplayFast.packedGroup 6 0x2e841c584890cce033c585402f800a02fc009802f1bbe07f429782e7004e0ad414a894512a625d481d8b3b0d6601ec13e402f800a004c2a680bf01860b9c6408e8507163374450806b12ea25a44b681f5005e031406791750bfe162c2fe80679d0a25d46a4871b10a20e2c17380671a061224335828c819f14943868e7b06a61e1c25b81bd008d03161c582e70b2e1acc189807b035a04ac5bf8a4680f701ec01f835514c5030e54a80ab20761acc5258a6506aa00fa055c95301f62fa43ba40a9800a4a6464083f1013b1ac435983130285023e1368aa915be3a140b0408d86f202341368aa9142e2982046c3790a5e02341738c810532098413e82b5052a17e406e866720820ca443a8fc308aa0e241c3890b01562072046ca4b153247fc2bf40598b2e14944018da70ca6073c01e872f05aa36a2027c80300e240bc04240458dfa1eca009c045065601140c98013000a02fc0478029009e0d7c143835f00b208ec296808f05be199c292809b0452015441188a711f6248403782b7013a120c224808c813b110421e902f23de0c940ab918901c502361de809b06f2155c35080e904220cca037c2e506e901660628286808b004c00280bf008a2af4047804f1c2d0116009836100b2011403781fd133a2ab406a8ab50a5a398477786670e8a11cc4a9895912a23c9c5f48925176a221c17482eb1af208f404e861b0222304a037c05903fa01646e980bf000a004c02c804500de40ec35985970a4a14dc5268a67086a364c029816308ba116c4718d1101021214103815d01c6137c023406f800a0164022895312a22fa45da806f061a2ad43d8808d025a3e1c6a6899d053a068441d406f92a22ed48ba895317d235e45a18959124a267453f8ab521c20b9407a812d047a251441b826b0c35011600280bf00260164037804504c23bbc4a98bb9065e001405f81f1056601fc1664045819e0eec3d0895317d235e45dc80e712a20eec38681f123a6011c29f8045018615ec06d814d04f202a2067c0cf180d03de7778fe881b734a4023853f038e040c09840cf83e201fc1bc87a10187254c5dc8aad1d8a293203fc52502cd01be38681f1008a14dc2bd84850a560534254817b04d239ec84381f280b302fc0028013011e013c0598013017e0014047804f067202fc0028013011e013c04d805906f2119c1b0867101b62ee4496807f0d661e844a88bb501ce01bc8c88a6b258629cc30186010f9203dc2a38667043e2e5415286de8137200c90581d1001614e429f814d059e011a047c70d03e20d5c09a8e7b0572146c110814c80b3004c00280bf018a0164059804f80e2013c817852b0e5e051a02cc5370e1a011404d91ef0a3615ea009c005017e004c5548ba1157a064c13686b1159e0e2c06280c311c22c2c333887306521acc44c80dd14f62e5c53082dd03ea2912009c005017e023c13382e3076e0b9c74288fb124225d419580fd04ca044c11d852d0ade114422780cf00b20b7c00980290cce304c12c88730546094c47788c711f21882077c80305ba049a02cc0bf0e1a03f4132880304ce3a144ba80590f921cdc077405990060eb402c82b706be0b741a48127852e009a089c5370a9a0edc133838b05ce18cc08982b717de069411441139d0a25d445382e7075a31844c48d77119d03f6133838b05ce031406182df0026199c1ea8cf6811f023c07e8112824b2fac3d04113865e025e1dd809681fb023c00280fd03fa040654a8e8512a603543d040fd817e03f41688ddf01860a54333923d11de1acc12a8db30e5e14ac00582cc8187200c292870d004e36a40e4853f05b6030a07ec0bf01b63a1400740db900614944a989750f420de4905800b0bca14ac0a687c70e5e1cdc72940c3829a1962047c005011e07f4061853701b62a5474289530201036e0078e8512a61e841f8847b01f9030e0028537018603ec08940c381b6023c002800f01fa165c29b81970186052c2b1851b0a5610947cf848481b7023c002853717d6036c089cffd02030c4c3598a6317de40ec52340db811e02fc002800f01b603f61898a7e81b7149438690430119023e05f8005018a0cbc05f8005018a036c4018537011e27ec07d87a10ad60fc41ec8e1f03a20b9c742838b0cae229c4ba852b029a01ac16d80d3027603a498880590e5e0c7a07dc9531d0a3ff2047c005100602fc16e80fb0de21cbc29581cf0efa15ac04787a081f70b7400288031dea163c16082bf067e0fc402b87a1049209144a9834903ea0c647428d19198a292a062c8030a6e4814062852b0e5d036e05f80050e1a031419780bf000a1c340628537004e003c1b88c80818b200c29b92051b520b6c0a640b38d663a2204bc0b30f41013e16e8071100640bc027872f039e079404b40b392a63a1494c408f9e2247fc06240278e1a064200ac0f500361d2c7078708801b027c3d04005817e0014128808f03260cac1a88267076e0d7c00a800d05be004c01486670f5a47744b4896b12c623cc4918931176a39dc6e88e692596353415285f7043e02cc1728e44801b0d4413383b705c619c4013897712ea25e44798be9136a24643d687b1070a0e440064027876e1c341a882670ce239a405782b705ca35d40568027013608ec0ef81011939009e29785eb0f8e0ab439b86e7091608cc2da8027102d026e022809b072e) (q (ReplayFast.packedGroup 6 0x8a000c005003a02fc3b5800116361e8400a803b87da098414a85350cce056a00acb1b0f420fb400a800b8116029a000c005003a0fb40058001052a0c0433387a10a5e056a000c00b000a0fb43b583e9000100b633384888017001400e83ed00160a5413986670a5e056c72a400b8016002400283ed0ed6066c05340238e5e3614040400b8012002c19c800b000a007408e8ffd0d663724537400b800a007408e8c6f03621e844a98f43065d0026002800900160fb4133801d009a0b7c09186670045002e004802d000a013c01d826105160fb429a87ed042a007414a8945114e1ac4131841700160954037827c8077013c004802d000a00741f6803b00ba14bc37586671fd207a41728df910ee03745e08f1c80bb02cc005c1d10fda14942d2800b241605d471086151d0e1e048d8403b809e00240168005003a0fb420b828900ea017401d407581da0cfa02ecd1900ba14d42e0405d87f2251445388fb0d622afc540869b149d013e004802d000a1fb400e83ed163614bc027826105160a5413982e50bce3b8413e82610bce0a2c14c86670d66343c421825505e60e9c16e835502a604a46b58180809f1dac00283ed001200b458d80a6807729642c58aa100ba284a016c005003a0fb408e852f005a099c09182df009a0edc1c58d230f6500b60028009005a1acc2648254805b1304016400980120012017c45b1b0d00b600e811d07da2c6c3d0801592a60c647428ba7153a2a8454c85e70351004e44e8306800b00541958015032600bc0098005017e00ec11d85f9007e09941f980dd005a08a201fc193047617e4401803f04520de406e8ec500ce23bc3868027119636cc0e48e99028a01da01fc525047614d440181930016482c0e8804f007e0f040d7807705be01340148e5b0cce1e0c710807480ef0f043869187051e1a3c220843d03b900fe905800b0b4a149411d8535032617e440180270b420b7c0268029017613ec333872f1c4211fc0be8429007e25d43e783a700eb0a4c1bf834b049a0adc1728258807f099c5dc8be9026e152417d87b28077001400a8193005e004c05f803f04ca00ec11483f101ba019c01382e10735019e1338f1f11de2e3429782e305be01340148667193221cc36c839107260ba419b403b807e0994016c04f0735005600a803b002607f43b5802c80ab14942d2807f1b26014c1a784fd11c60b6404081cd061500b64ce80d50019005600a803b005e004c002832f005a02ca00ac005017e149400a803b0026165c309852f197629340e381050caa000c02a8053180d0156471921d0275005601d8abd00aa00540594055802a00ec0178013000a0cbc016c76b00aa00b202cc6b1149d01563b58185014e161c55540158076004c00a852f1976293200ac0bf000a004c01d8c070a4a065c6c9845d008e01540fe899d0a5e2ad453f866705ca02b443a879517c225dc4578015132101563869042807700bc0098005017e015402c803b05c2385a01dcadf0a6a200c0138b0b0cce019c14d88ef0d6621cc53d82e500e20b74549902f077a00ea033c04f1c2d016602a802f0026001405f803f21e101560098055005e001419780bf00b202ca000c7a112a6256c5fb80010d8901663b5804f005b14bc1f887a11792254c01686c480ab00140178013017e015404e80bf007e09842fc8339100601c46d9804f05ba40bc39781cf081e102c1a483a7055500fe046803e80ab001405f802f00260154002808d078202fc17081c9100603dc4a98be90f621eb41c286f108160d4c16d8e5b1a960264104843d0d1d015601f802708ce200c02a80f712a625445f48bb50f5a1bc40c789af1fd1015640180711b660b747f2902f0de21cbc39b81d523b900fe401805900ce01dc02a803f00ea40bc1fa92f280ef01642cb85251006121c471845d0622011c16a81a280eb200c90581d1239a00f2033c0590b2e200c03882dd1fca0c440e78235034500be033832b00ce0edc1338e8511f6064c0178013000a01dc132807b00ea08ea03dc1c91006099c74288a705ce064c309807b0b364754082808f0cae148c16e8459062101de0e48803076e099c74288a707160b9c050808d0476392c114800b241601fc00181b3036a0d7c6fd82b706962f44204818704b9019e03b8abd00ce01dc0fe4067812e01dc017818d002632048be858b00ce153406a40679d0a25d41738c450f6201ac4b4896d005a019a04bca9500ef00bc002807704da2aa45d0838b21e20284292808d15be392c53086b30b4a250c53d408d8392200c292803880ef00bc0028013017e025c03b832f00ee072440185250072023404ec70d1b660ce203bcc8100ee0fc404e83ba80ef15ac1c582e70392200c29280390cb60de42f281b300d611b40698077069604f204bc1c910061dac6ef89992532149401c8a990ae2027c77740398c26165c32d402f805e0edc19580bf000a004c133838b05ce00e40c9408f86be27ec6fd8e37056d01ee133822907e2285a01cc02705be013401480390cce16ca017c02f065e00bc878802f012e02a4017c013000a02fc292802f00f6023401381fc811b377c173826d04c217e4163808d052a169433380b080f700bc047802f000a02fc00981011006009c04680ab24161e842f285a106d202ec37887ad03c6258a017c005017e004c017826d1552) (ReplayFast.packedGroup 6 0x400180490655000e00280030002130401b40058002001404a832a800b000c0008037066a1fb40874003800200dc19a8005002a000c114834106be0cac16e8803017e03bc03881ab10061cbc0c081cf152e02942074003802a0cac00a8001000a003c001828701fd000e0008037066a001405f8003002a08ec133852d003a0edc1c5801f05be0134013c667004b48f47d9401fa4163f34013401d800a02fc00a8003007e026a00ac00500020d140c48049001e2984000834503120124007880305ba00dc19a801501de01c40a0801d061e25d43588f87149e0e9c0c08db2803b0ef449d401580020d140c480490112003e40182dd000200dc19f808503a2029454b40058006000401b800504ce064c1a8823b001e08a4846834106be0cac05f80dd19422ebc47783b7176a028c96582de801f001419580bf00060014231823b0326000401b800f04ca37fc00a86b501fd0056228835104ce00540268158802b114408a835104ce14b41f980a3128e11cc17f80df076e0ec41d788171995003e05f8003000a118c1a8819304ce000401b800f04a20edc11c801505be00a40fd82f5074100563b58039015e00ec4ba400f88ce19c408a830d0ed608bc1a388b712361b22002c0031636000404a8345017e00145288a5514c201642f88001068a263413e800f02824b2c4bb8975118a2fa46bc823d025a198c2968df70406154a007c4670be200041a2898d04fa062433882dd006e1dac386852d02e213841568073002a123a002c0010006003c00e90f1095a0cbc00f89750009007e5dc8be90f620bfc78e85c0803b02fc386800f000200dc04a818905ba00d403c400f800200dc0018095017e2c6c007801d04da2be44708b0b02e2199c43a887312d223bc3d882ff0a89007600080370006025405f800f03120a8410884670ce22c6c00e82bd04c209cc19882b5052a0b444bb89790cce37dc479892312321a8417482f705d6007c22980310a8d00760008189006e3db404a82a1044602fc4e58003001e09d4108805308ce0b7458d83350ed600741de8083007a00ec48a8975004a07ac08c403d86f60d74817815d0876038a00ec00300020d1458d876b003a24844ba803d135a2b4c54e8af1129611cc1c586671f0e48f44b18d79047a011440e403d963639a45978d491ae61c6c46c803d0be2005201ecad70cce304c6a6841b1dc900767428a9d22d62a8484e81711bed003e0c482a104460b74522805313962c6c3b5870d001e09b457c8adf11c2007401c803b019223ec48a8e431c2a039407484490a060764241401d95be09b41118363155200747428ee5019223ec3498e14801f1c340c482dd148a014c15089cb0ce22c6c0078299057a098413982d1007a0d84057897709c21e44176403d8532088c16e83631bbe007417384e1135e02e43488ded1229003e58d830d0ed6003c1b08039007623ec4ba80af188a04640638ad30ea20c8410f403b9772039c3624039877a1c3409a8035917239ea007c70d03120a8411182dd148a014c4e58b1b06c6003c1738e85122a25d400e8119004a031c348869715a61f148204025819202e200ec07d13b6020425491fb027100264a98e8501222a72002c6b1157e4b2c5634003800600140c9832b000200dc19a880302ca08a41a0835f05ba0a5c05f80ef00e2002402b83f1243e363406e803d008e0204033851d029a34b2002c001066a000c024803702ca06241a2800500b2002629285971b66008c095868b08fd00160008003009200dc19a81650009000e00080370006064c05f800904520d041af832b003a00e4012803501ba019a01cc00306a202fc004801d04ce08a41bb80f912d100760008335006e08a41a0835f06560b7401d82670072123c04381f50486092c11280570ab6008c2b4810d0216011c251802e801302fc0018193000200dc004832b001704541a88267061a3dac1db80631d7e3a1411783af076225d41a38e690e1222c2004c3350656064c7b5800b076e0024031400b820e3dac10583b68007000c000801d0ed60d145308a5504fa26342f583e90d8a1ac448a89750c760ab4005400380020cd401b80bf003a062404a82dd0076000c02b8237243e156c2b08563021a435a001c001006e02540c4833505ba00ec0118003021a042c01784a309e2011a01dc22313fd000e001855b0ad100e61de8326805b1d143338e451916096c407402388b6117454b9234803b000401b80951ed6041c0018115017e0cd40c488eb001212b419791a10ed64a6474289750d622b3c6a48d09002b3a144ba891503ce002e0ca80688013067c16e81070ab615a47038a9709fa117c27787870e5e053c2104005868a0222001c095006e268c0c440018002002419540018006001400e800100760b1c3d0400180060024002801d07da02fc3b5800106f2002c0924001800a0fb4001876b004600041dd80a6800300140008289000216942928023000600143f58009003a0fb400a89430c2a49ba011c00300020024002801d07da02fc08e917d002a01541dd8c82802b45f45f289531ffa0b9c3d0802d06d1000e00481fd000a00043f5816d0c220024001812507e214940e98039034e4062001c00500021fac0b6800922fa184400e83ed017e41ac68c800325323a144a987a1005a0812001d2051876000c0e6806103ea))) (q (q (ReplayFast.packedGroup 6 0x55c706800c807f1c5c0a4400f84760b8c13382e71d0a0e2c4ba800f1cce1d8c1818969113a0f5418286690cd6035c02d4019800a0004158801902f1007e0c987c705a625d41c2890106b2415a00cc03f000a000415883cb0026099c00f822900820bbc16f84770cce0374117854d03261cfc31982e304ce011400c82b705ca3d440238e05114e248449e897507220ff43e3860509ba139c1648c131126086c3398faa808308a401e804308ee006629780dd045e064c39f863305c6099c2338045056e0b9405680410bfa17fc02386c70e361c8c436883100320704028896912c6216c42a80eb0241011e10e83b30fe1011602f83bd099610f491a40438a6e11f200fc00500020ac4009801f08ed0106133852f015a064c39f82e30f8e0b4c668897712ea0e44381889d10ea198c2728c2b025d00fe002819300020ac439f801304ce0dcc1db8c61056e032c11480dd007500f638c824e806b08ec00081930562142c233835a804703743d8806b12d21e4c4798c7c8027001400082b102f200140c9800105621cfc05f867106a2004c11d84630d5a142c64e4013845e001405f83510326099c01a822907d2037401d83b700260adc0148ed10a5e06644774013800a000415886ad04ce0d4400080dd05ca01ac1c880ad03260ac439f80bf0ce20b8c0118703249633448ee89690bee17d41d988f31246004c3718c7d1cee16ec46d841b107e1a82011c6210cc6008c468897711e60aec2a58531087100ee173838b00d500d60028001056211dc1aa800504ce064c00082b10e7e0a4405f815113960adc63083b7006a12c4381808123ba072c1d382d6806b001413382e300020ac40c98351017e04cc0a882b70e7e31841db89cb08ce02b41aa8115052200d44b18bb50f8e1f2401183a70c420b5c38283910396036403080810c9a0b7c0fa8d8a806b02b439f87f500321eb430d8771004625dc454803511fe20642fa8709043a0ecc18e40358bee04240e140239aea33ec73487228013165c0118560800b000400280088057201c08e401d86aa010200dc3c31c2500663fa924b1af21882002c6ab0009003615c8271008d001600089eb000200140068037068a296c00c80be801b08bc00680011372001431987a112a62ee47428aa3003a296c06e86c5003600ac7628ad8803700044dc87a112a61b141f68b1117d2296c05f8671151a0b9401d86b10f42254c18c8c5112a22ed45a1801b071a0b945f48d7901ba256c5fb8959124a00d4032874f09ce32ec3c785330a621a8410d8a15040100d6363871b10da20c418d882c80570d241de80d100be128c22f8b39084d0076000800d0f42254c7428aa3017e26e400286c5003a2a34172802b160a251484f8001000a007c5ac402b86aa074411f8719197205341cb80b4803f0d54070401d800202fc00280198c4e2d62006c001001a27aa007c60307621f2a006c00103fe001400084af06aa07440158240800b003c00e800109561aac00c83ed000a00d48a880010019006600084ab0002225401a801f0d560004002803522a2160c3d0895317d235e44ad891912a22ed416580bf151a0e3473482e5062a35d45828723007618843d684bb1ee6006201dc3910f5e0a0c4e14019896240bc3d686f10976093c31b80810bca055c00c4035800a00040b7803480730d24660811d0792017c4a7904a806b1aac01a83ed00022bcc006c9b90b06003201ac01d000200140b78001112a1aac05f830d000a00045798a5b04be3adc64081bf154600a408b8ad880530ef402f92350a26128c22f802f0b850016002801d8d5600047f540058002002400084ab003a0d8401483ed000a00dc01a858305961e844a9895b17d224646bc87ad23961ec467385e90e0601b433c88e510ce1e844a98901177214bc02189d70a86260420a8496806b00a41f68005006e160c053401d80520fb43e18005022a000400e8b270a9a34641f680370002160c16587a11eaa254c4a8895b17d224047428b43123235e48e5914319ce29f412385e90e06349c036862111ca1c8c118849710de14f406085b8805300040048001095604540028001112a00dc2c182cb0f42254c4a8895b17d22ed448c8d79006a045c3d6802915061c0c04987f519f6206a01ac00116b200dc2c187a112a62fa46bc895b123225445da82cb022a014c2cf80cd1906024c1c880292496206c47f829d0c82011c2818418805300dc64183910f4225445da895b123210bc049895317d21eb46bc82cb017e19c40008a8d062a0e340c5891c803f00040048001112a007c64b8a9d18c22a1a00fc001006e160c64092fe800b0d5400287c307da0f246708015003a0474660903f117247ec78680470fba12942f286e70de202fc470871723de05140aa8bd30f59007600080090002083c5938671000223840b58e8519ba3b9447d891512d223cc1409030802b0f241aa8e06800b0004255801d002a3dac05f80050002225433881711636000435589b90e262b642708c9d0d2e1a44820401d80020c2200ac001112a0c3408a801509562c6c0b58e8519ba23ec48a897512d210bc6b990ad11e60ebc73b83dd0a1240c200ac15100022d62002c001112a003c00080051ed62c6c3d08015022e40c200ac0010955003e00080098d5609da002c00116b2054411c80090f41000e1a184908003) (ReplayFast.packedGroup 5 0x1c00280010562002c00780370c4e05e2005c00500020f2a003c00506a2000400782b105c6099c00583ed017e19c4008823b08c6335c11c800711de2ee405b8887122a3c8c08d863a800f08ec29a835104ce001c7428ee511f624541404011801e00dc00583c9066a381c002835104ce0fb400780370452000c768835f11e600e44b48376801700141a880010562064c1e5873f0d46002c11d8463006a3272005c00500020ac40c9873f001e00dc005801108ed002e1a8800b0bd614bc1148b5f0f8d0046002835104ce000415881930e7e003c01b833505c600441db837306ee0b9c742838b02a225a44b5891512ea31d411483e911e624c40198e671cd20e9c4198e770e36034446f802f005a12a416f4011801e00dc0028f6b000600a41af400f800a003c1f6800105620044009823b0a6a005401582b70d5e0d7c3568265003a0b9411d822906f23b1407988ef1686221c1538872802b003c1f680050022004c11d85350002099c1db838b002a0bbc01382de802b003c447801080270fb4000800504ce006c5a883b705de0b7c1c586670a5e0092008c0bf0ce2001400783ed00020ac4171826706a214bc00a83610026006411d84630472335c00388ef016e232c770802318421f9c15b40078472118c11d852f04ce0d441718d2b00424c4c73b80071ea2351c47d8915096a047c2098fad05d200c2003c7030e0a01b44698439002210444f480068027099c00080128033001400082b102f2005400783ed000a14bc1338351000202fc33882b1045e00e415b82e5003208a41f4804b1d3a008c63e866b072223bc5dc85bb04022d0c48a80eb10f6091c2f480bd0e1100660028001002a003c15884770786033478687dd1a82253a00ac00f07da0014297826706a2000405f867105620edc1bb8e850716228401d8ee512d2258c47d89150046035c4798bab050208a411d8179000a0b8c3358669102a220440882671d0a24f41a88001056208bc00a81e10b760adc13f827b09d647cc28388aa80270bbc16f81230cce3eaa007c001000a064c15882e304ce1cfc00c823b0a5a003c1db80131bfa0c8c2fc897505be334416989010de21c0c38283930b6a007c30d848b056e237486582e509ae349c24b4013800a00041588477000a000415881930032003c1e5801304ce00f417782df008200fc0bc40418cce08ec2968ba504cd00fe00282df0002099c1778467047614b4158873f0c660b8c15b862704520de4411847311f624f44ba80f10f92087c14f82a50ee60bf46e88393072224bc4798168807b001400082b10326006400783b70796004c0bc800d807a053401f902f0102)) (q (ReplayFast.packedGroup 2 0x260078037000e005c001c00500020ac423b8005002208a4003800f00060d7c004823b00020ac40c9873f001600dc1868013076e00fc00685f9003d004e11d8baf04cd0026002800f0022000c1af80010562064c39f800b08ee003c01b8005000e099c02283b707160b4c2f280088023000400282b108ee) (ReplayFast.packedGroup 1 0x4001832a80031aac0018001156d000e003800f006e0004002826700060fb4403802b05de0b7c1db86670716002411d85350049)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2302511 : (runProg 6 (evenMask 217) (s2302511,get4 s2302511 0) p2302511).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1807 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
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
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h26 h32 h42 h46 h51 h52 h58 h59 h61 h64 h115 h122
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u90 := (R u26 Z1269 26)
  have u106 := (R u42 Z2117 42)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2302511 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3309,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z868,Z3973,Z868,Z868⟩,Z1632,Z2399⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z3495,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1074 6),Z4065,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1847,(R u52 Z2557 52)⟩,⟨⟨Z504,Z3722,Z504,Z504⟩,⟨(R u26 Z1286 26),Z4151,(R u26 Z1286 26),(R u26 Z1286 26)⟩,Z2005,Z2764⟩,⟨⟨(R u70 Z673 70),Z3897,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1479 u89 89) u125 125),(R u42 Z2234 42),Z2901⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3328,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z925,Z3991,Z925,Z925⟩,(R u65 Z1670 65),Z2424⟩,⟨⟨(R u71 Z312 71),Z3569,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1120 7),Z4085,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1886,(R (R u51 Z2620 51) u59 59)⟩,⟨⟨Z548,Z3786,Z548,Z548⟩,(R Z1346 u59 59),Z2049,Z2791⟩,⟨⟨(R u7 Z706 7),Z3915,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1530 u90 90),Z2259,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3384,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z998,Z4012,Z998,Z998⟩,Z1731,(R (R Z2461 u46 46) u64 64)⟩,⟨⟨(R u1 Z379 1),Z3596,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1156 71),Z4104,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1935 70),(R u52 Z2663 52)⟩,⟨⟨Z578,Z3830,Z578,Z578⟩,(R u26 Z1389 26),(R u42 Z2126 42),Z2814⟩,⟨⟨(R Z763 u32 32),Z3935,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1563,Z2317,(R Z3208 u125 125)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3441,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R Z1028 u5 5),Z4031,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R Z1795 u115 115),(R u57 Z2493 57)⟩,⟨⟨Z448,Z3665,Z448,Z448⟩,⟨Z1212,Z4132,Z1212,Z1212⟩,(R u7 Z1971 7),Z2729⟩,⟨⟨(R Z627 u69 69),Z3868,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1428,(R (R Z2217 u105 105) u123 123),(R Z2853 u115 115)⟩,⟨⟨(R u1 Z802 1),(R Z3953 u32 32),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1585,(R Z2380 u106 106),Z3293⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3313,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z892 u90 90),Z3977,(R Z892 u90 90),(R Z892 u90 90)⟩,Z1636,Z2410⟩,⟨⟨(R u7 Z293 7),Z3517,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u70 Z1089 70),Z4070,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1851 u116 116),(R u122 Z2585 122)⟩,⟨⟨Z513,Z3735,Z513,Z513⟩,⟨(R (R u26 Z1294 26) u58 58),Z4160,(R (R u26 Z1294 26) u58 58),(R (R u26 Z1294 26) u58 58)⟩,Z2022,Z2771⟩,⟨⟨(R u70 Z679 70),Z3901,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u26 Z1487 26),(R u42 Z2238 42),Z2909⟩⟩,⟨⟨⟨Z35,Z3337,Z35,Z35⟩,⟨(R Z947 u115 115),Z3997,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1693,Z2430⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3575,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1127 7),Z4089,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1895,(R u52 (R u51 Z2651 51) 52)⟩,⟨⟨Z553,Z3797,Z553,Z553⟩,Z1365,Z2060,Z2796⟩,⟨⟨(R u71 Z721 71),Z3921,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1545,Z2269,(R (R Z3103 u116 116) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3390,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1002 u116 116),Z4017,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1746,Z2470⟩,⟨⟨Z391,Z3613,Z391,Z391⟩,⟨(R Z1184 u32 32),Z4109,(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R u70 Z1944 70),(R u52 Z2673 52)⟩,⟨⟨Z596,Z3839,Z596,Z596⟩,Z1406,(R (R (R u42 Z2142 42) u46 46) u58 58),(R u51 Z2819 51)⟩,⟨⟨Z775,Z3939,Z775,Z775⟩,Z1567,(R (R Z2327 u105 105) u125 125),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3469,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1039,Z4036,Z1039,Z1039⟩,Z1800,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z474,Z3689,Z474,Z474⟩,⟨(R u57 (R u26 Z1225 26) 57),Z4137,(R u57 (R u26 Z1225 26) 57),(R u57 (R u26 Z1225 26) 57)⟩,(R u7 Z1977 7),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z633,Z3876,Z633,Z633⟩,Z1440,(R (R Z2222 u105 105) u123 123),(R Z2858 u115 115)⟩,⟨⟨(R u1 Z811 1),Z3959,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1617,Z2384,Z3297⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3318,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z898,Z3981,Z898,Z898⟩,(R u1 Z1644 1),Z2414⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3524,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1097 70),Z4075,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1866,(R u52 (R u51 Z2595 51) 52)⟩,⟨⟨Z522,Z3757,Z522,Z522⟩,⟨Z1328,Z4164,Z1328,Z1328⟩,Z2034,Z2782⟩,⟨⟨(R u7 Z691 7),Z3905,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u26 Z1499 26),Z2242,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3353,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u52 Z966 52),Z4001,(R u52 Z966 52),(R u52 Z966 52)⟩,(R u42 Z1701 42),Z2434⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3581,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1142 71),(R Z4094 u32 32),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1905,(R u52 (R u51 Z2655 51) 52)⟩,⟨⟨Z562,Z3806,Z562,Z562⟩,(R Z1373 u123 123),(R u57 (R u42 Z2072 42) 57),Z2803⟩,⟨⟨(R u71 Z729 71),Z3925,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1550,Z2276,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z164,Z3425,Z164,Z164⟩,⟨Z1009,Z4022,Z1009,Z1009⟩,(R u51 Z1754 51),Z2479⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3635,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1194,Z4123,Z1194,Z1194⟩,(R u70 Z1950 70),Z2706⟩,⟨⟨Z609,Z3858,Z609,Z609⟩,Z1410,Z2185,(R u51 Z2824 51)⟩,⟨⟨Z784,Z3943,Z784,Z784⟩,Z1572,Z2359,Z3247⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3477,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1048,Z4041,Z1048,Z1048⟩,(R u52 Z1807 52),Z2541⟩,⟨⟨Z481,Z3708,Z481,Z481⟩,⟨(R u57 Z1232 57),Z4142,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u71 Z1993 71),Z2753⟩,⟨⟨(R u6 Z644 6),Z3880,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1454 u61 61),(R u42 Z2226 42),(R u52 Z2871 52)⟩,⟨⟨(R u65 Z830 65),Z3963,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1622,Z2388,Z3301⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3322,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u51 Z907 51),Z3987,(R u51 Z907 51),(R u51 Z907 51)⟩,(R u1 Z1653 1),Z2419⟩,⟨⟨(R u71 Z308 71),Z3563,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1103 70),Z4080,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1879,(R u52 (R u51 Z2601 51) 52)⟩,⟨⟨Z530,Z3762,Z530,Z530⟩,Z1336,Z2042,Z2786⟩,⟨⟨(R u7 Z700 7),Z3911,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1511,Z2255,(R u122 (R u121 Z2974 121) 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3376,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z982,Z4008,Z982,Z982⟩,Z1716,(R Z2457 u46 46)⟩,⟨⟨Z368,Z3589,Z368,Z368⟩,⟨(R u71 Z1150 71),(R Z4099 u32 32),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1918 6),(R u52 Z2659 52)⟩,⟨⟨Z574,Z3817,Z574,Z574⟩,(R u26 Z1378 26),(R u57 Z2080 57),(R u51 Z2807 51)⟩,⟨⟨Z739,Z3931,Z739,Z739⟩,(R Z1558 u32 32),(R (R Z2301 u46 46) u61 61),(R u122 Z3196 122)⟩⟩,⟨⟨⟨Z190,Z3433,Z190,Z190⟩,⟨Z1019,Z4027,Z1019,Z1019⟩,Z1773,Z2485⟩,⟨⟨(R u26 Z433 26),Z3645,(R u26 Z433 26),(R u26 Z433 26)⟩,⟨Z1202,Z4128,Z1202,Z1202⟩,(R u7 Z1962 7),(R Z2721 u61 61)⟩,⟨⟨Z618,Z3862,Z618,Z618⟩,Z1420,(R Z2195 u59 59),Z2840⟩,⟨⟨Z790,Z3949,Z790,Z790⟩,Z1578,Z2371,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3486,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1057,Z4046,Z1057,Z1057⟩,Z1830,Z2548⟩,⟨⟨Z495,Z3716,Z495,Z495⟩,⟨(R u26 Z1274 26),Z4146,(R u26 Z1274 26),(R u26 Z1274 26)⟩,(R u71 Z2000 71),Z2759⟩,⟨⟨(R u70 Z664 70),Z3885,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1468,Z2230,Z2889⟩,⟨⟨(R u26 Z854 26),Z3969,(R u26 Z854 26),(R u26 Z854 26)⟩,Z1626,Z2394,Z3305⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3310,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z872,Z3974,Z872,Z872⟩,Z1633,Z2401⟩,⟨⟨(R u7 Z285 7),Z3500,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1076 6),Z4067,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1848 u116 116),Z2560⟩,⟨⟨Z506,Z3724,Z506,Z506⟩,⟨(R (R u26 Z1291 26) u58 58),Z4152,(R (R u26 Z1291 26) u58 58),(R (R u26 Z1291 26) u58 58)⟩,Z2011,Z2767⟩,⟨⟨(R u70 Z674 70),Z3898,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1480 u89 89) u125 125),(R u42 Z2235 42),(R Z2906 u116 116)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3331,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z926,Z3992,Z926,Z926⟩,(R u65 Z1673 65),Z2425⟩,⟨⟨(R u71 Z313 71),Z3570,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1122 7),Z4086,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1889,(R u52 (R u51 Z2648 51) 52)⟩,⟨⟨Z550,Z3787,Z550,Z550⟩,(R Z1347 u59 59),Z2051,Z2792⟩,⟨⟨(R u71 Z714 71),Z3916,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1532 u90 90),Z2266,(R u122 Z3090 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3385,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z999 u116 116),Z4013,(R Z999 u116 116),(R Z999 u116 116)⟩,(R Z1741 u106 106),Z2462⟩,⟨⟨(R u1 Z382 1),Z3606,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1158,Z4105,Z1158,Z1158⟩,(R u70 Z1938 70),(R u52 Z2664 52)⟩,⟨⟨Z579,Z3833,Z579,Z579⟩,(R u26 Z1390 26),(R (R (R u42 Z2138 42) u46 46) u58 58),Z2815⟩,⟨⟨Z766,Z3936,Z766,Z766⟩,Z1564,(R (R Z2323 u105 105) u125 125),Z3211⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3443,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1032,Z4033,Z1032,Z1032⟩,(R Z1797 u115 115),(R u57 Z2496 57)⟩,⟨⟨(R (R Z471 u90 90) u106 106),Z3666,(R (R Z471 u90 90) u106 106),(R (R Z471 u90 90) u106 106)⟩,⟨Z1214,Z4133,Z1214,Z1214⟩,(R u7 Z1973 7),Z2736⟩,⟨⟨(R Z628 u69 69),Z3873,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1430,(R (R Z2219 u105 105) u123 123),(R Z2854 u115 115)⟩,⟨⟨(R u1 Z804 1),(R Z3954 u32 32),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1586,(R Z2381 u106 106),Z3294⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3314,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z895 u90 90),Z3978,(R Z895 u90 90),(R Z895 u90 90)⟩,Z1637,Z2411⟩,⟨⟨(R u7 Z294 7),Z3519,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u70 Z1091 70),Z4072,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1852,Z2586⟩,⟨⟨Z516,Z3737,Z516,Z516⟩,⟨(R (R u26 Z1295 26) u58 58),Z4161,(R (R u26 Z1295 26) u58 58),(R (R u26 Z1295 26) u58 58)⟩,Z2025,Z2776⟩,⟨⟨Z682,Z3902,Z682,Z682⟩,(R u26 Z1488 26),(R u42 Z2239 42),(R Z2910 u116 116)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3339,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z949 u115 115),Z3998,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1694,Z2431⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3577,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1129 7),(R Z4090 u32 32),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1900 u69 69),(R u52 (R u51 Z2652 51) 52)⟩,⟨⟨Z559,Z3801,Z559,Z559⟩,(R (R Z1370 u89 89) u123 123),Z2061,Z2797⟩,⟨⟨(R u71 Z723 71),Z3922,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1546,(R Z2271 u106 106),Z3158⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3408,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1003 u116 116),Z4018,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1748,Z2472⟩,⟨⟨(R u65 Z396 65),Z3620,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1187 u32 32),Z4110,(R Z1187 u32 32),(R Z1187 u32 32)⟩,(R u70 Z1946 70),Z2700⟩,⟨⟨Z599,Z3840,Z599,Z599⟩,Z1407,(R (R (R u42 Z2143 42) u46 46) u58 58),Z2820⟩,⟨⟨Z777,Z3940,Z777,Z777⟩,Z1569,(R (R Z2328 u105 105) u125 125),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3470,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1041,Z4038,Z1041,Z1041⟩,(R u52 Z1802 52),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z477,Z3690,Z477,Z477⟩,⟨(R u57 (R u26 Z1226 26) 57),Z4138,(R u57 (R u26 Z1226 26) 57),(R u57 (R u26 Z1226 26) 57)⟩,(R u7 Z1978 7),(R Z2750 u125 125)⟩,⟨⟨(R u6 Z635 6),Z3877,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1450 u61 61),Z2223,Z2859⟩,⟨⟨Z814,Z3960,Z814,Z814⟩,Z1619,Z2385,Z3298⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3319,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u51 Z902 51),Z3982,(R u51 Z902 51),(R u51 Z902 51)⟩,(R u1 Z1647 1),Z2415⟩,⟨⟨(R u71 Z301 71),Z3545,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1099 70),Z4076,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1869,(R u52 (R u51 Z2597 51) 52)⟩,⟨⟨Z526,Z3758,Z526,Z526⟩,⟨Z1330,Z4165,Z1330,Z1330⟩,Z2038,Z2783⟩,⟨⟨(R u7 Z694 7),Z3906,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u26 Z1500 26),Z2243,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3372,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z972,Z4002,Z972,Z972⟩,(R u42 Z1704 42),Z2435⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3582,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1144 71),(R Z4095 u32 32),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1909 6),(R u52 (R u51 Z2656 51) 52)⟩,⟨⟨Z563,Z3809,Z563,Z563⟩,(R (R Z1374 u89 89) u123 123),(R u57 (R u42 Z2074 42) 57),Z2804⟩,⟨⟨(R u71 Z730 71),Z3926,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1552,Z2287,(R (R (R Z3183 u46 46) u58 58) u61 61)⟩⟩,⟨⟨⟨Z187,Z3427,Z187,Z187⟩,⟨Z1013,Z4023,Z1013,Z1013⟩,(R u51 Z1760 51),Z2482⟩,⟨⟨Z421,Z3641,Z421,Z421⟩,⟨Z1196,Z4124,Z1196,Z1196⟩,(R u70 Z1951 70),Z2707⟩,⟨⟨Z610,Z3859,Z610,Z610⟩,Z1411,(R Z2191 u59 59),Z2834⟩,⟨⟨Z786,Z3944,Z786,Z786⟩,Z1573,Z2363,Z3257⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3479,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1051 u69 69),Z4043,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u52 Z1811 52),(R u52 Z2544 52)⟩,⟨⟨Z484,Z3710,Z484,Z484⟩,⟨(R u57 Z1234 57),Z4143,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u71 Z1994 71),Z2754⟩,⟨⟨(R u6 Z647 6),Z3881,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1456,(R u42 Z2227 42),(R Z2883 u64 64)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3964,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1623,Z2389,Z3302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3323,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u51 Z913 51),Z3988,(R u51 Z913 51),(R u51 Z913 51)⟩,(R u1 Z1655 1),Z2420⟩,⟨⟨(R u71 Z309 71),Z3564,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1105,Z4081,Z1105,Z1105⟩,Z1880,(R u52 (R u51 Z2604 51) 52)⟩,⟨⟨Z533,Z3763,Z533,Z533⟩,Z1339,Z2043,Z2787⟩,⟨⟨(R u7 Z701 7),Z3912,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1522,Z2256,(R u122 (R u121 Z2977 121) 122)⟩⟩,⟨⟨⟨Z88,Z3378,Z88,Z88⟩,⟨Z985,Z4009,Z985,Z985⟩,Z1720,(R (R Z2458 u46 46) u64 64)⟩,⟨⟨(R u1 Z370 1),Z3591,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1152 71),(R Z4100 u32 32),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1921 6),(R u52 Z2660 52)⟩,⟨⟨Z575,Z3823,Z575,Z575⟩,(R u26 Z1379 26),(R u57 Z2081 57),Z2808⟩,⟨⟨Z746,Z3932,Z746,Z746⟩,(R Z1559 u32 32),Z2304,Z3198⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3434,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1022,Z4028,Z1022,Z1022⟩,Z1774,Z2486⟩,⟨⟨(R u42 Z434 42),Z3651,(R u42 Z434 42),(R u42 Z434 42)⟩,⟨Z1204,Z4129,Z1204,Z1204⟩,(R u7 Z1965 7),(R Z2722 u61 61)⟩,⟨⟨Z619,Z3863,Z619,Z619⟩,Z1421,(R Z2196 u59 59),Z2841⟩,⟨⟨Z792,Z3950,Z792,Z792⟩,Z1579,(R Z2376 u106 106),(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3488,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1063 6),Z4047,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1832,Z2551⟩,⟨⟨Z496,Z3718,Z496,Z496⟩,⟨(R u26 Z1275 26),Z4148,(R u26 Z1275 26),(R u26 Z1275 26)⟩,(R u71 Z2002 71),Z2760⟩,⟨⟨(R u70 Z667 70),Z3886,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1476 u89 89) u125 125),Z2231,Z2893⟩,⟨⟨(R u26 Z856 26),Z3970,(R u26 Z856 26),(R u26 Z856 26)⟩,Z1627,Z2395,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3311,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z875,Z3975,Z875,Z875⟩,Z1634,Z2404⟩,⟨⟨(R u7 Z286 7),Z3510,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1077 6),Z4068,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1849 u116 116),(R Z2566 u58 58)⟩,⟨⟨Z507,Z3727,Z507,Z507⟩,⟨(R (R u26 Z1292 26) u58 58),Z4158,(R (R u26 Z1292 26) u58 58),(R (R u26 Z1292 26) u58 58)⟩,Z2016,Z2768⟩,⟨⟨(R u70 Z676 70),Z3899,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1481,(R u42 Z2236 42),(R Z2907 u116 116)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3333,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z929,Z3995,Z929,Z929⟩,(R u65 Z1679 65),Z2427⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3572,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1124 7),Z4087,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1890,(R u52 (R u51 Z2649 51) 52)⟩,⟨⟨Z551,Z3789,Z551,Z551⟩,(R Z1348 u59 59),Z2054,Z2793⟩,⟨⟨(R u71 Z717 71),Z3919,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1533 u90 90),Z2267,(R u122 Z3091 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3386,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1000 u116 116),Z4014,(R Z1000 u116 116),(R Z1000 u116 116)⟩,(R Z1744 u106 106),Z2465⟩,⟨⟨(R u1 Z383 1),Z3610,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1163,Z4106,Z1163,Z1163⟩,(R u70 Z1940 70),(R u52 Z2665 52)⟩,⟨⟨Z580,Z3835,Z580,Z580⟩,(R u26 Z1391 26),(R (R (R u42 Z2140 42) u46 46) u58 58),(R u51 Z2817 51)⟩,⟨⟨Z771,Z3937,Z771,Z771⟩,Z1565,(R Z2324 u105 105),Z3231⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3445,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1034,Z4034,Z1034,Z1034⟩,(R Z1798 u115 115),(R u57 Z2497 57)⟩,⟨⟨(R (R Z472 u90 90) u106 106),Z3670,(R (R Z472 u90 90) u106 106),(R (R Z472 u90 90) u106 106)⟩,⟨(R u57 (R u26 Z1220 26) 57),Z4135,(R u57 (R u26 Z1220 26) 57),(R u57 (R u26 Z1220 26) 57)⟩,(R u7 Z1974 7),Z2742⟩,⟨⟨(R Z631 u69 69),Z3874,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1431,(R (R Z2220 u105 105) u123 123),(R Z2855 u115 115)⟩,⟨⟨(R u1 Z806 1),Z3955,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1615,Z2382,Z3295⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3316,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z896 u90 90),Z3979,(R Z896 u90 90),(R Z896 u90 90)⟩,Z1638,Z2412⟩,⟨⟨(R u7 Z296 7),Z3521,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1093 70),Z4073,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1858,(R u122 Z2587 122)⟩,⟨⟨Z519,Z3739,Z519,Z519⟩,⟨Z1322,Z4162,Z1322,Z1322⟩,Z2028,Z2780⟩,⟨⟨Z686,Z3903,Z686,Z686⟩,Z1490,Z2240,(R Z2911 u116 116)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3341,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z950 u115 115),Z3999,(R Z950 u115 115),(R Z950 u115 115)⟩,(R u42 Z1695 42),Z2432⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3578,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1130 7),(R Z4092 u32 32),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1901 u69 69),(R u52 (R u51 Z2653 51) 52)⟩,⟨⟨Z560,Z3803,Z560,Z560⟩,(R (R Z1371 u89 89) u123 123),(R u57 (R u42 Z2067 42) 57),Z2800⟩,⟨⟨(R u71 Z726 71),Z3923,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1547,(R Z2273 u106 106),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z161,Z3422,Z161,Z161⟩,⟨Z1004,(R Z4019 u32 32),Z1004,Z1004⟩,(R u51 Z1749 51),Z2473⟩,⟨⟨(R u65 Z399 65),Z3632,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1189 u32 32),Z4111,(R Z1189 u32 32),(R Z1189 u32 32)⟩,(R u70 Z1947 70),Z2703⟩,⟨⟨(R Z601 u5 5),Z3841,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1408,Z2170,Z2821⟩,⟨⟨Z778,Z3941,Z778,Z778⟩,Z1570,Z2357,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3472,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1043,Z4039,Z1043,Z1043⟩,Z1803,(R u57 Z2505 57)⟩,⟨⟨Z478,Z3696,Z478,Z478⟩,⟨(R u57 Z1229 57),Z4139,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u71 Z1988 71),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u6 Z638 6),Z3878,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1451 u61 61),(R u42 Z2224 42),(R u52 Z2860 52)⟩,⟨⟨(R u65 Z821 65),Z3961,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1620,Z2386,Z3299⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3320,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z903,Z3985,Z903,Z903⟩,(R u1 Z1649 1),Z2416⟩,⟨⟨(R u71 Z302 71),Z3547,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1100 70),(R Z4077 u32 32),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1874 u5 5),(R u52 (R u51 Z2598 51) 52)⟩,⟨⟨Z527,Z3759,Z527,Z527⟩,⟨Z1333,Z4166,Z1333,Z1333⟩,Z2039,Z2784⟩,⟨⟨(R u7 Z695 7),Z3909,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1509,Z2248,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3373,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z978,Z4005,Z978,Z978⟩,(R u42 Z1707 42),Z2440⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3583,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1146 71),(R Z4097 u32 32),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1912 6),(R u52 (R u51 Z2657 51) 52)⟩,⟨⟨Z567,Z3811,Z567,Z567⟩,Z1375,(R u57 Z2076 57),Z2805⟩,⟨⟨(R u71 Z732 71),Z3929,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1553,(R (R Z2297 u46 46) u61 61),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩⟩,⟨⟨⟨Z188,Z3428,Z188,Z188⟩,⟨Z1015,Z4024,Z1015,Z1015⟩,(R u51 Z1763 51),Z2483⟩,⟨⟨(R u42 Z425 42),Z3642,(R u42 Z425 42),(R u42 Z425 42)⟩,⟨Z1198,Z4125,Z1198,Z1198⟩,Z1952,Z2712⟩,⟨⟨Z613,Z3860,Z613,Z613⟩,Z1418,(R Z2193 u59 59),Z2835⟩,⟨⟨Z787,Z3945,Z787,Z787⟩,Z1575,Z2365,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3481,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1053 u69 69),Z4044,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1826,(R u52 Z2545 52)⟩,⟨⟨Z490,Z3713,Z490,Z490⟩,⟨(R u26 Z1270 26),Z4144,(R u26 Z1270 26),(R u26 Z1270 26)⟩,(R u71 Z1997 71),Z2755⟩,⟨⟨(R u6 Z650 6),Z3882,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1457,Z2228,Z2887⟩,⟨⟨Z845,Z3965,Z845,Z845⟩,Z1624,Z2390,Z3303⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3325,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u51 Z916 51),(R Z3989 u32 32),(R u51 Z916 51),(R u51 Z916 51)⟩,(R u1 Z1656 1),Z2421⟩,⟨⟨(R u71 Z310 71),Z3566,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1110,Z4082,Z1110,Z1110⟩,Z1881,(R u51 Z2606 51)⟩,⟨⟨Z534,Z3775,Z534,Z534⟩,(R Z1344 u59 59),Z2045,Z2788⟩,⟨⟨(R u7 Z703 7),(R Z3913 u32 32),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1523,Z2257,(R u122 (R (R Z2998 u90 90) u106 106) 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3380,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z988,Z4010,Z988,Z988⟩,Z1722,(R (R Z2459 u46 46) u64 64)⟩,⟨⟨(R u1 Z373 1),Z3593,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1153 71),(R Z4101 u32 32),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1924 6),(R u52 Z2661 52)⟩,⟨⟨Z576,Z3827,Z576,Z576⟩,Z1383,(R u57 Z2083 57),Z2810⟩,⟨⟨Z752,Z3933,Z752,Z752⟩,Z1561,Z2306,(R u122 Z3201 122)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3437,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z1025 u5 5),Z4029,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1777,Z2487⟩,⟨⟨(R u42 (R u26 Z437 26) 42),Z3661,(R u42 (R u26 Z437 26) 42),(R u42 (R u26 Z437 26) 42)⟩,⟨Z1207,Z4130,Z1207,Z1207⟩,(R u7 Z1967 7),(R Z2725 u61 61)⟩,⟨⟨Z622,Z3864,Z622,Z622⟩,(R Z1422 u90 90),Z2203,Z2846⟩,⟨⟨(R u1 Z795 1),Z3951,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1581,(R Z2377 u106 106),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3489,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1065 6),Z4063,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1836,(R u52 Z2553 52)⟩,⟨⟨Z500,Z3719,Z500,Z500⟩,⟨(R u26 Z1280 26),Z4149,(R u26 Z1280 26),(R u26 Z1280 26)⟩,(R u71 Z2003 71),Z2761⟩,⟨⟨(R u70 Z668 70),Z3895,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1477 u89 89) u125 125),Z2232,Z2899⟩,⟨⟨(R u26 Z860 26),Z3971,(R u26 Z860 26),(R u26 Z860 26)⟩,Z1629,Z2396,Z3307⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3312,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z884,Z3976,Z884,Z884⟩,Z1635,Z2409⟩,⟨⟨(R u7 Z287 7),Z3512,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1086 70),Z4069,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1850 u116 116),(R u122 Z2584 122)⟩,⟨⟨Z510,Z3733,Z510,Z510⟩,⟨(R (R u26 Z1293 26) u58 58),Z4159,(R (R u26 Z1293 26) u58 58),(R (R u26 Z1293 26) u58 58)⟩,Z2019,Z2770⟩,⟨⟨(R u70 Z677 70),Z3900,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u26 Z1486 26),(R u42 Z2237 42),(R Z2908 u116 116)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3335,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z935,Z3996,Z935,Z935⟩,(R (R Z1687 u105 105) u113 113),Z2429⟩,⟨⟨Z315,Z3574,Z315,Z315⟩,⟨(R u7 Z1126 7),Z4088,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1892,(R u52 (R u51 Z2650 51) 52)⟩,⟨⟨Z552,Z3795,Z552,Z552⟩,Z1354,Z2059,Z2794⟩,⟨⟨(R u71 Z720 71),Z3920,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1534,Z2268,(R u122 Z3094 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3388,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1001 u116 116),Z4015,(R Z1001 u116 116),(R Z1001 u116 116)⟩,(R Z1745 u106 106),Z2468⟩,⟨⟨(R u1 Z385 1),Z3611,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1176,Z4108,Z1176,Z1176⟩,(R u70 Z1941 70),(R u52 Z2667 52)⟩,⟨⟨Z590,Z3837,Z590,Z590⟩,(R Z1400 u32 32),(R (R u42 Z2141 42) u58 58),(R u51 Z2818 51)⟩,⟨⟨Z772,Z3938,Z772,Z772⟩,Z1566,(R (R Z2325 u105 105) u125 125),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3446,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1035,(R Z4035 u32 32),Z1035,Z1035⟩,Z1799,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R (R Z473 u90 90) u106 106),Z3675,(R (R Z473 u90 90) u106 106),(R (R Z473 u90 90) u106 106)⟩,⟨(R u57 (R u26 Z1223 26) 57),Z4136,(R u57 (R u26 Z1223 26) 57),(R u57 (R u26 Z1223 26) 57)⟩,(R u7 Z1976 7),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R Z632 u69 69),Z3875,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1434,(R Z2221 u123 123),(R Z2857 u115 115)⟩,⟨⟨(R u1 Z808 1),Z3956,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1616,Z2383,Z3296⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3317,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z897 u90 90),Z3980,(R Z897 u90 90),(R Z897 u90 90)⟩,Z1639,Z2413⟩,⟨⟨(R u7 Z297 7),Z3522,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1095 70),Z4074,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1860,(R (R Z2590 u113 113) u116 116)⟩,⟨⟨Z521,Z3756,Z521,Z521⟩,⟨Z1327,Z4163,Z1327,Z1327⟩,Z2033,Z2781⟩,⟨⟨(R u7 Z688 7),Z3904,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1491,Z2241,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3351,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z951,Z4000,Z951,Z951⟩,(R u42 Z1698 42),Z2433⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3579,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1139 71),(R Z4093 u32 32),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1902 u69 69),(R u52 (R u51 Z2654 51) 52)⟩,⟨⟨Z561,Z3805,Z561,Z561⟩,(R (R Z1372 u89 89) u123 123),(R u57 (R u42 Z2070 42) 57),Z2801⟩,⟨⟨(R u71 Z727 71),Z3924,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1549,(R Z2275 u106 106),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z163,Z3424,Z163,Z163⟩,⟨Z1006,Z4020,Z1006,Z1006⟩,Z1751,Z2476⟩,⟨⟨(R u65 Z405 65),Z3633,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1191,Z4112,Z1191,Z1191⟩,(R u70 Z1949 70),Z2704⟩,⟨⟨(R Z602 u5 5),Z3854,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1409,Z2181,(R u51 Z2823 51)⟩,⟨⟨Z781,Z3942,Z781,Z781⟩,Z1571,Z2358,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3473,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1045,Z4040,Z1045,Z1045⟩,(R u52 Z1805 52),(R u57 Z2506 57)⟩,⟨⟨Z480,Z3707,Z480,Z480⟩,⟨(R u57 Z1231 57),Z4140,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u71 Z1991 71),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u6 Z641 6),Z3879,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1453 u61 61),(R u42 Z2225 42),(R u52 Z2865 52)⟩,⟨⟨(R u65 Z824 65),Z3962,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1621,Z2387,Z3300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3321,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u51 Z905 51),Z3986,(R u51 Z905 51),(R u51 Z905 51)⟩,(R u1 Z1650 1),Z2418⟩,⟨⟨(R u71 Z303 71),Z3550,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1102 70),Z4078,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1875 u5 5),(R u52 (R u51 Z2600 51) 52)⟩,⟨⟨Z528,Z3760,Z528,Z528⟩,⟨Z1334,Z4167,Z1334,Z1334⟩,Z2040,Z2785⟩,⟨⟨(R u7 Z697 7),Z3910,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1510,Z2254,(R u122 (R u121 Z2973 121) 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3375,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z979,Z4007,Z979,Z979⟩,(R u42 Z1710 42),(R (R Z2456 u46 46) u64 64)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3585,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1148 71),(R Z4098 u32 32),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1915 6),(R u52 Z2658 52)⟩,⟨⟨Z570,Z3816,Z570,Z570⟩,(R u26 Z1377 26),(R u57 Z2078 57),Z2806⟩,⟨⟨Z735,Z3930,Z735,Z735⟩,(R Z1555 u32 32),(R (R Z2299 u46 46) u61 61),(R u122 Z3195 122)⟩⟩,⟨⟨⟨Z189,Z3432,Z189,Z189⟩,⟨Z1017,Z4025,Z1017,Z1017⟩,Z1768,Z2484⟩,⟨⟨(R u42 (R u26 Z431 26) 42),Z3644,(R u42 (R u26 Z431 26) 42),(R u42 (R u26 Z431 26) 42)⟩,⟨Z1200,Z4127,Z1200,Z1200⟩,Z1958,Z2713⟩,⟨⟨Z616,Z3861,Z616,Z616⟩,Z1419,(R Z2194 u59 59),Z2836⟩,⟨⟨Z789,Z3946,Z789,Z789⟩,Z1576,Z2369,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3483,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1054 u69 69),Z4045,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1827,Z2547⟩,⟨⟨Z493,Z3715,Z493,Z493⟩,⟨(R u26 Z1272 26),Z4145,(R u26 Z1272 26),(R u26 Z1272 26)⟩,(R u71 Z1999 71),Z2758⟩,⟨⟨(R u70 Z661 70),Z3883,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1462,Z2229,Z2888⟩,⟨⟨(R u26 Z847 26),Z3966,(R u26 Z847 26),(R u26 Z847 26)⟩,Z1625,Z2392,Z3304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3327,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z919,(R Z3990 u32 32),Z919,Z919⟩,(R u1 Z1659 1),Z2422⟩,⟨⟨(R u71 Z311 71),Z3568,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1118 7),Z4083,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1883,(R u51 Z2610 51)⟩,⟨⟨Z537,Z3778,Z537,Z537⟩,(R Z1345 u59 59),Z2048,Z2790⟩,⟨⟨(R u7 Z704 7),(R Z3914 u32 32),(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1529 u90 90),Z2258,Z3052⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3382,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z994,Z4011,Z994,Z994⟩,Z1725,(R Z2460 u64 64)⟩,⟨⟨(R u1 Z376 1),Z3595,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u71 Z1155 71),Z4103,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1926 u46 46),(R u52 Z2662 52)⟩,⟨⟨Z577,Z3829,Z577,Z577⟩,Z1385,(R u42 Z2121 42),(R u51 Z2811 51)⟩,⟨⟨(R Z760 u32 32),Z3934,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1562,Z2311,(R u122 Z3202 122)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3439,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z1027 u5 5),Z4030,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1783,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R u42 (R u26 Z440 26) 42),Z3663,(R u42 (R u26 Z440 26) 42),(R u42 (R u26 Z440 26) 42)⟩,⟨Z1210,Z4131,Z1210,Z1210⟩,(R u7 Z1968 7),(R Z2726 u61 61)⟩,⟨⟨Z625,Z3866,Z625,Z625⟩,(R Z1425 u90 90),Z2214,Z2847⟩,⟨⟨(R u1 Z798 1),Z3952,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1584,(R Z2378 u106 106),Z3292⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3491,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1069 6),(R Z4064 u32 32),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1846 u116 116),(R u52 Z2554 52)⟩,⟨⟨Z503,Z3721,Z503,Z503⟩,⟨(R u26 Z1281 26),Z4150,(R u26 Z1281 26),(R u26 Z1281 26)⟩,(R u71 Z2004 71),Z2762⟩,⟨⟨(R u70 Z670 70),Z3896,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1478 u125 125),Z2233,Z2900⟩,⟨⟨(R u26 Z863 26),Z3972,(R u26 Z863 26),(R u26 Z863 26)⟩,Z1630,Z2398,Z3308⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2302511 ok2302511)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s2470805 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3227907) (lf 155653) (lf 155653)) (node (lf 125905424130211) (lf 12080783412) (lf 125905424130211) (lf 125905424130211)) (lf 139100906021021) (lf 15101321423)) (node (node (lf 1695903) (lf 3244331) (lf 1695903) (lf 1695903)) (node (lf 8560118009301034123400) (lf 126456051843126) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 13490495683) (lf 128108474179749)) (node (node (lf 1677910025) (lf 3473761) (lf 1677910025) (lf 1677910025)) (lf 7583703085) (lf 5436448837) (lf 16040960227)) (node (node (lf 6375612447) (lf 10200743941) (lf 6375612447) (lf 6375612447)) (lf 828762948696850582) (lf 8120967241) (lf 811091))) (node (node (node (lf 172037) (lf 3178765) (lf 172037) (lf 172037)) (node (lf 30239724216359) (lf 1187952) (lf 30239724216359) (lf 30239724216359)) (lf 8523341871) (lf 53332690051105)) (node (node (lf 5570207763) (lf 3522871) (lf 5570207763) (lf 5570207763)) (node (lf 1417261) (lf 125357748158536) (lf 1417261) (lf 1417261)) (lf 127007083520195) (lf 128108608643271)) (node (node (lf 828750302635278472) (lf 3309933) (lf 828750302635278472) (lf 828750302635278472)) (lf 12282405043) (lf 8707854109071898132676) (lf 62129722662989)) (node (node (lf 14966579351) (lf 15301640197) (lf 14966579351) (lf 14966579351)) (lf 1116994424628641944) (lf 122610379350219) (lf 8389615707))) (node (node (node (lf 40134926082057) (lf 3293461) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005338427555) (lf 10201464856) (lf 127005338427555) (lf 127005338427555)) (lf 140200551833759) (lf 1153045214564941984)) (node (node (lf 86321931657363) (lf 3473729) (lf 86321931657363) (lf 86321931657363)) (node (lf 15906250925) (lf 136354475212896) (lf 15906250925) (lf 15906250925)) (lf 5436416009) (lf 57731273498665)) (node (node (lf 120409073901723) (lf 3252619) (lf 120409073901723) (lf 120409073901723)) (lf 1387141674136010772) (lf 14966972619) (lf 1135037413527748780)) (node (node (lf 2617548835) (lf 10201653272) (lf 2617548835) (lf 2617548835)) (lf 103916399583387) (lf 12839366271999406604316) (lf 140754468831452))) (node (node (node (lf 1679517) (lf 3178789) (lf 1679517) (lf 1679517)) (node (lf 89464347790445215167578120) (lf 100067638165556) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 5570601027) (lf 1859779)) (node (node (lf 10256632912558071889926) (lf 3178833) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 11879702699) (lf 139654620758136) (lf 11879702699) (lf 11879702699)) (lf 1663051) (lf 66527500509225)) (node (node (lf 6241624093) (lf 3473789) (lf 6241624093) (lf 6241624093)) (lf 11437260579116744491030) (lf 1008921229187940496) (lf 140203773452495)) (node (node (lf 15235113123) (lf 15301927012) (lf 15235113123) (lf 15235113123)) (lf 33539064504349) (lf 16980353229) (lf 140754603065566)))) (node (node (node (node (lf 286739) (lf 3293443) (lf 286739) (lf 286739)) (node (lf 99517413531813) (lf 12483436602) (lf 99517413531813) (lf 99517413531813)) (lf 1135011022429913260) (lf 140202833862815)) (node (node (lf 139273) (lf 3211569) (lf 139273) (lf 139273)) (node (lf 1342104577880981547) (lf 139650191573046) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 15369543875) (lf 1044961022799544484)) (node (node (lf 10330320810210796666888) (lf 3375461) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 97318457409680) (lf 7315497029) (lf 15906463915)) (node (node (lf 4228112407) (lf 12080021509) (lf 4228112407) (lf 4228112407)) (lf 101717107974297) (lf 189124053827608) (lf 1859763))) (node (node (node (lf 1220741) (lf 3293453) (lf 1220741) (lf 1220741)) (node (lf 56628540137507) (lf 16912621692) (lf 56628540137507) (lf 56628540137507)) (lf 69823216705591) (lf 6510321745)) (node (node (lf 10134659219) (lf 3522875) (lf 10134659219) (lf 10134659219)) (node (lf 3288703013) (lf 138551887888456) (lf 3288703013) (lf 3288703013)) (lf 13893165251) (lf 131407143526567)) (node (node (lf 50031738724379) (lf 3309935) (lf 50031738724379) (lf 50031738724379)) (lf 12550856883) (lf 7449747535) (lf 68726792429645)) (node (node (lf 2214846489) (lf 917509) (lf 2214846489) (lf 2214846489)) (lf 33539064487963) (lf 122060556427466) (lf 8255135803))) (node (node (node (lf 7379382255801213173892) (lf 3424537) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8486285992611741450374) (lf 98967321215016) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1144019321196232862) (lf 6913040483)) (node (node (lf 10537312403) (lf 3178821) (lf 10537312403) (lf 10537312403)) (node (lf 8707709976289488486564) (lf 15301738596) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 110514274869385) (lf 66527500755017)) (node (node (lf 981886983952629915) (lf 3449251) (lf 981886983952629915) (lf 981886983952629915)) (lf 99517816152213) (lf 16040845519) (lf 62129856897071)) (node (node (lf 2886000675) (lf 12080701492) (lf 2886000675) (lf 2886000675)) (lf 102816351084699) (lf 139103322218715) (lf 1153060608667254972))) (node (node (node (lf 385041) (lf 3162407) (lf 385041) (lf 385041)) (node (lf 101716168335525) (lf 123157382692916) (lf 101716168335525) (lf 101716168335525)) (lf 13356277955) (lf 59930430971941)) (node (node (lf 100615985504407) (lf 3342675) (lf 100615985504407) (lf 100615985504407)) (lf 11745452199) (lf 113813212455107) (lf 136904835915977)) (node (node (lf 14832345243) (lf 3383707) (lf 14832345243) (lf 14832345243)) (lf 1396149973036613654) (lf 14832672917) (lf 62129856946257)) (node (node (lf 55528088969251) (lf 1106032) (lf 55528088969251) (lf 55528088969251)) (lf 4094074925) (lf 53332690034767) (lf 141304359002361)))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 1335431) (lf 1335431)) (node (lf 6641602578041397330052) (lf 14630920282) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1564735) (lf 140202699612367)) (node (node (lf 1187977) (lf 3391797) (lf 1187977) (lf 1187977)) (node (lf 102815948431523) (lf 125356808634426) (lf 102815948431523) (lf 102815948431523)) (lf 15369609413) (lf 57731273252903)) (node (node (lf 101715631349911) (lf 3539301) (lf 101715631349911) (lf 101715631349911)) (lf 3691421747) (lf 14832738507) (lf 15235375275)) (node (node (lf 10805829787) (lf 12482723845) (lf 10805829787) (lf 10805829787)) (lf 136901614297241) (lf 51133398278171) (lf 141303956185273))) (node (node (node (lf 188423) (lf 3244303) (lf 188423) (lf 188423)) (node (lf 88859811120685952352403462) (lf 98966247473176) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 69823216672799) (lf 12986944728738600452128)) (node (node (lf 12013723795) (lf 3162431) (lf 12013723795) (lf 12013723795)) (node (lf 7315234853) (lf 126458467762266) (lf 7315234853) (lf 7315234853)) (lf 1646665) (lf 1071984270166999206)) (node (node (lf 10404368998033204142098) (lf 3441009) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12550824083) (lf 7449731143) (lf 13429788191944442740780)) (node (node (lf 6509830169) (lf 16912449541) (lf 6509830169) (lf 6509830169)) (lf 94905178124558541550600218) (lf 1810525) (lf 1711436586065690716))) (node (node (node (lf 630801) (lf 3244315) (lf 630801) (lf 630801)) (node (lf 1384489) (lf 119858042454056) (lf 1384489) (lf 1384489)) (lf 175926021685296) (lf 6913024035)) (node (node (lf 12147957909) (lf 3211591) (lf 12147957909) (lf 12147957909)) (node (lf 4228259887) (lf 15435956326) (lf 4228259887) (lf 4228259887)) (lf 114912455598217) (lf 62129454227529)) (node (node (lf 1946378261) (lf 3162491) (lf 1946378261) (lf 1946378261)) (lf 846777897163571364) (lf 62127843418185) (lf 69826438291503)) (node (node (lf 11208532131) (lf 12483354682) (lf 11208532131) (lf 11208532131)) (lf 846779546229620890) (lf 14832853149) (lf 1720444884832075838))) (node (node (node (lf 9961593105864873607174) (lf 3326247) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128104447402121) (lf 136351522422836) (lf 128104447402121) (lf 128104447402121)) (lf 15235342531) (lf 13134568226422339960868)) (node (node (lf 12282159251) (lf 3178845) (lf 12282159251) (lf 12282159251)) (lf 16040452263) (lf 120410416439491) (lf 136904835899561)) (node (node (lf 12684861589) (lf 3506559) (lf 12684861589) (lf 12684861589)) (lf 101717107957911) (lf 14765555860) (lf 13577312605488510992464)) (node (node (lf 55528357437477) (lf 16912539772) (lf 55528357437477) (lf 55528357437477)) (lf 8389107741) (lf 69825498701855) (lf 141304291885304)))) (node (node (node (node (lf 1597603) (lf 3178761) (lf 1597603) (lf 1597603)) (node (lf 8412526040113757855876) (lf 15302008932) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 8523341883) (lf 9371954918371161129118)) (node (node (lf 1204243) (lf 3359031) (lf 1204243) (lf 1204243)) (node (lf 11745452195) (lf 138550948364346) (lf 11745452195) (lf 11745452195)) (lf 56630151028807) (lf 108202919607636519910162470)) (node (node (lf 6789122479188201341064) (lf 3457383) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3959873587) (lf 15906513101) (lf 129757540335786)) (node (node (lf 10671579287) (lf 14630469637) (lf 10671579287) (lf 10671579287)) (lf 136901614182553) (lf 104576584825608357357961242) (lf 16712007864))) (node (node (node (lf 1237127) (lf 3178773) (lf 1237127) (lf 1237127)) (node (lf 100617059377319) (lf 119856968712216) (lf 100617059377319) (lf 100617059377319)) (lf 140200551866551) (lf 141302345474257)) (node (node (lf 29138736029715) (lf 3350935) (lf 29138736029715) (lf 29138736029715)) (node (lf 12684992683) (lf 139652607492186) (lf 12684992683) (lf 12684992683)) (lf 4899528713) (lf 1908841)) (node (node (lf 120407060603027) (lf 3359091) (lf 120407060603027) (lf 120407060603027)) (lf 1387141674136125476) (lf 14027448519) (lf 16980484301)) (node (node (lf 725166411895472272) (lf 1187847) (lf 725166411895472272) (lf 725166411895472272)) (lf 105016045559979) (lf 68725718605901) (lf 1711436585126035516))) (node (node (node (lf 1286289) (lf 3211553) (lf 1286289) (lf 1286289)) (node (lf 57727649128487) (lf 11275206696) (lf 57727649128487) (lf 57727649128487)) (lf 175925887369248) (lf 15369789603)) (node (node (lf 30238247673875) (lf 3424585) (lf 30238247673875) (lf 30238247673875)) (node (lf 7449468971) (lf 16643981424) (lf 7449468971) (lf 7449468971)) (lf 8560226109437932765320) (lf 57731139051561)) (node (node (lf 4093911069) (lf 3375485) (lf 4093911069) (lf 4093911069)) (lf 846777897163456660) (lf 123709085556937) (lf 16040911055)) (node (node (lf 11476983971) (lf 14630838362) (lf 11476983971) (lf 11476983971)) (lf 4094124077) (lf 16980386013) (lf 141304358887647))) (node (node (node (lf 1302663) (lf 3457321) (lf 1302663) (lf 1302663)) (node (lf 6789194545579406164104) (lf 109963377180726) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 55530236715075) (lf 130307497681093)) (node (node (lf 18143619768341) (lf 3342687) (lf 18143619768341) (lf 18143619768341)) (lf 3288719401) (lf 981897982156300482) (lf 1117020816129425576)) (node (node (lf 1302559) (lf 139269) (lf 1302559) (lf 1302559)) (lf 100617327796375) (lf 1818774) (lf 13577312604388730732592)) (node (node (lf 88255274378863047984037892) (lf 10201735192) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 103916399665325) (lf 15101321435) (lf 3162371))))) (node (node (node (node (node (lf 286725) (lf 3252619) (lf 286725) (lf 286725)) (node (lf 99517413499043) (lf 12214255633) (lf 99517413499043) (lf 99517413499043)) (lf 139100905971885) (lf 17114603743)) (node (node (lf 1695919) (lf 3260715) (lf 1695919) (lf 1695919)) (node (lf 8560118009301034107016) (lf 12214730806) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 125907571876035) (lf 130307497435301)) (node (node (lf 2214797333) (lf 3490145) (lf 2214797333) (lf 2214797333)) (lf 7583703081) (lf 6241787981) (lf 16040960203)) (node (node (lf 2080595991) (lf 10201636888) (lf 2080595991) (lf 2080595991)) (lf 855785096552431766) (lf 6510157849) (lf 811059))) (node (node (node (lf 303109) (lf 3195149) (lf 303109) (lf 303109)) (node (lf 56628003282983) (lf 16643981329) (lf 56628003282983) (lf 56628003282983)) (lf 8523341855) (lf 6510338129)) (node (node (lf 1812127763) (lf 3359035) (lf 1812127763) (lf 1812127763)) (node (lf 3020251173) (lf 126457259802696) (lf 3020251173) (lf 3020251173)) (lf 13893181639) (lf 131407277777095)) (node (node (lf 828750302635262088) (lf 3342701) (lf 828750302635262088) (lf 828750302635262088)) (lf 12550840499) (lf 1695823) (lf 62129722662957)) (node (node (lf 14966841503) (lf 15301910628) (lf 14966841503) (lf 14966841503)) (lf 1116994424494424216) (lf 122610379350171) (lf 8389615675))) (node (node (node (lf 79791760533807327459983364) (lf 3162391) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127005875298467) (lf 136349643374616) (lf 127005875298467) (lf 127005875298467)) (lf 860289795624386718) (lf 1153045214564843680)) (node (node (lf 99516071190675) (lf 3506497) (lf 99516071190675) (lf 99516071190675)) (node (lf 12684992677) (lf 138553498501216) (lf 12684992677) (lf 12684992677)) (lf 99135754491495030974873608) (lf 66528037642343)) (node (node (lf 120409073868947) (lf 3375481) (lf 120409073868947) (lf 120409073868947)) (lf 101716973740197) (lf 16040714443) (lf 1957999)) (node (node (lf 2885984291) (lf 11274616839) (lf 2885984291) (lf 2885984291)) (lf 105015911276715) (lf 12839492372788972978204) (lf 140754468831420))) (node (node (node (lf 1679533) (lf 3195173) (lf 1679533) (lf 1679533)) (node (lf 10920940888539839889416) (lf 102266661453876) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 6644342851) (lf 1859747)) (node (node (lf 10256632915856606773254) (lf 3211601) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11879702695) (lf 139654889193596) (lf 11879702695) (lf 11879702695)) (lf 50033081294923) (lf 136904835916005)) (node (node (lf 10805813403) (lf 3506557) (lf 10805813403) (lf 10805813403)) (lf 1396149973036711974) (lf 6107586627) (lf 140203773452463)) (node (node (lf 8338730055520019054755) (lf 15435874311) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 68723570860085) (lf 16980353181) (lf 140754603065534)))) (node (node (node (node (lf 548899) (lf 3326211) (lf 548899) (lf 548899)) (node (lf 125905692598437) (lf 13422362641) (lf 125905692598437) (lf 125905692598437)) (lf 1135011022429913244) (lf 14967070927)) (node (node (lf 270353) (lf 3244337) (lf 270353) (lf 270353)) (node (lf 96218878664867) (lf 109963645616186) (lf 96218878664867) (lf 96218878664867)) (lf 13758963909) (lf 1062975421309026468)) (node (node (lf 88520954929301) (lf 3391845) (lf 88520954929301) (lf 88520954929301)) (lf 97318457376912) (lf 7315628109) (lf 16040878283)) (node (node (lf 6375596055) (lf 12080685108) (lf 6375596055) (lf 6375596055)) (lf 136901614297269) (lf 189124053631000) (lf 1851570))) (node (node (node (lf 1351813) (lf 3326221) (lf 1351813) (lf 1351813)) (node (lf 56628540203047) (lf 17046683665) (lf 56628540203047) (lf 56628540203047)) (lf 69823216705583) (lf 6510321697)) (node (node (lf 10403094675) (lf 3195197) (lf 10403094675) (lf 10403094675)) (node (lf 4094042157) (lf 139651399532616) (lf 4094042157) (lf 4094042157)) (lf 15503777987) (lf 127008828350631)) (node (node (lf 50031738740763) (lf 3342703) (lf 50031738740763) (lf 50031738740763)) (lf 12282388643) (lf 5302214727) (lf 68726792429613)) (node (node (lf 6509830175) (lf 1089648) (lf 6509830175) (lf 6509830175)) (lf 94902964506261946789871642) (lf 122060556427418) (lf 13946306041455445753914))) (node (node (node (lf 7379454313395251101828) (lf 3490073) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8486322021408760414342) (lf 100066832859176) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1144019320927797406) (lf 6778806339)) (node (node (lf 12147925139) (lf 3195205) (lf 12147925139) (lf 12147925139)) (node (lf 1433647) (lf 136354743648356) (lf 1433647) (lf 1433647)) (lf 128107132035271) (lf 66527500754985)) (node (node (lf 981886983818403986) (lf 3473785) (lf 981886983818403986) (lf 981886983818403986)) (lf 103916265447573) (lf 8781650092566125297862) (lf 69826572574799)) (node (node (lf 3422871587) (lf 12214255623) (lf 3422871587) (lf 3422871587)) (lf 855787295844221098) (lf 123709890977949) (lf 2089087))) (node (node (node (lf 647185) (lf 3211559) (lf 647185) (lf 647185)) (node (lf 101716705222823) (lf 125356405981236) (lf 101716705222823) (lf 101716705222823)) (lf 13624713411) (lf 13134568226422340206660)) (node (node (lf 10671562903) (lf 3178841) (lf 10671562903) (lf 10671562903)) (lf 12819226795) (lf 13893214411) (lf 136904835915945)) (node (node (lf 10805813397) (lf 3408255) (lf 10805813397) (lf 10805813397)) (lf 11437260579116744491030) (lf 1802436) (lf 62129856946225)) (node (node (lf 55528357404707) (lf 16643981319) (lf 55528357404707) (lf 55528357404707)) (lf 4094074909) (lf 69825498701915) (lf 141304359002337)))) (node (node (node (node (lf 1597575) (lf 3482023) (lf 1597575) (lf 1597575)) (node (lf 8412490009117514285188) (lf 15033171985) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 4228341815) (lf 140202699612319)) (node (node (lf 1319057) (lf 3424565) (lf 1319057) (lf 1319057)) (node (lf 11611234467) (lf 126456320278586) (lf 11611234467) (lf 11611234467)) (lf 8412634141899923931268) (lf 61029808365607)) (node (node (lf 101715094462601) (lf 3359079) (lf 101715094462601) (lf 101715094462601)) (lf 3959857203) (lf 15906480331) (lf 130857723248842)) (node (node (lf 10805829783) (lf 12483338298) (lf 10805829783) (lf 10805829783)) (lf 101716973658265) (lf 67626206978123) (lf 17181909224))) (node (node (node (lf 319495) (lf 3260687) (lf 319495) (lf 319495)) (node (lf 96218610196643) (lf 100065759117336) (lf 96218610196643) (lf 96218610196643)) (lf 96114251522628260181950494) (lf 141302345490653)) (node (node (lf 12013756563) (lf 3277119) (lf 12013756563) (lf 12013756563)) (node (lf 7315365933) (lf 14630649946) (lf 7315365933) (lf 7315365933)) (lf 44535120453701) (lf 8781695141208057757862)) (node (node (lf 102815008792731) (lf 3457393) (lf 102815008792731) (lf 102815008792731)) (lf 6863008549520194945170) (lf 7449862223) (lf 16980484325)) (node (node (lf 87046200935750735069642768) (lf 16912523388) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 94905178115550791936065562) (lf 53332555817037) (lf 1711436586065690684))) (node (node (node (lf 237573) (lf 3277083) (lf 237573) (lf 237573)) (node (lf 26940786663461) (lf 123156577386536) (lf 26940786663461) (lf 26940786663461)) (lf 175926021685280) (lf 15504023779)) (node (node (lf 12147990677) (lf 3227975) (lf 12147990677) (lf 12147990677)) (node (lf 7449485359) (lf 136354877866086) (lf 7449485359) (lf 7449485359)) (lf 128106595131529) (lf 62129454227497)) (node (node (lf 4093878299) (lf 3187075) (lf 4093878299) (lf 4093878299)) (lf 846777897163571348) (lf 62128917192781) (lf 13503521126143398363182)) (node (node (lf 11476967587) (lf 13422362631) (lf 11476967587) (lf 11476967587)) (lf 855786745484361882) (lf 139103053766861) (lf 1720444884831944766))) (node (node (node (lf 1302673) (lf 3375401) (lf 1302673) (lf 1302673)) (node (lf 101716168319113) (lf 138550545711156) (lf 101716168319113) (lf 101716168319113)) (lf 15235375299) (lf 130307766132963)) (node (node (lf 12282224791) (lf 3195229) (lf 12282224791) (lf 12282224791)) (lf 16040583343) (lf 13893198019) (lf 128108474212521)) (node (node (lf 14832345237) (lf 3539327) (lf 14832345237) (lf 14832345237)) (lf 105015777091751) (lf 14765555860) (lf 13577312605488510992432)) (node (node (lf 55528894308389) (lf 17046683655) (lf 55528894308389) (lf 55528894308389)) (lf 68723570810925) (lf 69825364451407) (lf 141304291885280)))) (node (node (node (node (lf 873787397950718084) (lf 3211529) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1368103) (lf 15435874321) (lf 1368103) (lf 1368103)) (lf 4228309039) (lf 1843297)) (node (node (lf 1543675923) (lf 3408183) (lf 1543675923) (lf 1543675923)) (node (lf 12550791339) (lf 139650460008506) (lf 12550791339) (lf 12550791339)) (lf 56630151012419) (lf 13208337187768711561254)) (node (node (lf 720660063086346376) (lf 3506535) (lf 720660063086346376) (lf 720660063086346376)) (lf 3691405347) (lf 14832738501) (lf 130857051963562)) (node (node (lf 12819095707) (lf 14630821978) (lf 12819095707) (lf 12819095707)) (lf 833265998702641304) (lf 104576584825608357357895706) (lf 140754200363192))) (node (node (node (lf 1368199) (lf 3195157) (lf 1368199) (lf 1368199)) (node (lf 127005338443943) (lf 123155503644696) (lf 127005338443943) (lf 127005338443943)) (lf 140200551866543) (lf 141302345474209)) (node (node (lf 29139004465171) (lf 3375425) (lf 29139004465171) (lf 29139004465171)) (node (lf 15906218155) (lf 125359358771296) (lf 15906218155) (lf 15906218155)) (lf 5436416069) (lf 62129454243941)) (node (node (lf 120409073885339) (lf 3391859) (lf 120409073885339) (lf 120409073885339)) (lf 1387141674136125460) (lf 14966989007) (lf 16980484269)) (node (node (lf 1008894837821505680) (lf 1105937) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 105016045559963) (lf 68725718605853) (lf 141304224653533))) (node (node (node (lf 1417361) (lf 3277089) (lf 1417361) (lf 1417361)) (node (lf 57727649128485) (lf 136350717116456) (lf 57727649128485) (lf 57727649128485)) (lf 1597507) (lf 1892579)) (node (node (lf 30238650343447) (lf 3457353) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228243495) (lf 16912449648) (lf 4228243495) (lf 4228243495)) (lf 1044945627757707400) (lf 66528037642313)) (node (node (lf 6241394717) (lf 3391869) (lf 6241394717) (lf 6241394717)) (lf 1499191) (lf 941365585509941392) (lf 16040911023)) (node (node (lf 12013854883) (lf 15033171975) (lf 12013854883) (lf 12013854883)) (lf 4094124061) (lf 15101304989) (lf 141304358887615))) (node (node (node (lf 1433735) (lf 3522857) (lf 1433735) (lf 1433735)) (node (lf 8560118009301034123428) (lf 119858981978166) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 55530505150531) (lf 125909316706469)) (node (node (lf 13745439023113) (lf 3375457) (lf 13745439023113) (lf 13745439023113)) (lf 7583703087) (lf 1679437) (lf 1049465172316979368)) (node (node (lf 2214846491) (lf 1187845) (lf 2214846491) (lf 2214846491)) (lf 105015642742935) (lf 1622166) (lf 1007715)) (node (node (lf 88255274414894044026257412) (lf 11274616849) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 103916399665309) (lf 123710025195727) (lf 3187075))))) (node (node (node (node (node (lf 548869) (lf 3260675) (lf 548869) (lf 548869)) (node (lf 125905692565667) (lf 12215001142) (lf 125905692565667) (lf 125905692565667)) (lf 139100905971869) (lf 15101321375)) (node (node (lf 927837191354318982) (lf 3309867) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1400875) (lf 136351656640566) (lf 1400875) (lf 1400875)) (lf 13758931139) (lf 1062977070778040516)) (node (node (lf 1677893641) (lf 3514795) (lf 1677893641) (lf 1677893641)) (lf 91882494582086001678942224) (lf 7315529805) (lf 16040960171)) (node (node (lf 4228112411) (lf 11274616837) (lf 4228112411) (lf 4228112411)) (lf 855784546461073558) (lf 8120967193) (lf 679987))) (node (node (node (lf 565253) (lf 3244301) (lf 565253) (lf 565253)) (node (lf 56628540153895) (lf 16644186232) (lf 56628540153895) (lf 56628540153895)) (lf 34638576148527) (lf 6510338081)) (node (node (lf 5570224147) (lf 3391803) (lf 5570224147) (lf 5570224147)) (node (lf 4094009387) (lf 13422690376) (lf 4094009387) (lf 4094009387)) (lf 127007486189767) (lf 131407277777063)) (node (node (lf 1269787) (lf 3211631) (lf 1269787) (lf 1269787)) (lf 12148170915) (lf 5436465223) (lf 68727060930637)) (node (node (lf 1318945) (lf 15435874309) (lf 1318945) (lf 1318945)) (lf 1531963) (lf 121510733373595) (lf 8523833435))) (node (node (node (lf 110512261243017) (lf 3211543) (lf 110512261243017) (lf 110512261243017)) (node (lf 127005875364007) (lf 138548666662936) (lf 127005875364007) (lf 127005875364007)) (lf 1144019321196298414) (lf 1153045214430625952)) (node (node (lf 10268876947) (lf 3522881) (lf 10268876947) (lf 10268876947)) (node (lf 15906218149) (lf 139653010145376) (lf 15906218149) (lf 15906218149)) (lf 114912455614661) (lf 62129454243913)) (node (node (lf 837756402579759250) (lf 3408249) (lf 837756402579759250) (lf 837756402579759250)) (lf 101716973740181) (lf 14966972615) (lf 69826572574823)) (node (node (lf 3422855203) (lf 11275395112) (lf 3422855203) (lf 3422855203)) (lf 105015911276699) (lf 15101305051) (lf 140754468700348))) (node (node (node (lf 918828892453732484) (lf 3227941) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10920940892388331929608) (lf 109963242962996) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 5570617411) (lf 1876069)) (node (node (lf 100615582834835) (lf 3342673) (lf 100615582834835) (lf 100615582834835)) (lf 12819243183) (lf 50032947060803) (lf 128108608659657)) (node (node (lf 10537361557) (lf 3539325) (lf 10537361557) (lf 10537361557)) (lf 1396149973036711958) (lf 6107586579) (lf 1144045712428351662)) (node (node (lf 1351717) (lf 15436144742) (lf 1351717) (lf 1351717)) (lf 68723570860077) (lf 9298167940976811278492) (lf 140754602934462)))) (node (node (node (node (lf 9518817198302440767492) (lf 3350935) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125906229469349) (lf 13422960712) (lf 125906229469349) (lf 125906229469349)) (lf 1135011022429847708) (lf 17114587355)) (node (node (lf 401425) (lf 3309873) (lf 401425) (lf 401425)) (node (lf 102816082665643) (lf 119859250413626) (lf 102816082665643) (lf 102816082665643)) (lf 125907840344261) (lf 1062977070777794724)) (node (node (lf 84122774184073) (lf 3424613) (lf 84122774184073) (lf 84122774184073)) (lf 97318323159184) (lf 14027432139) (lf 16040878251)) (node (node (lf 6375858207) (lf 12214255621) (lf 6375858207) (lf 6375858207)) (lf 101717107875993) (lf 1794139) (lf 2039929))) (node (node (node (lf 1613957) (lf 3162383) (lf 1613957) (lf 1613957)) (node (lf 88858040197222780681601030) (lf 17046839422) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 69823216705567) (lf 53332555735073)) (node (node (lf 12013707411) (lf 3277117) (lf 12013707411) (lf 12013707411)) (node (lf 7315267629) (lf 123159932829786) (lf 7315267629) (lf 7315267629)) (lf 15503843527) (lf 131407143297191)) (node (node (lf 50031738707987) (lf 3375473) (lf 50031738707987) (lf 50031738707987)) (lf 12282388627) (lf 7449731147) (lf 13429734148748914294828)) (node (node (lf 2214830105) (lf 16643981317) (lf 2214830105) (lf 2214830105)) (lf 94905178124558541550665770) (lf 120960977551514) (lf 2072701))) (node (node (node (lf 237585) (lf 3162395) (lf 237585) (lf 237585)) (node (lf 8486322024707362447494) (lf 102265856147496) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 9371806279240076607646) (lf 6778806307)) (node (node (lf 99516339658901) (lf 3227973) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288719403) (lf 138553766936676) (lf 3288719403) (lf 3288719403)) (lf 128106595147913) (lf 57731273269289)) (node (node (lf 1286173) (lf 3506553) (lf 1286173) (lf 1286173)) (lf 101716973625493) (lf 1712209) (lf 69826572574767)) (node (node (lf 6644129827) (lf 12214919222) (lf 6644129827) (lf 6644129827)) (lf 855787295844221082) (lf 14832853197) (lf 69826438225983))) (node (node (node (lf 385055) (lf 3227943) (lf 385055) (lf 385055)) (node (lf 101716168335497) (lf 126455917625396) (lf 101716168335497) (lf 101716168335497)) (lf 15235326147) (lf 13134568226422340206628)) (node (node (lf 12282175639) (lf 3359067) (lf 12282175639) (lf 12282175639)) (lf 16040452267) (lf 13758980291) (lf 128108608430249)) (node (node (lf 12684894365) (lf 3441023) (lf 12684894365) (lf 12684894365)) (lf 105015777091763) (lf 1802388) (lf 62129856716849)) (node (node (lf 55528894275619) (lf 16644104312) (lf 55528894275619) (lf 55528894275619)) (lf 8389107765) (lf 53332690034719) (lf 141304358969569)))) (node (node (node (node (lf 1335443) (lf 3547567) (lf 1335443) (lf 1335443)) (node (lf 8412526037914533249156) (lf 15033573472) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 4228341807) (lf 17114587343)) (node (node (lf 1450129) (lf 3473717) (lf 1450129) (lf 1450129)) (node (lf 12550774955) (lf 12483166266) (lf 12550774955) (lf 12550774955)) (lf 1630279) (lf 13208364209916567371846)) (node (node (lf 101715631349909) (lf 3408231) (lf 101715631349909) (lf 101715631349909)) (lf 3557187619) (lf 14027432133) (lf 130857723248810)) (node (node (lf 12819112095) (lf 13422362629) (lf 12819112095) (lf 12819112095)) (lf 136901614280873) (lf 52232909905947) (lf 140754200363192))) (node (node (node (lf 581639) (lf 3293455) (lf 581639) (lf 581639)) (node (lf 100616656707747) (lf 102264782405656) (lf 100616656707747) (lf 100616656707747)) (lf 105015911309487) (lf 141302345490641)) (node (node (lf 801725406134829203) (lf 3309887) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 11879686315) (lf 136354072559706) (lf 11879686315) (lf 11879686315)) (lf 40136939708425) (lf 1044962122311188646)) (node (node (lf 120407194837147) (lf 3482023) (lf 120407194837147) (lf 120407194837147)) (lf 1482805) (lf 100949364644900102929465414) (lf 15906676941)) (node (node (lf 123705863954585) (lf 17046683653) (lf 123705863954585) (lf 123705863954585)) (lf 94905178124557991190806554) (lf 68725987057755) (lf 1711436586065559612))) (node (node (node (lf 368669) (lf 3522847) (lf 368669) (lf 368669)) (node (lf 22542605918217) (lf 125355600674856) (lf 22542605918217) (lf 22542605918217)) (lf 1441185969645944864) (lf 1876195)) (node (node (lf 6641530511650192507012) (lf 3342663) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3154468903) (lf 138553901154406) (lf 3154468903) (lf 3154468903)) (lf 1044949476249747652) (lf 66527500738633)) (node (node (lf 6241361947) (lf 3195259) (lf 6241361947) (lf 6241361947)) (lf 828761849185206420) (lf 62128917192777) (lf 13503584176538181550126)) (node (node (lf 12013838499) (lf 13422878792) (lf 12013838499) (lf 12013838499)) (lf 1548349) (lf 139103053766813) (lf 1720444884026638398))) (node (node (node (lf 1433745) (lf 3408169) (lf 1433745) (lf 1433745)) (node (lf 128105521160357) (lf 139650057355316) (lf 128105521160357) (lf 128105521160357)) (lf 1017924579749298371) (lf 128108474425541)) (node (node (lf 6715326495144419672198) (lf 3277149) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 8781505959783715651750) (lf 14698537163) (lf 136904835670185)) (node (node (lf 14832607389) (lf 57349) (lf 14832607389) (lf 14832607389)) (lf 101717107859607) (lf 14966907031) (lf 13577312605488510795824)) (node (node (lf 55528894341157) (lf 17046757502) (lf 55528894341157) (lf 55528894341157)) (lf 68723570810909) (lf 69825364451359) (lf 141304291852512)))) (node (node (node (node (lf 1089541) (lf 3227913) (lf 1089541) (lf 1089541)) (node (lf 30239321546787) (lf 15436226662) (lf 30239321546787) (lf 30239321546787)) (lf 4228309023) (lf 6510338141)) (node (node (lf 1812111379) (lf 3424567) (lf 1812111379) (lf 1812111379)) (node (lf 12550758563) (lf 119860189937736) (lf 12550758563) (lf 12550758563)) (lf 12027628456416746422278) (lf 13208364209916567142438)) (node (node (lf 828750302635278484) (lf 3539303) (lf 828750302635278484) (lf 828750302635278484)) (lf 3691405331) (lf 15906480325) (lf 1941613)) (node (node (lf 14966579355) (lf 15033171973) (lf 14966579355) (lf 14966579355)) (lf 1116994424628740264) (lf 104576584816600607743361050) (lf 140754200363192))) (node (node (node (lf 1630343) (lf 3227925) (lf 1630343) (lf 1630343)) (node (lf 127005875314855) (lf 125354526933016) (lf 127005875314855) (lf 127005875314855)) (lf 140200551866527) (lf 1153045214564942032)) (node (node (lf 29139004497941) (lf 3408193) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686309) (lf 126458870415456) (lf 11879686309) (lf 11879686309)) (lf 44535120437257) (lf 66527500755045)) (node (node (lf 102815008776339) (lf 3424627) (lf 102815008776339) (lf 102815008776339)) (lf 1387137825643986964) (lf 16040730831) (lf 139104127590605)) (node (node (lf 1008894837821472912) (lf 1187975) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 103916399648939) (lf 68725987057741) (lf 141304224653501))) (node (node (node (lf 1679505) (lf 3293473) (lf 1679505) (lf 1679505)) (node (lf 10920688686960707141640) (lf 138549740404776) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 4765294659) (lf 15504007363)) (node (node (lf 30238650327059) (lf 3195211) (lf 30238650327059) (lf 30238650327059)) (node (lf 7449468967) (lf 17046683760) (lf 7449468967) (lf 7449468967)) (lf 1044949476249747592) (lf 66528037642281)) (node (node (lf 4093878293) (lf 3416479) (lf 4093878293) (lf 4093878293)) (lf 30239992635415) (lf 1008921229322190992) (lf 17114718415)) (node (node (lf 15235080355) (lf 15033491552) (lf 15235080355) (lf 15235080355)) (lf 8389107771) (lf 139103322218701) (lf 141304358756543))) (node (node (node (lf 1695879) (lf 3162411) (lf 1695879) (lf 1695879)) (node (lf 8560081976655523119240) (lf 123157516910646) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 55530505183301) (lf 130307766132933)) (node (node (lf 1677910037) (lf 3408225) (lf 1677910037) (lf 1677910037)) (lf 3288703017) (lf 5167996997) (lf 1117020816129196200)) (node (node (lf 2214846487) (lf 1089553) (lf 2214846487) (lf 2214846487)) (lf 855785096552530086) (lf 14899789974) (lf 1007699)) (node (node (lf 95119098552483) (lf 11275477032) (lf 95119098552483) (lf 95119098552483)) (lf 139100906021045) (lf 140202833862875) (lf 3195139))))) (node (node (node (node (node (lf 286727) (lf 3285391) (lf 286727) (lf 286727)) (node (lf 125906229436579) (lf 12482723857) (lf 125906229436579) (lf 125906229436579)) (lf 851282596235411612) (lf 140202833862863)) (node (node (lf 1187857) (lf 3178801) (lf 1187857) (lf 1187857)) (node (lf 1342097980676988962) (lf 138550679928886) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 125907840311491) (lf 1062977070778040484)) (node (node (lf 2214797321) (lf 3539297) (lf 2214797321) (lf 2214797321)) (lf 97318524526761) (lf 6241755205) (lf 15906660523)) (node (node (lf 6375596059) (lf 11275378728) (lf 6375596059) (lf 6375596059)) (lf 101717107974313) (lf 8120770585) (lf 1666398938913718322))) (node (node (node (lf 1122437) (lf 3260685) (lf 1122437) (lf 1122437)) (node (lf 56628003266595) (lf 16912449553) (lf 56628003266595) (lf 56628003266595)) (lf 34638576148511) (lf 53332689952801)) (node (node (lf 5570256915) (lf 3440955) (lf 5570256915) (lf 5570256915)) (node (lf 7315234859) (lf 136352864600136) (lf 7315234859) (lf 7315234859)) (lf 15503794375) (lf 128108608413863)) (node (node (lf 32437673631771) (lf 3285391) (lf 32437673631771) (lf 32437673631771)) (lf 12148170899) (lf 6376005711) (lf 68727060930605)) (node (node (lf 2214846493) (lf 15436128358) (lf 2214846493) (lf 2214846493)) (lf 34638710399027) (lf 122610245001371) (lf 8523833403))) (node (node (node (lf 6198790635083801870468) (lf 3227927) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 6715398561535624495238) (lf 139648178307096) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1144019321196298398) (lf 1859683)) (node (node (lf 99516339626131) (lf 3547567) (lf 99516339626131) (lf 99516339626131)) (node (lf 15906349229) (lf 126459138850916) (lf 15906349229) (lf 15906349229)) (lf 128106595147973) (lf 62129454243881)) (node (node (lf 981871590655615122) (lf 3424633) (lf 981871590655615122) (lf 981871590655615122)) (lf 103915996995733) (lf 16040714439) (lf 62129856897103)) (node (node (lf 6644080675) (lf 12080021511) (lf 6644080675) (lf 6644080675)) (lf 105015911211163) (lf 123709890977997) (lf 139104060407996))) (node (node (node (lf 253969) (lf 3309861) (lf 253969) (lf 253969)) (node (lf 10920940892388331913224) (lf 119858847760436) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 6644392003) (lf 59930162520101)) (node (node (lf 10268893331) (lf 3162451) (lf 10268893331) (lf 10268893331)) (lf 16040468655) (lf 1486230763086635074) (lf 128108608659625)) (node (node (lf 12684861595) (lf 3359103) (lf 12684861595) (lf 12684861595)) (lf 1396146124410372118) (lf 1522266157645053970) (lf 62129856946281)) (node (node (lf 29139809902627) (lf 917511) (lf 29139809902627) (lf 29139809902627)) (lf 68723570860061) (lf 1826911) (lf 140203706269886)))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 1204359) (lf 1204359)) (node (lf 125906229502117) (lf 14630469649) (lf 125906229502117) (lf 125906229502117)) (lf 1135011022027194524) (lf 14967070879)) (node (node (lf 663569) (lf 3375413) (lf 663569) (lf 663569)) (node (lf 11745468587) (lf 123157785346106) (lf 11745468587) (lf 11745468587)) (lf 15369576645) (lf 1892455)) (node (node (lf 101715094462613) (lf 3457381) (lf 101715094462613) (lf 101715094462613)) (lf 1466419) (lf 13758980293) (lf 16040681643)) (node (node (lf 86441664369572614550798358) (lf 12214902838) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 136901614297257) (lf 52233044189211) (lf 25233924200))) (node (node (node (lf 73735) (lf 3211535) (lf 73735) (lf 73735)) (node (lf 88859811084653856798556166) (lf 92369177608216) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 69823216672815) (lf 6510223393)) (node (node (lf 10403111059) (lf 3309885) (lf 10403111059) (lf 10403111059)) (node (lf 4094009381) (lf 125358956118106) (lf 4094009381) (lf 4094009381)) (lf 8486430125394151096454) (lf 1071984270166999238)) (node (node (lf 10404224882845128286226) (lf 3408241) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12550824099) (lf 6375989319) (lf 13429788193594314162220)) (node (node (lf 6509830173) (lf 16644087928) (lf 6509830173) (lf 6509830173)) (lf 94905178124558541550665754) (lf 122060489179290) (lf 68727731888189))) (node (node (node (lf 368657) (lf 3195163) (lf 368657) (lf 368657)) (node (lf 8486322024707295297670) (lf 109962437656616) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 4228358193) (lf 6913024067)) (node (node (lf 10537345173) (lf 3293509) (lf 10537345173) (lf 10537345173)) (node (lf 3288719399) (lf 139653278580836) (lf 3288719399) (lf 3288719399)) (lf 128107132035269) (lf 66528037642341)) (node (node (lf 2214830107) (lf 3539321) (lf 2214830107) (lf 2214830107)) (lf 103915996881045) (lf 62128917192783) (lf 69826438291535)) (node (node (lf 87650737709102135901454371) (lf 12482723847) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 855787295844155546) (lf 16980353243) (lf 1720444884832075870))) (node (node (node (lf 647215) (lf 3309863) (lf 647215) (lf 647215)) (node (lf 128105521160359) (lf 12080513076) (lf 128105521160359) (lf 128105521160359)) (lf 13624729795) (lf 13134550210374361710628)) (node (node (lf 10671546515) (lf 3391835) (lf 10671546515) (lf 10671546515)) (lf 12819226791) (lf 14698520779) (lf 136904835899593)) (node (node (lf 14832378013) (lf 3473791) (lf 14832378013) (lf 14832378013)) (lf 101717107957927) (lf 1605780) (lf 62129722499121)) (node (node (lf 29140078370853) (lf 16912449543) (lf 29140078370853) (lf 29140078370853)) (lf 8389107757) (lf 69825498701903) (lf 141304224751841)))) (node (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (node (lf 8412526040113556504708) (lf 15301640209) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 4228341791) (lf 17114587295)) (node (node (lf 1712273) (lf 3522869) (lf 1712273) (lf 1712273)) (node (lf 102816082649251) (lf 136351925076026) (lf 102816082649251) (lf 102816082649251)) (lf 56629748359235) (lf 13208364209916567371814)) (node (node (lf 101715094446217) (lf 3424615) (lf 101715094446217) (lf 101715094446217)) (lf 3557187603) (lf 14832771277) (lf 130857723052202)) (node (node (lf 14966595743) (lf 13422862408) (lf 14966595743) (lf 14966595743)) (lf 136901614280857) (lf 104576584825608357357961290) (lf 17181909176))) (node (node (node (lf 1122439) (lf 3326223) (lf 1122439) (lf 1122439)) (node (lf 127004935774371) (lf 109961363914776) (lf 127004935774371) (lf 127004935774371)) (lf 105015911309471) (lf 141302345490593)) (node (node (lf 1220629) (lf 3326271) (lf 1220629) (lf 1220629)) (node (lf 11611234469) (lf 138553095848026) (lf 11611234469) (lf 11611234469)) (lf 5436416071) (lf 1071983720075411622)) (node (node (lf 102814874558611) (lf 3539313) (lf 102814874558611) (lf 102814874558611)) (lf 33538661834789) (lf 14027448523) (lf 15906676909)) (node (node (lf 123705863938201) (lf 17046741118) (lf 123705863938201) (lf 123705863938201)) (lf 105016045559987) (lf 53332555816989) (lf 14020088513050138345532))) (node (node (node (lf 9887797121271134814212) (lf 3178785) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 57727112241189) (lf 126455112319016) (lf 57727112241189) (lf 57727112241189)) (lf 175926021586976) (lf 15369789635)) (node (node (lf 1237015) (lf 3408201) (lf 1237015) (lf 1237015)) (node (lf 4228243499) (lf 139653412798566) (lf 4228243499) (lf 4228243499)) (lf 936859236700815496) (lf 66527500738601)) (node (node (lf 2214830101) (lf 3219847) (lf 2214830101) (lf 2214830101)) (lf 846776247694688404) (lf 101553310987325458780586000) (lf 17114718439)) (node (node (lf 15235063971) (lf 14630469639) (lf 15235063971) (lf 15235063971)) (lf 4094124085) (lf 15101305037) (lf 14093884496544365527102))) (node (node (node (lf 1695889) (lf 3424553) (lf 1695889) (lf 1695889)) (node (lf 128104447385737) (lf 102266795671606) (lf 128104447385737) (lf 128104447385737)) (lf 1613893) (lf 128108474425509)) (node (node (lf 1253401) (lf 3318163) (lf 1253401) (lf 1253401)) (lf 1450033) (lf 14698504387) (lf 1117020816129425608)) (node (node (lf 8117414157133615939732) (lf 1105925) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105015642841239) (lf 1818822) (lf 13577312605488242360368)) (node (node (lf 88253503491431971867082756) (lf 10200743953) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 95509714816837451367415836) (lf 12913153249393756454942) (lf 141304157634784)))) (node (node (node (node (lf 73733) (lf 3326217) (lf 73733) (lf 73733)) (node (lf 56627600613411) (lf 917521) (lf 56627600613411) (lf 56627600613411)) (lf 8523341879) (lf 53332690051153)) (node (node (lf 3422724115) (lf 3473719) (lf 3422724115) (lf 3422724115)) (node (lf 837765199746654370) (lf 123158724870216) (lf 837765199746654370) (lf 837765199746654370)) (lf 13490512067) (lf 13208364209366475784230)) (node (node (lf 828746454143238280) (lf 3244397) (lf 828746454143238280) (lf 828746454143238280)) (lf 3959840803) (lf 15906611405) (lf 68727060930661)) (node (node (lf 12819095703) (lf 15033475168) (lf 12819095703) (lf 12819095703)) (lf 1116994424628740248) (lf 104576584825607806998102042) (lf 8523849851))) (node (node (node (lf 1122313) (lf 3277077) (lf 1122313) (lf 1122313)) (node (lf 100617059360931) (lf 126454038577176) (lf 100617059360931) (lf 100617059360931)) (lf 140200551833775) (lf 1013431976714698912)) (node (node (lf 10182728842672787832836) (lf 3440961) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12685025453) (lf 15033303136) (lf 12685025453) (lf 12685025453)) (lf 4899512329) (lf 57731273498697)) (node (node (lf 120407194820755) (lf 3473779) (lf 120407194820755) (lf 120407194820755)) (lf 11363464594523139899412) (lf 13893198023) (lf 139104127590573)) (node (node (lf 1335331) (lf 10200743943) (lf 1335331) (lf 1335331)) (lf 103916399648923) (lf 68725987057693) (lf 141304224522429))) (node (node (node (lf 1417373) (lf 3391779) (lf 1417373) (lf 1417373)) (node (lf 10920940892388331929636) (lf 139649252048936) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 5033730115) (lf 15504007331)) (node (node (lf 10256524826167014998022) (lf 3490127) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 7449600047) (lf 138555109113976) (lf 7449600047) (lf 7449600047)) (lf 1044949476249731208) (lf 62129453998121)) (node (node (lf 6241361941) (lf 3441021) (lf 6241361941) (lf 6241361941)) (lf 34638307581975) (lf 1008921229322158224) (lf 17114718383)) (node (node (lf 12013887651) (lf 15301640199) (lf 12013887651) (lf 12013887651)) (lf 33539064504365) (lf 139103322218653) (lf 140203773386943))) (node (node (node (lf 1433759) (lf 3195179) (lf 1433759) (lf 1433759)) (node (lf 8560118005452542083208) (lf 125356540198966) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 11953832472922519257092) (lf 130307766132901)) (node (node (lf 2214797335) (lf 3440993) (lf 2214797335) (lf 2214797335)) (lf 62125695672361) (lf 7315497035) (lf 1117020815994978472)) (node (node (lf 4228128799) (lf 1187973) (lf 4228128799) (lf 4228128799)) (lf 855785096552530070) (lf 14899789974) (lf 1007667)) (node (node (lf 99517145063587) (lf 12080021521) (lf 99517145063587) (lf 99517145063587)) (lf 139100906021037) (lf 123710025195679) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p2470805 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5d41e64b69879a068c2d54b59966e2cac14d829d142a27744cf879f0f422b1455684f716b2006c5b3c1430b552d8e4a5866b16b7204c4874b3f844a0d8a59bcb2b05360a5450a89dd133e2cdc59f8ac50f3e1e945618aad0282050c09d8085164a2c6403287130ba615242d44b3f966e2cac14d8295142a27744cf8b3f15861e845568141028604ec5ac8b35164a01942d48b538a3e1c4a59fcb2b166e0f2459f8b5b16562cdc1e48b5316bb1c343c54b53965628544cf8169078e2c6414d89dd0e262c943f3813d16a52cde5b18b2b167e2cdc2d78aad0f4a2b143d08ac316ba2d9c3dd87e096cf2d8c4ee8a1516562cfc59b85af155a1e9456287a115862d7414a877f133e1c4c3e187890cb62c943f487e7157a2afc5608411087229f457f8943102e22641b280d7016a05cc5b2c5e100c92d8e5958b3f166e16bc55687a5158a1e84561877b0e861c143ab8abf157a1f0c3f48ac10d862bfc4a1881712262d8634a8b5f892a15da5aecb5d0f8e1c143f34b5d87862d6e3e387078e0e1e2a59bcb3f16560a6c14a8b37155a1e943d08ac515862d745af8b5b16c21f743e24b6196560a5414e829b166e2ab43d08ac3167e1e945628b5d16be1c4c55f873315761c743bd8a1513ba267c1e687e306621fa400d8ac10d9e2be44a2880f121619ac23b84750a8a185c0424b5f8e0a1f643e14b5d8f121c1c3e187dd07992d6e38987bb0fc62d561e1878a966f28544ee899f0b5a2d64562879f15862cdc2ea8064967f2cac14d8a1513ba0f0459f8ac516aa2b0c3d08aad0b5e2d66309861101092d5659f8ac516560ee41e083bd05360ff45348abf16ae2af45aa87e90f161c343f14b578cb61e2a5aacac107aa1dfc361878f128a203c448833b016e28544ee899f0f161c3459287e7016a06845a9c61501092d4637a8792969f1a2c34286f104212d0635c8792967f2cac1e08295142a267c3cf87a515862ab42008b4e966f174c2d64b2b942a267c5958b370f120f4459f8b41158a1e7c3d28ac3155a10041ff8b4f8b5a2d0e2e9806496832cfc5958b370f120f441e98a1513ba267c21e843b166a021438b8b4915861e8455686110b5d2cfe5958b370f120f441e98a1513ba267c59c8ac5087a10ec04284eb09ea2cfa59bcb2b142a27744cf8b37158a2d3c59a871b16820f441e7832f06622d0c00d4b4193ba285459b8ac5169e2cd438d87151656267c5a48b4115861e8455684f5010a10ec59d83d2969f2cdc5628b2b142a27744cf843d079e0f4c197833100362d0438c8b4915861e8455686130b5d2d262008b18968328544cf84f709da2cfe55687a1158610041ff8064966f2cac50a89dd133e1e7c3d28ac3155a2cdc27b8b3907a22cee197833100352ce63cf8ac308022cea59bc719163217542d64b2b942a27744cf8b3702ce2cac0a08143164a2ccc59a8ac50f3e2cec5618b1916712cce38a871b058e144c0324b2b966e059c50a899f155a2ccc3d08b2a966f28544ee899f166e050c0578331026e04f455683cb0f4a1e845628ac308762c640428b390a7e15042bf4b3d88ee15ba59bca1513ba267c5928b3f028204ec59b801b065e0f2c59e87150e362c6427a8ac3010a1e7c5a04b3f9692051c0b48165155a1e845618b3f15821dec3e3871d0e662afc55d86cf15f22514407890b0cd62d3623b85709697127c2bd4b49955a1e8456187a5158a267c4ee8a15026610f40ce819916320f2c59c832f003611bc2bf4b45816e15ba59fc99f13ba2c945a4832f078a006c59b8aad168a1e943d0819d158a2cfc5614b37942a27744cf814102762c9c27b8b190e362b0c3cf8b369693267c4ee8b25142a0f2c0cd8b3d0e2a1c6c2898b4300362d1409d84f500ca02141628b4785de078a5a2caad028e1e943d08169158a2b0c3f487c4968728544ee84f709e62ab404287a5168310ec5624b3d833628544ee899f05e602143ae8543158a2ce43cf87a515862ab409d8b1896672ab43d08ac30f4a2b1459c8a1513ba267c1ea83bb02ce0efc1ff83fd00ca29a4276851109d62ccc09e819d0036198c38a87430eae2afc55e8b3d15822cfe3f487e4967b1dfc3bd86c30f1e250c4a28817101e244c44886970672086c0f281e296672ab43d08ac30f4a2b143bf8a1513ba02143af87150caa1f0455d87e9157e2b0457c8945101e2244599833a967728544cf879f0f4a2b0c55683ff09de019259cca1513ba267c38c87170cc2198c00d8143027a2ab43d28b37966a2b12599c99f142a2ab43d08ac316321e9456289dd16661c5c59ac75f0eba0212599c0b7166314442878570965f20bc596c05710471ffc4114b2b96322b0a594c7f900192c9e33084f70e312c96330866300352c8e00680570ff2254c4104b2186c62c7e4a18b1d92d2226258dc6cf0cd92c6639d873900c92c5e27a86110b512c5621487d096271c7c588c3ed0f652c3e2538576961b08a41158b0b801a01c43fe8957105d2c264178070960f1ec4582c81112bd2c0e236846b0e252c06076857a95ff1b0c3c74afd894e2bee11e86b495f31b3c3c74af7819615ba57ac207064e0d2400d8af3891215ba578c1ff06a92bbe068856e95db03441aa4aeb891e08343444ae994da1b0c5374ae795ce2b2c56986bb15b12b9e5738ac70d862b22573c6bd0d9e2b42572c029015605940a2807300c9) (q (ReplayFast.packedGroup 6 0xd744c28c87134a3154645469f83460bbc224435d871e1e6437a89951352160c4ce8c1b0fde26c2130cba107161e6435c821b0046007c642898504c621cc40b896717da1f4a002c97b12ee00141308411083e2cd44da426181fe035c13089b5186e3072130c0d718ae0d74611400581b603fc06b897712f2008c010801d000a25d443c835f0826107c20d8991136a1a7c61e87ed186a01c44d2899d136226a4418858310062654469857b0af2127424f860d167626643c585b50c8e09844c28c3b13120fb41a08bf598fa1ed2130c023003e2fd4181826116fe1a6a43cc0230042309c4da8c3d0fda30d44d2899d136226a42c1899510f2261461d8c8993120fb42298c63068121e6011801f17ea089443c4c41988221da613cc8913120c446134c8b933a1fbc4d88c1b1351309e01180210af2179c6134c898046007c642898513520c0c22b88bb117e205c408896710ee314c13386df1329321e5fc89671352205c18188bb08ad3216012802317b61ae437886eb135226844d287450c921f444b38817121219ba641c5ef0fa92ece5eb8bb2990330ec4c2877f0046007c11283631132205c4398bf504c52f5e2c18bd713392f160128023178931fe247868498fb2c144494c7b8e8a31e6324869498ef192434d4c758c921d1435d869698e70ca421c83cc98e30094011801f0f2e1e4c1c786b90dd21bbc4c289a9134a2684181864904ce19bc637cc5910e931b630a87610fc131ae25386ae98d30bbc0424c67892a1a52632c38b0f2d318e62f88bc98c314a43e74c5f92ba2242624cc490f9d31762aa89a898b717e42bc4c3d97d615ec4ce84a7187931664ae890a97ab2c74439484b920a212a47dcaff0e8a2f5234fcc39135a25dc00e8c350fda26c44d4899d0b06153c4ca857b0af21254253849f0bce18344d28b3b13321d1c3c585b50c8e18c434f8b9b11f5307661c89ad0046007c5f58793133a1ae42c189950dea26a44c2887984c60c0c43c8c1d08ad315e2bc87970f26179c35c87d30046007c4b3896d102e2044439889d04c60d8c4c28311072a2622575c6b90d7a1b2c4d08aeb130931562c18bb298a72fe43e989a50bce3146253857c989f122c2b54c4d913225a445d4c2d804a008c2bd8579094e179c31989a50fa615ac4b3848f102e268448486bd1789308e2bc87970f26179c6118c2c987b160c4ca4c378f2630f44ca8583186d30f65cf8c3c989720444a34c4997a62bfa623c887109b254c4264c458fba15e2621c9471883252445f4c2d80460084439888f185930fe07b897b0b0a161c4ce89950bb215ac2b6857b0af21314302864502d606e261ec9a50dea08944c24c3b8dea2f6a61cc585186f2fac4ce4c358fd61fa44ce8585135930ce0d1844a98631f4c29987d0985f0c8c1e6482f80e204c4417884f92ae213a616cc2b130a0e545d64c2b8d72008c00f8267060626a259ac7e30fca185c59a4c298e3e1aec5cb4c27867a30964478c23902e259c3e94c2187fa0f3260dc02300420fb41a0888f1122306c4494c1f90f2114460ec8131181306e40b880f1022259c45e895f0fa211443b587b29833181c60bc75d0fc130564a58c1396de1a5a608c49100c9303e190838b06fd30361ee87b49817204c43c4c098c1613d42d74c078f3e1e944d889990b9230162fc85aa980712142b54c018e7e01925ffc7b517fb25145fdc95d12b52fe63e8874513512fde302857897eb1b1c4d44bf380460084188833d06c62fc658e888e97df17ac3e94bed8bce15e25f5c6030af12f0e5e1887897d31d0c3584be789ee16ba5f2c5c50b552f8e40a889697c3205c4b387d097bf25144ae889106792f76190838707012f6e1ca879897b32d6c44a4bd78af2180c2fc89b50f4a26625eac7d117a7250c5e8c96912cd2f3e5cd8942979b251c4a48930979718342bf4807900e04c25e4c5b50f692f1e24c8694978b19243374bc3926a252a5e0c7fb10fa0a1a5dfc32d0656006a436c94110d92ef61d688a3902e228a5ddc329070a2ee64bd8977086e10d40424bb786262ed6011802106792ece5cf8994976312542bd4baf891e137a5d6c33d13112eae371879297531ccc3e14ba7894e1ad25d2c8311747250446947ff80e220bc3ff887f050d2dce2d8859691072dcc448480790a6201c441828697430c841c58380973f129c2bd4b9d86260f8c19c4b9b92d2244a5ccc51b00c92e5e324866c972b03441cb87ef0f7e178c2f0835306b201941938325041215bc00d84810096047c091819303752e4e0ba85e50a22147c38c4b918fda1e5a5c7cb25171b032c2b64b7b8a222dea5c5c31112ce25b440b8811111e22ec44e833b08a603e41b24b878a8e2e1a5c4c29d0e352e1e1798084970b197c00d4b838d761dec181822503e61a5c5c0c25f16ff244c5bec96910e52dee28987c096f30efc2d54b778cb21e2a5bac90b16e725744a24b71913e2dbe49a891896730ce459bc1e50d152cae59c8ac516562cdc387871105360a7450a89dd133e2d64042853f09e615042bf801b01621e2a5acc43d0c2e1f9a59ccb5915862cdc595829b053a0a5450a89dd133e1e9459c8aad09ee13d4277801b010a01940a183310baa2da25b6c0b706792d6659b8b2b05360a7414a8a1513ba267c3cf87a1158a2ab427b84f509de006c042806516b2050c198843d16d7) (ReplayFast.packedGroup 6 0xd42652c5550ee1328e2aa877899430254048838f0505327e2d88570993b0d8c1298450993711f43354c9988260d9264bc71d0f8d3256112869a99270c94193801a99230f541a847fd92ae1ff2647c1b108b12cbe5978070991b0abc154845899170c441b24c898356107422b4c87817a0cea642c3d708a5320618983d7067131c637686ae98c3179c2d548219042015a583cb07128d2ca620883ca8ff71fec5944c5d87da1ed262bc0710ea620d447b892888172f6433644098816017c2044c55816203d2629c23d0501311628c85150d0931065bd84f8986f30dc61f8a4f0da62a8261fc6df0da2295261bcc37159130f63298688986f2a9436c8a58968717545a14c35894a1aba12ec25d112130ae06785db0ae5225e4a5878e906f225c41b878e983b1e946134bf9846a0e0246dc93511b52fce3008bbb894615f25dcc21b0d6d18de31b8120975b17645c7c48f0ae52606161806481c3107c3e840058c8e086c3584001800226b4002898101c21dfc01180210f2623ac4c4833d1122203c3cb8875073230ac4c248eb872e1e5a070c9ad00021dfc3bd80250046008407086b911d6262419e8891112a203c4098875121e19bc4d489a10dc61bc44d28bbb130923ae00089ad000a260406b897b183a2eb44da40e1935a03843cc48d78cb61aba070c9ad00021dfc00289810046008400f839707220e644c4898d130a0cf4448880f10ea22f407089b5083e2fcc10d822513522694181865b0d6a099c36f84a71329162e3d8805397a22562000c9ad000200144c0805313121e5c011802107220e644c6898506220cf4448880f10ea30ac3c945898d0a1eec2b5425d92ba21d2070c023003e26a4181825d06be1fa45c78450800326b40028c370f3200044ba858b133a16245c888eb136a1fec5fc884301c1162e06b89ad0af230dc02989890f3230d406b8579000a15ec2a284950d72009400f800112ea263407088430ff623ac2c58bb91122203c46b8c5d09852ee60118021067a2edc187899117720dfa61ac02300420c4419e888f1126205c408896712be30d261bc0051302014c4c480d7004600841c88399131a2614188833d111e22444498817101e20444b388bd12be30dc4ce87ef0fda26c44d489b507da30e6181841f08a130de2bc8c358bce309c4da87e90c1a26c44cc8c2d87da2f22613c41f0fa52eee011801f0d8e2e56181826692f32e6c4844053800a26041cb87990f2e035c4bd800112ea30b44c680e1181e2e84421841104361fec42b8b95184e1f2c35c800500a625e4011801f177626141318877102222fc4d487f30606186c22b817d03652f5e5eb89a4985b00144c083970f32035c4bd8bf9184f26d460ec397172203442bc811d0ada185c0b781ba972b0e5c3cb897b12ee00740688b950ad9301e312845697f3107c35c80051302035c4bd89770046007c00e8bbb130a26a4181826710e621dc40b881112ce22fc6298457009606940904bbb8d721bc437589a1134a2f145dd8bf897af2f144d048b39066249c45948ab92ae22aa5d9c6550f152eb64bb801d0f4e1e944c8899906461e2c59280cb028602d25c7c3ed13612cd62938c60906f20544a7480d80e2203441b4aeb87c60eba469c7890e2921ee0a185ae90f311a4257480386220cf2071c38b0f31001607b80d712f6007400280e3135a161461c899d136a301c3d3879f0f4a26444d889990b9e050c09d856d01aa2c64130c3fd0f8d038e06b8005176626945eb899501ee008c00f80e30f2631c413086b90dea1bbc4c6898513420d7c1318c6f178909863cb879318e21bd44c68c810735038e4bd8977003a09844da87a70f4a038c4c889990822107c4c6857b0af20ca42a2860f0f160e140428b2505d2050c1e94261986a26c43d089990c1a15e2071cbb3134a2f5c4ca877f12ee008c010801d0f4e1e7c3d28991136226644d4857b0af21d1424f85e70faa2cec4b385cf0f16205c5c7888f1759001600289ad01ae30e44da8585133a161c4ca80e304c230fc4d880d7187226d42c380ff132a15ec2bc84a70bce26943e98967102e22ec4a184530f1e0fb435e89891342195457540e381ae25ec4bb89790046007c00089750822062420f84210832038c4c68991108e0ca4401857b0af20e144188545094e179c302821b00e22694042874f04721f3c4c289730d96098c1aec81510f509864d68c39136a16144ce8587185a2652002c0ff01ae25e40008975000a2634130879718ca0e3c4c4898510f2267459a89b5183a10440c484210832038c4c888470652200c1c28831043601c41ae852317da205c4b388d3134a308e3a787ce91a725ec4bb824511a52cd661e8b34983b1e5c1c789850f26008c00f86b913520c0c22b8c4104cd306e4a4887697772f444844b3590f2267463280f712ee007463885790af61804257801708d215bc2b585db01a921e62c18c7113290986002898d01fe035c0118021000225d413084110312303c0718989108e200c4188879136a1fb461a899d13620fb41a0857911261834408899912be2f2243cc411181e26244bc89750842106403889910a460ca45dd837f04360e3c4c2835d102e259c5f688790f9d234e5fb808490f31d2c4d4435d8046008400f8873111e0974227834084c3008c0108261136a311461a8c0f191226c2130c2611312))) (q (q (ReplayFast.packedGroup 6 0x303225fc09701222eba0f0cd2519ea28140f08b7d145228b42f385b1097e34e45124d3b8b02283269cc79f14422c1c69c8a18960f2be438f8b069a731e7c69c881712ce309a69cc0970122250c3c786b914421b6c5d78a0c897f28143cf87930d7212fc2bd84951a72286437186f1144228744fe8745044a1f3c66e869c9a731e7c6138967102e25643d88d358e3e288264ac649192912fe3c98a050f3e035c69a8a191a7212fc4758a01184e0fb468d4d398f3e33bc5108a1d0e3e1d143d88ceb1a6f2e6c4ac4d358d721b8c3788a21143a27f43a282250f9e25b4408889d122e0d9c3c186969a6701cc4de810f015203d2698c7b503e634be4b28be30671349667a81e116fa179c2d8807700e618cc30c85a31a4934b63b88d2b92ce34a64b4892c9a4b34945144d278eca1c4a692ca05145a1e7c03a80730896309c4b3881712b21ed41ea83ed07ba28046178a089a472874690ccef1419347e06881229a3334643c54d1b80a61ed267accf514413456583878e99eb07845be8a291a2a289451685e70b621e7c68d895912b6205c4078967128a1f3c3a28a1d19ea283468ec6db0f1d346e3d8871f1432195462e878b0642280268ac1e116fa34543cb86330fe534660788b249a2f0ef43c54d1583c228b45be8a290f3e179c2d8838b14020fb43da8959102e259c3e787d3083228241948a210e8a343e5ab8a1c9a1b024c0488d0b81da0e440904b7d80ee01cc2e785d90c31078602c805d0c0618342f28a150b6207845128581141a2df45c480970126024409081230aea341e2b484d699eb025c04889bd12fe129c5cf84d701e21204663c01b170a32fe195878a96fb16c43018a1500b2017430685e503c228942c08a0d012e024465f8b7d198e33d42bd84d701e20dc4247878b170a1be267ac07700ba127c25384f919ea1be2663c38d171132fe3018a150b62016402e860d0bca078451280970126024426f84dd0ad215d408d8b8896fb16c43018a1500b2017430685e503c228945be8b898b0a27e25bec5b10c06285402c805d0c1a17940f08a250d721e3c2c08a0d1286205c44c8a05012e02444de897f16fa15ec26b80d701ce120400d86630f160c3c59d8365082628225beca250d721e3c4a2880f1122250c40b8913140a1834049809100ee26f402e897f092a15d424f84a7023613e405b80d1018a280400d831106762df43798d0096fb287435c8a190c921a543a183d71412243e3318b8883c301dc4de805912fe1fa43cb879303c227f41cc86f50de20e541c786eb097e15ec43c84af0ade005c06a44bf80e626f402e897f01ea005c05484b9892615ba0f0c7e90f261e5c510860d1422180c50a85e7097e28740f08a191a0e12e4500481381ae2ec225cc6ef141a155435c87e90606343c49689311266205c40888131132244c43b89010c6206c44fc8391140a08941888cc706c612e42088d090d39078650e82510fd21e4c35c87971442199432486fb03c2243c50081f3197e1f8c1818b7d140a10e46408a08997f287451085e70fbe32fa661c311067132fe50082510fd20c0c65f89f9072228145bec2250622097c5be8d0c997f280407b81b1073632fc19c8459061e1dfc3c2831311761e2c50488170e1a0f4c47681250b3132fe1ea83d70f86282438283290795243e32487e90f261ae43cb8a2111d60e2c4fc8a0503620894181890f0fc61d0c34b8913102e22ec4968459197e0f5438e87c2921f1fa43cb838b00ea01cc4de897f0822330422184570f860c8c45e878b101e198c592890b1986340a0f0c6b90fd2223c4488817101e244c45e81e1140223ac1c589f9140a06c467583031a16115a0f0c8951026243c4478817122619243f48097012207cc67f866f0e3a11dc26b81e11977125465d44bf8fd21e4c5108603142a179c67786e3097d339e05b8b3c897f28342aa87e90f261ae43cb83031a1e24bc4988933101e20444098891121621dc4808631097e06c467344bf8606286450687930d72281468989f911d628040f983110672099c1ea84bf0f861c743384d138b062832688c4111a121dca687c7e90ef21ddc38e874303c1343644c891306c61a5c685c4111a131d0c3f14d078dde28344758d058b0627e2681c0cb06ad34061ce80d1074133fe0f98b9699fb07cc3374cfb8e1a0f4a67cc2530ee533de32d8a1c99eb01d402d87330caa1c643c5832906560a7a679c71d0cd533c62538a1c974b12745d2807099df025c0488ced894e1ba426e4ceb8d721bbc37a8a1913fa1924674c2250d2d339e1c889f899cb107c6138ce386c633864b68cdf9292227266ec96d19b7252448b4cd98e661c4a66bc745143a335632d871299a703b40904cd180b625fc0ea8210970b26f44bf865d1709333e1908ccd8ca61e2a665c3d50f6933260f98340998f1ae43718a1d14420894662c30304c9330e0f2871d00b625fc3998a211432084c33683950d9e2892239c3d71411078603a805b0fc61f843e187c108e60ee414f81df03c21e2a239c07700ba1c5c38a85a108e613e2660c07500e60ff46328442997f0e544fe8cbd86061dca65dc7430d2932e604a8091071e314a65bc38f070132d61ca879499672dd43364cb184861ada657c2430d6932b62e487c4995710645f748c588a6205640a88c499530c641b24b05960a2432653c38b0642) (ReplayFast.packedGroup 6 0xe3c35c89f913fa06c418181f308b222fc4a488771126099c08283408e0f28442f587a514321f0c38e8d730822107c20c8a0514120ca438383ca9ae7025c0488d73143a1aec3a28d230fa612544b7893512661dc43b98555060628346bac9fd0dea13726b9c7930d721ba43758a0d13fa0c0c651892d126625a449a89671182309c6afc457140a06c46adcd0d13f12e1644e85d9142a138450c8a1103c201644bf805d0f7e1eec3f48a2d14421e942f585791ab62e142bb84951a46287467784ab092615bc054810f1a660e2c06a4d238d7631ec66e87d299af1d0c66b4b859ab615dc3cc86b9092a28442f587a500ee01743e9896d1292245c63d8a1d09561a8c35084f90e2522762708b851a4622745124d239432288436886bb1a452e160f080970126016402e85e50c86284451487a109c228644bf89bd0b62227451287ed0af2288451685770e3e12543d8895f12b2256c4a4896912ba245c4b388bd18f6287467784ab1abe124c504856f08320f7405487d108a22e1400d8743060627f43758d71846e1ac26afc97f137a017467784ab09262cec2b780a9170a1e2a44ec4e1143228a42d88a110f422c1c51044e183c2025c049805900ba16c42708a290bca190c44e8a2d0fda20445128a211412357c6b7cb7d1ad32ff43c7489d89c2016402e85e5142228a40f085b1113a35a26b6c78f128a35ae4ae895b18b935a60f08d68975f1ae43648bae9ad31f2c04b80930fe2190a6b1c41f1915227644e85789a8b10441be489d94421e846b18a091a8a035c51087a1113a28146b3c329176522764ac896912ce257c4a4889d083e0da43e8821b0e861d1450e86551acb1b8c3584d6381ae10645be895f12b225244b4889d12ce1f443a18745143a195437186b10f32086c1ba83691409358637784be9abf1ae436d8bae99e32f4c3c74af5812e024435c86c319e21372270caf5141a13843dd81e1012e02444bf89bd091e135c247849f0af215bc054801b0cb22ddc0ea868a95eb334457a85d91429356e2088d5a9abb12ac2bb4d5b80e6016420f8419140a282419483cd028e02bc2bc4af58b022892270ccd1144a2bd450881e1012e024c2d88643142a288427084bf1a75138635c84e1143a1b9450680970126190c66cc5811429138604b80930c8628543f08a2d0e8a025c04887a50bd61f3c4b6896b1292257448b88ef0b02283424784d7092a1a5432387810b2e138466c4cd195ea33426acc96f0eee355e49a893299a301d402d897f00ee017439986550e2a1c4c27c801908d60a7c69e8b4e95eb078403a805b12fe26f403b805d0caa2bd451287331aaa1d9437186850d0e334424484f90f161c6459d829e9aab016c02c87e90f861f946608407076e1e2a57ac6550e662bd26a9c4bd04cd2bd62ec8af514293546193878a99a301dc02e801903a613e438c4af592fe26f42c08a0d091e1e2c342868b15ea1bcc6684d4f8ca6083437386889a9b10643e84d4b87ae0c4c19d4831906201c2485c0b701ae0462481c7570fc122466708364902f2414481480f940a10440f088911286251440b880f1132242c2bc80d706ca0c3c3c183110f1628046a4856f06ae11dc0f2867b14321b3c3374d4980e626f406880cb01e920460f085b100ba01645148811142217943d087ed144a28845838a1911222514407895b1a8b31745008d3f8caa34f6191878a91231e3c57f86db143a2c3c506481194521c3440887ed144a28844488d3d12b6203c4a28aff15f2351450e4d3d8f1207842d889bd12fe2c9432a8143143216bc38f87110f720f541e8489183c226f44bf889090231c340f089bd12fe2044448c78b16760f145f348118e1a10443c48059142a28a40f085b1137a016c4bf8a210fee2c9432a8143143216bc38f871107a20f5420787b91a72256c4fc880f036222f4229470d83c2017402c8d3d11221fa43f687e70bca28a40f085b1137a017402d897f0e1a0f2c1878b3b0646351c500871d0e820fb424487b912be20444498b4506751c364de897f0e1a1c143c58d4716752d7640880b711260cea448cd3d03c21f9c4488b5d079522460f087e7144228942d88323140222443f58a2907da34fc4de897f167607842d887571a8e287438e8aff17fa1ee269fca110f4231744ad8757101e28744a28afe912328941918a0106522814198832f137a25fc59d8789061e07843f38743144234f403a807300b234fc3dd8d49028e0f3c3878757143a093c57f8943128a205c40789131122352c244868b03ca2d1419e4d4b944a288450e86c3012a024402d897f1432085c32486970d2a089424a89fd08ea09f424086f69a9326f44bf8b3b03c2351e27b8b27079216ba69fc9bd12fe2cec3c48743144207842d8805d00b6016451485e50eae13dc50e85af0d862bfc1e48943128a2c9c40b880f0e3a1d04489895b09121ec423a877b18cd34f602d80590f7e34f4191840e9a7b1efc02d8059081e1efc1ea8d3f0fda078469e87e69a870a741e94d3d945216c42e28a110f421ed44af8811121a1e2c69e80cb0ade11dc6a14d458ca628626a1c64714421d5c32a8a1915ce350638f866a9a7f1efc0f0805d00b217943f3878b1a7a050c2d7870f07a534f64de897f164934e60498091072e347a692c77b0d3533d638e8686981b1e8c1f187b4975f12fc5064b7d8f46)) (q (ReplayFast.packedGroup 6 0x224e4a488929c67082c3434e31891a3602717c7350e26143c3424e2d92b62512715c19d079938a658c87c29c4f0a541e5482d905a01c2712c6030fc9388e2df8e2187ea1ed270fc2df05ba0d8a70ec4311c3717c43e94e19817a0fd419d4e1782be0cea70acc970ef120a602b88f7105124d6625878e926724cc49a89009ba7374c3b84e138436384606b83669c1f1bc43cc4e0d8f3e1eca46bc4a70dda235a459c8b300e11ff63fe800c919f23dc4674889892a15f2411c05710462222469c8d3079523364a088cc9c17129c46b4e0985a20b3c1b14e0785360f2a702c3d50795380e05b833a9197255c4654e018eae1f8a6ffc1d3042d37f62d887c69bf7076c0ec83ca9bf31c746fbc6550d0d37d63d085b50f6137ce5f8836692b725744ad87b29be31d5c3f34def8e861f9a6f6c2290ca21a5a6f5c5590c7d37a614e83ca9bcf0c8c1e54de588ee19ba5b6cb6d024521de19888769bc7127c2bb4de18c1a1f9a6efc4771bbb12542a684d69bb71bc43ca4d298e3e3752489cd2912251e6e37a879a9bb31bd43cc4dd789e611d26eac7731ba71ecc6e8cbfb125d373e1e983cb02ce2cca6e6c71d0ef1372e33686710c9611fa6e4c23d06f9245e4a489170d2d371e3698cbc9b8b0c6421483ae9b87090c1c24dc18b9e1f146dfc5ab0b520b1c0b38b7b00c936f60cf8447834615e2222c44700fe1112696cd2d162932be32f8cae89c31dfc3c184e10fa136ee5298abf158a2a3c6dcc303083211426dbc437170d36d6441833896cb178c5b24db38bba177c0324db184ea09cc26f4daf80c2018c2034dad834611226d5c6bd0f1e2f3c34d4da98632369e20983629b4b0c3c3c5493b92761e1a634c03b18d1368e014802d0add3686189831114ed367e22086170fc9366e0f98d9b19fd36766378262905b254c4164d9b97b20ce24bcc69512f219aa6ccc029005a15c26cbc7f70fc1365618983389b2710e41c24d918fd21f826c7c79f0f6136362aa8d8b8e3a35fe181877899271aec335490d929211dc486866a967725fc4de8c9290930f243c5480f92922432386c9491091110e08285cf088513866bf896e8887203c5028a2903c216c42bc80d708862804270870d14121e8c2098d0c8e1b16c40828a0503c215e406b857712fe26f459d846f0b5e0f143868a2d0f3e355620f8d0c89c31384512880f03c215e4221897f137a362c0738d549b1715e404a809100ea01cc02d897f137a017407a80a90ade005c00a85770f16195432d8493042e093c263827d10230e6c3cc4443820a171450a84e1144a07842bc880f00ea01cc4de8d3913f203d462a80af1b1628b43c585af0e161f9c3f088110885362e2bc80af140a363420884291b1628226c6c579015e035c5148a050f9601d4039844b0362362c50483dd0632114c62683649b170f4c3c58d898e2216ba686c3111b063172407c4e1144a078402c897f137a15e42bb8d0d01e2203c06a856f08d22c946aa4cfd8c921b0467e4d87964a1e2a6c2c79f0e3e31ec69b87b091b3252446c480f92fe26f44074d8392be337c1b248a1918e22826c0c6550d0935fe5b7869489c313845104d7d8e220f4a6bcc74519ed1c360f0870d0fc935de0398059198f02cc0a24bbf8e66351a592c97f137a2efa44cc3210f1513860f0897f137a16c46b984e10af203c444c8a1d164a203c5004b258af203c4514897f137a2bfc4a2895d12b630345048b2512330ca43c5489d8e861c5244cc4e103c215e4078857712fe26f42558cc689c335cc51484e103c216c46bb8919143a1e3c2bb84ab128a250c4ae896912b6226432d80d7140a25fc4de8d79145a1e7c3da83d51af62804606831114120d9459d84110796227414e80e7003535ee4bf89bd19261e2a6bcc7570fce10441b28947861e2d5a48cca051aee035c6b98a2909c204140f085b10aee251c516878f128624644b4874311321f9c3f0841106ca0c644088a08923312543478a0500e626f44a2894b12ba24d44ad89190d2a1a743bd86470c92086c11287b1143227f438e8d7918aa1e2a6bcc095012226f403b80e71af20e4c62e8a009af30a0413c86f3041a0804257878b1a8e0cca4a3ca050f3e1d143c78947129225b40704d7783c215e26b9c5cf020934661b28cc18efe1f4244ec073137a03d462a8877815e0f32407c3211aa9138636d8af51419041644e81e10bb228540828a2509c2330450e44e183c228442708a19113a176450a8105144a288443b8a2d0aee12542bc86cf12fe26f43248aff129624d448c86950e861f9c3f087bf101e0ddc68c4d55964a1e2a43bc6cf0f4a17ac6608a1d0c921d1443b4cc18aee129c69d4b8597a61f3a5b0ccf10fa521de3e7896d1292245c5b044b987fa110a082c89d0bb2285427081e1170a041451687e10fca1e5c3c98757143a28843a1841100b601644bf805d1ae61c743e18d5507aa33043308407140221dc21c88bf140a25241888893122e0cec67580b7097135ce50e8a210f261ae43cb8a191ae61bd44fe8d77129224c465e4d778dea27f435c890d122e33fc5008c6519d628126b9ca0d0df60e646824105913a176450a8b8509c20414510496786ca1c1e06b8578820b28442f587a514321c1c1ea8105140a107c613896712d222ec3cb887788a611440d8830313f20e644fe410598ca1e5c3c98a010722) (ReplayFast.packedGroup 6 0x2cba76ac78906fd3b4e05f8805107d3b461c887969d9f04b45914ecd907a2092765c0a30b3d3b26374879291732844009800f002222e2763c3d712d30c0c4b44ec58c921d5c5584ec38626237a760c7a70f522ae275fc84710613af619582489d77192446f4eb9844a304a75bc419184a265a75ac8dd09cd3ace7588e80932f0f5c4cb4eb18f4e1e945464eaf8f4e3a02756c31906c53aae14787169d5315bc234857a9d4f185430b80129d4b14ec2a284dc9d473a24238857a9d43104c1ee84509d3f0a746e74e9d8aa6153c5974e9b94a616045274e99833a051a74bcac50b6a2ae274acacf0dae297a749c2ed05e2078a748c2410d6d3a3e04185411d1b1c6c4be829e9d1715142a084749d1300f401c857a9d0f06c43184e819d023a1620c87d29d0706740a24e81984e29da73fca7d146639f62c18a789cf710a43e94e79951e2a2c73bc583146939d65238ac51ce7160c5554c95959e297c56b8c95151139c62a4861900fe06843b286a30af539be3318e6d864a1e2a735c7a30f3e2a6a734c6610f15399e7338e690b02161c51d4e69953e161451b4e679582290c2c18aa69ccb120426b4e638cba1aba730c6d30dba2b2a72fc3250f16075c1a84e5d8122012a72dcabb0b0a28f272cca7f139a298272ac01903be13e438d4c558cc2198c00d495793ea255c62a87b09b3732e42f2856a997315bc0b9856a937b07842e689bc98f703c41bf4c558f660f8c53485b514cd27d63d087a3151927c6235848513b927b63d18c0d0f621c7c53549e987c61e8c38f89cd18fa1eca4f2c333007200ec1c149e1807a00ec35b49dd8e2625f43a0497783a625da4ecc6dd0f1d2756518839114c1274632a87150d0e077c4bb49cd83e62e724e4c51d0a3e15ca4e2c6bb14ad270653f8391147926f62d085d112fa01924ddc35506a60b0c10949b389ee13bc2d089a7805a15aa4abc957151a1e843d849a38dd21e624cbc313132707cc19c498f882611424c1c655091225fe27b847492fb1c4c15d871a92ef0adc10849698632104c112836312bb31342284957951e16d4546495583e22e5a499c63112661de24a9c3111ca925463608d9a92931aec63d401b9356006a4a0c98f12a524fe4d98950927b267c4a4493b935e250249cc9b7127d249e4cb893c920b262c49d48f7930624e2479c9a7124d23be4d1890491db261c47b48e9932623ca45cc99b11dd0b864bf88ec806f25f44744027804e00da00ec01d117100ae0158cb8810b0b8462a404b804e012a023c027008d01260138048803f0224017801e8027004c042401180220212007c00f0109006e4f4801a92a7273400d495193e2006a4a4c9dd003525064f6801a927f27d400d493d93aa006a49dc9c9003524e64e0801a924f279400d490593c2006a47bc9c5003523ce4e8801a91df276400d48ed937a006a474c9bb003501ee03d801a80f301e400d403d807a006a01dc03b003500de01b801a917325dc00d407d80fa006a01cc0390035015e45c8056801b22e400648b7917222da438c8b910e1207e45c881e80e323dc038480991ee202242ec8f710b9210647b8840904f249c413480b924e202a402c927100920064a0880090cb250443248479282211a41ec941107920764a0881c8f57255c3d548e792ae23ca46ec95711b921fe4ab887e90c7255c431483b92ae20ea42ac95310a9159e4a985669163254c458487d92a621f2434c95310d1210e4a988428f0f25243c348df92ba24ea0e7c95d039d231e4ae88ee914b2574452483592d220d2454c96911d9063e463818e90bf231c4544535920a14d23d5c9550f5521564a887aa8f0f24f43c3483592721e1a419c93f0f0d159e4738566905723a42b3453591be14d20e7c85f039d063e42a818e80e320d40384827906601c202bc82b00ad209641280569017209c02b400d90160032404c80900192016402800c900320040064e2f8d8628844d586b90d96296410686c9154a123c344865713d2196400d80cb0ae21e241ab81750d1a0b1c28f80649b0b1aec6c249798c9225e2586c03316191fe601187f89b5719246d54dc38caa38ba6dbc03d1b6d33fe1958dc298430c8c6104b158d8233fa06fc03101bd0c1604683048367022c0d940bf804202fa2abc7a7162907ee01181fa83ef008c0fb41f9804607e2117c033045d08b6019822c846300cc118449d806a127223fc02508fd010e0478556803f007c0214e578f3e2c42729c79f0fa137fe377879899730adc6ff4c55812a394a43cc03d10f12e1e3758cb88ac300e462a455f812e157a257c03d095d012e01b804a8abb025c2b0455b812e157206ac0970ab500a601480d486170254185430d812a0c320dcc093037106f604981bc808f00dc0234049806e0122249c03d170d03d601c80f4849b00ec12642478076091a184c0950611086601582188377024c0dd424b8076092a127c03b049d092601d8248805b00b424942178056085a109c02b042508560158214842300ac10847f98c92193c328800d03f21fe44a988609cab1e0c18d81f70cd9394e15a83089ca306c42294e4f80c6103a726c4f50b51392e27a87189c93182c2d44e47895a1ada722cd2b0fa1390e25987709c8313d432d87590e2538fe37587988a9713d42a54e3d88d21ad271dc5e70c7d38e602281229c6f1c242d64e358672)))) (q (q (q (ReplayFast.packedGroup 6 0x12fc6e08a0116f629ca7bdca6f0e8a29b27bcc7c50f861cfc5a14f778af2035c0768ca914c13db6326864b0ff9370625f83a51b822b0c50a8b7a91f319547b645f7901a23e42fb4f7583b20a7a7b9c88f18be2f443e985e70af23dc40768a869ee3226c4b58365136e1f4a7b7c87504bd3db639986869ed7104c5444f6986560cb449c4f67848612b47a34f65811202341334f63850a1c52231c46311bd3d861ea8f5f824a0eba7aecc4b114d3afe1b28e1f1d7e037a7adc4770d153d661ea87c49ab7356c5024f578122024c09189f89eab18942294f538cb61c527a8c6ef0f253d3e32a868a9e9b1ccc3e04f4b98c60cea7a4cb191e7f198c14987149deb0f5c0d584529b8312fc1d28dc10f4e28b45bd8ae29b8312fc77a8dc11e7e2b8a7a3c013001e00ea7a2c33b02a20eba79fcadf14ba163479f4f43891e262a7a0c6550e6e1a2a79fca2713de106477587d10fa614cc2f385f11e7e1e3c36586e115aa2c3c5544f3f928a253c62f88a5102a3ba279ec733159d3cee39085530ee13ba6189841907ae3ba279cc83b017d20de0f986d7106e365279bc1710ad93cd60f986709e6725b4798c8931e5b0cec78cc0b70ad93bd625f858d1b8229745718ef50bce1e4c2bc80d71dd63cb456686e315b63c6456a4f2d8f2e0c4c20c899707ae223c62f8b1d117a0d947288a870722291277aca5d1e5a2b3477a8e849e5f2b6c3a28ad49deb25bc6ab8ef49dd725cc40a896b114a25b4449831308320f5c7754ef58f261ae437786e315b62aa456a85550e8a3bd2796ceb714b93ca616c882e9dd30cec1d784511ca2114c04e814f05f202fc41e88309b7f1f146df87c09d0702747744dc1874a173c3e28f290f812dee2e787c50f820b1c6cc8dc11e5605c40328b7b0b5a02ac7414f2b8b9e15b2794c2c71e4f15b40b884069e4b217c4b94f238dc63c8655e8745157d3c7e399868a9d8f1e4c3cb86e307222b5c7638adc87bf0c4c1ef4f1d8e8a155a78dc7930dc62ac45598f198e8a35325f8cbf1132d267e2bd8579095612a430c807f049112fe25f899f157629a452983a5132e0f5c62f88bd1b7526de2f38706933f12fc76089b7133e29245358a7314ce17ac20c87d312da25bc4b98cdf1aae205478c8a710dae3c2278cc7970f261ae478c81b113aa3ab41128a6d1d9229945378303131e0f543e1871d19453c6622b830314dd3c562b288009e1310645b0499f936e12fc76083131e2a3c644cf8aaf0bd610641eb87d312da25cc4498c4b102a0ce4784878e933f1b5c4cf472f8e5e015c4914f199d823c645578acb0bd63a143cb896d12e6224c66f881508320f5c72884511b2a27041298eac9e333b0475b83130bce17ac55a87970af2035c20c899707ae223c62f8b1d117a0d947288a7b072228e278bc58314893c5618989b7097e3b0452a8a510bd610641eb87d312da25ac4b9889319be312c4528815075e0eb47288129025a3c5452d878f0daa1af435c8a4f14ae196c7834f15945e0f5c1898797072211446ca833b14960aa470481ed1db93c4e0768b9e9e23286c4f18b2e9e1f07cc5084f0d8dc22a824dbc4bf136d3c0e2c18a46936f29d452f8acf136e2b843cb899707ae317c45e8ce71df30c0c56e4ce7991e263c52383911511284662c8c5f0cde339c19e49b7959e297c74a899f8f1e251462f8996897f12fc4cf499b81da15e225fc4bf136e17ac4cd8a1118822ada74dc56311bd3346111821f161512fe25f89b7936e28b46208ae2970b0f5c19d44bf897e267e561899f1df126be5c2878e897f334476084bf14ba2b7c4d78ad50d961e3c4a18bd10f9e1d1456d49af9d8226bc74d896d18963bfe3c786dd15b53a6e32987cf0e8631ac4c549af8dca262e2c08aa8897f12fc4c58a01188112fe7608eff1e063a144b68c4b135e368c74d848f097e15ac5b2873f0d1a0b0c3e14e9b9d361b2c3c74f038d723c0c4b68c4b0f1e26be4d78a2518813c0e7608e849dff3b04781841907ae1f4c4b689731126312c40a8eff0ca63c04640878f08a2079412d8689091e3a6a780c3d71e013bfe1eb8a571dfe3c2e6408f0984b61142783cb0f173e31ac2a481a10c313c163448685058a0842781cec10d7210641eb87d312da25cc62588150f1e3c0652d8eef15b13bfe3c78ad29dfb03b41bf43df87be3bee0f783389de3099c13281c10461334676087930f2e1b8c6688ab7158629cc52e8ae315b62b542f58ef10e8a2a1c3e7839112e6291440a83d71def0c0c6474cd19b46334477b8a2d18813bde77b85eb1df328546204ef7942231063998c4116ca1f02668c7930dde1b8c35c8ec119a229d45248a6914de29b45328e850e8a15544b78d571deb0c0c3bb4ec79d8e2a22759c5650ac604ac5854cd19b4633445168ef50f2615ac33e87c099a30c4c6d18ec11d0a25b44498eb319a23bd65b28c418e7e19543e182c305721a2c38a87190912150c6204eb38f2615b42b580b70cfa0cec1ea87c8993b0c4c1d2839114f63acc20c83d712da25cc4498cdf102a32746ca4ef3902a25ca778ce7b085208946708eac9ddf0c0c2284eed8dc61bbc5514eeb86760ebc7288453029e02740bd8ee9826202fc41e88509dcf10a41b24ee58e661a12771c6530dc61aba770c48f15553b7e1818ca29dbb02fc5e088389db7033c2b94ed9891211d276bc42d0856) (ReplayFast.packedGroup 6 0x1862420c84111193f363fa806c9e170f5c7854fcb8b1a3bae3d38eea9f9316ac7e3cfb30ad92dde1958b769f8b0f5464b4e858f4e3a127e1c1290b313f067d985ac9f7f06742d64fbd904e216a7ddc32b1f73198c3c54fb7848a1ada7dac23f06f93ece0b280ab00513ec618983d71ca20ebc7d7c8a511793eb636582250f1e2c7c7564fab87ae0eba70bc3131c2d3e267c483b29f53266c5414fa78dca31aa7d0c7330f8d385e1f08e169f23142c596495786260f8464344bf92962dbc34e406d874a12fc735806d14ea255c5348a670b6a3e44791896a9f2329a46558a6692af01b425f83a51cd629d4534858d1f22255c4b6896b12e6337c5fd88a51e463e9c53085bf0b7a3e82153c3e50f660a9c1d64fa188520c644ff89891f4220841ee8365109a3e946e24fa7902a3b4461e8a309f430f943d9872714dd3c8e5fd8b7c92af01b425f83a51cd629d47c88a691e4629a44ab8a311f3b2df44b2881518793e4e39589549dcf0c647734c3d88323b1a4abced114c210a473d85570bce255c5fd8c3c9f2301b425f83a51cd629d47c8896d12d6312c5fd8b7d0b623e4a7cbc58514613e4e5388f9314923c2436b86e11f2d3e4e52485e70f1e1b2c7c94f9180da29c425f83a51cd629d453485851f213e4e53686e1161e29927c8ca311f222fec7c98e849f2f29ac7c28a649f27179c4cd8a61063210a47b84f9194d22df4791c61d1d093c6e35c86d70d961b845358a6d193a299277cc6cb044a2c843c749578f6a1ec41f283e712ad3b1e1ee8e50987b266c53083191ee12796500800f00260044482495794d217bc2f889ff138e26244ab8b09165a1c9453749d193a21e2a4abc74d14dd01b625f806d12ae297c1f18e97181a259440a895f1896224c5628d95139a07945678c3d15c227947634c3d8f1e160435c86cb155630f456b49e59df2323a4cfc0ed07060dfc195832d133e27924abc06d097e0e94735895714a6294420c8cfc92af01b418984bf07c60e947358957155a106478d888f17c6228c5e88965075e1f4c2c78c0c9e37106478d831307c60e94735833b139a02dc55d8fa112b22f443e88f230f253c6e556831307c60e947358ac1106e2aec78d8c0d1f46223c4518f909e37257c4ac8c4b17a21e3c3e886b90d961b843a186551e353e465e883af0b1e1f4a78dca9f18d62af264ec65318fd30f62478c3c92af01b41d284bf1cd610647a28cfd1332275c5078f911f4e2ad44ab888f17c62f444b28f930fa5255e67e8a0f13ae26647a2831307c60e946ca83df139a079c5578c9d14723e5c3e9896b17f622944ab8c0d075e0eb42858f9c993b33f464e895917a23c6a64eccfd141e275c4cc8f451f2632743cb4fa787c620dc3c78aaf0b021ae43658a9d1562194c7834ee1891e15ba739c16f024533f62da85eb181a014c3e9482f872237fa036c06d14be28ac4da8ac50b1a0c4c25f83e3074a39ac4178f451dc22b847398895111e2f8c5ad8b1d114625941d783ad181a1ecc15385bd1016214c7d2836515123b4467e4fa58306028c0984e739dc22b841d28e6b1e8a0c4c1f1833b139a2b3c7d1895f12b2337c45183af1ce6027452380bf1da220e4544884d06ca060c0984fa387c60c4c19d80b71f4330347bfc5b10ad920be0368a5f158a0c4c25f83e31dc22b84417895f11260cec4e68acf1efe291c739c0b71ce53e6e1b38a889ce715bc2478e72905f297c7708ae107c63034417889516b63dfc67eca470b6233f47394f7f9da23daa67ec56b08ee3e147648acf19fa2b5a7bec6490d8219ba417c5b1105d06160c28f7e9dc30c4c1f18837159e3df44af8893067602dc2c08ee10add3df61f18837159e30342d885811f0a2aaa417c3131e590b5e16b828680db16341d284bf1cd601b45298419142626744ed831307c62ef44af89591126228c5e8833b075e1f443e98c3102a202747be8187105d3e6619d8893114d2ef618983e3181a1ecc2d8850b177a3cc447a88a702aa0eba47ac5c1101623d2036c58d097e0e9473584191f3601b2794c01111d901b64c289fb06260f8c7a28f290fa625b44b5889317f622946ca833b181a0ebc1d682a3038602742de882910162214429806d02613ca67a289c313f60c4c1f185f10bde3e644af89591126228c5e8833b075e0eb43e8809d1e513e6e1d28e6b1f353e7e008893a9f172a147c58a429f37163418983e31e8a3e6c799c31307c630342d88f991e661f4a7cec8291f393d1618983e31e893e767bf888500d93e6e4af89591126228c5e88d9507be0cec1d783ad0fa21f4c0f3809d05b217c4403406d80da0a1a7ccc61d18193d16711895f12b2224c4518f449f2f17bc2f8831307c63e4c4af89591126228c5e8833b075e0eb43e88f9581723ca27c9c5ef0be20c4c1f18c0d0f6616f45de8b2d10522c244908f930fa225b44b58893114a3dfc1d74f9386260f8c16c874d075a1cb4453889313992ef61898bbc9d9b3b3405f4f9186260f8c4a2894317f6317c4528bd1181a388c1d787d30b7a17c47bf4f8f83860a8c1434f8d81da0dfc2bd838306560cb42b5846900753e2e2f3899a9f13079c1434f87891e1a327c2c48f0ad53e0e6ca83df03ce2c8a7c0c4890ad53dfe18983df0676202c04e885302613b1e7638a469efb1d3455f4bbd87be0a9c5de888e9b830a1c1d944bf874a)) (q (ReplayFast.packedGroup 6 0x2f8c62f894f117a3c027fbcbad08321e9c7ff87430e8a3fdc7fe4fff8fa225b44b98c4b102a3c064ec8f009ffb276456989971e362b2a7fdcf0107ae3fe645f88bd1176224c6cac8a517a20f7c6ca82d9875e0b641d64ff7929e3fd640a8f949fe717647c24ff1932e2aba5d6c5e715b20f5c41b8ac906263fc43c7894518be0cec05b8bac9fe32b643658fef961e2b42785c8151e153fb62e28f849fd7179c5874eff9dfe2b7a7f3c7d312d625cc5fd881516fa01b631584528097012c3d687f300d93f362df83e70f693ed61958fb49f37160c5184f4987ca33e639387b2995731d438f8cf9172d230e16982dd04c9012e0258a750f4e29a4524806d074a29cc4618a6f08320c0c7a485e70bd6299c7cd8a650dbe15546558d590fa132ae5378a750e861d14536865b19561e2c27a84f70b0628c44cd84450af202c4075890513ca077c0ed82f50e2a0b041864f9b860615dc24a84a714da1b1c3a287d112da25cc66d881512921a747c18a6b044a27546ff4f4994d210643d387d312e620544b78d5714920c0c4ff89c71312114422b83db07b206ac7a486df0aaa328c3bb871d0e861d343a2874b14da2c2432d8715165a25dc3908a6b0dc61a1a7a4c4190f4e1f4c4b9881514920c0c22b81ab08a20f641ed8f8312de355c4b68cdf183627fc4e3898914ca3d247cd84190d8e29b44d189d5063236641b24f9b8eee154c74e8b2d1036007c1328221044627544d18a6c9e9327fc4e3898914921d343a58f4916123f3c5358b2d0da61c843bc4f838362115a461c04b118629ca7bbc651043e1a5a7a4c7430e8a29b478dc65b0e661b944e84ce78ad6327623588d98a1e00b2461c04b14e229244618a6b0dae2362499c8cb165a07c46e548d9809629d43d38a6908323c243c785e70bd6250c5338b1d0b9e16ac7958f771f65230e0258a7114ea29a4524806d115229c43d38a691f0a173c3dd8a671e3617ac78448a98b022992312c58514d1119e3728c9c809701b402587ad0fe5095659681ab05f22c22025c98714be2b140368ae31f9a2b741eb830311522b142338a5f15ba0c0c1eb804b18be22f4312845880972b142338a5f15ba0c0c1eb83130676365405b8623009622fc66f88d90bce297c2b78477091e15dc2bc8aab092a035c36f84c31cea09544cd8f9a88cf297c56e830307ae119c454cacf03e6265c369889518be302c45e8267131e323c22c8ce7007e2a247a48a4689ff173c2b5446794be2b7418183d708ce317c45e898f191e11646738a89148e06946ff8e5d19a5119e52f8add06060f5c51589f3136a0c4c19d8d95016e079c7958ec1157215b42d887bb009622f445d88c3114a231c40b8467035e04a405d8fc30c620ebc2b1854f082a105c585446787ae36540f38313067628ac4f989b51fce119a025ca2d191e11646738a47034a048c6ff804a88cf0f5c6ca81e703ca0c4c19d8303115220d42cc85970c8e04b423386871f06201435c855309fe20fc4998fe9836202fa7f3c0b713e626d42b285630ade2014247883f1556160c05f4907902a241a7f2c5530a121dc27adc1e51eb53f8e05b85709fc316045554fdf8136037a7dec6530df93e663248ad69b77173c7c24987930e36ea7c4cfbd03653d1618985b10b1e15b41d780b71f313cce449833a830b20a444283e306260612775c7250ee136ee5298a1313b61e9c18983a508320f5c6dd88bf117a22ec44988a517a20f7c6ca83af075a1f4c16ccc310fa2079c0c382d90ffd3a0e5fd889a98fb31f46064cfd98fa0cea0c2cb9d030a3e224c3c98707c61e9c1898cfd0bd617c420c8eeb1e8a3ccc4af89591126228c19d8e83075d3bae3d38f3312ca20547634cfd8f4e106467e8eeb0fa53f765fd8f709fb70bfc3938772867f0084011833e9f533ea45204f53850a1d0c3a68287110a20a47a98a1a9f9f023c74e4fcb92421cb276ec0b71efd2b963718798933f160c552498795ca29741d289870bce17ac52885cf0af216ac2b68199015e3ecc0678144930f2b947e68419130e1e9c1d287d312da25ac4b98893102a3f4c5178fcb14a23b7452583911336267c076857b1b7a3f3a76ec3130f4e0f5c20c88a5075e04b409483ad19ca365419d82d503920a8c76e4fd787221e627b9c8d10939366606b8b9e99571c4c3dd85a895cb2b946cc8cab12da25ac4b98893102a3dca7d8c4191f2b0f5c7774f73914a1e9c189841907ae114c228833b1b2a0ebc1d683df035e0be404e8fd6995736643d38313195610641eb83030fa611442f385eb117e28e42bc8cdf1336035c1b28a7a99571e9c6558ab29b333f5420c87a706261f4c3e88c310bd617c44eb8a0f15660f5c7e98fb10e9a22fc413889310a6255c19d80b902612b962c6841915ca3bac6cc4f49834a334a774c49508e9366651389ef0f4e0c4c3e98c310bce17c42bc80d71b3229144cd8a8706ca3dc47b98b1d114a22ec7744d998f4e1f4c2f88c310fa2289c4f7858d06260f5c7e98fb1117e22f444988a512ae0cec7ca83ac95cb10642c687a715ca3bac3e84ae58b1a1e9c1d287431dd6173c6cc87d30bce16a42d5856d0ad6143c2358fb3019e0314572814500b63d2403c4fbf9f7e16a241ec83d017d3f6634589770e313f5e0f38edc9f8716dc7e14fd592e620547e94ee5891e3b927e9c4191fa30f5c7284fcf8a8a) (ReplayFast.packedGroup 6 0x245466d80250a0e31645fd8931172e1ecc806877102c20abc02b8b350c3e239425d8042896f1d143cf8cab0f9e1aec324871f096e14bc7218931125e203c5fd866b0f6211747b98507119611fa812c38b06f9408e01a90269c871e7c3a28cab0f9e14bc25b80350fa2408c0c686bb0c921c7c8068771105a203447088d51c8619ac5ad89610f62140c30f80429c8714bc22e849c99571d1435d86490f3e1c7c4b6896b12de203c66d8bfb1aae2e5c3358bc518ea32ac3d887b3201a0abc0e0850702c220a44338e5703ed12de3a286bb0c921e7c38f84b70f9e25b44b7880f1aae390c33544b78e8a1e7c81287450d761c7c81484b70ee140a601a87450d7619243cf871f126224bc496880f17f62f445cb866b178a1ec43d987d1055e11f40b09023204f2cb480f50258d76192438f900d126224bc4078bfb0cd61ec423b85b10ad5408e3a286bb0e3e0b6c1688c7512261dca810c19901e9407e297901d831a2c2280dc36505b60d9a801c23d071e09fa7f7c0b9062e0cea7d4c3ed1126203c1a08339017a02e43c183150cda19bc394872b08f22c8a608c56d0ade05d46084e8d8f123a327d1c6d70f1d3d4e2ec863c9e8b004400980389e1317cc6114dc197f6317c7d14cf58dc21e3a5f0c57b0a8a21e25dec54710f1274623b856a939b2f647be4921815200a23ffc9450f1d061e2ec85c5156d042e025810b030a296420c81868ecf3e3c1d641cd91060cea0c3c9c3130a27ec1f187a70626186c3b38a5b039a1ffc4b5900b0fa230c43a1874514ae24844af89591126228c1d683af030e01c44428f8f1739248632d83e30f4e1ecc38e871f14aa1b8c4e841cd930a27ec1f187a7062607343e94767938626144fd83e30f4e0c4c30d89210fa6402c3e88c310ffe25143b3895f12b2224c45183ad075e061c418886515f20ce40e182a303f11d9e1f187a70f661d9c3c7492187c60c4c0e6c96d12d6224c5fd88a5181a1ecc7a483ad075e1c9438f8155105223d443385910f0e07340fc833887bf1b3c52a42d98bf2266a0f3c1c703f10616085804b030a079c16c841907bd217e5f089588fff0f8c3d3831317f6229460687b31e92217c1d7872502aa23d21efc9210ffe0f7a490c313176a317c42ec8bd1f611ffe4f483e30f4e285c3ff8a1b0dc63ec445f88bd0ca6224c5fd8b9d0f66079467a47ff8d8e1d14722900c87bf186c3ff900312c90b660f38419143e279c1f187a70626186c42e895f12b2224c4518bd1173a0f7c16c485d943e26a43ffc3e30f4e30347a28bbc83cf40040f3472d8e3e1de20f3c3e30f4e0c4c4d48a1f08321f4c4b6896b17f6229460687b3054e0ebc0aa850b1052248444989cd0e590616085804b1e12106442e8185144627ac4d683e30f4e0c4c6e085f30bea217c4af89591126228c5e88b9d07be0eb480581e70ffd217e2fa85f307c61e9c1898c0d1e92163c2dc85bb075e2cb442f8b0912e6402a6e0c85d030a0f8c1898ab51b82257c4498e17867602dc78d4dc190ba061451189ad0f4e186c5de433f8e3e1dc20c2c3e30f4e0c4c36e89d9128a252c4a18bfb18be22946ab8bd1181a1ecc7a4833f0672402c70b871d0e4a079c0c283ad0fa21d147a941859c2e0c4c1f1833f0f4e1f348068821030a21f42c78dc090bb2b6450f89a907c61e9c189861b1f5221744478be3114625941d78c0d0b1e2ef242ecad907c620dc564831310b93ea62f38fa917c6253c3c786e10d963fbc5524fa986260f8c19d80b7085220dc56485e71f5215bc247858715493f2e4148fcaa03316e42dd8ed6a02b217c4b249ab8dba27645e18264926b04b409480be90bb0cec05b856d0ade16c42478c0d154a257c37089348217012c42e89ab14ba042c80a501785f6114280ac3d708321e9c18987d312da224c80a4ff98fde17642b986450c8214ec28a8793099e03524d5c85d0f4e0c4c02589ab021627bc5138adb08320f5c7fc410b8bce1fbc2ec8eff0af2405c0858640a02f1fbc2ec8eff0af21904054816b00514056780833aa02715b42b785d72013131c7aec46900593c6e2e2856c9357217402589ab20022b6a4d5d00113553ade0b68bad8c82191429d80d493571fbc3d383a51d6e2b244d58a2116f6310242ec7a70626012c30d8bad14ba27ec4e18a5b14b210641eb885d0fa6402c3e88c310e861d1452b865b201229543998f1b0e2a293c14286db075a3d743c7500987ae0c4c57c894518be229464083ad075e07b40fa900890bb0f5c189896d12d625cc4498c4b114a2054640833b15f20eb41d7845303860a8c0a8817b020607e40d9885d10cd404647080429b2b18143008f46975b2eb43d383131b293fe67fc8f94a01f07cc131500d811e02343bb500b8f4e10ac802c74d0fa1300639e8c009fef3d940f98a169e1705ac32241e1a016024c04b81e10c893c0605b8eff8bb215b25d6c04b175a2b6c8028efe975b3c245d68ff708323c02784cf0920022b62784c7a708323c243e9896d12e6224c785500b8126025c32150078bb21f127fec819003d3fee021805711c93e9e3298fa69b2b3ff46ca900713d6288c20c8ffaa013061c3ff500793b240164a79003902a3ec26cac7a706262b644f38a1f154a10641eb86e10f1e25144a18c5f1b293ff67fe90018f4e10647ca8fff9de61f4a7fec7a715b22a943708f089e03))) (q (q (ReplayFast.packedGroup 6 0x191c0f9866d12222d6c5f1896107da2c443bf833899d7286450e8395071627f437d8a051b8e244c675515f8f2e110c03a80730f8a1f0438087e322be0e2c25c515f88861f143e087930ce61c043f1841114321c741ea807500e601dc4f2906d13fa1bd42b5915d88da442a8adcdfb048d384e3c78943163a251462f8311012a024c0488db50676079405b827d1c26046a8acc09301220e2409051578e6628a28aac0d10ad9454e11b827ca2a319bc3c1833ca29f1cd424387130a8e11d28a6c3230642452e1ee8a76a2931b9c3a04de787fa379a46ccb0311b143564b9881508a13ebe1c090d506fd263e2098319131e3ebc1d65147853a1c6289fc35506a205c489f514586460d448a1c3f907f601928a0c3250cb20d541a886870d1205c428e913f858e019289ec80d12552d1e3318703058a2d1c6e7513b865e0cc44a051398ebe1f9a802c2d1200944de3758bdaa26b1ec43da872507ce2082899c395072e011a898c30313b22f343b9512f8cb21a2a896c51f02ea019278ac5631e2944ae1919056a2530ffc3e15127963210143e25125901e224c813866ea24708ec3584c9b8e52326a890c4a10d69447e5028011001e004c4a0511d961e2e7c0d080f49eab3d5430e87b49eab259440a8f54a2370c941938e88a2331f44618818105a62c226d3ca991b4e2a1a88bc025004619c288ac0cb01a6051a831d0630b5523de4fc80110026003c47b511386220d8a888ca4914da2984537896914c5368e1808b2e9733368c5cc50519b464142829cda320a541566d190549b2b368c6ca4f459b463d12600cda31801416e6d1905a9c53368c7144d859b4636124c0cda3130130466d18c10a06f368c81b4f739b463dca6dfcda31b7d3de66d18f789f1b368c7c64f679b463d9a7a3cda31e8d31066d18c409d3f368c74f407b9b4601ea4decda3137901e66d180788073368c01c407d9b4601f201dcda3007500f66d1803c93c3368c4f04ea39b463a8a5b2cda316c936ce6d18db29b9f368c6e74b439b462d0a5a7cda3169d01966d180649667368c5994b199b462c625a4cda31691443e7ac833aa21b05d40b483cea217147401651098a1e13e2883c2bf061144160b38144a2070ae438c5101856e0a7a87ecda321f943fe0b481469b6b0c446da878ea03b149c80e50fd8e861d144f088f2a1f70d4c1ab839504253a266d18e88a1f3196c35b50f78fd61f0287ac3ed0f712c8e0f881e9164543ce0f68315067931f663e8b9ca117196c3ad908aa1e31ecc3bd866ca1df0fa40fa8340a1db183c2bc50eb895e15fa459c8b30865063e0958417031d43a617e81f104bd439e1eb831312a143962fa87d2a1c703cc1c250e1896e006a26cc54d09b1437e21c87e2a1bb108c59750038dd6400a86dc5a921b3152438950d78eba18443f3418182fe06043e950d585de0922869c30307da3752868c4510f66433e5fd88bc9c5b38b43c750cd84360e12864c2db2191432e0e581c10671432616784509e3f195478f50c787fa0d5a359c65b0d65431618190c38aaa1dda856c0d721593bee1f48efaa1830fa419c82a98552114285fc11b20be15e285ec82510ca07e285dc52f0d2935ae6b588bc92cf250c58e8966a17321b411750b785e6112a85ac29b08760f4a859c3ed083e0c444b689731126337c40a833906c642c612990af87da1142856c1a5023532162098c84a1571f4c61885f6a1530a6c1e950a78f2e1e4c378839aa14b1c7c3dc50a399fa1eca850c2470d61427e2d887b4886310c41b2818b0fa533e61f98cf8a13b10c406d8364915b202c456509b906a250a60ac225182a276284cc4110bce1f9a77ac4171de9425e3d3842d1c35320e3a58c82a12b115c0ac8450a1271fac3f050918e9617bc3e74e1f85f6387c3b9508f83ea0fa419c508d885e387c3e8508b85361c52844c2eb0e35421e20f83629a9b1e9c6a650858f3e3172841c6d703e632ce659878ea103068c0ce83cea0ff21840fb507d87321e5a83dc30304bd41e6112825ea0ef158404084aea0eb1e7c3a28dd49a4b089469250738606263a838c6af20df1ad43ad8246a0db07cc3698303205222fc228506b8246047c0c981baa0d31c7c00d5067906a2562832c1bb0322417c2d550638a8216b2830c75f0fc5417e0cb81baa0bb1cac1f787b8a0b71cdc39a8064a0b30e5c82bc0d106a54156201840500c92e663e187c1080610145cc49818f861f0434381751301414e1ff840116ca019428e87c0a0a32dec2e787c50f820ffc200851d00c94136161904ca09f04ec2d6504d82ce103a825c3cd05720f4a824c31107da2542823c3dd12d141163b88bcd0f1d410e0c8863ea0830834343503f86061b743bb503d87da07cc814503b8c8e40e64e8866aa06f1e2c056832f007940d620f83111b06395a819cdc7206331644974933808624cc471502f87e206b422c502d86ca406c20e882ca0571ecc3d883f107de140c7fd5029901e224c33690278f060ce24d9cf1b0b8a3ecc2d589b30b593dce2ec87c10f8a0b1c7b980650a323fe631e8645032e06e27b9c16d02e23fe2721c439079513f627e847e96572cac3d48a8e9b0b083439b873506a20d540b8806499571e8c5958a8e927b2854008800f127925e61f9872b0f652396326831511bd12de3cf871f0c921aec3a28cab0f9e12dc34a89791b0a) (ReplayFast.packedGroup 6 0x28842f785f104420c0c6e38f3b105a4254660c7231041318620f86490d82089434b891d16de22844b78cc1210d22ae6a489fd11561b4c51048ab9442335c6a489fd020a285418188ab1182355c3bb85551a4122ae6a489fd0606335c63084430f5a281420f8105142a26e4043909508ae11440d583d50f8e1c743b98e45126224b43bd877f0f4e203c66f8bd10cda421c64181f103e608841fb88ab1611335e6a489fd19ae287451086d318c2041450a8a051a9227f468b896d18963e8c5128973102a25bc6ab8443083e2884181916f1946348268bc443140a01d40398105142a040403b8c1d1172345c3bd8c270bce16a42d584f7230a1e2a68bccd7143a28143a1844302023d6468b91870f4e34f45044d1798c228842218a051a9227f420f80750f9601cc225810100ee279408581f3141246bc8ad87151a2e1f1a8adc9fd14421b4c1818105142a040403a871d0f7a19b48ad8c590d6224bc3748ca3141946be3e087c50e3a0f548364f59940a041463084431a9227f420f87cb144a1b5c3c7894f102a28843fa83031eb211428c3c07300ea01dc0828a15183a461c45c51ab80e601d403b8105142a307445c841f2226421c500877f230d335e3a28a2098c328a469a807300ea01dc0828a15140a28a48d588b9235e1e7c6a489fd083e040451086d3088639143a18cd70e2a13dc8d391b118c2309a8d8c30312d625bc4b98bfb1aae20546c78d7f0c5a115a722ce451b8d35ee27b8d7aa35f199402d805d0e81461e61385e7230d46b611289169a93352451051ab8b6a30740298d8ea3530254048828303a20a028d3c07300b2469c00a829d0289469e03a805b05c2050c14f4c1d8bd630728d1c46f095d35265028d49144a2be44a18b1d17a2107c8d18d19136e1f528d1c105142a34ec08087430e8a28743768c6a9a9319946a451998e9a1dda6a4d19908860254048807500b601742b5856d005a0064234857b1a6635243cc8217233b1bac1278278a333110c080805918761bd43cc83990ada00a48c7c0ad0f1545fe38e8b369af3056c2294af5816e0cec0f0c0d1140104160828af503c2463c3f8410595ea28a48cc8a0907ba1e8c0f08105012e024c3f6863f145a179c20c8d79140a39ec18c896d12e6224c66f8815234e0d9407f84529af3466450481e10fda28b420c8093020a025c31f85e714422bd451483dd0f4635e44fe830322fd35e60f08a21170e0e3c50e8e0f1af146668ce8093020a025c31f85e715ea28a43cf919900ea01cc03b856d016e1f3c4b6889322f228148d181011a7935e66bc8a18a34f01dc03a807313f234e44f281051ab646962b683111c05468e4f291a187da467e188833aa33b463c51651998e86024c08280970c7e04042fc91990f15466e2dd85b9165946660828af5020201dc02e8e55066215ac17089f1891227c28cbc29f232b1d9438a41058b8a04126d1c2fb1b45464e39383010ee53af61bf8ebd0705464610d9112a31f025c04984430c0618fa8c6cba10895462e3a6842f1ca5462636f8b9580822e528c3c1010b561e2c1918d76a30b02cc6bb832f05c145ee3d183dd0f6538ee1f784508a4f149c299877095eb025c049917b03c21fbc3f58a251c762bd28c1c4f70b512bee3738afa9a2334442285181860611628bfd0d50fa5215e42b81b295eb28b40808af5083e1064502917d923228228bdc5c902092bd6516917b143228848be896d18962bd28bec10100ea01cc03b87d30faa1e9c3d287430e66282445c87150b923e841e08c0495eb34745068af50f1d45ee8bd8a20992f0ff464b517b88861b3c04b809300ea01cc03b863f0bf222e43d2878f12862f4461387d3140a10645049179865245de080878aa2eb11c42575173855a11428b8c7eb0f8945be38e876b0f8e0f542284101888645ac236856d0cc60b8405481010af545b61c2826f06fd040632a8a1900ee01d403984430ada45ac236866305c2032c4f286470202289432d8a1d0d7a11dc3c7894518b219bc0f989fd00b6085c02e9163012a024424a84c71b56086c13e516b888615aa8b4c14307a1459e66c8a24a0770fb419d4d7580ea01cc03b860d0c0622e42da8a149a271c7c689866a99ef205477b41018cb60174221856b08da19540168a19144215b405b84770202191c04b809100ea01cc03b8a1d0d76198c17080cb13ca459c516903b19ee25b4407889319b645444a481f31ae9459e3f48a290e3e0fb4335891116b62f8c4b0833b0efe2c4a6bac4951ae945968678452a2c318642bc4d798fde1fb451484b7145933de6bc87cf0f4e33dc504503b812e024c03a807300ee179c31f8a150aee15e42f58471117216ac33180af05c133de331866105c21e2403a807300ee1f3c3ea87a5082222e40a18d7d0b5933ae0a185ac820319540808a2d0f2e1e4c35c844300ea01cc03b805d143228846bc8cf714521f143e083d50e3a196c3308ceb13ca15ac2b6903b005a02dc48886f517c633244fe4cf7820228b45108a19096e33da8afccdd0fa104060808a209a272d6c4b087b0820319548af8a2903c228543cb87930d72286438f916114020e541cb838b13fa27e450283031a261ba450e8ceb044a1d0c3f184111f0622fc45d8b1d18360da40808264a2c328648af8a290f261ae4221805d22c227f437a856b22c711b401651618e3e)) (q (ReplayFast.packedGroup 6 0x110c1fe83230f8e1c745cb8d0ea2cf12e42218d750f060c443368c9714010786048809504de09e40f28a251aea1e3c4a18b1d128a317c04b89f901260d9406b8119016e0cf40f04819944a09bc6ba878f12862c744a28c5f012e27e404a80930122104c18c836306ca086c06b82790232079464081e084df28946ba84b90f1e250c58e894518be2884221809713f2024c048807500e601dc1378a091032281418c841306c60d9406b916713fa0e4c4f283d7067602dc08d5167940a253c40a894b1aae041450a89b9010e25ec839830304420f541ec83db19121f1c74e8d8a9033025c4fc807500e601dc1c4838d13ca265c4fe426f944a35d42848a2d0f1e252c6058a21012e27e403a807300ee09bc5028389071a0ca421c89e513fa07cc181825f043603b41c2426f874a28946ba850909721e3c4a788151296302c6ab8a210886025c4fc8105142a26e4043826f14020e4c1fe89fd0f8e0c0c38e87790ee6328c29485531912459c8be882d044a206400f8264a2cf12e45108303129e20544a58c0b0f5a35d4043897b08360884228909521d222b645683f698cf319c26b426f862228946ba878f128a317c221809713f209bc1ea8e1395ea15b2137c4b906b60cd41ce8311144a35d43c78943163a252c6ab894518b22884221809713f2041450a89b912f61f1c38e8e1f22ce086c13791131c2610741f483eb089e3f3c3bc51678972110c3e38509145a1c742218d75020215ac2b684770cd6192450e87570d6e12ac81b44b9897204143fb4f57812e3d5c4fc510f81a215c2824c29d0e2935d66ba8a248973289425c8d758d9e288225cca25012e27e425c8d751eaf110c8aa4d75945234d403a807300ee27941f6878f128a31645fd8c5f162243d43bd877f0b6219ac19d84771fc5225e5ad88968973289425c8a0d00ee01d40398d7513ca3d5c4fe81f30886016c02c87c507aa36d45029179080d3d5e03b807500e635d44f28443012e27e47ab838d140a0c443c7894518be15b403b807500e6279422180b7221d3d5e6ba84431eae4124221810100b601643e28919080d456611a837ca09302dc03b807500e6279450283110f1e251462f910e9eaf025c7ab5025812602440914d759442110c04b89f90f821f1438e83d51aea40944fe4ca9882632a2812c3930126034471c4d758a1228b43c783031296253c6ab88151a2112e60829166812f409425c8a291a6a14245168105142a025c5ad8585144a110c4b08583141a15ac3c9856d0f2e131c2bb857b1aea183469987b122f227d26d2c71f209112e60828a150b0a28946d284b9144136968128105142a025c2c28a251222110c3e283d517c601d4039807713ca36940f9915913f936960808da50671456604b891117c640943cb838f234a2812812c509145a041450a90250fd24562812c09716b625844888be300ea01cc03b8a290886288438f902513ca2c4c1f6877f1e59409608090250f15025e04b8a20a04b041450a81b106460c845048a050f460f7420991650f6535ee0808d7a8f37114c22c82d10609025e04b8a1d0d761e6c514871f0c9219ac22189d0934f0e543cb479b812e287435d8509145a110c8128a250fd21f0425c871d012e287407b807500e601dc4f28b15172e27f40f287970f36199404a809100b2017413e86f50ada269c014479b84de1e4a25cc105142a06c42848a2d08861fa43e087c507aa1c7404b8a1d0d7601d403983fd1412319450284b908261f8c22987431182355c6e3877113fa15541ca879b1419456e1888366812f025c8128a24812f456c5068665088614245168101012e024403a805b00ba1ba43c984df09ba1fa424087410eae1c543588f75206e15b28d3c7e90f25461e1908b56a30b19340e0866ca2fb26e4043913da27a1d528b7c07500e601dc190832913ca265c504515b820a160c50a51598b0a2892812c1050b0a28527acc7511ca60b6c68b4e458a9e1d2c8224d8798b219aa690c36717aa098a4d3c017134d2bf600b80289157346c3e8450991562bf42844cd798be0d0257ec44306b6041450a81011ab6160c506856b0902361a284cafd1156041450a8a2519ae28743a2858513f203b42844cef820a285403a807300ee179c2f588b91a4216aa397c2ad05661162284c6bd0f1e251462f8c590c92024c048808700ea01cc4bd8077023604848ac80b7071a279487789fd03e6420c7be83410a120fac1f6872e99af28944558ca1820a28542c2858113f23c4c5064b8785560c1257ec8ab19ae1ae4332805b1c8a2bf45128b87143a1b044fe838f194246a410b4b8795fa28945c38cef13fa1b645064afd8d72040436b86bd0daa27f450e8afd1419391635c80950122391451286d70d7a27f450e838718a5391635c80e29a4313dc8d34d178c921a5a66bccd7083228248bc88aa99af335c5128d21143a1924455835b1ab6345c4b6897319b6205434b821b22f2041450a87cb00ea01cc50484491fa628046afc3212049335e455810119ad348645581011a4227f45c38a2519af1e3c4a18bd119ad35260e882129a4322ac68b896d18963e8c51288ab020a285468b8973102a0d6c51083031abd345e0808cd79a9a45f2455c105142a26e4043897b140a107c6a489fd0886335c6308a1d1156289436b8fa31296250c4a78d5717a22c7440a87d52356) (ReplayFast.packedGroup 6 0x261a274c66109d131ee1968c7a9a7701640b280649267023c49941858f960612591c023164530563658c1482170cd408542a78f460a9a4c3c7cb130d33460198cd089d313a48a749f188da27c269cc7891ca934d64d28f109a670e947574d2f8f463f32692c7a31e91343e3d48fc292ab1b044aa4d058a923a3a284c7a30a1133be3608f9299b3023c80e4ca18f4a3c22634c035203d30d632f8e9097131e9c73d4b258f4e3712516c663228d28a63ab90f889fb117c27e4a258652390a50cc6571db128561748f74941b14fc8d146798cf245720e9c1d3220127f6057902093f3150438d49b980b20044007801311e512e661a844380b2003c009801113c10b8602c8c68820b00447a3410184221a2a049c30318be22f4647408786320d9a02cc44300b228340498f85143101de2148eac80e70e5c6ff405d87da330a02dc41f044a444a02cc05d020a021c0398d730f821fd43e38093143245ac2448105142a040402d80590b0615b44fc80c51a720b842038075865e1e2a039c093143201745168087020a285403a807300ee28a43f9879f0b02160c51289f91ab6110c5d58d391372107c5c489e513fa42cc3e9405d812628648b58489010e12e45128ca100ee12c443c81010f162c94221807700ba15b42bd8577015a34cc30682e10f2e1f6472a4ca1a2d6040403a805b0eae2c0c38a8b5703be0b84198829e97d302e419e4bafa00a46625c4c10100ea01dc51687650e2a33bc3894b3b8082099a043c093010e286257ac32908720df250ec32101da0e241c04a09802a00a2043c71d010e455a502c7a307c6428a500c3dd20e502461cb8798810f041450a8093143202445128d61141a021c68289b9812628644bdc6f104dd02460828a1501222e2204ac5ef184502464dc808701262864048820105c20314500409180ee01d40398a0913ca25ec50e8105142a021c0498a19012a024459d8a0505061bcc69d4a05812628641c68baf140a1e3c1f68311128a317c57a4b3b810e2806812838d140a01dc03a80731412279418883ed1402257c2218f30940301dc03a807314122794500856c941326e404380931432083459d8a0916db0344510c39306a928260828b89142926e604989b9143128062d890f492f7024c50c897b137312248b5498387da34ba4bdc08712f60b840808443231e15b24bdc09314321b9c04a80910402454a284c3e30f6512e60828cd888e715b4054857884df0e643cc408793fa021c1378a250dba2882137c9fd010e024c50c8d61141a1b7c5104097883e444a043c097144a021c50e8105142a27f42398a050f1e252c5b7894517f601d4039807709721ecc3d885b10b6a22e4080878b04de024c50c8331065e3e0417044b981262864080807500e601dc3d087a31a4a1e2c45c8a09092a0cc4197898305c111ce08084730f1601d4039807706520c8450489e507c638b2043c097144a32840434473812628643d18d671411021e0438a2d0eae01d408080931432041450a878b08e6025c51286b10dca34ea239c1db048d09be5048d7707c616b46bd8a00810f025c5128a05020a28543c7894317a225145fd89b9010e25ec3cf8d8f1c3a1ecc2de85bf144239148c58b0907de2cb208cc21b17d1025e0828a15012628646b08a0d13fa3414510807700ea01cc69c89e5012628646b08a0d0886041450a855507da35fc498892f11262fec588877f1c25024e8bb844304de12e41a380930e3a1f1c69a8a288127024c137832509720d2423989fd064628245028509145a046404b89f911d61fa45148a2107ba45ec40cd0cf20e512e604b89f9023209bc1cb902484df09bc08c84430a1228b43f487c507aa1f0438e807700ea01cc4f28093061e199402d8059080e0cbc1db821708e627f44a88e01143909be5148d3500ee01d403989e501260c3c332805b07da09bc504832f042e11cc4fe81f3067222544498b5b12be288436990f088e7046404b89f9012a024403a8399233a0a0a137c3ed01260c3c08c809713f20254048807522f6257c4498997067227f40f28399050609e437581db049d024e08c809713f2199404a809100ea01cc02d807707220c84194832b13ca282410b809306f209e44fe916f1126257c76881190a1228b43f48a29144207863d18b128127025c4fc80930122048208cc26f012e27e404980910246289403b807500e63d5c4f28119140a35d43c7894518be040405b878b061e0ca4239833a823309bc25c866500b604640f084110826282440c8a0107fa379c19183511217074c1094819823227f4512826f1aea1e3c4a28c5f012e27e40498091062207cc5b641e1823227f4512826f1aea1e3c4a18b1d128a317c04b89f90126024403a807300ee3d5c4f2831103e60d94485833c823312e4512826f1aea1e3c4a18b1d128a316440c8a0903c2086c08c836322260c3c8b38a0103ca0ff41a841199032282413784b9023228041fe83231a1e0d4208cc4b9083a106c0f0821b144a09bc6ba878f12862c744a58d57128a317c5108443012e27e40828a151372024c048808712f60c441b380d7023202dc877833b07aa0fac2278e9d1c29078640c8a0904de28946ba878f128a31643328095012201d4039805b00ee09e40f2916703c2104468789e5042e00ac6da832f1c09343e0f28a251aea12e43c7894518b2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x495a932c75b0eb239ea931c865104949866058264a4bf185c07986ad0afd497627b91b49b930c841c38dc8a4b706a459752598606375292bc4ab095a003c01e52558486197c00887611c8d494e1908387244d47f68fe84430d4215fa928c2451ece15fa927c6dd14ad486e1ee8ec7243622f2926c28104fe0af4184524b8eba1f9a924c321070e38b2923c065092215aa922c06102d6035431f52438cbe197401c524197f637d291fc6ed0d6548f68e1856ca477081c1aa5239848a10fc1be52378ec21d8c73d523588ee344a919c20f227e1a2a918cea70afd48be21c87e6a33317fc8cc4f9183820b541518f90a45b076c0ea827ca4570c9c1928938a45303341a95227847a0e02912c56d0ad605c428e8064a2a716ac2d4813b09de0192129c3ed2192114419c90c104a63e46117915303f10ab61f6879f117e257c4b690af08a6395c62e82ad2232056c7c8522388a2318c19c522187220e3c0234e2787fe389a8b8c5d922e1487e37a838f0f3148766448fcea4372fec5e452198a1e1c628cdc3031f0544d63d483dd08322df48bd845308a216e42dd82b3165a446280cc7a9128a250c5fd8bd12016466c80c874b0be61f3a80cc42d1a4a1ea480c882d2269466e4a18bd1201625145fd8d250f521f4c61885f5105a2c248cd91349783104c5e052178532004290ac5d921ed484e1e8819b028d48461e583d1087a051a907c7c7241b1004905c3ff00c948263e287c108023002903c3511a020d5a8b9c29d03c5315e3e88c3118ad0ace159917285530abc1545205863608748435203828e01940cd83ff05220f2a900cb190f8d2f262c689f5179147fe062856c968f2d1c52a86cb158d2d1e35e86d714ad016602c8b46a25b0164896513380b244ca89fc059227d451602c9144a28301648a04b9980b22e62828c05920a1414e02c9052a0ab016482a4d9580b236527a2c0591e89300602c8c00a0b7016482d4e2980b238a26c2c0591b09260602c8980982301646084f7380b23dca6dfc0591b7d3de602c8f7896f701645bd4f6780b23d9a620c05918813a7e02c8e9e80230164008400f80b2003a009c05900253a9e02c8ea696cb01645b24db780b236da6d9c0591b65373e02c8dce968701645a1404780b2011a024c0590091124e02c849280cb01640324b3380b22cca58cc05916312d2602c8b48a1ff0f441e5819b21fd47f602c8105001e004c008803d0d6547ee32486bd0cd5334e1c68cd2a3f301642e885cd00c947de06891f582de15b284dc31321362bfa8f9c2c3042d47261948beb0c0603c407987e70aee151c73d91c905da0f4c0b38146a3e30e3477e51ef858a0d5a7cfc05900263e7a8f6c7e31ae60e128f5c059041a4104344851d227d47a620f8adca3cf2e6c58e91a323cb1e0c1b351e394fa089455e51e18c82190c28b80d497832f043c7514380b2450a8efc2c323bb05d420651db858e0b141ac51d9a19e45ea8ebc4131781475602c8b190e293ca602c80131e51474e6e88770a3a3150c2d78bcb0b52473e0b48e9ca39b15e48e5c0a901e9472621d83cb05da1f9a715c1a31c5536766ce8f7ca38f0894360864903e619bc4848911163a0d745f1836304be113c19c51c58f121ad473182f1048d470e02c85d70bb601921ecc3031f0629141cb86d308a20f5451389ef136208941ec912b15310f663248c8908a2425475683d9113e355c5b7869b0d2e14c43a48fcf16121de43908b2ca38317342d651bf883e1f528ded1bb15c61e8455c51bb8f3e1e9455b51b995b61e7c56e4cb38d9e32ca8dbc059001e004c74451b58e321c4c176829ea3670164008800f002623a28d5c059224e46ac2018b64a3631c4c8d88716908b20ec42251b18cc646be175829ea357016489385e31c5146a602c85d30baa4154714512780b2449c3e051a580b2123c7c286850d1232e428f82c500c9468e11286cd0d35467629f846f09f1466602c84ef00ca172c09a85aaa31f1bac3584ba78dda2e9a8bec0f1070945e61008e92a2ef1d8c3f34e9d83323a728b7c16b037145ae17982eb0e29166609d83d087530ea42cc51678c0245762518576a2af153c3b8515390d221828a7c225045207da8a3c3ef060211424a9c821104a20b443289531c3d2f064a7881512862c744a288a517f61e8c1ee831916fa45ec6928ead075e0eb42858155104243240e48bc0a203150438950f181de01e2877c96b0aad4186214831906d540963ad875f14da29d4810c4b714dd407e0d58fcea03b3534029917a9f9b08dc13f4fc380b213dc277813b028601945a3807a9f2745ec0298e849eeb09040f14f578f3e309a7a4ca63063229827a3d0670f613cc654a8a91149a2a4c6d28a769e232a440f98a4c9cb339645254f0994c60f748884ed98b5e16a40b481449d5f2a5438f8a909d3b02bc0a24d7580b21f946ba87e09d2329845188a631d1f104c7634e7b80b2003c7a24e458c92391272ac6491925391634a86c10d76296229bc5470e25143629b850d0ab5390e07585789c5b08e41be4e15837606f40b58045023d384e0b8840e9c0b265c6318f949b8b10fc8304c178c2a305a6bdc0590022004c007893e9aef20547284d75833e124a6b9c2f1020935860798578820b01640824d5b80b2185c7538011001e447c01d803907090616128818482171f2c0854987866a) (ReplayFast.packedGroup 6 0x34168b582950e2a1c6427a876496ab067c73d43b787860edc164444d91b24cd433a916b26d23414999856923f22d546de844c96ab1bc48b5935911321e2c7258f6916aa0cb4474810b13c9341600c89271a0a068c009533391b24cd433a916b0b8a47e499981a31c964c62999d369266a19d48b588d9091e15a48fc936f266611340cf819526e61b9c87553739cba046c733536fa2d64d647259316a6d34cd433a88d926de4da29b8cf0914e54dbe2d087df0e254db654b8c0d14e14dae3c58e6f064e01e29b4d3350cea45ac46c878b124e47e42bc819f0162392c01c4927802e13dc493536780962a6a9b2c5cb00c94d8e0b9817506ad4cce0409332a6c30e1c98f535f83c601ea9aec389263d4d6e2a48012a6b33eec9ac4e4b852600443318e4aa6b3067c0cd8079065a02d297bc3d725ed4d5e05a8078a6ab1e8c3248d129f5b2a645438ad515be3eb452e535396fa2a4299ac8d90a3640249a981a30b42182c99a8e7b0af54d4e46c851b268340242bb53338106113297bca99150e2b5456d896914b92d56195832d00f9249e2d781690336051246cd2f711b24d0433a916b09124c242478b5526a64cc403e892726661b8c3b2871507862eca5aad3530fbe2d5438a53538b560f145d952199f420ffc20083b9243201929a6c03d17954d0e8a18356a6834c2446c934d26824bdc9a1848126623a229a1d309266232749a1854900263a229a0d30911b24bdc179843526824d0c64e84c723fe15b49a8d1cb0af54d3e9728adca69b236497b934ba3064d265b39347807200f42be53458dd21d929a1c717078e16b29a0c2f3160601ea46cc8d9261219d48b5934108914cce0079332a6834c24306931a9c9b393400748d9a6124c6c46c92f726124c62996d16323694c6e98d85aa91b34bdc17993351606236403d84c726594cfe54b8ae114e23a14189933d9e6625b299dd3370f1e25144a18c5f17a21f4c3bf87a726730cec531533795362b5c56e8a7515fe0c4c0e6530d95962b8456f930d15a54cd61798eab23614cce03e893b0b0217e449e5331801e1504675532fa196094a996c56d015215ea995c78f15c1340e1938d02a6531e3c97dca9715c24bec52d5323a6462a62993ca930e8a2a52992ca9915c64c8e52e818514e54c8654b8a7106260eba7d5c3131f552ede5db8990a63f0c841aa531d9e22298a98dd2f10ad94c6630591b6a62f15e42bb8e7b01e212a401e5315952a28145374c3d95222b3c55d8a3d187a3a12989c39306a54c46007801aa61f059c74e52f181564bc2986c4b715b14c2e030806308194c1e1f68a6aa5ef4bdc984930700214c260d1819b0b554c1e331916aa60b1fcc3cb53038b0a291a61ecef318794c0619782ef052f0a5c0f152ff887610f400852fd9cd61e9c54c52fb830a29c297cca5f15ae2b8477c8a88a5ef198c27a871324da16a297ad2f300962a62979c04b15362a4454984b715294bc60b28144a1b3150486c4aeb86262baa977c6b703b61e2a976ca5715263e5453652eb957a2a4c5368fd1147d478e8f18a52a5d3131c2bb52e7959a2b5452e8a8714e6471e18891c6a5cb297c5678ad714ea369454452e38cbe1e2a970cef323354b7e3fa87c0a5bb466c40a8910a5b70c4477c52d98802019287ed0fd0e8a196c47952d786463eca96ac50311e94b4e09d817107a14b4638e87b0a1c343844774599a2861662967c19f03320f4a966c2ef08954b2e2e8856ca593048c7078e5c979f1af468b8427979e1e3a212c425084e2c22963c6530af615e42a29174a58b18143009271802249c2961c5150a361912863c323218d385e7a685cf15c20f542b5848f15561fd436d878f128a317c70b4f4d8b9e3d32960cd6916254afe28f851114594af63c58325064e00f293dc653046e49ea95dc6530d5e1adc3738246a5731bb495bc65b0eae31aa95ac327064a4a22959caef01a215b428d8b6520aa4ac61048358a55f15dc2bc84ad255b03ac73d48b5916a10ca80fd01f08ad4aae35b86b30ca61bfa954c6530dce1ac2767c1291d9d48fe253923ea54b185c95252a7961e2e7c30b86151cf54a9630a8104a50b0cb41958e88a4d3110430487e6a4ab194c37291a4a3db433c7ca4ea3a3fa185c30a8ea30fba1f647a28d5b0f12110a7a2c6170c2a3d1412291ed0f120cac94486b6a3db09141c292850aea30d27a2c32d001e09148be4ea3a3fa185430b8ea301e20cb4007843f23d93a8e8fe86150c2e1d5c3f1843f24aa3d147518442a3fb49a48fe92a4a4d3005493492a7087e110492b52a7a4d20cb43f386ad22f947f68fe87e7250e33fc944857ea3fb10fc22087db24aa495c8fe807d0cba4a2c1bd86b6a3fb3d148fe52a58fca1f842209287092615f2951d015075d4a861958078a53f22343cd529d83620fb4589879aa53708e41c252998ade32e4014529781da266c1c692959d4e4a4e11c8382a52318cc2b5528f8c0e424a946d1c30ada4914014528b802612a49185289895600f2943c0f3246d4a16871838522fa48dc941d24324f200e2871c44121c54a0693286b0a4ff0fb4229527d871a397408d4afb8ca62bea93dc6e70d6949e625586b6a4ef2e7c0789242a4eb03cc9325273961e14ec7325271801e004c49c526f83424992936c54903460bcc008526b85520bf4133526981e215fa933c4ad0022)) (q (ReplayFast.packedGroup 6 0x436e27a90da9c934e2c27a8e48a7174cf443d848d0d72333c37993dd27be0a7c340867525d2179c9f6936700964c9c9c553eda6d60d441ab83a1019a030c032801d051e4d7a9f5d21726bd4f7699e87f127b94d467408a2b27cd333e9a8933d10f619d43738ccf27b54d469a8933d10f60edc248856d270a13d450693b30b5615ec9ad8371270d4ece9d992f0a7d30c841c38350a6a3123c43d530f8bf24c3a14fd35110f619d435c8409053e39049b5878aa7cf39ac74089b515364f8c56e536b864a0c9c9b593e0a7cb01945c6c0d324790a7e2049351267a21ec34086750d720a7c192832726d601f49f0429f88124c2c9ef8b8d053d4f8e5e08a88853f4414831829ea7c301ec00e530f8b564c3c2be53df81024ecc30785aaa7bb17e47d653dba7aa1e2a9ecd3d30bfe4ecc2d553d7898e4e829eacf6906560cb4474810b12094f4e27a85fb0b510a7e9af921705720a7a9afc7151ae64d7c3b2535190f61024667840906424cf443d86810cea4f4c37e9361270a05c406584f5081a0ae49a89194a7a7102419084c7270d4cf63068b17267a1f1c1db85ab1be2059c74e92e9267d4f3e024839f04f146068c08a5685af0ecc16b83aea75f04d4032533da67a184c2d583b710f606646f88081091e4cfe2578bcaa67b4cf42fe85ab25e23c6a01bc00f02724eac032401d9f3e00448d98d7b223e006c00e803717814cf61db87f7267718343f2429f80f60a7a99cca9714b62b4c56c904715094cde93181f6a2db104c5415043860629526a0c319150928562218c3513c121ee50a85cf10f63efc64e84cf0f824ebc3fa85ff208616aa0e6c1cd0f1d21ee50a85cf076e1ae49e78d410f8e4c6c1ea85e70bf63c6c05b938502e213bc0329055057221ec37c933f272247549c9878922da368499b8a9715c229c499e8d32a66f4ce499d933708324c9a99fc743267e4ce699b878f135e25143bf87a718be4ce29e4c663272521ee50a85cf0f8e4f3c98d8f1b270a13bc82a85fb07aa21ec9e4800f002246cc4f28f9f1e5220dc47753d18bf216a29e7ca150b9e1f0498d860d0fe94f361d089baa7134f2c27793910e2a0a3c9c453cb8e260bb438c53c98cb61d6c9c88715051e4e242b653bb8b8a4c6a8cbca910aae29fa6a0c5c50bfa24f42d584cf0c7e064498d4a15a776183c50a887b0dee4eec9d78d41261940967cc874515062e2454a4f9995262e245404d4190f6182c87084c70916179c23b86b91f3215b48fc85a1051e3aac38c87430c8e1e3c9e3894518b235027ccc60b21c240948cb8f98a1c3003c8704f998bce0a3c38a87430f1e251462c93c7159e3e646a053c7a5fa26ba870cd7b137200448709270a6a30a3c9e1807aa04b465c03280cf01a6032481251978cc64e52812c0b7232e01ec812832b26a140969c38da12049465e0089196a04b01ec9c88e9303ca1e3c4a28c5f067a29cc8128a6aa78b1d7c75553c38466078a9e0c33b14dd4ef600793bca77f4e4403d53bd9af626e400888ef00361c7c8fd53bb942a21ec97486f6a7732b0c2c28a44a76f07f40f153b59532353457153b380fe1d949c053838b5213d42b6931b27064ec603f8764a75f285443d937b0ded4eb654a8c0d14dd4eae3af828f0e294ea609f8078a6ab2a5c5658adf15a64d5456c52a1865a4a8243dc6ed1c82196c64e802d127a1c4c8e080610eb6067443d4a158dfe1be4263865b1c8215dc5cf860f1cf6499438a86b7051e28529d3cb050a114e963b1823b0d6d4e8e1048350a74317e42bb539f94fe12dc541539d85720d5a9cdc50f270a3caa9ccc41f14ed4e5e07780b4a72b15ec9c9c0a91d114e4633192170e294e3e33182930e314e369c2856ca70304d409f938100c94e2e0258a9715322a6c73589ae99bb33746a6538980ca0a7c064807aa70f15ec3c580f10cc600e29c2c5a926e616b29c1c5ab263634ec05593819e7e01e29bfd2f106ad4df647988ed11d224ec4a084131df14dee26393349e93104c5434da19b423d229bcc1f314954dce0ce92f0a6b7182c307857b18f639ec7da8e88a6872a2c2c08a8ea5bb2a642148a869f5b133c31e4e4b88322a4249ecc9d005a146c2d448f788322a6246cc1f314e521ee00781448a972a6454384131f5911367488a68876f11349ad83b7089a23642a586750d021b8c37891f9268634122a5c8d90a360edc22684770d72402401685c50ba215a42e791f909a6133c37a86e9052a152c682866326e61c5c17993450a9221ec03e454b882210ec21e854b0376392c4dc800f127a39ec6bd8f29003623bc08d871f0c9219ac96e88f6a68710ec9a143b7889a4d6c1db536985d60b94164535b88da11ac38c916b16060f1c2d781a326b54d6614a8718876f113446c91f926b20edc9b486750dce34129b4c8d926b2146c226900926d135065678add1a822b8a9b4d1f926d20bcc75593738b4215da1dbc8d923f211349b98681091e1bf4845830b076e2eca9bbc78b26eb0cc41978e88a6e711349ac93730df2196c845844b0f160cc41978078a6e70ca49b986750f154dce1948b570df14be65448a7506224be29abc7890cc64d5a9b4d36908964dbe0cf81a30af94da621b85770c164c660089318a6b323642e785c5089a10f43fb860d266a124c3f0454b8c221d742a5534386160edc3c553358c1a15da999c3232685) (ReplayFast.packedGroup 6 0x507c9985423927623cc00d8939127e50863a291c6a32b0cc41de807b232937ee7d08dfb0c1a43f62f388ed0b4e0f3419890fc9bf70cbc14e8dfb03c5038607085aca81f483486d860d11da169ca078d43865e350aa0fc1a1016950763098331028642d4998535fa83600741db847716ce16a42d591532832143c27a8141052a5074804935f07960cbc49d807b11e6507c00d535f852a05045b38b7905864cd49af866320c9507e9de8b7596ea2bfaa0ec01d22a60a545b383b7283a0f2c1979346a83b00745bc8bb284eb08d41be827503c5506e00e83b71c82422ca0d832f053a00440a083d2a837196c00e94091d11506600e9153282f0ffc3e3540f8bce43f4a04c3310f1543f649d801b127224fc87e91c6a80715142a486b6a7bf0cbc9d9c65f052e0904008539b8522078a46cc8d914b94e0e8f48a82a6f7107c540535b89224cca8f6cc9d27a12f2e01c8bcb20c90a5e14b8010a38f1e7c4d750e1945a01f4476c71327961d92070c3c10e3100761db8477003a47b407088ed0b9e1f043e387910fde0f548708daf201200b437a86e927064d6c888804b1522293454991c714ed438647685cf0f8e4e6c82a48ed81c200749bd80e111da500a832c07b00fa01e487048ed803a1bd48f6906501c24bd48f69065003a03849d985b10dea1fcc6329047267a11dc35c93df11d94cf656a8acd15b629745438c3d8e8a3182476d04725fa3a044b58bfb0fe623ac4768647187a344c99e5405896e2a429efc5e725d14ece2b684c71cde4e52823d04715c5419600e80e10b8a3c6c83286e927654f6e122837ca0cb3c6c07085c520ca4ece64e9384a0cb4ecc00e86f5099e3c6c07085c523da0edc9ef93db019205ac322863f0f2217ec2ff90e100f63ed483253dba3da038400e86f527664f7c97e848b099e3c6c2e283b727064f649e985e721c24f6c740940f12da337ca048f30a7b750149ed8fb50f1250469c98faea7bf2b3c54d8ae315ae2b7452f89bd14e94ece78d80cb01c2171424591ed27b24f4c737807b21c141966d0940f28223cc2070d1ed003a19d437186f10dde397407085cf1e9a1f1c248878b0f221fbc1ea9055061e15b40b880ad21b601948328e8900524ecc090832b1e7e16ac06b911127be1d0c2f39417149a2a4c53b8225237e107c6709112a82f10646a6896d12e6505666f88151932501e5418f9514954f7e54d8ad715ba297c4b48a8881c3007437886e30cea47b49ef940701c1503e6d08a9915aa2b6c52e8a8725ba08943a2940ea82739dc5475411821629bc5368a4914c208943a28429281f338c2ab40e18b8a1bc4371940f26e24d9c97e810b149a2a645498a9514ee1d1485980e0a81f1bc49ed54078b8a1fcc63288eca7bf501c248801d0dde1bc4371867523da4f7aa06ca6d149225a453053dfa1b612bc9ed856d27be4e842bd878b0fe61584a05c10f0f2d50260858a6d14924fd45304d27a796436c6935407803a19d437188990de223b2823ca9b15ae2b7452f9047151123b66a88e6f11d950163c883911ff147b600e91ed0dc64dee3749402a3db47b49bd94029e633cc45315403993a00b428d938ca8032b1c52b899714d927360f989cd132d0f662098cdf117e0f62741ce8316f94ffe52a904714fd4c7e190838b263e1e2c9fdc1d7137547b600e83b70dde4fba665c413150123b647688e9003625044799047127d26f638f90e690f716b47df8cc6803b00742e7801d10f619d466586e7137a4fec56c8ae1152e296c56f85b108324fdc9b691ed14e14fee4de887b1996007433a86e70b621ae49fd93f7a2361e2a4dec87b1996007433a83b71be21d5c4de53b58fee3802665d3f7003a332c5698ae115b21d1456f8a970b624ed29feca0d0aed4ed65be80531a99332e9fb801d0b6221ec34086750d72123c37e856923f2332c3c7894512862fec5e893f915322b8c56a8adb27131d146a64ccba6c24e2497e911b06ae0ae43c78c4b12be25b438a8ccb0e864ed29fdc78f128a2fec99293f99cd61ed41ee8a9b210a298a9fbc3b710f6123c9f753f5844a36a29f9c7b507ba317453153efa66a37842a384aea7db0f741f68a62a67b2df454a4e179de6353200ec87b267a007433a93ed0dce385c52d8ad915c22a5c3d387c707aa0c0c9f893ef1509385e9f6887b0dce4cf400e86750d721f1c1ea849120aa385c9f88c38a7df41cc4c788bb050a2f4438a87431a9930e67b5878f129e20549f78c3914994fc6942878aa7df042c6dc8a489c2f2a6c56e8a750626385a61ccc3914ed4fb643d933d003a1f043e393ef0cea436c25793eca7df131c9f6d30f0fe94f9e1be810f07094f8e0ad8458a7c315e49c5c545095d4e26570936b945626d454d8add27c62b8a9a8d16f0c813dae54a810b14dd39260578038999f3dac54d429f88322a4a00ec6b910f619d4340933d053e333c00e86e71c821b9424880d51c914ca608593889c933924994932525f6250c7358bd126d64e2c2f39350a6d739ac0258a07151e298c54d8a7727ce0fb420f8f549c934dac903401da67a333c14f887b0d0219d435c8e490dfa124486d801ca713155c530401da7be12bc9c4936b003a02c42bd401d866600740ef81db27220b9c16493cf00ca4f76067856ca7134f74007856d279603249c480650e1e0b9c16453dda7d64f829c5c7f10c79))) (q (q (ReplayFast.packedGroup 6 0x272c32a871d0e4a50d4345820f040e46d44a084ef013201940a688252046200432786948a5f2a645498a95149a29dc3a28c150f1e1e0c4a5894316de2f4458e852e91d3227442f86fd041a19547a0868b1276416a44ec67f25fa1ae432a889d09621bcc9928ba511d2465402548e98d724bf43798f6b10be2a4c3a293c70bce1e3c4a28bfb09622e9432a88e8974b3dac6d0878f1296250c5b78bd1163a14bc0858f7b265114be4e78a071526293453b8745182a08948c584310f9e193c34e852f1749227644e917f90be19543c5832b065a3a24a1a8cb920b53cbe62f8bfb0a1245fc5ce48e98f160cac19688e9230650d42d892d0913b19fc35c91c71b42195497e878f0832250c5e887d11ef63cbc4a28bfb18960f8c284871d1139471e33f8da10d7219fc531878f128a317c97e8a93152a1d144d785e70dfa195442f91c70d163d0439a91f916ce49c669d8570a38f0794105833d23f23f8a74ec5a90b5e172c74e51958bf215dc3c5849f27a924ee069942e914f1954345878b12ee07541968b2712752276453896d075a1f44142889ca2d30f8c18983aca1fb161c52250e18b0e28d2682c1ad165d33ae2e2915490bf19f4a0e467f8b4e19cc33f873520b633ac48c885e99d704ec191914326c638dc1e8485f8b4e416c39b867d0e3a33ac379885f029a1c7435c878f128a252c4a18bfb18be355c5e885d11a0a438451589b513e62b8c52f92f914ea2a2456e830307da330c6bf841d08361dcc0f785290a062cba682cd051b1e2a1c20f942499d71c74675885f95a62b645708adf14e21d14570879f1092217c72b4ceb8d721c74675856aa1c343642f39152a1b33d3c8dc879f15aa2a1c3a291be9e9f1f4c3e793830e8a4dea675c78f128a2fec2d885c719d6341657190f514e933ae3c7894517f6363c56a8aa915b62b0c3a28555208921264248ae096cf47e42d545a7803a169c32a868b286a2d9c5a18fa1080201942778ceb21c12d9e32a82c31a0a46547d04905886e10d400848ed866245a22d3c01d0d7219547a7890511da50d449c8b6721b2169c8b581a324e1241648290d90b4e45ac0d18f9e9e9f19541978a2d053a50c427784f50e2a08140328765027645ac6a14905a86a2d9c49d48ed9a7e195435c890521b223b42d084f70b4e45ac0d189b92662004400d8745238d169e86c88ed09ee169c2d084ef1a86507c87e4905803a1ae47a7894b120a2dbc3bd91b90f3e2b543a2869704361954a1a8b6721c224fc27784f5065e0a749b281e29e9f1ae43c749058caa00744a18bd11e9e50d45b38905127e438456a8adb053a0814277874522a601943e884112219241600e8f4f128a2fec32a943516ce438448284ef09ea0a749b2c2050e2a454c032876522d644325b3c33102864ecc5b385af1a0a45ac27784f500ca4d940074905803a50d4482807d00f61d9438a829522a616c462e543589ee11d438994338a8e23b2a18ca2d053a078c27a871505e21d922c5c58b0fa150be8fc8570a85b127c23a53b382864ecc5b343b792ee0edc10851c78bce471c6bd5365833e4d927cfc00f1f3d50ae8fc9152a6cb05cc05a513b865244ea703d16b1c0d171e2e39364a1d7004c73d90eaa85317142b55427841e4ccaa12cad514ba2b7c54392db14e50ede16183ce81c3004c0a085ae803b038428d801d20120edc2bb401d8cea12249bb801ca8470fb453853eb8832333a5bcd33306460adc5bc4f499e922a628cad359052a169427a93eb209646541e7541d81c20edc28d934101c247e41db8675091e122400e93fd26b12dc65b893f4a837296456d8ac9152a29bc0f98c7ca8330bb417486b6a6ff40f44af43b7876e11b407085a127964dfa9f5c32f05220f4a1dbc0e1076e0074a1188f30b464ece1e9829523f14dfe305860f00254d7e2fd85ff00254d26882937ea68b142c3d940e181c211b423583c0a417104c54850658f8e12149054b79a2860f2a424c41f15091f266138a7e87833efc86d93cb002503863e4801d076e21240708b670b5216ac8a9941916f205041e082c320ca1f9c385878aa0cb13d400e90650cc64ecc9f5506589ea01ec5e587150cea4192070c849003a0edca1180e108020ffc032850f1bf733ac74440e1909218341db801d284637ec9a28ceb01c2419632d9064a68b37ec1db801d28461f242a08d7d193a1ba48ca878a9bf70edc00e94230f9219d437190db232a2eca424c01d076e37a43e3884926912f2e3b293450dc63272424c60d10910f261e4871890930edc00e8de90f922f2c6fd8ceb0b5a419432d88490e3137ee2d38c9d079a1ba4198906497970edc00e8de90f9219d43718d270b4e0f34479c3311d111f26a0d801d076e11dc35c935f1bf6508c37b84c70f922f2c6be8ceb0b5a3efc49d807b11e6006c03e83c115fe1c5c4a2876518b21f643e093bc97970384287920d2846507ca0e8bca8f93506c6fd86f7098e0edc00e935f28461f246be87c719d62f2a3e4d41b1bf61bdc26383b7003a4d7ca1190db284a33ac47687130fb21f245e55425a83637ec37b84c7076e00749af94230b4e1f1c1e683311795508e51685a71a8535f63c485a71af937a61978de8a81f050c7444dfba6be506c00e83b70d7219d434090db1bf60384287940ea83f03842d38d4321b6179c8ca83d3052a0a6c03281712846) (ReplayFast.packedGroup 6 0x252c62c8d5716de319e3b8854d0d7219243a28c3918cd514e35c8a6f0f1e25144a188a517a24804a108a950f4e10641eb83131d0a0ebc2f3812517c9508602f91a98bf2454a71bc5cf04e932fe39d8085060e475438c85430ec9166609d8e370b3115662ac8cbe99d709d404c86f719d61fd48d4541f8ab6135a8d4d1a9224d50764be942a84eb09d456e8099159e2b8c38f8ad70c924c3435c941d14ea2bfc1f6894518b22fec61c8b1121ea1dfc2d88fe30399507613a90dd158a0264986930301321be41c9941ca3b7476c8fc541da2aa0344577941d23f14f5e2d89154a6d7507c55e52c1957e1614520529f896e2afa267c63f099e50a286ec0990dee33ae9eb942884eb026498686f70df21ae4675827515922b1c56687450f3e26bc3a28abb159a277c50b89a10f1e25144a5894317f6355c5e891931ca6108483088838e4a16f46c742758d7209d45688ad5157a220c3c7879f0e3e25144a18bfb17a246546c787cf21221f4c2de85bf0e9a108c69a4883957a2b544d289e314361e3c38f894512962fec6ab91951b1e187c2de87710e9a418213ac64921ba2b6c3a28aff128a252c4a18c5916de2f4461c89492712125444190d90faa1044194942d27663a24331829d04e9437635c84b70f3e287c4d489e7157e4a7c537878f128a252c4a18c4b26d62fec71d8b6f17a20ab461191951c463d6486e529f8d721e3c25b8649128a31642c28c3915de29027d6c66303c533ae3f88099261a1bdc37c86b91f5a179c67592c10d724a7c564942115994a7e30d82510d721634324929f15b6514c57f529f896e1e7c50f89a913ce29bc3c789af128a253c625874f0ea22fec71d8815055a465494f4ceb8b8a33ac78d856b01a6133c7fc4fad8b8a3eb4a1452c195a22b1c56a8a6d0f3e4b029c4cadb27122a62a3ac16b02da0d4aa39cde3223551c62c08ac4a8df028405f546d993e3172a35d155260550768ed941ca8d3125463b539b865e4e6aa33c32f07a12f663378bd91985519617583cc851b0a341e5546399ae2512a30cb430b42168ca2fc3ff052a4d643c483d0a8bb0f5c228545b951e0c4c534545982b61e6a8acc32b22b1515e7428a62a7a317149e88c9d2851515632486b90f1e514e4a28c59187250a294fc79f07da317421188f500e2056c94f54519a2e0b6c3e841b5836a4bc21f2c72b07ca3832938d1f916ce16a42779270a4bb0064330925ca89f07f414982c8a89b198427b897c9443030c510544b96fa2a4aa24c4ef1459511e277817300c95116014856c8b330c8c2cc8064a887007427f53b382860cc49d98c0907a6183c14d800e9d3f198c1978e9ea8830604318543f86624ecaa1ece6f268d50ee0d58630a87333bc5829194a86f1e3c4a28bfb162150b633084f7285950c68fc942f81a615b2a0fc585147d4f567348e88a78f4cc4547536d803a50a29b5c9451296250c5fd8e3b16de2f448ca8f5920c14d962c289f6a663161451a53298116023422b52f980962a42794c00f1e514b662928694a5a3471c71392d8a4b341543e35233a2860c8c8e3c3cd079604ec7bc51958e560fbc706497f8cc225fa8bfc4cb0aed41863cf85ef0be22c2459685bf07e21ed2811c2230ea2345a7fac50b0cd53de614a80649af3253c40a894517f60fc46bc87b49c772fec62c872923f6141c6c74d85806a00cc34d4cf39686454a65fc4ef0a410bf617e8e3a98731ae423b8cf32839242e15b890a974b06440b1c1630371250624a88838bce15da2d3c0f1093e00f20aac063246502660aa8ae115ae026442f8add0caa1ccc2d3868b1536079444e8a7515fe220c640489d928230e20aac09910be055432a87330d162e945698ad90e8a32fc52d8a9715b21ccc44e8d4d083225044b98ff514e12e9642f80990e6619543458155174a32fe100820b236a2d0c7d087c10fea13bc0328167168630125d2c85f01321ccc32a868b02aa1ae45d24c39841e2d0c7d04ba58e66195444e83d5058625041088cbf1871250616187330caa081c82a84ef236924ee6a68a6283070c647d58c990306028c586489d8f8e3de42e487f48cff2a0c7778a4a82ab026439985a6813345fc04c867f15c21ae49b5409990be055449d80990642227204cc0990caa2b4c56c87450cfe2a5c56f885f14e23534797896a9277055432a80990cfe2a5c085889914e123a61ee925882ab02645698ad90e8a19fc54b8adf25fa217c35c8a850852155c4b6896b19b62fec4528ded11d2055410686550d161c748bd4155952e2b7c56c8a23135a29c49b68d250caa142457591690a161c740aa82850e2a1c6441484f5110a1d94165828691d302645428ad315b21d1435c867f152e155c4b68cdb19be296c112906110261a7244ec387041a19546c2868a8a5f039401c452786421a2c1aa86570cb2504204cc099113a031e32a88988133227433f92fd10be1ae447484b10de614bc3c792fd12862f4404c8ad515b63c74543409992862f4404c90250f9a031c54187451501031e3a180c720b61cdc49d40c78632250c58e8945114a1954a1a868b0e2a1c4c1078207050a074c27783b500f601940928327018e02d406b8ee68133250c5e8894b16de355c4a28bfb0aae1f443e78a4b139626345018a83150210ac7ed8f77013238346c787710a4e0f9c2818ed681332a045418a03131a)) (q (ReplayFast.packedGroup 6 0x257c7064de1802e03d26dfc577141a229a6c4c5cf1b7d229e2d491cf0b5d02ce1ee8cbd1ba21eda01bcf5f10be02cc54b8ad915a6195401b87330d16227453883d71b12296c4b488a71509362632a87330d1651f41008b43236a13bc83c403780ae02cc01b875d0ebe3e7c0598adf1ebe015c6c487e50fee4cd462d80f303324ce42d786f3141900de0598adf1ebe195454b80571bc2460c58b85ab0b523fec09284ef150a4a8c38e80369bc33d7c059865500ae1f846f087f70b8e1cdca4093ab1f3d4d568c193a90b553d7e7af80b326aa015c3af875d1f3e173c9ec4037a70200dc7cf537d90fa3e3a9aad37d26a92d4e5a989dca6ab02cc5658ad915be1c7c54b805726aa2c5c2d581251ff62a14951c3190f460f748bd841325453fee6cb92691ff61f9a9aac0b30d7216c49aa84772852520a694c2fb0e9234a2a49c73f040a1a2aa48c20f0d15523e54a8cbd1499522e568947f95064fd452c4e378b9e38da882c43f0fcd37866c48de089e3020400b84f1028a16ba83ccfa10b560b0c0b380648b972a4c54a8a4d060641e2059d47f0b96522c2d585a90e161c0c3c587c701664f648824ff58af23fd4a46c0ef1cf5201e2288453059a05ec403548b8b9e172a7fad42d268d141e2838ff4a91329ac3248a6ca8ff4df42e5547b87ae29ba9bec5cf0b564c6c8c185a9026a13bc58c9380a4e317148d4517f90b206ca2e5c0570b961d7c9388f5f0caa522c37e948d2911172e02b92711ebe1954a45948d0b961f9ca3d854a8b97015c9388f5f0caa522c42f86b90fce10448bf947f0e3a172ca4791830f1616ac18780b31cde0c849be548f8f1e25144a78bfb102a45ec54a8a4d14c60fb4777548d8eba13d4a4085c70b5146662e391990b51522e02b92711ebe217ca3e86f30b8e460c9e984af266949c67af92712906015c3af875d2913217c32a942d0af21e2c73d819901de00e42d781d50e061a2a83cca4d20f229daa43c2b7164d5216a1685790f1615bc65c911b1cf603ac0588028a4e33d7c42f86fd28fa49c201bd391006e01eaa41cd9700ad520627a897ca8ff416c8bf547d84163d028e8d1d10fc94dae1eb81cc9ebf4dac7af8056a3a30bcc6c485790926474473d547ba4d210fc6bd547996660ae420654779342285c5648a91178229faa2ac195033e0482a0ec7b10f6a0f7475753d98b564db60cc8578a55b4ab42bc5069801e004483488ee96a713bc5a9536b8dee1fdc267c5c5099e2f92987c94b15fd133e9dd8191099d4c0e21e943f00f145a63d19168a35316ac2b8819b25e138de71b85aaa2ff19548b5871503a61a2a86ec4f528393d8e1ee87a317f622948bd83ad0e3a3d8a7fdc43f1f3d3f96008801311dd3e5e21f87e29ebf4cd43068d750af136263068d889d8710ec74f807a988f04c462383049c6f4bc42b84d89833e15e21e0c66109ee0f02675c1431b1223b21a2c3451cd1156658e8368859f18343f0427581ce00e20dbd34701ce15e202bc05721ba2b145708275036e2c642ea93dd2605058e5b78d570e92345c1678772814f0a544048b27127102669c2857080af015c04c86f704ea2b2c0538162836f510c13a4163958e2b243a28acb0fea2bfc4a18bd11a9a2a4469685d325bd029e5648ac70b921d1457f894317a2353454880a70e7646a2053c5c9003a1564907405780ae2b4c675827501321be412881b702c629c456c87f5014e34b658c85d5178b2d243e241b780ae2b4c56c8ceb04ea026437c8251036e1cec53885f919e6029e54b83d7014d06de13a85c900ae2b4c56c8ceb01321be412886f7003a15643e383d5241a029a02bc05719d606dc9b58f1b1f6617e45f240578d72026437b84b104ea33ac0db81630e3a2c640a68e371d861e3c3a28945129634b462c8d5716de2f145cb91fb201a1dc47f2894903ea153c02b845d11aa1272761d455036e4b02696c745128a252c62c8d5716de2f145cb91fb201a1dc44a481f50a0234b271bca6f18ce1ae4a1484d328ed34b62928ffa92af255c596416381321bdc13a8e37036e4b7c00e942d0ab217e49ec85ab02c645fc31f4c679f2e29a2404c29511d9174e2e9920d0f8517ee17481d9049d11960a1807c85ab1e9c76141b799d609d404c86f904a21bdc7af8ad315b217ec1ea81b70fea029c5a48c66814f1d143248a7113d626b454b87a708320c4c6a6896d12d6224c66d8787114a31d44a4846526420eb405381c905aa20244378885045a3e3c6614c67a41a174c3e041b78e8a011435c85c918ce1c743de8b19169206dc0b88a970c8a048c3d3854d071a34b45424c678b921d1400e8559241a2a5c6a6896d19b64c3a2fdcf5f04ea17ec3fa8c67163217543e24c678f8609d22fdcad915a61d1404c86f70df2011413a86b90b924db438e8b190e7617ec54b8d4d12da25bc4078cdb1aae319a2fdc1b70276454c0bb85fb0bfe03047cf829b07a20cbc2d684f700f54db613a85c90f8d3d7e13a8e371ebe4db479b8b18a6db4db43fa8e370f8209d2a29c2c3057e09e29b6c27526da51e458c530f92921254987542189de48327afce3704ea3d7c3fa87c49ebf38dc67582750d72514c90081b70f8e1c74a10947b14da0a7c54983d706261e9c3c781cd128a02dc4528f5f02ed51ee04c86f70df2011435c9477a8ee1e3aa3cc0cf1e3551de3a286b9128a) (ReplayFast.packedGroup 6 0x2d2e74480f51695541e20f83111fb954161978fb8aa07257c62e550187da2e2aa75c5770af22834a7544dd89ba136c28a855aa917522c54a54ff94fe4fd452a54fd949a2a446308a76a9f7107c1b254f990c207e2812d0251a664e643ea51418de20e548a054f5a9ea2e82a7bca8b218a2932a7ac2e1181d53ce082924ca9e3528c5688a570dbe2a8a6edc38f1bb54c66305860f263138b619484351c5953be3e38521241953b6105868c8bab17545a18c011c6553ae4fe85aea9d30b0c10c54e78f5a1e7c68d90d885030b9c14054e5858e103a5fcc0ed17f1538e1618e06a9c30b841c05461807200ec1c04d47865e0cc474484f71a8e2c643dd904e9a8f0f04a308d4699c7338c3e854df99fa1ed2a6ed0cf191d536e21c9158a6070c744004ceb828633aca6d85aea31b3b0c00892ff260520264858213058623b22ccc32307fa16644048e27007601ec03c8039231916665a182610e721662a6dc4ef2285536632a8323040e45caa6bc323228645141a9820f019a019289dc68b003a1a1a861c6c52185447e76190d7260626e26c9c105002639ec88f913b1b2553561f68ef6a9a31554a6854d386520df2a68cda30eed533e1c78e0ea99b184c819c43d0fc932de1948cb69a5b40cc58a45d39a5a174aa65c2fb0ee5174e2e987c0a99310f498148ef91de4c0c7f28ec39d860cc40a190b4a60705046a1930291df10ec97f843d002623ba981c07f0c26038498154c78dea09ba070c4f701c13b0e3af829b1d861984a62c4f70e35530e4498ed2a9831f4c3e784110e863a7aa5fd39f150d52f63d187a715c54506106914129770a0c13f82e3049d52e67d28b24a96f0e5470753a98436357a949c6bb2752371a0bbc38d252504e609c8176a96b1fa476854b38732376a769ccc3067607b4769545f802e006419953bd8a32156a9abc4171f554cd639181f5172d480e38f920281671e8c059521b874a486a90cc7332431052e00a814a9ee71fbc7b945278cea149a7a2c43f1e89261e30d898680b30cbc02c52b38e76517a912c66126ad45f61c992b29e9b44b49124c6d865a45f2620cf4d1881110e3ab82cf0cb6380463687e10c2e110a977c7570fda1f842fe865b0c0e1f8c0d1844385c21adc22182eb0e3645ac289919c92a7445c4a952038da64cd2499d117126540ae047902a9e67107c799511980264ef22ccc59900c9372e04691188cef445c6e54027804e19da474c7a311d1052e901814a9b3b1b046ce51318da644c2792c7a71e4934a635d8d288a4f194c29341638d76058a5e5c54317953d163b18f44a593197c977524582e649128f3cdff25913f0e3848fc29ab718546ad4f59844a479a02cc29d00b1194635e8f58830b0cd40c242278ca2089a834c01320d1408e360902296f3018c5bc4297865e0a5a939c4a324e52fbe3d28beea4fb49f408e51c5803247128e4c439239128161898a0499330c4464c54b18ba24f72761c75f1d85249e493918295d71e8c5755225858e4892658c65f196145e632c91789ecf09147b353eb874a4faaa57c5f92905524e32c9492a58b180c962523b864a48ea97ec7cb25f944262359108a25b0b1c89654ad965a208458482270ff552ae045808d08b1089e3a482270d2d43263a490c90d2d52a63a38b08a0cf419c9f954a78fde1e4a44ec6550e6622743434f25883235347928faa89b311dc01f849509b1169e2bc85a70aed52964268130a82b45ec4af941512c9528ea5186cd0d8a2962a51caa50d8e293a8a0c207228152864bb8b26a93f1d0c3bb548586ba24da267d3cb099d33765718adb293233744a454838af215dc3f68d74a90302445374f3386323ccaa02c7ed0f254ffe321863d02de06e60c981b8a757259440a8e8ea53f2b0c55d8abd253e2b12799c2ad19be3262656cf330559133e0e98718806f00dc2678cad0fd247446c852eda5da318ca0052f983e6488a5f8ca59152a2b445648a6f17e251fa7faca6b1b8e2922656c037290600dc2678ff525f21fbc2e48cad0f820b1c203816d0c814be601b948127fe3fd497c93670096293453b93ab187a52729ffc57901e2229c2bb846f1f7600f29d5c04b15254bd6535810b159d3fd69ff8ff49f6b0c0c911495d92ba444a267c0372906501401b85790aee133c7da8dbf1b421bd4974915d093e15ac2b7939326e247e405b866325ee521479893ab0e3a2812267c037280a36fc37a84cf25e9060e2098182a5ef4bdc54c48ef801e23ba7dac0371b7e15e407880f30aee128c24f8d751cf64d1c3c8843f1f694ff69fe85a8a93b3dac56e549b85de093aa4ccadb0e8a2b8aa4bcac90e8a2b3a9d8c0812761525628f87409e83083c7a0541f8cb239b272fc3251cbe1e2c0ee9452a7ff520401b5197a7fe2a4233bc03d00fa507a339d197159d149e33b86730a4d4c460089310a80b00dca0294838dde36faa02c03729023fd401b940529031bd46df5405806e1bec2bc857728e6127c6ba878b0f22198c9ecd39313753fd637d80370aee127c25194730af24ba47fd8e6f0f16229c7fa824b27261c2c388844505ea0c3415e82bf06ad2dc65b88ce8a753244c67451d3a3a61ec28e7d1cf15353f960078fe4a66b0c0c45f893112be32246e38d7f214a41743a483f11f9d473ea028a949b7f36fc2bc4ffb871639bc190931f0f163ebc33093929ebf)))) (q (q (q (ReplayFast.packedGroup 6 0x1b0c3648aa4a637218c58453158cb2081434352718d7a1b2455050538d86414a8edcc0100ca1f1c1618686a3530e4c8f550538db62a8a493d0530f890386070860d124e46a42e291d0a35337c432d8b170b5646a40cd8f632aad249e3068df101c2249c49e927123b54bb66458a86a3eb2b34539908314b9476e6f891a923a31d5c3f083770b9e1fda8cbc6db1541463e3688acaa23f2b6c3678acca1d72b6c65e8a5c9ec719f400e4d898fd63622794cda914f927867d58a988c231b5436b8a4e8ba70fb40e6450d84764aa21bbc50d06ee183458743778a1a52bc30685790aee12b42558d750fd2184432d875716ae37c4187911b01623a242088dbd06ee0b84aab93910e1603d48c786e30f224c6c38e8e5d024616c405b85d3137b360c56d45d3a62a1ae42e989bd21d63ca45318a490aaa3d8cab946118a1a03865ab87570cb65414761833108ca278430880e08d6708ec35950eb94fa26f453450dd835e114a794ca79137a2992702c32326660fe415b83d0937b0c441f689bc9b270cac971450d8a1a18346c98fbb0b4d364e30685770a1a36fc21c891908e24fba6c1ca5d159a2a647028a7299fb07cc1eb83132445184e5348a310b062992308c6110c26004a286c50d0c1a15e4a908ec32a0a119473d4cab87da548a4f2cad129e235fc52b49bd99fa43d2477c80f18511196308875d09ea43742d7866108c91c2e0dd816b23e9174e53e8a7914c229fc52585550e3e40f44988d7e8a1b174c3f4860d006e143407b903b0f320e649b892f70af236fc087856f091e26f2286c60d006e174c3f487ed0b1a15e46df80d713fa229c2d58b670b620a84834850d15322b6c5618a87148a0c6420981b106ca337c45f919b190a29745ed8a728a1b15e406b850d14fa2a3c65583190826360ca0e450d8af2035c2868c3b13ca257c4ac896511de26e440788a3102a02dc2b784770e162a4c54a8eaf1caa2a42385c44d0e16364c79484130e3e29fa6c9c3ed24fe45a457581af100f070c04e88068e1729047478a828a1b14343cc80470736137ca3984770f16191c38587e70822364c875877f0f4626444e78a9314ee2a44526836519be480a875d0eb14ae2b1c3698d12a1d7465c35d8d12a0d319548d24f2988262a0453f86491e513f1e5b391f91f8d324e00b8019066639a2140d4f31ae60a02183c28f060e0bd24decda117e23cc43d183dd137a104c976919712d2192438f8b13130a270c951941512be028c407878720d2118464949bd950229fc4de8a4aa1af03142b7506987ba1e8c28490a32546257c0a894c2a0774554068839723b60e5c577801d0f313ca68bd895f12ca23bc4078815016e15bc23b8c93147a3a3c53f4d9394822a0c55f8a952916313474745d3a3a23b0ca6685d316a218343f0875d21d527969a993ad0e3e56224dccda112be259444988152b061132477cda112be25944498815207611322e9d33b11de47442e989b90fc21d744f249b98c222792477d1d12a0a3b0c2e994cd06461e2c7348bb30c8e26e43f190d7223e1d0c6c98d7b001e3ca447790692526006a4dcc2cf0e8626e28e8c60d23a21f82ac5cc9d0cf21c5aac4d17b21ea298a33ccc9d0cf21c6a489c9132189561ea008a92a0a3414427f558589124a62ac1c3ed067156062448f04a2471d6c891557f95162a5436f8a4caafb552c237954caaf71d6c38d44f18b5e16a40b484f0aaf32aa4abbcf17158555d61cb89a2aae724bc6bf5475a8ea06ea8bbc43b22ed55c666f8c8a9a371e7c68d87ceaadf107c543556d812e29caab5c5450a921abaab4c32f25c5559e3da871f260d0b8e17382e30d61559617482ed0d61558e3198792aac32b7452f8dc7159d1316262863e9c9f0184727555fa1661f42aaec4f50eb2243a148c29107a1556e7778a5eaab31fcc3c95557aa9a0b8424986b0807700ec01e86b4aaab12b42bb555386062572aa8ca6b062229faaa7c73b0f8d553635a8d730d5d12e63ac84b8aa97150c29f86aea5ff1ac42a386b493731d7421e843b25fe364c0098fe5001e26e46bd8f290036192438f9292aa7f0e5c5c849e5887a10ec20889e525fe364c009800f137235ec794953f0035552629c8642996f552473d8cb6aa930e3c7165547aa522912aa2c4b718c22962aa1c6c71979550656b8add151229d452f953f87da0c0c112895c80b72b545718adb150e29cc02d8a5d29320c4444f86c7044a2dbc34b877b19c554f6a3288ed065e01eaa9dc6c721a554e656a8acd15b629cc6968a5caa6f08943a28ce2aa6b1e7c3e980531c1922ae3cf88aaaa670b1410b553195222a4c54d8a95096e2a62a97c655052a416c38c552da0fa54ae37d8792996f0ca41c78cb705c20dfa2c5c79f0b1554a651f8a41096e28f28a9c5c722a5549e0c08452aa4b1a241628684a97f2a24a5f8a80aa470c44a6f543faa460504a1f8d4300f1548e03f808101c118f628c863caa430204a64551f95ba1c7c567502194da29d4539902114d55476030805f0e81546e4d089df142e2cbaa8cc2191d25545e076839129c23bf2a8acae32a2233847405513951e29f49fa8a52aa232a6452e93f5150d33ae0638ffa82870c8c3c59505007a050c675860f0aea003c05a834b28c9543e32c8074a8cb51941e8405b95aa29cc52e805b150d5436744950b81ce15eaa84c0f31cf5) (ReplayFast.packedGroup 6 0x27448fd546ba8d62b1294ac7dd2529521e2668e5ca9071f0c3e083ff1b6532b61f68cac8f2b1bac3ca544fa0b203443df9055091615caa1eccbd1a0b34ac6a642f988a2114c17c8d04a85b1e2423a53f989464fbe30a857680af006c02b427f83fe08d413f4be9862e2fa29d7c0d31dc2034c02f8aab275e291c2b691c30b062b129e0c1750ad94efe2448cb8a75f25ec72e91f781a60e5c8fb8122970308945c08ce8a74f1fbc3e187c10bbb177482a528381ce4a0a9cbc3991c7d4db62b5879915ca217a9aac32306a6451406982c500c9014e740805327f14d363019482a6932fac6bacd750aed4d1e1f683031ad61142858c3ed083e421415689651126337c40a83392162421a99dc3ed066a2f249fc801b15194c4666f82ac9f7f15ac64e938c83b7076c3c492ff0d621d6c3818fbf002100e62bb857b0c2a185c05880391cf61d7c69c525d8eba1d5c257520b8caa416c345820f040e46d42888064a3ff173c2ec8a8d0bd62a3a8e8d48724b905f60bf817d06c946662c08aa4a08319548205197841e1a1a8c7c0132621463637390409f1305ec0a78f88a30740ac6bf400591be00141b1511981ae316a882c6532579407e21386949fdb3fb45484ff788260d827f6cdc71499244e4898ce89fcb332c9754fc7aa262af27cfc7f70fc93a363a48e8c9e7f07641234ed9844a09922e5d31d0b953b0e84a901e9d1b08ac68b4e4d86423932730c23d2551393607493ee9c6f3e547c883ac9b13482c53f4be58db61b745274b6787be2b645b38ac887bf39841ef8a5a962f1acc56c8ac90daa2a92359c6b3231e2a9a40cca8f082629f2359c6cf232d183655e86c3157d17f643181f689a31d7c882446587ba2062204c65b0dd6448a1cec73311f23d8c3454377a4e22a8c36a8ac683c33ca454741bd87aa330a0a2c6ed0d6504fe99d8aa30db62b4203cc07901de15e209cc70b023504165a3878e81c3011413e402793fe3fdc4fd401b804e17f45f2801b01563c6a03ed4ff1521006e01385fd0b8a0ddc0708fed1b122f948c18b1700fa50a423b8ed9003501ee3c7894518b247ec761401b80f604147f28f9f0022006c01e86cf1452225c88c407d804e17f45f280e11fda36242e28b17230601ec03e84771d1a01e498481911be218fc26880270bfa36242e28b17299203845f28191081218fc2a683771fda3cfc5738199233216a42b68fbb016e3ecc6d081210f1e0e744a2894b18b22fec62f8d5703c238dc3a18703289e0bdc3bb93bb278101f6a14802680f701fc3af952100f6198c9df402781c2009c247848b028a18342328327019604e47e381bd231a01f409f939680fb003c726875d00fa47e28c6c0e1004e122c0a284650c1a04e4ac641bd837a1d0209cc0150b9e4d5409c446581c2009c0a2848108ca3b6673780789d8751dc5664465804e05143068ec301c212042328e7b00224d32761c0e10902122c76c8465091e01fc761875f00f64e441928741058e0b149a483570ad216aa76cc3770b9e496482a915516323a2406983251f760d5c1a981ff074106f616382c51a0504e606585cf24b241548ff81bd02722c620a2c60d028a03841bb8ed922ba15e40779589001d3f1e761918c9db318340a285cf0b5602ac7954b678dae296250ac71f14dd27b65648abb147a410c647493d951e323c51a41458c1a0514232c4651db105161bb80e1004e123c3068a1515ce122c23b8145127a53245b3805f1e7e3f1c01485771b2e15b424a87430b6227b43c74fc7927a18347214f3f95b22b2c56f871f274d2d9e9d78b669c6f198c79f871d23f629ac5488e37159924f60a2860d01c2009c2408377268e562400841458c1a173c2d5936d0c1a173c2d5802701c2122c0a2805f29623f1a0a2c065127a051250ac0e10916120424791d11be2196c3ab8b172612555c8048a14a74f2b645388a9715962b7c56993a71ca9009e0138af7285947be89691eea85b009c30680e1285a50f2a46cacd18f22b5269bcd3718ed009e306856b2b1e0384013915d291a15e28c6c4652992003a013c027253127b64a2894b17f62dbc0f086950c922b2454889ed1599009e306856b2b1e47442e680271db2156cab94ed9810213d476c402781c211948c694c9004d563e2e7958d86ee56263af8d96ab070e7c13d5573806e03842b784df021a15e2a90c07f1d8605129dfc06100be27743a084f7277d53ce0568e88a8571b943299524a25f081c897541788760a325efcbdf0f1d009e0098026a7a329cc6da8a86a7772b6c53783e315294e76264827ca703197c35841e183c22b5299fc4a108e941e653786cf14d513c66d787c6859f094490340e189e2183416785c523062f940709079006e4cfc8cc813f0e6e4c5403c533f8c1a41e49dd82cea0f3183416785c5162e2f9476181411d1b39ec5f541e195a229b454981e1158d13c69e882ce80fb3cfc04184f509e201f438b8e8d0196074c9ce4dbf8caa5492232c75d09ea243c23242cf8c1a03841678dbe9c6f1424606871d0b621c4c8c185ab09de4e02167c2cf01c238dc3ae94c91cf6004c99f4e3786ee1834a158d97127b173c39d9416859f03843068ec3006e1d7c03f8377059e1fdc2e78e37230624f4248907911f153363c283aea987192433554afa19a1a6aa0ac385043631da9f7c38906fd4d4e0b891daa677)) (q (ReplayFast.packedGroup 6 0x15ac2638b009f73089424c87470d393d5e1f690a29c27412c70983cc924f17644934e75a286122c5774877984e107cab8896c904729f42f58a7a84db2b8c5618a45150e29cc54c84731fa500a601482698ada15bc28d802d002e11a475480f5015306842bb402984d2179c2bb857901524a64014846900c200b2134c00f04da208c5718ac3148a2a1c53981b1083e09a4229482390ee224c4af888f17a2003c1368e7504a2184c3cf87c90f3e25e46138e5718ba26345018a3314fa1ca42df8823253921de00780b70c2609a443b833a9c7b160c534426d816e22fc45d889317a202b41368a731eae2982136c26d10ef0c4473f46ab8b0629f2136c0b7117e224c19d826987da55e2056ca7515124684571400fab1a1fa43f7803d0f3209bc5ed838f001e09b443b82690bc2173c32d878b0d5655ac30c81a10af612ac016856f015a4a62355c5770af212ac058802d253111ce45d8bd1117e337c74089b729f509a643b803d04de56343f48799071e1fbc007826d00922f6c2b5856d193a3f041348b5d08d212b4016806100c600a423980ad0c3201fc184827d0d561e2a5aec57b0aee0684915426984d22d7401691631c792d7603080630052005410b4877807a563400788770ca612442448b5d0ada23e410582011ac70194691c0c91d112d765b287bb1c65003e01e8799071e09bc0078877091e2f845ae856d170b48fc8e54b5d96ca082c47c4877807a56342b58b650f7653b2007c03d0f320e3c5ed826f2b1a1fbc3f4800f0ad615bc27f92990bc22d9405b8fb3002a005c05493950af212548ce85e7256636845c28ac5148e29d45448a9b036203ee1eb8f4b1909003e01e826f17b61e641c7958d001e56242bd84a30fd215e43f7849510ee186403f8765033a36f4245919d09022d7405b80fb241a4dd41e640fb8af2179cac4857b092a2e1407d4b5d8ada48943dd871281f736842bc819d15ba2b1453a8a9b199e03ec1eb9521244a2d7445f48778bce562424587ef0fd23cac30780b71f6621dc6d08b8515ba2b1453a8a9b199e0f5c7a59520970b40944b6897319b620546a387a727d63f945c28a6b1a4629ba6a3ca95152225245494b85a04a25b44498da1170932fe65f8a7c90ef351c90691c709e35194225400f807a1e641c78bdb04de003c79585cf1f9206848e5400f807a09bc5ed8799071e5624240958d10ee15dc264800f00be178c2b69393239601fc184922d1f7103be6a693990fa1003eac4848b10ee15dc8ce915d13fa12043f480651ac611cc07780b1001e13c43df94650889358e74480290ada1eec9c744f18aee12548ae80d70fd21fbc23980ef0162003c3dd904b0f1613c43238eb11d561d0c6b18cdf12da47fc7a74d639b423a64a7d8a8114fe1aeca22487781ae1fa43f785e70342472c07a86190ada020c3df844b10ee3684278902512da25cc66f88151ac653ec65fca6114663f4c53b44f195ba2b1453a8a891536333c64c8c4d2a4100f6ac687ef0fd21bc437a87910dd600f48be84f101da266c5808be10a8a32e427f905f0c32342c6de8271070513c665f8b650ad615b406780c500ca14742428e892a0a13c265fc7e90fde51842bd857701ce03ac65f4d6394d2358c53e4e99a70629bc6458a82997f017c58c944300be2c6474c86190a824acc65f546180c6283480490d70ad61eeca30938f26b211c47444291865e0a42a30c063201215ac3dd8a0d197d5116a22896d19be336c34a937b14da322c54054458f9e47fe6a691fe997f324c9c78e88807b1bacac687910dea1fbc3f4803d0ad63da427f8b650f7e1eec9d18789197e15e42bd8e711cbf28343894cbf807a15ac5b286eb0dea3da4ac687910f7e4e8c3c4820927d2012472f8cb90fd2158403f824f197e09e201ec6eb2b1a1e4437a86f117c255cca228321007a2d943df93a2807b56343f486f10dea1e443758be101e203cc01e857706421fbc2b680d328c241549d18064a8c30c8428e8485003a0984a30861922b2020c6d6403da01211a443c803d0bc21474041915904c21122a22c6f50dd62f84378957301e2563c2bb900900c21784a22558f8de21bd464e8fc10dd62f84ab980f32b1a1e443f787e91ce21864041958f0ada17843dd8b03005956462c18a8aab1f03c4024802900c2017c01691630612006410b827906f21e2a7e0cf2b0b9e3f02ac6cb510f261e5c83e86f10dd60e541c795899ed255cc5f0cbe10af155ce915923f8102068443c8576a457472c07a856d002e44762f0802c9ed315bc94c80a9002e15e49c5857a84db44745cf8b0f015203bc79586191d4a1524136923e997725fc65d944c9b3b1f0c3e2873b16c933063908cc090771f1439d8db290374c54032426b95122b5c112915a81f712043c5922b14ea3da4544830f1536123c5678477096209ac35c86f50dd2297c56b81f3044a19247be8d9d01f62844488801f11362f8c40d915b06720cf441d809b07c202fa135c4810f1648ac53a8f69061e2a6c2478acf0f26529c3cc8ac5199e2b741eb9521117e22f444988a50672265c19d81e514be02dc2b68f2b16ca1efc2f187bb1d820eb414282c904d62e9c65f552187ae3f44aad94c7148d544e0f986d30e3e40a2a7fc49709322c2a131c4db09be14e42ad85171f0903ee188890912222c741ae8be322b6098c07d833ca993) (ReplayFast.packedGroup 6 0x177689385dd200d57de5528aa9154212dc55155f59bb20122af9c3d10796066c22555f18a224672af7c43d08760042af6c75f2b6d57ae6ec8a9cabd3491c2b68f811a453f067e08ad4a8cf2b5c5448a5f27ea2a6a6ebc4a91bad4ede3718251276e29f4190838b0a4e1e2a9dbc25119be0d6c69f8fc69d370a74a33442b8ea210ac3e842b58c9e3a6a140d24d00fe0a020fec1fd056a4eda17ac0110482485c3ad82f4abcf197c1208e930d61579632e84ab2bc715dc300959895ef00b457b8e88ab3315ecacc8576a48f470c92355e1abb6577e82d95dd8d0e1a14107849100c9576e06985db0ad902a63298ccd1aa202a2aeccdb3224d500e3ad8fb6848f00441239402ab9f0b14109554daad655328f5c6e723d502a605495ceab97572c55755d78bd62e22aeacacf157617ac55755d393ea1ecaae8c7590eb600429b7d2890d6e4dbc17055cf864a4a242bd55cd9d621f3aae5c6cf156547ae32991eaab93147428f856a9fc33f8456255c7826a16b2ae2c4a7274a4a9a3a9c79f17f61b5c584880d165a24ac3948e3b0ea61ec4ae1c5031afd560e55786d314a103860709582a36346c43f355c18ad615b43c58c9d25af4e1496b85acab7f0e2477e55bd971226dc7734f0b9e163fe2addc0d11dfd43ce2b78ecd8a3605d42f24e1583da0024879833902ba3b32669c045133603b466981971c294a86730803b047a2bec249819f070212ac95051af803656ec38a8713235e018c8ce55bb80361cd439b919d235e1c6aadcc01b05d645ac38d8735233956de30b8615002102668fc8098ab6b00c4019915b139556ce3e782df0fa556c63798c7ea90715542da91d29833306400845dfa90630042ef84010f8956be3778dff091e3d4489984df0c723e12ad5c6550e661f04342851b1301569e5418a7f0d762a028b0c7e315c143fe3b584589fe311040084e299fe2294203eccdf0f0e192403e40af9a7e02ba681c083089516663ea95a70fa502bead590ff0b3238a43f487ef06460ff40658d03001e36f498f890b08960f4404180af22c156b61c583528b3343fc00b80151c521fa42cc55aba1fe005419183fd184202ac5bc90faab5313e438b55a78f4a1d1455950ffa1fe0984a178b18ab4b15ac2b6851d1a7543fe19183fd0b9e43fcad1c29516c938a61fe87c51c52173cad14e2987fa1f14ab68323002a38a402f817321f5568e1fe87c30f8a0c8c87f82bb16c944ae1fe83972255484e19183fd2426379aad0cf2b01a62c62acfc4a70dd22c3cacecea509b955b61fe8ba8aa2b1c7c6fa54eb8122476450e80ed04e2521c2be54698bd63a128a9c29522a550fe1128076862f1e0c18a83171002334441887510d2d3f6639986551fb14efe3f5883a86130b04184483b9076520a9d9c1ad0f350ad615a827ca5330ed459282a5050d20ee5a4883aa35b08943e88ce312da1e0c8d651b7883e0c446564ebd99be22fc22b4d7ba2e2176416390f6802300448db48ed80be0a548ea4809a4ca5312271d4c707223b443ee8ebc8993107c68c87d10faa035c3bd85e71112407a014c02910121fcc7649578805300a41ca9304805300a43f990a6805300a456a86eb2ab100a6014826d8fe641f2014cacd0c922a1c5398ac315c629140d8826d074a00a410d8229045613241888ae3083e289c4f789b1156e46f4a308c1d1ee2237c43b8b8b118e029478a80db07d20fac4288831104a04bc2d984e30b351326a828acd0c921a3c5438a730622107c49f88ed07aa393c8f98453117e203c4498cdf0676322c05b80d70ade4b2c2bd8be11872132403282bf04f924fe6de860f287d23b69df893f2a0a35ec14d88ed25322d2c07a8be0927f151425194ea80532a1c561826d148a2b8c20f956d19be22fc4b68e51183a0f5455b950500524efc24f893f11da4ecc14d8dbd08954efe2bb857b0c1e182c4fe8e7b0ac25192404ca8715c6107c02d8ad5150e29741128ac3148a06c440494690caa2ecc88d93bf283d51a656a8acd28d20c8ca828e692b3a24fc06591ff8ade146c2b6480995c6107c3bf92fd23fe0d8c1918cdf176639a445f893f08a60f54404546994ba1b0454382252a2a54442f3889f0aee2dbca34559da2865414404893e84db2b8c5438a7306224bf4136402b8056021413c4deb8bae37aaacdc32123d5369e6d38a9906322a1aaccc57503425532054c321064a158494480a8a8eb0e5c8fb906b81a241aa8ecc3970642342c77e819528e945e68ec8ea0a0df194c8378ee298db011c26f403b95f612ac11e86e70ca64bfc7308c6d00760cac67f91792a11565e2b4835697ff2ffc3c75103a25a05d4330851b08d6440c0325595891215c4896868aab27283c00d8a2aab1f1e84544801b14f556362b6856f09221792a0fcd51283e34f4744848924163e02ac4c56b0ada2f8491591cb0c1e15daab9ca8115121d142f587a50f9d3d8e7b19428aae347dc81d8aef22aa146c2f24f5fa0523d7a404c323002a032c404856f0ada43ec28d952180be1792a76c65b1a7920264048d02a9c325645e88e80a8c32b8c2f58ab6a88b2f4460e514ba2962a1a9ccc3d10796066c85b4ccf999e4fac9cc529d883e29ea3dbc3dd0f6d48ae5f088790102472a8ffd50525f93e361c8899b1f1a03b4580832b204b15146de94e081f70c4407d4fc1a37a2b8ca4c87ce898f))) (q (q (ReplayFast.packedGroup 6 0xe5c8aa94750c76347a5facbf506714a261968a8314de0c4456e8a1f13ce26a48f492ff25122b6c8dc8f7117f633fa944cadd065a4e5c3cc87970fde3dacab4920928124ddc94485770af6068412380832832202430c5209a4121a84a8552ff8cb60e6419692ff1352279c50f8add14de0cb4541831123d20e6452c8bab159207cc71a8adb15ba3dac9bb905109562acc2bb857b0f4a179c06b96309c6b0ab41f68e34a5ff1e4497f536f92724ddc2559598a5ff2b747b5878b26ee12ac8e24cff98ba3b748db4c7b803212ac837498393063172196c39113362c042568c7b03460cb43c4951698f731ec67f432d960212b44cd81a32a2e124c195832d26dd4946aab92ff2ad60dec9284cffa51215d467f56398346555ab1bc4771ef958d60079558a1db107c1f695349f9317142fc826f17b63f22801c41f14e9314e07590ec8f931f2463542bd9bb2364c024900318a60af410b56338f12484e1929212ac632b74541887714dd3b7e5628a5f1dbe2aaab17c38f1c7d482632e865f1d112bc61ca8af09cc712ac731512982e20b0c1a784068f2b0e643ca4b8386060894363877f03e62e0c12f874310e61f8c58e8411167d1cfe9048b650e7e44a2b16c7ef0bbd58ae177824c9c4b1fb471251ad8d1e292453a8f7b083e46b2b14c4110fc9589e30187e0a1630c4485856258fd2110ab11c311083e488aa89cb1307da544c4af5621a7122b52aa3d547148d41d639383ef20e9587e0858a34a9071e84a41520ba1c644063ae875f00213ade3f78db31d6e1f125dec7330caa28347ec8bbd0e2539c62bb857b034239c4880861897970d0c371873318822ecc3f48bcb0ad63da465c80af24152f2e371865509122f840588e890656077c07a87190e2a01fc5e543438e66003c47c961f0f322ecc1a181d529e64dd47959616ac3f195439995f589121a125a5c019002e376424f838f0aee15ec0d08b4aabb31bc41379141072a57d298dc237174d484e1908327251241c2859cbd128d12d762bb857b16ba06848e5856ea15f106454640b5816a3a2265fccbf15113bc63f181a30fc12e8654d831314e901f66d0889300fa561a4c9ca6114fe264c52547c98dd2129c58785492b31059619183fd218e0f440558165242507be2bd86ff186e1bec55087c903de2b343f78bf71dfe17648b789578ad64b0c80447c98fda180c3f086a30af907be51e8ac9159e316c55787a100820c0c50b89a10d1e15e45fb857b0bce15143538011059607bc38e87270e4a422c5488e4b07ba114445f88bb1836224c5e88b890f923bc45d0886b12ae29aa0f7c041060642cc5d08a6b21a6395c3a5895f12c2259460d8d57102a099c3bc902f215e07bc2a884232a3542ce1818a1713be29fc3e4841f12da25bc4b990b31836337c6ab881504ce49ac902877308ae07ec3a581a92635566e3998ba91e3d3bce20c94691de63e0a9d3c7ef274e576416390069b3f305c6e28d9f002139ce32a959a819b0334739561dab3a15daacbc6ef19da129c7d3853d09b9441625591049a0b1b7c682554b899e552c8844cb58de232d2ab6c65904211016acb8403080a3004ab655978fd654f2ab6cdb321ed449e1818b809753565c3e34b99aada1ccc8938ba9173205d4905561b8e864752a9ec7c30f8a1cfc6d953538e7e465a304c6070c11431636f90c4a4530e5c5724c1f8dbe0c0c1ee8419183e2e52867c3972451341668290c48c13182400848f3aa7a51940ef88f29d1f06840084e03a19e116240dc67b0ae10f8e54d83130cca1e4c40d871d1e7a1cdc57183e30a12257c4498e030ada470c3f9481b9d1e195419a86850922206c57196170b9e3cac9a98fa09037195434381e51536586c5238c7d0b6215b406780c51035586e54d83e30caa1a1c0f28e8f14be41a45558313067222546059619a3122b72747ca9b0caa3a3c3428687092212240f2820b0402019474480c90ada16c42f18c7d15c53a3e54d86650e3a3cf439b8ae30a12257c4b2881511262b8c4bd8e0f148e2a6c1f18313071e0cec54480b71d1e15b48e18ac4ac2f19543428687099e25dcb0ad1090a861c52198c335159e0cc4b085613866a5842ac2c3ed0e3a416c56e8b1112ca2054aad84111bd2059c6a14331866a2b3c4bd950517660cc4ac28e88ac231954a828bb31e0a0cc42448e888d3f0c841c88efd143a1a7ca75560f8fde3b42b06c7ef0f814b6635d874725b21dc2b05c6490c9a08baab0c6652ac2297c29486d31afd340e0408d02ac131ff423d8b2cac0f1354554560386460f42a35d46b15c1391e38a85430e31111e3ac8e4682870c8c0a18b57088d050e191829b28ca0f2c21a82f313fa580c1ab814306a5573e38a871b0a2613e20a1c083064654143c5857b0426573c330814300c613e47555603864651940558e692a0a3a22223c323088e0d441a9890b07960f440cd96030021111e191838b2c0e242c14e83570f161984744939301560f34b0484470021582604096050895581e1e583d12be6066c4fe80112c0b18542bc5603815605940a3860b1ff64732b00c1a3002131be6148c6f26d957fe7d983ccabfb450c1a591feabf7146c2b750a9886a42a29e0c0cf27814db618186d304bd24e6256956b0aed206e2b58f810922416c40d89389d2f16c49b68e96abf3020404184489a4f349c28791db1939) (ReplayFast.packedGroup 6 0x4e0c01b801d10be2b243248c391632203c1568ada806f00f4541816f15a2288453780e715662bc400d938315ba287c4f389a9006e2b6c3f98bf10f3a08941cc8a58806f039c55994b10036030c01b816f1e56173c58c80c518aa349a630c50f23b52bc600d8add143e279c4d48f1b016e46dc56d87ef20a1039e0738a2114de00f454180c3062200dc0b78ad117c21e641378793021e29647a7856d044a2b6c57b85b121ae540a073caf115ba039c1cc86f120fa2e443f48af718c1039e5788add0b1a030c01b816f0df61244244867d0cea039c744878b0072077c92e8714a1af337c8ad80d717c12bc60618a21007a00dc0b78af09ea7310437d4af18f4a2a0c20f87cb14de0c4450f89e713522f847b880d717f658c467f85e70bd62b6c2bb8abf10f214e43f78f528187030c56d84ff15662884537803d15062bc452c831102de435c3cb8f4f8fde1fa455f8add0f4a17ac7a750d781862b6c5788a2114de00f401b816f21d2226c62f90d6a1d32a0c52c8ad1044a522c88991e90fd21cfca9550d781862b6c5108a6f007a2a0c5788a59062232e42b780b706760cf4a3d81e503e62a54564873f18021e4434640c3968a15bc0618a2114de00f45418af114b205bc5688225006e528c18890d70f2e043c1f6833b112a223c5b78b1d222610443f1874317621a7286bc9e7007a2a0c5108a6f1352287c8db8adc81871eb457b8a2114de00f454190d701862d1465550d795e229645108a6f007a2a0c50f89e713522b7486b85b12161435e5108a6f007a2a0c50f89e7135215cc867c0b7236d2bc62b5856f016e16c4578800f15b52bc63d68af115ef2b6c3d091b900362aca578ca2114de00f46558a82944303442b780371f122884068839715e20c948aa8bdb1d12146c57b910306b12bde104827723ee0192578c0d1072e2db482b8af104123a2424293c100c9288600a8017064e435c5109155041a146c57b4f899cba3c3e97f88ea807b3c3c7688391006e05bc076899b160234c465c8545095e00f494a905f1cba342a01ecf0f19723b44698899b07221e6401b905f0fe6342c01e8e5c9e1f00dc0b78dac9ceb03449ae4dad81da2f82698d2911335318656d803702de3184577856b0ade29bc2d880b707da548c54183911da2266c58087990fe61f7430a86fb252e12ba630c16f006e039c62a8ac917c203b40758a8317e61d0c630875d0ebe463a630c16f15a22b743f98c6120fa29625f9cc9d17e5039e0738be121ad2fce4f8910b0e25138e2f285110a3e1c4ca198e70898f0c4432486c11e1d039611286c1201d00dea6380368187006c3f68ab30b6a2afa01bc03709c6006c55980c3082203942da8e25157d039652c8d31159200dc0728a8309c6006c55987a1098e260c5f98a6e9a630394541803709c6006c55987a10dde01cca028a6f157e0fb42da952304ab02dc77040c3806e29640b78ad101ca2a0c11280c314de0fb418891131136317c661833b03e602dc7708ac8818700dc271801b15661e840728a83098e29640b78ad1143e279c4d4839700e60c8ca9f879915922afc35c85b504aa450c8a28353219e030a12ac3230036018427d825507aa0d4c1a880c38186242c90842558c9208943da895f12ca203c66d881519de33a463b845308a214c40d7825497e70e5c191807320ae03448aa9143257e26ea271ca5902de2b440728a83044a00dc50f89e713522b749c184e30dde52045f8d3112225138e0729383006e2b7452c8a83098e287c4f389a91592138c53783970d3f0c8c73a905689c70c4469840e5898e05bc1c8832901ca55a2263c16f0d3e2b745f88391098e29bc5c8832101da2874a7584e3047e3eba263ca59152a2fc44178ac9072200dc0f98c7d0b62131c3cc4bf182de1a7c56e8bf3157e54fca0286ef17e12fce0b7948b11362fec34f8add00362acc01b8a9507ba2f2234fc037152a042c53783970f960f743d187ad02de03dc04893050c361a7c0768321143a0dfc5f98faf047e36b4a7a857d290e515234fca95083229645688a1f13ce2a0ca458319044a338c44d8cdf0e9e1d4445288bf075e3e24229403782de2b6ca638a5921d229bc475809122561fa43f78a950d3e2b7455f87a715060c647a785e70bd600dc55950e995b6531c19a90e90fd2527456d90e90fde531cb1d83112c7a2a0ab1dcadb21d21fbc55f87e915ba05bcb1d8ab30bd61e94a638a592c7a3d3e56e8ad115064e0c7a78ce1167d58f6076839106522c0494494870f3158ee27f8d3909164832874d4c7066a05bc7688f5117e2542c56d425d9df6097487440e5802a03947d75569865231543c5550b9b3a0ffc5a48b650f813b6e233848f0f763b6c600528986fe048408f9455019e06ea69cc5cf1e56033c9004d3183e638d24c1c3ed062234c20b7d4092512006c559816f0dc61bac9048ac914b2397469c8adb0f42542c3f68abf0b6a260c54a941d12be224c4cb947514dd260e00d8ab30f421e2c69e830f14de07cc4c1550ba812110c9444d39a8125894944416fa8124a248d394092512110c137809114de0cb4541831115b65024944801b15661e843f68abf0b6a0fb45fa81e52a4602dc32d8a591cba07cc5648c7b0d0e1a2428e89390ada56340b7811b16ae1d5c69c8274a8131ba45cf87c92487039c9215289a51223ac89b8e5d25ff)) (q (ReplayFast.packedGroup 6 0xfb48418cc115321c743b4882d0fd61f1c54785b10bda50ea0acca630642273c5038a9506b61f2c3a387492a762a5c5488fa3129e205445983d51296355c4a28bfb18b2006c35d86491322056430d87eb15323abc4fa8c291afe07948158351071243820acca63139e281c54a835b0f962a5c7d1894f102a22cc1ea894d102e25145fd87430606006c5468991151e1fdca8a953f19661c7439087230ed21f1c45685b102b2425484c8630aa7f0c844e78a0706b61f2c7d1894f102a22cc1ea81e506a24cc61c4933091670c0c777845902fe22caa9dc25100361a3c54887e9153227d4a898ffb14c548763cb879914c62a545488c3b149a1b0453b8225187a2a6c3f48a991d5e31bc94981f10e92132ca9f957109a62bba265c01b151a29dc1818991139e28d42658a8f2a2a25844b286439aae20546bf902f2439132ea028beb0c061fb42bb92e9099615bc3218193239554de61d9535808e18d67648ced0dd2129cb0e86350aed46ce30a8617236554ce1058db2aa231d44a88552b9c7619445974b1b8e460fa40fa90271635548e3a6951188421f42a81caf917fa2c4aa75ce6b1d5e1ec2a73d515152937161c68cd288831fac2208dc50c121f92a5ecf6d0cda19ac0f6960898131b4c1818c89212a3b0c4168cc11afd249e53f86cf1505043677f94ad0f16043405885d90ad617e4300860500224424604410d9dfe52b43c585d90ad60064a2f8f81090211a424295e5124e15dc5ae920d0fde1804302810f019e04343e386ff00220194a99823b058209e2a56c65d0cbe4e4a8b4c6a122e93a7662d85f91d3914262849015a02a45a2a51c0cb0ae152762b68f810189522e06a85390c0215daa40c7e90fc55156561855515b550d66c294ac88e70d6c23940539cd6014aa19c7cb29cd00e600d80389fcb3f9454952d98c924b62949c6492525029e00d80a6a7b3006ca1a5387a50a4e1a99ad11b27b13a8e1ad8ea288571e9c21547b78f461eda7fbc3131fed2fe61958bf8a3931aec99a4bbf977e4dd28c7c325231d3a3635d8e8ca153006c8e44ec5865242a2744c3212b7d33563ab8cd4828f006c76240cb81963a2209bc1371d1104f609e8e8881e303c474440c181823a22062c0c51d1102c60588e88815702ac7444017802e051a00ac015028d03d600a80f4972b2b6c52e8b95155150c657f878f0d9629629ead1bd15c6526498887d0a7871954adc87e6a78352643a18def0fc634ae30187f6975b34ac652416b8bb615b40b58bac9e871ccc83b8adf20b63d0c2ed856d1f0a033c87e8aa89e871ccc83b905b15862b7c7a18cb8971f033c2ed8b8ea7132e2c3e84fc1a8c23f029bdd375176541de38486f1064e026482d87350caa3e341378f69299e12245f090772c6a176c2b6922b239618142bb50778f1641dc01c535d953a4c9e2c18a38a423160c519433186622e927c6c6f120d11c2682d87090bb63e14399921117da19f438e865529e224647c68ad529324e2469590ea9f1b416c5f68709064e1cdc8f493271f194a36533810b15193e3600a85db0ada3e342bb928d02d614e431f532797da195404c921112321ccc33e91bd064e1c742f393ed25a625ac5fd95d2a5a71f3c74293268e131ccc82d92110e113b7e01b8a408cfb4844193905b0cfa29d4b098ba487c71bbcb0983e298572944a9b8ab097db1ccc04c9211237a0c9c39b905b0e3a30aca788bed2706333c97f931125a62c44ac289611aae47a476f52d38e66484438e8099064e30aca788bed26224bfc9c191bd25a64dea5f6d1bd00b655045f689a913ce287c5688a6f14b22a0c1128bf097db55045f68a6114962a043a290d297db2fb48d68a6c97db40d41f680d717da54d2615d2110e660c9c615905aa62355bc57152ffa0062982969c745083e54ec5254c2b891e37fc7a8839b18561fca95fca8114ae41cc5494ea79d4e15da819d5b72066004294bcac30362291293dc95f18363312908d21124371bbc83452118132416c39a86550f1632e45f0848901623a2401c81df233a497438d4c19819e046a220cdc5088230628f4c5db2bd10c9e5d98325064e3a2482d80d315e546e6209921aa2db2b6c55f8a95148245b490d8ab2a31f081c0f151498ebe18228a2c9f50f6135466a893d49de71b1c6bf4c1f8646195414e82071bd24c04af947098fe61e4c33ec67d19710cce5688a931562295c51f8abd06063bca0edcab314a22ae451c8a8d183e2a72064cad52a223384b10409981321cdca18905a81331c2432a90d70e6e288404c93f123f2416c371878b03b6032419947099442006c6029145151e1c240255145a0b652c400d8a21180a1c249b38c390b0a4bea384c73723f2435c51087350e6619548a4914503b6080411b81e30e124e328a2c737144202648fc905b22573a24064c0c90ad943a63f98baa81cf448c07350d7a0b652c4510873720b647e404c938d1f0a283496595891f764e527a7c5250d39349ea5e8e6b1531315610093c29873587c5184c09853255ea04cc4f709120262602cc050e6e1cd469d8f1a980b1cdc2e38c04974b0f8c53a4a21a0b604ec39b91f90b5a13dc384937507a24b4c608479d9812004225cc5f90b562e9432040e789720042061d27b257500f63c4838103ba3eba01bc16f15a2287c4f389a9007a288453780c301ce2acc00d94b115ba) (ReplayFast.packedGroup 6 0x435cabf94f7152224b45e891bf14ee39e41c88ae4a1af1d2c2f784b102b21b44a7b8583125a28d45e891bf065a29da856c4b102b24e5c73c50998da215546d194d10ef21d344168cc09fdb1ba43e44eb7949a298c0b6951315321fbc8038daf2c1a0b1c75b8b189e63056407880f30cbe090c9404d31894e4e82636c6c711e32cfc3c18ce88997125434e415982b241dc32a84cb0e5f1bbc63f44cb98da1cbc26588f11b5a34c2478c8f102b23fb42654c6d8e5e056426587931ea23b443cb8c650caa3da424884890d022f840b580651c4a0dd4149928503c51cbe39788f189960c845d981588e5f1cbc4788e5d099629340ac8a95060631b400d8a8d1e622a643f48ed11fdb2ddc7b484891c493cc654793ed1792259440a893d08b23ae60d28d0a98db1cbc5268a9506062a4c4788a8b0d9a2a3c265815915361d1463694f715321fcc49b93ed1da2205449e4e2581e22f82478c4cb0e5e0564417848f0dde011c071853989be136c29c848f277a156c63f868d00c655b2265c72f02b223c471284cb1bfe123c377913304c5389647881591bab576c32a941e91e32a4c3978a4d14ee2a5453188f115362cbe3a286c71c4923c63978a4d14ee298c54a8a93044a056400d8a8d11e21fa43f68a9909722a3c9f683030b6a2f24655895f12ca02dc66f88151dc2456c49e84591cba42b2478c8f102b23d443e5872f0cfa305c64984af0aee15ec8d9861704ea1d7c9c848f1a14e0562397ca9511e20e54531800f15324fb40ac86f10f2612e43978399146a29dc5498b2f00361fb45468a8f0b6a32ac05b8ee12b212cbe53b8a9b199e1d149c448f19c1e0562397d4cf02b1172e32b80ca8a77395c93f872f08422cba0acc1590a76006c5488fed146a172c3f687e9151e23c45318c3b2b21172e0ac853b00362a4400788f10f2e0e5453141598a7605649a68a8e837b180c9a441598c36293429d8a93037a1bec3c987e902b22a6479884cb9f1239e20deca9315222934360853b0036132c51a8dd51da223ac53b8a63263a172c47888751b3a317c0de4dd5899628d45498a91149a14ec00d87e902b22a644788f31072e4872265ca9515262a4452686c10a76006c54680f71baa1fa40ac8a9914ee5454757822509953756549853b1b3e2a543cb8a4d01ee2a44360801b151a29dc1cd822523562a64a8a8eaf099731bc4b081f102c6132a6a3c38f260914ee54d8a931522192454a91cf0d761d1454c853b151a173c6ea800f0ad63fec9c68477263a13dc3379387121212545cd8d469bab2a4c00794fc8a772a6c54991cf15323ae4547858d152a1d146ea896d19b6351c24a853b001e2c04a7e453b9536473c54c8a950e8a39e400785770af653f402380f30c3214ec732ce65270d3ae65498a950e8a3dcc549960f1d7253f27f6c00f1d722a3c7f68a8d153212e42da90d712be426286bcfed15322a54549880f12f62a4475788f114c6395423b8aeea1334fcc8a2941d041a1c7432a86f10d0d3ae65498eb915321fbc83e4eb987322e4475c4fed87322a4c4c88a07139e006c81d8a9b14c60a0c54c93051e36473c05b94cf236e29da141d4b1073234e42e784ff1e564e3458c9129080e007415f88f90506011464e4eb992f6473a636ceb918da2a3c3f78ed11ee53c4606a80810a764d42636ca8d15262a5452686c706061d146ea896f1aae1ddca7b854d0dde20bc2478c6c9d73435c2e783c11cef4a145d94e258622107c1128b3f19c6227c3bd8eb89bab3ac42f592d291e32a4c54a8665153212e475791cf07da2c4ca898d2912be25844b28a4d101e224c66d8d57102a23c46ea8a8f298e47241f683350d76264450389cf146a39447f7921f14ee368420e8e1925b252f45844dd58fda2d42478ca930cca2a647578a9509722c4c4af880f1caa11dc4b08d57239e0cd435d8a8b11e22a3c3f6952d1ed123c625c8a99151a186c65285b50e86160c51a856b0ade32e42f280b700c6147c2888cab0e2646c453b87890c2a185ca8b48b39516160454b93971ced1f7e9bf8b1082db05b425cca991a4e006c4fa416d8bb212e454d816d21ed12e675885c902da58341ce8a9682db1cec6d9816d08822a6c75887df152e1fbcb0784b88fbf05b422087de82db1cec6d9816d152e1f7c3f586f88fbf0e7454d416d96321cec6d987ef200e05c40b687df1c4a2a6c78d8eb08fbf1114b1387df0c811be677f90070f8205c458c44c98e8a13221cec7a7152a3ac497e877f0ef6173c37c8a8f11661f1c4788655073a44a477f48f18b9e1f1c1ea8a910d9e3cac05b9385039a13bc92c8a6291671c746028a910d9e2be44a28c590cd611dc27f46f99d624bf43d387cb0b9e186c3c685851e5628d40678b1925bd170e41688f10b85136650e899b047236520acc01b15222a5435d82510606056426c8a630df22a6475789f51fda375449883d5101e312c6148fa303ca329c54b46f994c60c8454a830304a21aec4c889cf0fd61fa45478a971f462f3c4a5894f0436088c6ab8815291e1ddc3918ec308224cc41be44d9952a0c0c1288a910d7619243478f111a5a3abc54c87eb0fd22a3c54b86f91f4625144a58c591aae302c5b7866f0eee53dc13384d90d29056600d8a8d0f960d6c54a8a910c92264450389cf0e8e1d24a9d8a971f4625344a78817102a22cc1ea815907d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9d485f4f31872641aa70dc4231c353b6e3028d609cf3146c8b142dd8d360b7434a4e218846549a6c9c38920ad36368b287b49ab30e441c58f689a3f16ec7104ced8b622ffa462c3f11ca622ac4b9815b11890dee65880f106f6197435b4c618bae15b2611c57b0aee03ac921954c9373489c4c8c4ab2509005e00b81990029005e7248199002d02860508fe8930712ac4b1c51b005924f6611874f217522ce18884308c43107c15643378bea108c3e942d18c9231645fd88df18520cdc3d942118fde3b220ddc391134505660f28bf4823f196c5d3405382b206ec1688a8f00a6123c7c2942b2385014e0298a4d152a0c0c0ac81bb0dc60b4454794a70c4228d408f8a6315324fb41089405153642144b2881508b2257c4498c1b02da4d1c2088ae507362a2cabf8041198a040c10d833b061e5794798838480a7003c0298a8f05a305640dd86530dc6188451a8583234a2a2a029c11f14c62a6425c815903761b8c10880528377047c531821102b206ec3758983153212e41688053a80a58bc54d8a7700a626dc6aa42d1823e260c54c93ed0376298c5488621146a08440ac8991139e2a3c99d895f12c625944498817102a24f472882d11166487c53b8da11372107470c81f5152a3f3c7f58e869307003c0dd46838cb64fc20ddc621008e293454886210d063dcc31081ba8d07047c5318683152918860ac832d0c411a0e54c84b92a2518860ac9397149a047c531821114ee18843418a990972260c655825515211a0e0ac86211d924e5c52687ef0fd22a545478a9b199e0c0c6308a910d061b4c2a7874b1ab2320a630cedb1d9118865458159272e293408f8a6314ee36841088621151e318454c84b913064fb45fa8c5d152207944b086e30ca61a1c6ab8a952afe3632630c15918c2589454d4c61952a18845478a8b02b24e5c08f90ad0cb61a0c37188f90e66585c26786850b9e52c4630468394ee107c0ac9397149a2a54181811f14c636844c88a07139e2a4498e962307aa0fa469c8a8d1d6230742f5896f12e633946ab881504423022310ca7702b24e5c526811f14c62a54181862115321fbc5d5931d0d062a6cb1187ed87aa3672341d2ef02b118860b6821102b2264450389cf130642c45488a9b0fda2eaa08fc159023e162e9cb8551aaea3e2208fc11f274e162a08fc1590b16047c1ca91330c422a642a886e30ca62e4439b8621023e44cc1ca858b02b22a642a886530dc62e44341868909224f92341c34d041e1a0c8e1857297231a1caee820f040e47a22a8ca4d152a0c0c0b6861b146a29dc1088991140e273c5488eaf0da650744af896112ca203c60d8d57102a523c6bf902f0a522c8c5c882fd0aa224cc59680411612088466245518a9a05642a88ced15152e462948a7702b21a3c50389cf083e106c89e4b23883a06a422b458b823e44cc0ddc1592b3e39e208fc159134639e40ac89a315162a5451a86210422264450389cf172244dc57287971536333c526957f0fde0c0c0208a991d5e162ca75874b0e9a257c4b089651836355c40a926b0eea115c84a855124b503a61c589a306424e5c76880d11cea416472e811f058647dc68f80e900ca06ec3f7930a8b870c846c9878b0cba032a108c5c3042218868c381588423056410885c32c5e293454a816d0b62298c3108a992a262a447c092851999188653186211ee60842310c2110b86056454a816d272e3f5cb078a4d0dc62a64a898a908b8708442d88991140e273c53b86210fde1fb454c8a9b1646170c5314b2384220564aed8b230dc63a7632995de9647056410891370b624554a9b957f146a15ac23b8a770c4229343f68a9b0fde2a640b68a07139e2a447578c9d1d3a2a342dd85b9213225b44078cdf0cd619c43c1864b16460364a7d50998cb615ac077874317e53ade73780ca8c43056410885b11d921e4c37586211f122dee2b595db1ff21f1628a948a8c43056410887930dd62eac5488ec9152a16c475b45c3a19e15b2108ca95151e170c54d87c5042216cc54685bd15322dec86b87bd1a7202640ac865b0b62426452686212b81435e0ac8a8f0b862a6c3e282110b7a2a642d98a8d0cb61e2c28584fb0b620f043e39259250a0f545318ccf213229348368a910dc60d0a84cc1591e971bacb1a47c58b6205640a685bf0b6e056c0b0815f15322a3432d8b190f160f0418792852236333c5318f4b08a51dd636f8d7e8b872a3c00d8a8d0b6a2a643f485b10f823d343e242118f962a3c0ac821115161ba43c987f30b861884b1a8a4c8c43056412880472b3d170e0ac89a30f964e5caba8391149a298c6d08a77199e0c0c84c85c30a9e1d2c641896f1aae1ddc3ba86d30e3a119c54845c382b24e5c52683030f5a264450389cf0b86115c228862107aa0fa469c8b2d1d622c241108ce48b8722fc45d8cdf17a2421c60e82210b8542660ac8c89117e337c6cc94fa84232a3c2d881590962155485690f728264e5c5268e5d2afe53dc6bf87430e3a196c108842321ae22fc2b5832d1e1e337c53b8a631b4211cc8898eb104360074358421182b212c4abf94f70cb615545268d7f0e3a1d343a18991140e273c84c8b0915222cb43718ae51aca1a1c150839703a2084287bc937102a435e2588a8f0f96056473c862b272e29341968303199e115a856c4b1151e05642f7874b215a) (q (ReplayFast.packedGroup 6 0x1e4c042826b269a404c05b8445071e3b6c37d916f095a12ac35391e100224a142ba8385082210d402989570b6217644de81ef28361c7c18444458f2609ac22285692012018428a8ff8888b1e5c3c9808504d63da4375839a861328146dc8a74810b09ac04287930f2e2dec63283950bae1bec18682718aee15ec30280c9a3963784016856e810b576c1358049010a15dc2bd86010c0a18cc94880110ada472c1c5832101c6032437d824527b652b45aa86b6819308e492482e504f208240ff8065090a03c2042c7ef04d64d3404280e317b609c40ac83090b62175c064914302850326a5f8053199e411c06483191e463dc2184c56b245615b2138c0852bca446c18482710ad90c26af2911b0bae00b42b78271a5c6032a042c26b00921e4413892910ade15ac8e180851db60c2437d830d8d420c32184c3212746514c11c8235262d0216a1485d7233a470c9a6879100924734040807f22d20c3437d84af0412006412782790eca0c240428716861b12ac9fb427184d64d34804846900c6175c28a856d019606e430086050aea45a425794f50dd60c3469e827083df07bc52a4271888a0bd20dcd5db0af206e431f426b816623ac1cb809122aa2bbc068863b0c66175c8f3934082232fe426c40b381661fbc0888796822b1fbc41d41118fde3bfc2ec81150c8a1f142b540b3822202b401b934d01661bac810826b0cf252fc188827115c62b3c56b83ed0e3e056458890a312be02dc4078499967a39520acd34d02b246f2138c0ad269a044405986eb204209ac33c94bf0622107c138889b1ee20d9488c91bc84e302b408880b30dd64d341358679297e107c81086b917f609c42bb8579092a283406b80eb1916227c5b7950504ea1984254801105364f2c38d871d0e86395ca464271a69a52fc62f8311176a2fec20f80370bce17e486c91bd12da25cc6728271102a00cc99484988cf33b6c4cd8601196d12663cf8cfe84e3336c66f8acd15aa252424a857b1602035ca5f9311191509ae056934d022202cc3759021006e014c693826b15c62b344d88a2715522b54b108cdd12da25ac24a8499092e337c66d88a5160231d40c194be84d702b49a6811101661bac810839920fa1ae49f68679297e3b6c0768b01133609ac506860104e245a400883830926422233cc0530626349c01b835b199e19e472c8f710e3e2fec50b89df134233fa33cc313159e2b5c858871f0c92257c851880f016e2cf433540b3822202b437d832d006e4d3433c80b29013042c6dc4679a69a044405686fb065a482472e86b9006e2704404879f0cf21e5c13580eb13aa1e7c9bb92650f1612ac6ae86b7061e179c10d8ce493ab29fc5258a610e3e1f7a404d34d015a044437d9209065a270401b8acf14ea297ca8991bd26ee17e462d8c5322a6202233cc0ad02221bec904832d26ee541425585770af61814123810f24ca506484586790add27065718a73150e4ddc25585770af6179c2fc80d7237a21da088c0ad269a529c1378fd7022227045718857267927069a680f7015a529c3cc8fd7006e09bc0888bed138230dc7b1879f1e6627527b1c85725c93cce25b8f3310ae29b2799cbed1cb30c4472c49c1959e27045358acd2aa239663cf841f1fba2c425f6c857204252fc02d871f269e29545978ac690af579431bc65b26ed044601b80b380a636846678d27264a4fb4059917b0e3e4bd2059c95f12ca2fec44988151cb23dc4aad40ad806e4d344bd80ad294e1e643c98fd70c6e194caf195e5095a311442b91bd022216c431991c30af2035c075827500224c5410282410e3a579c9ef8d65061e014c3a180b317da00840298f6314be27ec4e18a5d1e66292a7b1cccf00a64d1c7ca8ae308e62a1a059ca65149229cc36f80b28223529c9a687990ca6579442b91bd2bc612b47eb897b0ada044405b80cf018a18149238011262a0814120871d2bce4f7c6b2830f00a61d0c5f68a65149229d436f943c97db333c0298f5715c6297454384731f2904462bc81110c7d215e62d810f1e3518dea53934d29e2584428c41598bf217149fe40ad92f6397401b86e3015a1fbc3c8826b01da2fb49a686b90dc63d8c8de90cf00b618dc8de83ed0caa4dec5d98f8109120c3c2d881590d15016e988805a8997132c2bb463780a6411c992810b07ba5032135c6370af102b6371897b0f2e02b42bc857b258e18045068879095e00641358857022a15ba42bced10dc61ae49a686450bb2470c28c8bed26b1146686b805284d7035428c8063169d02b63cb8111015a179c85f40ad8f2e043c76886e30d7225ec9a690f72c5a02b45368a6114e629d43cf91ac815b4d3401b897b0d721b8c76880d70f2e043c87b962d0c3603dc8a2831122ba2b8c56b89f314562aac52f826b07da5504181889b113e337c20e841b18be2dbc45f80ad1f721164416815710ad457686c896d19be53ea8a2c6e3150e2a241f68f7f286543de9a680531dfe435e69390470216433e53691ad14c142fe2bb954923c142ee3a494a896e32a1c56a8a5d0c922dc25aac2f316a942c638f917a9f2f1f8c3f0843b0c113bc69478ef11f2e0042622cc4501a940562348f049b7329ac537871f22f6259440a83a514de29249f68db8981b405460650ad8cb6246284cc65d01e1275607b8399072e292c3ef89d4a0d756dc8ae92ac9fd3) (ReplayFast.packedGroup 6 0x67caab4bf78ada39e42b74bed8606104c18c836119be22fc750919b15852ed66358ba9973e2c3ca568b698c6615b259ec32319992c8e7ea946895e303e493f49f997aa33124eac65d0cbe032a4e0c6df05fe1c9c65149bd8e16031408d49b383e60c0c453c3d7244521ee7b4856b19720794653930b0bc91f163e2838b14dd1a0e2e586758cea15ba2e1c5c3263d11b600d8fbb0d060ca44448b571cd2173c8fc940f15b60a541e8846d07f24082341c87b0b62173c8fc88a70d063eec07893870af2151430794f5095e487ca0d48a795b6006c56e8e6909ee513419087432776346c2f388a70af121ee01b89b31cd213dc43d92d7259526ce341801b15ba15ac4d9921f1ff63daa4d9c683133f3eec7124889865239a44444957a9322b52444c9191f764d2ca078ec50b5a418c00893091af900f619480ed1dfa3ebc01e829d120a2eec93689f8903715dc2bd86051bc114ee3718c7a852f0a5ca3285ab0b5a1504008429782822da2119c08304660a5a236c3ed066a00dc29d889308da206c5788a591506487ca6789b288db14ec66f801b15ba0fb419a87ad15ee3b7c236891915063a649c18b8b136e309a236cabf0f5a006c56e8af7143e26a44f38edf006e1e242368957016e22248db8a8288db0cd401b8fb30ade11b4331940e92af1e242b683ed0b6247e462e904b12ca10446bb488987da0cd43d68fb31c26104421b84351ca2004445e906317f6427a40dcf1b15e202dc5418341123207cc32a8ac88a77006c56e8edf066a287c4d489e7006e1eb445f895f12da0ab4208842327060ca429d8f1b10133ecc709453b86520fb43d68af70f6a2c442858add143e26a44f38abf036216fc29d809516ae2b423e2cedf00a60c4c3e2934d157e0fb419a87ad15ee00dc559916d0b6a0e3ca6f941b016e3b844cf47c580a60c4c19a87ad15ee287c4d489e71dbe2b7420c810b055a32b41c78cdf15063a6407c847319091cf62ce820f182215bc1a98489223516761aa859d06b114e624786ef0a7119163d2874b0be626ba321d375199918ee19095ac8b3b1e24aca911a88072d94201859c8b9719642e5459d8bc62d94600820f0b3a0d5c3c4911b0c4b1224345459d96ca083c2f18c010ad21672254c73f064612a45b287bb041e2ea41ab859d8d16524c2e544a986460984600873d01a64ccc40d878a889b292c8628a788203018c39e8100888f16045344139815a03ac13a92371aca3b8c1209266815b50240568bab0ca615e430b95b70fb23594666824129e604e21b8ca49095229c4086844714ea3dec1b84447888e29cc2548a71089a319a272c7e10fc610ecadb444d8fd617646bd917110763c9a223ca49095229c40868a6d0d962984518878f088e299c00d8a750f3e085a223c7a112862f4453884470bce18946138a74888f29c44a58b6f12862c7422380d70d96089422683630f06222434d444d8822400c3f3874311121a72223c6cb044a0da41b3841120061e0c3128def19d104362548a7114c229244ff8989138e190c322810d14e61e8431d89451286253c5fd88c717a220542238a7525fe481489a8c27066e30c46bc82fd0bce15e406b836506d21e1418e8221104e2c244298b2d0ffa04bc2dc84e50b39111e5308a49095229c4322810d14e618ec4a78815088e298c22686a19952035c5f54447946212a45388a610c8a189435080d7088d1a868bb875716b20044256857a888f45dc3ab865b1be22d64208801106d2086c22346258c06189233cc4111be104362548a71146216145348a710b0e2994587810d173d19162548a711142253c31d8a488c87299c2548a71146216145348d310b0e2992254c39b095228c44d18a6515ca00ac71e44a994922984536839b146212a453586c1044a26244e3879714de0c0c61e8a7500364d343f48a6714d229cca8a8c6f0e3e25844b281f102c6190a254ca6d044a28c44ff8989138e37fc53286cd00823da45f080d714de0c0c662887318162c747ac88c106d20d9c591841b063a0c6ca7f43718f964bfc530837114da12a43e8896d189618ee7d18a6b0f1e1b8426cd25514c912a653087cb25fe0dc4536879f0f4a1e9c5398a6714c6196c254894317a22c7468c87d501ae179c2bf8cf3095623b414a83ff26ea4e62254cfa30f1e29ac3708dbb14c90dc636583710efe3be21b8ccf10fa1085e5368a490f9629bc36390ce83fb081432c804901ea020443c86e315ca1a1c1cd82c1245a08dc0fe41ef841609f2015c26b010a07bc01586330bae176c2bc857712423d742b7402b810a09ac2b5856d005611a4016806114124e4c5f08bf724ae10242b5802b08d215b41358085005a0184504939317c22fdc92b81ef0fde4d3462d91bd29e6442c64e821704e229d210bcbf70ad611a43f7934d042e0e6c3cc86a126ee4c944048052842f3d9c1c2849305d61c5a015c26b010a15b42b58c9d03de1fbc2bb857b088a1804302806100be00448e58741005a458c00c821700561e641b8878a85cf12dca898a5684e32b8c5678add2a26297a015c0490f2209c411c827900560b9c38b4271a8061bea0f7c26b03de15dc2bd8605095209c48e58c60895307bc2bb86050c0200443c98797010a09ac1c786fb0612175c2ed84450ade458ca01444595fa28249ca430984d615ac2b6916f0c8a4b0ca4541ef8f2e))) (q (q (ReplayFast.packedGroup 6 0x44ec8e88bd980361e2c0ea94f31e5615bc3f9801d0f252ef6a0785ad28420a5a5d2d4e128392ca681187510842457a4cfc4b7156d23be94f95d511de17aca3084b7156123be55985eb157d1c263778709091b1954343868512ee12342418d7c903f195447c873312ee1a14138d6150e31039637794a68087010c072827106df19543778ee518b509c6567836f15ae297c360881f14ea07cc56e8271060623bc4888f7d08ee267c029895107c62a224a8c56b16ca0ffc4a8499f903e010c025495186520a54734891907a2198c055856e91df297c567881f14ea0dbc56b80e504e22b7418186c103e6010c562835d17c620549b68267132e089401f80531512542c1948e6911de2d943df82951c4e24641e88411086e198c724919b137a291a477c8ef07aa48341a0848b1fc523be1948e6924023eec895440b881654521b7c0e50dd2207c021865b13461e2c1b7804b00a654149ba84a120e10dbe9f8836f2241207e0728735159e039452f8ad70d821924477832106462a24a338225113e302c5b7869b19d214c424a83212236116c25894730af612740d088d50ac2207c07b801f198a2b72477c0e500862b1452f8ffb11de291c4a89467199e337c45f919b15b9254602180e511de02bc98295fd028523be1cb88eb289e4c1233ec51709ad102e477895e865715b42b580cf1632419214cc0d10e79039672e8043053203941968dad1a16266c15bccb920bd03965448e5d05323c3c53a8aab0086297c0728ae315ba1b7c181832b15ae0f8c5678f3d0686510c15b43e3844a07cc2638f6e8657297c56e83031e1e29d45448311008607640f9812300a6333c45341238cb6542c9bb9505095615dc2bd907103421e4438582470246422c0678b1881cb039472e82991e1e29d4195866503b10cae3d6840a81cb397414c8f0f14ea297c5448aab15ae1b341958acf03e61924072432b80861eb472e82991e1e4d9c52f8ad7044a29d41f1832b0b623a5c2b5856d096b043c5f043e3a37a41dc32a937b294244ea195c3111956317405b895f0ade337c63042b786861b8c32a8733177a39c214ccaab00863c0c56240c98aee15ec0d080c88373131c48a404380862b72093c14300a503961f684c717b221d448a80e5096a3252021c127159e069c57183e3008629d41f68a5f056e0c0c32a81d90cfa06e40f2897703a2075414c8ba1208e2e9491187911a890a660ea8a2d0e2a150c3b282f31c0e41346a141d994ea2b3c371833083730adc00c8127159e195489d868b092206e414e8d7c8373049c56786550d1612441f186870f221b8c89d82b70032069c823832b1afa0a640ec837d0702067c2244043856e00641f18127159e069c32a804312a2081c19286870d161b8c3c8923b06a205c424880d10ad24dec92390470526463c11f948b258a06e215bc3e3024e2b3c32a82b712a24ebc5c892470f22083c39e868b0912032a4a8c127159e4ebc82d42b7824e2b3c15b905b0e6e47a228cc0c50ad90ade021826b024e2b3c0d38ae314ea0fb452f83030caa010c5558a470a322d3c34582c3056e0794b0c88751816317c79788c10672014c228830f165114660938acf0a32238e244937a8a33297c0218aab024e2b3c0d386df09122e943718e250a310f8e0938acf034e010c13583e30f2e2eac470cd590912267a1f1cbab0caa429c69e9046834f1fbc62041278086199401540438c36297c51589b513e612c41f18ad7183e2b3c4a887ef15c609c456e8a75024e0c8c02191bd1e36576ca148ffb09161204032923301960a54b1586630406078a021c95115ba307c56787ef15c61c7c1f18ad714be1b04258861b136a010c5ad8c5912c224bcab0918280870f8c56b8c1f12a21fbc1388a7513e626d45158a5f0c3612c45678ae315ba049c191871f0d8219246148cef0cd6079402187b307aa0d441cb81428087297c56e830315c61c7c56b86c1145626d44f9896112ca355c40a8c6b0ef255843a4850100862384471882d165a069c1f88458824f0c0c38f86c10c92014c69383dd22f623a4694895f12c225643a3880f1aae228c6148cef0cd61de40f4850100862384471887d105a2cb41438417024e0ec24a8cc1f12a229d42ee83e315c6297c56b8c65151208945678add18de079438f92930e86411c3cb83231cd2346c6a8829d1d3e58ac0f140158336005268dc3230cc657f4065835699e70c8c6a8829d16663a6a4a8cc1f07c62b5c19a827120a2346a138ca5f15ba2b3c57182710e3e0fb43bf8950983f36041f1c3e30cb61ba4a538ae3183e33cc13889191cd533ce60f86e9294e102e2058a88983f29d439ad5752a6d0f8e52f8add0606196c37494a715c60f8c53a80e3151236e438e873522f2014c8a18323183e33cc3829565214136e63748687040e129c837440b95ba2b8c52f8acf04e207cc38f86d30ef6102c02e4d818cfa1cbe32a872e9afb1c5438c854309f1346e9a68a751af6346c377848f0e1236026bdd34d1aef3b048de811502d9346e9a682710df31fbc2ec86f89a3310646a6810b12e6292440a8eee99e70f2c9cc95f305de1ac2672c115196f014c3d38cb699bb0f2c21b8435002132de085821698f7395456b4c6b997a2b72630ce1117c1316e3f98f5098a71bbc2478799022e15ba61bc3d51ded3046065835297f31abc25685790fce) (ReplayFast.packedGroup 6 0x6145a18251177e39065058e5d1eb136ce3d0959297b32d0c50f82510da61b7c50b8a0b177f55d4023959682332d0c50f81190da61b7c50b95af141504665a18a1f269a28ac0c28a270cb60464a55932907aa0f74208841f140e37a48a68d5096870614513808d00d601a40338051009a023c0278a1f177e546c38f86d30ef2061451389ff143e013c028806700d201ac0268bbf2a361b4c38f8b429357023404489aa977f287c4ff8185144e023404583ed08b2046436f925514152d0e81e89308b931b742e489d8913b1e3c2e4cbc31ec906165a18a170cb6130c3998185034e100c13041a791f24d4c3998685099e143c5b29258830b09442618b43142e069cad5865b0e661a1447c89ff103e25dc2c6801b1c821c5438c95930eb6143c0c287f50022281c2e485ff177e486496841a78e6623e432d81a7113a207c4bb8b2717b1227632d87330d0a23e4057889d2a952d0e3968a23143e1b4c046808b168602bc9d38a071426046422b94ab08320f546d995928233130c32d808d011222fc4608c1b1aae04626d9c0af140e0234045808f1b661c743bc8931126e306c40a8f6508ae07942098f5a9b6702bc503808b011e1f1c3e185b10fd2010c2f584190c62241c9944b438986287c36986650cb60944046808f13fe009c43a8c0b1836317c4608931132e52ac3bc900d140e0f5438e874311da1f1c3578713168657c2396ca1f0da6130c32d808d01121e3c4a58d5718160466806811904c9130e027805100ce01a4035804d0986546c35c8251011a022c0478e6b14461ba450f8a0b1cba1cb46d98a270e3e3d649a680430ef21e7c498892f126e306c5fd88151eca1ecc22b81e507aa107c7adcca714053d6650985832ae227da6d9d3a71426160ca3a89f68e5b09447358a230dd239745058a1f009e0144033806900d60134261951b0d72196c4ff802710ea306c62f89310e5a289c7ac8f2d011a023c80687790e861c7438a960d057236ca7acc2511426160c4fb832d0246265c5034f2d8fde401a396c08d011e1cb2735cf2d1296302c7354f2d809e0144033806900d601342618fa32a3539ae26186b904a20234044802704ca37de10d8cf599ea2d5a6bdcaf9188652aa67ac8db223531f6240856e91b7196c25586b70aee49bc2bd44c389861b9437186b91416288c128808d0112160450985770af61814932878f2556252c10d9260898712543728a0b0dc61ae432d8a1f14460234044808f19ea252c6ab8c0b11b61de47b284c30e3a3d6a63dd015238930163678adc948f19548cb47b19b821ffa24cc0cb0ad9118e379906884db09b42dd85b9105109b63da87b107e21ca441441d980ca470c627404383b2010c56b865b1fd9010e231804303b2003c5718add1f1a2b3c38f826d1622257c407921f15120c441f690a3016e1262136c04303b2003c5718add1f1a2b3c38f8463243e2a24188826d07da39ac8de85c528524f4c63e8f2d08ee004444a840916b631ea231c04303b21bd45ed8a7486631a1434384910402082c8f4806483b309b47ac87ef15c6118c6bd8add008630145ed8a7503b22c4c1988ace83b3010c1368c050f320e3c5448bdb14ea3d643f78ae303b2257c449805d03ca37dc5234c0584da30140214f5984da010c3c98c058de200aa0ecc1d90cca291e015826c83b32b3c82d9077275e0762231c26d148e2b3c602804304da17142318f3d8402082caf44a4784da50a42e2866523d909b656280432c6a1bd4555800f0b0609b45234f338de239ca797c29709ee4dd2795ce490afd2c2e4f589ad16153c9e2c08a9c83cf0ac493181e69e4755acb1c4e779f0239da138c28504e13c3e62f8f038b623cb2333c88105ad118e32a913a83cf199c0f3446188c2118a772c5bb17fd3a5e2408afd0add39c6104832106aa175673480ca814f006c2ea8c6f014e173c5714c6f8036015c74b8042814f195405391f9041639c2053c01b0b62010c5b185c7013244ec98a81e5041e0b0c0538c6e8bab006c2ea8ee38b8a2d8a2eac6530036010c2ea85c70416301489d45d58036010c32986f10baa43a274cd08b00213a5e37880569b7315a439e4d6d961e2e7c0d080f48cfb2bbc2b5856f1972011c0658065093e19f264fcbcd0ef12d8e56e8db91d2e2aac6b68ae315c22b142c28a471d322b3c64f84771dc645542d886cf15f22d8c5834ee38d9e29d4a818af916c71dec5b14c9f8d9e2bbc53a950315f21dfc4a285d317f602dc64f90f49d33123c92a8f850ade2bbc56b85b1016e29d436185d307da1dfc5ff4d6d9d2e2aac6dc8ae315c22b74562871d0e3e2b3c32a8585148e123c2338c7f1f0a2bbc35c80570b6229d48de8d6c9d2f51c45704e798caa39c604c913a9c7b100c8874db99b7238963fa91aa9c23193418f88349b73360454d87f515c22b745628a7526ce2e841eb8db9128a317c19d80b71b3a36bc7088f2b15c22b146dc894518be0f5c19d80b715c22b142c2856d0ade291c8818b650bc644b402282b918c23fa2708cfe115c136ee2b6856f220600b26dccaff0f1e2be456b85810d722b3c32991a5155536063fa950a96731e241878b38978b2f143e04d5982ea05c4ae384f7016935160768385048a3b6c0084c7d8b8a05042ff85aa98df2a6c63e8a7498d703142b74c618032198c6be4c5b858605c40324c1f8caa)) (q (ReplayFast.packedGroup 6 0x1b0c0448a030f1a023404787ad0fee0adc57f8411083e252c5158d57293e1f8a1f1d1c31f090dbe50b83098de6410216cc5cb0d110ade3c78c43265109969069170847304dc0324111a47a033c923408984ca04444ff802713f6022404582b713ee161c50591671db6004411c82d9140e0ca421a90a9070a28ac06b8309117e22f43868bfb021202dc77f8a271efe4212184c9ff295639ac1ea8a272bfe3bfa16cc265022227fc1eb94ab062622fc45e88931b820cec7808a26856f099401389fb01da0b645078edb1336179c3018601145600443d2817708223ffc9944265804e27ec50985850b0227dc6e28a0a843f0e1c3798e7282230c8401389fb070e0224045811113ee16142c38a1314163b6c8b380111c5a492411c841117ba035c99488bf0e1a042405b856d1dfe0d548ef83528223009c4fd83870222284c2c08cd3141506160688b6d041248f208cc5c92509009e0c2806700d2013c035804d00a2046469a802714461b2c1288a1f0e8a40344988c4b2861061650f8a2b00ce01a4027806b009a014408c8d35004e288c365808d011e0614513821f13fe2f644d587b115fe285c10d8225140e252c32a8a0308720ca46ab87770ef20e143a1871d0e2a1c4c917829b0a823a3a10fc335004e288c0c28a2700ce01a4027806b009a014408c8d350d960234044808b011e2bfc44e894b129e355c60588151afe0994a5584570e3e087c11283dd03f610cc4588860830b28ac0338069009e01ac0268051023234d40138a230d96023c0c287eb056e1014a8d8fa31af6252c1ea8d571b161f0a15bc9ff0f5a0ada0c2c02714461eb40338069009e01ac0268051023234d4365808d01120adc1848265030a23f2184c0271446019c034804f00d6013402881191a6a0944605894b286106164ff80271446284c3d6806700d2013c035804d00a2046469a86cb011a022404782651eca087c0f2830903f6219448f836f030a23046ab87311afd0dbe5098309142e0c84acd43098642009c5118d7b07aa0d441c49364856f009c511806700d2013c035804d00a2046469a86cb011a022c0478aff1296253c44e8d57181620540f98d7f177e52ac22b83d70e6210cc45b8922804f0adc513836f14261fbc08c934d14561764013872f142e09ac2b5830916f6429c0798be086df009c505825107c63e241b743e393fe1be430d8251004e39740338069009e01ac0268051023234d415b8a27143e1b1c046890114062cbc1f18bbf1456285c43987e9163a1cfc9fa8a069203266c68588ff832e1c2a37cc02714160dbe2c189f6804f0adc513836f1456009c3a1948108221fa4046806b00d2019c028804d009e3d44a8591ab1b3a546c50389ff07aa0c4c97c4027856e289c1b78a2b0fd2019c034804f00d6013402881191a6a287c3638251201a24c460d8cdb1ea2546c3248ce914063194013436f8df21f2c397836f142d1cbe0338069009e01ac0268051023234d415b8a27143e1d14363900d125a2f444988cdb18360944332864918ea33a410d8a03004e02bc6af8a0708221e9c3e846f9856e1be451342b7856e27fc50f806700d2013c035804d00a2046469a86c7011a022447f8c1b0e5e4d34515879f0e8a40344968bd10fa2104420f8a0327520992397c8ff1836240415b89ff143e019c034804f00d6013402881191a6a1eb4128872f145612dc50b8dff1c811cbe15b89ff0f5a09447208a130f96564c2da87a111fe306c4808a1f00ce01a4027806b009a014408c8d350d8e023c6ff951b0e3e1cbc8e94901856e27fc0338069009e01ac0268051023234d450f86c7011a02241c5826511fb0894501472f8f96564c50982b713fe287c0338069009e01ac0268051023234d436387ad04a21d0c39788fd12022fec6ab9515142e390447f8c1b143e019c034804f00d6013402881191a6a1b1c3778dcd03ca3d92397ca130f96564c2da87ad011a022c04786310bce1f9c2088e410e5e1de449b881508ad1cbe38e871f0e5e285a47fca1f00ce01a4027806b009a014408c8d350d8e0234045808f117e23fc49887770e861d145159593269a284c2da86310bce1f9c246c41108ad0ade50f806700d2013c035804d00a2046469a86c7011a023c15b893112be1ddc3a28a2b2b264d343d08c2d14250ade0338069009e01ac0268051023234d450f86c718362efc5018d19091a094472e8dad133609ac15b8d0a9a33019c034804f00d6013402881191a6a287c2468a0b17b2285c19a825113ee160c509934d1ed228ac1f684890e8a34649bd8a06891b287c5ec8a170dde019c034804f00d6013402881191a6a1b1c24681e51b9a24dc40a8e6b87da52aa6e6ca1f011a023c6fc8778891b287c5ec8a170dde0cd40338069009e01ac0268051023234d43638251011a023c7b28c1b12621de43bb871d0e8a28ac00d848c97b3019c034804f00d6013402881191a6a1b1c046808f03e61c7c61490310ef12efe0338069009e01ac0268051023234d404680891db12d0e0e88a1c8e5b075410a45c9890215aa261c4ab103506161ea94aa8233130c32d81191446061450b8a1f011a023c36e85c913b207944a586871aae37320c2c1190e5a288a08cc1851686289c32d808d00d601a40338051009a023c0278119143e2f645df951b0e3e1de44978bfb216234f45034bbf8232) (ReplayFast.packedGroup 6 0x271a10fc35d13ae272c10f89c72b6a226c5fd8c5f0fc122762c189d28fc31e8462e8edd2341087e3d6821f006a278c0198031072e0e544f389bf138612fc4f9934d167a2fb44e744bf843e0e544e1803513c6279c1cb8033005e00c420f8369113e302c66286df2a6e274a1aec21f006a278c371865306ba0e541b5d2130f150d7601a89e30dc6194c1a189ef003627cc4e395b511363704029878b26ea0cbc44e8c7a843f00d457289e2806b0dac10f8b4106d6087c3478033006a0d74323864913be41dc25f869d0e8617ec4f9874513cd17ee3f187e122d656da1aec033005e361448e835d097e277c4d385fb134e361448e88a106d6280c1c795b494070dac10f8796934f0dac10f89c7134e361448e89c306ba00cc0178cc513cd12fe48e835d06d6087c019802f0f261bc44f38cc513850dae4f584bf13e6279c3618aff043e00cc01880351296250c5b78b1d0d361a743c187431b3e1f8c4e5841106d512fe25f89e693ff18044cd49f781e64c5a48fc585137d22c62c089d28e1b3314605894b13b1087e38689eb123e271c0198031006a36ac4ef89f71296250c5b78b1d043e272c6548367139e1e0c34d8d3d0d92172c458421f8e1a27ac01a80331b56277c4fb894b16de247c4e3821f13861b2c6c286471131087e190820d043e2db44e989fb8b0e26fa4fbc91f138e1c344f5878f0d721b244e991a51357123c2e5856e923f1c344f5891f0d86279a48fc70d13d61a3c01980351b561e3c4ef89451296250c5b78b1d1b0a1a74ada86470e861e2c62f8329250a273c6e083d71e862c0c59c44bf806600d43618745097e2bfa386c033005e1c344ef891f13e626ac4f384b70d7631d44f7891d06ba403c00789c29357271c4f3891f13e61c344ef8033096e1d1463a89ef16de02bc4b78d4d139d247e38689df006600d400d87e9269a275c4f789db13ce1aec69b951491fb2ccc14e9478916f151494a84ae8e1b00cc017870d138623f44e388b713e6006c3f4934d13ae27bc4ed89e70f4216d4363927b18b923f638689c3006600bc01888b713e64d344ed89e70d8e23f44df8583198a274c43986ef17362c740718d8523ca272a47ec70d269a01cc72e9474916f1c344e18033005e00d44f387450d8e1a7448e835d19891c3634786f10e1a271caec83951ce51c3638689f3113b003c4f7879f0062533c4e595b50622355444d83ed1e1d1c36378826f137e003c4f7868f005e00c400d940513ae276c3d085b5036222744e38c5d12be1c340848583016e22c677089d2913b57641ca8f328e7f3e1c1058b648e5f12348d245fba01e270a246c6590cae31aa22fcb8f20b510ce18d93028813117c75a416d82da0dbe4fa87a9156d04ce3bd87a10d2a2ac208fcabf14a6478c662408f887a0f346f48e690279023635c868515cd022e14e8295027a04cc2768064811301fc0408cdd2be501ae8ce89dc80d3559c6c740678dd6102432d87572b6e2fe2028d5b7255d013e38f8aba809b010c8108c3b2bed009e0448a23004e27ec026800f144d013601389fb0112288c026839513fe0e3c501831107da39ac45f88bd11262fec19d80b70ada16c43da90851b6501360448a23004e27ec046806b00d2019c028804d009e022c5098799001e376435c86f1144e4c14505951b143e1f2c38f9593194637446fa408b811e0224511806700d2013c035804d00a2022c69a802713f64d343f78a2b144e287c70784b72a35023e04487971445022e047811f144e1e7c01389fb0112288c375808b2c5e2f6c50189ff0622107c73583ed117e36344498f02823f009c4fd8089001e288a047c02713f6022451186eb1456023c8d38a26811f28ac0448a23269a284cac987a10b6a023c0448a23004e27ec1ca89ff1ad639aa047c0891446009c71f89fa8113013c028806700d201ac02680892a36023c3678a1e811f287c027805100ce01a4035804d0112546c3c7894f102a252c6ab808d011e10cc3bc87430e3e289c3978a1b023e1cfc515411f823e009c4fd823b011a022c246811f254a1f9a044c11f011201ac034806700a201340278a1f06de227469a86c30caa2bfc4a58d57201a1d0c2fd8714913b0dbc50f811f04360224501802713f608ec11b8653231a27fc188889d14161b6c3c78943163a0d9c06b8581142636542bc489d88ce0dbe50f889d0db60dbc505489d8e3a287c046808f193e1e3a1b7c02708c627ea15bc48f1971047e08f8a0b056e161c4fb42b7856e0dbc50980891406227420f84131456281c3019177255d22760448a03004e27ec046808b08ae22fc45d8cdf17a2227406b8c8b06ca27fc1878184913b2fac2bc889d14550ade08f8a0b00d601a40338051009a013c69a86c9056e047c505858713ee0dbc50980891406104420f8a2b0c062fac3f380eb220122762f385f90fa61e94507473f8112280c046808b083e115a1b7c11f0b02282a08fc02713f60dbc08f8a1a88671b3c57c8bcd20190dbe01389fb011a023c50f86c308661cfc5138aff1296253c6ab88150ef239ac38e871f06de27fa39fc6c30112280c046808f056e2bfc209841f1296281c5158d570fd61ddc3a18f96886710cc5138a1f0e5f1b0c0448a03011a023c15b8aff0822104c4a5894f140e355c40a87770ef252ac3a1871d07aa1be646982950d132d943e34433943e)))) (q (q (q (ReplayFast.packedGroup 6 0x145e5248a650dbe29ba160c48f0a3e145c6d88f8683df0b040f7473d81a20e2439e4cff870e39ca66cc43f1fe11a363458fbd0d19334e2c38aef1489334606985cb29220192660c6e7020132fe52f9469149932b6a2b8a74993f06842b04c7d8cc61c62354c8991daa1f9c1c283870d52092263dca671bce2a32634c16111e9315e087856e98872d1c68a4c358282412c1e68d59081d30be5708acf179e2b5a616c7492995308e14e8fac8b6f167c2cd89eb0b6e2092604c1af035652944104bf9898e226a5f8cb3f0ff12fb61f590dc91e32e6c58e88f0922f20b441046918d22453c337443392da1e0c48b426d94ae12dc52a4007800e10ca013c02704d92c2e0138b0a83cf009c0f34bdd804e3f2a310c007004e18825ecc02725a92f56003802721552f36003802721752f0e013800729792f06013800718112efe01380072a552e3e003802717e12dee01380071c692dc6003802719fd2d060138cc0967b009c0039608965b009c70a4b0d800e009ca7f4753800e009c3a94317804e001c18b4b09804e001c89e4a2b800e009c8db4a27800e009c65642f9800e009c17c4a23804e4cda50fc0071d85286e0038ed2942f009ca1a4a13800e009c6d14a0f800e480a0c1c027030517de01380070bed282e013800720c1281e013800718ad109601380070849280e00380271d9d0ab60138007055927ee0138bc093e7009c003901893df009c8eb4953804e001c4a948ad804e22b24f5c0071e29279e0038dca93c7001c66c49df800e009c7d449db804e001c81649d7804e31a24e9c0071ed9273e01380071dad23d601388f49397001c7e749c7800e009c75f400d800e0032402c00710091ff600387fc9387001c0138eb29003001c40047fb800e1fea4dfc007004e2c22418c007004e20c2416c027000e20b2406c007004e2032413c007004e209a038c007004e01c2405c027101520a60138828904b009c41249b9804e2cb2410c0271041269e0138cd08ff3001c3fc4983804e2c324bac5cf2b424962141c05327d6298465f8283280d247e5b28c4e8c2318447868a54916328b42888c60913b2dc456648579a822a5a25ccf9915ad039e376865b01cd0dbe1b784b88fc31b2c5684795802e15ea25fc027000e229418c8557171210a4773908d086214cc75f80710146221494c4153875a0ed40a98fa4843f1e7cac74035a236034463e40338c02181400840318c025552017c6db1949001e4f3821f13d6001c4ec8bc3000e087c4f58033005e1b746624007800e22844a78034800f087c4f587951396270c25f89bf0b0a276c00389ef006600c4ada83691952271c20f89cf13e619a61fe9170806b001c4f7821f13d61e544e184bf137e16144ed85d9006a22744f14007938612fc4df821f13d61e544e5803513c600cc018800713ae006c4f9841f0f3e0da466f896d184e179c2c38b0f13a5001e013821f13d61e544e589c3097e26fc00389750f421f844e395b506220fb444d88a117f6317c4a787b51622017470c878f0b720ac433490bc8fc3087c4f58795097e26fc2c289db006a278c3f088571142253c44ec78f0d72161c2b689d31ada129caf2939490af1e544e5803513c600cc018894706cd1f862c6821f13d61e544e584bf137e16144ed803513c600cc01885b10bae470c10487e106d20d9c6548411061e273c8a193330f1630bc32e865f027a44523f0c21f13d626fc2c289db006a278c44d88a117f6253c5be878f139e1ae442b44bf8f2a272c01980310fc2271c44e89ef097e276c0c29155061e0c8c2d883671d06273a25fc0d1072600d44f184bf065a308c57791550e7a260a44ec7e122fa271a3f0c9e7043e27ac3ca95b51142253c01a89e315f21e3c4ef86db24aa274a3cac79513e6087c4f587e113b6247c01a89e313363d1402847e18f2a27cc01a89e30c0647f23cac21f13d61e544e187e113b622c44df889d1db600d44f1821f13d6129c5878b9f22ce495469885e70022277c4eb82450dae1e944d787430d6e30d484c48b19db600d44f18b0113fe03b42558f6700224a1450e8385138e10d408589ce8fc3087c4f5803513c616042c289d31e2626fa3cac21f13d61e544e987e1160227ea3f0c03513c61f8445889bf071a26e2458c21f13d61e5444ec58713a51f8610f89eb0f2a274c07689fa8f2b00d44f186d18dda08f45cf84a7174e32bc84c45598c062c3a25fc21f13d600d44f186ed11610d76301857900a209d43b1823b27010cb637684a71845087e19689bf006a278c1ae8ec913a6087c01584be865b00d44f1835d1d92274c10f89df006600bc018832d11d6272c4e383110f2a270c36c81f31a410d7610f89df006a278c019802f0062279c32d878b1fda0c3c4e986d106ba0cb49cb89cb138633145ea836686bb00d44f1865b1fda274c1ae89db0b0626fa25fc58313b50d7610f89df006a278c9a687ef13e6279c4f7871f0f3e12fc4e186d32a260d744e386e9010912fe01a89e3006258bc89b89cb206a271a1aec79f043e277c019802f0062544c4e380e31396331420f855910e5087e01a89e30ca61b8c10f835d13b63b6caf295e324a23d9c94286b124ca0e121aec21f006a278c19689bf0dc6194c3e4889c843f00d44f18bab006a278c371821f13de529c4ed835d13ae272c01887e913e61e9425f85eb10ee) (ReplayFast.packedGroup 6 0x138e271853b801e2ada271cab3024218ac5338aaf13321c7c4898ab1272e28e42718965102a14ec556934d008658bc53d929d14562bc481a453b8c36244c55887ad0a75244e5598121155e1c7c3158a6713321aec25b8043269a2ab41f690f512be25844b2880f1126336c6ab8815239230a472a8c2d03da11dc4898a9d298e487c51c8a7b23423fbc72880bd167a107496c89be92272acc0908aaf096e010c9a68aad0d761c7c3d68ca50b061d0c51c856b1b36372ca4a85110e26198c3308c6a8c5704841ca8c3b153a003c0428799155a160c51c947515de03448aa82770a3617940ba83588a77019c3f944e382422abc559871f21e9076e32a86e326f63e0424484e302e615ba090c1db00864d340908a670a762a7437780730c56011c47fc48f04c518ae0908a670a7630ec54e453b83b6010c9a68aad0242299c720932682432e0c0ed80430fd218ac1b788ff024214ea47fc6550de2019c83b86850c7312249bb453b94720cd40ed8043269a14ec55641218c562e0c0ed80430fd20dbc3bf877b156e0fb419a8ab3269a2ab44bd8a510606584435c86e30dde1e445588d67153a397453d8913044a1d0c4ae8411024223fc3f34121a3ce048405b80d71be64682315c1db00864d345568b830fd20cd45978a390c7229ec55b8ab312f62944181862b195602dc9a3841300a60fb462e8965102a11640d2897b18a615bcac6950f1cba122413a8c188c570fb43158e0313c52cbe0ed8043269a2ab45c187e9156e18e453d89e312be224c8d080b71dc23b524f1c3ed0f6a2c442d886550e3a15ac2b68f810f1612446be81df29e518e60ed8043269a137c51c8335155a533c29dc0470a723b5226fc82f299e07ee72e890083b72acc0fd853b03b62adc4cc87430e8a195455886e324521ac47eb8a67043629ec94e8b8e83f72e0c29d87cb0fe6076c59791bd03f610cc417826a83f7076c5978a510a762adc3e591bd0dc648a47eb8a6714f64a74aaf41db965e294429d8ab70f9646f44cc8a3915660c0c0ed8ab10d8e1d140fd95230fa21f3c26f8c0b18362304498902f2a861ddc7ed87251372278a26fca39165e29445c187cb008e31b40ed8467153a01045598ab10e8a14ec8de81fb0fa210446a6805308661b1c55b9189198a079410d8d5f29a6299c3c88df921a5119e377848f09be18e42b541fb8f9614ec8de8b2f14a228e455981db08662ac43a286c706062adc4cc896d12de25cc60d8cdb1aae20547bb95431fb640bc39288290caa219c0fd833512324a320fdcab30cca299c0fd838b231237fc54e443395621d1452886c714f64a741128c2b08661f420edc6e30ca631b4597853b156e1f2c5728ddb0d0e119c5c881e5073624640ed4ddb98da2b943718653165e1c746ed95e10735376e5728b2f14a22acc29d8ab70716299c72b8965102a3ec40298cb58ca62462636c53b0f961fcc5c14b2fa99e2cbc4bd80490a762adc3e591bd18da299c89b914098db29ec94e899906222dc67ee8b70965f14ec55b8999296e299c5978a7b04aa28aa597c38f1bfd14ee29d89371c822f2a49bc4031f0914ee5c187ef155a2acc533800f14a231b40728a9d218a24dc40a8fb100a6543c29d8ab1165e29ec48c865701e24b1a29dc653001e31b45288a6717061fbc5568ab3153a43143c58937102a3ec402989190a764dd2636cab30e8a2ac4371881e850301241404b839db2010c6ed8bab156231b40078b8298db2acc76c8043156e46f45d58ab11bb63b4c51c841f0e8a1f444b68cdf19b631b45288cb52a02299a769ced317562ac2769d4b314a23b640218ddb083e26641128b83156e2e3c4758a6697071a3c528835b0f1a2acc5c18ed3165e014c05782169bb729ec6ed8ed9008631946b3928c91e3466c36388f111753b666cf8ed920ee2ac49a68aad18822adc32a8a7b0bf63d4460b875f153a40cc559805307ba160c7804ed98caa1b8c76c89029e0325a451c94b314a13b667918e009da70c642148c2a9707542c55a8ed3170629ec7588d9f0085024e1eb8a51012638a2769d34d10763ac40214b83aa162ad46208aaf155a0d6c8d58a6715663ac4029804308263b4c38e8ecf0cb62ac45c18a511daf41f45a8935c9dab160c54e4ed3a356299c1eb8c41155e2acc8368a51001e2ad2767c7c10f8605d46d784070572324c6be4ec3a85a4dd275fc83110da08b275ac7cb01ae45742f393fe970b2e145f04d95927208dc11d8d9500f301e40084b95972a2912759c8e1299e3a0c32b848911323da2741d28501e23eba739d23f17c139ae28d9009019139061cb82989c6b0acc50f4e1991d600d4a274e15a1021862072c00f01ca14e462980469c1f11345414dd1a50a0e1215bc6f3056d1cfe3798f85056f0adc600873e9b4703445b287bf1b4537363f591aa99c308946704dcb80c654826d9c6552bbd36c68b185e10ad90c9619292e29b5b0c846c94da387264ac26c5c00f102136163dd93dd163135ee3e382c916c927e655f8a9f1e5228ec529804113f135ae2088e26851b4da41464d5989124dd26aac7e91881314e62985389a83197499f49c59a821b4c4e24d4194b21b045684a198956286269bc0d1072608342ce4d318e863982690c071111a0c1268cc579248a2482366c6cd153d342e54f8a530dbe2afa366c6cd1579338660e8ce1210d)) (q (ReplayFast.packedGroup 6 0x257638e934d003625746158be2983f4d343a1801b12ba372ca4a8c1f1857146c2888f690ade1c4c73786610195307e9a6874300362f8e6cd916317e52f7e24a8c78969f160c561413995522f7c09c8b4f170b2e145fb86610cc603125c2cb8517e639cc8804b85a69a006c6cd856b00c61444a4a871327961d74adb92ac969f04e49a6801b170a137c720865520ee29cc3c592f726ea0cbc2448f811b962d3a09cd34d15b62aa4a2a93970272297472e8acd187e51d453988d90cb61d5c5f98be31afe1c7466a856b269a006c60cc511197217925f1cadb0cb624c460d889326da265c10d8a9924f24dda5efd34d2aed04e65ef86e30ca62e1472e934d1272566425581392af12f7e554934d1586390478b4b85a69a1bc413795789707134c2b94b3d82ce005a597c6972326453a578d17b2546257c2ca878695db026460f4a4f997a32945274a1f8b9e480409d8f2f209d283e7608eb1153514de8ce8537095d267e14a93591afa46742798e150aed25460628db118d52446062849f1a0d243658784a70c1e5532148d4630f1d052e2f08b650b9e48340a58290921319bc23b8c6a91fb17845b285cf052631823dcc74318f10336022839322aa0334798472d90522232314c6d703e62f7a271c3ed0682409c19c80b70cde1dfc23b946c86a30e3471c41218bd6179c51c899b14f504565e6903e81272acc2718a51060603a49a68aad022a2adc3f48121155e46aca858d9d14ce014c1ea81f301260c4c9118a3908263b4453d41278e86139208ac0e9269a1eb45598aad09c629440908303024e0dbc1a88a39022a53546478f8314ce0f542088323079637a448585d506ad045655984e314a20c0c074934d155a04540908aaf0e3e23046ab8ca31afe154c65e8743024e22fc407903d14ce22f45fd87ad06de26642ee86290f710d4639688bf022a138c5288ab302422abc38f80e9269a1cb44988d7f155a0c0c6518a9d06a218b409387af08b11cb63d6812706de1dec5598121155e1c7c08a84e314a2203c81e866d14ce0794191839715d90d463d6812706de2acc0908aaf0e3e03a49a68aad09c629444cc895f21ea1ee453383d506460e5caba83511562242c5078a2514f519de33188fc824f138c5288121155e2acca898a6701d21eb49a6812728ea03441cb8e5d0f3200d4269905906aa26ec2b9890b03ae2e4a093c4e314a204845578ab32a26299c18180e90e3e4d345568a390cee0f541ee81268cef53743d945dd864639a41ea83ef07e22094466867703ca0d441ab8d1b01a6032c67980151bd1045609084e32b062aca074cab30bba045402980e9155a35dc02184e314a2048455790af1e5a2adc1ee88b08bbb0f543968115008642bc02980e9155a138c5288121155e2acc3f7830308a222fc44989970bba299a396c043156e045485780e9155a35dc2718a5102422424557411581d22ab42718a51022a2adc0908aaf1aee1cb453395131565242655988b18e3e0c0c868472d82422abc08a8ab700862acc25b852fa9da2ac208ac0e9022a2ab2074c04309c629440908aaf0c3603a43bd91bd1d622acc057958314ce07cc3968ab1187a1d1453d8d2d06521c742978a390b062a74488895108ee122c337920d12121f1c5e88b651ad61662297c3291cd23f5c1c886fb12a2134c94495050a5d1cb675880af2a16138c09090ad121a2d943dd87bf052a422c458830b042a35ea074cab30c36010c2718a5102422abc0748ab7096e2ac43f995131d92299c54e8e5d28ea4c9a219c74b137d03a60908aaf086629ec074872d1472160c54e8911215a2ac432484e314a2048455780af14ce07ccac1804315621d143e7896d12a2203c6f249118bce246433185a68e5b186c271963c81d3010c8578053086629ec2718a5106060484ac18aaf133203a45588745165235344b789731aae2054aa187770e46287a074c043215e014c2718a510606048455780e919fa299a074c0e9071628e44d18ed48867138c021835b14a210cc090841f0cb60c0c4888b650e76267c8cd845114720f542a8928d11da0a54845939906161cb46bd499f883e22fc45d8cdf17a21f443a195bd11da014a488c4e300860d6c219841f0cb6244445f88bb19be2f443e985e70ad615b4ade857708d240dc029491189c62944181919b08a228e41ea93dd24012436559812109c6560c53d8a51155e26643bd877f1d6202bc533929d03e60c0cb1183d507d21f1c38e866d1212244462c8bd1163a20544978c831c3e2f02315cd5d26ed14ee1f589ca89c70484557862b147241f49cb8ab11566138c556934d0fde267c02144e38c5628e455993971562048455784e3008612dc29d44e38c5628e41378ab302422abc9cb8ab10c921ae41cc95eb20fa138c2d887e9156e1c7c5788ca5126224342b54af18c5628e4090907d0fd2138c9cb94c70b621d0c4aec56b0ada2f845f989f12791244e2b58b850ad918ae4898a67072a57ac2c1862a857b1bac1c782bc9227138c2d8800f0ad615b455b8477016e244c5588ab302422abc38f8e5512222d6c5f1896116260fb43bf833a92272664b178a7b1456019c021462b82422abc556934d008618ac3f78ab3156e46f438f84b7156244dcb178a6714f64a741f690351716036ca918bd48c5704845a8802a89c704842718b510c5600ac556462b9dae) (ReplayFast.packedGroup 6 0x50cafb81bb0372076e3f98b50837300f402d8acd15b62b5435d895714ba076c539932503722a1c49f9505123219840fed40f1d8a1e720dcc649037233a20edc1bb007a04e46758028837700f4571805b028657dc0dd9429090211dc2e28f1b1d6e4c9444492e683771bd47e4414380b600f4258814300564a7a0a1cf17027304e483e803d0fe604e4a63826a827304e40a181db065206ea0edc03d264906ee09c839113362c0407690251df9064e0d182e0828704e41c8805b0642034473a8b43137504e609c805b007a4cf45714139950e1544539831114ba04e456d805b159a236401e8ae32646196c9bb814310ea4db410d88da8287317c19e80b70ade27c435288da82732a1c52e805b159a00f43cc9311072e29cc46c813915aa502455486d900b62b3409c8ad5062200f457181431ee24bf432d936e8287016c5668c5f1422265c323936f153104e61888bf9167d03d63c5937509121b8c0ed809927b1016e56d921b155200f4571805b15861fcc3c98bab0de2255c52e8d05218a2a644968bd11f8219549bd8099003a4f6202dd21b007a09ac07a86e30de204e4489805b0bb61a0ca0f413981ea1b8c90d826b16ee3aca07ac14316ee050c90d826b0caa00f4543931102b215e42bb80d701ea125404081930272311431f91c32a4a4c540fe8569226e484c8f741598f261e6402486330c02181448980112aca0b8c120918f073648b462a41438caa1e4c0a186330ada3e04a79878a828719543cc857902860e3c1c5958101e1050e2bb84950af2035c32a803d15c62a1c98881392bca43c49c980b124ae3c6c2b6923d2aca46f42ed814312da337c6458a7323de2e420a1c7d10e86416c38a4139807a2b8c56d921b15522b544ab81590d8a138444887d0824f4e4c2bc40bd891e1cba039c0732c2100f609380bd007a04e49a6801b0f32123c8d28f851b3615bc24682c10b960e6a093c0bd007a04e49a68799071e48841c58538817b2b340938ad5007a04e4258934d1586006c56d86bb017a1d0c3a3874902860d6c3cc838f24420e2c20b8a9908720ca457a922f1ab63a94ace829b216a127c51281371c9e5394ad441438376049c56a8a8715b602f43a38743007a04e400d8093269a26c494b814317b629cc188810900a60dbc64288bf117a337c45282b50306369a084d34d00362d2c9fc8b5926ea5414008843b0536042485a4143824e00f43cc81bb148a2b545438acd15b61aec09c934d15862974023839b044a58741ec8495028631dc1ea8cf7123906ee566812715aa2b6c35d803d02724d3412e40bd959a049c56a8adb0d7600f409c934d037602f4522825da98e1e641cb825c817b06ec5438acd024e2b5456d86bb007a04e49a68ac30036024c07b8799113a0e543c99297169629cc05e80d701fa15e407d95b70fb21f7454c829b1d3e4dd41e98109879602ac09b8e4f0bca15b205eca87062203dc56a8acd15b61aec56184dd0a6a2a649ba8593092a523448d8cdb1262212c79d80bd0211164e2bb857b2b6e27f485a4535990a3134654410986222b5456686bb0c9226c4a468915123624745b78c591422205c45091c903da406c6458821104a10744ed89eb139614d441985931d0d02f61f580bd02120cec01f88952c3a2dbc5ef44dd86222b5456686bb1362179c2f486230aee1254a468915123a336c62c8c5f114224c48e48c8b13b63cec3bb8821089e321a0ddc03d024e2b3456a8adb0d76192409c8799071e0e2c52e88d906061e64910934d27f23eec66c84dd0b4e125424f8575250a0e1410d825f16fe1a62093c139024e00f40dd94c70036196c3ab86b10d5e129425095cf098f0ba479f4127824e04e40a2c4a7269a15dc953959f0fb2051402341279d9204e201ec12702721bd452e8adb007a1ba456a86ef159a1ae49a68ac3098e097434f83d9950e089402983d91b4d097652e8a8715b60c0c56a8225159a192456189b114e623641888b8126da09743a3887510e6302c9738c5918be2e6c58e88c1162a330c19e869b22b6322439083eb08ba026c50b44c78272049c37a8a5d007a2a1c56d83030dd22b5411286ef159a192435c934d15864a5c44e8743176223c453988d920f6131c43a4bb1950e014c6d384131d7923c60a1832316b20f541fd84590cee22fc4dd8cdb23962ec434d489d948a29741818a8715aa2b343248ce9113a2e0448e8a9911b2205461b8142824f04e437a8a5d007a2a1c56d83030dd22b5411286ef159a1ae49a68ac30f22049c4758a45252e30f43a1875f11e256dcb144c3d8fc613942088ebd1b4d049e52e8adb06062a1c56a864914e6236497b8127170130ae0e88248807b04e437486f50dde3fec01e4af588723a7a01ecd9f0f2204e456d86e915aa1bd437786b909624d34561803d0e861d1c3a48417153210e41948e9f1cd23a0a20bca5d14e62b3446c8303074a0f5c4cb8d83112a317c20b8c0b117a20b41338ef71ff900f609c86f514ba29cc3778acd11b2367c3c88adb06061ba456a86b9269a2b0c4d895390e4600f40298d8307ae265c20b8415112a317c6ab88bd0eee11640d789ca807b0c0c324803d15ea011c10d936d10ea21cc60d8c59173624c433786991bbe1dda5f1c0f51bc24cd24aed34d00361c744ae875d0ebe0044adb8e730aee15ac7b48a0d22ea372c7378d3d2369))) (q (q (ReplayFast.packedGroup 6 0x29fa08bca6114ee333c6d088a681670e64525839714c21e4c1418a870166006c3f9801b1512087c541951314fe1d24397805281670a0c543821f0732292c1cb8a611506544c53f81170166117c51740b3872e02cc08bc39914960e5c5308283150e087c541951314fe29ec1f68a7d0b6a1ed44b08d570d3214e408b8ee08d33292c541830314f21b7c651871d2c22585a141c793294e0a0c40f86988507173c14146998f2629fc6c286e90f261efc1ea8a830732292c369839714c207cc8d38a89294e15b42b580b708ee0d048928895117e25b46058fb10d32014a374d1a71512529c4118a7b072e29841cc8a4b14fe2a0c36981f314fa1f1c5b288fd042a1f2454095730dd219244b5805314220a54187828d2be51f263e388fd0bc22d948d394a70cb61f243c5899f28be00b4635481f87320e5c40f49939f0215b42b580c5019e124432c91da850715b400d8399072e34e46c283d507820314a828da105062bb46318992945f31fc247848c8dd32a0c04891a714c24004544469995060c0c53d8a7d0f9655cc12886d304ce00fc09144d58cca29e43d684d5297e160c5c28a3289ab29e4908821f272e3e24525951314c1042608481451d91042600d8a7b269a29f453f8a832a2a25846ab895f19b6203c38f8a33043e2a04ad38c2d0816192472a84770bba292c61d86f514c20fb40f681090e861d7c3ae8dd3002215342a7817909aa3afc24a8698821330ec530821f0f5a04242b78da10dd1177600d8a7b269a29f4541951512ca20544b08d5712be203c38f84b1043e1eb44c695131b8e3bdc7798a610e86452c2a985dc942b124471e49e594a2006c52f49df8456106c1b141338d1e2f344df87710a4a04ca4edc94f102a250c58e841d02fa114a4c8caff129e20544a58b6f128a317c3618db50672409c18a90c9045a1a5a423c76b179a05fe228817f08b10da64a18bd1083e30c4a8883691df220c418e884701bd0da636582250f1e2c7c1b4491d87e24f8a48dc7252b8523c63018df0918326e48bf489d8ed214a43d9882d07de2082448ca39151a10a418c909d17a920f6188894518be0cec4a7881512862c748608c8b1ca2209404d883c9113107c036861d184d01b64b9881500d920be55e85850b0228fc6e28aa28c5f0b9c0dc407380e6222451f40739aaa3904536897b15a24d3455e801b15622b543d085b518ba0fb44af896112ca224c6ab8815230218bc03989e50e3a195429b8b390f1501ce9a68abd00362ac456a85b50f4239045368c5d12ca20541f6897b15a21bbc4178073257d22269a68abd0b062a8c7769068906748347d0953311f108764a18b1d17a2251403b821d097d2026404856d106615ba42ec2e70f5a0cd46a3885d1112179c2bb8f69122611a428d802d0de25562444c043111225ac5fd90850b62244a444c2e700861e7c6138e7e90bb1eb417381da90b7082c7c3484b802218642bc91cb13fa15b42b78ecd28c920ce28d85e502d22daa01ec03d0e2d14de2488489091e006c83b86550f1614dc01c44679bfe3d44910846690270a746f48e4f18c11c26579937a8dd302dc7ab42e7a69a010c38486e9158e0b9c5408ad10e3e3962173c7090dd22b1c9a680430f3e204c90f82e715a11ba64198709269a010c0858053066a00ac8b395050dd20ca476d85a71cd20044a8b93871d8a3ecc2b690132ac51ba63cf87ad297e0c4420f86e91ee216c45fd908490674d34021870907da1e7c3d68813243e531ca5f95290622107c5c587d10e8a26a45b8481380561c2638487d78de241dc32a83308e134d3402187090216359c02947499b822172384d34d0086042c02987090e5f238ca144709a69a010c085805307da1c242d885d70bb6470ca1985e70aee4674a9747098086042c0298f8126f51ba61f68311083e1ba401189a91f6a2612374cf1914551b6620f8b8e8d7f0cdc650882c8d3f0fb44af88931fde203c58a864912ca205435f866b13be326c23c81f503da1fec44393b31041188e18090748c0b026c1b2424d80a6042c021424b84960934b1582f11d3d164e8dc8a2e89c349e4ae744dd949e1c7c55090c514a9105e7a295b687b31d843b192870022497c87189910afd0dee256837b0afd05463d08df50f6a317450a9306825f02740a8812e84bb006c38442419bc24a2a110cbcb005106ee78585151e2106e601481b9037508469a680430aee15ec2f380d711221f5a0ddc26b1ee506e601487ef0422529c37a81b911d6583c9a68ce5008506e67b98028828720044404139846a308a026c04d0365016e3a6822119c500f627a8010805304e402d803d0052050c375962f2ab21e4caf2802b1ada2c3c5cf939316d1050e0148139008e18d402d813903722912074c5770af606845f1404d904e216a014c02900b600f402684b10df600acaac404d8052297401e805b159a2b540a180e912ae06ec0268e4483772b8c56a91bd16522b6c18186bb12ae2dbc66d896f12623f0465083371b8e1ddc41687212021013601e8ae300b657dc09c802914ba2b6c181933d008e050c8de8acd15aa1aec4ab84950aee179c3e7896f1aae1ddc2a68e64805300f40a1805b159a2b6c56a86bb12ae00a4258921f009a2a1c98893d512da337c66d8c8b102631e2014c13900b600f40158d47005106e6554802b169d050e02d803d15c6) (ReplayFast.packedGroup 6 0x2a7424795db1e82491a23ec3ed14ce11dc5568093156a16145778a3888f7161451c43ab8c8e192455783518de64692176c3cb07a6100400b427186520bb41788ec507962cf41c2417b86521524098876505da3b1494d8b3d079504c62a4823d0eb63a3c1c240b9955a024c0988ab4813b0e9404e90af1572104c53d8483128a370455b8093156a0f5c4a788151566110455680b908b20c0c52881318b022a745568093156a16146e28a3881730274241894518be370455b83a5215e2ae42098a7b08822ab464081e501722a740988e29091e3c7a098c483128a370455b83a5013a42bc55c841314f6110455681b11472069418983d718be0cec05b83508173024c2c08ab4813b120c4a28c5f190207946e08ab706260f5c19d894f102a250c58e894b16de229462c8ab32182114c2288f9514a2135417d877b01722abc32a88f90e663c7c35c86e70de62ac454e809d04e20eaa04ec15702f602740988853109e209c5e68bc6817306940ab83d70626024c55a899903da1b3c05c8f8f075605ec04e813110a2214c426880110162d0423d866a8173024c55a86cf016e2664442888110fa20a45a0866b08f611f44008a9d013602e46548a3906a229ea26ac3d70906253c40a84530626251462f833b02ae430464088a5075a201c7d544839566024c55a8af915fe1e3c5578ab10db6117a12dc3d7062625b44b589731126312c452881519020cec3c783ad1f56114c860845104b6055c166817b013a311a22fd25515391136049878f15690d3600d8093156a26644fd8a7b0ffe006c3e58bfb1b8242c453380c705810b661ee87a301262ad44cc86dd06062ffc3c789451296253c5fd8d57102a349448d891d11e90b06557801b159d08de197917284031b94329875701ce4aa4357843d046e46ba0b7c6e50ca6129c07980f1090655f423a416b8e321c549d885431ae5056610086e71f99048e030816a822f15ac2b6848b1ac50426a8585cf02124dd45de40f580e222d2059cd59167102163248c7705ba3afa033c11715124d3453e8123150e03d40428a8100ce292c53f86c1016628cc2ee8e7c8247045c54487e90f2e019c05987e923560e6a08bc0851502019c52580f514fe048c5438a83037229f43e5811714f655cc4b68cdb204625cc40a8971102e208c0598a33131a05642d88b65054205bc8cd8ef71d0e02bc21189cb07d629820acc08502462a1c54181b914fa1f2c08b8a7b2ae625cc40a896f1aae2a043a28067149603d453f86c1016628cc65e8fc51ded045e0428a8102462a1c541874501ea29fc0338a4b0166045c27f848b12ea29841cd8d2d0f321c7400e4117822e048e07a8085273e2a0207ac08501ea2a240918a87043e2a040338a4b05822a0c3a281590d0634f4077914b199e0c0c86a4159810a02cc03380f502b22a247b488e3196d0b0605980670f320e6c04280b300ce05641418e7317c215844898569058247bc52342c18166019c0ac8a791466470c35542838f323da42b7834d05b1056602386ef1bfe123c26d839b093e26ac95e40f58166019c023934d01ea29e437788fe81eb4d3407a41238166019c02381230f5a06e449b853882471eb408bc1b90245021604286e302b229e40598a3300561aaa042c1590506045c53e80852bb63a7208bc159022d0a0e03380b3102105be5448067149602cc5198a77199e4b8469940f581ea29f20acc0b300ce54d2091c0b31cfd04262e78a1f0f7a0f02033c1090246019c54441238f96048c7a58108824704243758793024600ac5d48fec8247042489b86eb0166495432980490662130c0188d9503de470c91e95e902b23462084c10914fa06e49a687ad297e52dc1738a608213186c0078117150e02cc6ec86f51876298442e801b02123e1424782c11b35045e53c80f5a42202ce059811714c102ce07a80b30f22034481d8e4114f629fc09185511f122a0401a8e1915060d5454394bf03ca4d342058a7c8247390453f80d101ea02cc3c886b91c7e2a0c540864922aa15bc2d88da308ee2a1c10f8d12822f03d40598791022e1bc46ec8e3f14fe2a0c3178a7d09aa003c543411781ea02cc3c881171bfe2b945418a810c5e29f409187e915121d14226892d17a255cc049885f09fd048e5418a7914fa1554525898d150e1fcc10f83ed003629ec2da8c5d12c225946ab88151c1e270477990ff108e1c940d789b8822f292c0598a7f022e2a1c1418a82816702cc3cc4117949603d453f833515060c0c3f481f3022e1fbc0b78e5d02461bea0b7c0f50f22292c53f81f315060c0c3f48a890fde29f44d18a810e8a34b438e816f2ae6510c049416f8c921d14369896d12de203c60d8cdb1aae19bc13389490eee11dc01f8ddc81eb41f44758a4b14c203d453c8f51150629fc1418a872a1605ba141c21f2a2505be07a8a791d922a047a88a7f0c9223ac530907d149607cc3c986b914ee439c4cb8c930e3a22543e08b5b11fa242207ac8eb20fa1e4c07a8a8720a205bca85865b1b3a3d34767416f89623d4a07ac4b1050629f44758a6120fa292c3c987ad02de117c54186550d321f2c3a480f500a51a66541821f14962a246378ed90b6a31749a389610822355c6848e0e88bf05bc258952c82df087c4758a6120fa292c0b78792850723ac530907d14961e4c0dc862f043e05be0b786e32a26)) (q (ReplayFast.packedGroup 6 0x186c4cc8131151a5734857896b12e62fec40a82f1156e23145be901d0566142c47a42f182622a3404e8a6702f62e643a185e7026257344b68c4b01262ad4ae5878e82631d0c2f3813114f64a743ea896d1896113417886ab156d0bc635c85e70e86024c55a87d512e620544b68c4b11260bc455895cb076f1a3c4cc86650ca609c453380a9064646a2138c3ed171e0c4499741318e86179c194827123761f3c4b68c4b05e204c455842f181262ad457f8ab284e320ec0bdc7d905e246f455c8a0f0efe15243a185e70d5625144a18c5f17a246fc53d832904e205ec3b2801114a2196c0ce81a11c5630846a183b7070a0f543de8a670d4a0ce434381f3155d1aae5598093156a1e3c4ec86b90db6572c5288833153a1ccc71842f18e86024c55a87d91572179c01982f10bfa26ba326c2f32c0117f65598093156a1b7436d86c32b96294454e8ab10ca62e9a2eecf791af908e617981a30a92004206ccee7213a03644c140b381662eca045c29b052a022c00884eb09e608e22e0cab104762942281caaf0d7a2ac227fc093156a132637086cb0dae2a7455884b3a4aa2aba23ec587147110765468b1d17a2224418c908c81b7036c556431b8b0e2a720f5cc03093107a61a7856c8313033423d41338c9224f45df40db8126161455a406f81262ad44cc86cf0e3e0b3c03780db15f22d6c6ab8b6f0c92002c114831b128a250c8fd8b971bda31dc5fd8b1d03d60d8c20e8bcd119606248528507026612cc23f418987e2113c4dc85010ef104ce38f8093156a1b3c1678d570ee21d0c6bf8a5102662d6c5cb81c503d6461432481e914ce002c0048b6f25b212dc55c87ad133211f44a2894317f62c748588a8d099229ec1b3836301ae062450b85bf17d62ab2264c387245e10e471686d30fc511f60498af915690b3e0498ab50d9e252c226413381262ad432481e914ce1b3c0998b750a0d08be8aa8a3883d31c7c0f68cb28267024c55a8133214a257c6258afe8267192438f8093156a32cc38f8093156a1b3c09987791262312c226413383d229440f283d50e3e024c55a86cf089e2be44a2894318b22c7434193e914f5036e0498ab50d9e1c7c3c7894518b201bc5cb894b1aae2dbc96c91fb02c619244a18b1d17f60d6c4cc84ff0d560b3c6bf8779060204cc28390a521ea11f42278a6703ee13241b288611472036c41641338d9e1c7c3c7894518b22e5c4a5816316de355c5fd85030f5e276c099822f0bf9140e38f90a521ea0fc451142cf89fe024c55a86cf0e3e1e3c4a28c5900de2e5c4a58d5716de4b648fd816312862c745fd89990a020b3c852905d21ea0fc451189b9167e135620e89be859f1c7c0498ab50d9e1e3c4a28c5900de47ec28086ab09fe2e5c4a581630c92253c40a8b6f1aae1ebc4ed813310c6239c1178b2f0eda116448e862d0b8108be367878f1296355c38f8b6f25b2250c58e894518be31646d28b1b0ba6057c4a9406f81262ad4367878f1296355c4a28bfb18b226644fd8a8d0e3e2ac403791930ee60cfc17d84d509fe0b3c3bd866b045e140453383ed0ba643d44ed815f139623d2167c093156a1b3c38f899913f62a34558878f1296355c03784d5067e2c1c28182ce845f024c55a86cf0e3e26644fd8a8d15621e3c4a58d5700de1dcc26a84ff05f60cfc8c985dd12862c744a28c590f5a19b43358501059e46f43ab822e89ab024c55a878f12862c744a28c590f5a19348c2831b0d0619b4843841103da2ae453383230cb61d5c36f406f9562024c55a86cf0f1e251462c899913f62a3438f865b00de06fc326866d03da299c1918d5080df024c55a86cf0f1e252c6ab871f09aa14a43bc8301133227ec3a58ab900de1d0c2ee8ab112862c744a28bfb18b22a343d684ff0d561dec336822f14ce0fb42e990f502be141c47a883d0c3610449da422f8cb60cd419181f710c221a4117836308221b7e3f38dcf1c020a6c369c6090fed1aae4cc8093156a1b3c4fd878f128a2fec62c8a8d0e3e2c445838a6706460b3c28386470f150b3e4cc8093156a1b3c4fd8a8d0f1e25145fd871f1622299c19187b307de0f5458381611296355c4a18b1d09fe387c62c835b137221ac1678b970bba08bc1b1844f083a1dcc44e87788bbb024c55a86cf0f1e252c6ab871f1b8e35fc29484d489ff024c55a86cf0f1e25145fd8c5906b61c7c4cc877f061e1e0c1888b070f6619b42838a6702c20f541f782ce89ab024c55a86cf0f1e250c58e8bd11296355c4a28bfb18b226644fd8a8d06b61c7c26a83ed07e20fbc53383230bba1e7ca91929d184e363c34186ab0f0619b42838a0b09fd1aae3cf836308621d4c34cd0b910611a0e8c2831b06c51776367878f129e20544a18b1d1296355c4a28c590e3e1774583877f1c3e1d54584892b02fa1074438845706c60c0c2b045dd8d9e1e3c26a83ef07e20fb41ea8943163a252c6ab894518b20d6c38f85dd0f060c6c3368507059f288c0f282ce8bbb1c7c70f875516122494495841d137221c41b1891b0ac3461411744ff81262ad457c894518b20abc36789990efe1e0c58384db8a0e31a226ac943163a252c6ab894517f61c7c3d98e0d0efe387c4ed8b08899307944cc8093156a1b3c53d89fb151a0c8c1ea8185240d120e36184c885b3120c51c861b1a6e294416c8d3f1519120e0498ab50b0e) (ReplayFast.packedGroup 6 0x1d6331822f0cc6027403a8a8c845f39b453341d38a924ec430c417780de2ab40498ab50b022c3c54e416d882e074c11e8a51043618045468093156a2acc04e86dd0606299c19081771296253c0b68c0b102a1f9c12f841106e607946488eee83a71804546806f01260274533816d0fce10fc66c865b120628a46cb86b1094a14fc66a871b0e661ef40e993e90dfd05de0498ab515f212cc153416d80de2ab40498ab5013a299c3b0876319b20044726847a82634ad42bb406f956605b4533809302622adc04e8a8d156a05dc54e86db0f1e251462f824514f601bc8d08aaf016e1c220a7cbb3155d04c60b68a67029e2ae409885d9242a1fac04e8a8d0c7a09920b6c14f157205dc54e8093156a2acc36d816d151a0d346e68ab682db08bc557817715660a9c4a28bfb18b22a740498ab50db605b40a78ab90262186c4cc8669156e1c7c583806f0f6629ec1f7922f028e136a117cab3029e2ae420282d9156d05b60a78ab9045e2abc6e68ab3029e2ae455b816d00de42a453d422f829e2ae40bb8a9d01262ad4202816d06462acc36d878f1296302c167905b0bb60fec069822f06ad0b3e32a82cf0bae470c2ed8f4109121772167c65506460b3c117868b06ae124424480d30bb908be0bb8a9d03ca08345289189045d0b3e8a184910d160d3c2b842a7953a024c68e8ab4829f053c53d8245826209144cd8a38848b024c55a81770635061e1818f3503e6354c3ba414f81262ad44cc841f156609145578af900de25144a1894f156e061c4528bd1163a20541538a67059e2c64900826124b20f545468eb109f6114c2288b25063230c4218814f14250b3e1538a6715660914557806f156e034c77f42a781262ad420f8ab3048a2abc57c894317a201bc55b8b1d128a317c62c818702ee04c430d8999013a2c6c6458a8d01ae0a9c90084830ada15f455884ad24890a9e4a18b1d19160c444a78815128a317c1ea920d08a60cec4ed84fb01f2055c460424582ee2a740498ab515661b6c20f8999048a299c04e83110f1e2a344a28c4b18be0ab455b81870caa1ccc7d083d5241a0ce42488b36848b05dc54e8093156a2acc36d841f06b6266415389fb0f3e1e3c54688fb048a252c4a18ab107aa302c5e88e530e860b3c82d873717190b3e329832302ee2a740498ab50db6463438a8a51240e0a5418181e523862cec11742a782ee2a740498ab5156e56ec23e4245848a107c0bb8a9d0c3626641678945129e0eac5fd881505661eca122c093156a107c0bb8a9d0c3626645468245013a0c641ee8a6707c61e3c4a283ab17f6229415343e381262ad436a84ff0d922abc5288ab1076f34dc05443ab928a35e45fd934511e90b3e0498ab5083e1ed45ff895f12ca1ae436a84ff0d92224c40a83b7155d09160498ab502ee2a7430d8a8d013a0f745be8a6717fe256436a84ff083a2abc69b8a5082ef17f455881771566024c55a8a7b15fe250c58e8191157209143a1813117d6459c3f380d7033e32a473d843b151909160498ab515fe252c5b786c3026209141d58a51044a132a122c093156a1b0c0988b5f203d06460498ab514f605ee57f8943163a2f4424141778bfa0f8c0b5c093156a2abc5588ab30d860d6c098816b156e1c7c16784b716b6355c5b7816315724b641a68a8d245e1d0c8809131179e05e48c28ebe82d72ac45598aaf032205ec8e18119242a045c55c87c70cc617245468261241a100414e8a2d09162ccc0b585430ae6078c48287651412086412281768b93024c55a87a7083223ea0bdc06300be172455b8187240249641ff817a8b93024c55a86c3026212dc55c834d151a0ca49178439052a1d0c3ae8245219a2f3a0c8caaf01262ad455986c303221cec16382bb156e12dc33a4191955e024c55a8ab30d8604c48e181190b922adc3a084b71bd62ae41a68a8d245e10e4880870503220f4a2e4d1c30e3a1ce458c864d022f172408b464d81262ad4326857308ee2dd472a464d9a7605c40698e9b02f50f8e2fe8ab30c9a1cdc1f1467595720d345128a8c8c9b0f8c2478ab10126193434386a50d161e2432c86570cea4e4c2e08fae8d4b024c55a81e5041e299c7f98ee115fe2adc05b894507da335a343c48f1b7d1936379885a8c031d5c91745fd82622c3a2e0c0c501960e8a2ccc1f309c513862e4849886570a6c32a8dce85db0cac06241318bce00cc3018ab9026246ec55982ed12862f4474287d30f9e2a3494e874506522d5c55842ed9566024c55a878f13b22bfc2e085fc848b0ca466e8b3d07a504c60498ab50c062ae401985990bce2acc0988a8d1d0a02744b68a6719be312c1228a7b1b52086c2fe878e848b024c55a924913b22942098cab30c062ae401985990bce04c453d8329048a0e1414d82ec848b024c55a821b048a2ac43a286c315fe26bc4a5877b182504c61d28603157200cc2cc841f0262086c1748c7b222622844a786aa8263180c55c841f0c0200cc09885e70bfa11344a18bd1053613822ccc1310bce024c55a84110066020c17782eb0c062ae42fe8cf109c31664558865b09c10ede52883b7156113260498ab523762d82178ccf11d0904c62a4864d0262452455c417b94ce0274546413182f61d0c2f3813114a20bc45598093156a1b743e589af1076283a178c093156a1d0c2f391bb099226ba098c7430bce))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc8c0498ab50712051c528816d29ae062455b8d9301a213fc24883d519da15c20c4c389011e2a340b68a1529ad05b60a38a5101262ad40378aad155e3e8c4a18bd107120d6c07b808f151a0c8c01780d1024253044dd414780de02e2047c08f156e024c55a806f155a0274533802f0b02161454e8a39019a00d48aa8a510806178455790551f46364c10e8a7a801330c418c84bf0012271a036c41900da1874742408f805e10640378aad07ba3d547f3402f811e2abc0178a6701262ad40378aad0b0a28e4068814682cb172c33d935a828f01bc5568093156a16047708a9c81b73a2466c80ed0c2a2eea052c6dd04cd023e0498ab50cca00bc533806f011e2adc03a80a514a23e8c4a28c5901b603440b283d507ba2a34191814706ae2ac40f282131efa372c5a64165805e299c06d8093156a023c55b80a514a21b5c9eb8bfe829f034498940a581262ad4017806f155a16040524147805e53b453340a594ce024c55a806f155a062454e408f81262ad43328ab9005e299cae5808f0c8e19240a38899156229ec3c594ed0f1e446c546894308262c74756821b24f1023e0498ab50cca00bc5338ab315f2251462c808f14f60c8444c80a502ca053c9b0416581262ad433295cb03ca075c104866f16ca11dc73494a2814b0c840378aad01262ad42c28a391cea03441c493fa811f024c55a8ab9005e299c55980a5061e0c64546808f0822053c8638b7903ca2d9464b8cb2829f01bc556809301662ad2047ca6701262ad4559806f155a023c65981e5029d023e1fe8093156a2acc57c894f102a252c5b78d5700de2ab44cc871d0e460d3c1308ab116ca023c7468295282e059445c82090a462f0452840a581262ad455c802f14ce2acc57c8943163a1994ae5806f155a26640b6871d00ea02945468323069e09845588b65052a389c0b2841104122cfc52840a595f2251446f894f102a250c58e88a518b2104c6d48ca9014a0c6c33784610756114c1ed856716810eae3908723035e30245a083b503921fea18dcaf912862c7465480a501ae36a42098945114a07940e083ab08b60c6a1d5d11b01960d5c7b080b482db024c55a802f14ce2acc57c894511be250c58e8c590cca572c4cc8cb30cd60794230816d151a104c6548683014a0c6a0b6c093156a01bc556814fa18e02ce068847a805f2ae40498ab501662adc0178ab102da29ec188814f15662be44a183bd075620d21dec093156a2ae40378aad013a2a34323814711da4ddc5b2856b09023c9a1d5c093156a02745468ab30cca572c3c0834f01262ad457c894518b219ac23b809d151a196c3ab88ed16ca15aa1a7c71d0cb61d5c5ab88ed0e2a0ef4344414f81662adc0a78733155d053e55c8335013a2a340598ab7005e2ac40b6814f155d0ade0b6814f8ca61d5c66a908b0e2a0a7495d853f233a44246608dc281bb01bc5568093156a160422f40bb8cae1892017c093156a01bc556809d151a2ae44cc82b715661b0c57f89451296250c4a78c5f1aae2c7440a8c2d005e104421d843d08722fb453d83111916444c86080d7045202ec06e928b26ea053c46f8c590cd611841a740dd8c9e1a4c3fd87710aa6208205dcaff12861b0c05280dd106a272c3499044805f2ae40598ab7056e00bc05d434f8c9219b40f6831b801a20aa05dc0bb01262ad45598aff128a3164361809d151a0c6c7d0856b155e11dca61431baa161eec1f140bb80de024c55a8aad013a2a3455986c315fe252c6ab8c2d16de26643a1875d22021dc43b9831b02f2023c2a9854f1426116c4df830f06520fac0e68a7b017637b43fe402f80de2ae40498ab5155a027454680b3156e2acc36182b715fe252c6ab8c2d129e20545b7894518b226641ea920d09f60d3c3a19101197a00bc3b8877302f2153c1808a13137e20c45f68863119621b407a8991062237b40fc86490cd6118423f434f81262ad404e8a8d080248345a48ab915661b0c57f894518b21f8c3df834f0c8e195481c8aae869f02745468b330e260a6c2758b5900210ade0598ab9069e2a745598093156a01bc556809d151a1b0c57f8943129e2c7440a82b70756104421d843d087239445f6845108a622e453d82fb0356148c1888c8b137e073404d8f3887572adc1d5809d151a2adc90683ff123d0eae38e809d151a1f1c1d583e3ab46234a1d5c71d013a2a343e187d90eba378c18d42b781262ad40378aad15fe250c58e894b1aae1b0c38e8ab7013a2a344cc83d507d20fac15b87c307561d0c3ec910102f2023c187832914f6277c4e58777089e1c1c64543ab87aa027454688d3053656dc3f342b787d60fa41ea8093156a2bfc4a78815129a205c4a18b1d0e3a2adc04e8a8d082210e453d83111df2322c4ef8a511bfa10ec21e88b90a4610e453d806f155a266415b89b9137e062c0d58c890ede18c215bc721155e0adc7d0434f81262ad40378581155902ce0498ab500de2ab455c858107da024c55a809d151a2a741a7894517f6317c588871d01660dce557950315650d3e0498ab5089a1ae495b90690a050d360ab833a863737a49ba83cd079604f414d88b885b31a5c34e864f09390b3e2a98eea854f198c33087110a8214fc795960281b728e403780da84cb28949178245853656da117c943163a252c5b782252346125c3fd831d01ba0d9a0a5c5e30295) (ReplayFast.packedGroup 6 0x39a4a82940f015604dc0c4856d024e052c58c85e11a0656a2093c0b9078e54141e28e69015602bc0cd81890ada04dca0781271a064d342f284eb13921c5a093c0af01720f1c1e28e692a0a503c055813703360624014878b0cb62ecc1dd80672bde010c08487170e3a272403282c506ae086481088ef21d9042627c91090a2215c205cd505021202e405781271cd219841e18dbd03121c6c235846f09e615ac65c856f0aee15ec22295ef0c3218cca054127a6ea4ddc093871107a207f4a85920d0f7e143c2b541fda6ea4ddc093871107a2042405c82491c9e10ecadb919d0aed049e9bb937b051a10f421d801103fa1f7409393f917ed07f614681fd09c90a360fe937726ea02bc681824925662d941468011033e48946918b1924020ee438b428d85d651945a48716849302bc68193770cb64dec9ba8109017208641248dbd109509269ba80af018a146405a8dcb033e0854278421983b600a20fec0af1b7a0622084c3231cd202bca828d3d1a7e3adc05a819f021206240fe8295077243ea0fed6030e2e27248a14189a20242da084c7112c062cc48a140b9815e006c49f844b01720bacb01914309de470205cd505021200a449f801b015e112c85b81890b5a13dc9bd93770a32196c05c81db85ce408205cd5050212006c05780b91225062600d9505021202bc2e291f9289a4ddc479865b225a3aac2d085790aee09d450680b983b60e6c98240af865202bc49f8e691f7607f2057c189015e10e419480b9071e0dfca6d934d1cd239249c98c7321e615b20c4c14b015d02e605780b902971fa4a8540b9829602e40578439269a0ca46e5821902ea08546af8c0f002e06241e9421988720ca45128c7302d2005c1c2818985d22d5c124414b817202bc21c934d0652052c0c4421582ea103a0c4cde90cc60a745c940b9815e10e419480b903122bd46f48d43053a44040b392cf181e53944094189815e0ca473480b908724d3428c8b5717663fec40440afa15a02ba0bbd397057902be0c480290432359c0bb8329015e487c10a809307fe1cec14a82c9051a0c2a10cc019043219649f84219831200a400782b706520624014814b015e08dca74954f043108de3318236856f0ca40ee878a84c30ca4734950501e106261948189215a359c3d687f31da239a43c993872a0a351c63286fb0946169c40484370c3108768a1935484270eec05a41d79bea1ecc1f68a68832329a455d87df14a506268568d6705ce06245358ffb243e00aa0c4c3291db619943d6802b243e459ca8b80470c6a18bc7fd902082ef2464a82866101e24f849c3416d8356108c229415d8042008c1a04115954a3b7c2c18abe81731fa45e240b380a62a5a04ec04315c1024e5b28116811f0bb42b6406f812601bc0478ab70166299c04e8a8d005e360203ace070e321c54af9854319b900be55980b9155e024c55a86cf0f96023c55b80b314ce05b44a78815129a205c4a58b6f128a317c0378aad013a00bc3bf877b133221543d58115156201d45a083eb17da06bc19d90c908b2211c0af876f0d2a275c3184075822a2ac44cc8093156a01bc556802f0ef61dfc0598a67011e2adc0b6894518be02e455787cb013a21540a38a5118b2395423b8581153a161451c80750ad64fe42b780450bc2156c48841159332024c55a802f0ef61dfc0598a67011e2adc0b6894518be02e455787cb013a21540a3811514a1051e0f990830c520ce40ae8b40822b024c55a806f155a4ae479340b98f9602cc533809d151a023c55b802f0e6621543d58ab301720adc55840b9811e2adc3998655017229440478ab700de2ab40498ab50b021cfc54e40b9811e2adc0598a6702da253c40a894b16de355c4a28c5f01262ad40378aad013a2a34017877f0ef6266477d830301721f1c06e83eb1042154c81f874311da2d9206ec3030d86432422c817f035e272c08a40b987aa483422c84fb035e2082059c093156a01bc55680b3011e2adc049806f1c4a023c55b80b90bc62c645b2806f155a024c55a85810b0a15bc54e8a3920d64fe488493c48173024c55a806f155a455423d408f805e27d43d691bd012601bc04791010fee10f4af687e4811f00bc3d691bd13ea024c03787f709c90226361874722ad00be0498ab50112299c05c8ab706e6022453380b9156e0fb40478a8d005e01bc556865501ba246453d929d111222aa06ec02f15661d1406e8ab08243198c82440b982da250c5e8802f01262ad40378aad0b02161454e8a3901722ac40bb8f130bce4a743e940b9828e024c55a806f155a161451c802f02da250c5e88e1b12962dbc0478a8d017229441b48a7b02420ca458080ed12321f4c24a8647082252ba05cc06f155a00bc4a18bd11c36544404a882d110e253c40a894518be02245338251017229ec94e81910622309c8608305180d051e0378aad01262ad42c2814682db024c55a806f155a16143c781479472160427f8a9d14a20cb439f85028113024c55a806f155a11ec0478a8d06460cd401787cb01262ad40378aad01ee051c53d816d07fa12a40a79207155e242c5288fa318f64e6404489431a064b345e88e151c360da45588325250615e204fc09f0c0905b60498ab500de2ab40178147253a29ec07b808f151a0c8c8aa8aef0a36450c0a78a5109fe113426485f106d214ba0a3c08f151a)) (q (ReplayFast.packedGroup 6 0x294c0bb8191117a2af42a88a6903a6019c1c88ae51dbe27a455d41d394a6005c0298a01157d06e60158a3b0052005c029839912f64e5c9828abb1dbe2af4858871f12be203c72a847715de00aca638a9f12f62aec38f9397157a005c02990b112be203c72a847908ee09bc35c8649193630a44ac88a3003600bc83e83990f46267453491c903da280c7d5841110324564635899b01da4a520c8c02b147600a4347801702ee226c7e383911fae06e40fd86b9002e014c3d1802b1bfe3b7c027819083733f5c015801728ea034473a8e5d0c76477c5c14177805628ec00b805317f637045348e41157642c476f4115805628ec34780170fd2045444d907d296a3f1a08ac7e918be41f43f4802b002e014c5298c4111d62aec4cb8a6882170514033802b022a031e72e802b1202042c3f48613002e014c0148f6908ee53c40158dc1125e14dc60f84dd018d05ae3f48d9e82171e5c3c988e10df5024672e802b157a2b44551809102d605dc0858a6c82ef00ac52b8abd002e014c1eb8ef723023ae451f416b812200ac00b8053117e22f4449816b14da561c6e084df044105ae0488aa300562af472e810ba3b205da048caa300562b4452b8abd002e014c3c68ccb0216027403986fb02d622fc4499401012205de2c18a3e82d70c0c00b80531f2a3e0c5368091147d042e52b8067002e014c6658ad1060600ac55e810b1f623e0c5368a3f1c821bec048410b802e014c3d3831908e5031e55e8a53139a2aea015c01700a606e43d1934d0086031c085802b299e1bc44bd80671b4211cc75082f708c601240b5865309860cc46ca81ef04fa470c79e416b818e1f5c015c0c70216005c02981b90f464d340e981770dd6019c6678da10f2600ac2538bb50e860842085cc3b296e00aa06fc7451c2d031e06381db0216005c02981b90f464d3402180df0f3210640b587d10fa61d0c2f385770af251cc974849f266a15ac33191c30bae080c149913f0e2905ae0dc934d0086042c06f89a3002e014c10b8a5915922b44a1c87a3165219244d48edf07ba10643cc86b903b625b44b5897319be336c5fd88a5102a51fc8bd941d08a611b40b5850b0b6206a401384e105f222140df874f050e1a541d8849b1405085e1ee84190f4609b44588303158e1144a4b8e1681bf085c00b805303b60e2c0338319269a333c899810b03721e8c0218edf1352296456483dd0c6a11cc7b88ad108a60bf45fd80df035245eca0e874f0a160be210bc01700a6076c1c58067063244cc08581b90f464d34021863508e6280413641db821606e49a68043002e014c9f68f6b049a1e8c5248a6b083222c20e9c1b90f5a4d340ed410b802e014c0dc87a3269a010cad7925505ce119c10b40c783721eb49a68043002e014c015826b0caa042caed924700c6522c06395df1e82019c3718be10632244c75a87911b71042e00b8053269a010c0dc810b27da29245328c3914de145c02083030832114445f88bb18362f446628d4d04361d0c6b28f7a828b0d6c087d34d0036005c087800f028a244c6e581d304d252540b985690bca3da42888e6f1d6e19848da41d38de214dc1414145801e25ec5c241378f2e1e4c83e8395026e1bc47358f68826f15b42b584b51225049e128835b021f005c087865520ee14dc3c58cb90ade1a2c0ea941f192653ca087c6fb234e1e645c2826907360d1475b40dfa69a06e4aa28042819324e46de955681730c4450d40afa8120512035c84501bd005e00b80b9015e5414087806b019204dc0fe40c99972017c030866109021224235846901924f2c2bd85772962033c91e8ea701d6152430c406b821e541400b80b900d601948ff812703a607f69ba8cfb26ed074ea82810f00d601948ff8127002e39a4330848509da0c8c2b58ec31bae4f2c8e08afd238612ac00880eb0af257b40e94127815639a433084ed079101ae087950501720a54093856b0ada01ac3c4937508d64d62093c0b9021e045c1ff829500c602bc093904b0f124dd49ac8b27220611bc2f2857b0aee206c62b86330f2d049e05c810f022e0ffc1fc829500c6541400b83bf1cd22ecc0938637027a17948808218822f0a541e583cf0f124dd49ac8b2708de1e52087c017017202bc03387012b921c143818f4d0f1634f49bb83cf022e019458c905b0052043c2d881fd1d8615bc24f84ab016e3ecc5c2804320421e7c65541fd890211a401585770b46372a087c56b0ada12042348fb3005615ec2bb810f2bda4c1208bc05f221a569200bc0af002e0a5408b878926ea052cae480651972120424484690192033c2b68b6517e5052e3898b0309da32e4032411781723a7c00b8295015e39a43c5865b0296146408b8912829702e40a583cd002e0a540ba80650a3615bc00b80b9052a2d940a58e691d6e384a0a5c01701723a7c7348295026e02ac03295fb01723a7c73480ab0ad9005e05c8e9f002e049c3c494c526e9049e734940f07a5005e05c8e9f024e005c035ce6901560f4a00bc0170f124dd438d846b0ad5005e09380b9221a052c03281fd058e2c6482d83cb079e1e2400b806b0af507f674f88d30e2a450c90687890cc202ac70941278ada049c0a5c51f0a221c5a093c0b90ada4434093937723aa27c42b74127817201945bc87890cb61954713856d0bca4d3410c40b9815e02e41e283c70336) (ReplayFast.packedGroup 6 0xbdc2b7939d0af501ce00e802b002e014c025802b0dea58d2021c0431d46010c08580c7003a010400b805314da01cc1eb811f147e06c4093838f243e1e6455186b902d5049e8c08c632b0d047e7eb8127023e1bea021c0c70056005c021810f053e06447eb84df0722049c0ed86fa83230074536802b002e014c97588bf117a224c6e08029001e011c04885392b0d043e32d8b5727e212ac46d83790af5042e063801d002e2b44b17810b1ed6010a085c0170036105c1ec85770af2364425684ab01e600a400892850f8a48e2063c01d0082005c029868f018e12c4085810f003600bc08f81911dbe29bca3d89a9001e533c014895d15921a7c5e44191821e042c063868f0d8a05ae258811f003600bc020800f299e00a44ae8c1f2905047e1c780ed1602266c45b8796821f042c1c781da82170074015801700a6012c06384b10d1e007408540c78d1e0074020802b002e014c08780290f464fb408f80c7071e487c9828a65154a2654550801b005e0c4c6e08b130c9234a4205871f0b6a419c48a892f12b207b40fa92d913d6228c4e18666818f0074087868f023e005c01493ed00a61e8c020802b25e6006c01785b51792257c4b28cdb102a031c9fc8cd9024e27b4a0d86490d76344c23b8cb90ade3a5c2228921250a1254a0a412780563f5c48084cd1601031e00e80c71549047e00e802b002e014ca6784df008e14e4085804a821f003c0b5810e822b280c093410f802e014c074c02b003a012a072c01b005d0076087921b003a043c90d8c3b03a50076074810f003a037e88d9473093e047a00ec10f1cde138461d802b1cd23adc2b789bb01be04546e591ef003600740724115802e477487d40df802e014c033831901d2043c61d804701be010401591ab0b9e1fa43c8806f141e010cb0e85eb066612549698ce112da296452a8cdb1291043e07480df021e003c5e58e6f0df63fec1348799068a032a087c10f002e03a406f802b0f2e1e4c63283950df62bb4083806e821f00ac3f980df022a0e2c087411581be00ac08a80170f32064437d820903fe069c2b7856d193a146ca4a932c834f0d242ea41918036005c19386550d02133c60c856a822b037c00b81150322329c087419181a6006c00b930b068e1034734913f0572318406541158b3a0642074c02b002e0e5c07494750f32034472087970fd2045472e827703230d649858dba822b03441cb8799005651d400b803509a6415c1aa91df0ae503a6074811520fa368c8aa4115872e00ac98240e9805623ac0c887f281bf03a400b80df0229049e2db85b30b35047e64f857a822b03a4007858b2a6e33d432d91870f162d74353921281d3045437586e30b8604543718735002e014c01487a301d2010c08f8127283a16c437180171f7d049e033801700a6257c4ac8cdf17a256f208fc043002e014c3d1804100de16d42f58ba481d31cd408a86eb1cba00aca3a811501d21e4422140e9822a1bac371830d01d104565ed865b06d5041e01480410b6a019c015801700a645b42c9846516f90396015955881c7006c8dc802e81bf1b8c32981a68083005c029878d0056038c53481b914a62afc0728abd01be027400d802f0f52010408a80f70736031c08380292a26097455d410781ca01040dc811501ee038c1cd802b157e294c3c6801700a629a455e80df02d60272072c1b9022a03dc071802b14d2294c55f801700a6041c0218fb1117e22f44498dc1132e00a455d80e51795041e02081b9022a03dc0718ea30735038e00b8041071600ac40c81b914a62afc181811501c62af47e386c7113e337c60588bf023e041c22b40e380820e2c0158017022a03dc0dc804700a618d46858df713f101060d48ae5005606e45298115035237fc54f8041024e010c00b8053157a1b3455f8f2101be3534534896d18364edc071811e8353005c029802b024e010c20c87a7022a06e4529899d157607ec55e86c116522afc79083031a9a25b44b7897319b6355c40a89492a861ddc22b9095168214940d4882c83f700ac55d801700a6049c02184190372294c0fd945b14d20f5c0f9922306062afa0fdc02b002e014c0dc811501ee54dc68581fb13f2086c13488db1d6d07ee0dc85c2824f00ac0dc8a53002e014c00d802f0f521e5c3f48abf00520f740938abb2a2622c4534881903a7461c7fd412780561e640dc8a530dc637fc085812703a6019a0f7d6250051074e3cc8ffb0a4e22620dcc1d30372076e015800f2609074e007801b037200ac0e98abb022a03dc00b805300520f743cc8dd91c7e1ae455e895d157e051432495d300ce257c407866b185211dc43d41b98372003c01441b98056005c029839514d2370445e889b071e019c0e98abb022a2afc38f8c85037228120e9c1150056005c029878d001e1bc401487a307ba533c5ed80671032516c5348dc1113622f47b88c85013a006c4f1895f11260cec0dcc0f9193105de6e0896a822b04540078176809b22fc4b6909508ae30c419b804c822b05dc0158a3b022a064670c8f88822b00ac52981771dbe005c029878d14d2064455e80df022a027206fc0df1f61064600b802b147605dc0c888190056294c0bb8edf002e014c0dc8abb0dc6469c02541b9805629a400b805307ae516c18192f88323005c0298ed10fd2012a0bbc02b1476005c02980290372))) (q (q (ReplayFast.packedGroup 6 0xf447983cd07a23a6c14a82970f3a068c0cf85af288e02d201ec0010082006c693803d0f3e010c1fc914307f613bc33b8dfb0b8e2d8a021c01b1a4e010401e879f013a0f5453a80430cee048403381750132087c0398acf03ca30146da40438036349c020803d1c9e4dd4021934b20c6014c76280110346068461a40538002418c9a5801b0f3e29d404e83d526ea16343bf821f00a601940b880b501ae0684008829b07a61044645889b1142317c4a78339265607946028e790581014e000821f20c6006c3cf8a75013a4dd42c6877f052a412c15f82c3058e1c54208930905c2196c32a805715ae2b3c77c8c0513ca174c13d827d016e0e7c08980b48087006c01e879f14ea349c020809d07aa4dd43bf8215225a029c021829520962b3c05b87170822301405a84f50f1e035c967894300222c747628c8b043d00f600d80411a4e00f41fc914307f613bc33b91f91bf500f6020801b1a4e4dd40298ec500ce01f405a81711c2653941dc8437007901f600d8d27008203c4033c90f1a8613d448240539c9e29cc1ea80410036349c9ba9311150e014c03386770242017c04c874080e7006c6938d430cc64c0461985aa80cf019c00d8d2726ea02d406b8c8b19be22fc229810304ea2912033c00115be006c69393750efe073419d888f18be2c7445e836319161144229821b01ae09640d280ff14ba291408e811b04e608dc05a40538002393c5398adf07aa1dfc05b817118b6384c0e6806529ca19dc1dc86b9057e1c5432d86552936509456a80e124e1010600d8d2726ea010427a870f07a62d5411c85788087006c04e80a714ea2b3c60281cc808316bc00d8d2726ea08e41e9829b263100be00d8d2709ee2f9c2d691f9289a1524330829526b20b1c1e7908105e6004a015c01b1a4e1694015940f0cc200a45a980010036349c015940f00522b3433085a502822b7c88f802f00261d6c9e58ad50e3a147c3a0878f006f1dec4a2894b18b22dbc3358477197500be000801b1a4e00aca07802915be447c56686610b4a04ec3bd854712fe11dc28d806526b21c7444b866a805700042d2801b1a4e050409d8ae30ef62b7c197829d0cc6243c63e87430e3a147c896809915b601948e38acd223e0b149cd849304360b84aae853d15aa015c63a891519b63164498866b0ee211dc25d96068053050409d84f70cc22884a9793cb00ca13a4008401d95de146c0a78b6d22fa450c8ef401792320ca400b80b5027a004421a837f070a4a6c1748cdd000257f41d14017865207744828384801f00043f881ba800300040218067005600743478145002e003c3f98136802f005c029804300ce0074000868f028a03a200ec04300ce005c0298413000200bc00e809112f6064200ec037005e19940008043003a00ac5d586e30ca624e4acc84ab00e601bc0208029001e362c2c489931cba15a45b285e30f764c547f44041802e014c3d4804300ce0f5c209801d1b4201046e085b52372363444d88bd19562fd46068edf035641cc8a381c31f2207e47fb886110863f7a039c02b00360d0c3f94037805e007453686e3068600743718037008604340008e5d0ca624e4acc84ab01922eac01587f300a202b403f82e305ea09d201bc001003a299402093971f3500be0218067003a0104015801700a600bc5368037001e1bac9cb80292c6a038c5184037803a29ac537804300ce005c029810d149200dc014807320e60f5432d878b1926031c0678b19240223f4a7940738086019c00b80530f1a22fc45d8cdf17a201ca01bc04300ce005c0298413003a1e8c9f688b0805f000400e80170086368402983d700fa00dc017809114aa03ec19d80b7018d03ee0218067002e014c3c6888f11262f4458e895f2b7a42c40f7809c818f0004021801d002e2fdc8ff856f005a02bea2f878a805f01040218067002e014c1eb8413000200746d0878d001e00a43d18dc1117a3dc47638bed013a006c01785b5179232ac4af8959004202dc44988a323fe15bc1348aeb005a4e5c096845b14362b1a01bc0010086019c0208017006e014a03ec0010086019c020801700a60944048807d006f00dc76f8269036202dc07d407d8086019c00b805308261e347ca88bf117a22ec66f8dc117a200a4039d5bd2c4a0272000c01d002e010c6d0806700a601cc06380af0826041c3cb8f51073600dc0008a6d158e26cc52b4001803a010c06381070f2e0e6c01b80f71ea201cc0578017003600bc000802900fa1fb4888407d8086019c0158073003a031c0838797073641ac03f870b0596010401b80f71ea21e4c00b80530826006c01787a91b420f5c4b4898514aa192403e80d70af61254a43849f023626f405b81bf067622544478b6f114620d472283af0e8e270a03ec64907ae104c3d48c8b0a6a226c0d78c5f11be0ad42b28a1a8003010c0338041003a005c02984130f5236843c693ed0b6a2f247848d0d1b1a25a4655895f0002026c0d78a55112601f42b18a1a820f0074063804300ce01cc057801700a6104c00d802f0f523684020802b0fd200a4083937127da16d4a6f803718a64d1c05b8a5714aa15bc4e28649246902be0578ec8818f010400b8073001e007401493ed003600bc5e48965102a257c66f88930dea010c6d0806700a609bc7488b9d06760794209911319323a8405b821b01ae) (ReplayFast.packedGroup 6 0xb263d28336858f1d7c9e140c39cc2030a162c02314450b0e0318e04857f00cc98b4139865e04e215ec6611bad0ade32e927883cf008c0f3429f86523372119c07f046509fe1c3827e853b196c89142978cb655ea110c38d04410a369dc810281170a7404542838bc2313a13ec737148d09ee3f58ef084ef301404e42738cb2463a137c65f263509b6493810884d7194c8c64269a0f203a212ec60d0235096688f8102849f319c074424da68602ca124ce950139091672d80c084732ba4074422181da08e20c9d1f10326088211cc23d244e0e0c3c49285095649e411c857e848716bc037422181da0e341c0421f8d861a5a10cc7a70fa5010613a8040800300042e0421780022d9a10ac0010d19084600093cc83fb00045b141fb8002215a0f7c00116150236000808c83d300049e041dd80022c5a0edc00128d5074e000916083a3000435941b980023e7a0d4c00107bd069e0008848834b0004a1141a380024c320ccc00126410646000854a82eb000499c416b8002481a0a7c00125f505160008f8a827b0004680413780020e82093c0010745047e00087f0823b000452d411b80022b02089c0011359043600087f4821700041cf410980022a12083c00115b1040e0008ade81ff00043fb40fb80022a9a074c00114e1038e0008a4281c3000437e40c980022b4a063c0010ded03060008aca815b000437f40a780022b9a04cca730b6a29a2048d05d160a33ba03ec0cb0932258c2b740738946127c66c8dd0808745ec6fa8a8e8053237c15a8b3f0aca1fec83f401d803a455200dc01b0cb6240c0d1860905c20bac514957b08de573a00ac0011ccd004e000877b002601bc8de836f0f422b7c00a874322021d5c21e8ad515ee1b0c014832900860e1410d869716de4c3a021c013237a005488080f30053004c03787a100e600a4566848900020244009806f0f422b7c03991bd002a1d5c1b78ad515ee1b0c880843d00fa1d7c3a1877b0f1e252c5b78695092a010c23a40918002004c03787a1150e0f548de80150ebe01cc00c8757049e00a45668ad515be2bdc36187430ef602445398099220e30546da8a5d03ca1bcc070409981220004009806f0f4229cc1ea91bd002a1d7c03980190eae093c5438ad515be2bdc36191010e861dec8838c151b6a407c52e81e5092a4f3c075923081230004039801300de1e841b78015237a440421e807d00522b343ab8ad515be2bdc36187430ef6450c24384ed1dd2407a039c01300de1e848de801506de440421e8029159a4dd40488d4300e634fc70980b48123004c1b79375237a00548808199027a000400991bd002a1d741b7806f0f421d5c880843d00fa00a45668f43145a44246f483d515aa2b7c57b86c30d1607940e88207070a4f4203ec6630cc204f40fe405788ee361a021c70f00ae0f3a014c0290002004c03787a1237a00543ab8ad515be2bdc36186650e861254021407380260dbc9ba91bd002a4404967829d21e1019e5a0918480af06649184043884e5232014c013237a0054af68576802b004c8de836f008600a400a8661048a1c5200ac0150086004c1b791bd26ea42d4adb40158086004c014801506de46f4029866101561854adb829b02121c5a029c71501161c4a021c001002601bc3d091bd06de48bc54380530fce104456f877f00862b3432d8ad50d7a259c3c74053802646f43f3801300521c4c1b78715053646f421e80110a7e15da021c02900260dbc8de86550e2a1c4c14d8b59002214fc9f74041818202d2014c001002646f403787a100523d0c00a836f006e13945ac87f70c0645dc01ed257257500de1948439065600ba014c00100260dbc8de8029245e34ac86f4029802601bc3d08a87000200a4009836f237a139469587e6805f00043f186d30fcd00ae0008e010da637c2014c001002601bc3d08adf223e1dfc208878f12862c741b280d700020dbc8de84e517d61fda00ac01306de0a743318121002a3a6c599951d002600641b7829d0cc6573c48791bd1d3e005474d806f0f420484289914314e60f5429f843b08222bd45438f4315ee030c5148a5d0436554a00ac001002601bc3d0836f237a2bd45438adf1d3e243c00c829d0cc6573c29f843b082204843bf80151e862bdc0618a2914ba086c59089d8802b004ca8e80148027006c693802f0282004c9ba940f053a198c014871b1b9e04847e184f5120a112a014c01b1a4e00bc009940f053a00ac2d2802918f900ae000801b1a4e00bc0a0802b00264dd4a07879f16c6198c09d803727a6004474982f3058a37a40f4840e805700bc015801b1a4e0504009940f26ea04ec01b87030b5249b46f482c72b4900de331944921b6019400894e31d2500a600080990036349c01781410e86004ca07802b225a52543cf8de9058a062411b821b048630ba009c03d0002006c009809d0b1a349c01780290082301427b86610276168c1e08b6326be0a6cabd871b15ae1d0c3c7871d09ee19843bd894b006e2dbc03286950a3a3ba2009c0010b1a006c693802f0052010427b8661003205043bd879f15be00ac9a583c10e3a2bdc88f8043128a252c62c8b6f0cd611dc23a8e8b092a004c4a4829b2af62b52021c0010036349c017802915be447c3c74041959a1e7c160403d8002006c01784f70b5200ac3cf8ee2805f00bc00d8d2726ea)) (q (ReplayFast.packedGroup 6 0x2c21c8cd914c61d84947917b14e50216301803116b245dc0084067807e29a4005871f00cd009e01f8a6900161a3c4c480e50f96006c3aa8a73004e24a2039c0e91296355c3678d7f0606302c4a28bfb18b200fc534800b131219b433882670ef612f400d918314e5019e539801b8eae1fac947801b1c0100fe005822f14ca019c07486b90f1e250c58e86ed007e129c7518a6106e248245cf80d701d60d9c91b8bb880cf002c11792b714c900fe4a3800a805329bc074878f0b0227641348a650e7e2922005c0e913120394536803f14d61af45378af9128a252c4638d5716de026453480290efe019c532800b01121d1c2f487210e462f3c63c81cb00e614ac24d811514c5002e0148785061e1dfc04c8a6914de00fc53580e915f2253c40a894b1aae25144638c5900161eb453686bd291226240728085031e32cc0b1866b0ef211dc2a68501038a115c22c8c8d08220e9c1ea8a63115a389c1e583cd029a01940458b190bc214820e2c501035618b431389bf0812165a0c7c085005202645348a6f007e29ac0748af9129e20544a58b6f1aae2514463800b0f5a29b435e9489131203943908723031e06bc4dc8829115e06ac0d787850efe26fc5e690c90eee0fdc31686270751063e537803f14d61c74014830f01d22be44a788150016115c22c8411074e0f545318e270d1102160338029013229bc01f8a6b01d22be44a58b6f128a316453686bd29122624072830105f60c0c524818f0ed62f3c63c81cb010a20c475f8865063a260c22e830a810b019c53280290132002c0bc9101049e37140428da0831f0c0c17d83010f0a1dfc53480e915f225144638c59196619ac0e2847703ee2184433882d119e17b427e8b730ad5019e04c83988053026453480e90b02299407280290f52298c537803f14d603a457c894b16de002c53686bd00ce31e43a1808480cf03943d48a6314ca125400593f92a0a57bc049873b00cd01ce24a809914d229bc01f8a6b01d22be44a58d57001629b429180892bde1c74033c283241a15dcaf686f8805302645348a6f007e29ac0748af912962dbc6ab8945001629b435e94891312039446f82b50aca01cc0338495031e08bc53293f90aee56dc30b95ed044e02243a3854f0e3a2f3c81f939104362924080809314c20c1c2088028844f089c24e422f8b0203a2113c8d111aa1ff4113880c831f0394005809914d229bc01f8a6b01d22be44a78179035617b48808581031e29945318085a7f20a0c117406781ca002c2b2809914d229bc01f8a6b01d22be44a58b6f128a31644a78a6d0d7a52244c48c7905ba1d0c2c08a6527f20a0c03380850bda063c531822faa0a57bc90680930e761be2042ca6f14da03a401f8a6b0d7a2be44a58b6f18f21d1c3a18c77001626244c189a7010a29840df810080cf31e43a38c77035606bc4c189a7105a019c042410181ca4fe41418cd901261f9c39d95b7278a0a3c1b986610e2901ce072803f291203a45378a6b15f229b404c8a6912962dbc35e898901ae15ec24a8c77043604045308073115104061af802995f2251446f8565056a253c40a8943163a316435e836304521fec4648029172e19bc390858108fd00a61b18229055200a204cca6f007e29ac0748af912862c74005844114c202643508a6281334efc005c03f14d629bc539871f002603a453686bd291226240728af9063632cc4a2894b0b6a16e42dd809918b22fec6ab8b6f02c619ac3d992d927da0fbc4dc8821137e002c08082c5045e42a45304101807e03a45368a6b0d7a29bc539871f01ca0c6c57c894518b202648c28dab092a180c2bb400b904a23348c1847f00160b1201fc10114c600fc53481d78c0615dc9bd8f8108de0e2c8e141d59ace298a080ca6f020229cc4c480e9047227ec530803f14d207542688beb16ee0e5a0eac03f0c0629a2080c03f14d21fac62040458d0a1a2c3798976807f03a44548101047203a45378045008e292401f8a6d0e1a086c1128a6101da01cc2bd40458c3601141274101847203a4247861b04c61e3c11c8a6d01ca25144a58bfb1aae302c1cf854d09ae128c24f81010e3a075c7a141018caa29bc524830301d20394080801314e6026407f8bff27da17ecaf795ed0371040632a8a4901ca3c7c7ec81e512ee0dcc12f87150202086c112910103aa438c530439f949203a453782391afe40fc38e87430caa1c542fd89771e3e03fa131c61b0de6098a1cdc32d14d90e6622380e8872f56dc4fb43958ee614143bb42ef943a0bbc7444391866e0dba0a5c66102950e3e1c38e70804f1e840134003862a000a029c12100a5030e28680c28717017ca9743838b1a17921bcc58d0c310dce2c684f8829316340a4406f8b5a01ba1b7c5a900dd0da62d5806e86cb503c03743598b9a01ba1aac5d100dd04d609a806e827704ec0374141828201ba1a7c5cf00dd0d26307806e868f17fc03743458bf201ba1a1c5c500dd0cde27a806e8667182c037433189ee01ba197c4ef00dd0cae3d6801316250c9e3d680131c450c6e3d68013160d0c363d6801318b90c2e32486908007000c59641d78f42075a02dc42f00b506ee2b481ba85fb1e0c5f840dfa22e2f0a01ac03501bd0be63d286be85ef243478342f5a9161572179c01313c10bb68fa810285cf51dc06042e384923252170ccd30205) (ReplayFast.packedGroup 6 0x3bfc7d985d90ad603541c1863f1d8a00ca0b8ca75159e2e8413b40d58bb23bfc06a817080df15c464e806e811f023c3f581bc811f023c0d680cf8bb215b42b58481018a033c141806501aa2c6433182930e321c547238373068a2c3c1b493b125e10356a858c4f1b0a483a047c1ad0bb205242b6856b019e480458c808f1b5e101c15c826d1f02195438c8e4706e603541a2863f036a0da2136cc9d22c61c62134cce706dd023e2ec9505011d06b60d681490bb209a408481a7013a038c08380e91dfe0b943d2817101660f5c5c58e811e3a179c58780c884d306b40a485d91dfe3e1417280b702e23684667826912da09b453a8acf04ef2a6c13b936a84db1e941b8426999be312c3c7826904da029c6cc8c8a86e3368407783710bce2c3c0538f7b0f1e07344a183d7163a29dc5498483152905c67d9838102e20ffc50480928703480474d805f01250dc61ce8e80835b17640a48371034e027477f82e50ad606b47c084911f421954399839906bd06b62b587a5016e0524074810701c60424089838d0f8e0f540b88b8b01162bf41648c3118be00b445e81ad1b5d0dc62ec83811dfe15ac1b88fa10caa1ccc7c0849102e201941ccc2b90e32391c1b943718ad602dc0248149021607743c7894518be0e641ea817115fa282401691f31b5e18dc06394bb06e207341a0831126f255421ccc56b0f8e0e36885846916b90e060a482e58bb23bfc1a28fb306d108465628419151d05260a490550bc20e020a4c2e523560844068838d01ca05245b285e10f7615bc24093f920d60dcc9e24211829208448d587bb11fa178c1a7801705c908460a4840316ca0b941cc803504210e660a491ab0f7623f417280cb0cc20d5e01a878a85cb05245b285e108061cec1c682e506ad0e360a491ab0bb204321abc1490bb20052108c35704060d5c10482108707145417a4149a85e480200bc3211cd23adc9c380f10946005c05a81490af107ae0f58064870339bc0f542e595de32740168469278a3a9a13ccd750af108d619081ff046a45641c08279033e0b9422441ad87aa4834228845309f606b4509437d8f4a17ac4d742918d0a1a2c35c81e5052102fe04f80be86f7106c26a435f80ca2d942b681710f8d0d4e30b95b727f24f14af6939101250d2e2408d40868f1e24331866118210676037836f033a331a19bc3310cc21c4a199c65f1ae10c766e090ee86171e24330836507a10a5e131832f236a01bc1b7819d052d0c1e14d875f0e2908ae6f686970d2a08ac58643018e9a10ca131c65b0eb2098a17dc033255906ae0d586e716ca264a14bc011242e0a5a163c37313b90afe89c801084f71d8c2864263866e1c4a11cc32f06dd02f637980bc845f1b1c361811c844f004c0818ad518922b6a10ad3db2a120dfa105c141068e0da2103c48f020e0324ad8868b011a04740f2912680034a14000941084032c0424f8c6a82d31a2c48c820b16ca1f1c894857080832bbc244911b15de455428d838326c605a4103804083ef0d4c1ab820d026d07c6580938b1335071632b95f48357194c3738e32831f123c2b5912f1972100c33e80630705058e7c28014829b0d241998010829306740a4411586de4dcc03740af8cbe1974062408b81d2467c084407f8cbe4dda039c9eb1049019e0d781ab122d00fe46388a51a1e04a4a66401b80361c74003803f00ce10fc924807f01060c84072875f27221e2c33080f11d060e141748de70e2e0dcc030851102921f1c1a580b480cf367c268860301fd00fe003871d2b6e0c840728d9f1cd23eec75b80f1016a1aa42bf819b19b210e43ed853f0292017c8d840379f760afa017cbe514b21b84552402799b21d8420b837a8037461c003c00b007e29a400d865d004e00dc93480070e3a335423784f31f6e0042003c037005e004c0038a6f01d2292436e878f128a2fec539800b22f61ecc0458a6307aa00ac14d8a24806f00bc0038a6f01d2292436e878f129e20545398027007e29a40058a6114020214531402f804e002c00d865d007e29a43f5827b1f2e02ba013c7570015001e005875714de002c00d865d08b600fc53480e91312039401386b70d5e4e94061821b047a1ae43048a6b14c2424c3c78067002629cc4a289431a2a2fec58e85b90b761ecc01783ef082220940038362804f006c255800a803729bc00d8a6b004e00dc08a807314c9045600586e70402026614e802a806f002c01f8a69003629ac01386e70fd6194c2ef953d1b5e26048968f371801009e00d8a6b00164954013871d007e29a490a80e9149227644a78815004e1c74005801b14d6194c01f8a6901ca29cc3ab8cd50e2a25dc01b83730a1e085201bc7570c0e492c29f841114523bbc263803727d901ce01f8a69001603a42c38a310c0615dc1638050804f292407489d917fa006c5358a49060603a436e803f14d2002c4ec8027002629cc3d9864327d9009e4a788151296355c3f5953d07aa344200dc0e9007e29a400586650d9e019c57c894512962fec6ab8c0b013229247fa8d7f0a5201cc0f8802700362624009902b14e5009e2948a490982230c013409981d22be44a18b1d128a2fec033803f14d2002c04c8a61022a2fac01880d72bde32a45314115807e29a4478800a813300fc534800b01d24a1411e808b06fa0e3451885870ab22992045c03f14d2)))) (q (q (q (ReplayFast.packedGroup 6 0x1eb4035805f15762a4456387a906260f5c0538ac90f1e07344a2894b1286253c62f88a5056a355c5b78b1d102a320477a8093013600341548c8d05620a8c20a81b101120ecc413883f126900363238c81016e0f5c4d0878b250a00347f78a3d01da3aa2006c1c70ff200343fe830312462f343b983950e61026e55d8ef507ae1ea44d0909b2192159405089eb013620c415880888143070434d84951602091204dc7fd0ff60374a7c40939522317c64083131342362453f807f2182027c17e407f87ae0c4c3d48c5f114a0ad446f8c8106763eac1d685650252070c2c28805107e51ba02fc05f06b601ac0a4808f009600a400380e5014e1e3c4a28c5918be2f5c049809b0f5201fc324882f2b0d026e0a4808f00520394003804b00d6017c1ad80a70f1e251462c8bd70126252c5b78a930b022a2c7dd80790202127c3af8ea681271e3c4a7881512962dbc4a288a518be516c5958a8f157a2afc84783d7132e320432482b52192426c0f6856513d61ff4440886b05ae08b40958bcd179d01fe00383d7106e0c4c0728c5f11be423c640833b0aca158c0f689eb100a20fc04d80a1111602dc1eb894d129e205c40a8ef50f36114c20a88310a9e17a47bf863080bf012c0a48da100d6023c014800701ca324c053878f128a252c4a1894f18b2317c4528b6f163a20545eb908f0156017c058877d0aca158c03f809280bf1dec324864b15262a047f28ccb07ae03dc5f6805e8163039446f87a901272a4c126807981ca0a0c9fc80b106e6024c39d8353278a01e2058d3f901ca0a0c1b986630f16077c01c871b092a1ee2055cb2b151e29f455e8819157e07841eb8c8113be19241d6909b04523e3c4f588808143029c3c7409b835e0282035c0291d4601aa03fc3d7190207340f689eb0ff6220441c82d70b0a24d2035c149009600a4649865b0f1601aca7980b1173e15bc88e856c80d72d5c32d875701ca077c96491d50e36018429f837280bf3eac09680b8809700a4025828327f24834af795050126017c39d8116809700a4a859505009605c46c2806b00fe21e42348615036d01fea8685772bda2c0a035d50b1b0a54142b58c6b19722d943df82bd2bde045a025d0ad16ae1d5c9ba8b591cc60adc056823b048201443b1823b056e01fc4a89376807f0fac5a040298052023c0fe4029819e01ac0478149005203a406080b302361e9c20c804b0bd61f4c4b68973112620544cb8fd3023a038c6e2803e809701ac0a4802901d2033c05984190f4e0d3c2b680b70096179c3e9896d1126352a025c34f0ad612042b6828306d2049497880ab1a7604d479286630526586a014c149011e01ac06780290232012c3d2809b032e25b44b589731126312c45288150f1e16140da831308320f5c6408fab28ba0cec1d682cd126a4df441c41b5952228d47d186bd149a0cb454941978292023c03580cf0052046404d87a50fa61f3c7408e851c961d0c0238a930d7a3eec3c7894518b2161451a8dc5040232fc98e9636808f2e7c58784a71e2649dc0798cb118e20de4078804724e5012e5358a63195a012c4b68c4b0f1e093c35e839a81372aec547809b1d0904663d285e70bd62c3ca2d8abb151e29a41088abd0d7a19243c78945114a237c2ca8faa8053033c1ce81b50bce01ac1a7856d019e04644b6889318960524047878f016e01ac1a7856b0902033c0de85850052352c5488a351f461af40628a4d04de2a4a08cc14d0bce0d3c2b584810ada1f4c7408411270e04640cb8fbb0aea4a6c00041bda8b62aec5478a6904220f5c74281cd0d9e096a0dac34f0ada033c0a4836925e2390c7d9419796ae4a1408ac331069502be32d82f6813725b46258af9157d01ae047806b1fc20272035c0cf022a06d40a480e901660c4c1eb808f023600fc00a8b0101da266c2a28379032e49f405b833b2166223a01fc5eb0166106407483d70f4a3a0408480af164625b44b5897310ee337c01f8815013602fc77a806a836b052404780cf022a078c0da81bd040a29945458987164651a451b896d0442312c41792710f1d08160a4808f019e04540da85810379078e0da81bd0f4a36846678e8112da25ac4b9889319be312c45288150b0a1e3c126858103a218445328aa114f2094484783d71f56517419d89351c12210418241b58f4a17ac4ce945b15762a3c5348211036a0f5c3c789451286253c4528bd1102a0ebca2e8453025a16544f389d305a90456067834f0ada15ac64e8114837b2a3c17881b595761b5454f41ad83da27aa0b8c08f002903560418378819f023c086950a815f022c0849445111d023e0478441011e176477f8edb0ad6035458089ff01da11a40089285018a08fc9f382eb015e3fcc08892c7040a078a057c08f01aa17642b58b0108d24a1476d89ff00223bfc062823f27ce266c0c980cf10f202b4057955681ab17640478e771dfe023c76d916f02920b942ec856b016e03540d691670232120400882e90bce06d405b81710f4a09dc49080f100be0ae405381bc85d313142bb42b9894e09bc32f9519196109de5cf8579014e179c0dec78f17a64b4a0d6c149011e3bfc76d916f01aa0b942ec856b016e0e0c31f85e7006606b40dac09d01d202cc3d2831307ae1064612833a835b07740a481710f4a1e3c4d789430e862f44ac592d305d22d5c15b928481ab) (ReplayFast.packedGroup 6 0x4c54f80150b6a0884186950714f106f60cb80b10f1d06de0ee81b5865a4b020cbc0a5004a014c4a2894318962fec6e08bd1002625e468f89a9152a395c15682c90e3a1ca420884212706422c4dc89bf047a0ca42919509070904ee3108a78825f2afc0579198804b2b240298025049200345718a5f01433e8c4a28bfb18b2317c2cc402580a600940528217002650da012c053014a085c00987290e561e3c4a28943129e312c62c8bfb18be231c6e08bd1102a347c0128829137220844468859109a0fb4156830d0592188420884210b6a26fc29185f3135e14b40978a4b149a1e6c19481b301ee0282097c01303e6332419c812f0f0a167a052c00d15b501660af81610681014e006801314e626245358a75036a2984052825114de1c7c18d8af90b6225144a18bfb17a21ecc0cb841f184e4fb43e885e70cb61d0c1b7836902420cbc198813b06ca014c02c8064832f004c18d871f15f225145fd87b302c2250c5e8918b1296355c36786450b7206dc4dc82c9032d06de009831b0b722be44a18bd123162c744a58d57128a231c38f86cf055e0aac65987730f021e0c3258431032e20c446e89d310da139cb05836306ce1f3476540a5801a004c0da8a6114ea29ac4c48a7314921b5c7d189451296250c5fd8d5717a229bc38f831b014a1ecc0b091951afe309c30f8bd8836b00340098a6b14e629bc38f8af9128a2fec3d990ad27d90296009831b0e3e2be44a28bfb0f6605844a18bd10d9e1914a8a85b9014a06c64109523059220b2052caf91296302c6ab894518b21b3c15782ff0ce21de405284bd126506be0099523032e06ae0098e2083330fcc0fa9028832f004c4df8301166a0cfa0c1d0c305b104ce009813282e30fcc0fa8f5e82d3004c3a89450829b004c1fa8bff02be07320a5c345161d004e0068012824f196c09386ed094e0d24aa64149906227ac2fb414185de30ac50e4135829a0482094c9d50f15049e1378c5101ce27f48788331048504861c8836902820042057c6ed015d04665418a6f15a20c4475d40b18162077208bc031161e3462086c7431a2e086c905410183ea0fa466140f586420e1c8f54025804a008401191511311037618983d70ece3202067c9ff1a8902e69c18a8314b24b6c568406b868a15da019c06b01721d6c01940c5894e43e205cc06b24ea3142035c65b094e3edc03540b18d72029c055c4a70cb6578a050c1270429026e35c8e0b014d023e22b8b8708a502360f9894512962394605823126d901e60e5822c807f2be44a28c5f18b220b40a38ebf230a00fc865406b80662c3a02fc3151d7d01163d28bd1163a30c4a9182c90d32025a01ec743066d00e65098b410ee500161b188df000a582c12880ac8053274c180400d805201e4047800d029203a401c87330caa123c022871522023c7c08d81e50e8605e401e805f021100f608395b1023a0c0c92a848f011a03240898311040e089412f887510e6306c62f8b1d1262409c77d89df0a761dda01cc08f001a00a40a487330caa00f4035878b0136003432a80290f160524047803d00d61ccc64980150142178447e803904ea4f82050c08f029200a4006803d002a324c32a878b00d61ccc7d0856d1b5e03141af8039141a4e3a035c6550e661d5c38a8ea3199a077c649801529e615b4028828f16c900f632a8733007a4ddc24481c5057a03842af806b29de3e84276920c807b1954183875716b20484751803c81374a1424481c502d20382049c31307c20d3203cc1490052001c3e5808f001a01e4049848f24aa1ccc32a8f1f2b62011404681e50e2a1e3c3a19101128a252c4a7817918be355c6058815176e32045498a8f152a29341819543207e097c2a78223044a03d471a409380f205240148007001a1ccc32a80930142026c829878f128a317c3c580ab07ae2ce424484910072497472f409b81260034399802900f20524003808f016202e41eb8ea3199a324c04d89450f1e00540d5802e8137195462f88a51672124404d40b980f202ac04940b1800e0c4c055c581151502868cc8092813703943d4875719aa1c541b982850a8219e41d64093801a1954399802900f2052400380e5011e2674a2d8b2b151e2a7c55f83d70db61e3c0e689451296250c4a78c5f114a2dbc58e88150672012c0f280bb01262af415a878b250a20640f08a7d2182060c04f874705fa08aa049c00d03ca1ccc05d808f00522afc0728b2b029201e4a2d8655000e199434793f1151e0f5c40c8e3703c101e60a48029001a01e492a87330caa123c0468f1f03ca001c3c7894518be2ecc1878255067901e600681490052001c03c8757012501e632a88ed16ca01e2049c00700f201ac070961080f3195439987c707aa48342488571016e0a42035c6550e6603945b285e1052a0e2ca3e8e4709120dca014c08f001a0434620400d80d60034014808f1b3e017c00a899b160207c46c295ed08e228344be814a80bf3eec08095ed1ac24402025c7a902564d5a006c00d00d603240a48029000e012c059808f023603040728109014e041c649805f11362454654807901ae15ecb0284ae80bf02cc209864907ae0c4c3d4811318b2317c45288df23920ce40cc81ed00bd022620a901680bf04a4096841307ae158c2ca8591140602e42a98fd1120e3a1a006c04b029200a400380e5011e)) (q (ReplayFast.packedGroup 6 0x2dbc2da805f2a2a4eb43da882510520f54442803f011e2a0c3c289eb03da08a46f68363039e0b7c144403f865204341324039801a004c00f800303fa029c94f90210f1e25144a18bfb17a22c7401c8ad515a2017c6e08979064e1c7c18d9515212254c43d985b107aa04d4009808305960a6c69a829f11662a0201cc013001a000c053801f0f1e251462c8bd7129e20544a18bd112962dbc6ab9021253e07f4324893d02d2386c416883110da02c4a4c8adb135e3cec3e8821f0072179c988841f007e0fac4cd80791dee551a058c01317f625e41938bbe80bf004c39485bd1a29007e00980030c36007c072800700be1af43c7894518b22fec62f8bd701aa347c058897916221ca441290a909c606b404740d5801a004c001801f000e017c35e878f128a31645eb8943163a252c5b788a50c92039456d860317d615dc06b849518f20b740f487470822067c6458a872152134498b8a9905e606fc4e1909a81631af462c8dc117ae2a5435e8072811f004c08c871f05a10236009895a80bf003400980b115a9007e006861b0006007c128805f014e40843c7894518b22f5c0468073011e2b72039c0130c921e3c4a28bfb12f2316438f831b05a230a43d9850703da05840398c688163540c56840a184a2023e00986bd0f1e250c5e8894b16de05a44a28e3b0c9231645fd8099129e20540508181084635e4396808e8143004c35e8649127a05a4099807107e22234a2c8bfe81374384545409980261cac3d982af0cd9020600986bd0f1e250c5e8894b16de251404083e71dc902060098bfb07ca1af4324893d1c762efc4e790e480bf0034009800315aa192435e8ae314e626c400f82510f1e252c4a18b6f17a205a449e8adb12ae23ec63a89af031a107c02f803e803f020400f8003168e04144a28c5917f6317c04c859914bd0266009801f0102000c082894517f625e45a38c5917ae250c5e8894b16de317c30d808d096e05a471d8a5903e642140128196811b02345684081801a000c810402580261e3c4a18bd105f220841f88ee4803f0034009800315aa192457188d914ba29cc4d88b47020a25144a5894318b22dbc5e88f7d02d224f456d89571c8a23ec63a8c15135e11740c68317007d000e00187570132007c46b81dc803f0034009801f000603945668025157616d40404099801a004c00f8003159203945668025157616d40d48081a60e2ffa012c01f00061d5c56480250f1e026c0e84025801a2b343ab8007128a37040428a90803f004c0018007003e540c0068003004a2b0c040865b2b8a262a040c00d003e1b3c57c894518b2000c0038a5d01020bb479a878308ee2d1431440818eae196c38e87151d46131c35880c501590096006801f15f2250c58e8003000e1d5c5f580851d46035c7a492ec803f007c04081b7004a0206006801f014a000c07280a10d72077432d8757053a039c04c86af0c1202040ca84a11bd60b1a050c0070f1e25146e08a950eae021200fc217003d00960528003000e03943c7894517f62afc2da830c803f029400180a1000d000e006801300a600940018ae32a062b3a001c02500a6000c00f80b10cb604bc06a86b905ee074206ac01315761e3c4a2894b12862fec6e08d5717a233e41938a912122052c550855501aa051c58840d580262eba058c0b1002604bc0018343003e014c3c7894517f6370406a412f8026007c0978024828f1c7439281468297004c55d878f12862f444a28bfb022a4dd47f595b30fa653042088365079a0f545ff87b30b7a1c740a3d51b02f2078a06aca910416078c38e8b10803f003400f8ac301aa02bc4c540d5801a007c561898b001a4c8c00181150c6d007e001801f096206f200fc00d0006052c5544003804a014c001801f01aa023455d8581015e2a8206ac01303521e3c4a28bfb1a3e33e404680130f1e253440b894317a2251405589a1157626e42da85eb06fa490418087692881007e0068003004a2b3412c8ac315f20df44a1874317a2007c46b898a803f0034009865b158617ac99194c113162c3c5cf804703420354123400380260094029801f03ba1e3c322894512862fec5e880031a3e33e40558147134206c20a3c013004a000c097d50300a502ae00987250b723452001c00d0026007c0ee878f12862c745e880531552000c055841f184e26dc64540ab801a2a1c11090fc80070034009801f15522b3401281dd0f1e250c5e8894b1816355c4a28c5f18b2312c322861b00a61a3c52e88d9172a03dc1818b1b2a460b240c3936d009a20c4390841f10da000c118401f803e1bb4055401f8026009402981a90f1e19144a28943129e2fec5e88815003e347c67c808d208601a4983817f0b72548ca8d408d8026540a00fc00d002600940d4878f12862f444a58c0b128a317c32284b100a61a3c4d88acd14ba2364a918303059220c4133882d137e2074436801f17d2274c0a3878506220232012c1c7025e00340098adb00a60fb4012834303c207743c7894517f637043d98a950e3a082c0f1c2631d310786012814a83bf188453e418b97a2004c20f8c270fa230c40c589c6838f071c56441cb883e09c20e3c00d00a6085c56d80a1814229620e2c14b037b0d141a18268836b004c214807718621a0c34c419780b223d2012cac915ba009402980a5032e1e3c36a81bd036a) (ReplayFast.packedGroup 6 0xc5410f82651d7d00060018019023e064c0068001027e048c3c79247128a018c5fd82f50289064e00c8003023e118c09f81230f1e491c4a2894300c62fec5e882f5032605167fc85b1061900660fe80190206044c07481a5020e03243a281450212069c5158edd115505160fe80190346046c07481450047359c059401983fa0064011813b848a0782011c13b03fa00640b980b9054625144a18c4b17f6317c5e88195004607cc0ef83270be209540db413b83fa00640b9800308c604ea0b9ca6d25fe09bc537413b803207f409f878f128a317c625802303be160409d40eda7060ab200cc003003203b400a80019f0a3b840b98afd14120002076c019044e000a00cc24d03fa0036001899b0bce00640f38259001900664cd8b010a8a03b40f892c710f2006416441e780063e1424785b1091a469435c81e7047e0fb47bd424d83fa371409f878f12862f440c9c99b1602179c2a2824d0652064a165c6031db64c5a164c0e11e090b1e54a8aa51b8225143c785870d7200bc52095e506b9037621680dc857b27cc0ea4117868a0d0c08b856c82df3e9c0b787430bce079a0b7c4a70dca32bc0b7857e8573065419381b6856b33349ba8331143106de0db89bf110626e20c1c3111b8210a40c140ab8c8a02ac48b42b1a3322afa157cbd102410aae1a2899a80470084011880313190aa66b380028547276457f8a56853f118c829425b9482161c2318aa4844f118c00a421995a22a5452c86cb0f61078605881d184de02920dcca9129ce2a3a0dac581011d04ce5fd8d2f212e04ca0d8c58700fd05160818dc112d60512032c35500c906be53480ff14c64fb403681d082e3160403f415786aa0d64032408b8006027407480c10206069408381a30e3e0cac0b8895f12c225644b2880f1126337c6ab8bd1102a06bc0d88109034e022c04f927f02ae037a0d8c003020603a408380c10e3e05c40d28f5f03da0cac4ac8bd112ca20544b08d57035e21fc0d890ad016506c612a8419050e14220ccc197036903762fa8218815f02bc06e821703ba4ae405340dd8006046c06080af01ca040c083951512be1c7c0748199034a40a40f680e7020e037422180c881bb046c07281032a2a256445189611aae257c66d871f0b6a044c324820525b20374059816d982e1394af795ed0371037618981b113d6270c44081e0815f000c06080e90206041c124811d0346037408181a501d2041c081809d0e3e0cac4af895917a2095408d8965102a05b44b08d57101e092408e84b7022602bc07d8ca50e9620c443685610db204241108014828b096c0818113062637046a684191d0a226c45e85331fa2289c0a2809f138d037605781dc8027004c06e400580260012006c00d044d01060068040853b0034a98429b801a3d22146c00d051900ae006802a801f0034007404d80260132004c0130011016e009805a852700341704291801a5472147c00d0ced0a260098c428507004c458427980262bc213bc0131c2109c60098d1484df004c47d41538026054a134c0132119099e009918284cb004c49e40958026025212dc0131c350966006895684ab004ca91424f801a2fca126c01325a509260099512848f0034aa341e9801a07a2122c00d2621090e00982b484830034afb423f80262ffa11dc00d229503be00980ee80f7003403d41b9801a06e2119c00d21d508c60098caa845b004c671422b801a0962111c00d297d08560069020842300349914207801a4a7a102c0131a510806009941c83eb004c6bc41f3801a43620d1c00d03450646006819083cf004c4d741e3801a4b720f0c01305ad074600993f2839f003447b41c7801a4c920dec013140d06de00990908363004c7a341ad8026263a0d4c00d1b4d068600989e6833f004c8514197802610c20c0c013030106560098cf8831b004c5884187802630c20c1c0131ee105fe009878682d3004c41a41618026237a0a8c0131d01052e0098e1c828f004c6134135801a26c2097c0130f9d048600987d0823f003408f411980261f4a086c00d150d040e006810281ff003453940e7801a03fa06ac00d148902c60068ad4811f00345614083801a2b8a03fc00d155101e600983b480e7004c1d9406980260eb202ec00d081901660068acc807f003452e401f801a2a62001c013001a000c00f8ac7159a2b2457f894f102a29ac4a28bfb19f22684053803f01ca02ac68f89b916224c1c42380591b822a444a18b1d18be2fac30190a90aee035c53f9551092a0d9c02e901f044a079a02cc00d003e2b345648003007e03945638aff128a2fec55d85b502a100fe0068013003e2b345358003158e2b2457f89451b822a445fd8cf9129e20544a18bd118be029c4d08acf292e1f3c2f3803f157601a4a918e570b621c94012803911ea04841b48331123a01641b2904303ca198c119403f801a004c47d8acd15fe250c5e887cf031a25145fd8cf912962dbc6ab89a1012a0c9c167951b104a401416d8ba3030500e61a1836e803f0034001801f0072039401f8ad5157a16d418d8ad0807f003401c8007003e000c35e86490f1e251462c8bd7007e2b0c07f800d01ca367c13c95ed09ca2a647a4807e807f1af4001801f0f1e251462c8bd70072001c01f8073157d00fe009800701ca1af43c7894517f6347c3248c59013237044a18b1d1296))) (q (q (ReplayFast.packedGroup 6 0x92408e8007013a000401092b903b900860018007013a0394081810701821c7c0068109254604b4074832b12be224c4b28815190a024c0d2808912b2228c02584130202337c4078311033e0924057861b00021a3c06f885910d606cc2b080f906c1004e0008003000e02740738442801b000c003809d1d460002003c7cb000603a4089810300021a3c003800d0212069c18886d9055a2dec10d889319be095c645811d01ae004c33292a903961d0c15788ba802700045cf81dc801b000c00380010042003408e8013196a02ca010c001042e1b440ee40078f96000c08380e90226040c000868f000e04240d3808b062228ac15686651126337c0e588bd11762fec5e8818d061a065412a8187032e1c940af89168027000c08380e90e92040a003c0070f96000c006814f196a0002006c00301d2040c0008e610076004c3a18411016605dc09040078f96022a001c0030002001c0298a6f001a1b6c26c400d800629bc0068a490606001c53a878f12862f4412a894f102a25145fd80ff1312009c97f81f5228e061c08c845703020082013c78f000625145fd8001000e014c53a8a6f01fe262415e80030002001c0298a75196a06bc1558116801b0004001800700a61b9c5378a750f1e250c5e88255129e20544a28bfb01fe262400692ff1ca607d48a3818702321d0c28680c30666495c0bc8021836e02ac2fb400d8006001c53a80011cc2004c3a1893a80070084001800d004e04ec0414021801a00840868311014a000c000925500fe1b6c3c7894f102a250c58e8945114a317c332868f003e0a6c0d483d720e632047c88068804f00040068021021a0294001925500fe1b6c3c78943163a2f443e5841f012e048410d8743056e4aa49bd81c68043003400180a50002495403f86db0f1e250c5e8800100423a8c04140219ace000400f82111a623532006c003004e04ec02280210006000492a800d07da2aac54486db06220512022c0270042000c09d8adc804f0084000800324aa00340118027008a1ae401786db04f629e454580511b82104c0858049113646449264045801a36841f68144804f000416382b080472b744da8aab15122a6c36d89fa8043000c0009255001a19943478021004e008c0178251011a1b6c53c89950622107c36c82ad16f6070444980451176072a046c7cb001a0fb4001866500021a3c4d4938315060ab41888a2b0db2224c66f90cb04a6322c04f88bb01fa062a011c7cb001a1e3c0118c4b135203b2013c003056a0002010c00d004e008436d8a7903062a2a010c00d1b421f2c66783ed0f1e073462580210559009e54181831529004e7308afb1b6e00ea006c003000249540068013011a25143c7802f0db600ec0138aaa811b37046b380011d462a6a009c00d00023a8c56e400d8006000492a800d0026008c01786db1cc22bec01d8743082236dc72981771515008e1f6878f047e25144a1894f0b762fec62f8bd1102a06540ae81ab04aa02aa009c00300024954009802f0442096a009c9a90f96047c001800124aa00341f6878f047e251462585b10b6a37041568abf152a10442b68329019e06ec2b5400d8006000492a800d005e4a8401d836d16ad00360008003196a03941f6878f047e25144a1894f17f6317c6e0808d17a220540ae8a9515361c94393825503560ae45ab88f5061e0532005c32d024d000600680c9020e02e40008013027600040058023001a04241888103034a03940ba80b308c6370420980fb113622f42298c9902fa035c5f5811b0b6a160c5f68231017e21147ef40138002002c011800d02120c4406481070206069408980e5015e03045f586490e3e0cac06b895f12c2337c66d902902fe355c64581ed0aca158c96c87fd06f5003600680010016000c00983d70276007a009c023001a0434058800100160c4405286c3039a008c006810d016200040058311014a2bfc4a18b1d13be03944a28243114a317c09a80030276007c14d81a90026027c1148142801b0034001813b000100360118003001a056c4d28a81152600664fd89ef0031056e00680231b42000400583ed0d86051611f8edd0ba500360018001001a002a09dc1d70247039c0b640b98d8a03ec1178463014d00de32490b102d22562011c0010046180c5f580f309a200da011c00101ce367a00cc29f0545003654a82191b82118c4a2814480030004081811301d2069408380c9013a068c3a2800d0212069c18886d9063a04844558b7b043602cc5c585b103ca038c11b949c801b000404e810701921d140d1800d12d63534011400d81d2040c6e08022800300040018665001a020c53a8ad715ba26d454486c315fe0fb418889451296250c4a789db047e36d40a68bfb1aae2dbc58e8815032a06344ef8725024620944dc8ded10ca26fc0fc82251e9e40fa006c0b9000204ec0b980030032186c00689a5150218845158c4b016e1e3c7709052801b0fb43618aff0c4609bc11f89451296250c4a7841f17f62dbc5e88815131a0034392818c8173000409d8173000626a405c80ed08c6312c0a2c13f0f1d00060008ad715ba29d40418aff128a37041548a9a824743fc423815b1371000600080b1014a000c1378d67039d0006000821514de29b4137841903a900361f681ab04aa1d143618025001a23d4181891c801b009447a814d0f06) (ReplayFast.packedGroup 6 0x4fdc198819c807b00cc003865b007a0144000403d806607743c7894317a2001c13180530002039432d81c503fa4fdc01e80ee80a7000432d8dc924a645aca84404b80962a0a028c0ad06d5013e541831b14fd012e18c842904d2065c0de4047847619fa019c001000e196c1ab802d821e001a00cc001006a2d5a006c65b00c60d6414b4009973e00cc07995d1008d001e004800d01aa06c4004801f0162006400380010c0651cc0528beb27f215dc06b95db092a127c0ec8063005a118c770848f0b96032c0aa8cd1027a0dd415d8272805b1b0c02c8aff0c92252c4a18b6f163a1a546548def19b20432006c00700320034000860301a22fac57791550aee48f423485d7223609d4016818523de038498a400d80020064003860300120034a398001030a0642004c019001201166ea80008013006400380a70f1e25144a18bfb163a08042d8800905ce014c38f90b1014e2a4c4e8807a8013002400380a70f1e25145fd82010b62011404d894517f6000c0254009800e0394053878f128a2fec10085bb0b7216c462c8943163a252c5b78d570032186c2588009037e014417380532162013a029ca950d422a0a028c019014e1e3c4a28bfb040216c400380450c062fac079856b0ada45bc174404f8006029c5eb8a9315223abc32492d91852026413382c48097006c8bd4045a2aa000200cc019051a01140258019151e09746b785b102c5011600c8015008a012e00380e5014e35a401c4045809601144a2404b8f1e1ae483440458002001c0728bfb1bea1c74184818e80330064047800702e20004066800d03210066003801900020104072403b800203447704019800e0064082894517f600e407240198002001c0728019027e1e3c4a28bfb1a6e00e610081b90b6a2afc8588aba804f013c55f4019819a0002006c0db0001001e00380b10106073c0e84007800e003456b89b515362b7436189fb00262a22006c007004e00344d28a9315020064568400d8002009c66780070cca09bc54a89a91c5e0032013c0070027195400940258fc22962010c73d0001004e44c8000801b09bc3c78d6f128a253c0068bfb102a45ec159850b17b9003620c81f480131384000400780262d1c00380590f1e250c5e8894b16de020c058825918f22504097400780262d1c3c78943163a0034a33800d00262d1c3c7894518b22f5c4a18b1d17a222945fd800702a2008401280091502512c1ee858f1649008600080ef0e8605442f395db068615ac01c8239193a4f942709473051e080c0b5400d80262d1c3c7894518b2003456b8acf004e2b72006c007001a004c5a3878f128a31645eb894f102a250c5e88bfb004a0f740108d6e804b2d1c4a28c5917ae250c5e8894b16de2a4c5268a911c7619446778024801b0d0c006856c8027001c00980b10106016432486bd003e04d430d878f128a252c4a18b6f17a22c7421582650076043418c8b8900ee065c0b08229029100ee00080590d7a1e3c4a58b6f0c92250c5e88265003e10ac4a788152bb600ec12893e907aa073c02e81ab04de11441508d208077000410481ff238607aa013c31b0e3e16c4a64400981ba02046508a7f0ce60c6421480770012090c06c4013853a004c053800304a21e3c4a2894318b22fec4528bd7004e2b5c567864901320f745be85b10b7616e42b584770cde0b1418f8277038616440394027929e20544a18bd1128a2fec1ee8b7d004345ec20c845108a616ec2dc82b313720682009c007053a029c1a1856b08ee1e3c4a28943129e31645e8881500262b5c16091fb0e3e2b72009c61b07ba3a140d58d4d0832114429982d30bed00361a28edb25e20da2003c0070042004c0828b4712862f44013800d14ee2a6c60e8a8e804f2d1c082894518b22f5c4a18b1d12962dbc5fd802700762b5c5448ac50582297c17186490632017c6978cef19d22cfc4dc8531084900ee5a38105128a31645eb8943163a2f444a58b6f00762b1c52a943f14fd00ee5fd83e500762af454084b900be34bc84b831904d217bc48b403b97f60f940998a53287e29f2013cb47020a251462c8bd712862f444a58b6f152629dc54d8a4d151e2a44677814b012a2efc2df83f1047d0086058801f01060164047810d03c61af43c7894512862f4458e8121212e16140044013853a004c0008377019a396c35e8ad707ba2af451f806d1f39004e00083dd000e333c3c78d6f128a250c4a781f50b6231645fd8bd1102a2f5c8bd845108a60acc28589b90342076a006c78f12862f440068acf1576575c53f400d8f1e251462c8bd712862f440fe8081157a17ac25c4007800e023c00680110b0a0352003c00d168e00449e380070029004600081411ce900360008387064239a43c58fbb1d6e0d1c078838f016a059c02e400780020f7411f85b10ada15ac2408eb680070cd4000c011000200843298003000e0274006811b0c0618aa006c00300420004003809d0022194c006810901ca03a408185b5046202dc31c856e8023000c05980e90206370445e8107001a04242098f95023a004c010800124aa000c003809d04f61b9c0068beb00620144af28011021601240ac90f08043000c01080b301d2041c08180c104920474057800d000e02740008beb0ab2180c0188085246e15dc07586a30d5a042c14040218006040c07481070182)) (q (ReplayFast.packedGroup 6 0x9841c24011800600341464003804e000a000c05f019a000406c865d06ca004200bc05f0f1615b433080ea8007008400b80e5001a04144a2894b18b22fec6ab8bd7000637d400e8a3d14aa2b1c5648587006632f200ec00500be1e2c323802480070014006805f0f16048c00186610cc62fac09b808c802f0084016800d048e001402f85850b0e081c00e809f03b2005c031805d052a04dcaf983cb01e6025c8b5402d823e003412380050b0a081c1a183450ada1904105916e802f0014006805f1f76005c734807c80430084002805f0f1619840758f7f04e10096138878f0b62251402b856a8043009438f8ac7000a0084016822302f6547a012c025005b0014006805f00061e2c33080eb024648f45f5802b93fa024a012cad11592547c4d480a08043017c025802d1232098433080f306fe03ac109400d800a017c00680a5004208ac01286dd007600fa010c0210056001401c8034804300340158021000a017c072802f199a02c2017c00d048a0744041402b801a0084052878f128a252c4a1894f189631646ab8bd1102a00bc01f802b046635fc3a18529001a0294181805901ee0014021804d09ca039c30187e7082257bc02080310161010600680a512aa39542808040809b0434041824504aa30740264043821a0394041824504aa051c22b81810c4e17da015c00d005e00fc010878f129e20544a58b6f00b2043405280050e3a1c843918041082209140158043016100ae845802a808719240f48ce8808300340528303026a00141d28eef212a01e2010c021000a02ac067805d005e352403d40338e8e099a012c0a7027e02f400f400d800a003401c8032803f007c0124033801a001402f806b01a600cc2b6856f247a175c02e80950112033c4858093011609b40cd818909021c5438b80ed06e500ee02180de801b0034013c0e900090046049815700dd0036006800501ba01ac01d80350ada15bca7880e106aa16c407782710e3a026a006c0e7000a017c035800d002215b42b780410b62146c38e8027009e041403b808902da250c48581fd17a201d460e866306150006094800081eb04c40004017802e0002079c3470001006e0fb80008007000c00d407d80fa0002078d3f7000103be0b2800081db0a9c00040eb9d6e0002074d4ed0001037e8f5800081bb34dc00040db9e82000206cc3250001035633e800081a7061400040d184fa0002067cdad0001033669e8000819709fc00040c599fe000205fd633000102e66d98000816f032c00040af84e60002055ce75000102a688d8000813f576c000409babba000204cc26b0001025e10e8000812b47bc000409385860002047d4d90001023699a800081172de40004089a6660002043d24900010216929800081032bbc000407f9b92000203dca1d000101e600188ac80ef450c00040739cde0002038cd4f000101b6069800080d7034400040658642000202fc323000101761fc800080ab0fec0004053841a0002025c3870001010e1c98000808300040688005064600342b685b1051100f600083230caa092ca6c8d50807300040688aef02221244a13403580820002019c00106864552017c001000a0c8c006402d800207fc09c402380020c849fc8cd922b249241cb837e803f1b0c927401d84822aaa007c0232bf22d52006c01d0001001e01a8000800b003c002800d000e00cc03f80010ca602a42c0808f05262fac018860305f6044424482750262083c1458f74801f001c0068005001e000403f85870b020354047829301a245543018c9d247a04c48f78cd4801f003402c80a515f2250c00380051d46003400384a7163a007c0868757018a086c04380d70af50016006801f000e020c052800f00fe0014016810d03c600bc03f86db010633c403f86db0f1e402c090874317de01fc4a18c4b163a01dc10d92a9007e0c0c2c3804c805f01740da4005801a0294007807f0db6020c00f8135000e01643c78945128622945e88b1d201600b408681e306322e242ab80771dce065c0c38743104e01c4418885310de221401780050b2a27ac0e48078805f0c640a981c9050e0a9402a94b8804700041c3823d24a6088415b8049046a03c2007c00d0106007c003800f0ca61b94011810d03c60c642538fa70d6a1d0c10d822c80470004003800f001a029404180f5007e1b740b7400f801a029402c8af912862c745e88083003e001c016810d0aae01dc3a1821b0189003600080390066001c01e8001001e003407280070072011c028905b0e6e034c029400f8002001c00680390e3a09ac028400d8066008c0038039008e00bc3c7894517f609c42d8800d001e010a023c3b70001008e00080330072001c38e826b005e1e3c4a7881512862c745e88c4b001a02a407b82990712333c011804b008e03bc5f7918b0ed60132029d23d008500f64af8c4b0f1e0edc017400d800200e4006905b01a600f2006c001000e00e400680530912446c666405d8002441403540518eae0142029c0011e8233440328570807b0d542b640398072001c3ab803303ba1e3c4a28bfb040216c432d824f0ad500e6019803d03ba1e3c4a28bfb007208042d8800f800245542b6800f0ad5012e003868f15ba012c54a40518002196c8c3871527ee131c15b403d8066001c0ee878f128a2fec100803d052216c4000865b0f16) (ReplayFast.packedGroup 5 0x1101d200740088003000a000408e83030012001c0598ea322f20422004c011000e000438e8050800f007400280030166001c000811d013a006c08481fb08520f741818a0100b606b445f88bd11760a1466f88a517a248146549087164a061c0cb80d70436049405180af03de116c05480b70169001e00380010015001e00880090cb6001c751801080130004004800b815a004400080bf16ad0026005800900320042003c0070f15002600480108017004408a80a916ad0006008865b00021d5c0058071018611a4078400b8022000432d800b0c0603d43c5400b802200043ab865b2572093c040801480030044023801101d2000c05980010182027400b800b021207ec002801d001a40749518f93025604b40148278801700443688085001e01fa000c01100160004001800b013a006c002801d0026000c0fd810901660774060801704a242c480e895f12b21d344078cdf17a2066200dc10f0021002e00886d10015005e00e80050022000c38e871f01320302009c68f00230014001801d0026004408480c9002e006c08e8175045e0c0c112801f01f6038405c80d100c201b4044923d03ca046c12f94851945007e00280030022006c0ba80130496023c247801e8037000c00b80130caa03740718351008a001400180fb0022042408d802101ca16d400d812301650086001801d01921b14008809d034e1d145d68120802f000c00280130022005c01e8174802f1c74009865500a602ec07840138006068c009805f0022048c00b8e6900e62fac8e180eb04ea00aa009c003000a007400681a301ca030438f80a70022042406480b303f642c41ee8413254600dc4af896112b208144078cdb1aae228c5cb92d900d2070c4e140118026004200fc0db01a90046002801d0006029c06081a30022047400f871f0c0642a405983dd11d20a0c3a184110fcd004600181a30042007c00880c700ca034c02480cb059500460018011023a008c0d1860322ce3b6c66c82be804700740068003000a0c0c0d180e50192030425b871f014e046c07385b52a2a02444b089651aae2054aa18c2d1afe1d0c3a3855303a6437c033841101660f7422a4011800600440d14021887e021a00fc00301ce367c0d1401d8006041a00dc00527561eda008c04b004500360018112800b040c001c0270022000c35c800d000a017c05c805500da006c062801e8023029c001c00500be2ecc01380110006016400e8005001a017c3c590a917d6005c33080eb13fa024c8e1401d8162029457c894b16de0014041826f18ea1044122821b00be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2470805 : (runProg 6 (evenMask 217) (s2470805,get4 s2470805 0) p2470805).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h28 h32 h44 h58 h59 h64 h96 h106 h107 h117 h120 h122 h123 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u42 := (R u106 Z2117 106)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u105 := (R u121 (R u107 (R u106 Z2093 106) 107) 121)
  have good : Claims4 f s2470805 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3321,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z875,Z3984,Z875,Z875⟩,Z1517,(R u107 Z2413 107)⟩,⟨⟨(R u71 Z312 71),Z3521,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1002,Z4071,Z1002,Z1002⟩,(R u106 Z1721 106),Z2583⟩,⟨⟨(R u44 Z536 44),Z3761,(R u44 Z536 44),(R u44 Z536 44)⟩,(R u32 Z1178 32),(R u6 Z1918 6),(R u117 Z2727 117)⟩,⟨⟨(R u7 Z695 7),Z3903,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1372 u123 123),(R u44 Z2240 44),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3372,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z903,(R Z4008 u120 120),Z903,Z903⟩,(R u32 Z1543 32),Z2439⟩,⟨⟨(R u1 Z377 1),Z3579,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1057,Z4106,Z1057,Z1057⟩,Z1775,Z2623⟩,⟨⟨(R Z578 u108 108),Z3816,(R Z578 u108 108),(R Z578 u108 108)⟩,(R u121 Z1246 121),Z1952,Z2765⟩,⟨⟨(R u71 Z730 71),Z3925,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1426 u96 96),Z2304,(R u57 Z3111 57)⟩⟩,⟨⟨⟨Z161,Z3418,Z161,Z161⟩,⟨Z937,(R Z4028 u120 120),Z937,Z937⟩,Z1579,(R Z2484 u108 108)⟩,⟨⟨Z448,Z3617,Z448,Z448⟩,⟨(R u70 Z1099 70),Z4144,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u44 Z1817 44),Z2651⟩,⟨⟨Z622,Z3854,Z622,Z622⟩,(R (R Z1295 u28 28) u58 58),(R u71 Z1999 71),(R Z2805 u120 120)⟩,⟨⟨(R u1 Z795 1),Z3944,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1462,(R Z2351 u42 42),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3488,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z974,Z4048,Z974,Z974⟩,(R u1 Z1649 1),(R u121 (R u117 Z2531 117) 121)⟩,⟨⟨(R Z498 u43 43),Z3689,(R Z498 u43 43),(R Z498 u43 43)⟩,⟨(R u71 Z1139 71),Z4166,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1852,Z2667⟩,⟨⟨(R u6 Z653 6),Z3877,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1343 u28 28),(R Z2063 u120 120),Z2849⟩,⟨⟨(R u65 Z837 65),Z3966,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1487,(R u106 Z2372 106),(R (R Z3258 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3325,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z882,Z3988,Z882,Z882⟩,(R Z1529 u96 96),Z2418⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3546,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R (R Z1028 u5 5) u53 53),Z4076,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,(R u106 Z1727 106),(R Z2591 u122 122)⟩,⟨⟨(R Z548 u28 28),Z3775,(R Z548 u28 28),(R Z548 u28 28)⟩,(R (R Z1213 u96 96) u120 120),(R u6 Z1924 6),(R u117 Z2736 117)⟩,⟨⟨(R u7 Z703 7),Z3907,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1404,(R u44 (R (R Z2246 u42 42) u43 43) 44),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3378,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z913,Z4012,Z913,Z913⟩,Z1547,(R u44 Z2446 44)⟩,⟨⟨(R u65 Z396 65),Z3596,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1069 6),Z4111,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u107 Z1783 107),Z2633⟩,⟨⟨Z590,Z3824,Z590,Z590⟩,(R u121 Z1255 121),(R u7 Z1968 7),Z2770⟩,⟨⟨(R u32 Z745 32),(R Z3931 u120 120),(R u32 Z745 32),(R u32 Z745 32)⟩,Z1434,(R (R Z2323 u105 105) u125 125),(R u57 Z3124 57)⟩⟩,⟨⟨⟨Z189,Z3434,Z189,Z189⟩,⟨Z947,Z4032,Z947,Z947⟩,(R Z1584 u96 96),(R u57 Z2490 57)⟩,⟨⟨(R u106 Z454 106),Z3632,(R u106 Z454 106),(R u106 Z454 106)⟩,⟨Z1105,(R Z4149 u120 120),Z1105,Z1105⟩,Z1829,Z2655⟩,⟨⟨(R Z630 u69 69),Z3861,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1303,(R u71 Z2004 71),Z2813⟩,⟨⟨(R u1 Z804 1),Z3948,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1471,Z2358,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3498,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z979,Z4055,Z979,Z979⟩,(R u65 Z1670 65),Z2554⟩,⟨⟨Z506,Z3706,Z506,Z506⟩,(R u71 Z1148 71),Z1879,Z2681⟩,⟨⟨(R u70 Z668 70),Z3881,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1347 u28 28) u59 59),(R u106 Z2161 106),Z2862⟩,⟨⟨Z849,(R Z3972 u120 120),Z849,Z849⟩,(R u32 Z1492 32),Z2384,Z3291⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3333,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z892,Z3998,Z892,Z892⟩,Z1534,Z2422⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3564,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1035,Z4083,Z1035,Z1035⟩,(R u106 Z1736 106),Z2604⟩,⟨⟨Z559,Z3783,Z559,Z559⟩,(R u57 Z1220 57),(R u70 Z1940 70),(R u117 Z2745 117)⟩,⟨⟨(R u71 Z714 71),Z3911,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1411,Z2283,Z3096⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3385,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z924,Z4016,Z924,Z924⟩,Z1553,(R Z2459 u64 64)⟩,⟨⟨(R u65 Z408 65),Z3606,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1076 6),Z4134,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1799,(R Z2642 u123 123)⟩,⟨⟨(R Z602 u5 5),Z3828,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u121 Z1261 121),(R u7 Z1977 7),(R Z2778 u53 53)⟩,⟨⟨(R u32 Z758 32),Z3935,(R u32 Z758 32),(R u32 Z758 32)⟩,Z1452,Z2329,(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3445,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z951,Z4039,Z951,Z951⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R u57 Z2503 57)⟩,⟨⟨(R u106 Z463 106),Z3644,(R u106 Z463 106),(R u106 Z463 106)⟩,⟨(R u7 Z1118 7),(R Z4154 u120 120),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1838,Z2659⟩,⟨⟨(R u6 Z638 6),Z3865,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1317 u122 122),Z2023,Z2824⟩,⟨⟨(R u65 Z821 65),Z3952,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1479 u125 125),(R u106 Z2362 106),(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3506,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z987,Z4060,Z987,Z987⟩,(R u65 Z1682 65),(R Z2567 u58 58)⟩,⟨⟨(R u107 Z516 107),Z3742,(R u107 Z516 107),(R u107 Z516 107)⟩,(R u71 Z1155 71),Z1889,Z2688⟩,⟨⟨(R u70 Z676 70),Z3885,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1351,(R (R u106 (R Z2168 u105 105) 106) u122 122),(R Z2880 u64 64)⟩,⟨⟨Z858,Z3976,Z858,Z858⟩,(R u32 Z1497 32),Z2392,(R (R Z3312 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3351,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z897,Z4002,Z897,Z897⟩,(R u32 Z1538 32),Z2432⟩,⟨⟨Z368,Z3572,Z368,Z368⟩,⟨(R u117 Z1043 117),Z4088,(R u117 Z1043 117),(R u117 Z1043 117)⟩,Z1752,Z2617⟩,⟨⟨Z574,Z3789,Z574,Z574⟩,(R u57 Z1229 57),(R u70 Z1947 70),(R (R u117 Z2751 117) u125 125)⟩,⟨⟨(R u71 Z723 71),Z3921,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1421,Z2299,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3412,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z929,Z4023,Z929,Z929⟩,Z1573,Z2475⟩,⟨⟨Z424,Z3613,Z424,Z424⟩,⟨(R u70 Z1091 70),Z4139,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u44 Z1808 44),Z2647⟩,⟨⟨Z613,Z3833,Z613,Z613⟩,(R (R Z1291 u28 28) u58 58),(R u71 Z1991 71),(R u117 Z2787 117)⟩,⟨⟨(R Z786 u96 96),Z3940,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1456,Z2337,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3470,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z958,(R Z4044 u120 120),Z958,Z958⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R u121 Z2523 121)⟩,⟨⟨Z477,Z3654,Z477,Z477⟩,⟨(R u7 Z1126 7),(R Z4162 u120 120),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1848,Z2663⟩,⟨⟨(R u6 Z647 6),Z3873,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1321 u122 122),Z2048,(R u117 Z2844 117)⟩,⟨⟨(R u65 Z830 65),Z3962,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1483 32),(R u106 Z2367 106),Z3245⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3512,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z998,Z4065,Z998,Z998⟩,Z1696,Z2573⟩,⟨⟨Z528,Z3757,Z528,Z528⟩,(R u32 Z1168 32),(R Z1900 u69 69),(R Z2695 u120 120)⟩,⟨⟨Z686,Z3899,Z686,Z686⟩,Z1362,(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),(R Z2885 u64 64)⟩,⟨⟨Z868,Z3980,Z868,Z868⟩,Z1512,(R u107 Z2409 107),Z3317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3322,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z876,Z3985,Z876,Z876⟩,Z1525,(R u107 Z2414 107)⟩,⟨⟨(R u71 Z313 71),Z3522,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1003,(R Z4073 u120 120),Z1003,Z1003⟩,Z1722,Z2586⟩,⟨⟨(R u44 Z540 44),Z3762,(R u44 Z540 44),(R u44 Z540 44)⟩,(R u32 Z1181 32),(R u6 Z1920 6),(R u117 Z2729 117)⟩,⟨⟨(R u7 Z697 7),Z3904,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1373 u123 123),(R u44 Z2241 44),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3373,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z905,Z4009,Z905,Z905⟩,(R u32 Z1544 32),(R u44 Z2440 44)⟩,⟨⟨(R u1 Z379 1),Z3589,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1063 6),Z4107,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u107 Z1777 107),Z2626⟩,⟨⟨(R Z579 u108 108),Z3817,(R Z579 u108 108),(R Z579 u108 108)⟩,(R u121 Z1249 121),Z1958,Z2766⟩,⟨⟨(R u71 Z732 71),Z3926,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1427 u96 96),Z2306,(R u57 Z3112 57)⟩⟩,⟨⟨⟨Z163,Z3422,Z163,Z163⟩,⟨Z939,Z4029,Z939,Z939⟩,(R Z1581 u96 96),(R Z2486 u108 108)⟩,⟨⟨Z450,Z3618,Z450,Z450⟩,⟨(R u70 Z1100 70),Z4145,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1822,Z2652⟩,⟨⟨Z625,Z3858,Z625,Z625⟩,Z1297,(R u71 Z2000 71),Z2806⟩,⟨⟨(R u1 Z798 1),Z3945,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1465,(R Z2354 u42 42),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3489,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z975 u28 28),Z4049,(R Z975 u28 28),(R Z975 u28 28)⟩,(R u1 Z1650 1),(R u121 (R u117 Z2532 117) 121)⟩,⟨⟨(R Z500 u43 43),Z3690,(R Z500 u43 43),(R Z500 u43 43)⟩,⟨(R u71 Z1142 71),Z4167,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1854,Z2675⟩,⟨⟨(R u70 Z661 70),Z3878,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1344 u28 28) u59 59),(R u57 Z2081 57),Z2850⟩,⟨⟨Z840,Z3967,Z840,Z840⟩,Z1488,(R u106 Z2374 106),(R (R Z3259 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3327,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z884,Z3991,Z884,Z884⟩,(R Z1530 u96 96),(R u107 Z2419 107)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3547,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1031,Z4078,Z1031,Z1031⟩,(R u106 Z1730 106),(R Z2592 u122 122)⟩,⟨⟨Z554,Z3776,Z554,Z554⟩,(R (R Z1214 u96 96) u120 120),(R u6 Z1925 6),(R u117 Z2738 117)⟩,⟨⟨(R u7 Z704 7),Z3908,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1405,(R u44 (R (R Z2247 u42 42) u43 43) 44),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3380,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z916,Z4013,Z916,Z916⟩,Z1549,(R u44 Z2448 44)⟩,⟨⟨(R u65 Z399 65),Z3599,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1071 6),Z4112,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u107 Z1786 107),Z2636⟩,⟨⟨Z596,Z3825,Z596,Z596⟩,(R u121 Z1257 121),(R u7 Z1971 7),Z2771⟩,⟨⟨(R u32 Z749 32),(R Z3932 u120 120),(R u32 Z749 32),(R u32 Z749 32)⟩,Z1449,(R (R Z2325 u105 105) u125 125),(R Z3129 u53 53)⟩⟩,⟨⟨⟨Z190,Z3437,Z190,Z190⟩,⟨Z948,Z4033,Z948,Z948⟩,(R Z1585 u96 96),(R u57 Z2496 57)⟩,⟨⟨(R u106 Z457 106),Z3633,(R u106 Z457 106),(R u106 Z457 106)⟩,⟨Z1110,Z4150,Z1110,Z1110⟩,Z1831,Z2656⟩,⟨⟨(R Z631 u69 69),Z3862,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1307,Z2005,Z2814⟩,⟨⟨(R u1 Z806 1),Z3949,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1476 u125 125),Z2359,Z3211⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3500,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z982,Z4056,Z982,Z982⟩,(R u65 Z1673 65),(R Z2562 u58 58)⟩,⟨⟨(R u107 Z507 107),Z3725,(R u107 Z507 107),(R u107 Z507 107)⟩,(R u71 Z1150 71),(R u117 Z1881 117),Z2682⟩,⟨⟨(R u70 Z670 70),Z3882,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1348 u59 59),(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u122 122),Z2863⟩,⟨⟨Z852,Z3973,Z852,Z852⟩,(R u32 Z1493 32),Z2385,Z3293⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3335,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z894,Z3999,Z894,Z894⟩,(R u32 Z1535 32),Z2424⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3566,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u117 Z1037 117),Z4084,(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1742,Z2607⟩,⟨⟨Z561,Z3784,Z561,Z561⟩,(R u57 Z1223 57),(R u70 Z1941 70),(R (R u117 Z2747 117) u125 125)⟩,⟨⟨(R u71 Z717 71),Z3912,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1415,Z2284,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3386,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z925,Z4017,Z925,Z925⟩,Z1560,Z2464⟩,⟨⟨(R u65 Z411 65),Z3610,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1077 6),(R Z4136 u120 120),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1800,Z2643⟩,⟨⟨Z609,Z3829,Z609,Z609⟩,Z1263,(R u7 Z1978 7),(R u117 Z2784 117)⟩,⟨⟨Z761,Z3936,Z761,Z761⟩,Z1453,Z2331,(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3446,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z952,Z4040,Z952,Z952⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R u121 Z2516 121)⟩,⟨⟨(R u106 Z466 106),Z3645,(R u106 Z466 106),(R u106 Z466 106)⟩,⟨(R u7 Z1120 7),Z4155,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1841,Z2660⟩,⟨⟨(R u6 Z641 6),Z3866,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1318 u122 122),Z2025,(R Z2829 u53 53)⟩,⟨⟨(R u65 Z824 65),Z3955,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1480 u125 125),Z2363,(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3508,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z991,Z4061,Z991,Z991⟩,(R u65 Z1685 65),Z2568⟩,⟨⟨(R u107 Z519 107),Z3743,(R u107 Z519 107),(R u107 Z519 107)⟩,(R u71 Z1156 71),(R u117 Z1890 117),Z2689⟩,⟨⟨(R u70 Z677 70),Z3886,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1353,(R (R (R u106 Z2169 106) u108 108) u122 122),(R Z2881 u64 64)⟩,⟨⟨Z860,Z3977,Z860,Z860⟩,Z1499,Z2396,(R (R Z3314 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3352,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z898,Z4003,Z898,Z898⟩,(R u32 Z1539 32),Z2435⟩,⟨⟨(R u1 Z370 1),Z3574,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u117 Z1045 117),Z4089,(R u117 Z1045 117),(R u117 Z1045 117)⟩,Z1758,(R Z2618 u59 59)⟩,⟨⟨(R Z575 u108 108),Z3791,(R Z575 u108 108),(R Z575 u108 108)⟩,(R u57 Z1231 57),(R u70 Z1949 70),(R (R u117 Z2752 117) u125 125)⟩,⟨⟨(R u71 Z726 71),Z3922,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1422 u96 96),Z2300,(R (R Z3103 u108 108) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3413,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z931,Z4024,Z931,Z931⟩,Z1575,Z2477⟩,⟨⟨Z427,Z3614,Z427,Z427⟩,⟨(R u70 Z1093 70),Z4140,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u44 Z1810 44),Z2648⟩,⟨⟨Z616,Z3835,Z616,Z616⟩,(R (R Z1292 u28 28) u58 58),(R u71 Z1993 71),(R u117 Z2788 117)⟩,⟨⟨(R Z789 u96 96),Z3941,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1457,Z2339,Z3198⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3472,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z964,Z4045,Z964,Z964⟩,Z1640,(R u121 (R u117 Z2525 117) 121)⟩,⟨⟨Z480,Z3656,Z480,Z480⟩,⟨(R u7 Z1127 7),(R Z4163 u120 120),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1849 u108 108),Z2664⟩,⟨⟨(R u6 Z648 6),Z3874,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1322,(R Z2060 u120 120),(R u117 Z2845 117)⟩,⟨⟨(R u65 Z832 65),Z3963,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u32 Z1484 32),(R u106 Z2368 106),Z3246⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3515,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z999,Z4068,Z999,Z999⟩,Z1699,Z2577⟩,⟨⟨Z529,Z3758,Z529,Z529⟩,(R u32 Z1172 32),Z1905,(R Z2696 u120 120)⟩,⟨⟨(R u7 Z688 7),Z3900,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1365,(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),(R u57 Z2923 57)⟩,⟨⟨Z870,Z3981,Z870,Z870⟩,Z1513,Z2410,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3323,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z878,Z3986,Z878,Z878⟩,Z1526,(R u107 Z2415 107)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3524,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1004,Z4074,Z1004,Z1004⟩,(R u106 Z1724 106),(R Z2588 u122 122)⟩,⟨⟨(R u44 Z542 44),Z3763,(R u44 Z542 44),(R u44 Z542 44)⟩,Z1186,(R u6 Z1921 6),(R u117 Z2730 117)⟩,⟨⟨(R u7 Z700 7),Z3905,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1374 u123 123),(R u44 Z2242 44),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3375,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z907,Z4010,Z907,Z907⟩,Z1545,(R u44 Z2442 44)⟩,⟨⟨(R u1 Z383 1),Z3591,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1065 6),(R Z4109 u120 120),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1778,Z2627⟩,⟨⟨Z580,Z3820,Z580,Z580⟩,(R u121 Z1251 121),(R u7 Z1965 7),Z2767⟩,⟨⟨Z739,Z3927,Z739,Z739⟩,Z1428,Z2311,(R u57 Z3117 57)⟩⟩,⟨⟨⟨Z187,Z3424,Z187,Z187⟩,⟨Z942,Z4030,Z942,Z942⟩,(R Z1582 u96 96),(R Z2487 u108 108)⟩,⟨⟨(R u106 Z451 106),Z3619,(R u106 Z451 106),(R u106 Z451 106)⟩,⟨(R u70 Z1102 70),Z4146,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1826,Z2653⟩,⟨⟨(R Z627 u69 69),Z3859,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1298,(R u71 Z2002 71),Z2811⟩,⟨⟨(R u1 Z800 1),Z3946,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1466,(R u106 Z2356 106),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3491,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z976 u28 28),Z4051,(R Z976 u28 28),(R Z976 u28 28)⟩,(R u1 Z1655 1),Z2541⟩,⟨⟨Z503,Z3696,Z503,Z503⟩,(R u71 Z1144 71),Z1857,Z2676⟩,⟨⟨(R u70 Z664 70),Z3879,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1345 u28 28) u59 59),(R u57 Z2083 57),(R Z2857 u120 120)⟩,⟨⟨Z845,Z3968,Z845,Z845⟩,Z1490,Z2379,(R (R Z3260 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3328,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z886,Z3992,Z886,Z886⟩,(R Z1531 u96 96),(R u107 Z2420 107)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3550,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1032,Z4081,Z1032,Z1032⟩,Z1731,(R Z2593 u122 122)⟩,⟨⟨Z555,Z3778,Z555,Z555⟩,(R (R Z1215 u96 96) u120 120),(R u70 Z1935 70),(R u117 Z2739 117)⟩,⟨⟨(R u7 Z706 7),Z3909,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1409,Z2276,Z3052⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3382,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z919,Z4014,Z919,Z919⟩,Z1550,Z2450⟩,⟨⟨(R u65 Z402 65),Z3602,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1073 6),Z4132,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u107 Z1789 107),Z2639⟩,⟨⟨Z599,Z3826,Z599,Z599⟩,(R u121 Z1258 121),(R u7 Z1974 7),(R Z2776 u53 53)⟩,⟨⟨(R u32 Z751 32),Z3933,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1450,(R (R Z2327 u105 105) u125 125),Z3158⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3441,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z949,Z4034,Z949,Z949⟩,Z1586,(R u57 Z2497 57)⟩,⟨⟨Z459,Z3635,Z459,Z459⟩,⟨(R u7 Z1113 7),Z4151,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1835,Z2657⟩,⟨⟨Z633,Z3863,Z633,Z633⟩,Z1309,Z2011,Z2815⟩,⟨⟨(R u1 Z811 1),Z3950,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1477 u125 125),(R u106 Z2360 106),Z3231⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3501,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z985,Z4057,Z985,Z985⟩,(R u65 Z1676 65),(R Z2563 u58 58)⟩,⟨⟨(R u107 Z510 107),Z3733,(R u107 Z510 107),(R u107 Z510 107)⟩,(R u71 Z1152 71),(R u117 Z1884 117),Z2683⟩,⟨⟨(R u70 Z673 70),Z3883,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1349,(R (R (R u106 (R Z2166 u105 105) 106) u108 108) u122 122),Z2869⟩,⟨⟨Z854,Z3974,Z854,Z854⟩,(R u32 Z1494 32),Z2386,Z3296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3339,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z895,Z4000,Z895,Z895⟩,(R u32 Z1536 32),(R u107 Z2425 107)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3568,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u117 Z1039 117),(R Z4086 u120 120),(R u117 Z1039 117),(R u117 Z1039 117)⟩,Z1746,(R Z2615 u59 59)⟩,⟨⟨Z565,Z3786,Z565,Z565⟩,(R u57 Z1225 57),(R u70 Z1944 70),(R (R u117 Z2748 117) u125 125)⟩,⟨⟨(R u71 Z720 71),Z3915,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1416,Z2289,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3388,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z926,Z4018,Z926,Z926⟩,Z1571,Z2469⟩,⟨⟨(R Z417 u105 105),Z3611,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u70 Z1086 70),Z4137,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1803,(R Z2644 u123 123)⟩,⟨⟨Z610,Z3830,Z610,Z610⟩,Z1269,Z1979,(R u117 Z2785 117)⟩,⟨⟨Z772,Z3937,Z772,Z772⟩,Z1454,Z2332,(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3467,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z954,Z4041,Z954,Z954⟩,(R (R u32 Z1611 32) u64 64),(R u121 (R u117 Z2519 117) 121)⟩,⟨⟨Z468,Z3651,Z468,Z468⟩,⟨(R u7 Z1122 7),Z4156,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1846 u108 108),Z2661⟩,⟨⟨(R u6 Z642 6),Z3867,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1319 u122 122),Z2028,(R Z2832 u53 53)⟩,⟨⟨(R u65 Z826 65),Z3956,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1481,Z2365,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3509,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z992,Z4062,Z992,Z992⟩,(R Z1687 u105 105),Z2570⟩,⟨⟨Z521,Z3746,Z521,Z521⟩,Z1158,(R u117 Z1892 117),Z2693⟩,⟨⟨(R u70 Z679 70),Z3895,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1356,(R u107 Z2214 107),(R Z2883 u64 64)⟩,⟨⟨Z863,Z3978,Z863,Z863⟩,Z1500,Z2398,(R (R Z3315 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3353,Z35,Z35⟩,⟨Z900,Z4004,Z900,Z900⟩,(R u32 Z1540 32),(R u44 Z2436 44)⟩,⟨⟨(R u1 Z373 1),Z3575,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u117 Z1048 117),Z4104,(R u117 Z1048 117),(R u117 Z1048 117)⟩,(R Z1768 u43 43),(R Z2619 u59 59)⟩,⟨⟨(R Z576 u108 108),Z3792,(R Z576 u108 108),(R Z576 u108 108)⟩,(R u57 Z1232 57),(R u70 Z1950 70),Z2753⟩,⟨⟨(R u71 Z727 71),Z3923,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1423 u96 96),Z2301,(R (R Z3104 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3415,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z933,Z4025,Z933,Z933⟩,Z1576,(R Z2482 u108 108)⟩,⟨⟨Z433,Z3615,Z433,Z433⟩,⟨(R u70 Z1095 70),Z4141,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1812,Z2649⟩,⟨⟨Z618,Z3837,Z618,Z618⟩,(R (R Z1293 u28 28) u58 58),(R u71 Z1994 71),Z2796⟩,⟨⟨(R Z790 u96 96),Z3942,(R Z790 u96 96),(R Z790 u96 96)⟩,Z1459,Z2343,Z3199⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3473,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z972 u28 28),Z4046,(R Z972 u28 28),(R Z972 u28 28)⟩,(R u1 Z1644 1),(R u121 Z2528 121)⟩,⟨⟨Z486,Z3663,Z486,Z486⟩,⟨(R u7 Z1129 7),(R Z4164 u120 120),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1850 u108 108),Z2665⟩,⟨⟨(R u6 Z650 6),Z3875,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1336,(R Z2061 u120 120),(R u117 Z2846 117)⟩,⟨⟨(R u65 Z834 65),Z3964,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u32 Z1485 32),Z2369,Z3247⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3517,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1000,Z4069,Z1000,Z1000⟩,Z1705,Z2579⟩,⟨⟨(R u44 Z531 44),Z3759,(R u44 Z531 44),(R u44 Z531 44)⟩,(R u32 Z1174 32),(R u6 Z1912 6),(R Z2698 u120 120)⟩,⟨⟨(R u7 Z691 7),Z3901,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1370 u123 123),(R (R (R u107 Z2221 107) u108 108) u123 123),(R u57 Z2924 57)⟩,⟨⟨Z872,Z3982,Z872,Z872⟩,Z1514,Z2411,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3324,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z880,Z3987,Z880,Z880⟩,(R Z1528 u96 96),Z2416⟩,⟨⟨Z315,Z3545,Z315,Z315⟩,⟨(R (R Z1027 u5 5) u53 53),Z4075,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1725,(R Z2589 u122 122)⟩,⟨⟨(R u44 Z545 44),Z3764,(R u44 Z545 44),(R u44 Z545 44)⟩,Z1190,(R u6 Z1923 6),(R u117 Z2733 117)⟩,⟨⟨(R u7 Z701 7),Z3906,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1403,(R u44 Z2243 44),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3376,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z911,Z4011,Z911,Z911⟩,Z1546,Z2444⟩,⟨⟨(R u1 Z386 1),Z3593,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1067 6),Z4110,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u107 Z1780 107),Z2630⟩,⟨⟨Z583,Z3823,Z583,Z583⟩,(R u121 Z1252 121),(R u7 Z1967 7),Z2768⟩,⟨⟨(R u32 Z742 32),Z3928,(R u32 Z742 32),(R u32 Z742 32)⟩,Z1429,Z2317,(R u57 Z3118 57)⟩⟩,⟨⟨⟨Z188,Z3425,Z188,Z188⟩,⟨Z945,Z4031,Z945,Z945⟩,(R Z1583 u96 96),Z2488⟩,⟨⟨Z453,Z3620,Z453,Z453⟩,⟨(R u70 Z1103 70),Z4147,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1828,Z2654⟩,⟨⟨(R Z628 u69 69),Z3860,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1301,(R u71 Z2003 71),Z2812⟩,⟨⟨(R u1 Z802 1),Z3947,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1468,Z2357,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3495,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z977 u28 28),Z4054,(R Z977 u28 28),(R Z977 u28 28)⟩,(R u1 Z1659 1),Z2548⟩,⟨⟨(R u107 Z504 107),Z3697,(R u107 Z504 107),(R u107 Z504 107)⟩,(R u71 Z1146 71),(R (R Z1875 u5 5) u53 53),Z2677⟩,⟨⟨(R u70 Z667 70),Z3880,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1346 u28 28) u59 59),(R (R Z2086 u42 42) u43 43),Z2860⟩,⟨⟨Z847,(R Z3971 u120 120),Z847,Z847⟩,Z1491,Z2382,(R (R Z3263 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3331,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z889,Z3997,Z889,Z889⟩,(R Z1533 u96 96),(R u107 Z2421 107)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3563,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u117 Z1034 117),Z4082,(R u117 Z1034 117),(R u117 Z1034 117)⟩,(R u106 Z1733 106),Z2594⟩,⟨⟨Z556,Z3780,Z556,Z556⟩,Z1216,(R u70 Z1938 70),(R u117 Z2742 117)⟩,⟨⟨Z709,Z3910,Z709,Z709⟩,Z1410,Z2280,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3384,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z921,Z4015,Z921,Z921⟩,Z1552,(R u44 Z2453 44)⟩,⟨⟨(R u65 Z405 65),Z3603,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1074 6),Z4133,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1795,(R Z2641 u123 123)⟩,⟨⟨(R Z601 u5 5),Z3827,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u121 Z1260 121),(R u7 Z1976 7),(R Z2777 u53 53)⟩,⟨⟨(R u32 Z755 32),Z3934,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1451,(R (R Z2328 u105 105) u125 125),Z3168⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3443,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z950,Z4036,Z950,Z950⟩,(R u32 Z1589 32),(R u57 Z2502 57)⟩,⟨⟨(R u106 Z460 106),Z3639,(R u106 Z460 106),(R u106 Z460 106)⟩,⟨(R u7 Z1116 7),Z4152,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1837,Z2658⟩,⟨⟨(R u6 Z635 6),Z3864,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1312,Z2019,Z2823⟩,⟨⟨Z814,Z3951,Z814,Z814⟩,(R Z1478 u125 125),(R u106 Z2361 106),(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3505,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z986,(R Z4059 u120 120),Z986,Z986⟩,(R u65 Z1679 65),(R Z2565 u58 58)⟩,⟨⟨(R u107 Z513 107),Z3735,(R u107 Z513 107),(R u107 Z513 107)⟩,(R u71 Z1153 71),(R u117 Z1886 117),Z2687⟩,⟨⟨(R u70 Z674 70),Z3884,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1350,(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122),Z2875⟩,⟨⟨Z856,Z3975,Z856,Z856⟩,(R u32 Z1496 32),Z2390,Z3302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3341,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z896,Z4001,Z896,Z896⟩,(R u32 Z1537 32),(R u107 Z2427 107)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3570,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1041,Z4087,Z1041,Z1041⟩,Z1749,(R Z2616 u59 59)⟩,⟨⟨Z567,Z3787,Z567,Z567⟩,(R u57 Z1226 57),(R u70 Z1946 70),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨(R u71 Z721 71),Z3916,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1417,Z2297,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3390,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z928,Z4020,Z928,Z928⟩,Z1572,Z2471⟩,⟨⟨Z421,Z3612,Z421,Z421⟩,⟨(R u70 Z1089 70),Z4138,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u44 Z1804 44),(R Z2646 u123 123)⟩,⟨⟨Z612,Z3832,Z612,Z612⟩,Z1274,(R u71 Z1988 71),(R u117 Z2786 117)⟩,⟨⟨Z778,Z3938,Z778,Z778⟩,Z1455,Z2333,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3469,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z955,Z4042,Z955,Z955⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),(R u121 Z2522 121)⟩,⟨⟨Z474,Z3653,Z474,Z474⟩,⟨(R u7 Z1124 7),Z4157,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1847 u108 108),Z2662⟩,⟨⟨(R u6 Z644 6),Z3868,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1320 u122 122),Z2033,(R u117 Z2843 117)⟩,⟨⟨(R u65 Z828 65),Z3961,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u32 Z1482 32),(R u106 Z2366 106),(R Z3237 u59 59)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3510,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z993,Z4063,Z993,Z993⟩,Z1693,Z2571⟩,⟨⟨Z527,Z3756,Z527,Z527⟩,Z1163,(R u117 Z1895 117),(R Z2694 u120 120)⟩,⟨⟨Z682,Z3896,Z682,Z682⟩,Z1360,(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),(R Z2884 u64 64)⟩,⟨⟨Z866,Z3979,Z866,Z866⟩,Z1506,(R Z2404 u43 43),(R (R Z3316 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3359,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z902,(R Z4007 u120 120),Z902,Z902⟩,(R u32 Z1541 32),Z2437⟩,⟨⟨(R u1 Z376 1),Z3577,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1051 u69 69),Z4105,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u107 Z1774 107),(R Z2620 u59 59)⟩,⟨⟨(R Z577 u108 108),Z3813,(R Z577 u108 108),(R Z577 u108 108)⟩,(R u57 Z1234 57),(R u70 Z1951 70),Z2764⟩,⟨⟨(R u71 Z729 71),Z3924,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1424 u96 96),Z2302,(R u57 Z3106 57)⟩⟩,⟨⟨⟨Z141,Z3417,Z141,Z141⟩,⟨Z935,Z4026,Z935,Z935⟩,Z1578,(R Z2483 u108 108)⟩,⟨⟨(R Z443 u42 42),Z3616,(R Z443 u42 42),(R Z443 u42 42)⟩,⟨(R u70 Z1097 70),(R Z4143 u120 120),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u44 Z1814 44),Z2650⟩,⟨⟨Z619,Z3839,Z619,Z619⟩,(R Z1294 u58 58),(R u71 Z1997 71),Z2797⟩,⟨⟨Z792,Z3943,Z792,Z792⟩,Z1460,Z2345,Z3200⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3479,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z973 u28 28),Z4047,(R Z973 u28 28),(R Z973 u28 28)⟩,(R u1 Z1647 1),(R u121 Z2529 121)⟩,⟨⟨(R Z496 u43 43),Z3686,(R Z496 u43 43),(R Z496 u43 43)⟩,⟨(R u7 Z1130 7),Z4165,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1851 u108 108),Z2666⟩,⟨⟨(R u6 Z651 6),Z3876,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1339,(R Z2062 u120 120),(R u117 Z2847 117)⟩,⟨⟨(R u65 Z835 65),Z3965,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1486,Z2371,Z3257⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3519,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1001,Z4070,Z1001,Z1001⟩,(R Z1715 u42 42),Z2580⟩,⟨⟨(R u44 Z534 44),Z3760,(R u44 Z534 44),(R u44 Z534 44)⟩,Z1176,(R u6 Z1915 6),(R Z2699 u120 120)⟩,⟨⟨(R u7 Z694 7),Z3902,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1371 u123 123),(R (R u107 (R Z2222 u105 105) 107) u123 123),(R u57 Z2925 57)⟩,⟨⟨Z873,Z3983,Z873,Z873⟩,Z1516,Z2412,Z3320⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2470805 ok2470805)

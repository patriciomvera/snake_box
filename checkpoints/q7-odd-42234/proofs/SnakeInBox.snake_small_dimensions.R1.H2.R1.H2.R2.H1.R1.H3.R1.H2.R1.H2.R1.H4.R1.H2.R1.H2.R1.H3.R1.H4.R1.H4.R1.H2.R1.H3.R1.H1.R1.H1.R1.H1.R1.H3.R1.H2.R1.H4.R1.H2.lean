import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s2458773 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3227927) (lf 548869) (lf 548869)) (node (lf 8486285992611741450374) (lf 116559507521576) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1663171) (lf 140202699579599)) (node (node (lf 1302663) (lf 3342663) (lf 1302663) (lf 1302663)) (node (lf 3154468903) (lf 139652204838996) (lf 3154468903) (lf 3154468903)) (lf 129206375243971) (lf 131407143297191)) (node (node (lf 972865490509791368) (lf 3539315) (lf 972865490509791368) (lf 972865490509791368)) (lf 11437260579666835849238) (lf 1745043) (lf 69826438324327)) (node (node (lf 6509830175) (lf 11274616839) (lf 6509830175) (lf 6509830175)) (lf 68723570810925) (lf 16711885001) (lf 1153060608667254972))) (node (node (node (lf 73733) (lf 3227943) (lf 73733) (lf 73733)) (node (lf 828759099802157192) (lf 123157382692916) (lf 828759099802157192) (lf 828759099802157192)) (lf 125908377215173) (lf 12986944728738332016672)) (node (node (lf 1204243) (lf 3359063) (lf 1204243) (lf 1204243)) (node (lf 8781505959783715651750) (lf 125359358771296) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7315628109) (lf 8120770601)) (node (node (lf 120409073868947) (lf 3506557) (lf 120409073868947) (lf 120409073868947)) (lf 66524279136297) (lf 12544200349672429617172) (lf 17114718383)) (node (node (lf 87650737709102135901454371) (lf 15033171975) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 4228341815) (lf 68725718556749) (lf 140203706269886))) (node (node (node (lf 1630343) (lf 3277107) (lf 1630343) (lf 1630343)) (node (lf 129205167055019) (lf 136351656640566) (lf 129205167055019) (lf 129205167055019)) (lf 118211393167559) (lf 6778806307)) (node (node (lf 10182981046450943836164) (lf 3514795) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3959840803) (lf 138554169589866) (lf 3959840803) (lf 3959840803)) (lf 5302214727) (lf 130857723322538)) (node (node (lf 12684861595) (lf 11274616837) (lf 12684861595) (lf 12684861595)) (lf 1531963) (lf 122610110881943) (lf 140753462198480)) (node (node (lf 99517413499043) (lf 12080021521) (lf 99517413499043) (lf 99517413499043)) (lf 140200551866551) (lf 139103053717709) (lf 3227907))) (node (node (node (lf 1417373) (lf 3277117) (lf 1417373) (lf 1417373)) (node (lf 11879686315) (lf 14631370824) (lf 11879686315) (lf 11879686315)) (lf 114912455614661) (lf 13134568224772871192612)) (node (node (lf 14429642899) (lf 3441003) (lf 14429642899) (lf 14429642899)) (lf 103916265447573) (lf 1712209) (lf 15906726093)) (node (node (lf 6375596059) (lf 15033475168) (lf 6375596059) (lf 6375596059)) (lf 104466155389082) (lf 136903762043093) (lf 140754200232120)) (node (node (lf 56628540137507) (lf 15301640209) (lf 56628540137507) (lf 56628540137507)) (lf 1441185969646010400) (lf 12913153249393488019486) (lf 3260685)))) (node (node (node (node (lf 9518817198302440767492) (lf 3244315) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 26940786663461) (lf 125355600674856) (lf 26940786663461) (lf 26940786663461)) (lf 55531042021443) (lf 9371954918370892693662)) (node (node (lf 1695903) (lf 3244363) (lf 1695903) (lf 1695903)) (node (lf 7449468967) (lf 126458199326806) (lf 7449468967) (lf 7449468967)) (lf 129207314768067) (lf 15503769766)) (node (node (lf 972878685320413320) (lf 3424633) (lf 972878685320413320) (lf 972878685320413320)) (lf 105015642742935) (lf 1794243) (lf 69826438324271)) (node (node (lf 15100813471) (lf 12214255623) (lf 15100813471) (lf 15100813471)) (lf 103916399665309) (lf 122610379350171) (lf 210015244632126))) (node (node (node (lf 1122437) (lf 3424553) (lf 1122437) (lf 1122437)) (node (lf 58827831877675) (lf 136351522422836) (lf 58827831877675) (lf 58827831877675)) (lf 1630279) (lf 123709890961617)) (node (node (lf 1812127763) (lf 3490135) (lf 1812127763) (lf 1812127763)) (node (lf 11215841098488869093392) (lf 138553498501216) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 15906480331) (lf 61030211084387)) (node (node (lf 2214830107) (lf 3408255) (lf 2214830107) (lf 2214830107)) (lf 8120639529) (lf 121510330671253) (lf 140203773485263)) (node (node (lf 93469629776035) (lf 15435874311) (lf 93469629776035) (lf 93469629776035)) (lf 4228309039) (lf 123709890978005) (lf 17249067257))) (node (node (node (lf 237585) (lf 3506485) (lf 237585) (lf 237585)) (node (lf 1053944579064430763) (lf 116560715481146) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 127008023044291) (lf 7181459523)) (node (node (lf 12147990677) (lf 3424613) (lf 12147990677) (lf 12147990677)) (node (lf 33538930286643) (lf 139654889193596) (lf 33538930286643) (lf 33538930286643)) (lf 7449862223) (lf 1941613)) (node (node (lf 14832378013) (lf 12214255621) (lf 14832378013) (lf 14832378013)) (lf 11584834534455804051482) (lf 1777753) (lf 140753461969072)) (node (node (lf 125905692598437) (lf 12482723857) (lf 125905692598437) (lf 125905692598437)) (lf 140200551833759) (lf 9298167940976811344028) (lf 3326211))) (node (node (node (lf 253969) (lf 3440961) (lf 253969) (lf 253969)) (node (lf 11879686309) (lf 128656283091016) (lf 11879686309) (lf 11879686309)) (lf 972891882211819716) (lf 15369535652)) (node (node (lf 100615985488019) (lf 3195245) (lf 100615985488019) (lf 100615985488019)) (lf 101167217803412) (lf 114912858317001) (lf 130307900350637)) (node (node (lf 10805829787) (lf 15436128358) (lf 10805829787) (lf 10805829787)) (lf 4094124061) (lf 136903762043081) (lf 208915598770236)) (node (node (lf 88859811120685952352403462) (lf 15704342545) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1597507) (lf 140202833862875) (lf 3211535)))) (node (node (node (node (lf 1204359) (lf 3178785) (lf 1204359) (lf 1204359)) (node (lf 3288670245) (lf 138549740404776) (lf 3288670245) (lf 3288670245)) (lf 97926090784102505085681668) (lf 53332690051105)) (node (node (lf 139273) (lf 3244369) (lf 139273) (lf 139273)) (node (lf 12819243183) (lf 139652339056726) (lf 12819243183) (lf 12819243183)) (lf 5167996997) (lf 6913040457)) (node (node (lf 1270046982769172498) (lf 3539321) (lf 1270046982769172498) (lf 1270046982769172498)) (lf 855785096552431766) (lf 51133264076869) (lf 16040943847)) (node (node (lf 2617548835) (lf 13422362631) (lf 2617548835) (lf 2617548835)) (lf 139100905971885) (lf 14698504347) (lf 1720444884026638398))) (node (node (node (lf 1105927) (lf 3244331) (lf 1105927) (lf 1105927)) (node (lf 10994736874783114616866) (lf 109963377180726) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 47834057990211) (lf 9445746397716005191888)) (node (node (lf 10403094675) (lf 3211615) (lf 10403094675) (lf 10403094675)) (node (lf 797232803100295312) (lf 136354743648356) (lf 797232803100295312) (lf 797232803100295312)) (lf 14832738501) (lf 13355938164705535475786)) (node (node (lf 4093911069) (lf 3539327) (lf 4093911069) (lf 4093911069)) (lf 12416639145) (lf 52232641372183) (lf 9372022478413690945710)) (node (node (lf 29140078370853) (lf 16643981319) (lf 29140078370853) (lf 29140078370853)) (lf 8523341855) (lf 139103053766869) (lf 141304224751841))) (node (node (node (lf 630829) (lf 3424567) (lf 630829) (lf 630829)) (node (lf 4094009387) (lf 125356808634426) (lf 4094009387) (lf 4094009387)) (lf 8486466154191170060422) (lf 7315693667)) (node (node (lf 7822230220957683957892) (lf 3408231) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 29140480991253) (lf 16040730831) (lf 68726792478797)) (node (node (lf 8117414157133615939732) (lf 13422862408) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105016045559979) (lf 53332287348809) (lf 2039929)) (node (node (lf 8412490009117514285188) (lf 14227767313) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1144019321196232862) (lf 1826911) (lf 3482023))) (node (node (node (lf 647175) (lf 3547567) (lf 647175) (lf 647175)) (node (lf 15906218149) (lf 117661971955796) (lf 15906218149) (lf 15906218149)) (lf 972891882211803272) (lf 7449927779)) (node (node (lf 14563860629) (lf 3309935) (lf 14563860629) (lf 14563860629)) (lf 31339772796951) (lf 123709085556937) (lf 15906676941)) (node (node (lf 10671579287) (lf 16644087928) (lf 10671579287) (lf 10671579287)) (lf 68723570860085) (lf 136904298930389) (lf 141304224653533)) (node (node (lf 100617059377319) (lf 16912449553) (lf 100617059377319) (lf 100617059377319)) (lf 5033746499) (lf 123710025162911) (lf 3326223)))) (node (node (node (node (lf 1597587) (lf 3178789) (lf 1597587) (lf 1597587)) (node (lf 828759099802173604) (lf 109963242962996) (lf 828759099802173604) (lf 828759099802173604)) (lf 125907571876035) (lf 53332555735073)) (node (node (lf 1187977) (lf 3424597) (lf 1187977) (lf 1187977)) (node (lf 16040452267) (lf 15705260138) (lf 16040452267) (lf 16040452267)) (lf 6241787981) (lf 6912811049)) (node (node (lf 120409073885339) (lf 3391869) (lf 120409073885339) (lf 120409073885339)) (lf 31339772813353) (lf 1531274456747122756) (lf 17114718439)) (node (node (lf 3422871587) (lf 14362001415) (lf 3422871587) (lf 3422871587)) (lf 1135011022429913244) (lf 68725987057749) (lf 140754603065566))) (node (node (node (lf 581639) (lf 3211569) (lf 581639) (lf 581639)) (node (lf 129204227498147) (lf 123157516910646) (lf 129204227498147) (lf 129204227498147)) (lf 98531217821735768226848774) (lf 9445746396616225063072)) (node (node (lf 1220629) (lf 3375457) (lf 1220629) (lf 1220629)) (node (lf 3557187603) (lf 136354877866086) (lf 3557187603) (lf 3557187603)) (lf 1695823) (lf 13355929156955920744490)) (node (node (lf 6241624093) (lf 1106053) (lf 6241624093) (lf 6241624093)) (lf 136901614280873) (lf 12617996333166656798742) (lf 17248936113)) (node (node (lf 88253503491431971867082756) (lf 17046683655) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 69823216672815) (lf 139103322218709) (lf 3162371))) (node (node (node (lf 1679505) (lf 3359035) (lf 1679505) (lf 1679505)) (node (lf 7315267629) (lf 138550948364346) (lf 7315267629) (lf 7315267629)) (lf 48933166964805) (lf 7315693637)) (node (node (lf 10256632915856606773254) (lf 3211625) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 11363446580124630417428) (lf 14966972615) (lf 13429720636300764741676)) (node (node (lf 4228128799) (lf 14362386518) (lf 4228128799) (lf 4228128799)) (lf 104466222637226) (lf 66526963769429) (lf 17181909176)) (node (node (lf 30239321546787) (lf 1785873) (lf 30239321546787) (lf 30239321546787)) (lf 4228325409) (lf 69825498701903) (lf 3178761))) (node (node (node (lf 9961593105864873607174) (lf 3227973) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3288719403) (lf 126458065109076) (lf 3288719403) (lf 3288719403)) (lf 1486246156383649867) (lf 61029808365639)) (node (node (lf 14564139157) (lf 3391859) (lf 14564139157) (lf 14564139157)) (lf 34638307581975) (lf 8265082710607389065360) (lf 139104127590605)) (node (node (lf 14966579351) (lf 17046741118) (lf 14966579351) (lf 14966579351)) (lf 4094074909) (lf 16711885013) (lf 140754468831452)) (node (node (lf 127005338427555) (lf 98967321215016) (lf 127005338427555) (lf 127005338427555)) (lf 13624713411) (lf 140202699612375) (lf 3227925))))) (node (node (node (node (node (lf 155655) (lf 3277079) (lf 155655) (lf 155655)) (node (lf 8486322024707362447494) (lf 117659019165736) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 1613893) (lf 140202699579551)) (node (node (lf 1433735) (lf 3424585) (lf 1433735) (lf 1433735)) (node (lf 4228243499) (lf 14631485526) (lf 4228243499) (lf 4228243499)) (lf 129207314784459) (lf 15973802182)) (node (node (lf 972878685320429716) (lf 3252619) (lf 972878685320429716) (lf 972878685320429716)) (lf 105015777091751) (lf 1794263) (lf 61030076833871)) (node (node (lf 6509830173) (lf 11275395112) (lf 6509830173) (lf 6509830173)) (lf 68723570810909) (lf 9150593986187843240136) (lf 2089087))) (node (node (node (lf 172037) (lf 3309863) (lf 172037) (lf 172037)) (node (lf 1400875) (lf 125356405981236) (lf 1400875) (lf 1400875)) (lf 125908377247941) (lf 12986944727638820388896)) (node (node (lf 1543675923) (lf 3408215) (lf 1543675923) (lf 1543675923)) (node (lf 1450033) (lf 126458870415456) (lf 1450033) (lf 1450033)) (lf 14027432139) (lf 1621361843396739112)) (node (node (lf 837756402579759250) (lf 3539325) (lf 837756402579759250) (lf 837756402579759250)) (lf 3825639465) (lf 14832804037) (lf 140203773485287)) (node (node (lf 11208532131) (lf 15033491552) (lf 11208532131) (lf 11208532131)) (lf 4228341807) (lf 68725718556701) (lf 141304359002361))) (node (node (node (lf 9740205138888510980100) (lf 3375413) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 129205167022243) (lf 138550679928886) (lf 129205167022243) (lf 129205167022243)) (lf 127007486189767) (lf 7181492323)) (node (node (lf 10537312403) (lf 3309923) (lf 10537312403) (lf 10537312403)) (node (lf 3959840787) (lf 139653681234026) (lf 3959840787) (lf 3959840787)) (lf 6375989323) (lf 1071986469458493610)) (node (node (lf 14832345243) (lf 11275378728) (lf 14832345243) (lf 14832345243)) (lf 33539064487979) (lf 14430036119) (lf 140753462198448)) (node (node (lf 125905692565667) (lf 12080783412) (lf 125905692565667) (lf 125905692565667)) (lf 140200551866543) (lf 139103053717661) (lf 3260675))) (node (node (node (lf 1679517) (lf 3350935) (lf 1679517) (lf 1679517)) (node (lf 11611234469) (lf 123158724870216) (lf 11611234469) (lf 11611234469)) (lf 119311039013063) (lf 130307497435301)) (node (node (lf 12282224791) (lf 3457387) (lf 12282224791) (lf 12282224791)) (lf 101716973625493) (lf 53331750412361) (lf 15906726061)) (node (node (lf 4228112407) (lf 15301640197) (lf 4228112407) (lf 4228112407)) (lf 1548349) (lf 123709622509769) (lf 2072701)) (node (node (lf 56628540203047) (lf 15302008932) (lf 56628540203047) (lf 56628540203047)) (lf 1441185969645944864) (lf 12913288357932668928030) (lf 3293453)))) (node (node (node (node (lf 1204357) (lf 3277083) (lf 1204357) (lf 1204357)) (node (lf 2751782949) (lf 126455112319016) (lf 2751782949) (lf 2751782949)) (lf 46734412161093) (lf 9371950412022486253726)) (node (node (lf 1695919) (lf 3342667) (lf 1695919) (lf 1695919)) (node (lf 7449600047) (lf 128657222615126) (lf 7449600047) (lf 7449600047)) (lf 981897982156300482) (lf 130857387475110)) (node (node (lf 1269787) (lf 3449251) (lf 1269787) (lf 1269787)) (lf 104465954168998) (lf 1794195) (lf 69826438291535)) (node (node (lf 15100813469) (lf 12214919222) (lf 15100813469) (lf 15100813469)) (lf 139100906021045) (lf 14832853195) (lf 210015244501054))) (node (node (node (lf 1220741) (lf 3457321) (lf 1220741) (lf 1220741)) (node (lf 58827831894059) (lf 138550545711156) (lf 58827831894059) (lf 58827831894059)) (lf 47833655337027) (lf 141302345474265)) (node (node (lf 3422740499) (lf 3195229) (lf 3422740499) (lf 3422740499)) (node (lf 11879702701) (lf 139653010145376) (lf 11879702701) (lf 11879702701)) (lf 14027432133) (lf 61030211084331)) (node (node (lf 1946378261) (lf 3441023) (lf 1946378261) (lf 1946378261)) (lf 101717107974313) (lf 990910679573102740) (lf 140203773485231)) (node (node (lf 1351717) (lf 15436144742) (lf 1351717) (lf 1351717)) (lf 4228309023) (lf 123709890977997) (lf 141304358969569))) (node (node (node (lf 368657) (lf 3522869) (lf 368657) (lf 368657)) (node (lf 1417261) (lf 117660227125306) (lf 1417261) (lf 1417261)) (lf 127008023109831) (lf 7181459491)) (node (node (lf 14295474325) (lf 3457381) (lf 14295474325) (lf 14295474325)) (lf 31339638579237) (lf 14027448523) (lf 68726792478821)) (node (node (lf 12684861589) (lf 12214902838) (lf 12684861589) (lf 12684861589)) (lf 11584834534455803985946) (lf 53332287348821) (lf 140753327751344)) (node (node (lf 125906229469349) (lf 12483436602) (lf 125906229469349) (lf 125906229469349)) (lf 860289795624386718) (lf 9298167940976811278492) (lf 3350935))) (node (node (node (lf 385041) (lf 3473729) (lf 385041) (lf 385041)) (node (lf 12685025453) (lf 136352864600136) (lf 12685025453) (lf 12685025453)) (lf 936859236700815496) (lf 129757741613220)) (node (node (lf 118209782145171) (lf 3309933) (lf 118209782145171) (lf 118209782145171)) (lf 103366241058964) (lf 123709085573321) (lf 139104127639757)) (node (node (lf 10805829783) (lf 15704342533) (lf 10805829783) (lf 10805829783)) (lf 8389107771) (lf 14564384969) (lf 208915598639164)) (node (node (lf 96218610196643) (lf 15704662122) (lf 96218610196643) (lf 96218610196643)) (lf 4765294659) (lf 123710025195679) (lf 3244303)))) (node (node (node (node (lf 1335431) (lf 3211553) (lf 1335431) (lf 1335431)) (node (lf 89462576903014139050622984) (lf 139649252048936) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 97926681079912863791333380) (lf 53332690018337)) (node (node (lf 270353) (lf 3342673) (lf 270353) (lf 270353)) (node (lf 16040468655) (lf 15034171488) (lf 16040468655) (lf 16040468655)) (lf 6241755211) (lf 6913040425)) (node (node (lf 102815008792731) (lf 3187075) (lf 102815008792731) (lf 102815008792731)) (lf 104465886920854) (lf 51133264076821) (lf 17114718443)) (node (node (lf 2885984291) (lf 13422878792) (lf 2885984291) (lf 2885984291)) (lf 139100905971869) (lf 999920078253801626) (lf 141304358887647))) (node (node (node (lf 73735) (lf 3260715) (lf 73735) (lf 73735)) (node (lf 10994736881380318609451) (lf 116560447045686) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 56630687883331) (lf 8302034753247350751392)) (node (node (lf 1220755) (lf 3277151) (lf 1220755) (lf 1220755)) (node (lf 3691421747) (lf 138553766936676) (lf 3691421747) (lf 3691421747)) (lf 15906480325) (lf 13355938164705535475754)) (node (node (lf 6241394717) (lf 57349) (lf 6241394717) (lf 6241394717)) (lf 136901614297257) (lf 1540282755513507910) (lf 17248936173)) (node (node (lf 55528357437477) (lf 16644104312) (lf 55528357437477) (lf 55528357437477)) (lf 69823216705591) (lf 139103053766861) (lf 17249050849))) (node (node (node (lf 9887797121271134814212) (lf 3473719) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 7315234859) (lf 126456320278586) (lf 7315234859) (lf 7315234859)) (lf 8486466157489704943750) (lf 6778806309)) (node (node (lf 1237015) (lf 3424615) (lf 1237015) (lf 1237015)) (lf 33538661720085) (lf 13893198023) (lf 68726792478765)) (node (node (lf 1302559) (lf 14227767301) (lf 1302559) (lf 1302559)) (lf 105016045559963) (lf 66526963769431) (lf 206716306915384)) (node (node (lf 8412526040113556504708) (lf 14228267092) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1144019320927797406) (lf 53332690001999) (lf 3514795))) (node (node (node (lf 385055) (lf 3391811) (lf 385055) (lf 385055)) (node (lf 15906349229) (lf 14631469140) (lf 15906349229) (lf 15906349229)) (lf 1663051) (lf 6913024071)) (node (node (lf 10805764233) (lf 3342703) (lf 10805764233) (lf 10805764233)) (lf 34638441930775) (lf 14027432137) (lf 15906676909)) (node (node (lf 12819095707) (lf 16912449541) (lf 12819095707) (lf 12819095707)) (lf 68723570860077) (lf 15101272277) (lf 141304224653501)) (node (node (lf 127005338443943) (lf 16912621692) (lf 127005338443943) (lf 127005338443943)) (lf 6644359235) (lf 140202833862863) (lf 3522835)))) (node (node (node (node (lf 1597603) (lf 3227941) (lf 1597603) (lf 1597603)) (node (lf 792726454291169416) (lf 116560312827956) (lf 792726454291169416) (lf 792726454291169416)) (lf 125907840311491) (lf 12986944728738600517712)) (node (node (lf 1319057) (lf 3473749) (lf 1319057) (lf 1319057)) (node (lf 12819226791) (lf 16644784248) (lf 12819226791) (lf 12819226791)) (lf 7315529805) (lf 8121000009)) (node (node (lf 102815008776339) (lf 3416479) (lf 102815008776339) (lf 102815008776339)) (lf 66524279136309) (lf 1531274456747122708) (lf 16040911055)) (node (node (lf 6644097059) (lf 14362402902) (lf 6644097059) (lf 6644097059)) (lf 1135011022429847708) (lf 53332555767837) (lf 140754603065534))) (node (node (node (lf 1122439) (lf 3260721) (lf 1122439) (lf 1122439)) (node (lf 129205167038635) (lf 125356540198966) (lf 129205167038635) (lf 129205167038635)) (lf 113812943986883) (lf 6913040483)) (node (node (lf 46732801122323) (lf 3408225) (lf 46732801122323) (lf 46732801122323)) (node (lf 3959873587) (lf 138553901154406) (lf 3959873587) (lf 3959873587)) (lf 5436465223) (lf 13355938164155175485482)) (node (node (lf 85837127663781805736280084) (lf 1187845) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 16711622837) (lf 1540282755446259734) (lf 17248919761)) (node (node (lf 88255274378863047984037892) (lf 17046757502) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 69823216672799) (lf 123709890928797) (lf 3187075))) (node (node (node (lf 1286277) (lf 3391803) (lf 1286277) (lf 1286277)) (node (lf 4094009381) (lf 139650460008506) (lf 4094009381) (lf 4094009381)) (lf 48933703852103) (lf 7315693605)) (node (node (lf 10256777031044682629126) (lf 3342697) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 11363464594523139899412) (lf 16040714439) (lf 13429788191944442740780)) (node (node (lf 6375612447) (lf 1785861) (lf 6375612447) (lf 6375612447)) (lf 104466222637210) (lf 66526426865737) (lf 140754200232120)) (node (node (lf 56627600613411) (lf 1786001) (lf 56627600613411) (lf 56627600613411)) (lf 4094107681) (lf 69825498701855) (lf 3178765))) (node (node (node (lf 1302673) (lf 3342661) (lf 1302673) (lf 1302673)) (node (lf 3288719399) (lf 128657088397396) (lf 3288719399) (lf 3288719399)) (lf 120410416455883) (lf 61029808365607)) (node (node (lf 12416458889) (lf 3424627) (lf 12416458889) (lf 12416458889)) (lf 11437260579666835947558) (lf 1761493) (lf 139104127590573)) (node (node (lf 14966841503) (lf 1187847) (lf 14966841503) (lf 14966841503)) (lf 8389107765) (lf 136904298930377) (lf 140754468831420)) (node (node (lf 127005875298467) (lf 100066832859176) (lf 127005875298467) (lf 127005875298467)) (lf 1614019) (lf 122610245099679) (lf 3277077))))) (node (node (node (node (node (lf 286739) (lf 3162395) (lf 286739) (lf 286739)) (node (lf 8486322024707295297670) (lf 14631108648) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 46734143692867) (lf 8265145767599913156766)) (node (node (lf 1695879) (lf 3162443) (lf 1695879) (lf 1695879)) (node (lf 7449468971) (lf 123159664394326) (lf 7449468971) (lf 7449468971)) (lf 129206509461699) (lf 15973802150)) (node (node (lf 972878684649324680) (lf 3375481) (lf 972878684649324680) (lf 972878684649324680)) (lf 105015777091735) (lf 1761475) (lf 61030076833839)) (node (node (lf 10625756950164884652048) (lf 12080021511) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 95509714816837451367415836) (lf 14967087323) (lf 69826438225983))) (node (node (node (lf 303109) (lf 3375401) (lf 303109) (lf 303109)) (node (lf 32438747504683) (lf 126455917625396) (lf 32438747504683) (lf 32438747504683)) (lf 7822338331541218279556) (lf 141302345490649)) (node (node (lf 1812111379) (lf 3424599) (lf 1812111379) (lf 1812111379)) (node (lf 3288719401) (lf 128657893703776) (lf 3288719401) (lf 3288719401)) (lf 13758980293) (lf 1621361843262521384)) (node (node (lf 981871590655615122) (lf 3359103) (lf 981871590655615122) (lf 981871590655615122)) (lf 8120639541) (lf 14832803989) (lf 131407411994831)) (node (node (lf 11476967587) (lf 15301640199) (lf 11476967587) (lf 11476967587)) (lf 4228341791) (lf 12839366271999003951132) (lf 17249067261))) (node (node (node (lf 13490266249) (lf 3391797) (lf 13490266249) (lf 13490266249)) (node (lf 837765199746654370) (lf 139650191573046) (lf 837765199746654370) (lf 837765199746654370)) (lf 127008023060679) (lf 6913024067)) (node (node (lf 12147925139) (lf 3375461) (lf 12147925139) (lf 12147925139)) (node (lf 92484965266054652776169490) (lf 138555109113976) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 6375989319) (lf 129758144315562)) (node (node (lf 10805813397) (lf 12080021509) (lf 10805813397) (lf 10805813397)) (lf 94902964506261946789871642) (lf 122609976533143) (lf 130857723101360)) (node (node (lf 125906229436579) (lf 12214255633) (lf 125906229436579) (lf 125906229436579)) (lf 140200551866527) (lf 9298167940976811344076) (lf 3285391))) (node (node (node (lf 1679533) (lf 3375425) (lf 1679533) (lf 1679533)) (node (lf 12684992683) (lf 125357748158536) (lf 12684992683) (lf 12684992683)) (lf 114912455614601) (lf 15839568068)) (node (node (lf 14429708439) (lf 3539307) (lf 14429708439) (lf 14429708439)) (lf 103366442524836) (lf 53331750395977) (lf 139104127639781)) (node (node (lf 6375596055) (lf 15301910628) (lf 6375596055) (lf 6375596055)) (lf 4094124085) (lf 136904298930391) (lf 68726792364093)) (node (node (lf 88858040197222780681601030) (lf 15435874321) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1441185969377509408) (lf 123710025195735) (lf 3326221)))) (node (node (node (node (lf 1335429) (lf 3391773) (lf 1335429) (lf 1335429)) (node (lf 3288670247) (lf 128654135607336) (lf 3288670247) (lf 3288670247)) (lf 55531042054213) (lf 1843297)) (node (node (lf 927837191354318982) (lf 3178833) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879702699) (lf 136353804124246) (lf 11879702699) (lf 11879702699)) (lf 1053955576194228418) (lf 130857387475110)) (node (node (lf 1270031589472165906) (lf 3473785) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 104465954168982) (lf 981902380739608722) (lf 69826438291503)) (node (node (lf 1008894837821505680) (lf 12482723847) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 139100906021037) (lf 14832853147) (lf 1720444884026638398))) (node (node (node (lf 1351813) (lf 3162411) (lf 1351813) (lf 1351813)) (node (lf 58827831861283) (lf 139650057355316) (lf 58827831861283) (lf 58827831861283)) (lf 47834058006599) (lf 141302345474209)) (node (node (lf 10109040946669330530323) (lf 3277149) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 11879702697) (lf 126459138850916) (lf 11879702697) (lf 11879702697)) (lf 14832771277) (lf 59930565173291)) (node (node (lf 6241361947) (lf 3473791) (lf 6241361947) (lf 6241361947)) (lf 12416639157) (lf 1761367) (lf 140203773452495)) (node (node (lf 29139809902627) (lf 15704342535) (lf 29139809902627) (lf 29139809902627)) (lf 8523341879) (lf 139103322218715) (lf 17249067233))) (node (node (node (lf 630801) (lf 3359031) (lf 630801) (lf 630801)) (node (lf 3288703019) (lf 14631256122) (lf 3288703019) (lf 3288703019)) (lf 7896134315035445444742) (lf 106993846205060452603936802)) (node (node (lf 14295670933) (lf 3506533) (lf 14295670933) (lf 14295670933)) (lf 31339638579221) (lf 14027448519) (lf 59930565189709)) (node (node (lf 14832345237) (lf 12482723845) (lf 14832345237) (lf 14832345237)) (lf 11584825526706189451290) (lf 48934106603593) (lf 811059)) (node (node (lf 125906229502117) (lf 13422362641) (lf 125906229502117) (lf 125906229502117)) (lf 1144019321196298414) (lf 9298154428528259072156) (lf 3416479))) (node (node (node (lf 647185) (lf 3506497) (lf 647185) (lf 647185)) (node (lf 15906250925) (lf 138551887888456) (lf 15906250925) (lf 15906250925)) (lf 972888033719779464) (lf 129757741613220)) (node (node (lf 118209782210711) (lf 3342701) (lf 118209782210711) (lf 118209782210711)) (lf 846777897163456660) (lf 14027448521) (lf 139104127639725)) (node (node (lf 12819112095) (lf 15704563818) (lf 12819112095) (lf 12819112095)) (lf 33539064504365) (lf 16711885015) (lf 1711436585126035516)) (node (node (lf 100616656707747) (lf 16643981329) (lf 100616656707747) (lf 100616656707747)) (lf 5033730115) (lf 123710025162959) (lf 3260687)))) (node (node (node (node (lf 1597575) (lf 3277089) (lf 1597575) (lf 1597575)) (node (lf 97318121824421) (lf 100067638165556) (lf 97318121824421) (lf 97318121824421)) (lf 112713432342723) (lf 53332689952801)) (node (node (lf 401425) (lf 3375445) (lf 401425) (lf 401425)) (node (lf 11745452199) (lf 15302606948) (lf 11745452199) (lf 11745452199)) (lf 7315497035) (lf 8121016393)) (node (node (lf 120407194837147) (lf 3219847) (lf 120407194837147) (lf 120407194837147)) (lf 1515577) (lf 48933972254741) (lf 16040943823)) (node (node (lf 6644080675) (lf 14227767303) (lf 6644080675) (lf 6644080675)) (lf 851282596235411612) (lf 1810525) (lf 141304358756543))) (node (node (node (lf 188423) (lf 3309867) (lf 188423) (lf 188423)) (node (lf 102816082665643) (lf 117659958689846) (lf 102816082665643) (lf 102816082665643)) (lf 56630687948871) (lf 9445746397716005126304)) (node (node (lf 10403111059) (lf 3318163) (lf 10403111059) (lf 10403111059)) (node (lf 3959857203) (lf 139653278580836) (lf 3959857203) (lf 3959857203)) (lf 15906611405) (lf 109411845445267746617638954)) (node (node (lf 4093878293) (lf 1105925) (lf 4093878293) (lf 4093878293)) (lf 16711622839) (lf 1540282755513507862) (lf 16040960209)) (node (node (lf 55528894308389) (lf 16912449543) (lf 55528894308389) (lf 55528894308389)) (lf 69823216705583) (lf 139103053766813) (lf 17249018081))) (node (node (node (lf 1286289) (lf 3506487) (lf 1286289) (lf 1286289)) (node (lf 3288703013) (lf 128655343566906) (lf 3288703013) (lf 3288703013)) (lf 1646665) (lf 59930162520133)) (node (node (lf 47832446984211) (lf 3457383) (lf 47832446984211) (lf 47832446984211)) (lf 11363464596172608782372) (lf 14966972619) (lf 68726792429645)) (node (node (lf 2214846491) (lf 14228168788) (lf 2214846491) (lf 2214846491)) (lf 103916399583387) (lf 66526426882121) (lf 141303956054201)) (node (node (lf 8412526040113757855876) (lf 14362001425) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 4228358201) (lf 69825498701911) (lf 3547567))) (node (node (node (lf 647199) (lf 3178821) (lf 647199) (lf 647199)) (node (lf 8707709976289488486564) (lf 123159530176596) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 58829174300739) (lf 7449927751)) (node (node (lf 12416376969) (lf 3482023) (lf 12416376969) (lf 12416376969)) (lf 34638307680279) (lf 15101206733) (lf 16980484301)) (node (node (lf 14966579355) (lf 16912523388) (lf 14966579355) (lf 14966579355)) (lf 68723570860061) (lf 136903762026697) (lf 141304224522429)) (node (node (lf 127005875314855) (lf 17046683665) (lf 127005875314855) (lf 127005875314855)) (lf 11880144576919061954627) (lf 140202833862815) (lf 3178773)))) (node (node (node (node (lf 873787397950718084) (lf 3162407) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 828755251310133384) (lf 117659824472116) (lf 828755251310133384) (lf 828755251310133384)) (lf 117111747322053) (lf 12986944728738600517664)) (node (node (lf 1450129) (lf 3490133) (lf 1450129) (lf 1450129)) (node (lf 16040452263) (lf 16913219708) (lf 16040452263) (lf 16040452263)) (lf 6241755205) (lf 8120999977)) (node (node (lf 120407194820755) (lf 3441021) (lf 120407194820755) (lf 120407194820755)) (lf 3825655849) (lf 1531272257522401300) (lf 16040911023)) (node (node (lf 3422904355) (lf 1785863) (lf 3422904355) (lf 3422904355)) (lf 1135011022027194524) (lf 68725987057741) (lf 140754602934462))) (node (node (node (lf 1237127) (lf 3309873) (lf 1237127) (lf 1237127)) (node (lf 102816082649251) (lf 126456051843126) (lf 102816082649251) (lf 102816082649251)) (lf 118210990497987) (lf 7181475939)) (node (node (lf 46732801187861) (lf 3440993) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691405347) (lf 139653412798566) (lf 3691405347) (lf 3691405347)) (lf 6376005711) (lf 131407546245291)) (node (node (lf 10805813403) (lf 1089553) (lf 10805813403) (lf 10805813403)) (lf 16711622825) (lf 14564384967) (lf 17248919729)) (node (node (lf 99517145063587) (lf 11274616849) (lf 99517145063587) (lf 99517145063587)) (lf 105015911309487) (lf 139103322218701) (lf 3195139))) (node (node (node (lf 1417349) (lf 3440955) (lf 1417349) (lf 1417349)) (node (lf 7315234853) (lf 116561655005256) (lf 7315234853) (lf 7315234853)) (lf 5436416069) (lf 6778560549)) (node (node (lf 10671546515) (lf 3359083) (lf 10671546515) (lf 10671546515)) (lf 11363464596172608667668) (lf 16040845519) (lf 15906726117)) (node (node (lf 2080595991) (lf 1785989) (lf 2080595991) (lf 2080595991)) (lf 855787295844155546) (lf 66526963769417) (lf 16711876792)) (node (node (lf 30239724216359) (lf 15033171985) (lf 30239724216359) (lf 30239724216359)) (lf 4094042145) (lf 69825364418639) (lf 3195149))) (node (node (node (lf 1433745) (lf 3162439) (lf 1433745) (lf 1433745)) (node (lf 4228259887) (lf 136353669906516) (lf 4228259887) (lf 4228259887)) (lf 129206509478091) (lf 61029808136231)) (node (node (lf 14564139169) (lf 3473779) (lf 14564139169) (lf 14564139169)) (lf 11437260579666835947542) (lf 1794261) (lf 9298226494919463764140)) (node (node (lf 8191210140627843104918) (lf 1105937) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 8389107757) (lf 15101272265) (lf 140754468700348)) (node (node (lf 127005875364007) (lf 102265856147496) (lf 127005875364007) (lf 127005875364007)) (lf 13624729795) (lf 140202699612367) (lf 3162391))))) (node (node (node (node (node (lf 548883) (lf 3195163) (lf 548883) (lf 548883)) (node (lf 1384489) (lf 123156577386536) (lf 1384489) (lf 1384489)) (lf 46734412128323) (lf 9371954918371161129118)) (node (node (lf 1433759) (lf 3195211) (lf 1433759) (lf 1433759)) (node (lf 4228243495) (lf 125358687682646) (lf 4228243495) (lf 4228243495)) (lf 129207314800843) (lf 130857387475110)) (node (node (lf 972878685320429704) (lf 3408249) (lf 972878685320429704) (lf 972878685320429704)) (lf 101717107859607) (lf 1761427) (lf 69826438324303)) (node (node (lf 10805829789) (lf 12080701492) (lf 10805829789) (lf 10805829789)) (lf 103916399665325) (lf 122610379350219) (lf 210015244632158))) (node (node (node (lf 565253) (lf 3408169) (lf 565253) (lf 565253)) (node (lf 58827026571307) (lf 128654940913716) (lf 58827026571307) (lf 58827026571307)) (lf 8412670172895966150788) (lf 141302345490641)) (node (node (lf 3422724115) (lf 3473751) (lf 3422724115) (lf 3422724115)) (node (lf 3288703017) (lf 136354475212896) (lf 3288703017) (lf 3288703017)) (lf 14832738507) (lf 1925227)) (node (node (lf 1286173) (lf 3383707) (lf 1286173) (lf 1286173)) (lf 66524279119913) (lf 14295802005) (lf 131407411994799)) (node (node (lf 11476983971) (lf 15301927012) (lf 11476983971) (lf 11476983971)) (lf 8523341883) (lf 12839492374438441746460) (lf 141304359002337))) (node (node (node (lf 7379454313395251101828) (lf 3424565) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1053937981860438178) (lf 109963645616186) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 127007486173379) (lf 6913024035)) (node (node (lf 14295408787) (lf 3391845) (lf 14295408787) (lf 14295408787)) (node (lf 1482805) (lf 139654620758136) (lf 1482805) (lf 1482805)) (lf 7449731143) (lf 130857655943338)) (node (node (lf 12684894365) (lf 12080685108) (lf 12684894365) (lf 12684894365)) (lf 11584834534455804051498) (lf 999917878962077846) (lf 1153052362329948336)) (node (node (lf 99517413531813) (lf 12215001142) (lf 99517413531813) (lf 99517413531813)) (lf 140200551833775) (lf 8265136760400524181660) (lf 3293443))) (node (node (node (lf 918828892453732484) (lf 3408193) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 15906218155) (lf 126457259802696) (lf 15906218155) (lf 15906218155)) (lf 119311039013061) (lf 15839568036)) (node (node (lf 14429905047) (lf 3178861) (lf 14429905047) (lf 14429905047)) (lf 103366442524820) (lf 12396576851988690042896) (lf 130307900350669)) (node (node (lf 6375858207) (lf 15435874309) (lf 6375858207) (lf 6375858207)) (lf 4094124077) (lf 15101272279) (lf 208915598770268)) (node (node (lf 88859811084653856798556166) (lf 15436226662) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1441184869865881632) (lf 123710025195727) (lf 3162383)))) (node (node (node (node (lf 1597573) (lf 3440925) (lf 1597573) (lf 1597573)) (node (lf 3825541159) (lf 136350717116456) (lf 3825541159) (lf 3825541159)) (lf 55531042086981) (lf 53332690051161)) (node (node (lf 1187857) (lf 3211601) (lf 1187857) (lf 1187857)) (node (lf 11879702695) (lf 138552827412566) (lf 11879702695) (lf 11879702695)) (lf 1679437) (lf 8121016421)) (node (node (lf 1270046982769180699) (lf 3506553) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 101167352037526) (lf 1744981) (lf 13503516619794991923246)) (node (node (lf 1335331) (lf 12483354682) (lf 1335331) (lf 1335331)) (lf 139100906021021) (lf 14967070875) (lf 1720444884026638398))) (node (node (node (lf 1613957) (lf 3195179) (lf 1613957) (lf 1613957)) (node (lf 10994520702001000833058) (lf 102266795671606) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 56630687899719) (lf 141302345441441)) (node (node (lf 10134659219) (lf 3162463) (lf 10134659219) (lf 10134659219)) (node (lf 11879686313) (lf 128658162139236) (lf 11879686313) (lf 11879686313)) (lf 15906513101) (lf 61030076801067)) (node (node (lf 2214830101) (lf 3506559) (lf 2214830101) (lf 2214830101)) (lf 136901614297269) (lf 52232775720983) (lf 140203773452463)) (node (node (lf 55528894275619) (lf 15704580202) (lf 55528894275619) (lf 55528894275619)) (lf 8523341871) (lf 123709890977949) (lf 17249050873))) (node (node (node (lf 368669) (lf 3408183) (lf 368669) (lf 368669)) (node (lf 3020251173) (lf 123157785346106) (lf 3020251173) (lf 3020251173)) (lf 8486430125394151096454) (lf 1876069)) (node (node (lf 117110136348821) (lf 3539301) (lf 117110136348821) (lf 117110136348821)) (lf 33538661834773) (lf 14966989007) (lf 59930565189677)) (node (node (lf 14832607389) (lf 12483338298) (lf 14832607389) (lf 14832607389)) (lf 11584834533905444192282) (lf 66526426882133) (lf 24831082546)) (node (node (lf 6641602578041397330052) (lf 13422960712) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1144019321196298398) (lf 9298167940976408625308) (lf 3449251))) (node (node (node (lf 385031) (lf 3522881) (lf 385031) (lf 385031)) (node (lf 12684992677) (lf 139651399532616) (lf 12684992677) (lf 12684992677)) (lf 972891882211819656) (lf 1892455)) (node (node (lf 7896026205551422750854) (lf 3285391) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1499191) (lf 15101206735) (lf 16980484325)) (node (node (lf 14966595743) (lf 16643981317) (lf 14966595743) (lf 14966595743)) (lf 33539064504349) (lf 123709622493385) (lf 1711436585126035516)) (node (node (lf 127004935774371) (lf 16644186232) (lf 127004935774371) (lf 127004935774371)) (lf 6644342851) (lf 140202833862871) (lf 3293455)))) (node (node (node (node (lf 1335443) (lf 3359011) (lf 1335443) (lf 1335443)) (node (lf 101716705222821) (lf 102266661453876) (lf 101716705222821) (lf 101716705222821)) (lf 117111478853827) (lf 53332555800609)) (node (node (lf 663569) (lf 3391829) (lf 663569) (lf 663569)) (node (lf 12819226795) (lf 15436824678) (lf 12819226795) (lf 12819226795)) (lf 5436448837) (lf 8121016361)) (node (node (lf 102814874558611) (lf 3375485) (lf 102814874558611) (lf 102814874558611)) (lf 3825655861) (lf 51132995510293) (lf 16040943791)) (node (node (lf 2886000675) (lf 14228185172) (lf 2886000675) (lf 2886000675)) (lf 1135011022429913260) (lf 53332555767885) (lf 140203773386943))) (node (node (node (lf 319495) (lf 3178801) (lf 319495) (lf 319495)) (node (lf 129204361732267) (lf 14631223350) (lf 129204361732267) (lf 129204361732267)) (lf 98531217785703672605851654) (lf 9445746397715736690848)) (node (node (lf 1237139) (lf 3342687) (lf 1237139) (lf 1237139)) (node (lf 3557187619) (lf 128658296356966) (lf 3557187619) (lf 3557187619)) (lf 8707854109071898132676) (lf 13355938164705535279146)) (node (node (lf 6241361941) (lf 1089543) (lf 6241361941) (lf 6241361941)) (lf 12416622761) (lf 1540279456911376406) (lf 16040960177)) (node (node (lf 55528894341157) (lf 16912539772) (lf 55528894341157) (lf 55528894341157)) (lf 69823216705567) (lf 123709890928845) (lf 1157564759124410592))) (node (node (node (lf 1417361) (lf 3522871) (lf 1417361) (lf 1417361)) (node (lf 4094042157) (lf 136351925076026) (lf 4094042157) (lf 4094042157)) (lf 44535120453701) (lf 59930162520101)) (node (node (lf 47832447049751) (lf 3539303) (lf 47832447049751) (lf 47832447049751)) (lf 11363464596172608782356) (lf 16040714443) (lf 68726792429613)) (node (node (lf 2214846487) (lf 14362001413) (lf 2214846487) (lf 2214846487)) (lf 855787295844155546) (lf 53332287332425) (lf 17181909208)) (node (node (lf 1368103) (lf 14362484822) (lf 1368103) (lf 1368103)) (lf 4228358177) (lf 53332690001951) (lf 3383707))) (node (node (node (lf 647215) (lf 3195205) (lf 647215) (lf 647215)) (node (lf 1433647) (lf 125358553464916) (lf 1433647) (lf 1433647)) (lf 1486230763086635074) (lf 7449927719)) (node (node (lf 14564139159) (lf 3359091) (lf 14564139159) (lf 14564139159)) (lf 30239992635415) (lf 15101206729) (lf 16980484269)) (node (node (lf 12819095703) (lf 17046683653) (lf 12819095703) (lf 12819095703)) (lf 4094074925) (lf 14564368585) (lf 139104127525053)) (node (node (lf 100617059360931) (lf 17046839422) (lf 100617059360931) (lf 100617059360931)) (lf 13356277955) (lf 122610245099727) (lf 3195157)))) (node (node (node (node (lf 1089541) (lf 3211559) (lf 1089541) (lf 1089541)) (node (lf 828759099802173576) (lf 14631206964) (lf 828759099802173576) (lf 828759099802173576)) (lf 125907840344261) (lf 12986944728738600452128)) (node (node (lf 1712273) (lf 3539285) (lf 1712273) (lf 1712273)) (node (lf 16040583343) (lf 17047437438) (lf 16040583343) (lf 16040583343)) (lf 7315497029) (lf 6778593321)) (node (node (lf 120409073901723) (lf 3473789) (lf 120409073901723) (lf 120409073901723)) (lf 8120639543) (lf 1531274456545656852) (lf 17114718415)) (node (node (lf 6644129827) (lf 1785991) (lf 6644129827) (lf 6644129827)) (lf 1564735) (lf 68725987057693) (lf 1153061708313116862))) (node (node (node (lf 1368199) (lf 3227955) (lf 1368199) (lf 1368199)) (node (lf 129204361715875) (lf 128655075131446) (lf 129204361715875) (lf 129204361715875)) (lf 127007083520195) (lf 6778806339)) (node (node (lf 10182836931262867980292) (lf 3490145) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3691405331) (lf 136355146301546) (lf 3691405331) (lf 3691405331)) (lf 7449747535) (lf 130857723322570)) (node (node (lf 10537361557) (lf 1187973) (lf 10537361557) (lf 10537361557)) (lf 1116994424628740264) (lf 122610110881991) (lf 17248690353)) (node (node (lf 125905424130211) (lf 11275477032) (lf 125905424130211) (lf 125905424130211)) (lf 105015911309471) (lf 139103322218653) (lf 3219847))) (node (node (node (lf 1679493) (lf 3522875) (lf 1679493) (lf 1679493)) (node (lf 7315365933) (lf 117661166649416) (lf 7315365933) (lf 7315365933)) (lf 99135164195684672269221896) (lf 59930162274341)) (node (node (lf 12282159251) (lf 3391851) (lf 12282159251) (lf 12282159251)) (lf 103916265447589) (lf 8781650092566125297862) (lf 16980484331)) (node (node (lf 4228112411) (lf 15033171973) (lf 4228112411) (lf 4228112411)) (lf 103366643761306) (lf 119311441764553) (lf 140754200232120)) (node (node (lf 56628540153895) (lf 15033573472) (lf 56628540153895) (lf 56628540153895)) (lf 1441185969646010416) (lf 69825364418591) (lf 3244301))) (node (node (node (lf 1695889) (lf 3227975) (lf 1695889) (lf 1695889)) (node (lf 7449485359) (lf 138552693194836) (lf 7449485359) (lf 7449485359)) (lf 120410282221763) (lf 13208364209366475784230)) (node (node (lf 828750302433935496) (lf 3506547) (lf 828750302433935496) (lf 828750302433935496)) (lf 11437233557518980268054) (lf 1745091) (lf 1957999)) (node (node (lf 1318945) (lf 1187975) (lf 1318945) (lf 1318945)) (lf 8389107741) (lf 16711950553) (lf 139104060407996)) (node (node (lf 6715398561535624495238) (lf 109962437656616) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1630403) (lf 140202699612319) (lf 3211543))))))
set_option maxRecDepth 524288 in
private def p2458773 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xaec3a7484d8356027404c884d13de0cf41104c8785f62d54428484d990e279c0d5809d013201f402b821b03ae07bc0fa82470442193c64b89f7062a271c2a4809f013a01f403d805900ae1d4c48287d7109a24941e983ad05f61e2415d86ff13961d143a486fd0ee60d62587c009103e1ef648a87bc8f7f1efc2048b0e960b2c1403c4c97813e027402c80570e3231f437e8744992b096c12a83e699270acc17e4c918d761acc24a8476991f1b2c5784c8d8e023072645c18107560f92644c3390441321e347869113de16044e74c8586ca0f82641c5ad13b532061928c7f856a0d9416a4c7d813e02743d28b508fb71f6c0294c7b813e02743a54c798d36273a639c37b064a31cc3b54b018852100c23547bb8f762c0263bc42f0a6531d64878b7d0a3531ce48e8c718f9e24243a94c6f86f61daa636c46b139d23c603c870f0fde22d4478478d874e1e32442c91311090e661fc84a5084d0e5e1cc8061072d0c1e0d1830705d131ae3be877b0b862bda634c63b0c7a2ae43888abe98cf07d410f4c65895e12ac3324c638a0613ec2e64c618e3a07e43424c5f889630d262ec4b500ce16fc37e4c5b8036112434186890e3a07fa62cc4b1084d315e38e874898ab1c644f34c5394de1a7c55a4c51805a00bc4a88c4f8d3e313633489649897312c533869f1415312e348869313fd2c262da8b0898931c7c2768748988f15f431b4c4588861a0a621c3250ea531062a78b9e987f0ab43a44c3d8e960a4c3a04c3b920e2b6a0f5c1eb043930e60f6830e986f110c61ac71b0d0530ce3648664986307ec1874c2f88521a32616c4210a5530ae38c868498531a141d081d705f5309e1d98bce984b25ac3658962984709fc1f24c2196ea241a60fc26f00cd30761d68788919b075c34247d3913a19843e988cc98370cec3ac4c19862a1d6a60bc7d7114214ca60ac76718272dbc48b4c118e262cca607c56d0ead30363eb8925179d302e2ea8c09875a1e2a603c5d5179e30165ab85329807242c4524c01961a14ca5ffc92711412ff619d875c97f70cec5fcc56d0eb92fde0bf810697eb13dc5b14b83804a008c1598b8297e7072c5f8c6dd0ccd12fe25e84be9727111423748af922622ba3f8c02700462e4a3e5c0790f961fc23e2c7ed0f8a22cc2f04bef86e20d225f6c897123622ea5f5c32f0eb92fa61c5877e97cf04841b04be58de2019a5f1c6dd0e892f8638587869053242c4144bdf86661d725eecbd90ed52f6e210866495ef1bd457b4bd995d2211a5ebcae911312f5618a875897a707d43424bd187820d6a5e7c5d50f152f3626d8748979718043968798979311143414bc783ea2dfa5e2cb6f11712e163cd8b850f392f0e14d808c97831f3c45e4bbf908a219a25fc4bf0f0d211648d8844918f246c4634b5596aa1e225dec4450a8d2eee1b1835a97731c0433f4bb7909a249c4324bb58f9e2422402c91310092ece484890b10d12ec62a48756975f05ec1e94bad8f1613243c44807922a201a5d5c5750eb92e8e5d18842975317543a98ba796e21e2a5d2c533098e1e1a5d1c7d7124a1e2a5d0c38b06b52e7e01380230a392e7619787589737072c3334b99865e0c325cbc36b0ed520ae3e8882a972b1bec0334b938b3214825c8c7190f352e3e4838b8d923624625c5c5690ead2e263d58756970f0d941a3484b8faa212a5c2c6030e4202325c1c2d9170321143e689070ea52dfe195830e96fb1f4c44e4b7b8a3a232c47a889a96f322745bbc8c110912dd648d889696e70ce43ae4219839608625b8c90516df249c4924b6d8ae21d5a5b5c9250fae24143a94821920620825b4c34710b31f5c42c4b67856a2d96012802305b12d8e210847096c301e45ac87e896bf1eec402810c96bb1b943bd4b5b8aea1d5a5acc7bf100e04325abc8a516ab242c495487f920621fa5a9c4350a652d4638c874896432c844224b4f865e0c3a2b2c565169b1ed43ab4b4b888a1a225a4c80b106723bc4194b47856a0dc416a4b458f562cb62bf875a894f129c5964b4384f208ba5a0c3ed092211dc2098885122621d259fc6690cce12cc3798066967b19a433384b308492cd626d8b349677090c3634b398c7a1b2c3584b378c7a1b2c57886b111bb245c49388dc966b0a7c0464b338f521e62598c63d0d752cbe11e8360965b12a43bc4b2b846a0d72594c7a50f392c9e3d2877a964b1e94591c71f0f312c8648d8906963f035c06a8b1c91ab23d446a4b1d83c2078c576caed00112c6e3d28798963302e428d4b178f4a1e6a58ac4030cc92c4e2c08a62961b2c344504b118f9a211416b4b0f8f7a0022586c7d711292bf600481b715f92c2e285850900392c262d98066960f1b0436382730952019a582c7e91607014c3df87dc96031ee40044aff80122bf602987b912261f6a57dc92710992be63d1879895ef1bdc0334af58f4a1df2375c6ed0dd6019a579c3b30f112bc61bd876895df10345314aed80f21ef448a87e895d71fa403c4ae98f9e2472573c3f90d7d2b96198810695c707bc3444ae183ea1a2256fc04504392b76565875295b70c7c3a94ad9839619a2569cad115a60c7c0e58ad7865227ea56acad5150a157452f4ad58aa615545314ad3862a0b94568c31f064a2852567ca870aa62a82565cacb159a29c42a98a74959b15642a78a84959729f4546854b154d) (q (ReplayFast.packedGroup 6 0x165458089df0b52274c2a7869b139e348c3b3891d1216226428c84030afa2282580c8a50fae34c42ca860d0baa27cc3c187b719d522963eb89ef13c634c429689db0b0a027c04c85950b5a16c44ef8acb13a632c44f3869b139e34a466c89f70dfe17543c3892b121622644528b0099631f5c65889ee99a301e406c87ed11de200a657c2b505a92c2e1e083128faf2c2c3eb89e716ee278c6578b0b0f5e1f5c6684b0b961615e468489f71a8b1ea43ab4d098b2a276c69887d7161616a44ef8d0913ce14b469289cf085e15444f9809f013a026c04c85d51a8a1d1437f8cab125619944858529114a14e406981009a8b1b2436e89eb0e0230546554d098a5a34244f14d418d961d9a684c9e70d22342269bc595172d342669289ce9617161404f809b00aa01642e787b51a811f5e58585851a121f5c3d18d048faf2c2c4ed8d090b6234dc4ef8d3113a627dc2ea87d69a1334dc68489da9a871c443414be3813e02743888be29a7315d45b14d378b0a027c04d8d39139e15ec69b4d399a622c2c4ed852d12fe01fc22a87111a7135062bf86369a7f2f5c28c4d3d9216226269cc6830a121132682c7230f312c2e58589db00aa016463687570f6a3412636c7af0ead2c2e585805500b231b431585790b9d31b65858c6c9193242c4644c6d813e02743a4871913ee31b42bf89de98db34c44f985950baa33aa585c9db127e25fc02c85b116ee325c4f189f70a122c2c2138d3918da2b8c4df4d3993b616b44ef8d310baa336437f85491a7134ee45488c1125e1e1a69cc787085230122b4c5690d22273a69bc7b50c6d34ce1598c6f062e34ca441c90b110534d634d89e29a67247442882fc90af21c442b4b5596aa2422698c9db1a5f140c4eb4cc18f4a330268fcd0b139d157e347869513c6273c2af8d1e9a5b039c4e34d2b875a271a694c7a51a4f1c643cc4d25813e02644bf807f08de11c420b845299a3027c04e807d00fe3364668874a9a47027c04e86c90d961d1438889ea9a4307bc3424d1f8d2a273c5b1c09f01322d8a64dc4290a653086610851896ef1bbc64d489d913a2ddc16b4d1d874e1e2268dc0170036143268cc3630ef5345e2be89ce963f0bf458f82fa8fd71fac03c4d1581a603fa689c7490d2a3152688c6ef164d330604f809d1981343e5e2861c9a1b1a5463e89e69a171a544f348bf918222fa684c05900aa3412683c2d5035619a267fc05900aa1e943d68cfe9a0b13f42e74d038e261e8246ec8dd0d653406364874499ff173c2e5c4fd0b9533f619a875c99df026c04c833b0af233ba67dc6c90ccd33e648387cd8f9a24646374cf7813e0264210857708e133d62bc875699d7027c04e8cea99e71dac0da892310960b52678c09f01321a74238842113c533be066810899db304c3b54ceb8e961d2436486ff19d31d9c673cc130f0d228604f80990d362282672c61d0ed6338e5c688ba99c3026c04c80e719bf0cd40834cdd85660b521ebc3d70c392496066833e8faf1b7c04f809d0132336437f87110e96279c3d789ef0ab21e1c49287d7120a1d4c3478697062a0c944f189bf1386336e0e5822099b3027c04e87490ee21d1266bc09f013211142b4846e99ab15a43ae4cd3875a302417d892b10a3242c42848d39216234a668c6df0e61333e3778666999b22a446088549997228c48d88f8999310bc2068533161a1462657c7a30d2632bc3ac4b018a662c0428c4cc781720402662c09b0132330e18a810699831d243a587190dde279c658c68f13c531d663a875297832f044844c9f86c61daa64ccc010a35319e0da82dc91971e8c3ab48a188e2273a44dcbff120916162c289da912f103428c47d38dfe1d123e8c09d01320ccc63347cf8dfe1e1a32ec50b024515c62ca861a85e70ccc18740f98cba27ac31e8549017215c44f987cf13a603e42c089cf081a147444d87d1119619843d78c9e81f327bc64c89ef0fa618344f787cf0a5a160c3e789d3017203e43278549013e027404c897f00ae24fc34e868f196226fc4f3821f192e068c0fa89f703a6271c2ea80c5003a10fc23584030a3a225444b87d70f9a228449289070a6a2f3c179875298f30d8c3bf45718c7a1b2c2b889d30f9f15e42bb8c7913dd15c62b889ef0f9e32664ef857d18f11f3e2a485990ece24743e788990a351f4e64c89d68ae315242b8858113be273c2cc840d0fa6146a65fc3390eb132f634789e6997707ec3464cb983f61a22636c09f01321a7c6364cb78b5a1df265ac7a50ef132c604e80990d3a08844df486f87c21f563ea886e995717543c34ca58b3232ac28d45718a9215ec2b889cf13a610345bdcb7b0cc1197632e89ef19623292655cbd70ed932960d58cab137e16046524cb38f461d62658c65d13de32c419d89c2996306d4657c33d137d32b615d82fc9957027404c822095d32ba44644ca9865e0b92653c09d01320ccc110465d8a9219743e689070356027404c869d137e088418a8752909b0bec10483de8cbb21344df865d19431a744f74c998ad631e232ec84d137e06d44e1891911f2225c0d5865d1932152465089d30aea329634f89ce99471ebc3ac4ca18a3a02e41744c99865e271c34f89cf0aea32644e94c9f813e0274364874a993327ac31e85490a3a02e417583631932272c1c589f3193b1b2c3b44c9b813e02743d7874a9933) (ReplayFast.packedGroup 6 0x1e2a4c7c0870c11262e016802b05d1261e0bc80ee93070264019497f84c21b024bec8fd0aa600724baca21143a154c514496d808200fc3464915834a24524a7c1b5168d24fe19a8a3a92730ba4173826f03a124d615a8323124f06d416a491b87420c741ef42678d7e099c363491584c6073a489c54b1949242e2a68cc8803b256400e490392aa242a480c94b120523fe4ba890091fb258447f48fb92e223f247bc97911f523be4b688f691d3254447748c3928e23a2460c969118522d64b288c09157250c45a48a9929e22aa443c95d1151023649f808c90e724fc4434863927a21ca01dc029007500c649b8030808f007c43140338052011a010c09100660082046c9390119005600a808c8027004c04640118022023200ec99b0039242e4cb801c9207262c00e4901936e007247fc9a3003923f64d9801c91f726ec00e48f7935e0072477c993003923a64c3801c918726ac00e48c1934e007245ac983003922ae4c7801c9153267c00e488792fe0072439c97d0039020e041801c8103020400e40418082007201fc03f003900ee01d801c806300c400e4863926a0072042c085003900f601e801c80a7218c029400990c6002203cc8b500f11f1e45a87c68fc323bc3f047c991de1f223e1c8ef0f8520ee477883a8fdb240c3f647c192061f0240dc9031035200648188008ff3240c3fc4871922a23a242fc9151155216e48a8886905f245441747f7922a1fda416c91310592076489881c8ffb244c3fe480d9216203229fc91b0a7d0fd648d83f48277246c09d48419236216a3f9c9270fe5068649381a0815b21c4056483f90e2217a40bc8c111511d3e480874e901f23fc3a7480d91f61d3a3f9c8f70e9d1fbe47e874e8c9b230c32643f590e60fd2162c84105891fb641f82c48343205c0d0413b901a04ea3f2c80f027502b63f980ac80f31fbc03c47e18fda01e2029c7e500a51f7e3ef80528f931f8402940098f9200223e3c7c700111f0e3e180088f831f040044c5b802a316a58ec03716392b7656e8aa69abf01046af47b9804a1ee25dcc64317711d7e19e875e9abb01046ae4c43867a36125c1c31b17052d062a98c4281b700d406d42a9812a0aa20c2c0930309030601180c0837300940dc41bb804a06ea06cc03501b1079e01b81e683cb00dc0f241e9806e07a221cc039087110de01c84368827009c2094411804e2d02021c02708210086010804289cf025c27340bf804602fa257c09f095d33862b68ce098b300bc62c44538082114a226c041089911460208450808f00ec02344f9813e13e2068c02b01a10ac604e82b0968709345a14b3580822cd2101c03f040507fe01f81fe81df00f40774425805e10920eac02d03a9063604d818c840b00fc1024201807e0802213c02f084d074e01681d283a300b40e841cf805a073a6c8c02b1b212c062528b00873300bc1cc47b98c761914323800903761ee448988189b97053c2e78dc980ca0e726e3c4870d7d37163a184d10e95370e34d8a5c9b831a3c53c4bc5808a11ba26fc48709bd23d65e2862091c723d44714dbf888a158c234491992321d4a6dec4a90b2536ee02281089b73183c3c34db78d7a199a6d1cb6b1955237e16a88479216211a3f4c91b11bd1f766d2870700f21fa448a87dd1b461b4c36880529b6b011410f4db3883e19b26d8c6e70d7e129433249199232241a6d7c17506b536b637086e300cd36ae375877a8fcf1f9c03c4da984ce091a6d3c5ef0f3936962cf83830ed5368e3b4876707060e042ce80529b430a2c14482fa9b3f0eec6cec5db0f15366e09b82d68f8b1f1403c47e380a622d43f14d99829a18ca6cbcb8d11451ef63de800890f3240c43c4d9584fa09ec17d4877911e245443b475f8b021d7a6c9c4290a713646058813f01a1363e02280fe9b1b16543bf4d8b834e0d626c4c6ff1b0f10a43414d85808a16040834d83808a11c248cc91b12321da26c0c5810eb935fe38087869afb090c1ac4d7b86c606ac16a4d79883219926bbc17f0c4135d608f817c9ae71a5452e4d7189ee1d226b7c6e10d7d2426484890b12561e1a6b6c41f0cc935ae1b0835902822c1a5f2c6f317c921f6489887c9ad307d41854d6785760ecc1a443cf83f60c4a1e6c3cf010e0f326b2c91d117a167c3b581310c39358e1dd8d618bbe1e2a6afc44d099a136c3a24d5d877e2cd26adc5c30b82019a6acc5bd0b7e019a6abc5d30c4212ec2994d5580c601941ca4d4b82f60f4267fc54b0a312e2e1b58a54967b2cf40178668895f12bc27c444f8a06267c2274b85863a23e615d856987420bea227cd4b0ad21ea45c28d4b0f522e2c2b4844f0e420a443cc85ef19fd14fe47c874e88b3116422b861a889f15a46a5853f0f522e2c046860302ee1414227856d0a8d354e0df86669aa3312c5568d4f94ca1a64504453f9a9615a43d487191a521d5c3cd86030a7e1a2c5e1c03f1785353639083c30f35352e3008b249a930ab439087489a8f267c0464d0987921e7267fc7430e921bd427c4ceb856a0acc51745698f52027404f8b7713c61d243d4871913ce15a43ab4cd993660232665c69114bd10062c98401091932c631d863d156d1f9e48987e696030fe424648a58056052c57b48a18e9e332c299489993ce22644fb809f013a1c6467f87489133279c45289f30fae27bc4f18d3113b6))) (q (ReplayFast.packedGroup 6 0x3a1e6fe89a29cff12fc30d4e418ab21d4a6fec92b108e24c43ea83a706ca0f7c6f1c211195d338615a89bd1302283c2ac83a706ca39fc3a987890f16241c2ed85d9108a210473d82d706920d1c05d8e6a86db2f541b64c7f938e33844eb436d86da378c72083411d323a1c2ea87851d2a31fc74b88691d221df41b18caf10922df428183e10c2618446fe4e918b6a3a4457b4e8786da390463f892b1345390672081b51d0e175474b8e949d33015402b87d7072a1df274bc6ef0a062a1a74ac6ff06821dec3bc85b5072a3a4e13587429d1b1bfc3a14b49821a2d241184e87868237ac4cb4e419d1a0edc7434de39bc6390468e4e8f8c7a2a2a720c92b18ff211c63f4de39a3a0db474785d90bb60e9c49588471cf606d472089310faa0d941f080931bc61bbc4d24e418ef60d8c49887d51c813a3e3c389310faa3a3c1db8e829d23303c4ac4e138b2e1f6c709880c9d1f0db43c38e8d925624a442089310faa3a2e4238e7b056a2d9442883a706ca0f7c65782d706920d1c15282a7041206b405d810d1baa2024405883304623a243e08deb13113a26324880c86db0db4742c5d51cc7140c501436d930225044de82b506da0e9c1b2878b125624a4601884106920d1c1428e7f062a3a243ad85490ada280c40685330a6a067c26383f31cc539fe49887d512522104495884706ca0e9c4c089bd195e3a0c7428e7e86db2f541b64e89862a0ad41b2834902ba1d6c2a4856d0a6a280a1b6c36d076e1e1c743c9310faa3a0e1b28e8183020f821b6c787125221044a189bf056a3a04125836d16121de474182290dbe2832742c36d056a093c741c3a7068d3a063c38bd5130226f473fc92b108e39ec49887d51252210415a83a706ca378c1ef834905ae01dc73ec0a5021a202c41d82a89cf70ad41b78e79817a0b5a6f1c9310faa24a4420892b108e0ad41d3836506920d1c16b83df014a043413c8de29cef0054008803e9ceb0b5c0958348892b1acc24a86ba9c7319a433281a31c7139ce052810c9ccb241c488884510821f5415a83a706ca3992737ce6f10f9386e49887d5125221044958847056a0e9c1b28e1a9cdf39bc738c4fd150139be27e8a011c3a1754736c50314e139ae1428b609ccb0b5c1a483df07c2029409482a501821fe43f54e1d856a0e9c1b283231c3a1e2a43eca1f10fa2a4a730ca070d2e2a8c2228bc90dde1c7434485470cce068c07381fe9ca320fc4984e2d8806147243eca9f056a394443e8a051cc20c9c71685db0bb229cc4ad899d13b22a7434e8559152a1d4c483890516ea21145b78e6515d61fac29f8e3d1cd2146428d83ef01761f040ca8c809cd3166c2cb8b029c7b0c9c717c2b51c5d38b6502832714e615643a9890516de1e1c34e8a95153a1bfc7168a990e0238f454b4e678d3a1a5c3508a7714f2297422286ef0d12199433384190346141c4814e65876a1e2437f87091c5a2a62731caeb01521ef2730cc0f1535397e20186689cbb165c2724e5b8d3e298272cc2091ba9395e4f289a9160939563508a649ca7246c19a8a449c97392c3334e5189f621f2727c697152d39363508a609c9706ac6404e498d2e2a8a723cddd0ea51396272861a9c8b06ac3334e439902390610883de9c7f0c9c3a94e3d97921a0c2258e351c6d38ee33486651c7309c40e74e378dde1d0271acc6509f138c6073830c9c5f0db470fc1b105a921f643e8e1f1c5e2a726ffc54b125624bc69e8c031bfe2032717ca9f1506287c6ec8e31159638bc15a8a0515362a641938e170ea62a5c4828bff16de38ce2998d890f0d305e60b89049c5b1b9435f87790ef6129c7164e31953e287c6ec8a050eb2213618a82b506820cd451b8997074e0d944958931108e21443ea884d195d38be37287790ef619942588e2d829e171a715c7c3100538a60ff8e278036068c59e4e259c4a29d42a68a629c4b152c2a88a5c9c471f544984e1f953e387c50f4e2185760c7417d4e1f95262a0c15a850f140a0e9c1918365179e387649589291262211c42087d51c370b5c1a483e1025202940aa810d01821fe44044e1987660bf270bc6430e0214fc49487869c2b136c2264e13905a1eec32482309c231a745014e0f876e0ed45824e0d874e303660689049c171f0c3fd4e098af2381e19a875a9c0b1ef43ff80d89c071fe43ef4e01812e024c3104d4793b6351a6ffc8bf0a6621d430d487b8826002443d487587e612ec28d85190176115c24b88749bfb14642068a5f1bf716043ab4df9908624d26fbc2b50a7d37d63e088089bd70cd43ac487d943e37ac54a4875882621d443e87bb0c8e10da6f9c8010fd537c64c98def8a7e24a26f6c6410c7e18ec01c85190a36103405d8dec898300e42608ded886e00244404deb9bb22a7c5d18a049bd3165c6f3c40f0a31379634e8a0497470e9c5d189349bc7201c5754de1940a377e34e8a949bbb0ca419289f89bb7376c19083271429376e4fc831b13f524d61b289349bb32a7c5498dd78baa2a0a6eac2bb05f5374e26784d908dd37461d08dcf86d60f7a6b5c2431ad5373651f86cb1475361655a8cc98d3a284a652c4230cd526ee14c829d035126de0fc868c9367090c6d686c0935f36b435f49ab8116135436382670489269e26c8452932f265c4d1c3a70f15267e56186cb1569266e1b58c9c932f302451749938766) (q (ReplayFast.packedGroup 6 0x248445f891716de247469e83b5076e26744ec8bb11cfd306653983b5076e3acc2ac8a9a96d330645b48e709ddb0574054810c9db3059c2e98aea96d330641b68ed9140e0e9c1918b6193ba257c4d082b506e22da448e8917108e21645b782d706921e243c58bad02560294763816116c12da615a837118de1da42508b691dc204b409b834905ae3ba6423885c9dc316943e488ac9db3306415a836d06e20e9c7708a01137a250476c878b125624a44238b8d108231bc6d2876906920d1c2ce82530fbe1fe440d8ee89dd7004c4554ee984a63ba406082db03263b9a774c005014a0b6c773c65b03753b9605280c09dc7004c47d4ee189fa3b7a73ac2b506e239d25c1cb8312913b7e1918ede9ceb369448e8917108e216473a4edf9c362f3c7364edd8bb2176c15a837118de1da42ce8b6916061f8c57588eb1dba1e244958929108e210474283489dbb0ad41b88709050a0d1c36c885d108e253a5b4c2b516d13b6e15a8371120e24145c6884510822dbc6378da506921e2c2ce85db1d0913962ce84e49db3175476bc4fb14052ba657487689dab028c29a4ed38e022ae2768c6ad04613b3e07381049d9b1a844e64ecb995e38bc764c1ad15fd3b0605485349d0b0ad471782d70f920294405810c97032e0471e4c1986da30645558a1306463a1275dc1590c393a162cc8c6f123a2ed44238d3d06e23904657894f158e06ac55a8c0f1522397c67f4c1986da0e9c60c8a071d0a3aec19182b506e23b243c5892b1252211c6018b8d10820b5c63783490a26057429a8ec09d93177c760cc0f15093aee5038ec1064627744af82b506e23b1c75d87889d8f0ad41b88285068e217441f8847124632bc4a78769035633ec5504ec1940e26844af89dd06463b02762c2b5123a245c423880d10b20d241a3819f0d5e08c402781b1021a3b0e05d82da9d830ad41b88eab175a3aee4958929108e2e344208e7b1c5e31bc1a485a11d7a20143ed4eab856a0dc43f087e710163aac63787690b42168c3ed8b699c5e094c5b488429d570ad448e8917108e216475e83489d0b281c15a8371154e0c9c7428907120a2e344208b6f0ed20d1c3c486c90d56088c37f86c115493a16287850315b9306615a83710b3231bc48e8917108e21645b78349068e1e243c582850bb617647428eab0a923aec4de89810fc2202c60c8ebc9d7724741b88323050a211c15a8caf1c5e3af40d6880b101a20cc75cc6af04613aae2cc8c6f122e2dbc3c585d90bb61e241b882b510b20d1c1428349124222fc48e8d3d0fe23ad475589bd13021f844058eb89d570c8c69e8eb50f16176c3c48285179e211c6578e7b1c5e06b42818eaa9d0b17642ed8e850a1e3aec75fc50315953af615a8e7b05ae02ec0864ebb8b3231bc48e8d3d1d660c9c4d889ed15d6201c75a8eb9821a3ade05e851a9d6b02ec28d4eb38b3231bc48e8d3d0fe2248445f891716de2ed442382b506e239046578e7b1c5e0b5c4d889ed035a02ec73f4ba58bba2e92263c4c70a653ab62ee8c0517c13aae4cc89d51cff21f45eac5d91cfd21f63f38eab15d50db643e836d145a2f54715c4fd14352f5651589f91c5628a41d38bd51d5a288a758c63d144d3ab634f8dfb14312f56510894713863abc1b18ead0f1624ac49888510faa2f541ef820d1baa37ac50a4eaf8efa1dec37d8b089d5b175474bc503143938ae5158a2113f215641d3869d1386251c5108ddd0ea624145b78789179e1bfc74b877b1c561de2755c7db080e1ef2754c6410c7e1ef2753c5d50a690db61b68aa91556281c4ee89a106ca0c8c7518935195e2a840d58cce9d4b1c045524ea386460d941d382b51086211442c8b6f10ce0d241a387890f160f840b08285099204a60948e938fce39be40881849c573a4c584436d9cde0db47158ac89d431f9c57587eb0f821f6c73484069d3f069c1224e8b8f820574404810c9c5728441918a111c562b141d38c0f151e2f3c4958929126221043ea8e831d153a562818a8e9c5727c44da85590ea6241c42283a705a70b4c640436d9cde0db443e48498dca199a1b6c36d14260c8c74a8a131c562b1c4fa89b912ee143c1b28c0f152237ac5228849195e06ac74f893515693a7e6fd8ce18a122cf2424c54b06ca0ad44218849108a2bec42c8b7d10ce0bf417d83491d060f841ef80d503b204a41538ce102193a761d08a449d2b284c7158ac7074237ac522489d913a146a715c9f5137225dc15a83270ab21d4c483891116ea211442087d51cf638bc1b28c8105ae06b405d8ce11c563a0c08683489c570c9c2ac8753120e211415a89f5137225dc1b282d7017632040d68e2f1cf624145ff83a107460e94281864d1522174c29a853301b210c47154ce19012202c3e087c90b2e101a1b6c36d19c23a546ee8a0e9d2b0c8c670464d8ab21d4c4838b751d290b4e2ac8753120a2dbc3c585d90bb61e2448388451cf621045ba81ad004a0ad474e884116ea06c40d681b5004a0ad42cb8e690fc62bac29f87090e1a0a1432683ef068e0b4c28e4e9d9d0e3a7428c83ef0a7d3a763e187c110161fac0868285069d3a563f387eb15d61f6c73484070f823a1e05d8c74880f101c28c4ce186da338474385d51d2a3a5c34e8e989d2b0db467083a71bfa3a543c44df385fa36846f980da9d372ed43a98e998a062a32748c4030cd5) (ReplayFast.packedGroup 6 0x1aac3c44805900a3bb2784c83f12453c1e28e8b7d96fa203a782c57f1e053aa65758ea90fe53c0e3d887569e0315ec3ab4eff88063bf605c851c972b1be45ca45859dfa026c04f85850c713bf604d809f0c6d3bee01c80350a6d3be6321853e9deb014c449436d926a2a52019c033145a28841b68ef50baa3b0a77bc4fb14353bd61d38a210f1624a45c68b970b323bbe50d84fd143d3b7e2cf837586ea1daa76bc8bd1aca13943ed4ed18a9614ca763c25d0ed1392e369876886db00cc1b68a2b0f5e392a762c59518f1392e0198a291bba00cc5148a211c96286c2ac8a2d0ea624145b783a7179e3b0e50e8503143d3af60ef8dd49c9700cc5148ddd006628b45148a211c9613ec495897518e1392e27d8a1d074e2f3a019c0031c96284c1918a1300662ad475e894e806700cc75ec84b124631bc55585991ca5399e0e186668067284c7338ac706e22aac15a8b4705ae02e47498a810b3231bc48e892310a21f5475e85490a96155c5488a6f19aa0cd40194ebd8b3231bc48e8b471d4706ac69e8e959cbe146272cc0d304160bfa019ca4500660e8472c4e6795560c9c6fe8e539d262a02725c00306da2b243d78e4a8067284c4fb83e71ca605fc0848d810065392e0018ac71b0a000c5648e9500062aac5098ac71cce241c4228e4a9d2b000c749c4fd153d3a16215853296c3060c09b861c9283028c06d4003856a0db400189411342257c4ee8a070f5e2aa41b883a706462d8453a8e850f162eb43c48ec71d2a247448b8923108e21643ea8e7b06920f840b08e929d2b2774191837113421da43648ea3126a2d1c7228aa09d0b0c8c1b882b5125624a44988847171a21043ea8e7b18de0d241f085a102aa3a125b0c323074e2d82731c19f1da12d862878b609c37211c16b4e13825a3b82671c1b51d863aa24a0c94119c6386c500859918de245c5b783a7179e384a70dcce300060e9c70d8bcf1dad386e2878e1b062a2c82671c94106e20ad467183a71d7a1664637891710b22dbc1a4878b179e2eb43c481611d2a21347314ebd9dbe29ca74ac99d0a062662731c2b5122e21641a3828500f21f8441a880b1d892f665ec8c6e909b21344ec4e1d97b20b5a671c36f0a1e38725d1cc6f19c6186a590c5790eb925065d18b21140225042ea8e139cc628124a0ca05074e1e2c15a8365125221041a38349125626044a08e131cc538be0828107028a0632709cc03108e0d9415a854b0a663b0429a880d07e605740cf87bd0f821ffc40480d9062e3af2590cb211747000c1b68eef0f5e29fc5d185d51d2a2a725d1c323074e0d944b989f1136a0ad45d1878b125624a4498884710a221043ea8e2f1cf632bc16b8349068e0f7c0d680a5054a08247098dd51bfe290c547833517f13bce18a8d8099bf039c2b68cde9de30cd46c04eef89fa2a7400187af06d93b762bc8cfc9d7f134c246400386da000c3b187b69c871b743324dfd8b3233e667c8e408007000c49588471bfa2aa45038aa70d3a392c5504dfd8006390c75f8a0f064637f276dc9150d8937f60018e431d7e37f45074ebf92562ed475f8a1114fe156471f4ebf92562ed47338a010ab2391a733ce3f0ab2399c5654e4389fa390c54d4eb3957e18f45584e4389fa2814001892b12621f544238327074e0d947214e4b8dde392a74dc1d7185d3a1e22486829cd707f434240038006268a5c0cb810ea53996420886680070dbc0014e618d2e2aea590c4fd14090dbe27e84fb1bb10b4e15a836e8007000c5548aa713461744503832714ea27744d082d3164238fc483884510820e9c3c48bad06ca2b3615a82d706920d1c05d81611cd50b4e2a48acd0ab6298c50389dd13423a8c49a8e611541000e00182d29703243c45f8e0085a726744ec8a0514e62a6c1d382d280072e0400189a29b371b943bf436f86de366a001c5d50006398a5b3c4a11605000e30785d90bb6000c4e8899514fa0c9c7328e3e8007175474c8003109b140c4ea40038b2e166c30785db056a0c9c4268e3f120e21144208b670fb620141d382d300060434736c36506910b4e19385591c7e241c42282d29bc71b943354b819702283c50089a30ab226044a089bd056a176c2ec83a70f1237741b28e870ea6241c5ba88451082320473d83470326093c142887c97032e044d14bc184461b025c0c5d51cda3afc1d38b81012e024c4f68623178238fa5c0cb810baa0c8c74d4b818baa2e045908e98970321a442e85d90bb60ad41b2832307be0d241528b8113622bac403810d1d7a2de475a4b819c7e241c4228de296430c9c3a98b211cf521361938b8086db21341b68a1e9c570dcc3b48253068d386615d8e1886db21341b68e2b14593a5e1a3834b05860432715ce2b1d2e287a251c4a309f13a5e51083a71d66245c5b78bcf1d2d3ace73f8a209d57270c00880150026230a73fc599172d39d62cc8e719c8230664838b69971a2e5a426cb69153e2da4502832310992ec62cc8a72909b2da45028b6915262da41b68bb1074e256c4ec8edb18322a6c5d8884d122e2dbc5e78c0f150521362bc89d9133a256c73a8edd109a1d6a60cc7530aa613ec5414bb1856a0dc45d8895b133a2764539859918de245c42c8b6f068e1e243c58bad050a176c7554bb1983229cc15a83710b3231bc48e884716ca32bc73d8e2f05ae06b405d859918de)))) (q (q (ReplayFast.packedGroup 6 0x2c2e587a315f20404077898702ee1e720cdc94b07423f3c4ac850d12c20acc18b802b0052003c006800b0a96066c7da824f12e20cf4455875b11fe16646998f0501a63f0c642475b9f9e066c286896112b2152c12788cb12e1093e163805d00b60d041ca836512960e847e78959062e00ac01487530f4e24140bf8afb1f7604020cdc50d12c23f3c4ac854b058e017402d8341072a0d944a582b3062e003c006800b1f0e2d044b8858112a2066c4278b75171a211473c8caf05ae02ec7e988ff0eb61e8c19e877d1156165428c840b080a3ef20cdcfcf12b214344b08f87168225c42c0895112960e841a082b3062e016c017800f001a002c0168dd505fa03540cd88ff0eb60cf462788aa8337152c1b2893d126e007c2cc8c6f123a245c4918d3d108e203442c87d51f1a1464657819b068e102c202824f15fd3e1e4a5831706ca241c4228caf0742241457d8dd503ae24443ea8029005a0f7c15182091f0d3f5602e800d06c21c4c1234fb992960c5c007800d00160f8464283631f713f4e2cc8c6e9fa30ddc7344fcf801600340078f7e9f9b0d6c7e5c7a307393f2612083609f8f086c19f4f838e5a3e0a671c55b0ea51436005800f001a14347bf801c971320840f3450d8a1a15fc6718b8912f13ede12083c306c13eae2bf8b889e0b0dec016886910ce211c5c682d515e206d4364866712c9338e7d5800f001a002c286852d0afe3ed419e88ab1f6e25544a582b3062e0eb478288ff1f8a1e245d68d6319c63f1c17d4ce3927a24dc575887106f6007c4278b8d108a14fc578876b05aa1aa4671825d0b421b627e3c00f001a002c2968fb5067a22ac4a581df12d2075c1d68fc50f121bfc3424fc586f60eb41598317125624c47e0c84710a21f5416a82fb04123132782cf050a193eae007800d00161434296857f1f6a0cf4455894b05660c5c1d482a503ba0bec4288869189a23fc44385ad1f560f7a626c37b07bd1436007800d001623ec286857d18993efe15983170756035c17e4fbd927a24dc00f8ec983623b2273cc3791cf1313662689509e4f24dc00f82f903223c9a5d9c2a303ae00a4016820d1f0d1e9e3a98bb307c110b62ee842d0a6514367db8955001e003400588fb0a9e252c29682b3062e0b1c0158029005a3ed419f850d0f4e25e41d68753120a244457d87d505fa0bec06981d7020205fc7de83e48f4f0b1c4a5805d00b6003c006800b0bd23f041cf83a10f3a1e8445487a7073a0d6c1ac811f1f7d3f067db89550a9e252c18b82c700ba016c0158029001e00340058fc10f4e1d4c47f839d120a24441bd8afb0faa0f847dd8fc382fe04027e0cfb712aa153c4a582b3062e00ac014800f001a002c3a9890512222bec3ea82fd01a604040bf83e106c60dec65b88fe990b0c5c1d08c849f7f0a640468729048d3ef6151821a9f77252c29682b3062e003c006800b01a603bc0b882fd02ee0e847dcc35b11513ede007800d001615cc7b58f1e9f6b00ac014800b020a04240b580ee9e4f3c9c3de4fb388121f027bacf750f153ec61ce835a9f5f2e3c56d4fad86ee3caa7d5c00f001a002c1b1837b11fe1ec43be45cb80b6017c2e58f1e9f531c1c3f34fa791561a744b287d9805e00b433440218fb200821ddc3bb05fa05943c54fa58ea6226c29b4c4d805e00b434d8c4c9f4713f444348618f9221827d0c54f0ea53e7e2158aec9f3b1bbc3364f9b87da11da7cccb8f1c813e5e63b88c09d77175c75d4f9581ae14d27c9c7f312093a0e1d28e829f23153c28d4f8f87ca04c41ef4499892e126428c4f8d9f160f84099812f0a353e2e09c8f89826a146a7c3c21b12853e162f4879c9f071cbc0464f8186e224627bfc503110d3df60db8f7b86ee0b527bcc3b91b421e227bbc2410d813dd65d687c49ee70eb417d4655971a19543b34f718d3a22aa7b7c711179119565ba853f0caa14627b6c68f11813dae2d488869ed305d41ae4f518be62c9257ccf5115f206327b3c0d302fe03fa7b2c9110ea53d8e34186890e3a07fa7b0c63f0c821eea767c02b00523b3a7afc57f0eb93d76084810502d606327adc6df0d7d3d66207840915fd3d5607b80fd1ea93d5e3f989169eab00ac014800f001a002c7a9c10101fe160419e8c5111552d160b983ca95f305b43ce475b8f461d6c015802900162d1457c856d130e03fc7a8c16f03192be657c879d053e0f2c0bb816d01fd1ba636b837d0edd1b9e37486e700cd3d3e06682e69e9b0d8c1754f4b87fe13342294f49886610d45764f4787220e4c0334c1f8ef61de4333814f183d3cfe1378f3e9e8b1a645094f4387ee114a7a0c4f70c713cfe0a0839c9e7b050c1af4b1185fa2c444274f3b86b609941b042818502065c1174da986b60d7c14b8da89e730bf479483ab0fcd3cde3a682d4808712440214f3593be004c00888fc9e67190415b880c95fb06bc57e4f3187021b5c3b44f2f8c820adc29f4f2d865e0c2a795c039160613140b38aea9e530bf414382fe9e4f10ac29b4f258026005401e4f238e221a12790c91d18dd3c7e015802f0a552d362bf8b4c9e3b108c332495d8b5a276c4ae4f1b8dde1de24aec95d1ab13c663d987789e2f1ecc3be4f158b7216a454e4f119e220d1a789c54f0a693c460c9824f046106560ca81ba9e1f153c786c53511361d4a671cce315d53c2e42e892b068e) (q (ReplayFast.packedGroup 6 0x102428c401f801e003400580ad11f6007c4a3802b001e0034005802d05d20cdc7d340ad803e251c015802d00bb0cec174402f881e380c05f401f929600bc4bc83ad003e017405689310faa2c3a056c94b1f9e256401789790a1a302c4b0405d803e01747e789590a1a258401789790baa252c1d6805b005600a4007800d00162154428881710d2221c27e89550a9614d4069819b0201007e7e789590a1a258401789790baa252c1d682b3062e24f449b802b0052007c2a480ad0d7a2d044b885790b0225544a88169109e21544288b75108a205c45f886912563e3429a842d1cba21fc3c780d301ae2c0c07f8aeb02fe308a0b4c94b05661434056802f12f201741d6831700b600ac01482fd01a603fc0bf818d02d21d6c49887d51f711d6e286805b015a00ac014894b05663f3c4ac8317005e25e41d682fd01a603fc0c6816902fe035417d8fbf12c21af45a089710b0225442a4805d0baa24f449b800f001a007c0058c270f1e22a46d0835b1f720d8c434884718060b54216853303223e7a35ec05d129600bc4bc83ad0a1a0acc18b805b005600a4482891115f61f5417e80d301fe066e0bf88cb031902b62a48fcf12b214344b0802f12f2252c18b800f001a002c7aa819a80bf24ac605405d929600bc4bc83ad05660c5c0158029001e003400580ad010e05dc0b6810101fe152402e81d703fe0bec19e88571eca23ea02ec0ad02da00a401581770202152407f80870a1a3f3c4ac894b005e25e44b0831700ba003c006800b00be0ac419e819b91f61d4c482810f96de302a02fc0ad02da00a401581770202017c07f40ad8a1a3f3c017805b005600a4005818d01de0f4c08080ff05220a6c02fc0ad00be2542056c2c7005200b42c08fc680bf3f3c286845500be250c19e824f0b05017e22a8c50805f3f3c28682c7005600a4007800d0016066c454802f015a043c02f83c501de3d4a087c02f0af21d6a02fc10f058e1434005800f001a066c454802f015a00ac01486bd0202017c07f46bd821e021c005800f001a066c4548fcf130e05c47ea87a080bf017402d87550f361e7402f81751f61043e0878855102e0b1c286800b001e00340cd88a9005e02b47e78959005600a4077810101fe15242c0875512a21e6c3ce8f830ba23e5a087c2c70a1a002c007800d033622a401780ad005600a40878f5280bf017402d800d00be021c2ff81750b8e0d843bc86bd048d043e017800b1f9e2564163805d00b603bc4c381771f763f2c3ce40ad80ba016c0c6816d02d23f3457c402f8016003c006802f1f46240a017c00b001e00340cd850d12c223ec4a58fcf12b2154c18b8753120a2bec48887d5005e2c3c4b48bff120e21145ba82b3127a24dc00f8e79021e0bfc29a8537015a3b646998f0501761464793840b1f5a0b52087cfcf12b2002c007800d033622a4286896111f6252c2a983170ea6241457d89110faa00bc587839f12d23efc48788bf17fe241c42282b3127a24dc02d802b0052007c06980d505f20404087817f031a05a46ab861d06b62bac1b18c951cd12c3e4a5850d05660c5c02d802b00520bf40698bb3020125a64a582b3062e00ac01483a91b2a3ca41f280d31f8500be4a58fcf12b214344b0800f001a002c47d8553062e1d4c48788bf120a2ffc57d82b3058e093c4aa802f040e0cfc4b48b0f0752077417d4b0f92960c5c1598fcf12b214344b085530ea6241c422808d1cf2241457d8fbf121e22fc5ba800b001e00340cd88a9127a24dc00f8aeb0c9a39a4581800503b2126417d82ff021e186a4b4c553005600a42e98d571ece3c4a046c3771c3d00be7e7850d049e160c4aa894b12b22584007800d001623ec2a983170ea624443ea890f117e24145ff8afb0566250c04683a91b2a0bec1ef81e3005d02364a1894b062e0acc7e789590a1a2584007800d001623ec2a98753120e211412789551cf2160c4828afb1f7e24443ea890f117e2ffc04682fd05f6035443f8b0f0322078416a802f92d20dec47f802f0ba234a2017c533085200ba587c5530ea624145ff893d126e007c32685d30a663d242188b0f03cd21fe1bb82d504ab09541ef408d9f9e1434127858308aa252c18b82b312b22584007800d001623ec2a9875312aa241457d8fbf121e22fc5ff819b115224f449b801f015a035417c810f0a6610a401788c11e922584007800d001623ec2a98753120e191c29f402f92c200bc014800f001a002c23584e10c36166447f88871a5217fc2fe8f83011a0fbe0f9868a821f0e7c2a9875312221f5448688d5120e21145ba893d126e0174007800d001617442988ed9110e3c1428c810f12d21e847c1872f0e46047c1238360821f24dc00f810f0c8e0fbc3de410f8cfe1bfc3d040ad92960c5c1598fcf12b214344b085530ea6241c4228e79120a2bec7df89110faa2ffc5ba893d126e007c17f85350a6e3b642e988070fd6043c43f80ad1e0a14641f58b1d086d3c1649e801f0c2239a41bb8c95992a0b52699c553127a007c16b8fd10a3502b605d80ac989f1c643d04bb382fe06340b688cb82d23ee2127c00f001a002c7d1419b92960c5c007800d00160e841b2819b1206093c2a4857911f61d4c482891115f61f546ea8bb307bd093e005800f001a066c4818fcf12b214344b0875b11f6154c127475b9f9e143402d802b0052) (ReplayFast.packedGroup 6 0x3f2e12c83de9f8f1fe405f4ef59dea139a719c88f09cd330e102821a98fb226463e89f6921322644fb8c7d0ea214b41778cc312120cfc7198cc79132331c4fb4e338a5a3f1c4f989df13a6154c2968cc3062a026c04c807b0b3231d405c8e329f8f026c04c807b019a38ce08080b701dd34ae2cc8fc2921314b417789091985331e3d685849987026c04c807b1fa1242644c89f700fa01ec03f8315066e3aac04f809d0e3231f43a2874913e61b243d6837b13be154c48c48998a5a027c04d807b00fe1e0c7de89090a9e154c2aa89d313be273c5b188990c6613f430549db813a02640fa8331043d0b163e182c4921334ac4e78d351f7a279c48480d3198a1d4c4828b6f17fe276c7e58e3293b7331c4f9890901a633143a9890516de241c5c6809f013a16543b386c913b61f4c3c349db998e27cc48480d3198a1d4c4828907171a16543b386c913b62ffc2ea853113be16a44e98b151985331e377890901a633143a9890716ea19942018cc71f8736b44e94cc781360264663851c921334ac4e78fbd13ce14b404e809b013201ec7e189d312123e843508315137e087c084810703ea3f3a484cfcd1f86274c7de807d00f601fc483890916ea2e342ea8fc69f9b3f0c4e98d2b139e3ef44f3852d0136026403d86ff1f9a3e843508315137e2f4c7e8c109020e3f3e05780ee9f9b01f403d807f120e24145ba8b8d17fe14d47538fc79f96351c4ef8595113216b428c89f31867100c61987669f87027c04e8fc30b2a276c2d485b113be27cc2ea8fc7120e24245c686ff1a021d9a7e1cfcb1f8614d27e3cd2b139e3ef44f3852d013a026c04c807b0ea61a8418a8fc7137e087c00c81f501de041a7e1cd2b139e3ef44f38c03102e24ac48786a1137e1e1c37f8bd315b6271a695cfbd1f8622647e589e70a5a027c04c805908de11c421483f7084e3f1c3a9890516de2ffc29c80d30f0e1e2c37f809b013204040638f251a553f2e04f809b0ba2175431989de9f8f027404d809900fa01ec03f8315020e042405780ef019a21cc0fd8eab043e0c9c4df4fc3813e026c04c8b6308de11c44e984290806330c451881716ea243c28e875301720c540844cc3813e026c04c85330a6e17442ea80d313be18cc2ca851916ea241c66187529f7b14b4337809f013201fc34a89cf1f7711bc7a184709f730ccc3ac4fb587160d627d8c7d507bd3996187894b0619246e1d082bb123639941a34fad84861b127c3c2e905ca052c7c34fa785ca3e7e1c3838900cd3e5e17482e50cce19a40a584b31f0f09cc0334f838a1614244804f71896a053c0334f6d851e1d1268acf670b7e345457b8f6b871a1dea7b3c77d0ef20e3c57b44e589ee15bc31844e383e61a12098c4e50c361874271813116093d964e380130022005448048e58c7a1b3c11486b9069620fc4724f539ea61dac7aac6110c1e1e9a7a9c91d12462ed43ea87531e97184c1f04f478f122eb44b4827f15d53c9e52c856914853c963428683087e07ec0204f218a1a0af43e04f1f80a623b436c4f058cae3cda767c54b017a3abc5f6851a9d7b0acc18b82fa9d5f060c2cd861c9cef11c47a5846c9cbb2a2475e8a4a9c3f0fac2994dad80fa01ec03f84fd1a8d36ae1b183e68017002c7a34d9580163c925cac00b17291b9e00586e69ad7002c6d54c1f8016307a6adc00b1d5d35660058e769367002c4d94d57801635aa041c00b010526be00589ae8103002c040403d801600f2042c00b010900fe005803e8083002c020496d801625b2699c00b1ab52f960058be49a2b002c6ac4c6b801636b262ec00b18d52f660058c5c95ef002c57b4b0980162c2259fc00b167d019e0058066960f002c58346eb80161baa57ec4a5091525f60a0812292e316e478c496584c609123ecc5df07621e3a343c5d50c35172e1bd876e898b103c2048afc8057002c01f80410d1e23043888686805314dc2628534803f05fc31a400f801600fc01e82b3056a240458588a8801b06bc15b82d880171f644b2800f001a002c2e588fb005200ac00f85490a9e007476783311ee1172e01485490eba0cd400f402b80521524007800d0016240c78f8f6b005615242e5402b8a923c7c007800d001616e427d897d005625c235ecbd9168d00ae2a4801f066a00aa014c7d912ca007c007800d001600a419a83310d7932ce391879a97671cd431a4b2d8f623c024c5c377036e0b724bcc39f0f392586076831292b317745f049558e021e224a1c4e105461d1202dc4e108d500b615183de80530034005800f0fb2259402d88fb003e00a4016869d128608740fa8f6c92a31bfc360405b80b625843da805b165a2582127c65b15e1016e006800b001e262c46187d912ca093c4aa860d00b625e45d9802b0b0225644a8840d196623fc64ac59919fe34f4790405b8eb2002c006800f192a1ebc47f402b80b600ac0148f5c992b0034005800f1316230c12789550b3231bc48e8921180622fc64a8bb30039325601580290baa3a9c7b3861c98a30f043cd4c2387622c125d9c01f0ada3b3a587c5990a312be63d48758930f1ca42fe87a092d305640ad878a92970a6c10049478ed224f65c68866926f345429b48cb86560ba213dc28704f51d6e0cc819105a909ee13d83de8d7b3dc447d450d857e14fa25ec623097a139a0cdc0a315fd05a61c582ea815b))) (q (ReplayFast.packedGroup 6 0x3e44e9858513be16641b882b50eda247469e884710a20b5c05c8cf70b0a277c04d80990a92155c2a581010212273c4eb8c7f01a60cf466b82ff137e077c4f34cf7968e06ac2c289df0b3200ac74a89e299e301fc03e807b1d5616144ef80f913a616647208cc1920e2e342e54c97971a1d9a430ccdb137d083e02a80d10136026403d80af10c203fa07cc0f9041e276c4f74b938056278c04e8099172532262ec8be08abf033419b82e8841f083c4f3855f041e32242bb8d249913347c107c4ff01f2083c03f850109f621cc2268ae2983b245c5b78c089727072c6444b5186e21da24edc579198d083e0158cf713c503e64df80f913de1a844e7857719e103e607c8edd138d03e62bc89bf01f2279c5a889f71726276c0eb86850dfe1e1c49887d5041a083c03e807b00fe1d7419d8eab075a31324edc9bf01f2279c01589e31a722d444fb82ef172601f403f8c1d0dfe1a0c34281ff003611346048561125621444ed4b938b0a277c2ea8b92983b26fc07c89e716a227dc3c3892b10a215e44edc9bf01f2279c5a889f700fa01ec03f875d06763aac49dc3ad1d7903e601589e30d2e1a644f78d39139d00ae07c89f700561ea401580f913ee2d444f38fef0056242619e875890c315b40774385834a0742047c861070900be12186c0805727bc07c89f70c9e16144ef808f12761a3c34d8cc10d3a279c4e789f3137e348c4ed8c971a861c4c61589c7088a10fc0f7831f13ae00ac60e89090aa60284483857716ea2e344e985990ede1ba42e5851b19fe0dfc0174ffd8b0a277c2ac85531726274a7fdc1ed06153fe600b80d09fef0e846564d2b8b0a34ac4ef4ff587c20f9c13e82a89fe7141c28288729fe30acc17f4b518f522d427f7c693137d3fb667687889fcb16643b34fe18baa16642998d970ecd3f3e12c825f07cd3ef612b82a883a70cb417240f981f2074c4f7869d0d1e3f3a0e9c0f903a61f444df869f1d4f3bc44e74ca7865e36020e9c0f90c9e015c4f386930d2226fc4e78333194e3ef40e98d2f8b022dca685c0a305ad32862a58ea693d7068c0e840f981f226fc65089eb01f226fc34f89cf18db16046364cbd9256300c29a49eb81f226fc04f809d13e6342c69786cb197a27aa697cd0b13e6271c1d6807d0f0601ec1e98d2f13d618f47f0878912522e343f487690d660d8c1b5822306b2272a7f0c09f013a1f4a697c0f9137e342c04f809d197b32f43a24d0b93e6193c02b80590dfa271c03d807d0f060f4c03d807d00fe16144ef86c91a8e3f546858769122e2dbc6058d2e9a170d8c1b58d7d139532f6388869313cd03e64e3809f013a01f403d807f01f21bfc65e89ef0e921d143d786c913e6342c4e183391f7a3f6e6a38fd58a1614244394d0b875a342c48e8af09f7b027404c82210346087a689c221043e068c0e94cbd81f21bfc4e3858513be0c7c60e890516de302c07c86ff13ae32f4342868303de11242838872983b16144ef87530d1e1a6c2a989e7139e2f244eb40f9938e16144ef809f013203e44f7831f183a24ac5da87530d1e1a6c2a4855313ce273c237844513ad307660e89c681f3271c1d680f90f11081636f877881f3271c1d6809d013201f44958fbd1a16270c19c8221043e06f41028d1313ae33bc07c89d29f7b16144ef807d00f601fc68bc5d51fb6275a07ccc030b0a277c04d80990a96342c2998535138610a40698b730672350c07c80fe9a27271c68589c30ada2dca685c851013a026475e81d7067a087a02fcc0300bd331e19e875c998b04cc1f04c83838a199a5c9c4fb13ad1f5e1bd82b305ad16162c287d70f6a27ba3ebc7d7198e34c23ebc7d71fa916163eb89d30ae6161244cc78b02c614d23ebcc8313e622642a4857d139e2e4c4838b8d17c62dd420587d697c70dfc4bdc5a30ed51f5e5c989110faa22642b389d70a92344c4fb8c8313e61f5c4f78905174a2dbc68b860d12f6023c49d8fbd17c61f2458187e7102a3f947f081850f12279c13f83e506520c7c6624b93913215f44e787d713de2e4c6854be386fa25ec0478907120a2e345b78ba50ed21f9c36b86d3075e278c4f5878917c61c344f34fbd913215f44e7856713ae15243eb89ef1a2e320c4f9860d011e24ec40887db030a3ef4194831f137e271c34a89db13cd3ef61be8fa11232244412c87d507cd102e2d0840b0a31226668989f70fae27bc44c8d309a5b100c28f4d179a2627dc1d887d713de3fb43c5892b18062ed468b47d7813615fc64189f30a1e344c4fb87d7013e18cc2e88bfd00fa01ec03f8eab015e0cd419e89c7137e3f1460440af8136026402a8109020e02bc0684d179726279c698854f1f7a31dc68b4b939726275c2a7875315b60ca4662cd2d138d2e4e04f80990ace33146718b93139d3fb668989f70bbe34c27f5c31f0601344e3d685850afe27bc2be89cf013e02746894b51813e02745a84fe981a62e627f3c1a706c1131e26484c6974b2ffc5b78ba49fcb25ec04783af07622baa7f1c1c505d53f864bd808f12b22bac7efc3af0e1a1e227eec92b125234f45c68c330a313f6e2818d469fb30dac3b44d3586fa0f7a641c7b30b0a320c7ec89ef0afa273c3778d349fb315fc2c247cf96de1f3a641cc830ef13f5e03e807b00fe351a7eac57313a53f3e4f38d2d93b626fa662c31f1a5a33127e6c0c501fd) (q (ReplayFast.packedGroup 6 0x14ea63ccfd9188b304c4d14bc3942e0aec50a4b939eae1d9a5bbc317064627ea5b1c177079527de05a812293e700ac0088d9493df2ec454949e383e20c2a0a5c14b0739277e2a588a10e9e10d42198857163d274e1e389d293af1ca43cc49d38e561e6a4e7ca110ebe29b24e3c02b0026005400888fe937f11b423784ab084d26ae0bb8b3492cb0a7402bc02b00ad000e16380028b9300ac09f80668b8b171403185c8926f1d3479044c5804a1312439c0391e91000e3c180028b0b259c72b408d86460232260c6f11e390fc61f884c089c713744d543ed8e3a138a19fc7230d19010e1f6804281f3094c73140af852a3a7a04fc1a512c9027623684cd08e1026e0158013002200544604099988a01fe0158011002a004c4b6407d82f20c4a03dca0f03ea2ae202cc02b1785015e0098d5880ab29fc5648ca1151d00ae03f807d00f6015c755802b00b20c9402a4059805601547e1858513be15643a9890516de03e44f9858513be027c04e807d00f601fc49b874b0e8a1e9437f89f71a2e1e1a02ac9bf13dd00ae07c89f300fe01f403d80571d5601644e7802b13c616144ef89c7062e0acc43989ef00aa15243a9890716ea21146d689d30ad6275c691840319fe16545c9807f00fa01ec02b8eab0056278c0d5866318f1015643989ef01f227cc02c89cf013e02642378055088a31f44eb405590e600ac4f18059139e2d8c04f809908e202bc4e3807f00fa01ec02b8eab062e27bc2c289df13a615643a98907108a11bc159809d013601547a18543020202e406882d9002e06ac66140af80ae0cfc057487381f227cc0158b7713c503e603f807d00f6015c755802b13c616144ef80f906f61b24439866713a606ac2cc8c7b138e2f744e14cd5923a1daa63dc0f90d9221cc4e9858513be166403f807d00f6015c75589bf13de272e1928cf8937f0164753487380b2273c0158bdb13c50c862e9853280af00ac4f18057038a31ea02bc05700b2273c01589e310e61064691405799de27bc02b89cb137e0c844e383150136026406f8fcc98f700ac4f18b93926e199a4e5c057062a00ac4f1809d0132336a430c3b31ba9015e02b8d308edf166467f405780ae31ec4e940578056278c68f8cef13de21844e38cd50ea6241457d890716ea2e4c4f9802b13c601f403d805700fe100c28e80b91a8e3f540e2866705d61dbc1c589cb04920e840d481d71ba92e4e67789ef19aa1d4c4838b7501f21b2402c89cf0056278c3328b930842274a677c059139e337619d8d8099ab01644e7802b13c616144ef8ffd13de34e44e9854b13ae0cec66a486190c215247fe8beb13dd21864308c7b8056278c02c89cf0842140427f887318ab0714334486198aa0cb44e989ef0ea6241c5ba802b13c6218401589e30cd23bfc1744c5580b2329c4e74b938056278c2c289df01f216643648b1519fd279e1bd89c3862e337202ccd0d13e634ac02c89c31251016662a89ef126e31ec3d489f7013a027c3a286ff0b0a277c691845500b232ac7cc89d6938731544f7858513be34344f98b8d18de270c5c989bf0d32279c67b89d30aae33ba67bc02b13c624dc333845519ed3a560ff868899df31544f78d0d13e62e3463789c30ed60d8c5ba8d23080633bc19d89d305ce02e42904c559a1a24dc2c2809f013a1d4462a87b70e95315649b809f013a1a5462a87449a1b00ac4f18b7713de3a5468689f69f330fec27d842498f331e416a4e958056278c5bb89ef0b0a277c2ae8937013e027403e807b00fe1a843338745137e06fc37f8b9b1d560c943a9890516de1e1c2ea8ff313ad33de27d8cf69cb30b5416e82b9018134963688b049a4700ac4f18d1f926e1992683c44d0d1133de03f850109fe113443981a30d111dbe01589e30d921b943b74cf187820c2a63fcb57179d31c6073832d061d24de01589e30d921bbc3b7c0f913e5172e2ac8c7085c316647cc8766841f3f7465540f981f2274c2c289df0b961dbc48e8bb5041e39044f7420f841e03e42c289df13a616643b7891d1a7a0b8401589e310c3071403e807b00fe3f6a170c7d100ba274c2c289df01720b8428d85571b02273a3e8c33b05c91dbe2c289df01f23f944e945cb8b0a277c10780f913a6166401589e300fa01ec03f83150b961dbc6a3836305ca07147ea45cb862a00ac4f1809d0132172c4f7832910c1172e48e8d3d062a00ac4f1858513be01f403d807f172626fc18e8c7f0a96146c05c82e9038a3f6a107c0f913a616144ef85990136026403e807b00fe3aac107831519e20c8c18b85cb137e271c48e8c7f0fa234f460180af0b02152c28d89e7139e02e4217893699e301fc03e807b1d560c944f7420f99e201fc03e807b1d5603e44e9858513be1664107854b13ae33dc66b4cf180fe01f403d8eab01f2274c2c289df0b3234f466b420f80fe01f403d8eab01f2274c2c289df0b32083c66bc91d0b95083e66b89cb19e227bc07c89d30b0a277c2cc8847180633dc4eb851b19fe02e42018fd713ae01fc03e807b1d56274c3b1858513be026c04c805700aa3f542858d07041e03fc0698ca113ee0f041ce8d8b0615341e01589e3066a271c1bd82b31a0d33de2968851108e33c44f7807f00fa01ec75580f90136026463f856d056602bc19e89bf06f60b5416b80b91cb2040266bccf113de01fc03e807b1d56) (ReplayFast.packedGroup 6 0x435e52b8abf157228a415a90d58c8637bc4aa50d39502296c5618a91157a28b456382b521a30c94867c643202143360198a5aa197022c1e54e579cae2892864c6cb1231431e1fb844ca18b2b043808abaa1870cdc17350c18aae2a1285fc03d1cc942f619283171481048e284850b010902c60588122a17714242858082a1732ad45378691157942de534855b14f542d652c8a2b126a2842859c06300ca0e6a858c37b123142be5368695157542b614d90ab847a06a2854c3c3078a004a853ca7714f242963498a00a1470a7c14b86c0a14305ec0b98592a13f0f241e38012824704fc091509d80c2092256acad514d62a342a88aa697df0ad45f740d1820a041c0a280d0a13729ec3218a789cc32b147308a10a107420c53b50998bfa164a769ced3157d425e5578701155942563d68630a0470ce4811509386720b92848cab315761a4c508508f95922a3c2ea8aa8a10b4214543508d954617545444cb199622abc3218aaca1172aac540854b152142265488aab0ede2a02843ca8d0baa2a9a567cacf156142162ea8aa0a10716645505081866e0b9283fc2b305f541f62558424a0f72c7417d507980ce120c4d750778d821b846358ea79f3e3a9a83ac17702e20d82839c29b07a541c60b880b501dd412e009904aa0df0e4437b877aa0db0e2c52d4cef837a33ba623c4f7188d41ae16187f2a0d31c8c3d05067837e2cf2832c4450d15418e3019062a0531e9481450638c02015a830c40d1a7d417e0ba83611b5e0994123496183fa0c4c4b08545136d41761e39002a0b70dc45a890599e120d226d3c0e70ace151c6d3879907922cd258bc721162d415e0f88312a0ab0f1c1e48014a09b06ac35e500d8e5a403281bc0e3062125864b083131e3a40dc826803c92c30f244b0505386f60f82828c44b1aba0ef41df807ea09f2594344504d88921a32825c011002a23da824c7490e8209b4158504790361f7a822cbe50e89410e2448fd49f633ec44915041865635a281fc0150022004c00e49e38656278a81ec68503fa0262266c4cd089940ee1588d5ea073071417450378e5a1cbc4f950359306160c082462f820a03fc09e818d0c5e1e62819c3c10f4140c615687449f531c247d447779a9a1e6c38f89f287b71ddc1ed4d0f81920b9a40cc38b17d20f6e17380c915ed0f660fa830e87ab154c2ea859907b21dac1ea8fa1120a243c5b788bf07af0f5c5e743d58baa0f541ed8d0f179d0f662cc85d5123a245c4908bb516de22fc7d08bcf07b2187233dc37b04f60f7c16a887f0412079c40c81ba83370eb433d864503352d9e1bd8869123a24ac62683e115e231bc12c8f4702662d9a817c851101a191458f502d8d8e099c0574bbf87be2efc16a502998ba4074814502b8aea3512814c77b0ef21704005419b86f60c5c1598789125624a4498884710a22e343ea82fb05fa31bc578887f05ae1d6c09b84a10335409e27f850108420074812c1bf0cd1408e0de82e4a0431df43bc901d8dea002a652c6851c2a1a2211fc23f00251496292839107263292292c2eb203a14945ca877ea03f13ec27e8a82a03b033c175438f871e0e340334ca580ce2e54652501b871a34ca80cc7a51ecd405e1988cf0924b0b9449282ea9a2b1ecc68a48dd8c7a327436588dca02b280c34e8a869f970ca450148f18f122eb4478425b84be3f2a12ac25b04a9076618e82bd03b23dca5b8cb711a39404e8098a090d2e2ab2809c68f0d3a282a7b8cab30d3a2842015c02b1ee13e9e0158fa69a2b00ac68a4f6780563d9a7cbc02b1f2d002e015800a9b2b00ac6ca4b9580562e52373c02b0dcd35ae0158d6a983f00ac60f4d5b8056356a4d9c02b1365355e0158d56935f00ac4d740138056004a008c02b0021005601580149a6700ac6994be580562f926aec02b1ab931ae0158c6a914b00ac4524c5d805631725ecc02b17b12bde0158af6961300ac5844b3f80562cfa59ac02b1669019e0158066960f00ac58346eb80561baa808cf931f41403e38d900d88861a2a805c71918561a0c2218058a0131b7c361500789fe140417481bd00793d3e0a38f4ea00b0cc47184ee3805600547714cd9805617f42ff8cd8a0071e6c4b283129f0f00ac0e58b9b0cd212cc7c34f9f80563e7a800c14f07353bd6139827105d924f649e8fd896c3186c5b08ef49fff16646a04ffd80561bac3604bb38e662eca775c02b002a3baa7f9c02b00161bbc6b649ab80560c3c34489ab0d0936be0bd8dae8b6f00ac2db85bb00cd3fbe49b87de9fb7154463b4fd7875a1e3a7eac6c50d7e0a641224fcd8056004c008801511513f0e1d0831f163d3d260158713135d3d0e01586ef1ada307a790c4d307fa122a242c01b090a091a78ec0eb062526ee0df89ba9dff1cbc3d049f782e227da753c11906bd3a7e3478a249cc70a443a24e578e02289a705c4f70c6536b670580be9ab301142354819903a206269cc3c9078e3aaa698c405126d201640287da9a5717cc5914d23831218da68fc5990baa242c2a5892b125224bc69e8c03171a22fc28c851b0a661d9c3b58687081e04d421a86d71de9345e19e8dba8947132c25140dd81ba0202686c033142d307660e876699f309841584cf79a3a304c7ec4cef83de0872673c3b30f2314fc494879099b7339c6a04cc38a963f8263ec26f06b131ee2ef878b02c6))))) (q (q (q (ReplayFast.packedGroup 6 0x3d2638986dd1e9248643a0523994f2449c8f152378b3229e2804d0a30d82027c3354f6b96121bdc7b54587852e40242c38204a46b1e9490b523398d6460a918c36b245e290415d880d123a327490b8abea45f0f241e3919f1dc52f061b58b8d10823f641a386c9178148b615d853e929f0c9c4a74fef88663fba915ca7f0a9e2a3a801ca71150a3ffc547477787821ddc80152298026005445a438da0322c2437b838d164d488e9118a64a44f457456052259a8231bc5115223955a31dc543522194a6292c63b8a46a43f0f1c3cd521d8792271a4cdd0fb227e420c4cd915ca4370f0c6ab8082a433485c2fe84f89e93018c7a452178e261e628f0ca6d234a478290ac79b233e427a909c5f90f314846547914f172e292a907c3c521520054906c01112053d262418f48a4172e5c527520981761312903c1570309481618f83ab163d480e2d98778a40317547eb51ff864a28928fec3a706ca0ad48d451fb8afa0cdc064818b1b7547e60e38066a3bf2a8c2a98a88828b05140a382e6a0d741ac3dd51c58dc2477a89ac7db16061f9c44781812389064e00282c1032644d28fbc29706b547d615a87f28cbb19742c94f35802a3cd28f9c50b120547c61b2832507bd47be52782b5144147b652f85d514c547ae4d18a16a3d30b4428e51e78b3a1b543b342758dc609d2889d1832226004a821c01b2085444e38b9112a3cb1c5c00951e3972e294a8f0cb97148d477e2418faca3bb240c2cc88fca3b71bfc3c44ea79d4e019a13ac387055e08ec0e38274a3b33abc30d8b030976187e447861ea3af24745b38c23875e308a8eac3bf077a3b8a30fcaeb09ce060430f51c99f3e47228e9c093012a0f928e8c03314a13bae0088eeaa39f002c3bf51cd911a139a8e5d12f13a215644ee51c986b60d6408c91c0a38f1b5c1be8768a38b139c31151c38bb2176c5758b030b3e0dfc3b551c18476019a662c9110faa241c5c6837f198a1daa69ac2a71a6925ee1c1897a9d032c0c0478e8115d50e16131838498472f8c6114f8b8b463e2c3b551bf89863e6a8dec37907c10a0614086ba991f28946478aaca377034c18751b994a61c0452a51b7a36e07345848d9aa36f09bc37281c50016120c7ea51b5839a2c243bf51b39a3a29228d8c0890bd610028d7c8e3125946b637785ad1e3146ae06482eca353217449583470f1225461118950a34f0dc415a8346a2f745ec56351a594da468e52e859914c546864288ebca33f17f459150f5a1ea1de28cec3bf077a004a8cdcbe9039a2c2260acc150f113b8e0088ee29eef1c5c7bb50ef8b5643ba63ecc7d039d460e24387150d7d076e3698afe834306b415b81db034145de8c1855922ed46661ad835f052e091a8cbc37b145146562ea8a70a3270e9c74e5191958e453452b518f9402077c519518d98de289a8bed0e304c645f28c5c36b14b5462652389ff14ce2e145184b2b871a2caa8c3ca390b3228ca8aed15d154946162fe916d002925f63c3870122dd02c64be80b0a30729742ae8a74a30312843b4517f8b3231128a1d1430f0d45d68ba8a68a2fb3e7c1ac517b875a29028bccc09147545de2ad8a62a2eb2adc54590b718ed45ce18f8ad6a2e30abc033516f981228fa8b6c7a91a9945ae5058701141945a61d68a3ea2cf047c1b0516589b21374346516394261a645375161875a28f28afc24306c145762cc8a7aa2b71a745065159823e17ac2c950aba156004a84ac5e92129455e52889fd0d26294a8aacca11511263e045898ea2a707f418550c19c4a297c8608a70a2a3449c53c514fa25a2a3a893d12715753e1619a830c8f571eac7c24ad5954e29ac5638ad5151a421c5e78b5718ed31166228b96a29b2e5c6098d1c970b077c5c2514b8ed60dac6378a16a2930dac1bd8a16a28f038c4f9514595822a945878a7aa2871e2c87f87012279450618a8310816b02d401e4e9d9d3a296a89fca59149e1664524513d874e294a843d087158d43ce68e90f3149d44ee52785d5149544e61928a2ca26f3f344d1904aa26b0d341a3815f021908c61a68349050608c2899d12d18dd39765258a3507423972898ca7914e229d47ed8a5ca25f38044ee512d950a1664538512b874228ca894c2bb148125b603f89b712d9449e2cc8aa2a24b1afc14c86c4a247294c4c98a3ca243004404d80130d1e22d211bc72b046e1b0208ec11d0101447e559911d8d1e2aea6cacd9503e20cc4185511b8e5e0fba88cc1c705c9445e1d68a2e9ca339441a3511586e20d32889c23f0d81444611c86c4a21f0c4c06fc0df007902c605882eaa21b2a3c55d8c7714d92f0e6758bc2a2170cb4185510995162a9487f8bce9b2b00446ca80570625441e18f90bd1429441652c83b31485440e1d38a50a2030e9c52c50ff874e295287ec5a918b143ee873876b1a822e2a87cca3b0636288a747ce8f150d43de4aa908c89bf17f439484dea1eb2c241c68d5aa1e732ac5254f0986d63c2463750f18b0e1e5c35f50ef8b5e019a875ca7b21d62a02876ca7d14ae2afc55c8a290a32190c15a8b7ca1d7255453c50e9829a053c17542e9865a0ba2784cf09068d439e5cb8a50a1cb0aec80850e39f3e0baa870c75b0cf5416e15a905aa1bf15542a78a5ca1bb12941fc84249cbb28d472e8a02a1b7295c51482b5069143665238a530d3227f2736c2b51cd9) (q (ReplayFast.packedGroup 6 0x294c07d87a925821d6451283150d79381670292592562430407d8f0b256a293c5258a5b0baa49cc5ab9220a56b03ec9588e051e16496486092b505de0cbc96192cb12be27745428aab14c62a94939842f0e024b244958cf7229a0b0c60186d10da6168c63b85370f92177c40180d8a59716648608f871fba49cc8b152c3a18229d45388a8114ba0e9c93a52b59e1643049618b0f14720aec9644f0b8dba199433390dd039a07147ea4b0f8b322e5c48e92b51a7a1b7458a8b0e9c0b4ac492c92c701f63c2c1778e04a58f4304527913f1496296c8a585d5123a300c9104e05a1820dac019833d0eba44c4963895f13422a148f78a211556298c96486dd0cce47f40d58e04a5932aac9398aa51df224a2963c5992296245c5b7891d1a7a2c3c20186650dba49cc5619243145944c68988a749e1743047858a4f1496296c5238a2f075a49d2785c03325863c2c962c6dd0cca199c86e81c9037e3f52961d0c114ea29c45408a5d225649d292cd2c324b1381621788471806203416d8c770a6e191432380bb02ca3812961c7a91bd5496692c92c18f52306a92ccbc324b244fc50b8c11257f295463792bd8c863d5a92cd2b101f60dac5e18c1116661ea4390871f0f3a1d641e5833d02e6142c2848e3501022cf40e182b10e961b2437884010b2a1db448e8851101a190c92c52bb838a2cf295cd0dd224b449404f86c4a56f1ea44845251949617542a589c9129a265c4958929125e34f46018b8d117e494467f85330ed61a1c24b843506fa2d82958ccdd25614ad648b918916de0aec9398a44a563312c95892b3949e44fc5258a5b2296175448b8b6f1de2265a958cc4b1a9e00ca785cbc306d646243b4914b0b32461c8ae8aab0742190c4068f0aa313247448b8b6f24e62b0c321880c8d7b1af484e90fd8356397a84ecd3f22953d7e86587a09a9f0cf46c04c4b8b023512101c7a916661c846088cbf0406142c2848081038a2cfc84e81a8939f10a4270846881f73d7c07d82ef127e273c3da87571ebe03ec19989cf0af6312a07dc9cf1ebe353c556857f067a03ec6254d4f939e3d7c87e857f067a03ec6a750fd939e3d7c958863b06760cf45e1853f109e03ec348918881f71ed427b8c470c6203ec238846f07ee43f2958c57f139d4a8e5058aad0d3e299a7afcf5f139d384e7158e13069134362c08a669997360466549cf9a1a1ea48cf8b33182232c49518a5915762acc90e8a4305761d3c42b8691170a273a951cd0d0f521d6419d8d0d0f521d646088cb12546266a954c3c9207d4a8e19a8bc31ead49c653b8b3914f534362819271062a4a0c6868aa912be26844ee8aa1149e2aac31d83a7067628848f7929f901a2d9a686cd0d14b22acc564908f0c76268c4958929101a37dc15d8a2b065e290a686c33b2546166419e80332552343270dce1b16cd49c63ae927115422a8c2c0869114c549c65fc92712507454494f5271a50649c452c8ab31592423c515863b255f268c6fb8928a5474a8c5248a7714e2286c15a83a70c7637bc5e752a394b62a0455a8a2d056a1664637863b1ead44c689892a2a5074a0c55d8abd22a244f48f1891716de2f3c5fc8a88a5072fe494152aba5562aca941d27114b225cc4da89f114fe2acc5648a8f211e440431d854b134624ac494892f1a7a300c4068841117e37a402a853305760b041618eaf01a610cc21a8a4317322d3c3e187c10536202c3ef83d11dda0d9c0a9834b044a1faa938d271227e16643ae91319502453c2ea89a31256300c2c09130a4e31d742c0928323da49c2956c56d198d4a0e9418ab4a5571a445364b1996320b9a954d2a3129a27245258a5b14b229442a585d51a3e452c3c38bcf123a1c341d88d3d18063ccc75a92a790e614ca950ca1d254228aa951d2a314914a9652892778d2627f28f6d1ed0d2249da951ca7f150229c4950c5d518894a7e5298abb157a4234622529d9a3e302a938d27114a14a6e25a84ad0e954a666258d4ea52f423c886529581d63992949cd5b2406002a948ca6f0d3e284a703c5811c0d2df65be8518a51f29ec5458ca115494a36550928b8d26281a669c2bb03be0c7466952898f5e41bc5849020a03b40743be4fe9873e3fa2943c1af16914a1600888b4a5071a445374ef5839a3bd4335528186763d7a93fc03d169d49f62068a6ea4530044914527b8a322f5c8f15279834600fa93bd085188947b68d191ed188949d62178c06a4e3292c5248a47149e44fc9385273a2121c0487952718baa242a937ca910e022a2a936ce57145949ae534870114dd49a684b8ab4a4cf29ec3808a808cbb022403185ab08f61972932ca6d0d322842931ca5d0d322802901c6f924050c6618c8a28a4c32c242c586ed2221482605e92089623035405d8b10a4bf16645c9505985760dac7ec83a120b149765058a0d0c8647d44fc525b89ae123292ccab7147e2e1450652578396232a92ac0c50101494e18f8a3ea4a3146c52450cb8112432a927c3c70f412d261ef83e104f205545a4524da39e120c35f524b944618ec51242679612162c133524987423d92923ca530d2a291a6e3c7291b8d49160c58632a487190c8fa52418c8a191c3de88731db214ca91fc48704cd48763ce829f24393f0e15d8fc2a47b296452182bb0fe548ee917879aa1eb1bbc87a52198a16020287ac7a521e9) (ReplayFast.packedGroup 6 0x2b362648acc8c2b024c30a4b619c022d82098ce010261448600a9120833700dc0cd4f47812a3d1a43ac03910e949d62a892749e130ad47844ead886a3ab2706c54b1c1925863978960a0bf021c82f4ecf8b363b3a8bec06522f9409e27d9026a437153463b51bf8e56486a0d0c6470341445615a9114a32714b480f4da78bde369a7cdc3412325124624891be890b022c2424afd89223e6a1fcc3f915f900ae139802aa5970ad42cc92c99eae31ba1d2c3a503021e9a953c093012a0f9a706c0bd0b36227230ac1810c2a4a9a606c5d7030218721a1c0fb159630341a192350dbe38344a689c914a6295c5248a4f1496285c52d8b410baa0c94483890516ea21145b78bff0a6649cc96482b705722f3c1d88872a5931a3c52886670cca06ac20182d51d8a33fa939c3af0e1a1e3a869c7870cf24042706c0fb181a0d0c91a86df159643440198e0d21a6288455583250ea62ed48fe50d3a1a628943478a230cce19940df84190a16230a869c3251c82241c4828911176a21144208b6f0faa32040d590d30cce49cc917d22f157949ce1928e7b06ca0ad41d389a31a3a40445d691d313322b32917c68f1569434e8fe8abd0c76199c55a4e0d94ea29c450d8a811c1a2d02868cacb12de26c455c8a7d154e2a345148ac7210e0ad41b283a7134624ac494892f1806203442088bf1942191432390db1d5e3bb47608df48687303407d834314a6295c5248a4f1496295450b8b41120e24145ba8b6f1f26296c3d2868f14a21bbc6ad87790b2a2c2467f826f1d213e4e2ea8d7e8687303407d8f9321a203ec56590d3144a25144c28a27143a190c91782ef21da28b4019926d074e17541038d1d1c2e24ac494893105820b0c60187e90faa3284299843508661ef400487ff1072222c06c8c9100e60604114834305520f8a876cb2521d948be5e192caa1db34e459450d3a1da03ec56583250ea624145b790d3074e268c87b9108a1a703ec3a98907056a434c5448ef91515434e15a901121a632c48c1c7a524b143b607d8acb157228a455f82b50c8614fc4948f9d158e1c0468e4f9d81f628a43d290cf217a3e72867c7a5245e2ca27cecab9157e190c51482b5151a14fc45191f5108621941b289ed136225bc16b8caf1cf202ec7ce90ed0b2a433c78d8ab0a19f165c15a836505ae02ec73c8caf126a06dc0d78e690fb620e43dd8ff5086618442994f9d835627b44d88403098a3e745584f9381f64b32765cb41056a3e4a606c0fb25a63b2c3538dfd0f061edc96c8c0d154e2aa4510832515ba2ed47464c0d874e433c5628a8f145630345a050cf8f0616648a592a1188a24748438bb5064a3902765c0fb25a64b549679283259a49cc4948b8d24223b2c8f792c89d970e9c86790d707aa28aa6fec6a701f62b2c96c8dfd154e2aa44af89a113ba2a8c5428a2123de0c941b58add1f0240444838645171a21146378be319020b5c2d0825d01763b2c3dc51078dba460a6fecdfd144a28a45158a2d0b321c4c8a5891d176a1a3c7208a23220e1b748c18d390f4137f696d83250ea637f44838abb108a32040d5868f17e22aca96dc2b515722b142cc8fd3213a2474201880d0c76390c55852d9959629f453f895313a229d45388a1b064a0dac5a082b51232241c5c68845108231bc76f82d505ae167412e87c90fb6202c3fd882d0326030496bc0a504614b5607d90d3259e4b4e52b8a59149e44fc5258a1718de2e3c5a052cf81f62b2c96692cf21a32a9c5518a85154a28848f790d0a5a33d5c8a552cfa19e28945148a2b144e28742cc86432296427448e84031a7a300c5da880d1f2239045e180b9062a377402292bd079234e438f84ed0c5f11ac21484d30a6e034c07f862f031a05242c952bd8f420c34390871f228d433e15a92bd064a37f455d8a8f219e2b0295ec2b515722b1455f92bd1fa54b3653e8a7914ea29c450d8a7b16820ad477c8906a59728a450e910720214b1637292b98cca4ae433352b58dca46dc33352918a1614246709279037e00f41875049996214fa265d291156903ee07d84cb196f1ebc10285ad2091132e07d92890f5e132c2d68cb70ef2355457b8147028218d42778400a4b71ebc92c44cb81f61ebc26590499bf64ad2265c7af0ef21df457b86f50a1205043ac859308020cf492d808b0996412295ac5b30b6a2c2457b877b04d64ac63a58dc509f1496690186ef183d487651d89fb0d3e28c207dc50301f53c0625486649de707147cb4edb8962199268bc5811a2d1af696286bc9d1b0e9c1b58869123a24ac1ef8fd90f120a8c3648e8c9d1715fc67e4e058afe331a07dcb4d01f51af636e86650cce437476d42038f6a3c0207dc6bd14b22aec53f8aa9151e152c07d8ac9211e44044d19275125629b44288c030a6610cc21a8e050406290a702c6bd155203ec55d8a8f159229fc2a5910124ea2c7e7788a6c840727c44da897305763bcc58f40fb81f61af47028b330f521c8438f921d0406271a702c6bd14fe2a3c55d8aa9136a25cc52c80fb0c9e28ac15a8e051592423c88089a3125624a46ff8c03101a21042cd80550c8a191c73680a91d15381635e8abb1c0a03ea910cd3d10a233fc2028b1e9c0b2964515836518222ccc6a287a915821c7c90e87590c8648f418a8843195e06ac284858116791af6702915114f22a8c9418a890a96))) (q (ReplayFast.packedGroup 6 0x294452a8a49058e1e3435e43f387e616b43d8925b040a32c21f9c74d0bd2179c2f5860d0ba20fcc3b0896713ca026c55e8abb04ee44f46228c790f1616842d18929171a210471591a70fc620d407c47618ba218342f483f3058e18ec32187610d7b222c59686bd21fe2a2c49f8a68965b440c5438a65127f1e2c5ab921a91172ad435e8ac28ec317442f485e70bd615ec321863b058e1ed43b0888b127e2cb436486dd18f22b02596c57b0f6a1d8427b8bc50e96199c0098269042e073a49fc3150c761d3455989e112c63a3449f88510337066c7b9488ba0962ad4561878d8dba2f1223cc077033e17a42e884792086294a23cc077033e17a42f385eb0ba21e345258fcd14b6292423c8b2d148e496c3488a5088f309dc4e4894d131a296461e8a47085e153490d88a11d5a228c60182b705722dd4495840b0f1635fc1d887cb15d6222c3de8479080a0fd261ec57b14b20b1c3da8bc50d921d84578891d122e20345b78bc322860ccc36e92a48f1b01dc0cf85e90ba230f43d885ad0efa0b1c3bc8273072a051c15a925b0dbe32dc675878d14be1a44543478d901e14fc40b8929243629bc935878c88a7203c29f88171252486c2294ceb8af63d0265bc2b51502499c1d38790987b01dc0cf85eb0bce17a42e882b50c1a0fcc61e8951152130f615a8ceb101e1fcc29f8817122e24a490d8fd9226e1b242298bc58f6a2e8e27b8c3c88a7268c53743f3856a27444a98a8114fe0d9462283a718f2268c2508929171a2104709419f80ee1744229874d178a26a45518a7912ce2a24529854b17460d948048abd227a268c767892b1252300c4208ca10a660d241a383f31d823bb40cf8df497472f145448a790ba22aec8938aa30a96259c637891d174621d469e8c030a6612ec6f64bc5978a190c31d82c7196e294452a925b0d7a4acc52c509d8dca212404f86c0996f2f14321863b0e9a427492d8cb719614276163909d00663c2485186bd23122b047e98aa4a1472acc55a908323d942765248a7114ea2a0401983a71e1249d452e4875858e152c2cc914b213a2e8c48e80271a7a300c43a8532978b17fc2fe87a90c8618ec5e290958e423d241488dfb095f1d242578742978b1ea40088015002623bc5e288b4a0131ea492d8cb10e26081436f90f10f35397672e8f4888a701dc2298a530ba24024821d2af157940265298a7915464b2c55d925b0ebe312c9514b13802200545894f498f521c843cd4f098b0201146e9860902f205bc6214ee78022005400988e89627004c481445380ee114c5898a5924b629643af91569cbb1b748514b1380ee114c2e882c7162600cc3af8ceba55e2b22589c07708a61ea4589925b1a8a1d642c0833d24c92c4e03b845318964aac94c875f8f5e2422229c763058e114c5258a49227e1d7c95992c68ebf17442fe85ff0f523f34390879b078e33ac95f875f178a29423afc90b148e1d7c93b44538ba20ad42298b13101a4b2c49589a3155537f63b1914f188a2a42589c2b50ba22a044a8cdef1345114e22985fd0bfe25443d487130f360ad43f992cb122e3cd457882910d921d0a4a8c7a90e261e6c4a883cb05222c4c5e2cdfb1e912c4e53b87430e9212bc3af90a492a31c4c4e9921520aa4832229c2b50ec61744163845323124844019833d162625443ae4b138ec644c43ae44538ba21ea46a28759062a114c4a89133123a21446f5833d1cb925462a482b5259622842178b1288a71d646fd833d24c50d0e137866c80ef0d0c03b80fb08a646b45584453868601dc07d8453157122de284850b11f5114e2d687b30d2229ac0c9c4f70afa18c203bc0fb157201dc3218abf0c762ac43238645158a295c1b28343056a29f44d889ed12de1b740c98453158e47f442388b70b42168c0dd48b7874e45344a88f0888a71b7407d8a570686064c56391fd108e441c15a82c7049602348218a0f08a61af4458c57d09ee2f120ddc7db0fbe1eec40d80bb05ae0b6c19181ba83271b743d687130f3e1d0435f900909ee437203bc0fb14ae2b141b282b514fa27b44b787f30e9e245c421883f0ed22e5c5f180770942144c16b82db064609743e487df1016206c0c98ee68fdf202c776407781f62b1407d8a5706ca29f454682b50fe6245c3b48b9709421b245f1880d12560d0c55c82c71bfa01dc56383a72352435a03bc365056a1fcc48b8769172e12842ca8be3108614fc45187ef11aa1d3c41f88650c1a26c44f6896f0f063e74535842f243614dc0b280d30d3222c403b84c90cfe075c45b825d1c56270c657839f2282290245bcb030f92014c409881f101623b40c28eed0db2321488a822d03c922c62f188b1116e2c0c3e583a31c553e7627b857d212937f64d889ed12de1b2c36b8abf160637f45638d1d13461c342ef8ead15d537f638987ad24621e7a1a1c0fb15723e743218abf0c76295c163834321a24a543c187631bf94b1605e859b0a353e7607d8aa714fa295c96580fb058e3e745625295958a4b145584f9d81f6295c8688acb154e29f491a8f9ca3b300e48ec4b6180462d823eec7090fb90e962a983a4a427005c94a4961878e258282fc17b20bd2f2e36f8cb48d1b1c8c9098cb317961e64301868ca59b1ecc837895d20411a3602c868d00fe0a5c36390a309523c8283dc2fd01ae035483d4e81a3a63a028ecce0123b1) (q (ReplayFast.packedGroup 6 0x245c69e8f3316de2e943dfc76f1d6a2f3c20683af0f7d185631d861512be26844ee837b179628e46198aa50a1230f428591dd048646741b08d57023e479263fc78b0f0e0e7c37f8d56987b31bc48e8d3d066a3604860889714c530ce3808c9d11ba245c1118b6f0d261e24503839f06c2047c6ca4bcb85660eb418b929e8c2b17542a5859918de247448b89211a7a300c7998b6f117e1fc475a92730c36185430e4bc5801e2d3c3a880fb14e229e453a8a770c762c3c5e28509179624a45c68af118de1b2428591dd2226090c1df916697972f3c655839f0dfe142c6ab8902978b29c453a8a33056637bc6054b4f957a2ad431d8b4e96c32a048458aab0b3222744fa89b91a7a211c844920905a92d3e5408aab0b3231bc48e8d3d101a4224159840d165b29147788a6e801f1d4407d916d0f52467c00785d10bfe46144e3801101362c4c009903f116a47744858c4b1dcd003e3d4916d0f3a0f14755800f138d2b5629984330f8222243ef84770d9e1ac24c7c37b131e2a9456a8d7e931f1664637890b122e263c5b79272961f29d49338a7b06f632ac56acc131939277e5408aab159229144cf859905662e4a4c7c5990a961754756898f056e0ae43dfc5d50a961664637891d124234f460188bf1bd21dbc5cf8efb1c021efc30f498f8fe6385c48b918c927f2a3c5548abb14fe290c4b989b513e2423c1d683170566277a47dc9c70022026c589801500263cd481f8f65116a011c431929c91171224121808088a729c453a8a7f14662a046058c1318dd003e3d4916d0f3a304485483c51962004400a800f116a23bc8ee86cb17250d2e15d8df0844b16645ba8b8d18661dba07dc0fb154e01dc5148a5715722a3453e8453210e089431d86430d7a2ac455f92b5158908965148a8d158e421c55c8a7d15960e9c56a89a3125224ac6018533154e328449788bf1d5e24c43ea8d3d0f622b1411286ef0cce3fcc8da42258866210453e89b113da25bc5588de90a7e0b0c16087bb0f821f6c40483671dda0d2c126822507c60604439445381f62a9c03b8a2914ae2ae45468a7d08a618ec3218ab1157e4ad456285990a162e5c284891d11f634f40e28e5f0edd114e07d80771452114c562878d8f4a41bc5848761a03a32d2229c07701f629f452b8acb151a2a9c51489b112de1d8c3d88599172e17442e9891d1a7a20343b7851b05860b0415d8403017229042298ab1065a390c58c8ef31dea42cc1cd90010282048c20044538b322e5c49088bf123a34f448b8de9081a102483587f5111a139c3118183017d067e360809f0ccd03ee03b819f144a2a2453c8aa30a96294c07d85d12512449c55d9283172e17f42ff87a90ec249ec48e8921124632fc51e8d3d180622fc3ea8a0b0742146c299861b063a34d422c8499046f12ec5b0419f833e01dc31d8643046e285c5288a5508a60cbc6c08f0a846f067c03b82368d7b152c32386450c760dac2cc876b123a248469e8c03117e1dbc5cf851b24363bec29a861b0146126443d42378c7603ec2e886bd131e352c3c69289046e222c587893f065e3cb47798f8704012c3e6fe8a8e927f18ec44586430e9a24fc5cd8b0f155628e46698a06961f3e6c2a58b0f12e627c44da8ac9148628444d18ead063a40bc495493f8d921b745608c791585222e5598ab522fe2a823c6ca1b0f1a496c92546bd8c8603ec2fe85ff2582492c5138e5d1d55067e07d85d100ee067c5518a791512294c51286bd131e2af46a589a3125624a46018ca101a62e649168a3c8d7b29e45518a5301f617445448a250f622aec3d18c1a833f03ec03b819f142e114c1978a4b1492293c2a5928914b244fc35e898f14b6352c5cc80d3194221d445146bd8bfa17fc35e8fcc88a728bc5258a49149e03ec9448a59227e114c52d83ad24ea4942229c5fd0bfe1ea484a8fcc833f01dc229819e90eb2dd45c68c9f16311ec62a58599172e24744908d3d1806203445f8b9f0ede146c77d8e1f05860b047578dac88f31fd405f445381f6174423c845325121ebc51691eb006624ac7dc8bc31019114e4c78d4b0ba21e342298b9901a61ec45478aa91592440463f80548f632e640698f2d065e37f46c090c10a6a228c5c691e10d221d748518ef301e2495c10044538ba233747cd8453151e2aa4564927514d9114e6fe8453057629148c38c448f1b28b45108a2b0b324a8223cc0fb0ba217f42ff8479251225144e08985143a28847558f490d7a0e7c5e18a1513be0c743af89f888f303ec2ff85fd258211e23b0c6bd13e6015c5a746bd878e3d2223cca211d5628ac7a485991a722f0c968419f80ee286c0cf823781f608dc1978d81258508de54085d1134624ac4288a33170a280478492c2833f1ea465f8c4b24c501de0cf8077046e17a452b8a7d1572174423c863b0c8a191c55891ad158e0e9c1b282b5136227b44b78ac518f231144d184a10b4624ac4948847171a210471581ba88f34abc5634237833e2ae423c8643157e18ec5588a5714fa2a3403b85d1058e434466c86bd0dca08dc5848bca8d7b2a9c43a8ac48b0f2bec5ff8fbf1d7a14cc0f0887288f3067c53e8aa7151a295c03b8ab9058e43449658ac519b20ad44d889ed12de174439087a52476290485e83a113bd0fce2c38b16833f01dc2e8819f0bd6179c2f4847907e6294c7e6863b0c86) (ReplayFast.packedGroup 6 0x22420042f381ee0e2c1978ef305ca466c5ca81191b5103de372919b0ccd003e3a880fb01ee003c07ed16d0f52467c6ad903e801f03dc50e8a89001e2a4458e914f151e31bc1bd891d108e03f437f926f1c861b746d8866715ce10940d58ef1138628d207eca8f14e22a148a78c6f123a34f448b8b6f133227544ab87870f12176c2ec83ad075e142c5758a3501fa3bc475a8a5f0a12146400e8405031e1ef207ecef1218103de007875101f6332c1798a2508ba35148b687a90eb2467c07b80fd013617fc1e28d7488bb2a8c2a58abd08ba496c55d915118de245c5b78ba5179e0a2c2c8445d957a2a8c92d8abb22a230ca179c00f0ea203ec17986ff08ba19f4555916d0f522ccc8cf85ff1e6919f637f8701154a1b748838f770d7e1b044458f34898f467c4e3445d8ea203ec00782f324b61bfc665845d098e36543ec867d0ba22cca33ec2b306f616642a583170dfe33544288c030a6619f417d839f0f521e6a3eccb330bfa17fc8b6870b80ae27cc5858f64898f1bfc8b687a91666467c2ff89c688bb332c3a880fb001e0bcc92d845d0e1628b41bd84c71fa6247469e88470ede43f44e144c793ea26e42cc854b187a24744908d3d180622fc3b78eb5098e30342018e43165a2b0c217870519a214da385c6ff0e161c342c88e570dba441c7bb86bf0d82222c75545918baa16642a58c6f123a245c4908d3d18062dbc45f8eb51df632846048c0d1c02334222ec75101f6003c179925b0dfe2b2486286dd220e3ddc35f86c11116271a179c2f312562474665800f08ba28843a880fb0b2237c4555459193ba26844af875101f61f643c48959073e0ebc575925b1552142c6378af117c612843648b030da6142455288fd1f5a16448af47bf9e76091a22ec75101f61efc6ca875101f6003c3df8ceb08ba0bcc48e8ccb1fa637b23dfc2f312561efc22e82f312562c346558f44987b3f4c5644b0d99960bcc495891d163a2c344958cab16592c7692d800e88bb0bcc495875101f611746ca87bf995628b222ec00f05e624ac48e88bd19961efc95b925b08b92c367e98df488bb2c747ed8b0d08b92c767e9908e88bb152c58e85990ede117430d4b1d8f0e2b223dfc2f3123a003c3a880fb187a003c179892b163a1efc6a78a30963b480458e4df59592423c7eb4c3d99d6353c53691a518dd2c766a78a6e85e7332c0078b1d05e62884516854b24b628ac2cc820e85e72c74665800f05e637d40078c3d199537d64288df512be26844ee8aab140e066c34c8a391de2298a6fac37b1a7a16643b784031c861dac48b8b6f1956284c56186990c8629bc4068ef105662912179cb1d1996003c1798c3d987a496c5544c3d9a7a152c5cf8c3c85e72144179895f13422774555819b14721efe199875d0b024a42179cd3d0ede100c6a78e431a7a1dbc2cc854b06f6234c601876b122e2dbc65589f514de2b0c21784050c8614dc3df867f01a629140eb82f2963b332c007875101f633ac95b8ded163a37c68b687a9233e356c79a4ded94221a646258a6c963b34f43b784030f52467c6f647bf980614cc2e9853702ca34f475a8efb173e234c1598317163a48843df867e987b496c6018851187937b633486651c7624545f290a902320d820cdc2b3062e066c5e54c3d93e22b2484792970a663bc421a8433187a290a6cad16d0f52467c7558d5b8bfe345e1e2879c99971d4407d800f199629e2675c7a31ab6480c1c74cd38a92331a665ca1b196e332c37f92670dba441c7bb86bf0d822c4c445c50b1115332e53a8cb71502496c53f8cab199628047e28a330d323bc452e4ccba4b629fc65b8a81195624a45c68af10d9214242858667037e240a65bd16d0f52467c4c78b130bfe1e7265ac1810c4130f615983ad062e41ea619cc6f182632aa5e2c3c5166d2d3e58f8b3724522b5656a81211f6d2cde08f915f161d2c7e1e190a9078a00549424b0f8a12486256ac72b048246fc24486c6931f0f0c907493fa412270a3dfc3a92481003e3a880fb001e18563d78f6b1ecd003e3a880fb001e18543df89c1128a289450e8a1b1442288c5158a2d1a3e32ac6198e568f7f185400787bf156629fc5548a8f211e3b3c55d863b0a9627c44da8973159212e43a880fb127e2c7c2cb850b193e431456087871c2e24ac49482b70572300c3f48ad48f7f003c5a78bc5001e2d3c30a8b0f0f7e2a8484290830a9631bc48e8d3d18061dbc9118533080613b42c0842908d11efe25c80890ea203ec3df8aa312be26844ee863b179628e461e850b193e263c5528701166e1a442398a630d26281c2e885950b26364408c818d1a2d327e24387150a122cec04247bf8b32152c637891d122e34f47998b6f0f7d2c3e0078b4f0c2a1d4407d8a7914ee2c3c619c4870e2a230e59d81228c2b003c3a880fb0c2a27044a28a25143a286c5108a23145628b468f8bcf19560e7c37f8e570a16355c28488c28c2b003c30a8ab315522a3c8478abb0c762b243a880fb127e142c619892b1f262b0463f850911fd30ce2858c0300aa034c28488ff233a3e1258fd08f151e242c58f4615801e2d3c30a8bc592ae27544cc8a89150e18ec5e58a35066a332a30acbc5001e2d3c30a8aa1210a420c2a58c6f123a248469e8c03117e1dbc91185330c36100c2c089ce8c2b1d4407d8615154645442a58c6f123a)))) (q (q (ReplayFast.packedGroup 6 0x3cec1ad8361034e1a242268e8d00c6053c2004e8d99ba0e7272fc50b001e142401f4e5d87fa010201fc03f00821a224b6c015002601044b6445388a6286a4b6d04f12d9395e34281f9034e459c03f4c0594e229d45408a330baa301270ec3331ad1301660292009c272a1c55a90850a65259634489650d0537f62268dfd1679380634284db0d1137f693c86889beb164c20084a51e0137c69358a669bdb190c3594dbd88fe12da6d9c2b31bdd0d4e7cf8353005636f26d4c78b18261da26cac3ad1b9935d6158826104d60d62675c01b1c75003e5a6800e99b700ac3334ccb92d20f8265ec66904e2199265bd26714f12c164b589ad13d22c12653c963134a27845824c9f855a07c410f4c93a4722aea586c599161932468fb835e987b28047e28a1a98731d2c3a082930561003e281800e98671b2c51340ed81da27ca5a9c76b0ed2489c3659082963f0ab410f4b0f9126139a586c76718de46343658a2292fb25f48b0878a9217075c0d5821a91fb290c6378a1491ef0eb417e48e9862e0c744fc488b862e324a43cc3bd077e015c187427384e60e723f6c0e718711c0e01e803f061d124620d866481fb38743b54043997a35fa007c75101f6010c07e800e803b2c34587903e801f010c5428a8914e2003c548801d151649bc2488a8f0e062a1c7ff89170d222dbc52f8789075a329c51a4703808629c42488a8f229e2a4400e8a8b1512190c542899913aa255c00782c7111628d41d68955125624a469e885111a62e342868fe50ed62f8c36886d306c61f7c3fc87031406077c0ec8bb90f820fac05f851e8e07072c8494491a512003a179cd3d101a146415f82bd1f650076021875101f6003c47d85090a160072021c2f30086429c02182f30ea203ec248916d0f52467c6ad809b24521a4c775449180860bcc007928911d21d4407d83410e0642442488aad157a2adc47b8a3c89234a3419d84908e07003c94488e900860bcc3a880fb06820cbc3818aa3157a2aec8a8854b19211c0e197870305de4a2c3818cb1058e152c3f6890b0b32497c3b38875123a228c69e8efb173e1dbc28d84090172029c49c818f05891c0e550854b163d010e179800f251223a465888fd0e0629e44a989d114ea29dc540926714f629fc2ea8cab0d96336c49589290b3a167c4648b8d0fd21a443b491c724e20d8c3ef909310f206ac021866091fb1ea465f4703987a0bcc007928911d21c0c5568abd156e28f455d88f7a2a242343658c1c8e07003c94488e9187a0ce4179875101f60d04248895f134227745508aab154a28e455483ad0e021b2c3c490d512520afc15e8b8d0ece1da45f191c70b420d8c3ef850b20461f041f488f6892332c42a58b1f11fa327c2cc925f10ea1d9c45188bb1252247448f8efb1a7a238c5cf8de90ede146c20480a7186627d45618a45181a0af43e0888909222ce438187050fd5124623b849116a5327e2a589731592423c4da8ac11486302c8628ead1c2e24ac4948d3d18061fa46f485330d6210cc23b8937111123f62a58b1f0fda327c4cf86cb0b32175447e916e993f152c4b98ac9211e27c44da8ac11816385c36786cd125624a44978c03117e14cc7578fee987b003c19c92891f722dcc3d48549187a2a8c55e8abb22a2324643a88a3125232847f48bce987b003c17988e925120ce47dc87a916e6152458f8c3d0d2236045314c3d8ea203ec1a0800f05e623a4944833905de3ee43d48b730a921fb465882c71216166443a89291866360485c4c339fc219d4655490b92e62b2484789b51582431470b8f93125624a460187e9194214cc35980ab0866067416247ed963e1fb455286cb15511fb658f8cb1058e1fb44cf86cb0daa1b5c2cc85d512d627a443a890b1a3e228c45d927323b214ca3f6c9731592423c4f88ac1218a3ab43c38e170d9e1b344958929125e300c3f488bf194214cc75780ab08661f7c3ed87ed110a06746484b1f95422ad455992690b3223f465549139542244c5594b0b857e1f02474c2f30ea203ec007928911f62c2c56a8cb70f5230443898509233e1e6c2e885ff163e00444e3809b23ba242c62588e891f7090c47d90770e2a004c08f835f238a3e7a596c2b10e892c761df80e917312c2e285875101f6003c585928905e62c7247dc717048241da47bc8f70106021447d4b1d8a12327c47b808311f7020447d4b0d95aa004c8548b369617142c284803f24fd0bce00792c105e523fe3788d6c88bb01840e68b3e880b3e7c033811923310bce007840511161d4407d833b0fb23bcc37882f314f229d45408a7b1466302c49588d308ba19b40e58cdd231e29742178bb888bb106c8f942f38ea203ec00787d90de20cec77982f3157a117433681cb19ba458a22ec41b0a1623da179c75101f6003c3ec86f106763bcc44582f308b923f643a892888bb199420d841f0a16430448088ff11fa477422e4ae79f4e1bc46d9488b865e3bcc19787710a163994284803c880b1d4407d800f080a390c36e8f770cce071444591c90a1248641e9488b883e106c28588fd120223dc47488c1075a49d23ecc33b0cf91dc619c8f868cfb3e7c7d382e7039a0324033445d9fba302a202c32f0a16142436e8ef3173642fa179d293071633ac07b82f3080a1dc48cd87d0880b0e2c5f48b950df21bec08c8ea7174236a411e83d302f6) (q (ReplayFast.packedGroup 6 0x20c7cf85891c6a1bc420d8dbc831b0f0c14a828d19e208640c64237920e24144878b75171a2ffc45f917521a214cc88685990ede1d9c30d851b205e11643698236913713f44db911283e317e44db84fd159617440f880fb1ae6226c8578fef1e96469491391270b3210bc32191ef1141226e39085fd0f4a12bc1488b1683e326dc2fc85d109fa444c59581f1154e2a3455c8a6b158a465c90d85991b2e1daa0f8c5f9136e3d2c27e85f9136e444c565889b1c8e3e840f88ad09137226c27e8b2b0ba217e44db91131596241c4828bff191e43427a5ca890d2a297a647c5f90ba20894886489b936e3d2c27e8b2b136e17442fc91131136404c0f8c1f1202d226e5658c8f15a246948a791272146226c90d4b2b87862cac80c511394fa35ce6b98a78a193241c4828b8d17fe14cc9084e5594fa29ec53b90c914fd2d8672a8a08936f26dc630850b16c126de2fc85ff0bfa26dc85d50fd94ee43c634e8a00831b260c2c18fd1031a04f40a3835a9d37214460182fb1d3614ca72fce5f149d435e7348b030933126430d4b2f8c7a47d2595cb090b122caa2c7c58f165e42ea868caa314ea298c90d8a84a18b2c0c1d18ed8a147428c3a950bf85460f9a85cc73d051a1b0285ac2690e8942963478a22a1472b3c34791de8437011410d509597ca2f6a0fbc1f70541424e1e381f7062542461988045193d422e0228fbaa0ef42f45688a289f032aec5128f8114a5413e1e39056a0871a5c775502f893a125c30d502394b247d4515501d958218f45594bc5978a3b8a804c69b155940067b586950d2e1b745cd89fe9fe70cb41864221855e071c1104fefa15e452c48e8bb50ea647fc34a83251431350655b8d411559323e5688753120e2e347f78c8f244a29a43488aae9fdf3dac55d4fe9930603fa7f2c69514313dae3478f6a9fc31c841e187a09faf1a3c9144fb78d1e2aba7afcf5f1f4d3ece3478ab69f4f2ab47b5c69514c93d7e347869b14cd3d2e5358ab90d222ac2647cc8f156d3d16157822104e21d127a0c68f15653c2e19b8f869e131e8439689129e03327452a4e8d908a2e3487d90b515653a0634e89fc9cbf23e451c4e57957e2ac43658ac49bfb1a6c34e89fe9b9710fc2344dc983060f82396c72d1ebd362e38c8b329183190c28588c09a5f17f42ff80149a0f49247e64ced8af22ff266bc699148d2ede17e8bb720a5310e22689648f572cf471d81cf00ca1092199c1f506661e8e4d58d6880bb003c02e8c43011217fc1e2811f1ab641a43d587a3199a006c1ad83610a0610040d38cdd1a0d333608f83c50c29310e02e800f0f5245b48cf8c3d8e3201fa4dbc01b0026113439789b6980b33742264b618e5e020c21f8682828b05140c64b0d87863bfa4efc72d088e1a0a49fc85111151efe5848dca8c2b021c3df45fb98c2004a02fcced0f0d017602e85d1001e18542298e5f0036318400985eb0bf6047c0bd81791b5e0d848af8e57079e0d8c0d281a70dfe1a24214844d19ba017c5408a911556422c56489df044a228c299405f8f0e24a45c6805f16a633ec3b4405f96c2017a47dc53314691efe3df836091bb0a4c14786848fa30a5414c868488a7136426e868285a3232433082d1101901765a6805c870f08ec37186c086a7069c342405d801e017472f8c6106a6022470081fb07a50d4e229800f1cbe318400d861500ba0e7c489919d023e140c47d88dd089a34bc3e883511f3e0e1c1a984f3056224fc3408744927f06a416f8d808fa30d7c0d287d08b9f23fc6fa81c50b9e053487148dd858e063c1a0868315c61a2437f81a3034e0d7c1b18f9f0712123c59f893f15022aac4bb89b9211629145618a1315922ad44cf8599063a1da431e88dd123a248c17987d510622d0c1ef493f8f1224ac494892f1262300c5c688bf0faa2d4c8478aa9151e25cc4f889b514fe290c508805516c23abc299831d07be035415282a71d021f6c21887ba91f7397c02e919d0c2a003c489850302da05dc08f845300360e7c200835f034a069c34486850852113437f8c4311f6277c746878912522e3447e893f16c22c3461e4b61999a29fa49fc9df00be2c3460248fb8cce1ccc6c544019b961004474c0631b91114e72f8615001e01741cf88fb0e22350c12189b31bfa1a1421486c1023246740eb81ef0d921b741af83630a06114c5408aab145a29145648ab511d20acc2cc8b6119ad114e7808453127e15243ae8315199a1d9c6d4891d124621443ea8f4b1de93336554854b151d24fe66687671b5224748428d3d108e214428d85191dea17544ea8999146a24fc50e4ef59dea28e2666cccd151d3c068a78f01155229fc2a58ccc9e031da46d49187123a21442ea8ef59d7a2882666d08f148628ac2998ccd1d793a3651c8a07155228847e2878893bf28b45618ab50c7a277a6fec4870e4a2cea47eca43230e23f26c5c01b002e37ec6fe4d5f8a12142c01f491392ca016459a868484e71ac48d7878880bb140c30a850b001e3a34044808b0e36380404c8683088e021493c8d5703de07ec0d38d8b06c204641b184291aea357c3648be504e6132c860805f16a6247448b8d3d16de3a9c48980b900b93a9e5388a75181628ca489d0c11226146c28e840d2349017e8478aa9151e290c02f85329227244c5434e8d8c2a003c72f801b18c2395c0098711023e) (ReplayFast.packedGroup 6 0x19a56bc5d71f2921f6043805b1dfe2c3439783c71e111ec64838905171a266c80e923c8bfb29fc5248a3306d60c7c56d82bb1caa2f0448345f980b61c8458d43f380b634a21a2cd8f141d0cfe1b383df049a0d12098c7e10ff63904483884516ea01442cb8c7510fa02fc0c88c8080b713f42fe85ff0262016c61e800e80b717fc2fe8131002634bc0088863008e00c479a85f9207e13f458985d119b20cfc04d83f3138e477402d870b1f9a1af635e8ad70f61016e27e805b162521ee15e902f10f5016e04d854b00260044020803b15b6241c482890f16ea2ffc45f876f2436186c201805b1dcd0fce09885fd0bfe0cfc04d8cd9002634bc0088863008e00c479a85f9207e13f458985d107e60bbc3858fcd0f1a3aac56bc2b50a963b3c5a0832506ca241c482890f12220e945ba884517fe22fc3ea82d71e2614cc05d843519a203641d187ff10fe435a56aceab16fe3baa1f9c4fd0bfa17fc58985f9207e152c0098d2f0022218c02385d11eca1e34755831b0ea624145ff8533086a10cc27e8b130a963d943c68eab06361d4c4828afb056641ec68390f51fad0cfe09885fd0bfe30f20c6c54b063e31cc56d8c75120e24144878bb516ea2e345ff88bf1aca1dbc3b58ed50c3602fc24b837d1c0504c6098818d1e9108de01a8cd0831b13f400785ff0bfa244a098c4fd0bf22b2c11b833f0ba204c456a80fb0ae20f1c0c68a89229e2a3c6398a1d0d2e278c501418d89fa17e45658237067e17440988ad501f62b5c2b883c705de09dc58783f3031a1d4c34a8697064a2d248008a1896933fbc80b86bd2045063627e85d10bf209dc0988ad5159608dc07d833f0ae20bbc56b83c7161e0fcc4838905031a2e345ff8f1301a61a5c5a48e7f05de405a5a4d04f140d0fce52783f30d1e2d0434b8a51142e2fcc4fe43f3949e44fc4e4898d120e241448790c916ea2ffc45f84350a363c4c60683f2961f2b2c6498abb22a224746398d3d18062ed4512851b1e261d4c7a5832d13c602e4069903495af13f42e885f902622b5407d857114f21a5434b8d7314b915c635385890ae219ce9088faf146915c613b872b136e118c01c8435086615c43a986970ce60c945689023200115c64838905121e2dd45c68afb117e2e7c8e5857088c74324299875311461a5434b831f171a47842319016936f324c485cfaf14791cae527898d1392294c52c913f145e2b6c483890f21922dd445f8435085e1dbc606861b0f9640bc587458994e229fc5248a3306d644ac18f8adb05763314483890512222e344208afb17fe1f547158347069237540cb8ec1169115c67e184af9486118e8c38b96867f0cfc09843f39daa334211bc4fd0bf22b2c098872b15aa174419f83f3154e29f452b8ac50b322e5c48b8e6b046d0fce0988d4308520cfc1f6872b15aa17e42e884fd21921d4c18f868503fa2b5a19fc72b0f4a0fca11bcbff15f62a345208533074210a419f911b03ae388450741db863e3752098c5fd09fa1c84098800f1e921ea414d82910eae1a2c257846318ad04c62fc84fd159626dc098823701f6076c2b89211123a2ed43a98adb065228d48488a028ae3292c54487210f4a1e3490f8a1d15a228d43a983a1120e241434b884515f649740228c811d7a0ab448541db936e17e427e823701f604c456585d10ae216241638dbd03b63e847a58697063e408c7f790170c861af452a50239f420c7c7f790170f6227f48488a2ea02f28448488a429fdf281c8488a389e970c7c1948a3d2122282a0edc2c7120e241448790c9171a2ffc45f8c931e26472c0ed8aa514aa2b0435e87b083b710cc21a8b75173e00e45c682770c8614fc05581db1e9616643b7876b205e16647578c0d0fce0df43ed4f4b81a648f41e38ff283b7293c554920b1fb20b045f185a103b536f64a989d1132a29d453d909b14f2292453f81f10ea62b6c1948a331ae7424450041f1920e24145da8b8d17fe35947ec86d30da21f6c29f853305860b040f8458989fa15c44db85f9046e03ec0988acb0ba208642c48c8f920e24145c68c93191e2a945138fd31581323e32190231ae6161e2cc914a8ae326dc2fc84fd046e03ec565872104ee17443d2878d191e487c5688753120a15c45ff896b13d22adc52a8a27147e3c4c1d080d50b0d15c627e85d10e4217e456589b7046e03ec3d2878d191e17fc2fe8907120a243c45f91cb1a82190c6b9857117fe14cc21984351e26034c77d8b75173e2bec6de8a171f86417450a4dbd8c8647d46cbc68f14a135ce51091f5149d35064838a2514a60ad492c9048991f29d453c8a1b1682243c45f868f14ee15c671b86ef09c215c43bc4be78d1e2a1a595d1271a81226e53c858f8d1e29da2c4ce471f42424456842378786163a10cc95313a2265453a8a7b213629e450d8a7f06f60c945a08919120a2ed436986d117fe35943ed87f30a660ae415b81f188661eea098c9b709fa17e409880fb1e9613f42e885f9136e07c43c6813101f635cc7af818d1f420c5477990ba831b241c4828b8d17fe47846498fdb21a104c627e81f10f1a26dc2fc8acb04ee174444d818d12de26c45538a8d157229ac56285992436228c6018b8d117a1dac606837d026106364db85f91e96226c0f883c309fa1e342fc89b7159617fc2fe85d11ebe08dc7d083151de606345f3835906c2))) (q (ReplayFast.packedGroup 6 0x1b2436887df0fb6200410c903f09721c7c2e787e70752078c06d83008b9f060464589430c45086608f83c506b506361f984fd15960e3410c818d0b9e290c51c918718e6285411289070d6b1d4c78591728b9f13f4565838d07e608640c6831f0d6a1ec42e747bf8b321f323d8c31f1f42089448345cf9f42241c5ba84fd154a34c42e785090246071459e866911fe100c77e90e28b9f04c402d84fd1e6a333408f801b038a173c59e46b5863e3e844828afb0682016c5608abb0f621a5c50887bf073e048c0c786b503c63af47858a2a8d6b193c18f8fa1120a2ffc62189f115521a5443d86971422190c56b8321120e2dd45cf89110faa2bec3f48aeb0fee20bc42d8e690a3a2bf412d89df1e161ad451586771d7921ee321831f1f42241c5ba8b9f121e22fc4828afb121a235463a85190fee078c382867f06020bec219853101aa21ea3fbc31f1f42241c5ba89110faa3e344828bff15ae0c8457587f71215277e5a1825107bd242e7d089072022143415980be8f6304c402d89c7199a047c1e2836106b637d40d28cda831b242c0c6872d8d1e28ea0c6c90b196213f418f8fa1120e24344828b75171a235457d8bff173e310c3d886950d1e2abc55089e121061dac0c68be30ece0df439648fd9f1a39fa3d8cf411215086627e805b14f228cc18f8b1b0d2e1a545008a5d0f621efc1cf82191e16286a10cca7f14ea0b1c1bd8f5304311efe38f87a08f6304c402d84fd131e2c4c666811f1e760d6c2e787bf1be91e363b58767181a0df4692472d8da21f7c0f183a90e0a36f21f9c4fd071a2b2c098805b07e61cb433987190f420e7c5a2872b0f1a23f448387b1171a08946fa8595241523f63a98d5f0d0a07bc8b9478d94b2290c18f82bb1f42241457d8c2887e713f41c68acb0262016c38c87a1078a0fcc5388a85229e2a3c51a8a8b207e2b6c4838c73171a28747ff8a8708d7026476043f380b61c643d083c5073e13f41c68acb02621e3403f89df08d6026434283f303ae2b447d08907120a2bec6a08b8d073e35cc83f88fc88d704c438c805b0f420f1403f8f0916fe2a9451f8aaf15b61a7434d8907141a29a45ba8045088613b423584030edd2dfe098871900b61e841e2807f1dfe28ec34e89fb16fe3e0a77fc13100b61e841e2807f09720e7c18f8adb198a241c482891116ea2e3457d8bff0faa2e7c8e98eff0b323ffc56b876b1f2231cc3b3837d0da21f2465387fb017e035415f8f289dff2a8434e8eff140d3c267b88eff96fe048a760c9df07e539fe5c68b751bd21ba420487c90fbe1fec49b82fd01aa02fa6b9c22514410fce27e83f29a83075c5218ebd14563c2c95d81fe8f1b016c38c87a1078a0e7c27e81311466263c56d890515f61e3453b869d0d36280452e812303de40323c6c71909fa026434289df03ae3af450d83f3967a07146af438d80b635cc8678d730262016c1f9838d16522c9495443f396522c941e4909f20aa0044477438d87e635cc02d8b25071a190c02d81311a8239fc3c690ed16520f247658fcc9cff3cd41e48b289a830f04594438d80b62a8c1c687a50f1a43b46a08b409bab098c1234d7387e613f46b9838d01f535ce1f98d73156e460c7db4d7387e635cc544918317cd35ce1f984fd159635cc1c68e7f1baa28f274ccad11d3139fe6b98e7f1bab3754321878d1d332f0c8084e7f8f4a1e3418f8d411f4138865518a4f1c07190c15d831f202137563c68ad09b7b19fc17d8433126d35ce27e909b14660c7c3c68a1b0ea624141c691f514910c8621a83209acb072c8404d31954628e451086431a5f0acc8084d0780ae442a66cc0e31fe5310e01c80350a6e266261ec7e70f7603540144b2f802200540098fcd24523aac59788ee983302e40b44b7f83de3802577c01518851cbe535840d156117e653a8aef154104c627e8131001e1cbc02d8b32826317e40988e9896571564586caa310fb1a3c5504805949215645274673959619ca395c95313a229fc5248a7b14660dac56d82bb063e241c4828cc51232210457d86d10da60d2440282fc8bf313f402d8131161a17e42818acb0e42493c339413180b613f4296887d02623f8407d4405838a10122b8cac5157e190c2cc89ed136225bc5588e571ffe497c48e82bf057a300c1798ad70fd621cc19041318a5a21f427e85f91596016c586857116561c8492789b70262118c2cc872b18322dfa58ac76f0dba2c525bfc753062a2b447c391728e571c8492789b70a5a09dc4a6898d139228bc3958adb0ba6175c48387eb16ea1dbc2018b7f1c8629525bfcadb120e2dd43b785990c8606346988ef888c7293c51c82bb15b60e844838ef917822a92098c52d04ee27c44b989b51552296452182bb063e0e847d08907120a24445ba884115f62ffc3ea856905fa2b5c7c681e101aa21cc23185d30fce1f84098880b0fb60cfe776833e965714b44a989d1132a29d453c8a7f14921c84927912b14662b6c1b5831f1ea6162432181f08ae321f402d8b0d0a5a13f42fc8acb16561c849278b490ae226dc7a0868f14a22a8451d836b063e0e847a94b498f62242c3478753063e28ea595c87d163713f444d4b0f863e3d4a586c05b1fc1063656d890f117e241c5c68b75063e063480885d30bae0afc15e8aeb0f7a1dac5f1840706fa44d2485c90b16562aea0e4cb3f0392) (q (ReplayFast.packedGroup 6 0x2bec5ff87d5173e12bc621832115ae0aec1d0856923a63e3417e81e303c22bac06a8807067e3a820edca7514fe16245248a3322560dac587407f89fa0bc400e8123159604c402d90690e4601fc1cf850916c605b42fe86731a861a1422681d7080a0b1c23581db0ea60c548b981ef24aa363a0edc907120a2e3457d81db095d11ae527894d131a272452c913f145e294456d831f120e24144888c7516ea2bec3ea88fd0edd10165e18ad10ea6241c4828b8d15f63c9c77a82fb0b322e5c5174401834e07fa058c0b121310fce91f86c7015e1a121c6d0690e460f2403f424984ce428200ec123026200741248bc4803b048c09883f3071a092400e43f385de0f044c38b370e150e360918249071a0f1427e82f10262048c56589c71eca004400a80131e6a47741e289c709fa263c56d890716ea1dbc201831f073e24443ea8f8d120a2bec63a8011002600544318031008e1efc73f8e43169d0e3602d8d0302450926394824885e3016c91a81228493121c461422d8d2e280a114c6971401086618d8d2e83e31f7c3ed87c1187a0354794418d821a0d32091c38d0262016c27e818d03e22ae407d8123148240cc38f8ee3045a047c2008218824713f456581f1031a29f4098838d154e2a3409188a315720c8455f864301f6234445d884f158a16644f689b112de08a451482490c9e0bc448e8d3d0a32100c22e86650cd21bc420242f18c8616643b5876717c61e341be86d10752078c3828b030cfe223c46c842f09ce1a9430d831d0a620c02124cabf0c862b142cc89b112de2ac42b88fff0e0a247448f8d3d05e6238c28c888915fa2ce2116cac5157e13f453e8aa70b3204c402d8ee3199a047c1e2821906c20d8c1c48223034a1dac48f87a111c61bfc6f68b3f1cad08a663782b31ead07c602d813109fa2b2c1c6818d154e2b1455f8a7d0b32313c1cf81f1058e08a452b836b172e247448b8d3d10b2146c28c8403045a0f24771890b0792402c397422d936225bc52082bb06920d1c744812b014a08b46d6422983e2016c1c68c4f073e13f4565818d151a2a9c53e8ac50b3204c409188bb181a228c4338abf07820f145208ee30972092455882291ffe18f418e891d122e1fcc5078d3d05e2146429b84030e5e10a42768d5884931c642354229958a2afc2cc89ed136225bc5588e571ffe18f448e891f05e634f447188890fd614647c68de915fa1f7c11386b883e3016c1c68c4f073e19bc27e8acb031a2a345538a7d158a1664098812311763034433884f157e27b44d8896f145231bc48e89171a7a211c42c92c51d6a07c452b82490792469c771822b045a08a425c8ea084930ad452090bd23ea15a41d0863d0c9619ea0f8c4fd1596063453e838d158a2a9c2cc8a2918de247469e8eb5151a4b14423919700b604c409188bb181a219c42789ed136225bc38c90330f42290485e839f05663af474d887f0eb609ec2e98ea082472b1427e8a7d0b322dd45c6851b18de1dac3b38b97017228a41b18e5714ae0bac10c81c502463b8a0c6c4fd071a2b2c0c683f30b1e09240f8914f15124844639891d143a2ed43a9868f06522a1c43d8a0283e309241f9805b0b1e07c40c684fd071a2b2c09889df0ea60c5458d8b2f10b61a3c3178ef3024518be044805b09fa266c8098f6b210621d438f891d09da01144518d3d0c5d216e59784b90ea60bbc27e896713522a8c8a88c9314a6216c194891d122e228c45d8a0b1a7a30347c885190172495c6588aad0fe61a6c20482c3058200243e18881100610dc06c8536965f1d4c8ff86951c8e02243a9831500b60c9450b8a211432011438f836b0b3213b43b5891d1a7a300c317cf910a3202e4201862e96372b2c3a9831516362cbc7798b4919b2341a5a4c3c920aa00443814b2f8ea60c9469c831525792c6e5658753062a266c48b8b1b165e0f2495e4b1b96921a3c58d92289693026c58dc3c919b1277e0f8824907e6163c1c6818d09fa241c6478b8d1926266c42d859910f6250e34b8a0690b713f45c6899b044a482a124c3f300b6163c0c6838d02622a3c5548abb10b61c7c3d089430d1e2d0455982491455250e0c6805b02620e3427e81f10b1e0fcc42d871f0f422aec6478f41049311740918249038a3bcc18181a8921719a40e2812290f70cac7c3485b871a2aa4547818d0262271c1e4885b16823364515485b82620e3427e818d03e2163c1f989c70792336464747b186521ad65e98a028b1f0634098871900b61e841e486b500fd07c61c683f3031a13f4565895313a2265453a8a7114fe29ec52487b114f2426c42d859d0b3e163c0f8832506521fdc50d41f186d61d4c48c81f10da643147a9485b98e62e5c50d891d176a1d4c347832914ee1fde7858a008f6313f4098805b0e321e841e48b130d6b1a140fd812287e7063417784fd071a04c402d903307821c6438f870b199a047c10c836108020e240d281a7167e33c41959012831b13f41c68acb07e6063433989b70b9e1ad49138a3f14aa2da461d46b58ce62b2c3958b49136e173c3d89187145e2da463989070d6a28523d8c7b11c411cae524912b0e55173e53f8a591582380c521418d87e613f4565838d026206344ab89d5133229c4542914f151e28d45458a8915b60c7c3218907120a243c4888b8d0a1a2bec45f87d50ed62f8c3b3836306fa) (ReplayFast.packedGroup 6 0x32fc1cdc3ff1ec50e2660d8389007e1dc422e87af0f6a02cc05b872917ca019c332841f09560e6c352871b0e3a113474a439b865e0b9c3958b1d07351ca601f850100c61ca434187330cca337421247298f6a00fc05b80b30ee21ca4395c33b19ba05147f4472987120224602470b81160ac2382c6830e3625921c4c507007d0d5e1c483568e07199438e871b173611741fb841908360054344898300ce07fc197818781c6061c06480fe8de70cec77946e3997e1ccc5cd440b83ae0bbc00d83f7087e111c56c86651c6a281c0ff86ef17ca1bc418e827711ba2aa462b87a908161f6472f440b95560eb4093831d14c62a144ee89a112be213c4288b7510d224ac69a8c09175a358c6ec8aeb09fa2c0c53a8e2508151af646488510cc2082c18046a58d0a1d1446e81fe82973cec0a5835a8cff347488b87888cf70eb451b4673a232019a317cab50c5e1a6c563462f9a7a2a0422a81db0ce618bc5558c53142614642cc875f159119ce5408557155618be22a8e05099518260078a9e8c0b073403345ff834632922fec4210aea14ac05c866903560b722f4c7bb06f21f6a2e7cf610c921b62183c37b1c3503c60788f2d060e24e221bc1790b1d001e3e588810a6a14cc6688007086d172e5f38a888b1f181400e86088b1312d42e345718a62146a2b4cc590c65137e00d81bd1de607ac00984df088226fa298c9ef1539137e01e80ef098f06f40f6821c895f029c09a8afe894f23743a24109819e0cec2bc8f4f021111ae158828d05220d62231c05d153d11460f3881f10461ef403c85d3086214ca202c9971826452a1fac00f14990fce1bd83ad18de2d9c7e08922871b21445b343458f6613920abc15902ae0bf219fc92b176a3e82178c92b063e172a0edca8124fa2ad203ac72f14f9007627e8075001e00742f48d8a82471b8c4bf874280eb00742f480750246485a0d7c1cd0ccd05462758d82825327cc02b8ad481f72e6c4e040758246467c03a407782aa04a203ac50300ea054477181231ab6295c07d8a41057613f455f81db15723be44278077145200742f48b85141e06246238a6b0d222ac40e58ce080eb048c8cf8503035e0d14091815105e22a2c1338a5501f628fc15d84fd14f6153c4f489ad12d600742f4925307422b6c6628907120a2e344208afb17fe2e5c71587990b4201d438c8ab685e306bc1a2812309fa05440ed82f101f63f34589801500ae27cc009903f01362304187831520220ad4755832b20850bc627e801d0bd20bc45388a4b151228d41b582bb07423be418f8867120e0f8456d817f0ab6311c52f42f1803a17a43ce84fd003a17a43b1838d0a9e0fcc37f83f5073e2d140b682f1145e28f41b586431d323e0c19f8919062a3bcc623868f1f4d0cfe3648c831b990bc62a7831f15b6241c486890512222dd45c688d515f62ffc3ea8c411df6474c19f84050c860bc477c4405971a00742f48a5323c60aec2ca8df520910fd600e85e907961e721f9c01d0bd21e621c6cb130e5615540c48c4714b9076e09181da868b140c1a2812302a2356c8cf8266868b05440d7812303b6356c8cf801d09fa026c81f8b130e16005400880130c86153c18f8863008e2b6c808890705660afc5ba8b8d17c60cfc3fc80bf0a361a542ca8f9d1dcd0cfe5f182f712321d9c1be85a10fbd0bde36886d30fbd0bc62a789371b7a10cc17b8fa484cf0054008801311dd09260c283e483c329ec2a78a8a835f140c0a88123035e13f40ed81e1049203ec26342499576173c54741e182a2048c0d78d5b098d076e00e85e91a4d06be0ed8151003a06bc7a891ad2241076e00e85e90f3a16b40b990a1094e46c20d7c01d0bd234a20cfc8cd05f5054600e85e902461c843cc413186d62462091c7ad003901d62a790110c8a191c0f88075240903ee2ff8d0880b71c8490f401d80b6007427e8d8b001d02c640b8536803b140c00e407f8de61d1200ec4fd0246007403f80fb0e46067c091801d00b613f403f80fb20d214241cf872314ae29f45538acb02623b8c1c6817702da290415d80b1158a2f042cc884f172e1a14341891d03ae113469e85690a360c5418e80b9068902c61c690691dc605cc0b6839f0e46295c27e8a7d049211cc24181db02a202c451441518016099c92686eb01920542058ca4105762a3485e83651c1a02c458881ae83b7427455841af86ca211416a82d716ea27b44d8896f1bd224d450781b7035e48243ed88b70f763d840f78c2f07e902c615d884f185101fe00e812309fa2b2c098805b05e201fc39484870f321424883819f205a371c05886c90e7a1cec26f845103b607843a98907171a447c7ec8d9683c30c546da8ddc83b747fc7c040b1890e1ca404486c72466027c28590e90161067e24383f280ff016c098812300fe0e3417784fd05e20074681839f0a12427c1e4903f138e3f3458980111e6a026c431804700620dac35e8f53062a1c0a03fc12300fe13f4178801d0d4e2b2c33981db033e26dc2318405067e13f40f0831515a20c7c7798f8288c72aa452c8a43063e0782202c71308c50cfe5278a2f15b6241c5ba8b14833f048c00e807f02621c8c36e819e80ff016c098812300fe0e3468183c9224101fe27e82f1003a048c353807f159619cc4db887d03b6365c0f0831f0e5907863a98907120a24445ba8b8d1082)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f4c01f81f515c22cd40bb830e8023180c3008010915700d401b8ff1131122a63c3828b0f15221e01885f313ad21f637288638ef2199440fc4b1183d0db6157874a86230f2401842758efa16fc6b5412986da281204dd0cb0f3613743ce405781160f4a023c38b0ef61df45ae8b950df6050c87481c52331010665283ff0d1100c600888b7013500b636983810ed100562d080138da21d9a008c0111dd6223c34b8ee2802322ac00a8013002227cc02b887d002a004c0088031008e218c4478ee311b22ed401689c704ce1e0c020812907a5099e1928b668253081c0944041911e3b8c01689c711ca010404d870d11b224145b78bad12221f544838841103e0054009801110c600c41888f65063e099c45482bb06d60f8403b834884cf223c77188d9176a0054009801110c6011c018802d138e0c447b2831f16ce3aac47286ff11de099c13a88872392018c83c4311805a271c46c8bb5002a004c0088863008e00c44f9805706220c541958b671d5523be46c890516de23bc4aa8041013523be00a8013002227cc02b887d873e0eb4477402d91b224145b7881f1e6a0054009801110fa00b437f88fc90fb0e9c43e402d903e3cd446c89110faa24145b7888f1dc6010404d895504ce1b7c9668eab064a351c3d985ad0f021d0c1b1802c91fb005400980111a3a21f668a88a8808323644828b6f00260054008804100ae476c345481f911e3b8c01d887d120a2dbc40f8015002600444f9805718121e2c480839f062523be1898900903f00540098011103d23964478ee300762d5443e481f8baa207a46cc88f1dc600ec43e48c38f12388c626488f802600540088fa3111d22ae455904a911f004c00a801100821c1444748c18f6a2db245ac3ad062e0acc18348ab803a351a447c00f1a8d181e065818b020100ee2a48013002a0044020803b116e026c3038ee30d1e1a54447460791823b9c2a48013002a0044020803b0c0e26fc45b809b116a1a4c4ed88aa8c0f23047738549002600540088041007611bc27b8f3508da22dc4f984211a8a003c48186070a96151c81f48c1916e026c00a801300221a6466988aa916f00444b6488fa4523b9c236846f084213dc48185591e6921f600a801300221d4c56d8329064a04a4480485b8c9214fa40fcf7f207d07760ee8339867203c23ecc33b1755137e2b18bbc81c315ac022833701ca038426f80408f430c7c720444995021664564416d81e20cbc0ee41458676337c718816d028903b649e8dd0807f2b8422481f51c022f4c78e803f079e26ec076473b89b611ba395c9d9003a27d2394c5d5148a007451b438987122aaa2fcc6a50a7b0074255440b867603c65fd80f083b70d9c47240f195f2102c651928101e2423c077873b0eba2c8429e8cdd03b61754394453d8a922aa453a920b123a34f428c8cdd0bf1102e0788b2115f24a0402e8bfb1bb103c659080f108162fec538440ba5021cec6518b2101e2102c3958d3d123a1d9c29e8bfb242114f607792810e761d746518b2101e2102c69e891d0ed60d8c02e82e70f4212ac29e8d428f7f3c8435f47a19a7a24745439003019203143d08a8a8e5703bc39d875d01e215245fd8a870a32103466e8a5e88172fec54740f181de328c5908af90e764a0466e80f1155229fc564840b19fe22545b789a314b2017454e40f199ba14b40778b2115f21cec94080f108c6076a078c0ef25021cec57c875d0a922c84395852d0cde1efc48e8917124234f46018b6f117e2f546558bcf225e0a2c1cf84591d4e2e646b480f088b33aec29685330ede310c22c83ad000d1efe07792810e762be43ae85491642337439587bf21f6350c2148c4514a2291c524840d180233fa3dfc73b01de328c590876b06c61d9c02e82e70192031425587a19a861c444d98e5d135d1cae5558c450e56293a3c6d00f13e51cee39d832f16421cec1978ca317d64a04298856d19ba1dc62848d5f03f6329239dc73b255a1cec19c8ca316e64a0466e85790a621d86284850b007e07bc6524755a30e290a39dcbfd0af24a040ee8595003a1ea43b085308713007454941dd97f6077402e80ef19ba0e22397cc0914691cae02e8a9283bb337494080ef0676328c0ee8aab15922a042cc81da83bb1ca486087030e5626844ee8a0714c628e45548a75154217e4527836b063a0aec0ee885d10d224ac1a3834907c243cc5d6828500ed077651c8a4f05760c744ee89a112be34f44288c03101a147472f81d91c3210b431f80a303ba1f0406b87ea8e571c0c2ea8bcf125624a46018b8d0a6610a46a1921d133640741a58a588e5343045478a87225a29c452f90612421076e0ed8a5b21122f5c5cb47039d3a3e6c88b46f394a23c0452c46e39b9a290a352c99f159112ae54a8a9d0d962a62205ca6d081a2aca1c4ca951cb62812077c6f307120064077832f0666102c34186851e4a11241fb844703fa260c3328aef030e2f92205c4ab07121ccc38140ef8712102c224838908160fdc0778bfc88171a0c3718f6281df12ac3da83890e521a943aa90c10f521ebc00c8ad90cca3d8c4c186c917ca1bc4399842901921f6434281ff010e03bc07f817f0a1214c46ec872b180623ec205861d117622e45c68b6f132e2b247ec8a5a8e5722f4495861d132e2aaa394c419087e2b647b146a589fe0e22255c389173a) (q (ReplayFast.packedGroup 6 0x335a3ecccdb142e1f642df90d899b7085c52c8a530b7e27f451781df19a7296c517894d13922634381838c99a317544958ed719061f9a2dfca4d067a2c84007427599da003a132c713040a16fc4ae826504e933364248d7b1b3532fe2a78a4a996707d41894877899209fc3f34413882621dc27345258a4a328e0e28116992717c407284de991f3e844838b8d0b42307c645c49f0ecd321e5f180150fb6308c7d4878899070ec46b04c6d8bb625a430e42d9857202ec16c4c3b899a1e7204dcd291722026c5fe445b88ae116c28c4acd9cf62b32068cc0101a10e3618b838c980f434c60b45cf8ec630ea000c0010b9d15c62878570976f0acc5db499b8ec6266a4d7c54b180d12be01184ae8ee3006c83346ed8a061dc2190c54b0641185614990b88b73046c30a4125824a1bb2280c711135d0d162dc834482db0ce40b64125a4c2020a08bc4ff0249020608b80808237046c04040eb81d60202061c0c30101031e0638080818b0314040412182420202059c0b3010104962808080816f02dc04040a18142020200cc0190249005e00b812498cb282c3508a6698a71a5c5024c4f87920162283c0e7061e2be48499063061a427c283850524f213ec59e8c3f888215ac2a34c2d82fe18ca5e2c0cb0b7630b2572c04515c9223e5e28a148023004468b888e987b044c8af488793a60f2444341a9838a06a261dcfd9227d30c62248aaa985f1bfc4664c178a9e305c7d04c298a9e2e92610c5a112221f545da91d70fce39bc7e74c1f8a9e30847d04c1b8832372a0a2c5590a35034607383351306484c0a280d08ddb13fc2e08d330dda444411c86c70915301618e8c04871b0e3475e4c0f863a0acc0da88de8f5737ac3ab89091bf615e460d87ab1c4e2c52602c37b056633ca5eecbdd05a9237e5b3837b11bd300619a80e718622be25fec17b12252f9e5518ea515552f3649e868a978b0eb45164bc194721ca63948a3496fb276c599c33d1b02003c3b0c5030ec12c8e1e28030924f2d3449343f385660c8c1f94b1786fa1daa584c60116452c1e0898360924f140c54948dd801e29ca271ccb30e4634140bd858f0136138c26c8cba8f5f3d44188844e8ebf1b7c360426584ca2c1a3acd1f51bf1085e3d787570b02085a1cdc089010e1cc21a1c693152d085e3d787570eb21d7c1cd8f67042e0d0c2bf856d066a132c10b87af013618a440f87191aa11cde7a8844f00b60c421a1c7af0eae15b439b87af0eb20e6c810875f06861b7c10b87830eae3d9c2bf833523a22f0c49388dd0fe628645238df913fd249e599863d0006295246ec53f12521a7c2de47378f061ebc1cd8f671bd61c0a37bc9fd056a27e22e2c3a7149916f65038bcf140512b649e8c3f0061113e58b84cd16510e6e1a186f70dbe085c3d78bd91a660e6c39b84ad089e1e6c3cc881f0522163c15885c51f72026a256c75f042e0d0c36f86f717b22c244938d33073600ac3d788dd0b7a12b42ca8bc10eae3764658853f114615245be858124452df6853854916fa10345e286931a192f162c089fe978311ac5e148dd86861bdc1cd88dd05612cce7588a22924f1ebc607439b8ebe0e6a40fc79b02f61e62314c0310b1e1c84599439b842e0e6c6368d508b7b1ebc6f5444d8d2229821cdc7af1bd60e6a074ca5b056a28b201ec0e900790e6e3d783430dee34cc58487570ada37ec226801b073511362268d1b1ec512b63d78c1a872b285451d892713f50d0e3d787790ef6053c3ab834300ce09ac3a586290b024ac21a1c7af029e01942de85c1095a30e42e28cbf0729085e3d786ef06861d643bc877b029e09ac03384b1095a19b410b8c3888cf207c3bc43438dde1ebc3a587570ef21dec314929b029e4ac4033846706852ef614e828f0e852eae528910321ce0dac7d84b9f941a1b2c50445e98afa18e2006c00d131617a416e45898efa16243bd4b9d943a287c2ea801d14592e66516801d143d2e166ab8af896ff006c95d4b6d8836019a3b9c1cb17362e543b991aa96d3003c54e4b6384d20ac25aec0c9065a0b9a37dc6fb035d2d566328c38969f118483e44cd8be613323d5ce3b1bf63d8c3d58447218d2d262148ae0968b13742c746058c0a0b92266c5f50061113622684cd17992cde26c817982f200c2407c3310f4502c6058880e8f4707d43d14b3583ea1a1449e8b2f866240da58ec01b19492c6e3328667224a24541fc84d70d812c567008689194a431c6754b138036005c93c866696231c5438b8030961f262c16c800d05ba0ae41bc8f5880af022402b4aff8d1e2af2363c6c109ae1b12254c6c10d8e12a42454afd9b66302257cc5070a0a0202577c17b00612b661de8fc887a3022404583d08b8b01743af85c495af0d7c1ac817307a5180e3018030829736440a54ad5957a29145098b8514b52b46121835e93e71c341da878893bf1eb469549d78a0213fc04089c7884240924dbc43f082e11a211fd191158907e601881f9047e1c9c150499f8cce19940e6842300cd142e13881d0810b1d9c56440838a161424040c081010a020c018498f863e29124c3cf2303de357c54f497f956a1a6c537496d83ea3c8a49ec71d0e3600c249bcac500be2b1a485c01d1535240e5b589929203292c15d8a3491fb0cb471848ef8d12075c64348e58dde2e6a46cc1890c65038621e80e0916f) (ReplayFast.packedGroup 6 0xa8c1528c330e8a2e7c19b88b10d0236d22b4c76301e21b8c56d85550d42335c3b08b9e83cf15a40a9893d184a03c46ca87630dc60c7c13089310faa474c382825b1606204c3ed881d125621444db8cdb0cde1b2427b874505460f946e883df240e055c42c83631fd60af40eb81e7201e081c01882ab08d515a661280f11b2a1d8c371831f04c224c43ea91d30e0a096c5818839102624ac5da8adb0a9226dc66d86c919d612e45d58a65179a05ae27b8505088a36fc0b585f1127a00c43a2828f0d1505ae27b8bc909be13ec49e816b0ad12eae350818510f30aa41f2426181e236543828bad04c201a40358cea84c303c46ca87630dc60c7c43c8adb04c224443ea825a90f303c46ca87890dfe2eb43828bab19d6320c66b8bc914ca156c43c4bab81e236543c486ff0ec61c245d58a6517922f3666b854f177f334c27e84aa975711542aa901f216d098638289b7184a2c0c409876301e21b8c6ca8789063e2b6c48887d504c201cc13f824884c31d8c0788d95175a1c146758c8304c126de3b180f10dc626dc5d5826184c2335a5d5cadb120a2dbc3b18c0b0bf126de2a9855919e121e627d8cd290b329543658a508e0b1b543688aae8de70f3c57c46ed83f62be2355c5ed0be200c21f7ccbb15f10c0e0fa868a84c3140c25540f18ec603c422a86ed095503c65328c3714ca1c141f78261087e1a0c4b28719060603c4686803307ea0efc7c243038ec610fc34187190d4a1bfc4b2846519ae0fbc5b48e570792336c27b857d060611a44db84031602334c60f859522b212aa1e4c5531b450c0e3b1846519ae0fbc5b484f70afa26dc66983c91f410986532826106050f260a9846519ae1d8c1f78b69173e17e44838b8d21f612843b289110faa24145b787630de6268c1d385dd198a0f7c1528cea860732e41f78303018a0cb449c43038e0a0c0c65c846519ae1d8c1f78b6918660f241868313066a07f472b80310d5613dc2be818910b2241c7d0811719a521663b18e8d0b2a18cc2f584aa8d57336c5a08907171a045c4cd43c988ca335c1f78763073e1aac8a48cdb10b20f243528bcf006624a45c686f290b324f402c868a86070c0c43c830c860732e4181831303fa16e40184303860609ae1df8bcc84c32994382876307de2da45cf86c90852337c27b8d0d1cae313c1968c330d560f3c18980a103fa1a0401887410e8a1eb415182b10d4a0984135885902360d7242cc69d06f62abc4d2896313c229448818bab0da22d9c15a8c4d108e2efc43382d310b63b22355c7631a1a395c2be84f707de1b2442c83bf0d55216649e8e6300611aae1cf8c3306f61d8c5cf818902f60f2431986a50b2a452c7f689170d3a21645578a510d56469a627c7630852337c6868e570afa13dc38283ef16d22e7c364830d061e1a0402c8c4f0e8a2ff40c483bf0d4a0a8c31985950d3a2eaa686c7b51c0d337e2328cd70ec60fbc5b48ef119b61d8c72b85530ea624145ff84ab003a1a9466f85328e0b1c14221843f01c617ec06f470581c61c12232c44519722be21f7c6c9066205de0fa900f1ad20f640bb8031127a0a4464f83ef08ca1d12684cf6b2011341e3a18dc50e61340e3b184ab1a060b1c306801d0065341655686cb156d340e3b18cb596fa12aa29ec7630a7903c619780f096672ccc255433d8ea21d8c6828d03067a32d2682c763066a32d2681cb9f0ec6395c55686e31a06077c19d8c330bf21d8c37189e112c626946ca838c9a071d8c72b8cb5964232d2599c01d001e05b402e8b3300660fd2679c05d095533b61988cec99e3407c669476195c611143b1876109552b8e5718af899db039c1ec4cdb99b62a82675cce1155e1b5c5824ce18da61b2c6534cdf8a5a17548428cdb8d962a9244cc5df1131335e54586cb150d334e53d86cb14ed299653486cb14c92da618a8cd314220ca418e83231cae1b8c51580f11b02260c0848b6899a70c545cf8329063a0c8c72b86e3186603c46c08983196a042606685791c1204243da8f5c996b003c2554c339866288a652c4cd0f3d301648e8bb515bf1d4c54d40b5816a05c400b40b5816a05c400c498d8a9e2b6a346c9ab061516fe18d82b30775138e1d6826688b31a3427143f58b7e0fd44a689c9131a085c52c8459180a03bc50b8d4514b62b7c66383f313f930161fa8c050816285a602cadf14a2116410b8a590b7e301466389fc95bf116467e8a2e88b316042a4821714b20fd456f8a490b7e19bc4e48a470afe15b45278a4b196a29443d58ca50f52247448b89211fba296c69e8c03117e2f3c5d285d5075e116265aca4f042e296456f8a49081a1dbc69e891d194b085c52c85bf07ea102c8a54adf9dba276c4fe8ced142e28bc2bc85bf129a27244c6821714b20fcc6a28a5a8b7f16fc52484fd1499249e0d181ce8b7f143c2df860d042e44fa3ecc5db196916fe5279281149e16fc4938a4a8b7f15fc2df8a470a9a14b450b83f5129a27244c68f0314b2168c2d08a4d003a296c7458a2f0e062f0c669831716ce237c0eb8191108e21446018685194a3efc37f83e903e21e24711887e8b7f15ec7818a591d16293400e8a5b142e0fd44a689c9131a28bc3818bc3062e0e3446f81d703561a1437f87891f8a27f419e8ade87eb16fc1fa40d18ada03422dfc5bf13fa294c66b8ef10b7e27f452987d92056))) (q (ReplayFast.packedGroup 6 0x4b43f188eb0a7e097432b86ad0db1057e15a866d018200945c683710ed62d4425081950a7d03e607f81030afa260a060c845056a0dc416d80230cda21045c68b510ed6128409b80c10c9e03e43e48f1f101614fc35688b681f30ad45c6875d0c52210471580f9074e2b1a07cc8451901030615a853f171a2d440b586a7108a0dc416d876b026e12840118caf0eba18a43368841058e030455889a5156a3c7c87c82531c5637744b6834d155a029432386450f861f1c405883501f103065c683710ed604dc5a884a1004619b442082b51e623cbc3e487e310161fec41a80c104622e344bd8b5110820ad405d853f021a057c41940f9876a0edc07c818c9067469c5f7883301f123764d8896f15d91d7600e862915360c9400e875d171a2d444228b47035633ec54a475d803a18a44228b8d15362d4432d8c808c5323743ae8b8d16a205ac4208b210d9218a20cac25d208e0652314cfab0f523044389879b073e05ec8d382230d86135427d862891bb23740948a9e964323740948a9f11ba2e343b18fab0ea92376094801d16fa03423e6c4fd001d1d7646e801d02521d743e687630af215fc61848dd971a31bc094875d153e3eac3b185790a61114e2298bfc8ebb21145c6875d062a2d445a386c91c8922de1a3834d02be39ca3aac53118dd04a64208b8d15e20e9c36491a704461d54327816b02521c1446e8755171a2bc415a884506e22c8418a8f050a7d04a65c6850f1fa604a4382800e825321140948e0515251d565c68c6f10820e9c5f7812d15e2128436482b51c5619b4422875516ca2d1c3f181ab11d61b64353866702d51d565c68af10d9231bc18a83230eaa22dc5908a00916f2e346378af10d921d5418b83150ec6381445b8b21146522de5fc8d4f164229dc2988b9f001d1d5618b8315171a1d8c2878fd316ee38142988aa10eaa003c77888b7173f2b845e9866507ee38525bbc32316ee3a2c503483380e60432336c66d13a220c627e89d88cdb2e34637859913ba19b45a689ec8cdb20cc15a8371171a2d4436489d9108a2dd429f883101760b6c0d5865713c2140c4ea866d0a9e38b2418c2b50a7e2e345a8806b00d201244208b9f101220c408680f922292e7e15a853f0096211440d8c81032b195c0ca4833971a1cac5a8806b00d20124420884506e20ad419383a705ae469c5f780bb021a14fc405883301f12e5600e899c967b31c44a58e30966703141754b238d2e284a56ac0d114260c9c56344b5896a3b6a532cfe315f1273e32082c10fe5269e8a991470619261e00d848a918713c420f847088c733fc2a584030c36273c299409f90921b94892866507f2107c20c808b013e122a068c0d1169a3a4c23190cc81a333747498b4d042e18240b68ac9186228b41bd8cd501a229bc5a68d3d0c5e42242018e391629132e10b8ac881a3034427d8a8081a3143c2318a13169a143c0688a45063a085c2658c3115920fd45cb891d10a22b5462d8bfb167a413451644d78dfe1a0a245c6c10d8a135c245487986b20efc1de80308fdb022c043860a8ec31a142108117034619a2382c7110d811b8e3278d850d1e261c55e46a587023b1c79b45f986460a941d7870911850306060800525ad170e27e805c8a871f4467c87448a5338ec334866503461ccc34243919a660e4469981cd05d634cc0e685c3172a14a433544ff899a0a0221ec7ed15f10cf67148b1485032c8c3ce416b8ec60a0472b816b01e20cf43b08a651a9e1a92140c763016617e20f5c3b11b3902ce0b580b3120a2dbc7ef890d11aa241c3f480f119623094382868f155e278484b86d312aa35fc68e83b103d61f6c6758f2b105a130c1408bb883d702cc4838b8d0ec62f8c5df40e192d221e2059c0f1202605ac0788cb1184a1d8c34789a513c202cc19883370dc62f2c61940b389fe1d845328cd3134e156466d84f70a920114238854f19ae22c421e842700c600ec07081051ff202ca070c4ff19a6269c2a7854319ad00ee21e8441008a15240708105020e03140c481bd03d600ea4d3c4ff19a61d8453280f10ec61d4c56d9013062a0c9437180451866131c4378cdb07aa2be466b486f808a131c27b857d116211c41fb80c501be0412291c0b70166041227fc76114ca03c480984ff0ea60c541928c330aee21ba27fc16b0d1e03c480987510ec22994364854909f613fc56784f7008a22c473b8fbb134e107429184db0c661d140c59170936f1654319486f808a033442cd00702091d86078876308aa1d846848e568f330ec466540118f5245b458480108ac3158467e47618ec632d422a80f11aa11a963498b9e8c07031c08246018c02180a272c5b709c914f627b874a82d73414078c76302d6395c3cc87610f6a14f435280f11b2a1b8c4ed8b21173e0cec6198fc506de1e2a3ccc76302d6395c3b087b516651d863b1816b1cae1d8467a8b328ec31d8c0b58e570ec20fd44608cf28ec31d8c0b58e570ec22d3466d47618ec605ac72b8d03081630ca0b5c76302d617e22b4c7ad1a9a079e266879882d726dc66d876301e21b8c18f86c91b2a079c6628adb0ad21524532816b179909861bf87891fda24c4099886e82d705ac2228c3483cf03c46ca8261125624c45da87d50ad229940f38073136e336c27b8c250ec603c4371831f23a61c1412d8b0310261b240c283e520a6) (q (ReplayFast.packedGroup 6 0x9c634789e101ee271400889bd075a32343c489e90cee1b7475e80fa84a71eb42b48d4d0e3e13fa0e7c0f7138a068c04a809307ca37441cf83ad139227d43d68d4d18750426040806681ef03dc4e081a304a61d4c48887d5254e0d944e4810913e234540e74253802226f41da89d50a9e2744198811703da3fec12989ab13c9094e00889bd076a27542aa89cd008a153c4e88549039e1a3c5fa89e0839f27740e785590aa6274427d89d4839f068c00889bd012a024c3a981cf122208043ea89d507ca08c61cf9004841f08040e7c1a3170103de00889bd0656073c07b89dd0346083c04a8093012e243c48888bf0faa18841f2839f11fa08044ea420f839e068c3a942018baa1caa0e7c011137a073c4ea854f0401073e00889bd065610f20d1c011137a068c4ee83251382073c2ac8201835a27420e7c72b064a270418f89c503462774036806b00d201340498049012e012c10089d50baa188445c8b6f041e073c2c2420f802226f4820839f0f15073e19289c1062a00444de868f039d080618f89c5062a004421e89bc83ab1a3c65341a383460c7c4e241a3862a03dc19289c081ef00444de80f7034615f402284c7018a0fec1ff846c834700444de81a3039f3e1c4f041ad8abe06f408b40f7802226f4036806b00d20134024804b24ae329c0d180f705d1068e34d89cc81ef071c0de857d008a47ec082806701be13c420a8470802301a4035804b00da012402680f70b0a004434b89ec80230044265410986f64a9a008c0f7040e06b44e08011062a0c744e28d8113060424048c00f13b100460d689c100d201ac025806d0092013407b8585040e024495391d306c60dac1cf89c9034627141d689f500223eac3d4879d0f3636bc5a241a399523cb40d1820101160a5443c4091835a2704034806b009601b4024804d01ee161404a809110d22194436882916de22fc34c8693139a278410181d51a8a27d40e78beb035627140ef8212839f01a4035804b00da012402680f70b0a2fc458281cf191a27120eac9dd0ec6024c04b854904a615d4311801d0a61073e1978f96835b01a4035804b00da012402680f70b0a06b43498ca6835b0dec19192a710ce2e3443488470ec601a4035804b00da012402680f70b0a31bc0d68699139906b62ca82030bfa003c29840f7809601b4026806b009201a40d68ca7046203dc025804d00d201ac0368049035a2c1410b89f119c2085c4f8840b097a27020d6c20f13da2d3410789ed064e06b40d581d501de27040e7827105f10c9e077832313810be64ee81d513ea03bc4e68207012a024410981d70d0a2c5434484290ada1bfc07789c1042e27c404880970eae1ccc332837b08064a9c434886710ca220c5c68b6f08be36e4637427193ea085c4f88827025209c44e4420f9d9a073e0e781ad0d12068c19941cf888a275421f81ad040e0be44f68203042e03bc4ee89f1064e274410786851c72068c3318b4f216a073a107c5990a961bfc38c820f13e90c9e5ad87610e662f6a17cc83113a206b417c834d13810be622289d50a9e10a40d681ab012a024419383b7121a24144158b6f17fe084c29b81d701a61a1461586ff13ea1e241cf82f9062627120d6c39113da1a740d689e0876f0c9c2e38ecc835b0e444f681ad13820c9c1db89f10cce19a436486a1139a10844e885c7120e18265c68af08b8f39044ee8fa113aa15e6649893d17910ede1c889ed009601b4026806b009201a466783b687230e44265c21713e10e4607b81ad1382012c036804d00d601240348b05072212f202ec05d13b112f61bd832308c7251c953439180da01ac034804d00921b243338ce0835b06b420589ec835b012c026806900d601b402483b7035a0bb60648b3e835b06b4194875312221f5495391d306c60bb419689c5075a1caa0d6c329072206b442643b78d3a329a1dac50313b10e4604a869d0d4227844e68f970cce23fc19686c90dde438c4e289f101da2722129c54913ba27d489785d50ada275207bc0f704a6278436e8667069b0714199c08313b1094e118840b01ed07563c1872a81ef075407b8bf113c103de4e080f713e23c8c0eb825306f620ac4358323254d09c62e189d884a706d404a80910646084a0eac207122a094c0ea82710e090b4e36e870484a7081c48a8e430cc61c1207bc25313c21b9433284031092085c4f6832905a61bec07b82db07162fa42ca8391096225744e885c7183e053453289d485b7212407b86fb0dca1994892809f094a437469991ce81ef03dc8db42d3840e094c4f086e5109224543824253842e08c634e89ec835b153c06689d0831b12f430e416d95561564540415f956a04de01286e3158d034636e8bda804b009470280d0825b3764231402581a2331c2bc8581025a009448e8217159230c4637402594de03443178025099504b65168a9f02da003a012c5490ec62a046188025148a0acc1bd8c6f062e24747518bdc804b0ccc3044001804a1f8c47587db017614fc0008ec8818318a4163875d025a2b1c0af80330c1a21141b882b515aa0b5c0608a13035a38f44a789b9004a19b45c68b510ed6128409b87c91e3e22b46fb85a50c9206ea0afc18d040e057a0c6c75d025a18a45638845171a0dc4163876b22720b4a096cb8d16a20dc43b584a101820974012866d10820ad41d391a717de) (ReplayFast.packedGroup 6 0x24147208fa1134215e44cc411b807226c45ca89b90d4226444ca800f13522dbc5ff8113088a2f2457c86ff19721e241d68988822700e44d889990a9e310a07dc93d207901c601c8329136101a62228ae28073068c01c89a100d22ffc13880fb133101be27e899c80733eac4dc8039132201a457d803719ba261449d8d0d131101a601c899104e2266401b803500de262403489a119ba2614159831705fe21444958b95181626e2034c06f131200e44c882710c1a3eac2bd8f03137226d40388011075a210c4328917006e00d4499893b18de2bc4159831706f601a442a813304b6128416b88171dc2144c621407199ba2612037c0391de2264201cc1a304e2266403788c11342154401a80390baa046c29c406f80de269403889a10d3e38144c04071932a01bc4d2840d04e2266401a8217136a1dbc094889480df044c4c2899504e2266400789a900e201bc3d582170f521ed44da89b90b222682094cbff1942068a089c00f01de26a2007c1291362068c0ea8989001e268418f803703aa262401a8113075a0c02089c039006e1a3c4d2885310ae23544888bb90ea626b434a85590dba26445ed8994801f07544c4800f006e00d401c81130d2e1a3c4c089a5041e0eb4180885310a223544958bb9135a1b748ed8740841f262418a831b03cf3e1c4c2411389ee044a007c12913621a3c4d281291362003c4c286971e162602007c1a3025226c40078999006e00e40f3820f135a2ee438088d5125a1e2434b839f200a2602138c5031339083e09489b10d1e269436e800f13321a5c3338981037e2be20f3c1e7134200e401b812913620c9434789a5131222ac4278853108a23545dc89ad0dba1ecc33389b5040306ac4f341e7807200dc09489b1064a1a3c4d287830c1a1edc0f3898911560acc427885310ae211446a8911177239044d6899d132a16c466641e7825226c40eac00f1332073c34b8980839f0cc421e41298252269434886931322353c4c041298252068e5ca89b88253068c0948217001e266401b8039039e2ee44d686dd1c862fc448a86c10d8a1c5428183f8839f003c4cc8565134226044c28323136a234446b8b8d10ae31bc45585990ac226520d1c66f04ea2672094c00f255a2662007c00f1339044e34a8990801f003c4d8801d137214b401b8035007213f44ca854f18863e9434b868f114e26044d288d5177226b436e8b9b064a2612007c66f0226230400741138cde003c00e89b91342044c08dcc0312563b746058988822700744dc89a101f7175401a80390a7503de15e8b0a81a3315c1488b90813728cc2a78a34812f00445ff8f1301aa2dbc614878b11520bd4754409595063b44539409383ea410419589aa8123437c52f855b14e101b65ce8a2080d7090c11d811b02261204033405d810e022443c8ad6809b085c54d404b978223ea024c5a11bcd0046008804913da20c40484011802226f402489ed00960ce44e0404b802226f402489ed009627145ef857f009227b400889bd009627145ef8549076a275439589dd009a0e7c70e404b8e56012c4f8804913da00444de8093075a0c5c8298867025227244ed805c80d30c5c5db404d8126025c10088f5179d012e024821713d9012604a89dd01a200444de804b009a01a4035806d009203ec653868f13ca07bc1078af913a9025604d89f100960134034806b00da012407d8ca70d36273427b80f7138a068c04a81cf03aa27d43d682530e82272436480ec83ab012c026806900d601b402480fb194e1a3c4f2869b139a03440eb80f7138a068c0ea83ad10d221944288bb516de0c043a98c0901a6174429784df13a9026e68a804b009a01a4035806d009203ec65387b30d1e279406881d701ee27140d189c9013623e44fa885110d207520e7c04b009a01a4035806d009203ec653868f13ca1bfc38c81e681f703dc4e281a3002226f404a81cf13a203ec36486ef0de22f944f8846301da0dec4e489c10396033c87140fb866603440eb80f7138a068c04a809301f627d41c8839f07ca21a442888f904e103ee00889bd069a03ea1c8c7ad177a30ea17cc6ff0e6a2ecc31c85d10a922dac3c341cf866600444de81a300da01ac034804d0092012c17c8fa10ea627542ad89cd116211140e78584869b03440eb80f7138a07541d691a110d10be619989110faa241457d80d103ae03dc4e281a311f2075417c433393ba1cac06881d701ee27140d18011137a07541d6886910a22ed475e8e4113822744197c1cb0abd0c9e5898af885f327d4138c2531391075607b89c50346025404983ad07c9034606889cd0d2a27943428c2b0dfe079a068c0d113ca07544ee820f16962752107c553041d079e13889f483ab00444de80d113ca07544fa81e70dfe09c2174c0d309bd09c607b89c503460eb48e98e230f11079e068868513c9075627b87ad0e3235240f340d1839e277439580f7138a068c036806b00d20134024804b075a474c4348865176a2dbc7208c8d13a227a406881d4839f03dc4e281a309ee073c4f887b304e227d41d691d310ca1a3c5b789e1191a21f44f4427189ee073c4f887b3034601b40358069009a0124025844f259a094c1cf89c1139209948e98b05248621920e7c1a3002226f40e7886910ce21944288bb5171a2dbc3a9854904e227d43d68d4904a613344e48d370c61)))) (q (q (ReplayFast.packedGroup 6 0x2f8c48887d50a9e2e94647860d0ba2077c0bf81850c66204c2ca8b170769077e5f181dd0c5e0e443c4872b07c907761be8fcf123104fe7d0890516de320c4838b8d17c6153c5d28bb518e6099c57883af0e6503ce0798203153613dc2be8331008a22c48488ae50316062401884db08863d1454b8067118604b63478a9481e729cc1018a9b01a6039c541854f01e6281419888b110de10a450f83251f4903ce1018a9b14e62a0c2a780d309ee15f419487531e1e3e9448385d108522dd4234846f080603cc4db851881df165460f404d940a00646ef8a9a803303bc0968019140a2a5434f8c4b14c1006602681dd1525005e17382e5070a0d7c02e813f002e006406241dd825a28140778a950d3e1d5a026c0250ea2013454e81dd14e6077c50f8edd01de2a540968a0512b628dc33d86f083bf102c11241dd8ea201340128a9d0a1e183429881df146e03bc54a812d140a256c1f98a1f03ba0d0a112c12d140a03bc1a18a9483bf03bc54a812d140a3bc472d412d8ea201344ed812d1c0a14c2096c12d13b629ca096c9090f562a747028a930f52077c54b8339143e31bc48e89211a7a300c45f822514c21604034812c844b1eac54e81df152e0ce450f8c6f123a34f47028a9301de2a542ab889683bf03bc54a8d4f089904b60968a8281df15b407787a9004903be2b6895b0f562a742bf8a050f6a2a4c11281df01de287c2948403066a28dc76e8c0114e6325454143359f8a0e34617878883bf15fc50287ab153a2a5c19d854b17f62fe450f833503bd0cee2bf8a050f562a7419d8edd03be287a2a5c56d0f061eac54e87b5152608945418bcf12522e344958c031bb229cc298854b18de1f1c66e8a1e844b0e7c33d83351dba2fe4539830d1506034c65082251145164648a8c7c83bf256c51b867b03be0e322bfc591143e2dcc2a481cb13b629cc6a78a610f562a743c1895b255a03bc2bf8a83152e2a4c6ec842f18ee49d47568bf11986300c1d78a990da61bea2c8c9db14e61eac54e8783198e4ab42a4857f15062a4c2988dd918de245c5b78ba5115216423d5c75100991d5e1018a608adb216454b87570ada1eaa42ccdfb14c21a644848a0490af022c043858e872705341c982e69043118c41081e4909b062406e81008bff17fc33346f58dea1e0219dc33b109921564428390909b03344264853819a0cb4426d039022d20ce06683370aee011442c4831822e13ec0fd80408e1730e4958870b09f120ae03c883d055107be0f78b1c9053018403f8269167d0c461e38310904f317c49e8e6b0061205e8f58a2c84af0f9412b808e8a5715dc29547eb943e3ed452647e783960cac5734139827214e23f1c16b0ecd1f865628c9d15611f7e1a7878a8fbb07040e3832d01be39923edc20f0fe51f2e36986d107210c664859086852f376c5078319148101660188059052e06a239dc18303022d7c1c844d189a21cea3e4c0d5097a118a3e3ca970f8b31dc53047c386f237223e0c3170c3a066e428819a8f7b12041c840f788be0e4204bc957151e198c50e400f801e03da008c00f012d0006007801100011eee00888dc832b00440ca47b980223c7a271c00f0022138a3b0c00f00223dd2399c011001e3082395c011001e21da37dc011001e3342378c011001e303a1c6c00f00220e32372c011001e237a1f9c00f00220fca371c00f0022321a006c011001e0032356c011001e2c3a257c00f002212ba133c011001e099a003c00f0022001a336c00f00223d62228c00f00221142331c00f002222d2183c00f00220c1a03bc00f002201da0f8c00f002207c217bc01105ed08de00882368377003c00881ba85e7003c17946578022003c5e5419b801e00440cd464d801e41aa323c00f0022475a30fc00f0022187a322c011001e1f12317c00f0022308a314c011001e470a310c011001e23c230ec011001e2d9a2fec00f00223ea22e7c0111a3d023e008808e8b8f003c7a344c5801e0044262457b8022003c79c4575802221ca2b4c0111e5515960088e688ac300440078acc8aa3003c008864c8a7700440078e0e8a73004477044ff801e00446f944f1801e004476c44df801e1f1a004c00f0011132e00787c28993003c3de44bd801e1f02240c00f0f7511b6007801115d5118e00780110fd5117e008800f0fcd113e00780110f9510f600780110fc101e6007801100f1105600887c887ff00443f140538022014a1dbc0110fbd0ed60088b02872300443ed434f801e37fa1a6c00f0f710cce008800f0fb90bfe26e860a85eb173c3b342c5801e0b1213acdfd16c109c634d8a6c84a31c4c4e988871949085e1c58f3d0b11083e8948a5683cf448c55e41d5958e295c55c8ab1148218ec1a541a394ae292c60b8a488253343c03341138022003c42082bb15e6264c1d98e191ef20eec2648df300f202a441a853f1ace0d3c1288eb880e33924503406f8d1e28f201cc59517d100de1cf8788801f01bc00740358be224f2007c12900e226045ca89b9132a00e44d8800f135200dc01a890515f62ffc0898ced13120eb47f5412980e226044ca8039136204a44c8855b0ea60c5434d89a5064a079a094c00f135201c44c08995007226c403489991f42003c4d4803913620c9418f89851312046e0fa8bc72122403c8a34071932a00e44d8800f13521a844c880710236) (q (ReplayFast.packedGroup 6 0x13bc27b831114c21e7c34a8719152d1146309821a87cf0d941a0801915360c9422884cf0ace2a74060886707ce0a8c1d28a83203e29cc7208a930b131eb46d344cf80322a6c51b8c8510ce030454e87a51a522a5c3478695152a3d0c5304451920e244406087d5153a32142b38a36874b006454d832503222d043a98a930a9215543d68a6109ee31243a48721099a348c0184265a02229ca0c8ca4d120e030454e89110faa241457d884506ca006454d8325056a06442e883a50ace34a41328a37152e2a4c1d0815703c61a5c2e9887f10560f7a1d2c01915360c9452682b506ca241c42282d712221f544828b6f10822a7c2e285df07be0f84736812f0b8e02945ac4265949a241c0608a9d0f6617444828d2904ca2a5c9218a988323293448380c1153a006454d8325056a0d9442282d7190224443ea890515f62dbc4ad821b13462a4c54f87b304ca0f6c54c8a3710b623e47fb8c850322035409792070996205210dca4d00322a6c1d28a8304362d04483890501822dbc54e89a307b62a7a1d2c01915360c9429683a51c82005a1d2c019153629341b28325056a241c4828911108a03045b78afb0faa320416b8a9d13463a0c54f83db146e0e84104c8f91fee21fc1ef820904f6028c06d82a91076200a10dc019153618341b28a3707420aec18f895b150608745a083a5120e2414488884515f62ffc3ea8c8105ae23e41ef81ab1daa075c0c8820904f60a8c502845104361f121edca4d0f4a006454d805b0ace1cdc3008a9315060f6c5c8879b152e1c4c5a28a990c8633647658a1e87b71e942b383110f2e133c2c48a1f20420cb41ed87408b13159c18884cf0f2e0e7c00c8a9b0f4a1cdc549805b0c022a0c526832506ca2d0448887d507be0a8c3a4456796522c94188417587821c7c5a2843702ea1622220cbdb14c1066e00c8a9b0d3a1a3c502896d152d05967d2816501b104062b3876300322a6c287895b0ea6156c530804500d22a5c3478a9509ee22c446184410c062a7c0808031212228dc0a6c19b09c504062b385f101ca06243198101029a1732301c4f70f5a17bc6a48c47031200c22bcc019153615e45028069066e2a5c7c3812c8af3006454d86970af22a5a207c0191536103c48e8bb50ea62b6c1948a37039e2812207c019153616842078c73143d103e2d08b97149a123c30183150cfa103c54a4617893e1462301c01915361d4c4838b750b42322c28c45e38a9e16841928c1f0ea6127c660440f80322a6c36a840f0b421d9c48e8d3d0d1e1a7454b8a050bc628dc3018a830a9e1462301c1f500322a6c6388069143e29842ad8c728bc7006454d8767123a2ed418f898d19c62a0c0348a608b6f035c17e81671e1d14ae3a98905174a323c07b40cb94fe31cc53e402b8196275c2108cbd0cd2178c49386850dfe24545ed86ef17ca30ac29586c90b2a16dc015814306de00cc1af8a5b19d22962065cbdb01962f92184c3091355178e2108c55022d170e388874489ab31741e2d01b20310d461e283c300621c7c36f8b2509aa1b0c1a8877a8b13417c7f38312842f408400e804707162c9c2c483db042e43a419b838487531d9c3b58be304be127c3dc41e383c60ea417d43ab92b629cc2d083b482af24443ea890515f60eac0ab83e082b30f7c0ac83e6832b29cc2d185a1171a256c29f81950ed1170634d8a948b6316c422f89110faa24145b78907171a1284369895b0b46105440a8335153622bc3b28bb10dc6178c787920707c209f613e83e68b6329cc2d1895b0f95150e16987110a85092648887d5120a2dbc4838b8d0c5e0e441da87890e56204c124458f920a2dbc54b89a30a0642322c0c31f075a15fc7aa8c088aff24ac4988bb50faa1d4c30b83e08adb027484880308a97243c45f890516de31b2294c4f70f6615f431c817f03162bdc3a38781054636aa009c59d002513b61d687c089d30eb41c644bf897a2222226c0a305f9041e0c480e3020d0cd65a683348503353458486010501110e4b08600821b0434403846c880310040c2441d8bfa0e42205c4bf08be4732200c43d10290fce92b8e64852b0a542004343905e11b219ac33500310cee0a080b4867302ec05e87bc866b2df42e183f5003a00cc20587cc861f170469985b10472261a112c33101be0c3a10fc68f154508763a88acb043a154c27e8a92843b1d4480f8aca83db110c276846e813b0114198822500ce027420b821d03da037c301421d843a09a410f4225883a13a4238416f9ba610dc2c7816f020d08361988dba8407375c00bc4fb14e5005600a8a9f00322a6c194875312221f544828afb16de0ec44b4878b07ca059400b820d0601005e00c8a9b06521d4c48887d5153e0ec44ad890516de320c4b483e106d629341b1878b0ba22ed430e8a1f1506081c51b856701ce23f41968c710a8e4144172894b038a005a00ac01915360ca43a9860d153e24145b78a83002a19147ef83af152e1e2437f8bc91c99005600c8a9b06521d4c4838b8d153e24145b7895b13461e2c3c388a9149a0e7c37f8203143e089424780151f3e2a646be8af8844b0e7c54f801915361d4c4838b8d12b618bc1be89190da62e1454c42038ea6241c5c68be318e61ccc57841df8a9e3e844828b6f17fe2e9464181df1e2622a400382370156301a0efcfa1120a2dbc6418907171a) (ReplayFast.packedGroup 6 0x1a3c5da82091529077e0ef8a1f0262281419dc32b10dd077e502813102020a1c00c8a9b01a22a7c0758a830c1a256c09f8a730d1e275c54a413180322a6c53084cf01a22a7c00c8a9b050e03ac5418a610aaa1d4c2e8890516de302451b80350c062f4c502410180322a6c54e8131064a0402098c33b153a034454f85d103be24145b789a302610cee54e80191536034454f80eb150600d42e8854f0aaa29cc5308d151e2a29344d1810d1262287c3ea856d0a51077e00c8ade81a303ac54180191536077c51b831f01a229842aa8753120a2ffc00c8a9b01d62a0c0688a610aaa1eb403e85d117221f1a068c01915361eb406884cc85ff094c52641df8f5a17d426685f301d62a0c03e80350ba2006454d87370eee2a74526828706d6043450f89e3140a1bec539854f1f42305c48c890508521b245ff868304761f1a078c56d143d03ae1308a9d050e17bc54f86ab006a17440758a370cf630244948931171a1f54078837b143e077c2bc8a6083bf006454d86950d422a5c1f68a0481e31da41ef86c905461d0c313874481d701f40758a4d021a23f450f40eb8d5601f407580191536415c1898a0503fa393a075c5ed0d5601f401a8019153615142a082ff01e20fbc11e8a95152e03ac34a8a6109ee077a17fc87906760d82130d2cd143e0434098cd15149901f603e8019153609843ca813114c2034627b8d4901a104c600c8a9b006a01f413087950bde2a0c09885c0853706143d3413180322a6c1e38a37063e0f0c52682911ae229842aa87430d921bbc0988a9c84c301f414d808b02f600d430582ff152a098452683cd021a31c450f42ff80322a6c347869b152e4194530426180322a6c54f85d100fa345454e83bd146e0e7c3c5892b12621f54423826114c21a8434a82f9940a0be454b4261873e2a7c2e8807d02f6022c3058d150f1624a45c68a9d052200d427b87450d922bc42bc8a1e80fb05ec1cf80350ba213343558d47153e0f4c26c807d02ab2a54078c01915361a743478a0506062a5a03ecba7041100d626e848b08fa01f4502801915361bfc2e8878712561a7434b8bb5152a2a5c01a820880fb006454d80f10dfe1744306895b00fa29343c385c5125624a44988bb5171a1f540aa8a9d050e09841b58b9719ee0f7c364825b09420a8c29c8ce30a7a29820aac07d149a0434080d2cd143d01f603e867b02aa174437f878f12562ed40808711152d0556078807d146e174437f867b0f1e24ac49887d512521fa45c6884709ba2a640aa8d15153a0be454a84ab193a18f4359893d06c6088c7b442f980322a6c337831f12b6193c1498f0b143d0a4e1bd838d056643820aac01915360c7c3c18a970e620a4c14c801915361bfc3478695152a298468a853d153a1b245f28c1515e2165450f82f9027a0d5a03ec01915361e0c26e86ff0ba20a1c3c3892b176a1d4c2a4815500fa2a5c1cd87310d1e1a5417f8a9514c2415c4dd84f70a8a03ac0efc41908d101f60fa807d127905560808155152d040600c8a9b0d1e2a5438b86ab041103c63c98a9f0c4a189c37f85d10c1a006454d895b0f0e24ac4948bb5171a1fa43d98a9d050e040454a868f238e1a6c54b893d0e2203c42f88a990fc61da45418b39092604e44c681de8203006454d87b3153a0a1c104852d0d561c7454b86950d2e2984502901f14e615e40808a1e89170a7c5774485a382122a23eca9f0e421332120c2b31ef108ee27b874082130a0c324406b848208ec035803108fa121408446498d661adc32484930986215423b471f9a2a2a7237dc01915361a8434b869d14c22a5c0158a948d871b541da4613a59a2a72301c0190d422a6a2b6c01915360ca40d68a04899f1a5454b44518d362982143c01915360a1c1948a04850f0a1c2288f0b15291146143831500322a6c3478a9707ce28dc8208309178d0f9e00c831f15350e963478a96850f006454d8325143d09e62bb856c84370a1c410420980322a6c5418209140a0ca43a98fa10aaa29cc34b8a6100562a5a104c20900322a6c192831f143e21ec51b420980322a6c54187531f42155453989d714c105e654f87ad0501055626e81f50e4e05e4189412b80322a6c0e7821c821b0d9415a834100322a6c1928209153e17140978d1d13462eb405283e107be25a4395827f0fea10f4459810d120e064442288410bc20b5c2b08e6d03063b92086c0191536082454f83410b8a04bc68e8365064a268c5d680a507be09fc1f089690ea611440aa87610d3a1a5c3508fa1152a2a5c530802b14e502961b282b510d2219c423884105ae0d1c736828502c20294095810c82ab006454d8209153e0d042e2812f175a268c68e8365064a25a4228815510ce0f7c395827f102220dc154804f030905561b282b510820d1c736828500ed04be1b282b5064a24ac4948931108e21043ea8c8105ae0d1c73683e110fe0f7c108812f04f2055473e42098682006454d83250412174410d8a930f5a17bc2668a8303221d4c2aa8a61074a13dc15680d181a2393c502420986ca0ad41a0801915360c941f384cf146e0e843018907120a24440c88157108a2bec3ea8c8104120b5a301c17f00322a6c19287530a92114454987ad0c6e13dc530855b0aaa180680f8a72899f0f9c0bf834100322a6c1928567153a030448387530a92114454987ad0c6e))) (q (ReplayFast.packedGroup 6 0xfc0698534807f00d422180191536000410e807d01c2287c075803f149a0f041e140eb8032000454e8a9b050e1d4c4838b8d0ea9038601f8a4d0782006454d8001006a110c10e82870ea624145ff8a830ba203845398f1301a63fca070c03f149a0f0482080d0807f006454d8001006a110c10e807d153a0a1c3a98907171a0d043ae8a1f172e3f64298803f0f2a116442984aa807f000403e8019153600d4221821d050e1d4c4838b8d007e0f3c0fd9165086d01f603e80b38f4a2e4203ec3c107b500d600c8a9b185607d450283291a5230ac0fa8a0500022a4c00c8a9b006a241c72080b2806b30ac0fd8035149a2e3401fc001153a2e5c08b8530806b1c64819401f82c6059c789400180322a6c03e850f006a000451b8101050e007c54a803f153e1eb41298251149a2a641b580e1150608242a78907122224645c687d50da62f8c5cb83ab107203ac7fa83e1073e1e7c38c8e4e81d7040400c8001146e01f400f8a9501c208244838b8d17c6143c01f8a9f04a6293454d8b970f5a094454c828706d62a0c2a789190da60eac409890517fe183490380291e26056c2d840e1800228dc01f8589153d00fe070801f152a0a1c0008a3700fa006454d80f3152e11945308ce30d42241c5028b8d007e2b8482880ea81c3038454c801f152a040400c8a9b00fa256c5418209120e24145c68b6f1852320c371837d1c9503ce00f8a9502020a1c00c8001146e01f43068a9b12b61a5434b8a61140a03cc0988a83041204fc07587e7143d04c600081cf146d03ce0708a99000228dc48e8917176a2dbc1c6823112a903860008a37003e2a540708a97003201f42878a9b02621a540798a60826300640008a37003e2a540708a9718a62a6a075c9110faa24145b7810100fa2f8c143850f149a17141b5813081c31b74388896d0d06150c27a87be803f04041438019000228dc54d807d12b6007c3a98907120a2e345b780e101d62a7c8e38c2919061b8c0cd8a9881d7006454d8001146e0404143801f0ea6241c5c6864f006a1eb412980eb149a05ac7ec40eb910e1e72070c0191536000451b8a8300e62a5c232845080e700643478a9a803f00640008a3700fa2a6c2a7855b1506298423283a4802b153c7c8898b0a3a12742048391097a0ae473c40018002287c3098001143e007c1d6801915360c7c03e80eb0ea624443ea890516de241c5c6850f0c1a256c5f18c09175a04c41be80151ac6323c124401580322a6c03e850f063e000450f80eb0ea6241c5c6890516de24443ea801f075a2f8c098837d175a30243c1860d12b62a0c00a840f07220ed445788390bc201cc070413187c21da41ef876b04b60eac2e3401f953e007c53087ad00322a6c01a86951a4e2a5a00fca9f259a2a743d6801915360c7c075875312221f544838b8d006a13dc17f836b172e0e841f08595003d03ae03e80191536156c530854f0af22a0a000c10d149a1c7c0868a4d00322a6c03e803512b600042a7855b150629840bc83ad09c605344288a9705d2222a000c37b0566006454d831f00fa143c3a98c731232241c2d185a1108a1f5c4e1825d0002065203eca7301d601f454f8131143e043417f413194e604e454a81df14e603ac03e8a9f05fe241c5c68a7301d601f454f92cd153a1eb401a860d12b60dac5cb8979026103ae00c8a9b064a03c203eca7302722a5400c8a9b01d628dc0aa8a0510f6287c0868a4d1a2a2a7403e8a6112b613ec1988209176a18741cf8d69099d055600c8a9b00fa393209cc07d14c2006434d8a9a81d703ac080c261153903ae1d6801915360c7c03e8a6114e6256c0808155120e2ed45c68267143e03ac09c87670d921a6c1278667152909b67f1811682730df41b18a7300fa2984306895b0272123c03380cf05d6093e00c8a9b0d361bec54a81cb140903ae00c8a9b075a0c7c03e8a6114e618344ad813101d5055600c8a9b0ea6155480f4131920e24440aa8b8d0faa096c3b44101820204c4125801915360eb418f807d14c229cc306895b0d362a540aa81df89f608220aac907198a2e348c085388203006454d82ef00fa29840808a728263006454d82ef00fa298453980eb02030d8c1bd8a1f0b8201845f281cd17362492075c01915360eb43b5891d12461a6c37d8695108e1f5417c8a9480fb29cc2b784f700fa2a5421084710df60114502407d80322a6c1d2807d101e0344539407d94e600d427b8345153a03ac03e8a9f0f5a1c643a084e504da1d22075c01914e62a6c0158de081a31bec50240b38df629ca03eca3700322a6c4ad867b00fa2ed427181ad143d01f603e801915360c7c27d8a8312b61d4c29781ad143e24fc271407d80562a5400c8a9b063e256c6048929171a06b450f82b3049e1b9201ac0191536174401a807d01d62a0c0688a9f0fda0404143813109ee077c54b8357152a05543a98fa10d3a15245398a05035a22c40228a1f09b22cdc238837b1966181c1fc867b0a0202cc6d441558ba200d407580d1153e040409881df152e0d5c54a87ed150601f44838905171a2dbc8e38c09190622a451b839b14e6055459b83c3879e045a1cdc28700322a6c541895b0a9e2f8c2954357850e006454d8a83005629cc6c38c1683bf006454d85d101a22a7c07583570d2e077a1c6c01915360824096435780322a6c51b8c091256) (q (ReplayFast.packedGroup 6 0x2a740238907171a000405a83630ed602cc29840298052023c54a8073016e287a014ca37006a2a741438019153601cc50f808f152a0004549895b14e614c42ac8e41120e24145ba8b8d15f62ffc5f1876b0ece0d8c1be80e101723f8c28c849f07220edc3fc80bf014e028405185050af600a454140e180322a6c1438001028a2a4a05bc32f01a1011e1438019153600045498e4101c203ca01aca9f00e6287c0478a95008e2934075815b0016123c1b1801915360004549895b0a4a29cc01a8a37063e1e84054c2bb0742241c482891110822bec3ea8ff7068e0d241f083df049a02a439d4035806a0cb42838d1b016e03141f9415b80161be424840eb9a222a7a023ca9f00e6287c0478a950f4a011a05ac32d07822d745e880b50619023e0ad808f00322a6c0008a9301d629cc2ac8073143e2a7c34d868f0d3a298454b8a050e3200d40348a37063e246454e87a51a522e4410b881f10ae0f2a0adc0eb14e601cc50f8a9f00322a6c00086c90d361a3c34e86590ca2298454b8a05006a01a451b8a83063e404460f82bb0b2a14c45f48a4c803f060400f83e0811f006454d8a9f011e0c7c51b80350749023e03980eb027e2a741b18a9f011e165457a408f80022a4c0758a7300322a6c720890716ea15640ad8de9011d056e4838b7500322a6c0008a9314e615647c4408f80022a4c0758a7300322a6c720890515f6241c039813f0ab22a7c4ad815b081a10245308167011e0edc1c887f902f202fc4e780a30c9a3fdc31d8a37006a2a5a0bcc001152629cc00c8a9b028b39044838b750289059e0008a9301d629cc00c8a9b1c82241c5ba8073027e2a741b18a9f06ce059c05c814482cf287c526824b0c9e05a4861838513d628140e887eb0d2642a48068a9682b72dd428c413f80322a6c0008a9314e6156414389ef1c82241c5ba8519050e006454d8001152639044838b8d0ece0df44ad837f0daa0edc3fc8b750ec61564204813f000a02fc2b8413f971a1d9c36a8655095e31d2075c019153603ac6f240f1819a430a075c019153601cc34d8a1f10662982059c0f1022d01ce54f80eb152e01cc54e8d2908a602ca075c073153a2a7c09f80ea82ab12fc23b413f8d4e00040868a4d027e0acc51b83c10f4a2ca414081750f3504fe321801915360434526832500322a6c3d28281150609943d284d481d701cc54e810d149a2a7c54c87130f4a0d443cd407380e605340758a98824b0ae425e4073829a006454d8001152601cc5a0901e80e72a7c0928a9700e62a540a680191536241c5c68af10d921a5422041258d4e0dec3b1801915360c9401a8a37027e12ac0928918827f04fc0a6c76300322a6c0008a9314e614c44e5413f86f6006454d832500022a4c0158a610aba1d4c48c89070d9221141008666827304b42ec846c825b241c4828b8d16de0ccc3c3412580022a4c00c8a9b02131564070c0e114e503ae075811682031b4c1b9891881e7006454d82870ea503c60758a99031e000454980191536256c27d901f043a03c454e82870ea6241c4828b8d17fe04242cf859d01e614d429981010ed22bc41be8391076e206c0968125152904b6463895b0c7a14fc055848107d6198437d81b8824b006454d800109f608740788a9d050e1d4c4838b8d02022bc450f876906c63f8c0e285270cd104064ad801915360004549818f01d62a6480f84fb043a03c454e8287021203cc3a9890517fe006c36484ab17b617fc3e340f38ea6241c5c685d30bae03cc080410980322a6c00084fb043a03c454e82870ea6241c5c680eb0fc61d9c3b58c6f0d920d8c50f8fe3038a149c33541018ea624443ea89070fd2167c2ce861103ba0e44416845f02021d9408483e50e562d0c324410985160422080c27d1ea503ce76f836b172e3f647a9859d0da60e8c1da84f081e3006454d800109f6087480f80eb15322a4c0798a9f06de040448280f0820300045498b6f17fe3e4c3c58535152e0e7c33d80d3079d03ce079901f20521e9450f8c5d078a0642079c0191536000480f8a9320522d0450f40f18ea62d0407840eb827203ac092813f021a406452640eb81c2006454d82870ea6006454d80eb152e04b454e813f020205340798a4c829b090c85486dd0d8d03ce4838019153604fc0758a970eba287c34b81c501e504fe080839f00022a4c00c8a9b153e0a1c09f4131850e00045498019153604c4541413f89f6407c098c21d175104060758a9700322a6c096801b020229346be915f02821b9c24284231c8504060808a9d0dba04c418781c5239e108c6f14131821a287a080c34101d62a5c0008a9300322a6c143813f120e1d4c34a81310aa61b740808b1a827f030409cca1f026303ac54b801915361bec3479001140a271c54a4101a04e2982079c55f140903ae075872301e6040459d902d0d09040607587230036134c1a984a881e703ac391868281d70384075839f00322a6c0008a93153e03cc3a9890516de2f3c80f40f3862a0f9c51b81fb135503ae00c8a9b01d628dc18f8a9f01c203ac51b801901e6293454d8753120a00045498b6f184e407a079c7111aad03ae07083cf03f6034c185831500322a6c000901f06de3c32070c00100322a6c03ec4fb043900fe2ed890516de2bec7bc8620806b00d42e884431506006454d8001043a0a1c3a9890517fe) (ReplayFast.packedGroup 6 0x28621a9ca2b064a07c21a8c2010e810d161b28e50866b0cd476940cb866a032a1a1c33520ed0a5e19a829686330cd418c430f866a242a17fc3350fc10be619a87da841f0cd410742eb866a1eea0eac33503a9068e19a81a285d30cd4759423f866a08fa145c335126d01d619a807485130cd472a4287866a395a140c33523a909f619a917a84f30cd48cb4265866a2b3a130c3352179095e19a90da84a70cd4730407b866a01ea128c33512e9093e19a8c68849b0cd42c14249866a283a118c335154d085e19a896e84130cd455f4203866a2902100c3350f6d07c619a8ac483bf0cd453541d1866a2a320e5c335159506e619a8adc83370cd453e4195866a28a20c8c335157105e619a8ab080c7018c0a6c5030001018e19a8aa7158a29f42cc80d1004a25bc3538acb151a0c6409c8c4500fa00040b3837d029a018c24784830722140455c8ead02ee24ac49485cf1a7a2e341d4876e82ef07ac454845e82cf16643b58ce5123a245c0c08d3d18062dbc5d2851b0a6a3b54604815b915208da0a6c3350b3225bc8cb837d23920e7c3c589af125624bc69e88bf0ede40bc30d84570976011a09fc7530d1e0c94511413986fe060c67241358d3628c2098c0d90866132c401412b95b601be0378a3a824318fc32081f0822701142be8fba821b113c4794109808a0cc400e84f70afa133408386370c6211c40a484b104f21732079ca1714b231cc03e406b804a3324347806b157903c60d28dd481d70d0c11740e1804a034600e80008167048400040a789fa02ca051caa322aa29e2040c08106bd02560c083b107c101f61fa8a56804b0094563406b8ea61a6c10e806914dd01361928f7c808f0ed4719402986f60c9463987531232167c2ce8905176a1b4c5b7861d076a07ac1d7813880331e242bf8fec8003013450f8001153a02cc0a640178d7e128c3a0400180322a6c00b8a970d1e0004014804d143e01f44828b6f002e2a5c3c18a9500d637640238789073e19ec00c8a9b200a314a023c00100522a5403587831bb2005c54b8047149a1bfc3808a990dde1b041218af880d7005c54b804d143e01f44828b6f008e2934014878b0f0e35fc1cf86ff153231fc36f86c11eb601ac1ad8db1071d005e0268a1f00fa24145ff8b6f00521e0c0008a93002e37643c386ff0166361c04a40178052005c33d839f01ce1bca00bc001152600a40268a1f00fa24145b78047149a2f3c3c48a830dfe005c51b80e715f20f3c8288cba802f00a400c8a9b009a287c03e890515f624443ea8325120e21140008a93056621fc5b78241179e2a0c3c48bad0f8607ac4ad84ff000a154400b407d80322a6c1928001152639045a08600809b011c52682c70052006454d804d146e19ec03e87630716028c29280f11bc1028e00c8a9b063e011c01480011526256c53985590f4224144888b6f15f61f540f58c0918161e245d680a318ea166c308859704ae1602051c0a30fea029c05f81351b91029e053844c81471ff422f894105120c0203ec0191536013451b831f005219ec16380011526256c54e813100fa29cc29885590f420b84602840f0a96241466280a30ed62dbc1be8bad01c101f6014804d0cf6464c098404d80fa281437d80191536034454e832d008e2934026867d091e193c03e8a05065200a40008a9312b629cc298855907aa0b84720854b1506241c482890f122223f45c68b6f117e1f541cf8be317aa34d4070c6e30f7103461968047149a013433e86f9016b12d45f4404d80fa0132051ca9d000202d203ec07d03962a5400c80a3153501f6000812b065a01f448e8bb501e501f62af807d05c902d6298813f0ed501f60238a4d00020d8c1c58a9d0a621daa023c0191536043450f8047153a01f418a831f065228dc50280b501a2232c785801915362a54347869b114a2a5c0bb8a6081a3006454d810d143e023c03181cb152a1a3c34d8a9714c22bdc0bb40b580322a6c0868a1f1aca2a54051c68f01262a5a047c00b16ba19ca03ec01915360004549810900fa006454d80011526043450f8047153a00a41d383410f06256c0478a730ea6241c482890f1222152c5ba884116de2bec45f87d51a3a268c5e786ff1bb2028c0508a37065a31c405a8183016e018c032848f015e033c1ef8367072217f47fe8a98819f0e9c2e383dd100e0ed41268e96816f0cb40058b5d0c0902d61f083e50c460d8c1b383690e560b9c1c880b9092e1482051ca9500521e0c000801915362a4c3a9890516de268c6ec83a7179e347457d807d0a96241c0868a1f008e2a740508a3718e2028c05a86ed152d02d619687830002376463886ff0cde255459e8a99034e1d7a051c0e700322a6c5e383a481432eb415d8113000a13fa047c0191536000454980290a1e1d4c4828b6f0406268a03ec019153600045498029074e023c3c5892b176a39043a9807d14e5023e00c8a9b00022a4c0398367074e1e0c4ad8dd90bb6176430786110ea624144888b6f0faa34741f2827f08da159400b4073874e15fc7aa89a2808f00a41d38019153600045498287006b0dac7a9878b0afe3112014c00100e6287c0478a95006a2a740238907171a02845cb8fd90a621b2401480cf133d00a60008035153a01cc50f808f152a00a40238907171a02845cb853124ae0342050ca4d00522a7c0398a1f006a))))) (q (q (q (ReplayFast.packedGroup 6 0x7ac5d68459031a064438480f70722201c2b2847b017a0de4088813b10cd050e36482090d9a1b3c3278287061e108c220841d089a01f4012819517d20e4c0a1816901721b245f48595046211fc4958bcf038305340e8418d8f121c2423e414380fa06541c582e308ea120c19681c102861214012917d038e0f4c13b818c8383050c0e08484831b080c15f82bd049216542878231042e02cc1f4800f099222441db847d030624bc45f869f031a14140e54393888201f432782870d920e4c5f4448587de019a241c35f192203c223fcd3d0cb2147a23ec1eb175a11b21c9c39307160b941f780670382020a23ac08701e20172226c07d004a193c104839f04fa11340ca8be907160cb47da82e5070a0fbc047444d873e143c1188217056e0ae423a81cb200a09242268693032111d61d883af08ea03dc22f843d08da0e444058565258a02f41bc8d3d02221f9223ac7070bb21e1c49589291a7a1fa496283ff072220d4240822f08ea2cc220ec4230a1e082418780250d9e1b3431e8231042e05340e883190396203445e892b19063abc20e878688f7065410b8789175a116437f870901ee0e4413091bc88b307ac2fe878888a31a7c1244441886e082436686cf061e108c220863d08a1114e3768c7088a32544012444d99da092434f846503bd0d1610183b306820d144cb44438d260922220c441004a0cd416082c31a3a24bc45f8437004a0e9c0c8814d0a1e08c410b81d1039626bc75784330f79110615a81950682083c2878025088224ac6018437065a053404181d1039607ec8dd85348883268c21bc14d0631108e053819a883310640ef44218d22077a20cc691032103de0c1818101ed09860ca826106462f4c12444178b2a1dd458c4413862a1e8c1a1436f86de4252128ca21032a09442ac8ef6863b45cc101831d04910c260fd868c860b062c1ee86328273167c09c4187860a0c2208ec32d030d000608e8000881f16d40004115822a000208cc1190001047e08f800087f3163400043f58b1600021f9c47f00010fbe2d9800087db17ac00043eb8bce00021f3c5e500010f762d7800087b716b400043d98b5600021e7c5a900010f2e2438000878f17dc00043c588f600021e1c48900010c6e24180008107020c00041218e9a048201dc3370075090618d82408783006c2ff4027804e1ab2132c2651c250e563b18b52813b15dc04e4297852e0e521d5c89b03350ea60e59144874b073c0e54339892e104a011c02306710e8e19b87728737009c33641518afa05421c6ce1103a10dce6648024811f0cb40474317862e1f5a195c32b098d0dbe2bb8bc486d32e0c10b409b8136080a1b3c4551a110d5e402807c858b47fc0c841c9a45607c20c7d253041105be7b881f082933614012410787ee2d3a07fcc41042d027e022857d020e07d40228148803b0c9400e40818b26000200ecddd06860c5404f808101fe2864022801d02930f6464f878c827b37740e7834281ff37741a180810d2a2894061c93d17a5027e6ee834303ea47fc7f28ddd068607d400e4081810247fc1928fe5064a0072040c34301c6377418a83d8803b0d0c6ee9091008a47fc18a801d013e020408384f711621ecc75584db09b21d0471b8f450c621b7c5ec4081862a0d0c6ee801d23fe027c07f9139008a28840e78251173a287409e8081027e24144878b6f17fe22fc7c98a270dbe030c50d8149211611c40448715082e38bc01780de829313842798687071e3632061c50f0a6600042148509137d02064a280c3144e35fc0218e17125602ac60180810a6504f60e78a1d14422e741288045142e205c1d3892b125e300c45f868f1446275c50d89af0a6a10a4069846f15ca13846bb40ffa12201143d781cf02de159a04fcb990ad628742bb8a1b0afa28840368549128a11546ee834305de027c5138d7f0086385c756892b125e02ac69e8c03176a22fc299813f0d1e3abc2198081142e0b0426484810ffe1fd406c80bf181a1f6428e859708250206377843321220bbc1a082c5031e199447f866708320e3c0e480f10101027e1a18ddd062a027c85280c38dbe01144248e4311fe06fc20c838f0392037c3bf80c3029203fa04fc7830ad615f40368549102e24ac5da813f1092027c0df8082803b0d4c0689139003a15f42b585771442031e09e8a1c803b031c00e8000827b0f5450d40c781a244e41a98ddd0686031c51081cf143a0f5477740c7827a0d0c6ee9091008a0c5408388b106ae3aac21d84d31676148a00ec13d003a0d0c6ee9091008a0c5406388170ba2140c036810709ee22c475584710876197488384fd084d031e1a991ff1bba0d0c4958929018e2ed45c68a21039e452c10e8599027e275c50d40c786ae0d0c6ee91ff062a24ac49489311a7a2e343ea8695143201142be81071d560344275857d1bba01141a1813d039e28741a983152272374c0a8846f080610ec26983671676037c08280b9018e286c2a7851c86cf285c8a4914b074e3f642ca86c90c6605fc3a282a307c50d5e1a18ddd23fe0c5434a8a19008a15f408384d11d5504f609e8000821342443d68108827b289c1a991ff1bba0d0c18a801d2272073c1ab8fe5008a22c427b857d1f7611c42f384d309b63d1487785930c6604f4033841f21490d5e50e825114423e4c1ea892b14362ed434a813f13ae) (q (ReplayFast.packedGroup 6 0x83425c808b042e1b2412485f91aea117c3a287cb09b602f4696846883fb16540e6866921c6100c05c851e83770cb433e418183e20094277808b0b2a1b2411f8dc50b2a069c1b68d75073e3fb422e827881c32474495818080c303840dd806107d20d540f881d103361654029802707b2069c0fe8c6f0ed606541b181cd03a507f6029820903e207f42ee85df0f06247448b8d3d044a01f411f86a923ea0f02112c2170d920a0479d811f006209dc11a845f10f21f2c1378f9f032a02f411241fd83e21e0c622807d05023cec08f8031046a0aac43c836305161bfc19a81fd05410fa601383db050d0186030835587b6009a030c027034e01940308c62844b3a4428f41bb879e009a0d7c665218e1a0a0d3c3d907ba019a02cc46f09b63eea02bc4ef07d618d2029c225004e014c68a828680a7080c02b834301a209f41048025044a014c0cd80270c9e016468a81f080b3065415982170da61b4413c861d09d2198c4238e890eb602f40dd4057804e015c1ec83dd035e019a02bc0570d92009c11283e9050e014c7cf8059034e1992117c82d04ee08ba0d3c41f094a106c0d38b7f0165069e06883610102020c5d781c5215901667cf83550cca1294040808307da0fac0e281a72155015e3648027044a0fa414380d1035e0fdc1ac805d06be015c02c81190166019c1f984f5083612da1fbc1af0d92009c11283e9050e199c33281a5090604645b680b2835f1b24013822507d206bc14343e987b62fa21e9c3b908bd0f1e08a8080878311740ca43a187fa3afa112c22506860654101807d074208241c9828703e2193c060886712520344149c1f10406085c012861d12aa211c1494393804e1b243d9834f87b61de2171c66702f108960138225259a0a1a029c6c900a60b8c651866685c71b24013805312e207c40ca834301c2080c15982170d920eb472286e480a7009c3648971050d009e01380e0807b00f41894027804e014c0ca8179044b1b240adc667016f07140414053804e082405b80a7044a014a09cc0310bf61f4409c4053849205340cd8231042e074418c81cb02b60e4c44a88b910864b140298cff05c60d3c30d8ebb0f0e22a420584570d522282029c2170b320234029439396de1fcc354878685c708c410b81d106321f7a112c2e3004e05e43648b9b032a029c10b822507262f4c101868503ae08542748ccf03e10e4e151817917360654337819b0f06085c37f893d0e361ce41c9820304fa0d0c3c4892b1262211c3ea829307be34640f84393846207d45708429072601f41408b2e87270e9c4d78ced03a10896364802702f2029c17183790f0602dc1c986ff07821d2c1008ccf1aa619940d580f1078e07d457083f704490f1e0bc86c9173606543c1827d06861e24495884705aa0d8c1b28ad700f90f060bc86ff17361e0c332810708262b84101827d11dd0e4e3a28665020e1a0a1bcc71d03e60ab43458745020e199219cc2af00fd0c3e18c8e1685c7082405b82838322190c406892b086e35fa126c699049103ae14180ea821f123c0878494830318bc4aa4177881e12120bacf9316ae3f6a05bc42301a202dc28781cb15f21b2401381791626009c0bc86c9016e143c0e582310aae077c33381bf038a065401982b300fa080c0738313233a0f1c61f413981660d8205bc14d016d043e111838f06b103de1b18d64816f038407b8139032a009c0f8831903a205e411886c9021e24ac60589a3040601f405ac0b5016d043e0f8831903a208c43648c030a6a02ac0bb8be902ea165434388b9021e050a0bbc0ab01a608c40e8815b03e20c64287817900fa083c15d83a713460cb405b814312623abc3ea81f102f2085c02988e511fe096412f824d13062fdc1f14175980614cc25d8d3d17d2165428c845b1c3e0ce209cc02703e20c640e8817904621b2416382b5056601f41018139111a239c0ba802502b61b6c0bb8181125624c469e8c030faa14cc25d84e708ae116c28e8619059a3f3a0c0c1d103d62f3c3c388a9073e1bfc19a840b17a6199c22a83c10b2105de15982b9056a01f41018175004a050c18c81d10462186c3ec85950efe0e3c0bb8c0312561e1c19a808311fe0f020bbc2b9056e0acc10b853501b21ffc2648e851ada077a0a1c1d1117a22e46018b6f174a22640a1415b8936128424f868717da33fa09cc2b304060ad403e831903a208c476782b9056e07c40138209042e120409c837704b2056c01281758f4a159c0ba8c5082b7056c4328177076206041f141778ffa03642fe8d3b1941056e5b78ba502ed04e60e88231042e03440128053093612842038bed0d0d014e02988ed0db503de18c81d10462082410b86d30da204e43e58053082a0edc44987fb01ee0dec0b380e081ef166409c8217032a03dc10182bf001e02fc28d8c9916ea10ac21888bb09ce186a07bc59904120344196802501ee32ac38381768287074418c815b0a6903de49589291a7a2e3443a851b0ed60b3c0ca40958566080a013c41d0882108c104830f004a193c14386cf0d9a08c410b86c9089a050c15982b70572080c07b892b126234f44238c030faa009c16782cd017a025420a880301b232840e040278a1e08c4013859b073614740e3c14d039506362218190804f143c28d851f0396197c013813b839e0446191824881ef0b1c10b89550f12) (ReplayFast.packedGroup 6 0x3e3a102c83710221a745038093042a06141b641f786d2251207fc0ff12ad064e13e87888037081400d80251a2a01f40c98209066a0f6c01e92cd032a0ad40c88643074e203442e88e10f2239b435885d1021611cc04041939a2a006c03e801b0f660f6c78d817905d24b340ca819303ee1d6412442c5918e2dd429f91e90cc1067e15a83651e22320200dc2050f66067c00d8ab515fe006c0c98297901e052200dc7b30036067e377834e828f073c544401b829a3454966819f014e08ac00d80570283153c2e540578ea604fc162401b8f660f6c96683b1120a2dbc8a185d101063c6478b801b15ee05040a3808100ae1232115ca49143632dc1d3812f2365067e0c9814d1a2a07dc0cf92cd1bba0f6c78b836304560a5c881422b84560a5c543838514a10a5e14b863d22b50a5e34e8a030dee4042115ca2303fb1a744fc41f787b61ecc3bc82970e6a2f4a0cfd2cd014e29dc5248a1b074e04bc34e91b3070e28020c9c2050f660f6c78d819f004a0ba41158191066a34541ed87b303fa07dc2e881928457067c0bc82e9004a082413e80a7033619bc68a820f00fa080c29f87f30e9e213c421883f259a06541a18365111624ec73d89351cda0d1c3ad8eed04562e24404419f829a067a17dcb6f15f619fc61782fa8763355437a43979d3e288a0cfc19f040b1ecc1ed8204833f067c37787b310c50d9e8728a5a833f0d9c0cf439394f618f453b438d871a2a1a1b3c3db09ee1ecc3be877915ee051c2f442978f660f6c3be877915ee051c02b863507da12b20cfc19f052e0d9c5374297814e4b341a180910ea624145b78907108221140cf897d052e43ac3c48d1524da46e41b28560852f3dac8b0419f92fe029c966834301221d4c4828b6f1a2a1c0c5e1867f0dfe0e4c1ed890515f6241c42283430f661df41b1819f052d0e4e96680a7068602443a989051a2a2dbc33f83878dfe348404143859f420dbe09789070f16347442288410ac10cfe5449161067e1e221b6c3e51f7a0f82078c851041e080c40688f70c8218fc078435da40e0f921aace7916f23e320ccc19903c90c4e19f8d1c8623158468e41d39f6a41041c281d286170c7c47c42df8bbe035c78740f58dd603d2156c5b71b420436086870e8557003c23142a1839a306214fc4d301010a7683a8312824b0adc09242999fca2892148c68f14a50a2e7b78a24850f2a8434d8a6284ef1a6c50c426f981228e2059c0b3023e2c420bec3bf02f909a655583a7149d093e1d3913b228508f687b9142846b2bdc5f442258652284a10ac319063e2f0209ac31f026a28ea0fec20300fa083c67341f783be1a440bc41ef83be1a7c0bc41c3849e1b020dfc6b90d661c1c23b41af86361b12059c119030226cc059418187861afa0b9c44b0d0505c61e5814b9f5a020a029c72500a503d607a86be822b1afc1c380f58636019a078c0d701aa0baa073c5d10609038602284eb0afa36ec6e98d9880c31dc4041405b83de020a029c3cb0d7d00f603080270d923c64143803d0d92009c07081910cce13bc02982490d32077c47f80831cce0fac033857d0609014e0df8082807b0384013805300b6009419a81910d9200f43d981f101ce00c4398811503e2016c012866701e203d403e847520ea09bc0a5818081eb03d468e411580b600941cf82810f1201f407ac929022a03040ef819509ee2e6c22e8b2c81cf1ecc0f8805b004a064407383bd05220a7c03e811503be13dc3a240e78f6607c402d80250322039c0ef811500fa1ecc333817105320a7407a887882e319941fd87b302e213d439f8425022e08f40fb41718cce1d1441482ad051a0a3c23580f586c20c2c16f8f3e81cf13dc0b88745051e0c4c185857d01ce03d47dd4171853a0c4c185857d01ce03d402c403d81c2009c029819100c21b2401e817102e62e8c0ef41738d3209243338665177a06fc1fd910e822b045468e417185220a7c3a1403d80b61de40f88025066a064401887310476077c01e839f05021e2403e8115925203040ca8b9b049900f602d8d070cce199413482b107f608540df803c80b71eb44ef805b062230ea070c393050e07f407081c301050386364802700a60e4c14381fd041a0224070808701e206bc3328b0100c205c465c800187da020408a8b6d000105c60448b010d0205cc1df817106b905ce1f68081022a27dc0b98312835f0834043808917a60ac43a284f709ea19947cc81ae841b24f45e98e6b006213bc5b1874483fb0e4c67d828682e305c418940e187260a1c364866707260a1c02980270d9209bc07081fd013219920fec05307260a1c137808701e202dc0c0c089072e07f41ce40e181c2119462f8827030219920fec281160d06067cc90b311d2106c1408b7f0b71052e16f830c813324f45e986831cd602648638447207503861b7883080c3009c1ed802700c213bc02986c9050e0384045871b17a61d1441482b081c3009c1e7802700c203441438025066a0604315862d0296077c10b820900c212e4068802503e21b4c36881910336038469e8595066a08fc14380270c1a0f640d381fd03e2009410b819504f20a2c7f683af0762191422f854d1d6e1f2a0a5c20903220344012833503e21b443698287004e018427784b90b2a014c10b836f033608fc0708d3d07b2069c0fe819504f23fb41cf83b10296))) (q (ReplayFast.packedGroup 6 0xc6418780431f263ab4055892b125234f460187e91bd214cc6f686b1086606740aa400d814e006c0e38177000a0ba4104801b004e0534337802502f2029c0cd801b0462074400a819500ae2bf400688a3125222642998787115210a437f87070606092434f8006801b07441188ecf15fa085c5ba88450fd214fc79782c51bd20ae4204840d098a0e6c092800909be1204264888911b6208c35181bf06460a9c113800d03d2145c01081430426187c5d28824802b07440128179002a24ac4948c03101a1fa4299842900ba32e4041405d8852009400d8231014e066c65080ab0cde085c101820f057a0e2c02382490d3e0fc435c86b104461bfc7da805d20e61a2a0bbc00501b7006c21b4057832a009413e820306860acc29f87f310ce24a444a884310fe37a423d40159812080c4d1878b00fa0e7c0c140058036029c0028a8115562ad400a83730f4229144078afe802b001455a801515fd011e1c583372186206417280c907de47e200ac005052e0534053800515022ad4561863d148a0c7c00d8aab0ab22a4410c8367145a05dc0a4890716ea2a0419b84171031001600280150036029c44d804701b62c342ac80572026063e0c78f5e8363120423c851c831f0114195808281b7001400a890516de036c5578d7f1559036e053801b002a00144828b6f021e011c65880db1f6505760f581b881b724145b7890705de1e2c1cf80db16de1e1c3838d7f03d622a45ff81b90145043e5528d7f1545011e44d8047161a0134050c7a11475011e4828b6f12f9001600a810f0142011c06c815d0036005408780a1008e2abc06c890516de268c3c58787115207ac528839f0dfe1c1c0c1814d144600744828559121e22fc7578bff120e21141778963150e09946508429046e0c0c00282d9141206c42a840d9a2f20bc451d40478142043c00a804701b2057672083150612020a06cc015021e0284023814d0ab2005400d890517fe2dbc05380d915164424947853301a610a434e8a0d03ea09ac65940d9920a2dbc4d18bff0f161e1c45481eb073e1bfc383843d1006057400e863d05de036434e86b481b3328480880ab01b1057682081831d01011e0a685590cde074c34d869d1c821e8451889fb062a0074192818f146a2524022863d044233bc11a8703145e265c4d7892b125e34f4601880d117e37a416182c11d5e0fc402382730d9e19641db8fc70a39011e65087070e12001c3ec815d03b6011a11ac819071646641f785c905cd074e4828b6f22de241c4828bff16de18f43c388a9181207ac3978707194206e6102853e8143043c00a801b014e29dc0a28a3301421a746768a008143029c00d8a77028a28cc10e81b90d3a1d4c0508a008373029c538801b14ee0514519890516de2f3c1cf869d166a28020c1c38b03a5051618f8c0912562ed434d869d0ea6297450080690395043e00a801b014e2a840c1810f0f0e24ac5da869d028a06e2087c0a7003600540c18aa1154a18f437f87070e12043c00d8aa1014e087454282350d3a06e60dc80a1140d08d61778907120a14fc5b78bff190614d4102c0ab046d060e51c826f063e24ac5da814d0371051634e8ced140d043e550869d050e281c0fa906481b740148094093875a1cb48b0404d8d1e1e8451e404b839e404a00ac14d002a175400d8a8b150e3a3c025868f2119012e2ea8957014e29c4543801b043a176c2ec804b003a01b47208907120a2dd442287e916de4b140498d1d0f1244ec1cf83af08c6117c0878391009a1b3c09284090589024e00e8e4112221f544828afb16de241c5ba806d0baa08742ed85d90dfe1c243c285fd087a20dc401869d0b7a0db43088eb501b6222c5e98bc08097029c2ea8a71150e006c025913b012634744958bb50f4239041c68bc101430c543d140938baa1bfc04987b10429024e2ed83a70baa3904483890516de2bec34e85bd01420cdc3d18bc08097029c2ea8a71150e024c720804b120a2dbc3c4839f174204641fc82348127006c10a80931f95012e2ec85db0e12113c44085fd106e1fd43c282c70cde17540538a71003608747208907120a24445b78bff0faa1a6c34e84390b7a0db40c18611028a024c02541458a1a02fc0a24015829a006c5528aa1043e006c5428aa10c7a029c53a8015040a00748f79010840b006c00a8269154208143c4892b176a0d3a102c01b150a177c10e80a714ea1bfc38485fd053606e4102890712222dd43ea8f8c85370ca410a8bd3140d081600d80a7037224443ea8204802b006c54285df0bba029c10e8aa10c7a29d44af8763059e05dc00e8a2103724044483890512220adc5ba88450fd22dbc3ea8015056e177c2ee87090bfa1e142318811053505de810906f02ed0b3e00d8a850bbe17740538aa10c7a29d44af8763059e0d6c00e8a21037240444838905056e2dd442287e916de00563c4839f075e043c21e846308be22b40928015081202f42d38c1e86b7006c053821d154229d41c5834f120e24145ba8b6f0f120e7c1d6835b1472046411a832d082d0d3e10e8368859f006c54285df0bba029c10e863d14ea257c38485fd0f0a118c408834f003a28840dc9011120e244415b8b75108a1f5414dc0151f1a0b3c14d434f803608741a78869176a0da634e8753140e024c10a434f906e006c102804f0d3a281c1548093042a) (q (ReplayFast.packedGroup 6 0x19605080a30ab2001401c80930dbe006c0068a5301520ca4505808f00ca0c6c7af804506563f52054c58f0ea5028e01c801b1542006c0028093149e026410f40a1800a00e4049801b014e29dc5248dc101331b7c388896d0d7e00cc18d83f5239d024e36f80b3009a01b618d814a809b0e3c5688082807f28cc2ac8a388073001400d80a7007245dc0e58f6f1656006c00280a7007245dc0e58f6f075500e6002815f000a1a9c00d80a7007e01340368703075600745868bc30ea624145b789070cfe00e4338853e811b17642ed843d00f2200c41e836d0c22250463a406d800a013401f801d0ea624145b780930dbe1e2437f802e809b006c01f801d0ea624443ea890515f62dbc4838841000a1b7c353866f0e221b04111804d0e062f0c00e867f00da07ac3108da104fe28bc8f88a1480db293c5c38a20809b001436f8711005f00bc041403f803600840028027014e0eac3818b0d0d4e00e40268907120a2dbc01f404d8d1e028201fc01b014e0084002802707561c0c58686a70072365c33f86710a7e0aec396400f815a003a01ccaad147a294c026831f057600fc48140278dbe02cc1c58be906be103c1f791c080430014006c6df0e223d6c0c086c10636002c8e7840f01ea08e41318b32800b006c05381c7001a0824012801b014e066c0028021004e01f41d38039032a0ad41418025046205340e88033169226ba02bc597093100e605b8cce804f00840068209004a006c0538027033608c410b80050c9e015c0ca803903220cd40a6864303a20c641878f93125624a40ba8ead1a7a300c3f485330d6210cc208812519fe22242cb84768073053401c40578132008600680050dde193c036892b108e008403e820f00ae06541a1836505aa06ac1714057801a082401280a7033601b44958021041e3a2403e8005040624c43ea88511a7a09f410b86ef058e2e6c124831d03b23fdc332814d080607447c680d503610086002800d040601b449588471a7a24a4053819b004206541a182b300ae14fa010c021000901b60068203004a006c1188c0b0381011e53c80470455003600d80a7038e0032010c6ef17d2103c1f78067039a0bb40b4400d800a006c0068ac3004243fc036814d221101b652a892b025e2ed4513875311ca0ca45064021829a0d04010801b001a2a940538a7b158625ac00286ef151600e42ea8ab7016a00745138753182e3b3c4838905121e244421a8433108a2dbc5ff88bf0faa49cc00f80ab08da118c506882f024a023411981a10aa10086006801b1586029c53d8aa522d228fc3d0890516de2f3c0a68a8a801b05340368021001a0014377801b199e199405b81ab080600743a98907120a2dd44228b6f0a3216543bf83631e6e28b45108b9d23d501b60a6806d0042190c0028039157a0084321800500da00e44b3801b15462a24177864b0e9a00348468099003a28943a98f0f1d9e241c482884516de30a464188a90aa208dc1bb8d0a80731bbc01c8cce80db0534010800d000a1bbc00d806d12ee2aac5228a91063e1e846678665120e06ac2018845183e16542cb877f06c63cdc054906d145901b6010800d000a1bbc332840308ce01b40518753003a0e8c18e40a38e061d34377801b120e24145ba884116de146433f89970b2a1abc89d877f06c60d1a036c6ef003601b400e8753120e24145ba884516de028c02bc6ef199e19940d5840300ae3cda051ca21173a302450a406d87162fa45698595081e0fbc0748c7480430534036800d0042028c55e80ef0009007e6068ec5003d03a6150806681472a4400286ef199e00e405b80e9003a4042036c14d00420bbc00680050036029c0368143003a1d4c4828bff16de055408788a91afe1e1c0f58a8901461c1c102901082ab4234055822d0baa250a0a1c021000a01b404c801b028624ac5da8753062a3bcc0414143849e08f204cc0050dde02d2036c6ef0036029c66780b7035600743a98907120a21145b7803900da1e1c4d18d89034501b60368c81227500e6332808303f6399c0d28cb90d0a02646ae829c80430034010803881df2c8c055c6ef00bb354c041403980362aac52287a1120e21145ba831f000a1bbc66786650356100c01c8a2d1386015e1b1877f0b2a146201cc14d1522146401c836680871a5c4fd4021801a001400d8ccf03560084021801d0ea6241c4828b6f15f62ffc0a68845003a07ac02b8c090f0e22a43978a150e0e328416c823680af07ac2ea85d9178201b41d6850d056613fc3c4404380421bbc33284031736053418e8753120a2dbc4838043132e1cbc0778be880872dd42ea85190a7e16545f4890080431bbc3328403003628e41d6831f0ea6241c4828b6f15f609bc3c48bad0e12008451082190b7e1912010cb750a3214fc2ca82bb17d2293a006c021014e2a0400d8a75000a010c53c8047003a1d4c4828b6f1f260032023c6970fed010e0538a81003629d466780b7003a1d4c4828bff029a020c5388cb90baa326a010c0a71502006c53a8a33063e1d4c4828b6f181600360a68a70800b0014012817905d2006c053800d03220cd402380210396073c22140218042010c0ca4047800a00940068335032205e417482090036029c013819b029a0052021c025040636cc0c94021804a05e40c98693125609244068047041d0056118821703a2) (ReplayFast.packedGroup 6 0x7e0a68003004600cc024901309ee2acc543854f0afa0c9402288b121161d4c23884d31ba610ec4838c59084e2e34060801f010212cc0598a508093008c7af8033004613dc2be80490a5a00dc809868f0d3a01140a38abd12ce01942388a3d108e100c4f383170cb6194c16840658a5a282c0a384e31479012601983250afa13dc011804920261a3c02288b121162a2423880591ba610ec2a7842718b21d4c259863312221d141bd805782fe1f5485f40498006008c88e403780064472019c397004703440a68033004a066c0ca817903a2008c2a4854d03be13dc01b820300921c4403680648093000c0f8821705d2195a01bc03303360744011854d03be024c0018033032a05e40478249036a066c0f8803d05d2025c13c8769123a232442386610a2a319a011c0030066066c012819502f207c410b8037013e015c1a18203056609f4183861d0cae1b9469e8f330c7e06dc024802280af015c0ef409f806e00cc0ca8179012602a4032c2490006080c01281f1042e09f437840378066066c012819502f200f417480650686025c0ef8075058a24a401b8450812f0c5404f811080cb000c01982e9041200f40cd8025032a05e40f8821700ca01d4162892903de092404b803783ea030c5e98b2f0dfe00da032c003004a07c410b8065011e025e32b820280cb0744124802500ca228c4948003036a07c444c85f915e2247448b88c9108e3ccc5d2866105b210241754065800618240f8403381a2053400180650066286c53f8a8114ee254c04b871121e225b451988cd09d1025e001809114fe29dc4a983930d3a28040478657146501960198a8114360c9453b804d0ea62ed4878805d800629fc4a9896d09c628ca019c14d000600cc2a78065064a01740e48a871522255c34e8a0312da026c04b82b306f6138c2898bdd0ca62032019c14d006502663888d2115f100ce0328325013200cc0558ab5150e28ec647821905be1d4c483890516ea2e344228b6f15f630a47c586a50482329a055c0330132019419281f70ea6241c4828b75171a2bec5ff8f3112f602ac5488a4500920acc10c85b7024102ae3a98907171a3cc45da80a11209028e3a9890517fe2dbc44c852a8067028c019805c81470264032805d012602a40518963156a282451d8e3f176a138a054c4f70afa1c4403640a3864a07dc3a98907120a2ed45c68f31026e028605084e3146902866478c290c8d02660018ab304e20174388857d09ee0234036c045116211c421f83991ade109a032c06d144601740328905029a2ffc57d8b6f128a28b450e889903fa25b41a18a150022174413b8a15145a1c44353866f0afa13dc182888f18d604543c4862117863682049cf2303f6020a02ec05d01260534001854f0c1a02440f081c9150e2a44365869d14062bc448e891710a22dbc047809b0b7e09041d6876081270174192814d012601740b590b08127000c02e8a8f203a000c559808d04e2000c10c8a43011f0cc404f408d800605ba02eca2d00ba01b62a78ec280bb01940a6805d1439019651187530d3a1a6c18a89f91432027c1a1405d800628ac5138a23128a241c4828b8d16de2ffc6148899238e1b8a02bc96d08a101360018a7f06f60a2201ccdc314ed00ce4b68274804f000c13840218b460e6a00fc003156605ac578401b8baa305c7d08429120a1f3c341401583960052006c3a109ad002e4fe86a1148d00265b78d9f0021000e0688002800b08a453c4003800a006c004809305b6002c019800300f9002e36f805c8007029c00280090006024c16d801b003a053410e875312221f5448788bf120a2ffc5b78907108a2dd436f8a5b1492293c50b913b1496023c00f8a5324e629249628a53129a292c0d18057064210cc2368463024a21241da81ab1ef5000e00280090dbe006c01382db00160654012807d00ba000a005c0050dbe002401382db0036002c02e80328017006c00e8bc30e0600140538a5b145e0d5c5248a4f0f4224145b78afb1ee60bf45e781d71e46294c34b81e318121e8448887d501190026002801b007205e40108009032a0194049807d056a00941d3800b03221e2c31d8dee8017024c04c807c801300e40028021012601f41778179004a006c053800d032218ec21b800b091e05341d3878b125e22fc4958191033608c410b81cb03a220344d792751d5a0b0c16084330012224c27387d90f1624ac6018191033608c410b81cb03a220344d7853505860b04098400b800a008400680930dbe002c8e7840f00ce0cb417287dd07864492010c03902f2029c0cd8025000a1b7c353827d040600840ca834305660194013807d06ca1e2c1a2892b125224c4111884710821f540e189c31cf221fc6b3850d250d009e00286df00da001436f80b30099008601c8025000a009c03e81790042064431d82030696019606d8039800a057c00280390126006c0538065074e440c050801d011e0a42050c093074e00341484065800a024c35380a10146156403280a9027e241c482884510822dbc6cb89f308fa20bc0cf90a48153019433780a1014600e405483290d1e063c50440a98ab21d4c4828b6f179e1a3c0a68a8680cb02840518559000a00e4049801b014e019400e8753120e2414422884116de023c5128a5306ca0c444d1408f81261c4404c814d010644ec0d184291975)))) (q (q (ReplayFast.packedGroup 6 0x1d4c483890516de2ffc7ef814d1912027c0888055181614cc3c3867902b901ce3a9890f117e24145b78907171a2dd400f864f0b320b843f8854b0ed62f5412f8be30dc6185c3dc40578ea624145b78907108a2e3450d80b312a629e40658af11b4a32241bd80291fbe07ac2ce845f0f721fd412e8e58803315641d28a1b0166254c53c837b14660eb427486770031012610380491546288453a80ad12be09a452791ef060e030437280bb10ce241c12a834d00ae1d4a024c207009215641d2835704a202cc895837b00e63d4c20240498ea6241c5c6816f02be161c024415f816603045244117822e082401e815f1f25004e4838905171a2dbc6d2801282eb289c8b48266828f02c434b808e802700b40098147072105be51080b5142e4524039914a82d302c40b3c6950151045e36e8d53022d057e6098af082ab13dc022908b013a374c922402392da008a00bc711002d05462fe845f07721e220a3cd9f06661e1c3c485d907a5000e00182928287000c1a9413f80060d42031c00300c503ce00180f28197000c065413780062da2098c0031861048e001823e810b000c04241218006112208ac00303910446001908e8217000c8a741098006094a07ec003220903d6001912681df000c1d440e98006440206dc00321650156001805481ab000c4b940d380062b02061c003040102f60018a42816f000c0f840b5800628aa059c00314fd02c60018aba815b000c55440ab80062b22054c00314d9027e0018a8e812f000c1ce409580061bf2049c0031565023e0018a1080a3000c52c404f8dae1b0a026cb8d18de2bc4250890516de25646418fdf08da217c43886d9009e1692024c00312e6296488082b506ca04bc68e89a3175a02948f8879907c209fc39588370552013c028887f1dd2033a01fc6c902d600be38880238d82048c3a1828d0561008638886c109ee08ec3a2861519f1007e05380068023072c010400781a2000c003801f046207c40ca819b0b3231bc48b8b6f00c608240bc80250022064419a86931f26064c12481cf03a100460018007003e08c40f8819503361664637891d1a7a09e400881df00ea155c28c40118336008c0e5801108ca0252011c14d0043000c012823103e20c640b381d08023000c0f882310b323dbc01e82e91725001e0088a77000e370a008c01d0006007c003917700222acc8418c731445004600f800722ee09dc3a98907171a009c7e982868013000c5548ac916de367c4b9908f00222a3a003c01d003e071c001800714fe007c53a8a771436254c3a9804d120e24145da80d1171a2dbc5408f3123ce36941da84e303d6099c51983af012618a42368be114f1001e001801f0042001c559908313962a82003c01f0042001c2ac8389000615644af8aa903961a745038069074a2a8c01f863b0566015c331400781a2007c3a98907171a008400380370d1e3f4c5514007803e1d4c4838b8d0042001c578816b0ea6241c5ba8f6f01fe2e347988bb5120a04dc04980a0800f000c337801f08aa25cc046806900062aa45648753120a2ffc5b7908f151e22a40048c291132001a010c00301a228ac5108a23145a0b840b583d50d1e0a2c50e401f8046007c0bc81910842000c02483430042152400f81790046064431d819b032a07c410b84f7005e09e41918249039e042402288b1101a422c012847110ba247425c8dd30876134c17f8f3118de2bc462c808104121684364810b016618bc12b402f89ee01240108549003e05e401181910c76065416582c9064609240228471080600bc00181f115d2198202cc18d02f1012600f8179004610640118021003e05e40c8863b03360124001819503e209e402b808f05ad015e28992c88093000c00f8023032205e4010869304920654159820309ee15240f8802f039e01144588331211611c402c8dd308763d1462c82790ed2344c3198057124500be0c8869304920acc10182b500fa13dc2a486c9007a073c0228059005d008600f81790046064421080d10046007c0c8819502f201241a1802106860c540cd8195000618ec3f9891703e21a4c12480971e0e19645784097817215f402288b1039e041421481d101a602c2010c00309ee064431d819b03e20ad415b82b905960b34164807d0d26092401086d716f6100c2be81cf02a2422a010c00303221a4c124802509ee18ec0f8821700421b2401e86d50cb204ec28e81d1112a34f47568b6f123a18bc637878b0afa22c484580b30b2a174414f4021804224743b685a307362dea010c8c91a7a1984010851a811f1fcc42140498092007c0118179032218ec001819503e21fcc48b884304f21da432d82d48093000c00f8023032205e4349824909ee18ec0ca81f100921b5c0db8f31123a232433084030afa360a024c01f032a0acc1018023032205e43498249039e000c0f8817903360124012819103a23ab4047404992f6168c05e80491a7d023e00182b9056e09240128179033607c410b839b011e147469e891d0c8e1684637408f800607441598203004a13dc0cd81f1042e02e42be80451162422c198810508e210a421d80d3084e14dc2478c030c8d01b61c185a3017a03f2024c3830b46012428d40658706168c05e889c8093227c69e884b123a0b7432f876c803f007c011889a803f0344011801f1ebd00ce08c8c6b0165) (q (ReplayFast.packedGroup 6 0x1bfc151807e800700b40ca801f0026000c0204071a0a61cac73740418026007c0a68040800724f405b807d018224a4433884f06e20094337864f1792074481e82030766386443080d70cfe000c5d6827b021901b627b80b7018224a443380250afa0e9c4d190530ba230b2016c01f00260014026802c8083020c0538c61008101860f98b1e80a730dc036404d829a029c026808700a60106030804080a706241f684f70afa0c143198be5034e399c041404d814e0134030805300db17ec0414053829a022c020c083008207ec19e404d89ee15f460d8c37122604e2016c02d015628b452d80c1120e05345488fa11ca500b600f864f005a02d450b814d2292029c1d38a1d016a251450d8c8f0a9e3e8448c8907120a24446628b75171a1f54026825b0f7101365ff8b6f016a040450e89451436323c6148f8b113214ac29d87090f1100b6002814d005a027c02880e906ca04bc4d18d1d19060ad45d680a523e20f8439588110c1a029c0c280b3022a0d52016c14d000a004c00f9149009a029c0488753120e0304024802c809b183427b802b0afa013436e80530042170c1bc82af0062069c02bc3ed11b1013601680c110ce241c494875303c20e9c8f883e11a3a1c245d682a300ee1bfc680905a805b25345248a4b005a295200cc6a1011d004e00f80190682004c05b8217032a00940c8814d03a213b41018043041200f419a864315e2247448f8917101a238c5b782b71bda320c4ac878901d6088c1cf824b06b20d8408c809680871b7401981710502015a009c019014e007c0098abd150202ac4bb8a2d06f6053454885e30a9e3e846398919120e24442d187d500862b0c32182f71df2086440082b9024a10cc0b28c1680871b2432786a702e2052c7bb87b9063600c4125825b00ce0e7c61e8082802700640538013128a286c05a8a25029a28742a78fa1120e24144888b75171a2dbc5ff87d51f1622647ef852b06fa2464369825b144e0e7c05d4013814e001400f8043029a004c4b380b1156e29e4544837b005b323c2a78fa11232241c4828bb50da62e34614862f04cd004e00980d50166027c08a80d31f423ab4321890d120a086480888d516de0adc15c8fdf190615d403c86971772208c0cc40138c1a193c02680130ea601cc2a4806d0121004e1bd8907120a24445ba8b8d16de1f5407f897b15e231bc7ef87990942004c01683ff082a1a5c41e8815030a3fd2009c1e115161ee46148012809b18344a98a7114f601343a986970a92280486f806d89ee017c458804507d6136c46183050672019a026c37b120e24144888b8d16de1f545788c6f005a25647ef8c83094201e429c883d02661a5c7fa40438032029c019814d00862a244b380b114f23e845da8267073e015a021c005003e00640a680a70086059c002801f0dba05c402f810880871b740b880330d4e193c026806d00c2010a036c64f0d4e1b740b8804d006601b4021404d8c1a29c402687530d2e437c02f8a00808701cc038804280e73e841164043920e2ed45ba80ff09c6010a038cad900620fb40c480e302f901b636e817100bf13dc089404d809a241a00cc0a700322a040558025145a296c06089071f4205345484019814e00143068019032a06440cd807d016e0304494886706e20ad403683a71a3a1e641f08bad0e1a100200cc0a7029a017c0b482990122006202fc14d014e001427b805f016a02cc04f805101d23e841b2836e80bf452402f89451436289450b8a1d074e153c7d08cc5123224144888b6f0faa27cc12d80a280bf4524306801f00be0304433890712521d4c2a483a7134634741ef85d10dfe0a8c182904480bf4524529894d14962924647854f1f4203cc7568919120a24445da85a30c8e09645b787d503ba05647ef840080bb16546164055874e24140ab8b6f13e61d82024c6dd257100be34b869513fd00a606783de80331d4c48380c1248d001600280b7014e09e40a680118022066a002c005015a28841bd8aab12be029c0e38a750ea631cc4828911176a168c5b787d50c3a1e641d7814d150a30a4295801388be39bc0ee4005814e071c0248005014e006400280a7038e1d4c00980c3029a031c4838b8d15e21b240178c730b3245744a980288027029c0e38013009302ac0908c731459004e053800500260066059814d00a9004e0a680c7038e1d4c483805f176a017400c81f70092004c0ba4019838e1d4c4828bff16de241c5c68bd315c2006449e8d5d0ed6047c5dd405d8ea6241c5c68bb5120a25b402e81f70b3202841c0876a80bf2e348a5816f0b32057a02ac01b013d004e2a580130e5204b2024d1870026457200cc59922ba042c4a983c90baa2f3c37f83330d06058c6c94005814e001405b80250462066c2cc827900c60cd421b805e800b029c024801900e2029c00c8005028e15640394019814e006405b80250462066c2cc827900c600f419a8c1500be0e7c13e9005063100660538019009302ac5558121145a05b46394019840e029c02480191546288453a80ad12be0dec02a875318e62464483890d120a24445da85a10b462e343f488d516de1f5413384e31fbe1e641cf80bb17ce2a940878643005a1f2c3718569103a130c5dc86bb032e079205dc03300af457c041405592be02b41d284ed1471006600f80a70c9e006402b80730162) (ReplayFast.packedGroup 6 0x603c81a70cce1994000820c80f7030c5aa870a80ef01e416980af1e4501c60a6809080bb420c34d91a2808f008c13a801f0046053402d403f85760ecc7bc83bb0c4100c6001808303f607143428db70351008e068802309ee00fc053805d003e00c40a6857d00f61b240238be5060a0fb40294047808e026c03b80711fb224744288ff70a5e0e3203dc00318d603240c586dd0d920f3400f830507ba17441f683eb0c721cf40fc850b00e23d3448c407180ee31e40a44031803e008c02e8021014e00fc27b814d0afa00c4038807988ba000a038c70302d6011c04d807100ee1654076814905461f4c60a404782d6011a018c0230afa007c0a6805d0042029c01f84f700f223fc033830507da0fac49e84a7006101e60b581a700e2011e48c8b8b008e462a038c01f013601c43198189127a1d1415180ed00ef32fc52440718ba20fb41f5893d00621d1414782a30d1603b421481a280bb008c02e807100e7000c27b857d1e160cdc022822108e212cc04a40718006017401191fb18d50176011801f00ab000c27b857d066e01144588cef03da10fc02a80c51099015649e9031006101360d383ed078d011e3a9890716ea00bc4828b8d1fb22dbc5248a4b14a2320c8e3804398521b8a01fc003003e00d401184f70afa0cb407d8309010e062466c80e3073e352c0818633018a165421f8c1b1a861a0c0b586ff182a052201ac11b0005008e0688003003e008c381803f008e08743a98907120a24445ba8b8d16de1f5401782f500861b240268b9b0cca117447f80350806019c84480ef024e265c5d6836b0f962f043cc8150809b08743a98907171a0bd4364890516de010c48887d50e06030c00f899b0e221d0c1518dce808f00fc0118703003e3dbc023800311fe1174033844518be2594344856b01ca0324193854714ca1b242e88363123236a40b64047933624745da81c70ea500fe001802309f6007c0158833043a1d4c4828b6f0086241c5c680c3003e00fc7ec404394b644ec4cb40238006030c00f8043008e08743a98907120a2dd45c68b6f05ea1b24011899b10f6199422e84031872422423084d721e5008e3888022808f119400f4043803e000c0158833019a0cb41848938806b1c4416986dd1c860a543458461027d007e068801e80533e1c001401f800600a400f8f0b021100a6001801f00522af434b8f0b142500a60538029008e294c53c8a3d00aa2adc01a8a89067e2634647854f05be1c1c38480430202161201ac04714a60dac0538a7900521c0c01a860d0a5a0f9c026891710ca24148f183e119c61d4c2ca817f14ce152470540558006011c5298029147a0aec0538a790e0600d4306801f0c9e1a9c5f98a0b00aa2dbc57d804d0cfe2eb4156405594a6259c48b886523c601047ec8d3500a9011e00180290e06029c00f814d00e201744828f0b00e6011a038c065003d01765b78afb0cfe255433b91b9061628fa014c0a700ba259c529913d14f20dac0a68a891f42323c2a787a7120e2414488804310822dbc3ea8c830051017600180a7029a1a540388091248e400402e40718d2e053401a80a7003e01940368a03140227f48b5831280db0cec001406580061b740ad405d9be22dc43a94035814e00d452d8aab026239c45404035814e00d434b805d140227f473a8a0680bb000c785801e80973c2c001403594a644f401a8aa2805f03fc4a9402d805e319200fc02d245e000c00f804b155a2a1c809805d1f4206b453b405da206258c5288907120a24440218b8d16de1f548738fd912aa096c02ac4a10f71012e00f868f12ce294c89e8a8906d6404c7af801314f2153c7d087a7123224144888043009e2dbc3ea85c707bd010e1d38cc48083168c1ba401f8096007c296802d0e0601045568ab514a228ec53b836b0576404c7af804315420154001803b0ea5010e7a980d880832bfc025802d0e06007c148868f147a3d7c021856309ee010201dc03b11610106306836b0a5a0f9c020891710ca478c02e83e0808729e45518559008501061d982bb16de2bec0208992809b294c51e83b305762dbc57d81e700833de45d6804080930124347908321cd0126551923723c5010e3a9890716ea1a3c5518a7905c2166432c851880830eec322402d81621a3c049401fa02600767af80139066000a003c2c70005001622380de8007000c1a180050cde050c009819504c20c8c37f87110e3224f4124807b007a009459783bf19ee01f2002c0d1003a00b40e88191004a065405b801f00060d0c17783230492001c00281df085e029c0cd854d1d5a0104104803d0c862bc448e89171806234c4068b6f18f62ee415b821b12a901060218048800f00b40ca80030646092400e8191003e0d0c003817900821082016c02d003a289400f80030686377402680051fc901360168396808315cc02f809d0b760552016c3250005007e00e801303a208c40c88025032a02dc001801f064609e41248117002100760018343003a04ec0ca401d827a000a009c01d00070344001400589ee15f402f88b1008a0cc426d88c31e8a019c0c580e08007001400f8013009a00b400f8005032a000c02081df02a602dc03e80c11252219c15a80250c1a053405381d10336153403283a7189a268c0388d1c808302dc03e80c110ce009427b806d0b2a069c09183a7189a))) (q (q (ReplayFast.packedGroup 6 0x3c0ef804b0499007e00080290056190c0cd8341004a080c13e8193182a435449485a10b460af45c687e90ed21acc1b1837d04460e441178ad6801f00140078015800201f40168065000b00040c88179000a110a009c029005616842d183b4800b00040c88013014e002c01e814d02f2009419a869103be082400a84f7000a01b402f88b1008a15f4039827d0326022426d874512623f4404182a30faa05fc00f83e306c6008a00ac001033618ec00a40138002016400080290056029c0cd8013004a01f41d3836b032205e431d814d03a200bc10782f903aa203448b85df0bba21744958fd917c60d1c33f804f050a11b2017c00102f201b42104013800201f4016819102f2018c0098442805b00040148025007a0cd467b4013800205e400984208057000410b4029800202da013cc830bf9000e5bf800280470b940014007800e02fa00fc1bd000500761968002800b0cdc001400181a2000c00e8001000a007c5bf8082803f000c06684c11f3e09b200ec0050002005e005800311fe11747cf8067023203247f19198801f000c47f81ba800b0014046800504ea001400b800f0292029c0a691730ea6241c5ba802f120a2dbc5c68001001605ac48c90fd003e2dbc8b9869d13f6283450191c70039007e51d8a87155e0df400ec2df0085005e00280a7029a005a00cc6c9004205aa00bd0fd0a9e4052007c001000a404c004c00301f60efc66c4005800a024c0048027003600da004c027000602b441980b3001e007c05e8e41120a0534004400f901e00da002c00f000a25fc0018001001605ac0d6813500e205343a98919120e24141bf837d16ea2e345b78bff005e1f8c01c85a10722005c34d9179155e28ec54385df085a054200bcb6f1462297c5348d6318520542005c01d01050016001800f0002002c19b8045003615f48fd822100ce005c0a6805f000a020c83881bd020a0b9405c8363000605ac022857d09ee11c4201801b035a226c00c851d17ae1da200cc003003606b444d80230281005e0018337008a08848fd806700360534019800500bd003e001800b0676003a005c00b003200a48bb8017026a01743a98b8f0fc5005e8bb80c3026a01747af8753002e241c3648c96803b000c019801c805306b400140198016003e00183370f463d7a005c0031066002c00c8977156a04c45228a8102da263c035890716ea2e340428be30dd21b541db800f0ca90066001800b066e011411088330002071c014802b02d60064034806119de091c56b8363072a246448b821516de1cbc1ea826e803300643f1891d176a04aa015c003000200cc00e80828053000c4198a7714ea226c5198069232a051200ec24315a23e7c37081ae8017000c41981cf006a226c2e5800b245d0066841868f01e9002e1ea8b0c80030344000400587b20fac1e280808003000c0008315000a45cc7c38001000a002c00c9173026a006e00191fb00aa31ac039401980060004002801f131e1c0c8b9800b0186007400d8215003204d44cb8b9b12521b245c682f48037000c00e800122e6007c18a80191f0e00a437f871102d6006a014c0031d0e3484062802901b6430a014c0290e921d041578099012900a60b984f8803b000c0009173003e0c5403488331e16011410a806119de08844cb824512522e3417a899b0d921c1200dc05d1829003600180c501ba040a002c0030016000418a87a3001a006c03c8ef3003a260c00289a71226061c0c4811d01f22f940338491018900160018ef30e360f443418005061900760018ef309ee15f407d8c1b0312038c06281028037000418a800b0f46003400d822504ea000c18a84f70afa30dc07d8309134e0624071817b073e040c31980c50b2a10fc3418d430dfe04dc60a400d803a000418a800b0f46006c7e5800d0449007600184530017000c000800b22e63c2c00e40238076000a00fc31f01790076000831f00dd0066001800122e60cbc4198134801700040058019044a006c0018001003a0c54809802d0d2e3bcc22e84f70afa23fc4fe8067025203240c5814f01f218cc06f85d11af21b2463c401d8652282a00cc00300160cec0258f5e80170004005801900370ca404740198002002c112814d1f9600360538329140e0f54500400b8006002c058868f1e16024a005c001062a002c0a680290092247448b8c0316de48bc879800d154629e41ea8a88801b1a3c33a82648017000c43d801c80030344000801f001a02a40558051001602f407e82bb014e02cc00d8ce28017000c005800d000202a443d8018801b0004005801f005602cc055805101aa19bc00680bd0576053404f81151f420b7c8088903120e24142ee8b6f15f600fc7bc8e1910b6192c3e4401b85f62412006c02b016601e447f8067006203ec0a6809f1f42006c48280ad16de01340068d1c801700040498027000202ac0498051003e19bc05380b3029a027c7d0890516de2bec00580bd057600fc31e87f2801700d4046400181a2011c01180a7000201c448c80410ea6241c5c680231fb2002a020c0f70005000600180470046029c00f8b7f00ee01e43648b9b0cca437403d80710ea6241c482884116de2bec000870300fe25dc52d8ac315022914080836b0da20aec6568349010e2e340204087882a1fba03fc0030cca2e6c3c486ff1ec61a140838f6d03fd) (ReplayFast.packedGroup 4 0x217442080f112522eb2003c001005209f4101819b004a05e4104803d05d200742d085a30026471c48e89171a7a20345b7851d057e007c3fa800680270004015820303360edc1c887f9003e24ac4948d3d0a1a001c28e400f80b60012006c0010012077c0bc800f08a100260148001014e05340e880d1002a1834012800509ee15f400d824900320024101827d063a0034009801d0b2a015c029401d800200a401582e90412066c0bc87e3182a307448e87090e0e177c179846280270004014802b05d2082413e8203033607440128179002610242888c15183a2e4c38487070bbe0aaa009c00100520ba4104827d04060744012817900261f8c60e891d0a5e1af2009c001005200ac13e820303a2066c2d085a3003a198410581b30422004c1c88813003e24ac49888510faa0d74180401f800200940138192803b0004014827d03a2009446288cf16de1f540c98bad190634d4384801308d900360008029000a006c2be84f701a20094005802100fa31ac0738c788013000401480050afa0074004830901f601f40c4800d19ee10fc26b40158052000406880a7033608c403185990fc6004648b892116de22fc0a680290002066c1188599004a074418c801103960f5a007c80f000b03440008005004a064400a80a70016082401e8335003e)) (q (ReplayFast.packedGroup 2 0x31e436480210079002606880290002029c031803d033608c42cc80110ecd001e000802901a200940bc80a703360014337814d03a200240ef80750a9a0034101827d000e1a9c388800b001e01f4124831d0026088c36086c920b231e467b81610bba0a1408640138052000403e836b041e080c48d8347054a) (ReplayFast.packedGroup 1 0x6880a7000e00040018082800300a40008007000a01e447f8067001213dc012857d002e012c182807d0ba2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458773 : (runProg 6 (evenMask 217) (s2458773,get4 s2458773 0) p2458773).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  intro h32 h45 h52 h58 h59 h61 h64 h76 h105 h120 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u96 := (R u32 Z1587 32)
  have u41 := (R u105 Z2064 105)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458773 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3425,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z947,Z4037,Z947,Z947⟩,(R u105 (R u65 Z1684 65) 105),Z2425⟩,⟨⟨(R u71 Z308 71),Z3651,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u7 Z1122 7),Z4122,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1884,Z2639⟩,⟨⟨(R u76 Z575 76),Z3841,(R u76 Z575 76),(R u76 Z575 76)⟩,(R Z1347 u59 59),(R u121 (R u105 Z2100 105) 121),Z2817⟩,⟨⟨(R u32 Z749 32),Z3945,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1499,(R u76 Z2269 76),(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3501,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z1003 u116 116),Z4055,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1733,(R Z2460 u64 64)⟩,⟨⟨Z368,Z3716,Z368,Z368⟩,⟨Z1158,Z4140,Z1158,Z1158⟩,(R u6 Z1925 6),(R u52 Z2667 52)⟩,⟨⟨Z625,Z3878,Z625,Z625⟩,Z1384,(R Z2143 u58 58),(R u120 Z2841 120)⟩,⟨⟨Z814,Z3963,Z814,Z814⟩,(R u32 Z1535 32),Z2346,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3559,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1045,Z4074,Z1045,Z1045⟩,Z1777,(R u57 Z2497 57)⟩,⟨⟨(R Z443 u12 12),Z3763,(R Z443 u12 12),(R Z443 u12 12)⟩,⟨(R u57 Z1234 57),Z4160,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u7 Z1971 7),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u70 Z667 70),Z3905,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1428,Z2203,(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨Z876,Z3983,Z876,Z876⟩,Z1573,Z2372,Z3321⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3602,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1086 70),(R Z4104 u45 45),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1826,(R Z2566 u58 58)⟩,⟨⟨(R u76 Z504 76),Z3805,(R u76 Z504 76),(R u76 Z504 76)⟩,Z1307,Z2011,(R u120 Z2782 120)⟩,⟨⟨(R u7 Z701 7),Z3924,(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R Z1480 u89 89) u125 125),Z2252,(R (R Z3104 u116 116) u122 122)⟩,⟨⟨Z913,Z4001,Z913,Z913⟩,(R (R u32 Z1610 32) u64 64),(R Z2404 u45 45),Z3376⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3445,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z952,Z4041,Z952,Z952⟩,Z1701,Z2433⟩,⟨⟨(R u71 Z312 71),Z3665,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1129 7),Z4126,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1895,(R (R (R Z2644 u113 113) u116 116) u123 123)⟩,⟨⟨(R u76 Z579 76),Z3860,(R u76 Z579 76),(R u76 Z579 76)⟩,Z1365,(R u121 (R u105 Z2107 105) 121),Z2821⟩,⟨⟨(R u76 Z772 76),Z3949,(R u76 Z772 76),(R u76 Z772 76)⟩,Z1513,Z2306,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3510,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1013,Z4060,Z1013,Z1013⟩,Z1746,Z2472⟩,⟨⟨(R u1 Z379 1),Z3722,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1186 u56 56),Z4145,(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R u70 Z1941 70),Z2701⟩,⟨⟨(R u6 Z635 6),Z3882,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u32 Z1393 32),Z2161,Z2846⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3967,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u32 Z1539 32),Z2356,(R u120 Z3295 120)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3569,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z1054 u69 69),Z4079,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1786,(R u57 Z2505 57)⟩,⟨⟨(R u76 Z459 76),Z3778,(R u76 Z459 76),(R u76 Z459 76)⟩,⟨Z1270,Z4167,Z1270,Z1270⟩,(R u7 Z1978 7),Z2753⟩,⟨⟨(R u70 Z674 70),Z3909,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1451 u61 61),Z2223,(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨Z884,Z3987,Z884,Z884⟩,Z1579,Z2378,Z3327⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3616,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1095 70),Z4108,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1846 u116 116),(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨Z512,Z3811,Z512,Z512⟩,(R (R Z1319 u89 89) u122 122),Z2038,Z2786⟩,⟨⟨(R u71 Z714 71),Z3928,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1484 32),Z2257,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z924,Z4005,Z924,Z924⟩,Z1640,Z2411,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3469,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u52 Z964 52),Z4046,(R u52 Z964 52),(R u52 Z964 52)⟩,Z1715,Z2439⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3691,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1144 71),Z4131,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1912 6),(R u52 Z2650 52)⟩,⟨⟨(R (R Z606 u5 5) u45 45),Z3864,(R (R Z606 u5 5) u45 45),(R (R Z606 u5 5) u45 45)⟩,(R Z1373 u123 123),Z2128,(R u120 Z2833 120)⟩,⟨⟨(R u1 Z795 1),Z3955,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1525,(R u105 Z2320 105),(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨Z88,Z3521,Z88,Z88⟩,⟨(R Z1027 u5 5),Z4065,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1757,Z2482⟩,⟨⟨(R u65 Z399 65),Z3752,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1210 u96 96),Z4150,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u70 Z1949 70),(R Z2721 u61 61)⟩,⟨⟨(R u6 Z647 6),Z3886,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u76 Z1409 76),Z2188,Z2858⟩,⟨⟨Z856,Z3973,Z856,Z856⟩,(R u32 Z1544 32),Z2361,Z3302⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3575,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u6 Z1065 6),Z4083,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1796,(R u52 Z2542 52)⟩,⟨⟨Z472,Z3786,Z472,Z472⟩,Z1277,(R u71 Z1994 71),Z2761⟩,⟨⟨Z682,Z3916,Z682,Z682⟩,Z1456,Z2228,Z3052⟩,⟨⟨Z894,Z3993,Z894,Z894⟩,(R Z1584 u96 96),Z2382,Z3335⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3620,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u70 Z1102 70),Z4113,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1851 u116 116),(R u52 Z2595 52)⟩,⟨⟨(R u76 Z557 76),Z3824,(R u76 Z557 76),(R u76 Z557 76)⟩,Z1325,Z2048,(R u120 Z2791 120)⟩,⟨⟨(R u71 Z723 71),Z3934,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1488,Z2261,Z3198⟩,⟨⟨Z929,Z4011,Z929,Z929⟩,(R u1 Z1653 1),Z2415,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3488,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z999 u116 116),Z4051,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1722,Z2450⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3710,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1152 71),(R Z4135 u45 45),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1920 6),(R u52 Z2657 52)⟩,⟨⟨Z616,Z3874,Z616,Z616⟩,Z1377,(R (R Z2138 u41 41) u58 58),(R u120 Z2837 120)⟩,⟨⟨(R u1 Z806 1),Z3959,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1530 u96 96),Z2341,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3546,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1037,Z4069,Z1037,Z1037⟩,Z1771,Z2487⟩,⟨⟨Z421,Z3758,Z421,Z421⟩,⟨(R u57 Z1226 57),Z4155,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1958,(R Z2725 u61 61)⟩,⟨⟨(R u6 Z653 6),Z3898,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1416,(R Z2195 u59 59),(R u120 Z2894 120)⟩,⟨⟨Z866,Z3977,Z866,Z866⟩,Z1552,Z2367,Z3317⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3589,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1073 6),Z4088,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1801,(R u52 Z2553 52)⟩,⟨⟨(R Z495 u12 12),Z3794,(R Z495 u12 12),(R Z495 u12 12)⟩,(R Z1293 u58 58),(R u71 Z2002 71),(R Z2776 u56 56)⟩,⟨⟨(R u7 Z694 7),Z3920,(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1476 u89 89) u125 125),Z2235,(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨Z900,(R Z3997 u45 45),Z900,Z900⟩,(R u32 Z1593 32),Z2390,Z3351⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3635,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u7 Z1113 7),Z4117,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R (R Z1876 u5 5) u45 45),Z2606⟩,⟨⟨(R u76 Z569 76),Z3835,(R u76 Z569 76),(R u76 Z569 76)⟩,Z1339,Z2059,Z2796⟩,⟨⟨(R u71 Z730 71),Z3938,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1493 32),(R u76 Z2265 76),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z937,Z4032,Z937,Z937⟩,(R u65 Z1673 65),Z2420,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3427,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z949,Z4038,Z949,Z949⟩,Z1693,Z2427⟩,⟨⟨(R u71 Z309 71),Z3654,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u7 Z1124 7),(R Z4123 u45 45),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1886,(R (R (R Z2641 u113 113) u116 116) u123 123)⟩,⟨⟨(R u76 Z576 76),Z3854,(R u76 Z576 76),(R u76 Z576 76)⟩,Z1353,(R u121 (R u105 Z2102 105) 121),Z2818⟩,⟨⟨(R u32 Z755 32),Z3946,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1500,Z2270,Z3211⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3505,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1004,Z4056,Z1004,Z1004⟩,Z1736,(R Z2461 u64 64)⟩,⟨⟨(R u1 Z370 1),Z3718,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1163,Z4141,Z1163,Z1163⟩,(R u70 Z1935 70),(R (R u52 Z2672 52) u56 56)⟩,⟨⟨(R Z627 u69 69),Z3879,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u32 Z1386 32),(R u105 Z2148 105),Z2843⟩,⟨⟨(R u65 Z821 65),Z3964,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1536 32),Z2348,Z3291⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3563,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1048,Z4075,Z1048,Z1048⟩,Z1778,(R u57 Z2499 57)⟩,⟨⟨(R u76 Z448 76),Z3773,(R u76 Z448 76),(R u76 Z448 76)⟩,⟨(R u57 Z1235 57),Z4161,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u7 Z1973 7),(R Z2750 u125 125)⟩,⟨⟨(R u70 Z668 70),Z3906,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1433,(R u105 Z2211 105),(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨Z878,Z3984,Z878,Z878⟩,Z1575,Z2374,Z3323⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3613,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1089 70),Z4105,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1830,Z2586⟩,⟨⟨(R u76 Z506 76),Z3806,(R u76 Z506 76),(R u76 Z506 76)⟩,Z1309,Z2016,(R u120 Z2783 120)⟩,⟨⟨(R u7 Z703 7),Z3925,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1481,Z2254,Z3158⟩,⟨⟨Z916,Z4002,Z916,Z916⟩,(R (R u32 Z1611 32) u64 64),(R Z2406 u45 45),Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3446,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u52 Z955 52),Z4042,(R u52 Z955 52),(R u52 Z955 52)⟩,Z1704,Z2434⟩,⟨⟨(R u71 Z313 71),Z3670,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1130 7),Z4127,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1900 u69 69),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨Z580,Z3861,Z580,Z580⟩,(R (R Z1370 u89 89) u123 123),(R u121 (R u105 Z2109 105) 121),Z2823⟩,⟨⟨(R u76 Z778 76),Z3950,(R u76 Z778 76),(R u76 Z778 76)⟩,Z1514,(R u105 Z2307 105),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3512,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1019,Z4061,Z1019,Z1019⟩,Z1748,Z2473⟩,⟨⟨(R u1 Z382 1),Z3743,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u120 Z1193 120),Z4146,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R u70 Z1944 70),Z2704⟩,⟨⟨(R u6 Z638 6),Z3883,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1403,(R Z2169 u122 122),Z2847⟩,⟨⟨Z845,Z3968,Z845,Z845⟩,(R u32 Z1540 32),Z2357,Z3296⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3570,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1057,Z4080,Z1057,Z1057⟩,Z1789,(R u57 Z2506 57)⟩,⟨⟨(R u76 Z460 76),Z3780,(R u76 Z460 76),(R u76 Z460 76)⟩,Z1271,(R u71 Z1988 71),Z2758⟩,⟨⟨(R u70 Z676 70),Z3910,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1452 u61 61),Z2224,(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨Z886,Z3988,Z886,Z886⟩,(R Z1581 u96 96),Z2379,Z3328⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3617,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1097 70),Z4110,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1848 u116 116),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z516,Z3816,Z516,Z516⟩,(R (R Z1320 u89 89) u122 122),Z2042,Z2787⟩,⟨⟨(R u71 Z717 71),Z3929,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1485 32),(R u76 Z2258 76),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z925,Z4006,Z925,Z925⟩,(R u1 Z1644 1),Z2412,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3470,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z972,Z4047,Z972,Z972⟩,Z1716,Z2442⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3696,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1146 71),(R Z4132 u45 45),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1914 6),(R u52 Z2651 52)⟩,⟨⟨Z609,Z3866,Z609,Z609⟩,(R (R Z1374 u89 89) u123 123),Z2130,(R u120 Z2834 120)⟩,⟨⟨(R u1 Z798 1),Z3956,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1526,(R Z2326 u125 125),Z3245⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3522,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1028 u5 5),Z4066,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1760,Z2483⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3754,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,⟨(R u57 Z1220 57),Z4151,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u70 Z1950 70),(R Z2722 u61 61)⟩,⟨⟨(R u6 Z648 6),Z3895,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1410,(R (R Z2191 u41 41) u59 59),(R u120 Z2887 120)⟩,⟨⟨Z858,Z3974,Z858,Z858⟩,Z1547,Z2363,(R u120 Z3304 120)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3577,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1067 6),Z4084,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1798,(R u52 Z2545 52)⟩,⟨⟨Z474,Z3787,Z474,Z474⟩,Z1286,(R u71 Z1997 71),Z2762⟩,⟨⟨Z686,Z3917,Z686,Z686⟩,Z1457,Z2229,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨Z896,Z3994,Z896,Z896⟩,(R Z1585 u96 96),Z2387,Z3337⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3623,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1103 70),(R Z4114 u45 45),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1852,(R u52 Z2597 52)⟩,⟨⟨(R u76 Z558 76),Z3825,(R u76 Z558 76),(R u76 Z558 76)⟩,Z1328,(R u120 Z2049 120),(R u120 Z2792 120)⟩,⟨⟨(R u71 Z726 71),Z3935,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1490,(R u76 Z2262 76),Z3199⟩,⟨⟨Z931,Z4012,Z931,Z931⟩,(R u1 Z1656 1),Z2416,Z3410⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3491,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1000 u116 116),Z4052,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1725,(R Z2456 u64 64)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3712,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1153 71),(R Z4137 u45 45),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1921 6),(R u52 Z2661 52)⟩,⟨⟨Z618,Z3875,Z618,Z618⟩,Z1379,(R (R Z2140 u41 41) u58 58),(R u120 Z2838 120)⟩,⟨⟨(R u1 Z808 1),Z3960,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1531 u96 96),Z2342,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3548,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1039,Z4070,Z1039,Z1039⟩,Z1773,(R u57 Z2490 57)⟩,⟨⟨Z431,Z3759,Z431,Z431⟩,⟨(R u57 Z1229 57),Z4156,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u7 Z1965 7),(R Z2726 u61 61)⟩,⟨⟨Z656,Z3900,Z656,Z656⟩,(R u76 Z1417 76),(R (R Z2196 u41 41) u59 59),(R u120 Z2899 120)⟩,⟨⟨Z868,Z3978,Z868,Z868⟩,Z1553,Z2368,Z3318⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3591,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u6 Z1074 6),Z4089,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1804,(R u52 Z2554 52)⟩,⟨⟨(R Z496 u12 12),Z3800,(R Z496 u12 12),(R Z496 u12 12)⟩,(R Z1294 u58 58),(R u71 Z2003 71),(R Z2779 u56 56)⟩,⟨⟨(R u7 Z695 7),(R Z3921 u45 45),(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R Z1477 u89 89) u125 125),Z2237,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z902,(R Z3998 u45 45),Z902,Z902⟩,(R u32 Z1599 32),Z2392,Z3372⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3641,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u7 Z1116 7),Z4118,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1880,Z2607⟩,⟨⟨(R u76 Z570 76),Z3837,(R u76 Z570 76),(R u76 Z570 76)⟩,(R Z1344 u59 59),(R u121 (R u105 Z2093 105) 121),Z2797⟩,⟨⟨(R u71 Z732 71),Z3940,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1494 32),Z2266,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z939,Z4033,Z939,Z939⟩,(R u105 (R u65 Z1675 65) 105),Z2421,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3441,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z950,(R Z4039 u45 45),Z950,Z950⟩,Z1695,Z2430⟩,⟨⟨(R u71 Z310 71),Z3661,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1126 7),Z4124,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1890,(R (R (R Z2642 u113 113) u116 116) u123 123)⟩,⟨⟨(R u76 Z577 76),Z3858,(R u76 Z577 76),(R u76 Z577 76)⟩,Z1354,(R u121 (R u105 Z2104 105) 121),Z2819⟩,⟨⟨(R Z761 u12 12),Z3947,(R Z761 u12 12),(R Z761 u12 12)⟩,Z1506,(R u105 Z2303 105),Z3231⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3508,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1006,Z4057,Z1006,Z1006⟩,Z1741,Z2467⟩,⟨⟨(R u1 Z373 1),Z3719,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u32 Z1168 32),Z4142,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u70 Z1938 70),(R (R u52 Z2673 52) u56 56)⟩,⟨⟨(R Z628 u69 69),Z3880,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u32 Z1388 32),(R u105 Z2150 105),Z2844⟩,⟨⟨(R u65 Z824 65),Z3965,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1537 32),(R Z2351 u45 45),(R u120 Z3292 120)⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3564,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R Z1051 u69 69),Z4076,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1780,(R u57 Z2502 57)⟩,⟨⟨(R u76 Z450 76),Z3775,(R u76 Z450 76),(R u76 Z450 76)⟩,⟨Z1237,Z4165,Z1237,Z1237⟩,(R u7 Z1976 7),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u70 Z670 70),Z3907,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1449,Z2214,(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z880,Z3985,Z880,Z880⟩,Z1576,Z2376,Z3324⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3614,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1091 70),Z4106,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1832,(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨(R u76 Z507 76),Z3809,(R u76 Z507 76),(R u76 Z507 76)⟩,(R (R Z1317 u89 89) u122 122),Z2022,Z2784⟩,⟨⟨(R u7 Z704 7),Z3926,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u32 Z1482 32),Z2255,Z3178⟩,⟨⟨Z919,Z4003,Z919,Z919⟩,(R (R u32 Z1612 32) u64 64),Z2409,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3452,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u52 Z958 52),Z4043,(R u52 Z958 52),(R u52 Z958 52)⟩,Z1707,Z2435⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3689,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u71 Z1139 71),Z4129,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1901 u69 69),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3862,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,(R (R Z1371 u89 89) u123 123),(R u105 Z2112 105),Z2824⟩,⟨⟨(R Z789 u96 96),Z3951,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1516,(R u105 Z2309 105),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3517,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1022,Z4062,Z1022,Z1022⟩,Z1751,Z2477⟩,⟨⟨(R Z391 u41 41),Z3746,(R Z391 u41 41),(R Z391 u41 41)⟩,⟨(R u120 Z1196 120),Z4147,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R u70 Z1946 70),Z2707⟩,⟨⟨(R u6 Z642 6),Z3884,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u76 Z1404 76),Z2170,Z2849⟩,⟨⟨Z847,Z3969,Z847,Z847⟩,(R u32 Z1541 32),Z2358,(R u120 Z3298 120)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3572,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u6 Z1060 6),(R Z4081 u45 45),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1794,Z2511⟩,⟨⟨(R u76 Z463 76),Z3782,(R u76 Z463 76),(R u76 Z463 76)⟩,Z1272,(R u71 Z1991 71),Z2759⟩,⟨⟨(R u70 Z677 70),Z3911,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1453 u61 61),Z2225,(R u57 Z2927 57)⟩,⟨⟨Z889,Z3991,Z889,Z889⟩,(R Z1582 u96 96),Z2380,Z3331⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3618,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1099 70),Z4111,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1849 u116 116),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z519,Z3817,Z519,Z519⟩,(R Z1321 u122 122),(R u120 Z2043 120),Z2788⟩,⟨⟨(R u71 Z720 71),Z3930,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1486,(R u76 Z2259 76),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z926,Z4009,Z926,Z926⟩,(R u1 Z1647 1),Z2413,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3472,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z978,Z4048,Z978,Z978⟩,Z1720,Z2444⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3707,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1148 71),(R Z4133 u45 45),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1915 6),(R u52 Z2655 52)⟩,⟨⟨Z610,Z3868,Z610,Z610⟩,Z1375,Z2132,(R u120 Z2835 120)⟩,⟨⟨(R u1 Z802 1),Z3957,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1528 u96 96),Z2329,Z3247⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3524,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1032,Z4067,Z1032,Z1032⟩,Z1763,Z2485⟩,⟨⟨(R u65 Z405 65),Z3756,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u57 Z1223 57),Z4152,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1951 70),Z2723⟩,⟨⟨(R u6 Z650 6),Z3896,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u76 Z1411 76),(R (R Z2193 u41 41) u59 59),(R u120 Z2888 120)⟩,⟨⟨Z860,Z3975,Z860,Z860⟩,Z1549,Z2365,(R u120 Z3307 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3578,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1069 6),Z4085,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1799,Z2547⟩,⟨⟨Z490,Z3789,Z490,Z490⟩,(R Z1291 u58 58),(R u71 Z1999 71),Z2770⟩,⟨⟨(R u7 Z688 7),Z3918,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1462,Z2231,Z3097⟩,⟨⟨Z897,Z3995,Z897,Z897⟩,(R u32 Z1588 32),Z2388,Z3339⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3632,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1105,Z4115,Z1105,Z1105⟩,Z1864,(R u52 Z2600 52)⟩,⟨⟨(R u76 Z561 76),Z3830,(R u76 Z561 76),(R u76 Z561 76)⟩,Z1334,(R u120 Z2051 120),(R u120 Z2793 120)⟩,⟨⟨(R u71 Z727 71),Z3936,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1491,Z2263,Z3200⟩,⟨⟨Z933,Z4013,Z933,Z933⟩,(R Z1661 u41 41),Z2418,Z3412⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3498,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z1001 u116 116),Z4053,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1730,(R Z2458 u64 64)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3713,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1155 71),(R Z4138 u45 45),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1923 6),(R u52 Z2662 52)⟩,⟨⟨Z619,Z3876,Z619,Z619⟩,(R u32 Z1380 32),(R (R Z2141 u41 41) u58 58),(R u120 Z2839 120)⟩,⟨⟨(R u1 Z809 1),(R Z3961 u45 45),(R u1 Z809 1),(R u1 Z809 1)⟩,(R Z1533 u96 96),Z2343,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3550,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1041,Z4071,Z1041,Z1041⟩,Z1774,(R u57 Z2493 57)⟩,⟨⟨Z440,Z3760,Z440,Z440⟩,⟨(R u57 Z1231 57),Z4157,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u7 Z1967 7),Z2730⟩,⟨⟨(R u70 Z661 70),Z3901,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u76 Z1421 76),(R u105 Z2198 105),(R u120 Z2900 120)⟩,⟨⟨Z873,Z3981,Z873,Z873⟩,Z1571,Z2369,Z3319⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3593,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u6 Z1076 6),Z4102,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u52 Z1811 52),(R u52 Z2557 52)⟩,⟨⟨(R u76 Z501 76),Z3801,(R u76 Z501 76),(R u76 Z501 76)⟩,(R Z1295 u58 58),(R u71 Z2004 71),(R u120 Z2780 120)⟩,⟨⟨(R u7 Z697 7),(R Z3922 u45 45),(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1478 u125 125),Z2240,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨Z903,Z3999,Z903,Z903⟩,(R u32 Z1601 32),Z2399,Z3373⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3642,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u7 Z1118 7),Z4120,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1881,Z2613⟩,⟨⟨(R u76 Z572 76),Z3839,(R u76 Z572 76),(R u76 Z572 76)⟩,(R Z1345 u59 59),(R u121 (R u105 Z2096 105) 121),Z2804⟩,⟨⟨Z735,Z3941,Z735,Z735⟩,(R u32 Z1496 32),(R u76 Z2267 76),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z942,Z4034,Z942,Z942⟩,(R u65 Z1679 65),Z2422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3443,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z951,Z4040,Z951,Z951⟩,Z1698,Z2432⟩,⟨⟨(R u71 Z311 71),Z3663,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1127 7),Z4125,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1892,(R (R Z2643 u113 113) u116 116)⟩,⟨⟨(R u76 Z578 76),Z3859,(R u76 Z578 76),(R u76 Z578 76)⟩,Z1356,(R u121 (R u105 Z2106 105) 121),Z2820⟩,⟨⟨(R u76 Z766 76),Z3948,(R u76 Z766 76),(R u76 Z766 76)⟩,Z1512,Z2304,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3509,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1008,Z4058,Z1008,Z1008⟩,Z1744,Z2469⟩,⟨⟨(R u1 Z376 1),Z3721,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u32 Z1174 32),Z4144,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u70 Z1940 70),Z2700⟩,⟨⟨Z633,Z3881,Z633,Z633⟩,Z1390,(R u105 Z2152 105),Z2845⟩,⟨⟨(R u65 Z830 65),Z3966,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1538 32),(R Z2353 u45 45),Z3293⟩⟩,⟨⟨⟨Z190,Z3566,Z190,Z190⟩,⟨(R Z1053 u69 69),Z4078,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1784,(R u57 Z2503 57)⟩,⟨⟨(R u76 Z451 76),Z3776,(R u76 Z451 76),(R u76 Z451 76)⟩,⟨Z1269,Z4166,Z1269,Z1269⟩,(R u7 Z1977 7),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u70 Z673 70),Z3908,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1450 u61 61),(R Z2221 u123 123),(R u120 Z2909 120)⟩,⟨⟨Z882,Z3986,Z882,Z882⟩,Z1578,Z2377,Z3325⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3615,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1093 70),Z4107,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1836,(R (R (R Z2589 u113 113) u116 116) u122 122)⟩,⟨⟨(R u76 Z510 76),Z3810,(R u76 Z510 76),(R u76 Z510 76)⟩,(R (R Z1318 u89 89) u122 122),(R Z2034 u56 56),Z2785⟩,⟨⟨(R u7 Z706 7),Z3927,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1483 32),(R u76 Z2256 76),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z921,Z4004,Z921,Z921⟩,(R (R u32 Z1613 32) u64 64),Z2410,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3454,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u52 Z960 52),Z4045,(R u52 Z960 52),(R u52 Z960 52)⟩,Z1710,Z2436⟩,⟨⟨Z315,Z3690,Z315,Z315⟩,⟨(R u71 Z1142 71),Z4130,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1905,(R u52 Z2649 52)⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3863,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,(R (R Z1372 u89 89) u123 123),Z2117,(R Z2829 u56 56)⟩,⟨⟨Z792,Z3952,Z792,Z792⟩,Z1517,(R u105 Z2315 105),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3519,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1025 u5 5),Z4063,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1754,Z2480⟩,⟨⟨(R u65 Z396 65),Z3750,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u120 Z1202 120),Z4148,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u70 Z1947 70),Z2713⟩,⟨⟨(R u6 Z644 6),Z3885,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1405,Z2177,Z2850⟩,⟨⟨Z854,Z3970,Z854,Z854⟩,(R u32 Z1543 32),Z2359,(R u120 Z3301 120)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3574,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u6 Z1063 6),Z4082,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1795,Z2541⟩,⟨⟨Z466,Z3783,Z466,Z466⟩,Z1275,(R u71 Z1993 71),Z2760⟩,⟨⟨(R u70 Z679 70),Z3912,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1454 u61 61),Z2226,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z892,Z3992,Z892,Z892⟩,(R Z1583 u96 96),Z2381,Z3333⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3619,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u70 Z1100 70),Z4112,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1850 u116 116),Z2594⟩,⟨⟨Z526,Z3823,Z526,Z526⟩,Z1322,(R u120 Z2045 120),(R u120 Z2790 120)⟩,⟨⟨(R u71 Z721 71),Z3933,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1487,Z2260,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z928,Z4010,Z928,Z928⟩,(R u1 Z1650 1),Z2414,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3477,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z988,Z4049,Z988,Z988⟩,Z1721,Z2448⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3708,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1150 71),(R Z4134 u45 45),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1918 6),(R u52 Z2656 52)⟩,⟨⟨Z612,Z3873,Z612,Z612⟩,(R u32 Z1376 32),Z2135,(R u120 Z2836 120)⟩,⟨⟨(R u1 Z804 1),Z3958,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1529 u96 96),Z2340,Z3257⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3545,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1034,(R Z4068 u45 45),Z1034,Z1034⟩,Z1769,Z2486⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3757,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,⟨(R u57 Z1225 57),Z4153,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1952,(R Z2724 u61 61)⟩,⟨⟨(R u6 Z651 6),Z3897,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u76 Z1415 76),(R (R Z2194 u41 41) u59 59),(R u120 Z2889 120)⟩,⟨⟨Z863,Z3976,Z863,Z863⟩,Z1550,Z2366,(R Z3313 u96 96)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3579,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u6 Z1071 6),Z4087,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1800,Z2548⟩,⟨⟨Z493,Z3792,Z493,Z493⟩,(R Z1292 u58 58),(R u71 Z2000 71),Z2771⟩,⟨⟨(R u7 Z691 7),Z3919,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1475 u89 89),Z2234,(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨⟨Z898,Z3996,Z898,Z898⟩,(R u32 Z1590 32),Z2389,Z3341⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3633,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1110,Z4116,Z1110,Z1110⟩,(R (R Z1874 u5 5) u45 45),(R u52 Z2601 52)⟩,⟨⟨(R u76 Z563 76),Z3833,(R u76 Z563 76),(R u76 Z563 76)⟩,Z1336,(R u120 Z2054 120),(R u120 Z2794 120)⟩,⟨⟨(R u71 Z729 71),Z3937,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1492 32),(R u76 Z2264 76),Z3204⟩,⟨⟨Z935,Z4014,Z935,Z935⟩,(R u65 Z1670 65),Z2419,Z3413⟩⟩⟩,⟨⟨⟨⟨Z35,Z3500,Z35,Z35⟩,⟨(R Z1002 u116 116),(R Z4054 u45 45),(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1731,(R Z2459 u64 64)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3715,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1156 71),(R Z4139 u45 45),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1924 6),(R u52 Z2663 52)⟩,⟨⟨Z622,Z3877,Z622,Z622⟩,(R u32 Z1382 32),(R (R Z2142 u41 41) u58 58),(R u120 Z2840 120)⟩,⟨⟨(R u1 Z811 1),(R Z3962 u45 45),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1534,Z2345,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3557,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1043,Z4072,Z1043,Z1043⟩,Z1775,(R u57 Z2496 57)⟩,⟨⟨(R Z442 u12 12),Z3762,(R Z442 u12 12),(R Z442 u12 12)⟩,⟨(R u57 Z1232 57),Z4159,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u7 Z1968 7),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u70 Z664 70),Z3902,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1423 u96 96),Z2201,(R u120 Z2905 120)⟩,⟨⟨Z875,Z3982,Z875,Z875⟩,Z1572,Z2371,Z3320⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3596,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u6 Z1077 6),Z4103,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1821,Z2560⟩,⟨⟨(R u76 Z503 76),Z3803,(R u76 Z503 76),(R u76 Z503 76)⟩,Z1306,Z2005,(R u120 Z2781 120)⟩,⟨⟨(R u7 Z700 7),Z3923,(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R Z1479 u89 89) u125 125),Z2251,(R (R Z3103 u116 116) u123 123)⟩,⟨⟨Z907,Z4000,Z907,Z907⟩,(R (R u32 Z1609 32) u64 64),Z2401,Z3375⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3645,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u7 Z1120 7),Z4121,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1883,(R Z2620 u59 59)⟩,⟨⟨(R u76 Z574 76),Z3840,(R u76 Z574 76),(R u76 Z574 76)⟩,(R Z1346 u59 59),(R u121 (R u105 Z2098 105) 121),Z2806⟩,⟨⟨Z739,Z3942,Z739,Z739⟩,(R u32 Z1497 32),(R u76 Z2268 76),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z945,Z4036,Z945,Z945⟩,(R u105 (R u65 Z1681 65) 105),Z2424,Z3424⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458773 ok2458773)

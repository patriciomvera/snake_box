import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2314743 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 3227941) (lf 548871) (lf 548871)) (node (lf 128105521160357) (lf 12886392896) (lf 128105521160357) (lf 128105521160357)) (lf 99135754527527676485861384) (lf 7047258149)) (node (node (lf 1302663) (lf 3539287) (lf 1302663) (lf 1302663)) (node (lf 91882494649641645356941328) (lf 128657893703776) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 14027448523) (lf 15973834954)) (node (node (lf 7969822190145161560200) (lf 1187973) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106115557187757) (lf 6510288969) (lf 132507192074449)) (node (node (lf 87046200935750735069642768) (lf 16912449543) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 9445602264933595545776) (lf 69825498701915) (lf 141304224686273))) (node (node (node (lf 565253) (lf 3211569) (lf 565253) (lf 565253)) (node (lf 129205167038635) (lf 15033909344) (lf 129205167038635) (lf 129205167038635)) (lf 8560262142083443769480) (lf 128108608413863)) (node (node (lf 10403094675) (lf 3424613) (lf 10403094675) (lf 10403094675)) (node (lf 466965) (lf 131957099724906) (lf 466965) (lf 466965)) (lf 62128917192777) (lf 8389533741)) (node (node (lf 1946378261) (lf 14630821978) (lf 1946378261) (lf 1946378261)) (lf 1432213954964602910) (lf 1008925627905540248) (lf 16913465572)) (node (node (lf 93469629776035) (lf 14362484822) (lf 93469629776035) (lf 93469629776035)) (lf 55530236715075) (lf 123710025195727) (lf 3227907))) (node (node (node (lf 79790579942186610048679940) (lf 3522881) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12685025453) (lf 16644571200) (lf 12685025453) (lf 12685025453)) (lf 129206509461699) (lf 62129454227497)) (node (node (lf 118207768879251) (lf 3285391) (lf 118207768879251) (lf 118207768879251)) (lf 3825541145) (lf 6241853509) (lf 69826438324271)) (node (node (lf 14832345237) (lf 17046741118) (lf 14832345237) (lf 14832345237)) (lf 140200551833759) (lf 122060489179290) (lf 140754468700348)) (node (node (lf 56628003282983) (lf 16912621692) (lf 56628003282983) (lf 56628003282983)) (lf 1630279) (lf 9371954918371161129118) (lf 3195149))) (node (node (node (lf 1286277) (lf 3342667) (lf 1286277) (lf 1286277)) (node (lf 16040468655) (lf 126458199326806) (lf 16040468655) (lf 16040468655)) (lf 14832738507) (lf 132506789388457)) (node (node (lf 84628054252200188107210772) (lf 3506557) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 105016045559963) (lf 122610110881991) (lf 140203773485263)) (node (node (lf 14966595743) (lf 14362001415) (lf 14966595743) (lf 14966595743)) (lf 11806208974138999439392) (lf 105181121531399715726917660) (lf 1153061708313116862)) (node (node (lf 8486322024707295297670) (lf 138548666662936) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 127007486173379) (lf 123710025113761) (lf 3408153)))) (node (node (node (node (lf 1597573) (lf 3309863) (lf 1597573) (lf 1597573)) (node (lf 6789194545579406164104) (lf 15033876576) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 110514274869385) (lf 15638241477)) (node (node (lf 1695903) (lf 3440987) (lf 1695903) (lf 1695903)) (node (lf 106114751783081) (lf 139653010145376) (lf 106114751783081) (lf 106114751783081)) (lf 13893198023) (lf 130857655943338)) (node (node (lf 102815008792731) (lf 11275378728) (lf 102815008792731) (lf 102815008792731)) (lf 139100906021021) (lf 12691792317210438467608) (lf 141303419314353)) (node (node (lf 123705863954585) (lf 10200743953) (lf 123705863954585) (lf 123705863954585)) (lf 9445602263833815416992) (lf 53332690001951) (lf 141303956119745))) (node (node (node (lf 1613957) (lf 3473717) (lf 1613957) (lf 1613957)) (node (lf 129205167022243) (lf 16107651184) (lf 129205167022243) (lf 129205167022243)) (lf 58829174300739) (lf 1071984270166769830)) (node (node (lf 1946361877) (lf 3408231) (lf 1946361877) (lf 1946361877)) (node (lf 1387141674337337364) (lf 16644964464) (lf 1387141674337337364) (lf 1387141674337337364)) (lf 132505178595533) (lf 13429788193594112835628)) (node (node (lf 4093878293) (lf 15301910628) (lf 4093878293) (lf 4093878293)) (lf 140200686117051) (lf 52232909840411) (lf 16712016089)) (node (node (lf 6778331173) (lf 15033573472) (lf 6778331173) (lf 6778331173)) (lf 6778593349) (lf 140202833862871) (lf 3350935))) (node (node (node (lf 6198790635083801870468) (lf 3178821) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3288719403) (lf 119860189937736) (lf 3288719403) (lf 3288719403)) (lf 1053955576194228418) (lf 132506789404901)) (node (node (lf 100615985488019) (lf 3441009) (lf 100615985488019) (lf 100615985488019)) (lf 106115288719513) (lf 186923151458324) (lf 132507192090855)) (node (node (lf 2214846491) (lf 10200743943) (lf 2214846491) (lf 2214846491)) (lf 9371810785588751483038) (lf 68725987057755) (lf 210015244632126)) (node (node (lf 100616656707747) (lf 12215058456) (lf 100616656707747) (lf 100616656707747)) (lf 56630151028807) (lf 53332689952801) (lf 3326221))) (node (node (node (lf 1679533) (lf 3342673) (lf 1679533) (lf 1679533)) (node (lf 12819226791) (lf 138552827412566) (lf 12819226791) (lf 12819226791)) (lf 990906280989769924) (lf 136905372803241)) (node (node (lf 101715631349911) (lf 3408255) (lf 101715631349911) (lf 101715631349911)) (lf 104466222637210) (lf 122060287959238) (lf 9372026984762366017742)) (node (node (lf 12819095703) (lf 15033171975) (lf 12819095703) (lf 12819095703)) (lf 106115691389105) (lf 139103053766861) (lf 141304359002337)) (node (node (lf 89462576903014139050622984) (lf 105564391079976) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 8486430125394151096454) (lf 141302345474257) (lf 3522841)))) (node (node (node (node (lf 1335443) (lf 3457321) (lf 1335443) (lf 1335443)) (node (lf 8560118009301034123400) (lf 16107618416) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 128107668906183) (lf 1892455)) (node (node (lf 270353) (lf 3342687) (lf 270353) (lf 270353)) (node (lf 132503030833321) (lf 16644866148) (lf 132503030833321) (lf 132503030833321)) (lf 16040714439) (lf 7181475917)) (node (node (lf 102815008776339) (lf 1523845) (lf 102815008776339) (lf 102815008776339)) (lf 1135012671898730668) (lf 136903762043081) (lf 1153054011731804336)) (node (node (lf 123708011454617) (lf 1490961) (lf 123708011454617) (lf 123708011454617)) (lf 5033746499) (lf 69825364451415) (lf 9482770506747171569856))) (node (node (node (lf 319495) (lf 3309881) (lf 319495) (lf 319495)) (node (lf 3288703019) (lf 109964048269376) (lf 3288703019) (lf 3288703019)) (lf 12175328519692063703115) (lf 1908841)) (node (node (lf 85771907383428) (lf 3539303) (lf 85771907383428) (lf 85771907383428)) (node (lf 104465954168998) (lf 17047683198) (lf 104465954168998) (lf 104465954168998)) (lf 123709085556937) (lf 69826572574823)) (node (node (lf 10805813403) (lf 15704563818) (lf 10805813403) (lf 10805813403)) (lf 140200686117039) (lf 122610379350219) (lf 141303956185273)) (node (node (lf 125905424130211) (lf 15436226662) (lf 125905424130211) (lf 125905424130211)) (lf 125907571876035) (lf 122610245099727) (lf 3514795))) (node (node (node (lf 368657) (lf 3375433) (lf 368657) (lf 368657)) (node (lf 3154468903) (lf 128656283091016) (lf 3154468903) (lf 3154468903)) (lf 630859) (lf 136905372803303)) (node (node (lf 6715326495144419672198) (lf 3449251) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 136901614297241) (lf 1761367) (lf 140203907735783)) (node (node (lf 4228112411) (lf 1490951) (lf 4228112411) (lf 4228112411)) (lf 35738356260897) (lf 68725718605853) (lf 141304358887647)) (node (node (lf 127005875314855) (lf 117657945423896) (lf 127005875314855) (lf 127005875314855)) (lf 98531217785703672605851654) (lf 12986944728738600452128) (lf 3260687))) (node (node (node (lf 647185) (lf 3473749) (lf 647185) (lf 647185)) (node (lf 1450033) (lf 126458467762266) (lf 1450033) (lf 1450033)) (lf 7449747535) (lf 9150666052579048063144)) (node (node (lf 119309428007061) (lf 3539327) (lf 119309428007061) (lf 119309428007061)) (lf 1548349) (lf 122060220711062) (lf 9372026984762097385646)) (node (node (lf 1318945) (lf 15435874311) (lf 1318945) (lf 1318945)) (lf 141300197744801) (lf 1135030266232520908) (lf 141304358969537)) (node (node (lf 89464347826477860678582280) (lf 125355600674856) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 44535120453701) (lf 9445746397716005191888) (lf 3391773)))) (node (node (node (node (lf 1089541) (lf 3195179) (lf 1089541) (lf 1089541)) (node (lf 102816082665643) (lf 12886425664) (lf 102816082665643) (lf 102816082665643)) (lf 8560262142083443769540) (lf 13208364209916567142438)) (node (node (lf 1319057) (lf 3490145) (lf 1319057) (lf 1319057)) (node (lf 8855234388183685070992) (lf 131956831289446) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 53331750412361) (lf 8389533797)) (node (node (lf 837756402579759250) (lf 13422862408) (lf 837756402579759250) (lf 837756402579759250)) (lf 1564735) (lf 123709622395033) (lf 1153054011328954544)) (node (node (lf 8265006124671624741008) (lf 12886089792) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 13624729795) (lf 69825364418639) (lf 3162371))) (node (node (node (lf 1368199) (lf 3350935) (lf 1368199) (lf 1368199)) (node (lf 11879686315) (lf 125357211287616) (lf 11879686315) (lf 11879686315)) (lf 120410282221763) (lf 62129454243913)) (node (node (lf 1252017190694215686) (lf 3441003) (lf 1252017190694215686) (lf 1252017190694215686)) (lf 104465886920854) (lf 8265082710607389065360) (lf 69826572574767)) (node (node (lf 10805813397) (lf 2031749) (lf 10805813397) (lf 10805813397)) (lf 140200551866551) (lf 122060556427466) (lf 208915598639164)) (node (node (lf 1026913085091496068) (lf 16107315312) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 8412634141899923931268) (lf 140202699612319) (lf 3211529))) (node (node (node (lf 9887797121271134814212) (lf 3490121) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 7449600047) (lf 139651399532616) (lf 7449600047) (lf 7449600047)) (lf 630853) (lf 136904835915945)) (node (node (lf 18143619768341) (lf 3391869) (lf 18143619768341) (lf 18143619768341)) (lf 136901614182553) (lf 1540282755513507862) (lf 140203907735727)) (node (node (lf 6375858207) (lf 12885426183) (lf 6375858207) (lf 6375858207)) (lf 96716463925156082222497824) (lf 68725987057741) (lf 140754603065566)) (node (node (lf 127005875364007) (lf 126454038577176) (lf 127005875364007) (lf 127005875364007)) (lf 118211393167559) (lf 123710025212113) (lf 3211543))) (node (node (node (lf 9961593105864873607174) (lf 3408215) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 62126769446957) (lf 138553095848026) (lf 62126769446957) (lf 62126769446957)) (lf 6375989319) (lf 1925227)) (node (node (lf 7969714099905612644488) (lf 1106053) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 68723839311917) (lf 5973401625) (lf 7584161873)) (node (node (lf 35736342732825) (lf 16107044871) (lf 35736342732825) (lf 35736342732825)) (lf 106115557105825) (lf 1135030266232406172) (lf 141304224751857)) (node (node (lf 101716705222823) (lf 16644374568) (lf 101716705222823) (lf 101716705222823)) (lf 48933166948361) (lf 9445746397715736690848) (lf 3178785))))) (node (node (node (node (node (lf 141841429217284) (lf 3162407) (lf 141841429217284) (lf 141841429217284)) (node (lf 101716705222793) (lf 13423263816) (lf 101716705222793) (lf 101716705222793)) (lf 114912455614661) (lf 57731139018789)) (node (node (lf 1433735) (lf 3227993) (lf 1433735) (lf 1433735)) (node (lf 97318524526761) (lf 131956428636256) (lf 97318524526761) (lf 97318524526761)) (lf 14027448519) (lf 15973834922)) (node (node (lf 1269787) (lf 10200743941) (lf 1269787) (lf 1269787)) (lf 106115557187741) (lf 6510288921) (lf 132507192074417)) (node (node (lf 87046201075363972919820304) (lf 16912539772) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 9445602264933595545760) (lf 53332690034719) (lf 141304224555201))) (node (node (node (lf 1122437) (lf 3375413) (lf 1122437) (lf 1122437)) (node (lf 102816082649251) (lf 15302344804) (lf 102816082649251) (lf 102816082649251)) (lf 8560262142083443753096) (lf 131407143297191)) (node (node (lf 10403111059) (lf 3457381) (lf 10403111059) (lf 10403111059)) (node (lf 499749) (lf 16644915306) (lf 499749) (lf 499749)) (lf 101553310987325458780586000) (lf 8389435469)) (node (node (lf 4093878299) (lf 15033171973) (lf 4093878299) (lf 4093878299)) (lf 106115691405495) (lf 1117012018962432152) (lf 17249018089)) (node (node (lf 1351717) (lf 14630469649) (lf 1351717) (lf 1351717)) (lf 5167947843) (lf 140202833862875) (lf 3252619))) (node (node (node (lf 79791760533807327459983364) (lf 3547567) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12684992677) (lf 138551351017536) (lf 12684992677) (lf 12684992677)) (lf 129207314800843) (lf 57731139051561)) (node (node (lf 100615985504407) (lf 3309935) (lf 100615985504407) (lf 100615985504407)) (lf 35737953443865) (lf 6241853461) (lf 69826438291535)) (node (node (lf 14832607389) (lf 139271) (lf 14832607389) (lf 14832607389)) (lf 7084410014100092207262) (lf 1810525) (lf 2089087)) (node (node (lf 1324083581899038726) (lf 17046683665) (lf 1324083581899038726) (lf 1324083581899038726)) (lf 47833655337027) (lf 9371954918370892693662) (lf 3244301))) (node (node (node (lf 1417349) (lf 3490127) (lf 1417349) (lf 1417349)) (node (lf 11745452199) (lf 128657222615126) (lf 11745452199) (lf 11745452199)) (lf 14027432133) (lf 136904835899593)) (node (node (lf 84628054252196339615170568) (lf 3539325) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 103916399583387) (lf 122610110881943) (lf 140203773485231)) (node (node (lf 10671579287) (lf 14362402902) (lf 10671579287) (lf 10671579287)) (lf 106115691421873) (lf 123709890977997) (lf 140203706269886)) (node (node (lf 1384489) (lf 139648178307096) (lf 1384489) (lf 1384489)) (lf 127008023044291) (lf 123709890961617) (lf 3424537)))) (node (node (node (node (lf 1204359) (lf 3375401) (lf 1204359) (lf 1204359)) (node (lf 8560118009301034123428) (lf 15302312036) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 119311039013063) (lf 15638241445)) (node (node (lf 1695919) (lf 3490139) (lf 1695919) (lf 1695919)) (node (lf 132503030849705) (lf 126459138850916) (lf 132503030849705) (lf 132503030849705)) (lf 14966972619) (lf 7584178277)) (node (node (lf 120407194837147) (lf 1490949) (lf 120407194837147) (lf 120407194837147)) (lf 139101174472877) (lf 123709622509769) (lf 132506789224625)) (node (node (lf 123708011454623) (lf 10201735192) (lf 123708011454623) (lf 123708011454623)) (lf 1597507) (lf 69825498701903) (lf 141303419248833))) (node (node (node (lf 1105927) (lf 3506485) (lf 1105927) (lf 1105927)) (node (lf 837765199746654370) (lf 2031802) (lf 837765199746654370) (lf 837765199746654370)) (lf 58829979607107) (lf 127558852591782)) (node (node (lf 1946361877) (lf 3424615) (lf 1946361877) (lf 1946361877)) (node (lf 105015777091735) (lf 138554572243056) (lf 105015777091735) (lf 105015777091735)) (lf 123709085573321) (lf 1957999)) (node (node (lf 6241361941) (lf 15435874309) (lf 6241361941) (lf 6241361941)) (lf 106115691372719) (lf 1558297154291458122) (lf 16712016057)) (node (node (lf 6778363941) (lf 15301640209) (lf 6778363941) (lf 6778363941)) (lf 6778626117) (lf 123710025162911) (lf 3416479))) (node (node (node (lf 7379382255801213173892) (lf 3342661) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3288719399) (lf 123158724870216) (lf 3288719399) (lf 3288719399)) (lf 1053962173398221003) (lf 136904835916005)) (node (node (lf 118208171532435) (lf 3457393) (lf 118208171532435) (lf 118208171532435)) (lf 136902151184567) (lf 186922882859028) (lf 140203907735787)) (node (node (lf 2214846487) (lf 10201653272) (lf 2214846487) (lf 2214846487)) (lf 9371810785588483047582) (lf 6241869901) (lf 210015244501054)) (node (node (lf 127004935774371) (lf 12483493912) (lf 127004935774371) (lf 127004935774371)) (lf 56630687899719) (lf 53332287299617) (lf 3162383))) (node (node (node (lf 918828892453732484) (lf 3375445) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 16040452263) (lf 139652339056726) (lf 16040452263) (lf 16040452263)) (lf 1695823) (lf 132506789159081)) (node (node (lf 119307817394327) (lf 3441023) (lf 119307817394327) (lf 119307817394327)) (lf 855787295844155546) (lf 122060287959190) (lf 9372026984762366017710)) (node (node (lf 14966579351) (lf 15033491552) (lf 14966579351) (lf 14966579351)) (lf 141300197744825) (lf 139103053766813) (lf 141304359002305)) (node (node (lf 89464347826477860678582308) (lf 109962437656616) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 8486466157489772093574) (lf 123709890896033) (lf 3162395)))) (node (node (node (node (lf 1597587) (lf 3506473) (lf 1597587) (lf 1597587)) (node (lf 8560118009301034107016) (lf 2031798) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 128107132035269) (lf 1612349146718330950)) (node (node (lf 401425) (lf 3375457) (lf 401425) (lf 401425)) (node (lf 132504104607917) (lf 138553766936676) (lf 132504104607917) (lf 132504104607917)) (lf 16040845519) (lf 7181475885)) (node (node (lf 120407194820755) (lf 12885426181) (lf 120407194820755) (lf 120407194820755)) (lf 1135012671898730652) (lf 119311441666201) (lf 1085498367650955440)) (node (node (lf 7084274890716363292816) (lf 1491089) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1450199766641705027) (lf 52232909938719) (lf 9482770506746634698944))) (node (node (node (lf 581639) (lf 3162431) (lf 581639) (lf 581639)) (node (lf 401453) (lf 117660629778496) (lf 401453) (lf 401453)) (lf 113813212455107) (lf 62129454243941)) (node (node (lf 85772108734596) (lf 3228009) (lf 85772108734596) (lf 85772108734596)) (node (lf 104465954168982) (lf 139654889193596) (lf 104465954168982) (lf 104465954168982)) (lf 132505178579145) (lf 62129856897103)) (node (node (lf 10537361557) (lf 16107044869) (lf 10537361557) (lf 10537361557)) (lf 140200686117023) (lf 122610379350171) (lf 136904835801273)) (node (node (lf 125905692565667) (lf 15704342545) (lf 125905692565667) (lf 125905692565667)) (lf 125907840311491) (lf 140202699612375) (lf 3547567))) (node (node (node (lf 630801) (lf 3408201) (lf 630801) (lf 630801)) (node (lf 4228243499) (lf 131954818023496) (lf 4228243499) (lf 4228243499)) (lf 5436448837) (lf 132506789404873)) (node (node (lf 7895918115861830975622) (lf 3187075) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 106115288604825) (lf 52232641372183) (lf 132507192058063)) (node (node (lf 6375596059) (lf 1491079) (lf 6375596059) (lf 6375596059)) (lf 35738356228145) (lf 6510321741) (lf 141304358887615)) (node (node (lf 100617059360931) (lf 119856968712216) (lf 100617059360931) (lf 100617059360931)) (lf 113812943986883) (lf 12986944728738332016672) (lf 3293455))) (node (node (node (lf 253959) (lf 3490133) (lf 253959) (lf 253959)) (node (lf 35737416622121) (lf 128657491050586) (lf 35737416622121) (lf 35737416622121)) (lf 5302214727) (lf 8855486620552901755048)) (node (node (lf 101715631349897) (lf 57349) (lf 101715631349897) (lf 101715631349897)) (lf 4362575917) (lf 1777753) (lf 9372022478413690945710)) (node (node (lf 35736342749209) (lf 15436144742) (lf 35736342749209) (lf 35736342749209)) (lf 106115557171377) (lf 1008927827197264028) (lf 141304358904033)) (node (node (lf 89464347826477860678565896) (lf 126455112319016) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 48933166964805) (lf 8302034753247350751392) (lf 3440925)))) (node (node (node (node (lf 73733) (lf 3244331) (lf 73733) (lf 73733)) (node (lf 129204361732267) (lf 13423296584) (lf 129204361732267) (lf 129204361732267)) (lf 7969930299079227113608) (lf 1612349146650951718)) (node (node (lf 1450129) (lf 3514795) (lf 1450129) (lf 1450129)) (node (lf 8855301943827497320592) (lf 16644882534) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 62128917192783) (lf 7584129101)) (node (node (lf 981871590655615122) (lf 14362001413) (lf 981871590655615122) (lf 981871590655615122)) (lf 69823350956079) (lf 136904298930329) (lf 2072825)) (node (node (lf 11208532131) (lf 13422362641) (lf 11208532131) (lf 11208532131)) (lf 111063963566275) (lf 69825364418591) (lf 3187075))) (node (node (node (lf 1630343) (lf 3408193) (lf 1630343) (lf 1630343)) (node (lf 11611234469) (lf 126456722931776) (lf 11611234469) (lf 11611234469)) (lf 129206375243971) (lf 62129454243881)) (node (node (lf 1252047977422446598) (lf 3457387) (lf 1252047977422446598) (lf 1252047977422446598)) (lf 1515577) (lf 8855378520966094717072) (lf 69826438324327)) (node (node (lf 12684894365) (lf 16912449541) (lf 12684894365) (lf 12684894365)) (lf 140200551866543) (lf 999920078253801626) (lf 17249050845)) (node (node (lf 1026915284114751620) (lf 2031633) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1026930679425286276) (lf 140202699579599) (lf 3227913))) (node (node (node (lf 1286289) (lf 3162443) (lf 1286289) (lf 1286289)) (node (lf 11879702699) (lf 119861129461846) (lf 11879702699) (lf 11879702699)) (lf 761933) (lf 128108608430249)) (node (node (lf 31337759301653) (lf 3416479) (lf 31337759301653) (lf 31337759301653)) (lf 864792845495894168) (lf 1540279456911376406) (lf 140203773485287)) (node (node (lf 10805829787) (lf 12886007872) (lf 10805829787) (lf 10805829787)) (lf 11806208975238779568176) (lf 68725987057693) (lf 140754603065534)) (node (node (lf 6715398561535624495238) (lf 128653061865496) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 127007486189767) (lf 141302345490653) (lf 3227927))) (node (node (node (lf 1302673) (lf 3424599) (lf 1302673) (lf 1302673)) (node (lf 62126769446953) (lf 139652607492186) (lf 62126769446953) (lf 62126769446953)) (lf 7449731143) (lf 7449960523)) (node (node (lf 7969822190145161576596) (lf 139269) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 68723839311901) (lf 53332287348809) (lf 7584161841)) (node (node (lf 53330676293661) (lf 16107233392) (lf 53330676293661) (lf 53330676293661)) (lf 141300197728433) (lf 1826911) (lf 141304224751841)) (node (node (lf 97318121824393) (lf 138549740404776) (lf 97318121824393) (lf 97318121824393)) (lf 99135754527527676485877828) (lf 9445746396616225063072) (lf 3211553))))) (node (node (node (node (node (lf 1204357) (lf 3211559) (lf 1204357) (lf 1204357)) (node (lf 128105521225897) (lf 14362787926) (lf 128105521225897) (lf 128105521225897)) (lf 119310502125765) (lf 6778560549)) (node (node (lf 1695879) (lf 3359067) (lf 1695879) (lf 1695879)) (node (lf 106114751783085) (lf 16644833376) (lf 106114751783085) (lf 106114751783085)) (lf 14966989007) (lf 130857655943338)) (node (node (lf 155033153011739) (lf 10201636888) (lf 155033153011739) (lf 155033153011739)) (lf 139101174472891) (lf 5973286937) (lf 132507191877809)) (node (node (lf 123705863954589) (lf 17046683655) (lf 123705863954589) (lf 123705863954589)) (lf 9445602264933595480224) (lf 53332690001999) (lf 141303956250849))) (node (node (node (lf 1220741) (lf 3391797) (lf 1220741) (lf 1220741)) (node (lf 129204361715875) (lf 15436562534) (lf 129204361715875) (lf 129204361715875)) (lf 1663051) (lf 130857454854342)) (node (node (lf 84672462880915) (lf 3506533) (lf 84672462880915) (lf 84672462880915)) (node (lf 499733) (lf 138554169589866) (lf 499733) (lf 499733)) (lf 101553901283135817486237712) (lf 8389435437)) (node (node (lf 4093911069) (lf 15033475168) (lf 4093911069) (lf 4093911069)) (lf 106115691405487) (lf 1117015867454455960) (lf 17249018073)) (node (node (lf 3020234789) (lf 14630920282) (lf 3020234789) (lf 3020234789)) (lf 6778560579) (lf 123710025195679) (lf 3260675))) (node (node (node (lf 79791760605864921497911300) (lf 3359043) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 846773498580123812) (lf 139650862661696) (lf 846773498580123812) (lf 846773498580123812)) (lf 129207314768067) (lf 62129453998121)) (node (node (lf 118208171548823) (lf 3375473) (lf 118208171548823) (lf 118208171548823)) (lf 1405158271937216536) (lf 5973254165) (lf 69826438291503)) (node (node (lf 8117414157133615939732) (lf 1105937) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 9371810785588751548590) (lf 6510321755) (lf 69826438225983)) (node (node (lf 1324114368627269638) (lf 17046839422) (lf 1324114368627269638) (lf 1324114368627269638)) (lf 56629748359235) (lf 9371950412022486253726) (lf 3260685))) (node (node (node (lf 1417373) (lf 3178833) (lf 1417373) (lf 1417373)) (node (lf 12819226795) (lf 131955757547606) (lf 12819226795) (lf 12819226795)) (lf 14832771277) (lf 128108474212521)) (node (node (lf 84628054252200188107210760) (lf 3359103) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 105015911211163) (lf 119311441649815) (lf 140203773452495)) (node (node (lf 12819095707) (lf 14630469639) (lf 12819095707) (lf 12819095707)) (lf 106115691421857) (lf 139103322218715) (lf 141304359002361)) (node (node (lf 57727649128487) (lf 12215189544) (lf 57727649128487) (lf 57727649128487)) (lf 127008023109831) (lf 141302345474265) (lf 3473689)))) (node (node (node (node (lf 1335431) (lf 3408169) (lf 1335431) (lf 1335431)) (node (lf 8560081976655523119240) (lf 15436529766) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 128107132035271) (lf 128108474179749)) (node (node (lf 927837191354318982) (lf 3342685) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 132504104607919) (lf 128658162139236) (lf 132504104607919) (lf 132504104607919)) (lf 16040714443) (lf 8389533803)) (node (node (lf 102814874558611) (lf 1491077) (lf 102814874558611) (lf 102814874558611)) (lf 139101174472861) (lf 136904298930391) (lf 141303419117745)) (node (node (lf 123705863938201) (lf 11274616849) (lf 123705863938201) (lf 123705863938201)) (lf 4765294659) (lf 69825498701855) (lf 9482770506747171700960))) (node (node (node (lf 73735) (lf 3522869) (lf 73735) (lf 73735)) (node (lf 1053937981860438178) (lf 16912957564) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 12175256455500821782594) (lf 1071984270166769830)) (node (node (lf 204821) (lf 3457383) (lf 204821) (lf 204821)) (node (lf 101717107859607) (lf 139654083887216) (lf 101717107859607) (lf 101717107859607)) (lf 132505178595529) (lf 62129856929895)) (node (node (lf 6241624093) (lf 15436128358) (lf 6241624093) (lf 6241624093)) (lf 106115691372703) (lf 1558297154291458074) (lf 16711884985)) (node (node (lf 10773348923201055662084) (lf 15302008932) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 97926681079912863791333380) (lf 140202833862863) (lf 3449251))) (node (node (node (lf 7379454313395251101828) (lf 3211591) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 4228259887) (lf 125357748158536) (lf 4228259887) (lf 4228259887)) (lf 1053962173398212802) (lf 128108608659657)) (node (node (lf 118209782145171) (lf 3482023) (lf 118209782145171) (lf 118209782145171)) (lf 101717107875993) (lf 186923151294484) (lf 132507192090831)) (node (node (lf 4228128799) (lf 11274616839) (lf 4228128799) (lf 4228128799)) (lf 1581121) (lf 8389369947) (lf 1720444884026638398)) (node (node (lf 100617059377319) (lf 105563317338136) (lf 100617059377319) (lf 100617059377319)) (lf 56630687883331) (lf 12986944728738600517712) (lf 3211535))) (node (node (node (lf 253969) (lf 3391829) (lf 253969) (lf 253969)) (node (lf 16040583343) (lf 123159932829786) (lf 16040583343) (lf 16040583343)) (lf 5436465223) (lf 136904835670185)) (node (node (lf 101715094462601) (lf 3473791) (lf 101715094462601) (lf 101715094462601)) (lf 103366643761306) (lf 118761685827734) (lf 8855513644349823500462)) (node (node (lf 14966841503) (lf 15301640199) (lf 14966841503) (lf 14966841503)) (lf 106115691323553) (lf 139103322218701) (lf 141304358969585)) (node (node (lf 89464347790445215167578120) (lf 119858042454056) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 8486466157489704943750) (lf 141302345474209) (lf 3195163)))) (node (node (node (node (lf 1597603) (lf 3522857) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 16912924796) (lf 1400875) (lf 1400875)) (lf 128107668906181) (lf 1612349146718330918)) (node (node (lf 663569) (lf 3408225) (lf 663569) (lf 663569)) (node (lf 132504104607913) (lf 139653278580836) (lf 132504104607913) (lf 132504104607913)) (lf 8781650092566125297862) (lf 8389484621)) (node (node (lf 120409073901723) (lf 12885991488) (lf 120409073901723) (lf 120409073901723)) (lf 1135011022429847708) (lf 136903762043033) (lf 1153054011731607728)) (node (node (lf 8264866511433774596240) (lf 1523729) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 13356277955) (lf 69825364451407) (lf 9482770504547611443392))) (node (node (node (lf 1122439) (lf 3277119) (lf 1122439) (lf 1122439)) (node (lf 368677) (lf 119859653066816) (lf 368677) (lf 368677)) (lf 120410416455883) (lf 57731273498697)) (node (node (lf 1237015) (lf 3359083) (lf 1237015) (lf 1237015)) (lf 101167352037526) (lf 132506252353741) (lf 62129856897071)) (node (node (lf 12684861595) (lf 16107217008) (lf 12684861595) (lf 12684861595)) (lf 105015911309487) (lf 121510733373595) (lf 1153058409375531192)) (node (node (lf 125905692598437) (lf 15704662122) (lf 125905692598437) (lf 125905692598437)) (lf 125907840344261) (lf 122610245099679) (lf 3383707))) (node (node (node (lf 630813) (lf 3424585) (lf 630813) (lf 630813)) (node (lf 4228243495) (lf 16644636744) (lf 4228243495) (lf 4228243495)) (lf 663629) (lf 132506789404841)) (node (node (lf 7896026205551422750854) (lf 3219847) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 136902151184553) (lf 1540282755513507910) (lf 132507192058031)) (node (node (lf 4228112407) (lf 1523719) (lf 4228112407) (lf 4228112407)) (lf 35738356228129) (lf 8389402717) (lf 141304358756543)) (node (node (lf 127005338427555) (lf 123155503644696) (lf 127005338427555) (lf 127005338427555)) (lf 118210990497987) (lf 12986944727638820388896) (lf 3326223))) (node (node (node (lf 647175) (lf 3539285) (lf 647175) (lf 647175)) (node (lf 62126769446959) (lf 131956025983066) (lf 62126769446959) (lf 62126769446959)) (lf 6375989323) (lf 9150634525732254580904)) (node (node (lf 119309428072601) (lf 1105925) (lf 119309428072601) (lf 119309428072601)) (lf 4362575901) (lf 6510288983) (lf 1974385)) (node (node (lf 53328528793625) (lf 15704342535) (lf 53328528793625) (lf 53328528793625)) (lf 106115557171361) (lf 1135030266232520860) (lf 141304358904001)) (node (node (lf 101716168335525) (lf 128654135607336) (lf 101716168335525) (lf 101716168335525)) (lf 48933703852103) (lf 9445746397716005191840) (lf 3490077)))) (node (node (node (node (lf 172037) (lf 3309867) (lf 172037) (lf 172037)) (node (lf 102815948431523) (lf 14362820694) (lf 102815948431523) (lf 102815948431523)) (lf 8560226109437932765320) (lf 131407277777095)) (node (node (lf 1712273) (lf 3375461) (lf 1712273) (lf 1712273)) (node (lf 499769) (lf 138553901154406) (lf 499769) (lf 499769)) (lf 53331750395977) (lf 7584129069)) (node (node (lf 1286173) (lf 14362386518) (lf 1286173) (lf 1286173)) (lf 69823350956063) (lf 136903761928345) (lf 2040037)) (node (node (lf 11476967587) (lf 13422960712) (lf 11476967587) (lf 11476967587)) (lf 1613893) (lf 105784551419033653416149022) (lf 3195139))) (node (node (node (lf 1122313) (lf 3440961) (lf 1122313) (lf 1122313)) (node (lf 12684992683) (lf 128655746220096) (lf 12684992683) (lf 12684992683)) (lf 129207314784459) (lf 57731273269289)) (node (node (lf 87421443301523) (lf 3506539) (lf 87421443301523) (lf 87421443301523)) (lf 4362543145) (lf 8855446076609906966672) (lf 61030076833839)) (node (node (lf 14832378013) (lf 16912523388) (lf 14832378013) (lf 14832378013)) (lf 140200551866527) (lf 122060556427418) (lf 17249050813)) (node (node (lf 1026915284316102788) (lf 2031761) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 1026932878448541828) (lf 140202699579551) (lf 3293449))) (node (node (node (lf 1417361) (lf 3195211) (lf 1417361) (lf 1417361)) (node (lf 11879702695) (lf 123159664394326) (lf 11879702695) (lf 11879702695)) (lf 14027432139) (lf 136905372803301)) (node (node (lf 31338296188951) (lf 3441021) (lf 31338296188951) (lf 31338296188951)) (lf 1116994424628641944) (lf 12617996333166656798742) (lf 131407411994831)) (node (node (lf 10805829783) (lf 13422362631) (lf 10805829783) (lf 10805829783)) (lf 11806208975238779568160) (lf 8389369933) (lf 140754602934462)) (node (node (lf 8486285992611741450374) (lf 131951596797976) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 127008023060679) (lf 123710025212065) (lf 3277079))) (node (node (node (lf 1433745) (lf 3473751) (lf 1433745) (lf 1433745)) (node (lf 91880723694654925561987088) (lf 125359358771296) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 7449862223) (lf 1630363545428901930)) (node (node (lf 7969822186296669536392) (lf 1187845) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 8389107757) (lf 53332287348761) (lf 13577312605488242360368)) (node (node (lf 53330676293657) (lf 2031623) (lf 53330676293657) (lf 53330676293657)) (lf 106115288670369) (lf 53332690034775) (lf 141304224751809)) (node (node (lf 128104984289447) (lf 139649252048936) (lf 128104984289447) (lf 128104984289447)) (lf 99135754527523827993837576) (lf 1876069) (lf 3277089))))) (node (node (node (node (node (lf 1335429) (lf 3227943) (lf 1335429) (lf 1335429)) (node (lf 128104984289417) (lf 14631223386) (lf 128104984289417) (lf 128104984289417)) (lf 128106595147973) (lf 1603338648727093284)) (node (node (lf 1433759) (lf 3391835) (lf 1433759) (lf 1433759)) (node (lf 132503030849709) (lf 138553498501216) (lf 132503030849709) (lf 132503030849709)) (lf 16040730831) (lf 15772237994)) (node (node (lf 155037179559963) (lf 11274616837) (lf 155037179559963) (lf 155037179559963)) (lf 139100906021037) (lf 53332287234073) (lf 141303419314385)) (node (node (lf 106113677910169) (lf 17046757502) (lf 106113677910169) (lf 106113677910169)) (lf 9445602264933327044768) (lf 69825498701911) (lf 141303956250817))) (node (node (node (lf 1351813) (lf 3424565) (lf 1351813) (lf 1351813)) (node (lf 129205167055019) (lf 15704997994) (lf 129205167055019) (lf 129205167055019)) (lf 58829979623499) (lf 130857454854310)) (node (node (lf 1220629) (lf 3359079) (lf 1220629) (lf 1220629)) (node (lf 303125) (lf 139653681234026) (lf 303125) (lf 303125)) (lf 101553901350691461298487312) (lf 13429734147099646853164)) (node (node (lf 6241394717) (lf 15301640197) (lf 6241394717) (lf 6241394717)) (lf 106115691405471) (lf 1794139) (lf 17249018041)) (node (node (lf 55528357437477) (lf 15033171985) (lf 55528357437477) (lf 55528357437477)) (lf 5167980613) (lf 123710025162959) (lf 3326211))) (node (node (node (lf 110512261243017) (lf 3391811) (lf 110512261243017) (lf 110512261243017)) (node (lf 1433647) (lf 117661166649416) (lf 1433647) (lf 1433647)) (lf 981897982156300482) (lf 13282160193960214593576)) (node (node (lf 118209782161559) (lf 3408241) (lf 118209782161559) (lf 118209782161559)) (lf 106115288719529) (lf 186923151458372) (lf 110620845065368920025317422)) (node (node (lf 1302559) (lf 1187975) (lf 1302559) (lf 1302559)) (lf 9371810785588751548574) (lf 53332555817037) (lf 210015244632158)) (node (node (lf 96218610196643) (lf 92369177608216) (lf 96218610196643) (lf 96218610196643)) (lf 47834058006599) (lf 1843297) (lf 3293453))) (node (node (node (lf 1679517) (lf 3211601) (lf 1679517) (lf 1679517)) (node (lf 16040452267) (lf 16644751446) (lf 16040452267) (lf 16040452267)) (lf 14832738501) (lf 136905372803273)) (node (node (lf 84628054252200188107194376) (lf 3383707) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 104466222637226) (lf 122609976533143) (lf 140203773452463)) (node (node (lf 14966579355) (lf 14630838362) (lf 14966579355) (lf 14966579355)) (lf 141300197744829) (lf 123709890977949) (lf 141304359002353)) (node (node (lf 57728185999399) (lf 12483625000) (lf 57728185999399) (lf 57728185999399)) (lf 7896134315035445444742) (lf 123709890961569) (lf 3490073)))) (node (node (node (node (lf 1597575) (lf 3424553) (lf 1597575) (lf 1597575)) (node (lf 8560118005452542083208) (lf 15704965226) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 114912455614601) (lf 127558718357668)) (node (node (lf 139273) (lf 3318163) (lf 139273) (lf 139273)) (node (lf 106114751766697) (lf 131956697071716) (lf 106114751766697) (lf 106114751766697)) (lf 14966972615) (lf 8389484645)) (node (node (lf 120409073885339) (lf 1523717) (lf 120409073885339) (lf 120409073885339)) (lf 864795044787617948) (lf 123709622509721) (lf 1153054011731804368)) (node (node (lf 123708011454621) (lf 11275477032) (lf 123708011454621) (lf 123708011454621)) (lf 5033730115) (lf 52232909938767) (lf 9482770506747171700928))) (node (node (node (lf 188423) (lf 3211577) (lf 188423) (lf 188423)) (node (lf 1417261) (lf 17047175294) (lf 1417261) (lf 1417261)) (lf 12175328513094859710530) (lf 130857387475110)) (node (node (lf 237589) (lf 3506535) (lf 237589) (lf 237589)) (node (lf 105015642742935) (lf 16913465468) (lf 105015642742935) (lf 105015642742935)) (lf 132506252353743) (lf 69826572574827)) (node (node (lf 85837127663781805736280084) (lf 15704342533) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 140200686117047) (lf 1558296054712582170) (lf 141303956185305)) (node (node (lf 95119098552483) (lf 15435874321) (lf 95119098552483) (lf 95119098552483)) (lf 112713432342723) (lf 140202833862815) (lf 3482023))) (node (node (node (lf 237585) (lf 3342663) (lf 237585) (lf 237585)) (node (lf 7449485359) (lf 126457259802696) (lf 7449485359) (lf 7449485359)) (lf 1679437) (lf 128108608659625)) (node (node (lf 118209782210711) (lf 3252619) (lf 118209782210711) (lf 118209782210711)) (lf 136901614297257) (lf 1531274456746983444) (lf 132507192090799)) (node (node (lf 6375612447) (lf 11275395112) (lf 6375612447) (lf 6375612447)) (lf 35738356260913) (lf 6241869853) (lf 1720444884026638398)) (node (node (lf 127005338443943) (lf 109961363914776) (lf 127005338443943) (lf 127005338443943)) (lf 56630687948871) (lf 12986944728738600517664) (lf 3244303))) (node (node (node (lf 385041) (lf 3424597) (lf 385041) (lf 385041)) (node (lf 8781505959783715651750) (lf 125358956118106) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 6376005711) (lf 9150666052579048063176)) (node (node (lf 119309428007063) (lf 3506559) (lf 119309428007063) (lf 119309428007063)) (lf 104466155389082) (lf 999917878962077846) (lf 9372026984762365821102)) (node (node (lf 8191210140627843104918) (lf 15301927012) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 141300197744817) (lf 139103322218653) (lf 141304358969569)) (node (node (lf 89464347826474012186542088) (lf 123156577386536) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 1646665) (lf 123709622460577) (lf 3277083)))) (node (node (node (node (lf 873787397950718084) (lf 3162411) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 163830319906859) (lf 17047142526) (lf 163830319906859) (lf 163830319906859)) (lf 128106595131529) (lf 1612345848116068390)) (node (node (lf 1187977) (lf 3440993) (lf 1187977) (lf 1187977)) (node (lf 7084346957107568115856) (lf 128658296356966) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1712209) (lf 8389484589)) (node (node (lf 120409073868947) (lf 13422362629) (lf 120409073868947) (lf 120409073868947)) (lf 1135012671898615964) (lf 136904298930377) (lf 9445818464106941382832)) (node (node (lf 8265006124671624773776) (lf 12885426193) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 13624713411) (lf 69825364451359) (lf 9482761497348356702400))) (node (node (node (lf 1237127) (lf 3309887) (lf 1237127) (lf 1237127)) (node (lf 499757) (lf 123158187999296) (lf 499757) (lf 499757)) (lf 129206509478091) (lf 57731273498665)) (node (node (lf 47830836387863) (lf 3391851) (lf 47830836387863) (lf 47830836387863)) (lf 855785096552431766) (lf 132506252353737) (lf 69826572574799)) (node (node (lf 14832345243) (lf 2031621) (lf 14832345243) (lf 14832345243)) (lf 105015911309471) (lf 122610245001371) (lf 2072701)) (node (node (lf 774711505958748292) (lf 16107044881) (lf 774711505958748292) (lf 774711505958748292)) (lf 918844288368394372) (lf 140202699612367) (lf 3178761))) (node (node (node (lf 630829) (lf 3457353) (lf 630829) (lf 630829)) (node (lf 7449468967) (lf 138551887888456) (lf 7449468967) (lf 7449468967)) (lf 6241755205) (lf 136904835915977)) (node (node (lf 1253401) (lf 3375485) (lf 1253401) (lf 1253401)) (lf 136902151184537) (lf 12617996333166656798742) (lf 140203907735759)) (node (node (lf 6375596055) (lf 1523847) (lf 6375596055) (lf 6375596055)) (lf 35738356162593) (lf 6510321693) (lf 140203773386943)) (node (node (lf 127005875298467) (lf 125354526933016) (lf 127005875298467) (lf 127005875298467)) (lf 127007083520195) (lf 123710025212121) (lf 3162391))) (node (node (node (lf 647215) (lf 3359063) (lf 647215) (lf 647215)) (node (lf 35737416605737) (lf 16644784218) (lf 35737416605737) (lf 35737416605737)) (lf 7449731147) (lf 9150666052578913616040)) (node (node (lf 6789122479188201341064) (lf 1089543) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 8389140541) (lf 5973401673) (lf 7584211025)) (node (node (lf 53330676293663) (lf 15704580202) (lf 53330676293663) (lf 53330676293663)) (lf 141300197728441) (lf 1135028616763637916) (lf 141304358772929)) (node (node (lf 128104447402149) (lf 131952670539816) (lf 128104447402149) (lf 128104447402149)) (lf 44535120453641) (lf 9445746397716005126304) (lf 3522845)))) (node (node (node (node (lf 303109) (lf 3178801) (lf 303109) (lf 303109)) (node (lf 129204227498147) (lf 14631256154) (lf 129204227498147) (lf 129204227498147)) (lf 8560262138234951729288) (lf 131407277777063)) (node (node (lf 10134659219) (lf 3391845) (lf 10134659219) (lf 10134659219)) (node (lf 466981) (lf 139653412798566) (lf 466981) (lf 466981)) (lf 62128917192781) (lf 8389533773)) (node (node (lf 2214830107) (lf 14630469637) (lf 2214830107) (lf 2214830107)) (lf 1432179870104141854) (lf 1117015867454570696) (lf 2072805)) (node (node (lf 11476983971) (lf 14362001425) (lf 11476983971) (lf 11476983971)) (lf 4899512387) (lf 123710025195735) (lf 3219847))) (node (node (node (lf 40134926082057) (lf 3473729) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879686309) (lf 131954281152576) (lf 11879686309) (lf 11879686309)) (lf 120410416439491) (lf 62129454227529)) (node (node (lf 100615582834835) (lf 3342701) (lf 100615582834835) (lf 100615582834835)) (lf 4362543129) (lf 8855446076609906933904) (lf 69826438324303)) (node (node (lf 12684861589) (lf 17046683653) (lf 12684861589) (lf 12684861589)) (lf 140200551833775) (lf 120960977551514) (lf 16980353213)) (node (node (lf 1368103) (lf 16912449553) (lf 1368103) (lf 1368103)) (lf 1026932878649892996) (lf 8265145767599913156766) (lf 3178765))) (node (node (node (lf 1679505) (lf 3244363) (lf 1679505) (lf 1679505)) (node (lf 12819243183) (lf 125358687682646) (lf 12819243183) (lf 12819243183)) (lf 13758980293) (lf 132506789388489)) (node (node (lf 48932092846103) (lf 3473789) (lf 48932092846103) (lf 48932092846103)) (lf 1116998273120665752) (lf 1540282755446259734) (lf 131407411994799)) (node (node (lf 12819112095) (lf 13422878792) (lf 12819112095) (lf 12819112095)) (lf 11806208975238511067168) (lf 8389369885) (lf 1153061708313116862)) (node (node (lf 8486322024707362447494) (lf 16644243480) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 118211393151171) (lf 141302345490649) (lf 3375385))) (node (node (node (lf 1695889) (lf 3490135) (lf 1695889) (lf 1695889)) (node (lf 91882494582086001678942224) (lf 126458870415456) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 100949364644900102929465414) (lf 131407411765419)) (node (node (lf 7969822190145161576584) (lf 1089553) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 8389107741) (lf 48934106505241) (lf 141303419363561)) (node (node (lf 87045020344130017658339344) (lf 2031751) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 7121298999747529801888) (lf 53332690034767) (lf 141304224686305)) (node (node (lf 128105521160359) (lf 1523894) (lf 128105521160359) (lf 128105521160359)) (lf 99135754527527676485877768) (lf 7047258181) (lf 3195173))))))
set_option maxRecDepth 524288 in
private def p2314743 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23944c982b3182f0c643a547b19342150c3d8898b182b0b444c94b4989ee1322439cb4909911ec615d84f9015a132443987b11056264c16582cf1332263c609c71b0e3a27044d682f703520aa25a1c1a916852bd64de85430af602d44d08c13131613e40568af49827026404b805b1202264c05f82d101620402608c7171371303e3658714981b13cc04e80990ede145c2fb899d0a86302e1d484c69813026c04b82cf17a9301e0ba85d28f7f0164216885b0f7d30160eb862e9807075c3154c0188921502420c8f106ba1ece3d9884097ff112429f4bfd87962fee35d861297f3161c3a34bf78136025c167821297eb1aec30a4aeb8d561c4a3cec8d50f391e7e3cf83a515d52b8e571807897e719f4228842c97e302b42654bef8cb618925f6c1d105712fae3df805897bb2f745f4c71b13792f765ee8be78e3a26f25edcbdb13692f9605684c897bb2f744da4be38cbe183a3cdc31905cd1e663cd879897c30f2c26a4bdf85ee1ce25eec9c117b71a3c4d64bd980f21b1c3e9888f1185216e469885a86270e5c22f83bc86230c4c032831097af12d438c4bd583a20842597c30d165d2f4e36a81d50c4d2f4616382b097370f945cd4bcf88ce0eda5e6c3e3179a189427886d50da6033c0464bcd802a0f8c312862b0daa076a5e5ca7d0a1a297a5e4c46707792f1e36a8716978b026404e89a1135214342fc4bc394be18cc5304bc194b2190c54a4bbf858200fc0734bbd9776293c32189f2977718d431b89ea881713ac20584f0977305740b4838495cf15ac5734bb7891a120438b4bb586622ece36c876097630cbc3ae4baf832203fa5d6c5190bf12eae1ed86249753194c3134ba7837e07ba5d2c6550e312e8e14a838097431c64130870e973f072415a4857919a215a5cec5a707b213ba5cdc6d30c492e365c6892e973306fc3134b95837e0ad25c5cb2311ad2e263658b0a96e32c6c26a487b91a221ea5a4caf309a921de4738876968709ec0f94b39962e227259bc079063e1f4446088349237125c2fb49178796184a05dc0bb126d11c623784709123008400e8b428fab22443d4c0790f521f5205dc0b512162e2405d4815914e239c42840bb817602d440a49078afa14b240ac90b102a2e2a47dc3190565208e43688db11291eb63d68854902b007c00e8b488fb70e541f447a38e4e0aca05dc4f901750d3e08b82ee817702ec49b40df8f66205205dc91b09e602d405d891312160b2c5b840bb9236037c27980b511f623cc4858b71059e241c2818923166e24fc48b831902aa0c6c05d87db0f460ae43e781bf00f20d3c2358b390f6a2394411892b11fb1b0c3a3482391fa23d40ec8822922f245c5ca892a922f13cc27683dd122d203e468880e972b13cc5b882cf120e1c7427589270af618dc5ca874b16772c8c44e4823967602321a7c01f003a006c405882303d20d3c1544b9787ba13b25cac021003e181a560cac1104d2e4e560886e97130aec15f8b8912252e463588612971f1ac43198614971b1a3c4934b8b92260b2c5c4c90f170f0c8c1594b8583a2189a5c1c33905d12e062c3874a96ff227c4064b7d8b762dee372875896f30f743124b778e8e2dd6591889296e706fc15c4b7191fa23d427584ed056a0acc0b6848f16df09a404647ad8f5a225a574cae911c911c62388746904b236c4124b6d8b3e13aa5b5c4b716d319ac38c4b6790a6227e46d889e8fcf226c3f34b6587ba13ba5b1c2f105d12d8635d861a966f13cc2818b3712452d7e17b835c8fd7234c3f549178a0a245a5aec50d09d52d6e3a5847d0e912d662a1853c96af16a43ae47ed91aa1fb25aac2b306ee0ba25a9c22b0d052d4626a847b0e8d2d3e35b8746969b0a541c34b4b859e0aca5a4c71b12762d2417b82a8969320ac3d888731679204625787148f5f1ebc4084b478b62110c2a04b45860a0ba25a1c555099d2d06368875a91b3236c46c4b3f83a20ad259ec021003a132a59dc5ab09d52ce62bd84ea966f16a42754b35859e0ad2416c7b310592cce16a829504212cc63688758965f0c2c0354b2d8f6221ca3d5c7ab113e181a595c4cb1147228c46688709653214c593c8db10d92c961e084f09647239c4724b218b6613c258fc4af0bed201e467880690b31ec442c4b1d879e135423e8612963721ec46888ea96330f74315458f8b1e0f3c26a4b1791ce229a58ac3a90c0d09261248216961b12445864b138dce12440464b1184521a22587c1cb0cb218aa45ac8e711692c36136808c96171db43ac4b0984320baa583c6d7160b1d9c3ac4b03815a2752456c8cd11592c06172854095ff0cf42de876295fb04dc1744af18f7e2bc257dc1170a792be619382e895ef1ebc4514af589b21324579cae910ed2bc634e805895df13cc2748ab48eaf1d5c1744aed8d961d6a575c79d00052ba63da886a95b3000c0d58ad895cf15a40354ae5891a1a1a571c7cd15c301643cf87c095bf1ab430a47998f32000a56ec4450d0d2b6e0018ad980b21e6446987be95af01e425187cb11a6219256ac7b50796229c3094ad38b6e14e2568c3dd09d12b3e1d48a4a959b10fc1cd4acb8e761d72564c2e50a792b1e00180790f3a23543e64ac58f9a01e2561c69915052b063d688dc957f0e5c3404abd8782185a55dc0c709d92ae60e8862a956f2a4454d863315512ad653384f51509) (ReplayFast.packedGroup 6 0x3c5e64c91807632425aac33916a904ce16c8132991f00ec6474cbd85b232f2681c2c919152ed63ba8bb4962700ec589427f812609fa140c093050105fe048817e830702440c141818122060213ec09304f906b600f81ac817300bc05c41c38062070a0e2c03103890f4601983d0875b00841d644a3812a128a021c01b0085010600d8040894f025425344a5812a1292022c01b0089330e11d8cc29867026c6814c098a2a30ca3edc03b0fb52f3e0148bce9793196460444bf80522f2225ec09d097d0fb601d83ec87cf00ec1f343eb80760faa1f4c03b07d10eee01483ba809b00d402644b9813a12e225dc09d09790a6604e84ba81630094058429781360a62124c09b052d064e04c8192833302640cc4049806a0122025c035009508c61188248832b02640ca4b0d80762c32068c03701a1034e01b80d283bf00e40ef41db8072076a06ac03701a90ede01483b681670094059429b81360a6a0dec0270379065e04c819683c300e40f041dd807207721dec02907790ee601483b8877f00a41df41bb804e06ea0dcc027037106de01381b6995b026465640a1804a02825eec45f17b90c4e01483129a0b14342744d0384720a6a680c17d057e0d7267fc1430af233f6034831699f7011c07f4cf98442110c3434cf787ca18ba67ac5f70be206442914cf388861a02678c493090a1c5a677c711090e1c62466c4430dba1a0245dc8cd117533b6023810099d706d410948d1822a0ba2413c8d1104d22de46d88b699d304c41c147cd99b21afc3e0c0790f9a23543e086970d2a0162673c3b1073533960b382e899c7088417347cb8f9601e2670c4370d01337e2d1875c99bb15ec3ae4cdb8af6125c2e94cd98ab6335e17f873899ab16343a547c780b2223c3e34cd38b221352668c1410be517be2f78718999f05841c34ccd91b221e2665c59f09d11e763ce80029993089c1734cc78346183a662c2f105cd04ce336851d0e69028605081330161330e0ce81ba9983011c07b4cbf833e0b9a65ec0470a3a03fa65dc6ab0c4932e62598718996f19b42888734996b1aec3a34cb384520b9a658c3d509d932be2d9876299530f046544cad82b604c40ca4cab831604540b74ca9892e106a653c2950e2132963c48ca38cda1cd2650c4410d01327e3c584b70e2d327646c88c69937098c3414c9983a20ac21a3c1d705710d161a380870689325e46e88970ab61ce409285ce992b166c3a54c9398261d22648c3e7090612443894c8f866e2c321bbc56d0ade01aa1b3c37706ce0ac2187c06700d20c3a646c4f5098d322e19680c305652d9e5b383fc96df00e45b74c898db20cec3ad4c878a02302a642c1a919070ea44514c8184be1c4263fc25f0e2931de1a085bd0eb930464bf808c981b05a42784b7f96fe07ba3e5c8d30f952f761cb8448978b01e405c87d111821f72451c4c71146181a594c33905712b5631983a907f62ca426348a781b21322436c7650eb1017e5e2886d13621ec402d805f0a861c6c38e89c10af226b46328ad5138a1c744d6809d013602642fc84f30e52146c28b898b133a02b41e58635099221ac47388a70c262e443558c1095ab1c744d6809d01321dbc2fc875917ba145c60686ab0d96267443589b90c7e2b52436c05b00be21b438d857898ab08a434349478d921c4a436c86d013a025c480805f128e267428b842108460f5c38e83bc928f2f145ee8c550aca270443684d1128e01fc1f78c770d9231f64dc869918f71c744d64c799726131a437c8d110dd31de31283e718e71114340486d8c9619444d689b910da1a644e0486d8cae267432589ad0ca22f745e28c550f62150c2b289a909f60ea4263886d11b62254639876518dd31ce4dc89c50b0e3082450c8d1114131c643d84d4978b26f438d8bc48fc723443f14c1398e623b25e2c993138226844de87b10a8631c42e3850d178a30cc3c4898b13321c8c17b80ad057e2f7c46e88d1104e0aa460981a317ee263a63ac63718592156468885497b7027404d87150e321b243248bda98e722b43094c7180b6017c2bc4c018026028c6004c6f8db61d62267c3a9099d2cc63b38b3098db0f2c635c4d50c2631a6456887c9883027404d8c40983f13ec60f4c67983a1d1a4dac09d01361a3c38986c9136931963c28c3e98c71aac3404c6186320ac262fc4250d01232e46688ca98bb12841fd4c5b8efe17e262cc6b10796315e5b8874698ab26f402f805b0e3615da3e7c7cf00f11d86197876098a7197c38c4c518f021c5244cc89b1131313e00981171801313662385ce98971dc404d8099065e31261658386988f21dc4494c0f981e26d2622c19f0459310e3a38c418d561c5261fc6991371239647288e7118930f6378868098772e2c39c4c3997161d1a61bc5cf0e7230d646c88949867026404b80c705a203fa618c6ad0c2530be37b85cc985b06a43034c2b8dfe1a02614c4c7162e21aa613c09d012e0f7432b8511084130962818c2382fa173a610c501183f12842e647b197d21ec260ec8eb115723444554c1b818e0b2407f4c19818e03fa3d8c7b100be016c2bc859f0aed1ec603f807b18321ec42e14c1980be016c5f485790b4615da57ac3cb07521ed626a8af3098d1ec62eb89bd1342025c57a80990f6203fc4c584f90af6150c02f805b0e3615e42bb80ad0b4613244e2886b0f6a)) (q (ReplayFast.packedGroup 6 0x295a2cec7d50b39381e1cc848907cd381638d8aaa9c0721942514e018b56169c6b64dff805a00c44b681a903dd37f635c87489af735ec0d489aa8f6337f404c809d0f6217ea60dc1910a1e306a6fec099013a17e26fdc033005e136a6fcc05910d137de3458a909beb152c2634df38a1e35526f8c2bd148137be2858ad0914f21ec43788a709b137b6127825703e137ae2898d549bd30e5c22f83b89bcf1a745704de58d322a5261acc350ba11eee3dd87c29ba337441fd4de38b9a053c2ea4de1849a07c26decdbd0301377e5418d978d32365a6eec69914f9376e34c89f09bb325e434c8dac9baf1c745474c138d860f2460988fc9bab1a644eb4dd390f6137a688c0951a21374643b88509b9f02d426c4dcd8cae2de26e5c0c9056537262888ad09b83370429c4dc7815e1322691c68b154505fe2e785cd029605fc24f8d229b8b123c2e04dc3807e0ff26e0c1670a7d36fe0bf8dbd8f8a1ff26ddc1d90c5d36e605a80e29b6f074c1584d33806600b4699895c9b6b19345bc4db38a8a29da22dc45b15c136c62798ab509d6031c4ef4daf88ba12e2638c8eb079631c24a1cb8b0e95000e217886100b2250c0014dad8e3a25b26d5c6370c0d36a600688849b4f0034467455991c222642e7449d8ab212726d2c2930e31368e35d8a9a8177007400d80bb01c5368606380fc9b3f05342e74d9d8e3a2a526cdc5151aa9366628e86570e69365e38e8a7c9b2b199c39a4b518b322d4223dc47b09a9364e2cc8b7111f935de2c58d7687471f2c1d18ac49b2302ac0734d8f8ca62de21d1cbeb07461e726c6c3dd0c5d362e2c384d89b131aec5404d879ac2355a6c2c19f0455360e16b85150e6a340c06384eb09da0acc15a85b10c420cac00681dc9b03031c5cbc513172d35fe0eb83e51ad934d669a84d89afb2a2c58c8a4c9af7023c04981f29af3093c12b81ea87470e8c2634d7788e21732604c993131630244d04d7585ae0b2c4e44d73837e2fd26b8c21f0d0535be0b083849adb003c00580389ad700fc2004d6995221a2c5544d6789162f726b2c3dd0ca6358e36486249ac3155c2a98ae09abf038c3f488b09abb1c6c53b4d5b8aa612726accc2113b9355e2818be48d531aa402c88be935f26bc4b88ae287e7123c68185c087e30fcc1f885cc9aab031c2754d5383822b1a2a3c547093b12742e64d518592353e06382b29a9b07140f84d4b84f6252a6a4c27b0df9351e38f871d155d351641184c69a8713d427b8a4a9a832c6c3a34d3f8a8a132269ec7b311e134ee24883e69a73192c3124d37890612e269ac0b5056534ce25083fe9a63025404885d29a5f28b4696c71b145534ae53e8a5f0afa29ba4d2c9a5001e002c006887e9a530eb4001884a9a4f1a2c5554d2582fe348e3d387fc909f00cc23983d10006213a690c71b14f1347e2a983ab098d347643788889a37346c68e8a6d0b22297268ec5810b0e296a68dca8914d615f453d4d19950a152453b4d178b7616f40074d15890a123c2104d1393d2190451f4d11893e126c5714d0f910e1a3c4594d0d941e1a3c5054d0b84ce09ac0d04d0983aa18ba683ca9119871a3c5514c3384521a0a5c8c48b0d012d16329862495eb00ec01b84ec954f059c08c4987954e1a3c54a496f92de2a843478a8e9307021c2e1497f810a02042e1497b82d6034a4bbc6411521013604b804c92e7279416189c892df1a3434c8a8c92d70334159496784721a0a4b1ca8514ce13f44ef495f80ce04624adc03b007218ba49ec19d1279255e31989f292a7282c16889d6929f11141cd494b82fa0b0c1b0493d847606da498c4f715e924863198b90802f24d400b48f5923a23d2473c91511cd236e48688da91ab24f446a48d3924a234a467c939119d23064a088c0916724c4459489b9232226a447c905111d222e496888a910f24a4443488592122212441c911110521fe490887e92030c8c5a2408d92020232431c8ff10c500d60118034805723dc0154839803220e24a2c027198523e612d8c32809b008c026404980460122025c0230095010e04780428083023c0204045811e0112021c02d008501060168040808b00b4022408d91f20232007c00f01190036006808c8017002c046401792f6005a47ac963002d239e4ad801691b7254c00b48d59306005a469c96b002d233e4bf80169183261c00b48b392ee005a44dc95f002d223e4a58016911725cc00b488792de005a442c94f002d220e4ab801690ff259c00b4863928a005a041c083002d02060408016807700ec00b40398072005a01ac035002d00ae0158016907323d400b4085810a005a01bc037002d016641c8058800720e40014079911e01e23dec88f0f791f1646087c48f4f23043d347a591821e923d0c8cf0f41217646788b2908f233c4414801919e20023ddc8cf0f75211646a885c9033235440c47ff91aa1ffa419c8d31065205e46988169007234c40147d791a61f5a1c9c8db072504be46d812e9087236c44347f191ce1fc23fbc8e711091f4e42187d28fd3210c3f4447f913611fa3e8c89b0fa11fd644d888a8fe7226c43f447f90c611fa1c9c84707251fc64228392825f1fc409747d38fee04ba3e8c7f5025d1f263f9812e80f31f4c03c47c58fa201e202cc7c900b11f0e3e180588f4f1f1402c40038f4e000a3d2c7a500051e863d08002979b) (q (ReplayFast.packedGroup 6 0x23ee05a88fa9e2b0ce43ad4ef9863a2b8a73fc5910e9539ce3b3875c9ccb15f426c4e5b921a0184075819702be0aca630ce9b1cb5302e74d89290012001c002877d1ce5009e60588dd10f622ac49c8c61004e0aec0048007000a3c8478f89411212399478a866d11163cac48c40279cfe009a6d0cda112193186003800500120aec60588dd1272243446b8b23115621ec74d8929111e0b0415f890911ce3c5475d8ef91116005c630894098170aec74d8929121a002400380051272302c45488e91e3a2504793888f05820afc48488e71e2a3aec445801718c31ac46304f279e3a250460588e9115221e449c82bb121a002400380051e420c640138ea7124a2e0447a8da18a2a3682013c2bb121a01840128023122a0af44848f29004d3c86003800500120aec4868e9b12520acc15880b5018e06fc48e8d8b124a3a9c48a82bd12123c544458f21171e19a449a4f1d981621e4003800500120aec49c8f1d122a0af415f8909120a3c544458f271cca3cac336889a9e4f2434030802500460d0401382af01ee3c9c07e402780c6008c0138209041e19a47844f2b9d3624a431a890d05660ac405a80c7037e2474792c3cb1cad3c766058879057624e4486832f0ee20acc05a8ef9018e3c7448e4ef9921a0aec19782b105661dc400380050012018444782c11212073473281fd070e05740698195011a16ec68284910ebd3a3e0038e8f1df13c662aa84c698170aec49c890d00c20094011802718163c9448a82bd057e24244828f19041e3ca615780f701fa057c793c51b032d3c966058e7f921a0c8c4884c0b800e001400489391cfe221415e82c111ce24147548ea7124a2c9c74d89291d7a155460589189cff243449c82bb05620acc74d89290012001c0028f19039a3c5c003800500120aec74d8929121a39fc48a82bf120a1c6c06188d5011a2f7c347854d116621fc791c4430d9a1a02790c0290046002400380051b16136c49283c10796226c28b841e9ccb0aec48682b3016a399448e8f1d1def1db477b4e65921a0aec15881cd0566001c0028009018e033c447808d057e16ec73288e69e3f0aec48682b3016a001c0028009057a0b0447389051d4e031c492891d1b1625043b88f1d99ba136278dc55517bd3c6674d89290012001400386691e2f005c34c8ea89e2b243401180271c6319647184f13921a0024003800507820f2c47a80c70a1e13b2788c5391e1f124c3404f0d8dc216dc3b14f0b829a053c3a54f0984be0a6a783c7630dfe1d72782c0ad1dc53c0e16480c7170d3c06063850f16d93bfe19c87629d171dd47454efd84d2077277dc17d015a038277cc26b03b93bde3b88e769deb236441d4ef3816a136c48e4ef1859206441bf4eef83ba0ae2776c90d1dd70ac415c80c705bd092e12a824b06b53ba61cf8ada9dcf150c2f84e858b5a3a12772c54d0e713b8e2a684c89dc309ec76fc4a10df918b60e7862c9dbb089c17747bb8f76010276dc4790c253a3e3728e8e9db320ec46c8bde9daf089c3444ed5892213a2769c26d06953b46113833b05dd250e2a6859112862f7a767c2f706b53b3617b8ea89d97069456d43c78b320f1c26a4ec98012001c00288ce9d1300a4011866b1d1138ce3ce8e329d8f0c5c1744ec591ba2f7a757c6671d5d133e28284ce9d87002400380051d83199c7314ebf891213c2753c51b1d4d3af616b8009000e001428e8e631b2b1e1c6ca4ebb8cd239fa75cc1db0c4d3ade0ed862e9d6b18c43074eb38d7e1f2a758c2e704c608b2757c029004612dc28584229d5b16043a5852d06323aae08182e897471e045d14ea98e362352753c2d71c5300940118e289d4b146c7144ea3871e10b2750c71b119d3a7e34680169b3f16246cf4e9d822a150433f82ee9d37002400280070e3a233a74cc30505cd3a5e1af812506b53a563b48758825b04b409484c89d27144c2754e138b32384a748c57d183d3a3e373808c9d1b089c3414e8b865e2d0273fc023004e39fa744c4b708453a1e2d68b069d0b16bc0464e839b4223d2740c0b502e203da73fc295042539f636c86d7011939ee312862b0daa076a73cc1a9162939de0318023004e083c109825d053539d60048007000a1944334888b18ea22126d0c02500463682708ce1101c539ce34c88d49ce3040407e815d032d311e5f08c47184139be34580169cdb13d4735c17d17ca208c2e74e698cae0f9a733c3291ccb1dc43ae4e638d32005a730c0af1cbf0eac72ec3a515b5396e34c89289cb305941a14e5789b6395663486169ca70f2c31e803f0c2e205640a83fe9ca3199c2114e4f879a0f3c5634e4d8a8a355a725c4f917e1392625b84209c8f0e541f64e45896e17ea721c2e9047a0bba720c251042d38fe17d817906c138f60b081929c770ce417348d39352003400588d29c7314f42a0814308c201aa71bc2f7057e2b641544c61971e1d240df8c609c6b058c0684e3388f205645624e3183a20b3c1074e2f85ee0afc41388a1055202a430386a30d4a0e8456d4e2d8cca011c20f4e2b801a003c01b4e2983220402713c59511f938961db860e9c471b243134e2186e62f5a70fc5950e8d38762c88a5e9c3712d42fd4e19872a0eda70bc2930709385614987149c271adc1e38c569c231fa44404e0f8d32383638e89aa9c171a345514e09880e0e541dc47d589ee) (ReplayFast.packedGroup 6 0x8c0048007000a0d3400c82f316e620a441288cb0f5e20ec5df888505be09dc4a58935124a226c28b86570846125c25b8b99002d00661a680ad1d3624a406b8025004e0024003800518c2078c0d482df003221d44168ecd055100660568019099524d632183a9165639e200ccc61069a009406b81e305be1cb40568e9b1252009c63081a900c224b41a6802501ae078c16f8009000a001c1d4889b0cae0064463880d0052008c2118497173224d425b8f2712492e6674d892903520184496802704f6190437e81eb0d562e6247fc6570052008c1ee8511083d006674d892911fe0064593882505520bd477684ca98c324245dfc009000e00144868bbf00490186012890d0012001c0028061177f0b3c4674b7385e606ac1544941879623de2be84d490ff16d4275473387d213c2269c0b5057101860048007000a233c030891d16e624940048007000a221475d8915004a009c48682d1111e02b40be887f0fc221e444a8bbf1136134c39985550b0e23544a08f1d0eca3372399c0250052008c26a85d30782125c20d87330839134e030891d00120014003890d004a0b4444780ad004e2dcc4928ebb122a05f4442887f0fc2038405b8e9b125218dc4548879163a06a447f88f7003239b445184d3074a354c30b4b738012001c00288851d7624540128027121a24e4168888f015a0232488c0b70b261362415c63707960ea46e1408d9d3624a40d486370052008c0048007000a1c6c39688d505ee0aa44148af7162a1a6444d8935096e3942030c025121a009c75d80611056250404689250b3e3c040048005000e223c44289151d3624a416f850d09d613a405680b5078221fc3f088a901c6248401f89351d5e226a046c82b128224340048007000a221475d8915004a009c0148023011a1ac449a893905a2223c0be80ad10fe1f8444a8e5b177e226c28884eb19b63942046c91100c231842d8808d1d7600240038005004a009c4868b7319270b444674c61905625044868e9b125200240038005110a18dc0128c6106320aac27883c11925318648680071d7618440138c610116077415c80c716e531863088ebb004e2dcc4868009018e3554278851307d12dce00380050012243474d8929110a18dc48a888f015a21fc3f088a91cb62dcc30a487f9d3624a40d4889f104a36ac154823705ea3bca415c061122224340048007000a184419c85b31d1e1d743b18e7d002e3a6c4948009000e001449c86990eca2352030c0611221018e01f8c6080c30014004800710fe3aec486806300c20c6419c808d066a25041248007000a00244428ebb122a0094013890d1d920b4444780ad105623a43a587490b021aac3588925126a1e14408482b9d3624a40d488ff0032227c59388251b5613241548459074a153c1798e8480c3001403086111d1e046c004800710fe00944868ebd10562cb449c82d1111e02b47718ea89d7b00240038005110a00940138e9b125224340d48ebd05a2223c0568b6305513bce74d892911fe0064776c459074a3a167428bea9d7b3aec30880071dda077413182ee9d7700944868009000e0014750c2cb119d3a3e4868007010e033c7774af3819e0ae2054c2ff01520aa248cc59911f90096012890d1d422bcc4a0832f05660ac448c8ebb0eb61d740b58e8e9d773a6c4948009000e00143ba8e62923324340128af312820cbc1598919000a24e43368ef7026632dc78f4af39d423a6c4948009000e00145798e62985b30b40ee4af39d3624a47508919004a0024003800515e63af44674af39d422464012890d0012001c002888f11062e1c05a88cf1b2a145c2888925123a15546c58af317c93a860048007000a3a8446a4ea7823214f2616c26b1935246648c80251d3624a40048007000a24e475d88850c860ea477989251d4e223c0568c2d09953bce74d8929004a0ea4002800700121c6c46a8ebb110a06a43218555114530b64388af718593aee74d89290012001c0028ebb1e2d3b0e35d8748985b3a6c616892887430e843034e8591ee00643cc408d921a0cdc19a808c972b02d45ca4e81837e083a386c70d042539d62c884d89ce312bc3874e5b921a00240038005016a031c77d888e9c6f05f40704025801200140038025119d31861e283fc8c03146420d40258012001c0028ea91cb624940038005001200941e3c78518c2005a012ce5b124a3a6c4948009000e0014012889b0a2e3b0c39a4025804e245472d89251ce22504003800500120bdc74d892911fe23dc00c83a9004a146c286888f123a02b4265886b10e221d4437887710ae20b446e83c705522f7c34c86a50c0215742af80591c6e21a41e184a707f5009674d89290752001c0028009004a008c39a8c61126a39d4328889d114a222c43b8b2d099602b44828da101fa3c4c7794e718ede244448683390eb60ac43ae826b1d09396e00380050012243474d8929004a008c2e38e8112823ca44828e711cb603dc061871b11aa1a6449a88830eda39f478a4f299d02250400380050012243448a8027015a05f478e82b3016a03843f08b271e4f3aa4790c5551aad3c7e4bd875c9e3b243419c89109d03001c00280091d023aa2738c061004a008c7384e81800e001400489150aaa2f7c46e88e110de21ec44c8e8111ea36846ab888e9d030094011858717ca362c2e78e811209)))) (q (q (ReplayFast.packedGroup 6 0x239a5fbcd2715492eae5d58be8804f028c0134be980b6002c007800d12b52f9e0b582b8979328545d4c71b14252dbe4fc81d115352bd602d8b6e938b003457a49bd9566362c53449ad8fd221d202dc05b17ce26b24dcc5551919134e26984da936316042a485cc93530ce415849998b1623f202dc9bd00b62664625405b937a016c4e287650eda30fa4d0c1c90561267600880b09333016c4e28699181e26e24c9c53705d1263e1ae8361049a09fa4c5c6cb0eea1de6194875a813719b42114099802a0f9a04bc32f17a101fe3688ba880bb1adc37e405b937a025c625807f00ba266402d89a90d3215544dc878701320b2c4c94099813602641c3838906320bc404ecc3b0e9101fe02e8999013a026c35586b113721e1c38a405d813a026c4c98f130d5626f44c5898f137a3c4c02e89b10d6226e4355809d01361c54391871280bb264c4de807f1812268402e8f1317ee1aac02d89a91b9a267401f83a90ef235ac1fe84a1078226e44e0c6510c491de64de877910a5262e5e489b10d6231f44dc407f80b626a403f898b0b0e26f47368555189526d60698e848ef32364780407f937a01fc04bc9b117d226d203fc9bd00b626a42c384d11e26027404b807f0c221ac43bc89b913821554498899d0a3a199c613ce511c8e10825fbc05b135213d402d89a90a06302202ec6310bfa01744de8c27136218dc4c782cf17ee31ec0dd4c27937a2f24613898f0c862672789cf1313793c5e0de81a09e27016c4d4871b1e02270446e88d710de2c8c5fc8f2118113c0602d89a90e363c6c4e049b593821a644dc86511369362e27a8d8a988323ac43d84d88ef31ac44dc8779188131f6334871298f7026c04b821303360842632c39907d1312e38d89c0988735843dc4c158b222f825f2c74b02aa13625edc2fb0f63157c39c43a78aba0e9c263405b80b626f202fc39d0999016e02f851b182a026404b805b020203fc04f80b084f309d413c407b98be14aa02fc9bd0f62271463e8c65131613e45f489c1013a026402f85f700f6264c5ed88dd10de2f925edcc4b17be26623d8cc7d013a026c04c8c7b13723c042fb857b1886319404e809918fa3c042fb857b18f626e45f489c10f62262c27c88eb10f626f428b899d17c22f6c4d84f0180be26f263dc9bd18ca31f43d8809d0132017c28b85f7131613e44ce857b18b226c405689931792263c49a8c7a9dfb203c0f94c7d97d227044de878518f93bee05682a8816f02dc2cd84d888fb0b1c64c447b88fa11ea5a8c87716462d4277bc8eb0e8d31964d089bd18ca31ea757cb931dc531965f489c118ca3aba77ac2f906b53bce22285389573193c55c41ff8c5e18940ff86769bcf379c5624eed82ea173a766c2b903fe0aca680c3191a013b2608b82ec9bf337e4252407d90ce129203dc07d00f601fc2aa854d1352168c4d24ec19dea0d7275ec1170a7d3aee60e8748981f027404d868f181d3abe28687b09d430f046b14e9b820203fc04f80d49d1f12942e94e898842391c2114c3f987e27021d9c3b30d0212441cd4e85856a3bf41594e8386761b8c3b14dfd849a37f273ec4f917c939de3fa88ee9cb713fc6364e398d32282a715c131023538a6421852b0a5a1d2c23b815104b22b1a700c8a10c0d368632a8833839e189a18fc2fd063e20cc5f54125893a17342e78499024a2b8a6c3c5bd1aff0ccc3ae4d798ed635b63738cdb86621d6a663c993001a002c00788da849f1d245ad8f0b049e2b12652c4b70f1617ea45fc3d700751a9e02c88bf0d4d324e27a80af1816208c264488f93160034007800b111d318624f85531211302e0bd85570b9d09e613c8ae2977f0e3426a4005800a38e25ccc0051c012cbe0028e2a965700146bf4af5800a35b2041c005010525fe002897e810300140404037800a00da042c005010900e6002803895cf001457a403b800a00ea4adc00512b50dde002837695b300145974939800a2b9a035c00500d50116056817d16e6039c6c387b9008924b60a1813705d524a62c88746924b117c223491d847608aa48ac139070924362cd831d0e9924262c385cc920b0eac1d28ad8834f069c4828d53158a07ac1198ae0920b07046bc861481c302dc26c814f01c1069e0d38ada825b132c0d483a5055204b43d082370f8523fe66382a8910b0b1c1918c98878f001401c803711b62ca4441408d858e0ada012c0ad1269006628b8d948013033c15940078cd21cd2002c01909e600240038005004a0aec49c8885120a0f1c046889b124a38a448a82bd12123a243368e76910b221427c891c910b24e415d84f30012001c0028da1111e0f1c04682c1057e226c4928909194a239a012c009000e0014467801909e624340048007000a0234492802512120b3c1e3889b1d1219b400b8e7718161cd2046c90d0012001c002850309ea241447a82d11b41009674d8929003213cc0048007000a009438d88d5011a1cd41e38ec111350f1e279890d0012001c002850509ee3a0c482408d8012001c00283c6804b00644868009000e001416882cb111e245428284f9015a226c47a88ff011a222a00cc90d0012001c00280250032324c48248298dbe3a32030c6db0eb500a63b3875a804f058c06940238caa2e1200cc025121a0024003800500323a844734019815a3a6c49480d700c224b401280270052) (q (ReplayFast.packedGroup 6 0x10841ca84be9ec3199c28b84189ebf11842244f5d95a211327adc4f50afa17327acca3f1ea31a6451c4ad5944606a44f3488182d20d0a3a9c5410a7204dc08c444d8e3a1c6c27484eb17ee1c8c2268e5d1e7222042448c4b0732108c3a9876302d22bd47898b2f04ca097c56a80c1008e2b9c0d081bd00d23d442244ad580b613a41cc848909d62fdc39387230e3a1c6c56a8049187e0044105853d037611847a9c0650af11d4e38d84e909d62fdc2268881073212243b887f10ea63d4c04381630dda19fc1778f578e3a3d56514869914453d4e59786e304ce1124033806908c20c5c29e82e7185f028c08c4bf780b61d7478e8758889b1fc458e84e907821c7438d8771185e23742268f2709222fda226c4eb09d212241cc844d088e019c03483171ea21d4c33f86e305ce2cbc06789fe9ea31d8c341816904ca2cba617cc2f1e971a64618cbdf147130be5ef8a3e97ef13ac3f8871d12de30c459780c510de30bc5fb4c5d8c7e0ea42808c5c9e6318d43198a52965f016c0058b2e98631b8c3b182650d112fde38e8bf71aaa282a617c8ab10de1fc46178f2d0c66184c61886ab0ec61a047898a0e9e5b29fc79089d8985f2a0c79089dc97ef1c7453e8f2113ad2c762aa854d14d92b5602d8b2f15ce2b5406844098812103c2344ad59e2636da440c4eb0fe21c742a0853902c6028c09b811900b625bc7938c551d0612440078ae68fe31c7438d8a93153a24ec4c089bf17ee2a1c79687710eda1c8c3928a43155622046178a79163a295c28084a10fe229a427483c1189614e42a18ad4963b1c6c5fb8f2d0eda2a744408a870e461c943b88a43155630bc53c8f390e3a3974549841908462c74244839907da13ac7a8853d02c6028c79780351e62019c0348119062e3d2a798c1631e5e11243718f309ea31c94275871b08c215e42248f310ea619fc4968a2c9e631d8c341816904ca3cba58eca43150e150429c854319fe04dc58e84910d023cc258ecb1d09d60f540b180a31e5e046401a8f4b86763d2611182e6963b0f0454e863314d20fb41c58b1d10d62c5c618861318c62a9258ec4f5007a18cc4df89811276355c2648c8d13c202bc482804713f609ec15e81f310162c5c43b861709aa2c742c484329e733bf42a08539026e11942bc4efd8902117425d47f189ea18cc1e583a909420fec56a885310a2150c2ab8553113e14e4303842503561fc456d4e5d8626150429c813708ce15e2617c71d0e362a4c3198545185e13a453484f50afa24c47368a5713c239744358871164e21dc57b88951cca173c2e680b502e2125c65e841913f60e7463a4e5d9cda278464984f5137e2604646839d120a107c20c803d008e125c4fd85cd04f60af477e8896985f151431983c1142a397453484f50afa31ac26a887b112e30ba72ec54509d6355405a8e5c9687031427548818e361db43b88a430e4a1c9c3918a870eaa22042d98a7916863d22735c5031cd52d0e2a280b5168639764f085031aae26b471b4b439a9e2f22440c57b0e3a1c6c5498aab0c66290c5438a6909ea3ce452b8f49016a05ac26c887910fa220443d8b27104a1ebc3f48897181638dc4f08e5d1686065c09d81311e95397615e8a1513f60ac402381cd1a2a3cba5a1ce5d014e33b408089fb007a2d0a72eca6909ea26fc4c0893b0992132c5b985531cb93d3e0e682b09c6f02b415f8e369e930acc5e44f3f832e066409c804701f93cde09f83169e5b3cdc7a4875b0eba1aac24986d91e7e1c6c797816702d628545168f2d05663d3616782ef033e07727a5c2e914593d267a48bc89e8b09943414f378e363cdc50a8f45059e3d243ad875d05620acc370816b1b993d2638d8f489e8b1c6c50a8f451e930ce45164f458e363cdc50a8f471e8a1d6c3ae86ab0dc23cb479781dd02ce067c1778a2c9e8f0cfc79e4f459e863c4c3ad86e31e7d3d0e2dd8f418dc21d6279fc71b0eba3b542de8f2e9e7b1b8c3ad4f3b85ae0e0a79cc4f50c660f2c1d484a11ba22f8279bc71d0e361baa79ac26d0dd93cce1ec84e897ef1c6c38e8a930ede3ccc79a875904da3cdc79786e10dae2fda79bc34117913cd638d85ad02da3cbc19f8bc89e671c6c3b7871d15261d6c3ae85ad0b5e3cbc36c86e317ed3cc63458aa49e5f016c006800f00162352796c05b0af61c6c5348a9d0e3a2a4c15882b9059e1cb439582d113f601244f0897b0c6e396c0098a5707da3cae20f842108c60ef278fc76f1e3e2d5a794c4891e4f1a044b74f1f80b614342d484eb0eb213a478ec16916193c4e02d8341067e2bd4006800f00162b9c597872d05693b562dd875d0ec61c9476a4f01873a107a729c69914c9393e6048a0a9c8f011c1094e35808e08426e6c26b138936fe06784ea938b016c4e246eb97ee2a4a374c05b0b7a345c006800b198e00e401b82b8863f0bdc18f45758dd2022c37545718ae2019c2ba417f9a6205fa18fc2ff063d36c63218e78920b007c4824da18066393a453c4f9114d354e2818db0886700c46a943b388660eca415c4f91055361627f8e52935f02446df492b925626ba6adc4f91221349e2808d5a909f0e444274b9189262e4263ec6d51b4131ee36d862e98cb098c6c24c4b8912319248ec19d123930fe0518e34981f1a6454c488b80b60034005800f1115302634c8a1091cf016c006800b001e) (ReplayFast.packedGroup 6 0x41c40448313002200541de8067213b046429f509b862614fa84cc8a11156425484b4bfd91d622844559097212a295c5348aa517fa2a7284bca8d14be2a2c5fe8a4ca12b181c34781a913e942468488da39b462a8a844ca8d0d762a2a838d071002a4224849c6670cba0eea844c60920e2005431883bd06260eec03486530cd64222848c749211f23ac4508607152142364c38ab2a113315429f853905ca15ec2db90891e2d422e6838aaea1130c640df8ab115363ec435d8aa2a10b2acc5348587150d41f683e8a5ea0f72ab45328587150541c683d871d20e1420654c83cb14a541c683d9071002a18c41de8313077601a423184070cae19b48408c550a7e0b940de9084a10f2a2427a8a6aa10b15ec0d081bf0e3625bc5598aa518ce2a72841d08314d541ee304907a9c17382c554508393722a22840cc550aea125283fca670b0e2a1283dd071062641ea83ec58714f941ee62a85390a7e1684170906f0e821e5483cc323142541de2aa8a7ca0e300542db9070a0e741cc83ac4f509f22752839ca5d0a062742838c539086a41a2837c96f0dd541b6552868b152541ae5488aa90d322aba834c6090779419e184806aa0cb118c1db5063821e04fc1764e639cc6221a830c06b087a1a0282fc16902c60bba0f7c1a9057a07ba7c8c78b1f211af60e086bd0c29230600688c09c371e2c70d505d88c6119c2fd505b86560e1a82cc939061615ac2b28901064604541c083850592065282bc6cd0d9e2cba82ac7150e1e096c11c866104912eb625b8baca0a71b6c3b140cb819613c23ddc17b02fa1eea828c68b142120de41b8320a09f284434c8a14a09b193c313504b84d2076a824c3130839411e6868a149fbf3f7c5315045868216bc3b1504382ce0bbc672823d045940960ec82b9204a139c6845041855e18ba81fc103170540f6063903b85920ada014c6d9005140e60e682b8a06f073415b5031859a40c27e1c6e51f852c660e88b18a06b139c15c5033891e1d8a818c341205f030c15b502d94ca40ae7e78a5ea0530f8c01d5027910e39bc459502595e60ae47d18fed203200da579c34115e5408e1f28c8f066a0cdc5f450219b9a18aa80fc0cf065a0ae2806c3e5065a0cac806501d952a406e34c8ab2a0330f8c317501786460ba2808c1d1058e195480850158fd236e415c501395b21d02808cf1d08f92306005800f118136460bc8d90a01f2cbc15a500d801a3ffa805c6df0dba2cba804c6d30daa2cba803c5bd019e401631184f0a0071a3c54550018da21dd43af4e9f9d3e22ca7ffc3e307ca002c01d4ffd8276064a47ac00f0016003447a4ffb83b22cac2784ff98422083c11f829a9fef1b843b14ff58d1e29427f9c62703b22eaa7f8c48307cd3fbe1248c909fc33f845314fed8dca1b9c5974fa58b4a3e925bbcb770ba13fae12e82969d671b047594fe985922e1a7f3cc890eb61b5c597452f8a9a14ba22dc7090489093e29e8539021e10f4035412785ee20f446e88eb1d9e0d745ef8233049e049c22d4fe585a20b3c0244fe3860e338a71ec5fb1c7a17c26a2c545075235147ad409783a2025a7f0c68d14c9319e35d8c6717e934ee3138d3b0c553f7e3478a5e9fbb1a6452f4225844a00327edc62f0c4e19341f34fd98dce1d6a7ebc7070be93f56181830100d53f4e3268baa9fa30c24183806a9f9f1a645344fcd8d1e298a6d9c3230561016e6d98a84800b016c0024b9980b62e626c1c05b1b052cae02d8b2a801b016c006400b80b6002a007c05b001d323e02d8c8e86ef016c1bb4bcd80b62f3256cc05b15b124e602d89389627016c589404980b60122025c05b00952c3602d8b0c80d7016c0354fcb8e362aac4f08a57148627ec28e80069f93351c549871b15213f1e02d82e705d20884087806a9f8b194c3698fc387b618a27e0c05b138a002c007800d007618a260cc2cd18313efe12181ba9f7b0b346a74da780b6003c6d34c1180b616dc2dc8c109a2f016c68b85bd0b76002a68bc05b0b7a16ec0068d17119d3eee3ad8dcd05713ee62fa85f908ca0a627dbc05b0cae107420c851d009136a602d800f1b513c7602d82b50c563c743134fb5826e30ba672c16d19c92dfe5bf8daa9f6713ec5f04fb18e9a307430a4faf80b60034005800f11053eb645688ed0d622fe2003c2d50f0e001a7d5c4890732111a7d4c5670a793e9e00a844104593e9602d843d00d6159c085853c9633196c58c4fa3819a0ae27d0c1b11a153e7e3738762985f058c6174f9d82da3e4a7cdc6490c4d3e6608782ec9f2f08843414f958b4e3cca71ac66b1c693e4e0b2853c9f2306442fc4f8f9c82205c5f541538a5e14ac0a981049f1b1b5c3ac4f8b80b638541bb4f8980b61c443878293096a0ddc56c87409f0f032c0404df982d20292094c5550b0e24c427a88eb11d223bc437887b11b2226426384c909aa1ce448483ab02520f3c3528df8984f309c7c2c05b040601227c1c2d919d93e063878daf890236ba05ec0bd01013dfe39487230be13df61658f7b82d605b41594f79847209227bbc1cd17a13dd62888c4a9ee707643134f5d8a223d727b8c16d0c4e18947b7c48f15e93db612182e69ed7326c1584bd996461fdc3a587470a56096423b8bd89ed30b2c1584f67888a0f9a5d7c2d7175d3d9602d8667096e145c6ca85f105ae0b540248f639ca2))) (q (ReplayFast.packedGroup 6 0x110c7884285850a0912112c22521c944de01b803901193c3e2218f0e821744d42d2810b0a7944d622185a10a7143963418dcd21ca1bc2899c53d0a7e16dc5ee423384661bf2898ca6709f2277a897c2f7143133a609a8ce8a25b074c15c4915827e2452895cd31134d44a62aa8a5ca0e341c44f8512797d234244ad409f813e00da828ca0b20a2283a827d04f1415449634082670d0d448e5f889e0a24306bc0d0410b810e1bc40854e639e5e003473149b5936a447e0e682b105720b34384511b8ec6446c29c511d958629f288dc48d17b9446633583ba994b062c6524113844a1a0a085c10b022601ac6b88080a22f29a454e8be114ad445636a828d2155444e0ec82b8a223297c7e68a68a21f2a1428189dea21b3434516510b882a104c2f8510797023b0c54050ff851a1c52870c5b70b72423a85bc00b0231314625f85f0936b271459782b88a3f194c1dd40f98c1203e21a2c3450d621abc54b434595321aec55042ab91de22645088c21146103e615590ff068a03e428f8467077e199c22dc71b20dd105e2d084948773197433383b881f3182415590ff01f20d161cb86871e8a2afc172854102da438207cd0b321fe0e5c155851f221a24e407c81b984421a1a07cd10d0556147c49c83070ad6159423383bf0cd6194c20b8415218243fc1ca8397002a314407c8325068a003c24981b90a820b9422d40f9a21642dc883834b002a004c19b8197016203e416f89b4a21b0aac87f8397221a15041728add2115116e22d824518fe1c0c24a800ea21b43fc0b6908b1e8a2afc366800ea2170cec19e800f0b6e1b5c24a4c5182da3142884c82920dd441e883834b02d205b42775107866e13a42d89105801a42d2881c5b322022c343ac51018b6613a287fc51f21fb182425f50fb9e8a088487cc6830d0e110c37850f785ba0e22155c609055543d6298868109261bc2879cbf91439438e009844521c543c65448a451cd6278a877c56700d543b62f18494a1d7235c59187491561439e1368758a1cb068404150e18926003a155c2ab0a3e439429890e102da12fc5c8800ea17b0034854cf2f0016398a63fc26d18fd37766ee8a86a11f3cbc007800d0016343a628c08902ca2f742a042ab8a3e119c1ce8313217a430425f83bf0026105420b90a921ce150438d863121d605b449c82ab001e0d2424990b3068b0a4c62842ab8aca24e4318826d04d2097c31790ed0ce215ec12f826506320aac1a28ad9048a068c558908f0e950aae136826902da022c2e1862f04be0c6427682ab0412068c8488ab0a1db1cec38a50eb82da159449c85430b6616dc007826504be1cfc12281a30e362ad44518a90a1d3229459684c6a1cf147c23383bf2116199c83750e58a3e12fc189801321c71504854c13702ca046228fc6092152147c189868705ca14fa865c6670cae1bc2854c6090a3e0c4c85490e11e220c4c86550e184da1a0228fc6090a3d437e60e8ec2a1932bec8648538a1bb002c2458ebca1b713c42748515187d43663778be8a1af117c1cb83b6a1ab28943588a28a103299484084dea1a7296427b8a6aa1a31a34554490395622a8c52a8a6715363b0c1e58c1d17f502ee05d890281f303e41558100a19b022c1a150c997ba0e5c04250b58b62003c83cc00b15cd409e1ef803a9a5b1aec51d4ba9a0062a5a4afc39507cd1c2605180d28c1b2a9435d8a9c8a3f0c4c4af8d2d216a1c8c4af83131a5a2ea4306851f20f214e485a875521521e542d090268a3f257c1898d2d0a7242d43aa857b175242a430687810dfe1c243bf834b2192003c29f85b105ca0b8408780a1032e147c1d7866b00d606e4122451f956a42f4318851f219a433e5588a9b1546295453386bb18d9433632a862f009a0abc07c8a9114aa27e401289dea1930c4c1dd84150a7e045c573897ea16b42d43a04d2d9a5a41ba75bc6591d6d426e2808a5c91ab398c46a4d2d8c1a257c5d4908b1a5a0c4c85490c106320e7431886670cd219441dd83bf001e01a429c85b1092615ec391871504920c8c50a908d2132426a813c00f0016409a862c00b1b4d34b618990a915a643125d4c95f04da097c19a8ba91a59426e475874a9a5b430483787150e46422a4afc3132152430469690c9219a0d2484d895f0a72124c867871b2165433e3c08c5106c61d02866c31321522b4c865c95f0a7d432618990a92136430c84586671eaa1baa862c00f0016343c797495f801e002c4af83bc9a5b34b4189853f218a41ba863ce0b155d431604390c30cce422a861c3bb077e004c4af50c18826118c1df50bf88c61c5285ec407072a0eea84ec2f7147141c613d8a389e2f1a3c54b460da0e2005484e8f170c1a42e485e800d022a05b429d8bdd087a08a41db86830c9a197c37850bd84d242ee11181a0a1730cec19e800c9e2f42748388015077a0c4c1dd80690a7205b40068af5044642e43368f16a17305b400690b7866a284a85ac2e10a7d42ce5548d2315214276304909c9e8b09b47a2509d802a0ef41898067213942c655990af952a42b634c8aaca1571e2c38a509da13a42a60b681650a754276008909ca14f28b4511868f144d42967aa8a2ca1471a645144fad8c62197450d8a2f143a28945138a2114520f2c7d68bfaa143295453384fb150941c63049070a13f1a34557413981fa03fc09c80b0a0e3) (q (ReplayFast.packedGroup 6 0x16e42bd854315621d1c475886f150a323453343afa1fa08961128397075e1c6c1dc8538a24741f487fc68f15013eb67d6906ea18716c42da800e9f5b192c1d88faca13316842d2800e9ed33fd45264aa78aaa2a021dcc225072e264c55383b89e330b9c12d83809def29444fa8a6313b644cc0124bfd851a0e12553c225072e2ff41d786670cba004c1df8067154e14fa5fec3af0e360ebc32e8667077e01a411283971b82430c29f810f17fa03e478c8f690b62003c3918ef722453da633485c301161c8c87f4f1997fa0ebc32886670cba08941cb89931b82430c8468669002a430429f810f0af603e41ce86310f0e3c642d8800f051a3bdc395871505ce1aac6e682f1056228543a388eb11d2228446c909520ee1ce278cd08d0af6170c04581dd1e323da450a4f199a864264475874721123c6484a50c38b6e101c0074bfd875e1c6c11283af17fa0e5c2d286670cba430c29f513389ee13e44e750cf949a14144eb4bfd844a16942d0800f075e1e141cb853f021e3bdc07c8cdf224a194432e859f0cd2199c2bd839d0c62433c2f083bf00d22ff4891c31705cd2ff63c2828d22461c5486986ab17fa1d1a891c785051a064438a86ab211a1d1c475886f2132448a867c7850cba430439485faa1971d1c7ebc6bb141d0ebe1128397075e14e26b9c8ad1ae53ac614a82c706fd2cee7eb85f2875f0ebc515475195462a6c52a8a670d761cf61e584f718d50ebe11283970a7e043c86586091b820e5407c873d0b6e003c1d786e70c5e076450943af805219bc33883af00d60c1c14187410ea207da39ec225072e18244c9873d21651efe116826304ce18ba39ec225167601a41cb90cb0c1243044c98dc1072a005407c87bf0caa3ac486786d50c5e097439e8714a19f0c1439e90fe9d631d0437f8eb10c5d2cee11283970c12264c1df90b30ca61efe11283970a7e432c30489931b8215ec1c580f90c622cec22783af0cea1efc18290cf001e44cc49b897d13762a8c5588a9b152229545208a850d7614043a388ef1132456e349915798162b6a899c59f223e284a867c57b0b62168455a90ce8f7f089459d83af089e0e5c4c990cb0c1215ec1c580f90c62149c3a087810efe0b9c10a893713762a8c5588a9b152229545208a850d761404609874711d223bc45b88990d2619f460587be967708941cb8609132615ec1ce83bf0cd62ac45518a9b152227e435d81a90e8e2cec6d5511b84ba0912142c30104320a1288cc1cd04dd440635d8a9d05ee28ea0fbc21903ee091287fc00f049241a277bc25b1ded438611c82e6a19708941cb89932193182484550bf8d1e41da849c21905cd41a624284930e293bde10c8267217e01aa6f4c74714aa2a6c5338d6791d622ac48b49939b823c44892800e880f1db46444225844a101c38d9093077318248374225880e455c07c89931ace2bec29c853d049e04541718243044a1c8c3ae422588be0ee422191571bd245cc1124de988be0ee422180831bd21a0a6b3c4070e363bdc07c915720a218248ad90c89327101c8ab80f90e36264c6b385389bd31bc4865864b1bd1264e77b80f922ae32cc304899321913bde8498407880e455c07c90691dee147c22f8412a1933af446a505198aa14dc8b44ef7880e455c07c8cb3080e455c07c91791acf117c7e344138a3e14dc8b482ef0442089c035813f119e104c86e4bd19326457228fc53f05c61a1a209c16b0149101e209860922322f4428f84070c1218c42bd839d15622a8c4fc8a911dee2a6a5e8d1572192182407c9175043a0b9c183908a8827147c3048671080e455c86480f922ee359c6e0906f08261d041738cbf128a42ec2d0879517a24142209d15701f2147c30490c922ee359c29f82e30ce2080650981c9056208040d04345868a1d1a203d0c90c12455c07c9133022a101c209866b1bd22b4c00686d90446071c145826e8827101c8ab9133022a4324304851f01f219d420991010b6e4384014800ca1c344cc08790e104460b9c87f831700d20ef287fc6d90eea43fa880c0f92235101e8ab9133022a4324304851f01f219c43378415080e44048bb85b7136a284a8bbd17722e943268ab90c91ace45e28bac5390a7a117c087806a8a3f455c07c851f119a20a48ba8229001a45ee08a82eea0d314e422f9068a2f33af446751758c12455c46783131d79147e304851f22e945de10e82e7060e41ba8bac609216545ce85d81d5001945c610e81a09def06a435d8e011ded07de0fb826e9e332294596868f1e3145be0d489faa2db1a2c459516b8106021404090d899eb1e2c67a516984520bba8b3ca390d1e28f28b2c6bb02522fe28b1c00d2176342c12e8714a2c300340e990bba17600328afcc55010a457634091250de1456e3048312a2af28ac38d91569307022c4c1515983b20ac28abc60914560eec33390a4a2ab1d1c475915390de132a61ed1251e2230f26eecddd1505426e27a88a29a87350c84d8a46a25344a45345151955615545414cdf8ede337a8a7cb27098d45365fa8aa298e32a1452a8ab12142299c89c8c711701452e27483c117f545265ef8a18a28f030c59751458b3e14e28a1c70b070d450635d8bfb17ea1d1c019825508f2056459b4f19954a3c64540513f938a2cbc15b513d814600da89dca2d0aaa288289cd07f156143ce8798a209e23) (ReplayFast.packedGroup 6 0x45c7a98afb0a8243ec7a2843d088601ac3e0800aa07711141cd8681092245727d6cc5504520684221868304d61bc27d4c53d0a72043c21c806a9ea7045c57d8e4305d215046b3814308c215e2778c1150e13390c3844eeb80c6431a693c301197e45c2384c00505d1018e03187511e46197c3848a9b14aa43142d285b5150a299c557857b19ca0bc4638c5550e7233347d9470980c6197c33087088f8305a477547099e461d448628aaf15361f046938f230ea2431408a8541087a14f42a18709000a3e947e3831918e11c267918751218a045411090fd1c861a0c52083190d561c22693c115127a1a1c778843d1ea6093a3e0cf230ea2431408a85411896349c60687c09ea724f4778806b02860bb2778c24305d93bae0a080a49d471a0c1108e179ace093a704cf2315ba0fa42744de99e8a33226b3c56321dd357e2878f909a4f3c8c3a88733022a150462584e909e203142924cc59eda06da5fecc4b09e11f063a88733022a3a747d48e4320c11d463678e8c8e67003c597873280c7018c558442d864640ea20ac32517f9018e20a80630af6197c3188750882b18c432f80630af6167c49b897d13762a6c52a8aaf15462a1435d874711d623a447788ab11b222641128cd91a4e0f1434b8ada875f359c5fc40638cbe18c41d780630f81056635d8c6a80c72ac420a83af0cbe19843188527126e26ec54d89f914aa2abc5518a850d7614042aa8a130646331445488af115a236445b8859113223b466c87391d861d1c6bb86950d2e056418f805904a621846a8867d1d46277c031842c998b2a8c54d822517ea0f040df84e9207a149263ac43f01092c2621f800e920701a47a944158c62197c1d784150f832ac454d8aa322721aec6f44415875e197c20a8539189613c42748525018e284a20ac3af0cc22ac42a187911426105418c8a9b155e2a8c52086bb0e1343ac5ef441599fe0ba417381370af201a4232905504ce08b465f8eea875f0ebc32f86610c6210543e08cf5096a14f4087870900d51f0620a83af0cbe198431887c1228a312c1a684f109d202d42798ab113762a6c4fc8a551546277c160803f015a038c3f287df115a2c8c8a08ec28f83143c0c88b3a882b197c5848631156224dc4be89bb153629545578aa31482240c53384f7063a0c6c20a83cb11ba364c5ed87c096130ebc29e81150cbe45146258afb0cc218c427884e9016a13cc28782df01a2182c58481bf05620b9419a81a1165e10fc01b4b09953627e452a8ab11546277c6f88bf5007e02b46af473184860c5a1d7c5630ace01ac32f86610c620ebc39887098e120c64481470985261e2c7ea9181070a3bc40c58e4305ce1c2410e823b16120ae2398c5630ace01ac32f86610e6213a46258acb0c1643f2398c5630ace01ac149878b1faa385c2f3850f064643da1d7caaf0c62197c2a183af14ce105446e9184882b1cc454d83cb14a90ebe318865f0ac6159c0358543082a0f04625873111ba23ac39c918318ea0c641d78bdf148931d656583c10e62237466287389597150408b821d043200ec1ef82828e6322ac1128ab0882b158c2b3806b0cc203e431884e909e217942f1850f082a05a463f834b165e0334157860b22e22b3401b441585be150c72181170a6a30fc15881bf073600dc65f82f10e722374455914d15350ebe8808748844b2a6c5fd8aa283ef192c83740f981f207dc11284671f590a0e00781150a8107de515822503ee24e407c84670c120c4c1df81b90ca642ca0fbc0f9044a182423383bf0ca641aa07cc7310e3608941d7873101f22b2c51586090626089423383bd075e1cc42a089392182382407c83070372045420a86710aea1254007828303ed1056304822508ce0ebc3988565077e10547048543073a19ac2748ab521d22ece54d89f918ea2a42398c609075e03e45d9873119be3972398d175044a119c30483bf176619b486483bd002a004c20a90c106260ebc07c8e5d0a82159c61781190112021c0ad915d03ba17e439882b7221945d611284670c122ecc8648313075e39742b3917500d52ece304822508ce0ef400983bf082a430418983af1cba15042b3918b176604640ad85f90ee641aa5d9c0f9044a119c30483bd075e3974704918b0ace01ac1898541022a06e4837917d0ee62ecc007518b844a119c30483bd075e39742b383130a82004c1df84152182462c08c808902b617e48458c2b22b9462e11284670c120c4c1d78e5d0ace01ac0dc908aa3130bdc5204b099612077270bc5670bce179470b806aa30f17ac1c2518597be29028c1cbdf147946063c582931faa0e141c0819105b945368a68ab0a1e728b45179149171643ca8bfd0ff14f945f636b875f0e0e1252277c03b006e13ba87ec2931faa09127d6c64b0cae0efa1d7c3af044a14c487e8fad0b6616c48be86630cae457422d517d844a119c30483bea2f33f541754fad875e1c6c7d685b90b6e43f4112853108ce18241de911b001d45d60dc906e9f5b0ebc38d90fd075e089423380f90c1245d44c183bd077e15e400a865700ca43d4116892d1f5945de7e78a64a2eb182487e82250a6212fc84c911ba24a41ba87ec3af044a119c864c65d0cce0efa584c26322350ee61838b08875f08941d789390a6603e47218a2a875f43241d782250a620e7455f8f0f224a1aac84c90c3001e))))) (q (q (q (ReplayFast.packedGroup 6 0x28aa085d1930aca06bc031866f01f235c481d9135021643146f48a2a9c1324e42b490fb20cd35c62588ef4911b464446a456180b222342b04d6f848637a2633ced30d012fce2b184b10be106be0d78ab091a705b46b7451f9f32043c259c26505d10ee679183b90e8214fc6e0851f224a0c3485b43b9887a404a112c30b0e81080600788d2835f06bc5518a9b0d7612cc3358a5500c62a443188527075208042bd8cb518ce304c47588e910de22ac45b8691044a245c34983c514ce167c5428501137624dc263855717d6205c42d8bf2840328ac3188063096619ac6b881af0772295454883a915462a6c35d89bb126e080454285011c1232d463388eb11d221bc45b86910d2614e426384250aae3e3c33e4e0994aa2a1428083b915220ea45518a9b0d7626ec4be89372272162c2c68539084a312c83f8ec3212223ac47481ab115622dc7048bf50cfa35841288ac4a0ff0c645098fbd230908066b88afb09661dfc29e874105c60b841838fa90402233a1dccaa314aa2a4454d85431272159454285011c120c6483f8a2b233214cc2d885b50772431283fd07f1262299a704cec31c1223a28ccc5691fa224e42b2831914263ef472182e70a4a14d456584e897e739045f941af9ae206bc51580f92342466c21e8ef51d7a1c048cc41af896635c451581af2219468649c85310371467e7e8874098c7318c3a341af8522354c18381aea32f0b1c4d0896b226d35c6031908b0cf235c403184b30cd618c4293893712fa26ec54d8a9114aa2abc609919d10f223a43a3874b0d5628ac18c8a55232e0c6427b8a67232a46628cec3a911b21a8c35287b117d61f0c42d84310f420f141c95197a3322f848ca8a66a3170a9c2654d7180c62a445578cc314562abc259866b14aa018c5488a9b137625f449b857b0c62462c5428d711c2d462e1d4858b0b1a1404351855518f21a943d88beb0f961b1470488a911d218548a7c2550e9138261d4914e9ae3354c259866b14aa018c54883a9052208840d78301148235c45ef88dd10de131c52a84f309ee38245334d719aa6150c2aa8afb150a233c6b8821f0dfe1c0408a85f702be390a0d7c2211d9206bc467421f9e46087c00651858a4a13a210fc6cf022506be0d7821f0489455e16981910711416621e8c549c670c641774df99ea637e40054d53888a3c8c3a88282976710f434346018ea20032259ca2b153612cc55186bb232603e403186750c62354c3a388eb11de284c45088ab113208943008781060a1d0449c829320b118061e08a910d222a6c4dd897d126e29043008a8517661a4c1d2915709e62ad42818abb13bd219e43391848c0312dc8cb85a50b42462c3004d53a326354c3c083050e8224e414990591425354e2bd8063153612cc5519193152227e44dd897d126e19d43188a411426465c54291391aa6104405a80c713be38dc3f087e50fbe227c4568b231766089435e8ec3074a38ca8cbc5650efe12dc2fb87410be204ec28c853d022a064a259ca2b00c619d48c980f90966465c8cdca1320ce05b419a8f232189465e8c980630cea03e42598a13232e419a8cccc3318e6233a8cbc337066a431422186cd16032c043425195822e3d4c5a382ef0b6a089c005519380c61c828c8cc55196610f47ea412791ba049c77cc31b1df1301e02c8ae110d2301a8c7c6c3079e184a603cac5094a301a8bec89922f9463619283272189462e19a90c4a30b2b1425281770ba146067ea8fc69b53002c6d444b3887a12cc2b48468a2fb173c2e68f0b0f96219422a84a4a0cf3f1c7f19066a2eb21942524cc99faa33228b8cfe31271458e0e0914d8d8a18528a2c22100d5450601980310c2d443649c824e9deb10f4234427784ee3bd23d8c2ff0f613be65ed8ef8a20335840bd85d4a1fb1e2c0c88baca1f30c143a050f785ea0d72877c15b0262064a875c57b1aa943a619182e68c032fd45fd81bf07820ac415c82df01da180286ec0b501c9432606683d5007542ce2d2853c9e1f02fc01b44a7985a3c3c0e990f8882313c420884ea82af1ea443484a6829f055c0a74f0f833e30b26f0c1c11bc1053e0a780e4894f0ff41ff8453094d3bae0df82b080c7018c5154da79faa405a63ac74714221ac45064ac988923af2305c65f0cc2018c787860b1dd60cec19c833d03be40f46d38c750b6e2b240d04eeb81f23c1c2db85b921663bac00690bb1912088c65f877505de043c18b4eeb8b6e16cc1f585b9219243a43ba8c8921ba3baa874c5a30b6642842bd8317021e0bbc116826314260ae405a8a67155e2a14520855509b233366668bdea1930b9c174822d022e14dc1cd8082a16716cc2db83eb0b72390c08b85370736233c8b08a12a07b437457d4c759b4e31d45694f0f80c6182c7878d6721661dd467f903d0672284a859cd67191243048598cff06523c1c29985b905de003411650b3a18240f419e90b9216543062db8f8ca16732241168ec905da233c2998f8d001d40f617485331e0d3c3e03489030b461dcc783875919120cf438086d722c6313c775c00f119d018e38f806297a3109433e47c1866e0cd4006441385de09bc08a800c80c703e40318eeb17a21f0478784131e8a05b48624bd198aa08a47d6843d08861a0c0d9806b0de2043c7a291688f8340ec3e088ce88273c3c8ae84450a6210f42098bd08f83) (ReplayFast.packedGroup 6 0x2fc63c4851b05ae1cd210fc21f1ea927ce1e084970831087e5f891d9043d20ae530913313e627640128a4e843f2fc410f878510563d8c28684eb236e12dc8f7cea70bf217c409e815d03253d8e10f8bf1105627fc16782d1144628744f389cb09f2009450d8517184d3a9e3c284b7175a17c40798f62984f1e1425b85f90be204f40c98089184e1c625f8c21f0f0a20ac39a84f30a2e146c0258a251446272c50d8bf1143217bc01289e697e31e1439a851714360ea42868a1d0796146c4e58955132a243c27989ff1d4e2fc415f8a2f10de1a8c35290f39b26049a2f7c2950422084c0cd8fbf0bde0e2279ac8ab1c5e185c740c1a31d013a9e3c28cdf17122c2c860833f06823a9a10fcf350fe2087a79acf351ea92ff6288873302ca05a45fe85409e6b087c58586d917121db4860875d1d4e0d044ff4ea78016003c3a98f3500ce1184753421f843e429279cc51d008e397479c8422843f288451691f523e643cc8f784eb09d214f429c80a3185e058c1cc848909de019c10f8448a3df155428a91eea3eb289451691f30dea15548f851f3a3b2288487991f523e628928fac82b0f0e1cd4288853d0a72473462584f1019e30bc674832b165e1234240870ea3e720ac879853d0f0e1cd48f98a2d195a28bc3c386f5121e265450e8a230b0e04a43a58cb50e8e0c6451386ab070e33a41499060a3e714748f38a2ea2fb098437950f3944a288487987870a8645f487987870a861bd48f8c90f132a28745178a2d1446286427a8587025245243a38b8111ba1b1418e887b23ab368426a51c5802a06ea879d1c50dea28942a190f3144245f6516914911ba21bc79089cb1b3627fa879ca21144628b451790f323aa45244878995143a255436186c507de238427a8587025245f28f7ca2d139647b68a491eb97263c828f4ca31139a02b426751c5905647148ecc2cb13fd471639a91e5052a28942798543238a14448ec51c589e6240c2a186f5121e265450e8a2f145a25545118a2115aa279c2c391c50c6e1a948e081290a3a1a8c65a8bf91232272c51386ab0d8a39f48308b27023a225460351e7a38a288a8ddca17140628148dd8a0aa3cb47940a1813d071147962bc91e388ca1c628ecca23177647628f0c0a101ed477e52691dd8c7a27c28edc0cd1d09476650d8ad51905475e52c8c8513f947565178a1d143646ec51051d394c6362c540482b94561c6c515871d1055474616089c8a39f2cbc0058138905720ac85251cd8a7a14e462590daa3972aac3588ab2a3932a3c3588a94a38f1e241c051bf852e0e1a40ac8150c2546be1d48a589e23002c788519d8ee22ec2550c68f154120ae5128a2b235e2e245178a2d145619744158a2296772cec8a1482b9456199c8d791bf236e197433486311056243c4ca8a1d13ce255450d8a1915aa0f2c27b83a90d4a0af44518d931c021574093482b9456199c8db86790cd20134293890f132a28744f3895514360f2c27b8d93233a214c43c882b09b6272c05a8d750322146c07f51438f0a199c334804d05ae064428d80ff0bf23a6c0b4914296770b2c3338669009a064428d80ff02022cec05f85670161470e0cd8038a37f470c8df51c5943a286c510913b2375470e515865d0cd2199c3188a2122762b5450d91c18752140445151bf9456197451151bd9a8646f454a8a5f236241f463651bd930e1a3c5318a81154e46ee2c38930a3730ea484a4eeb9dd6395a8dbc50d16da13a46258fb4a36b29ac35d8a62a367294435d8a58a363422454a51af945619748535003952e400c54e4d0f8016003c68751ad847e090c1c251ab960e43128d4d0ff150d3ed629c8fb50a81469e0da8244a34b0cc419990c49e6b12342244e959d2a15943b48539091a3cd43ae50cd811243328d1c33f0ec504660448013087e04642a051a19412355c4e4519b892212341cd8084a333022404386eca3271ddc6bf4fa59ace3e9429c4c01814630042a084610a7933ce3708cf2a30b1b848374e8382be05a407f438d871a184a661c33106663cba37fce7d14d1182e0318cc314561c7c37f8c110ea2182a37fc063198628ac38f86ff0c161c7c3658e828dff330c0318a2b2182018c38f86ff230a182c741ce831aa61a0c8628229216d461638f8f230c1542de19e8f53010142460ad8131216d3e4e23085409987018c5158cc31f26304483fc33b0051419e2998e429f271d9c3ae833b067a3e4a661c0631456330c60887512115330e0318f0700c628ac19d833d218a2abc5488f231985404e19983311f253e6636c875a9f2743048624f8f86723f9c7dd4f11801a003c4434ef59dea2932553caa715493bd65458be114bd382636c8de3867e1d6a6b8c3cd0f421a4c3e149938d1e2a9a467cc330105210622289928ce316cc3ac436f8b723e4a0d7c0c1006d05fe0bf84d882171ad437b8de31589018e0318a91035e2aa40858d2286d72104761410b821603e40d7919300c619c41b78a2b119e1114467843d06d50dbe0d78d7123250dae7888ad91f8e0c9c56c87411f8e37a41b58af521f6003481e803506dd2d4e1108ec8919f3af462a903b119d19be60e892086df06ec104828906de1bc48338b52881b045c042410ba326018c0d7866f021628ac07c8fd10ad210f482c8ef51d7a10341cd88ce821706bc0858795035e464c3a08d719c12)) (q (ReplayFast.packedGroup 6 0x13d45ef88dd10de21ec7908a0b12a60ce415989a9016a219c13584d90af63bfa561c3c71ca60f1c7ac8ac305ee155427a8bdf11ba238c437887b0f6626e444891ff0992347c6fd83a505421e848ea86a50f85283e3718e8c90cf2cbc2dc92348b9313d42aa85c910ce244c4cb81291702367c0aa9227112d264e6728e431e6e0292443c2b31e9a0ae2433c4f50b92364c4898959132e04a45c08bf904b22cda3cfc7470d5630ca2e4c58709ea15545ef88dd11ae2384437887b1646226444891f50b9a17242e743c78e360f1c44389930af612142478a0f0f3e44a45308a3314d22f7c46b8b23196a3c8c531479f8e360f1c4c98887090a123c507857b0dea3c8c3cf8a87153a290c49d8981137e3f243068aa509ea324c3a388eb10de21ec68f8d7109a91e7e5d48d3110ce43fc2aa8bdf1262235c3cf8b2323e9283e2bd8a9f14d62a2454a8ab30aaa24c48788a590a3a199c907841913fa0e740d486372135264e443871b1e46444438d83c7110e3974791908d141e1bd44c98a87153a290c49d8981137e3f248428aa509ea32d464988eb11e221bc43d87b31a3e445c4de84d50cce12b405a83c1079a107420c87a11fca14743e182b313c20bcc6804993975234c44c9886790ce28da4c9cd3113261c6c5ef88d71646441c18d8c16941f221c38d83c70dea3c8c507908c910f0f1c38d91e7110e170c4c18ce502ce05ac0b68cff05de390c29f831700ce04fc0529232910f1c6c1e386f523ce48d491b9239110e091c19a87510e1226d460b8a69150e2a74521893b130226fc7e4860d210a2a944fd84f50e8e18dc4778c6b11320f34348915a982f3f7c5d48d31182e0fbc8b2c635237934c651c907d20ee2a349178cb4982f43fc3cfc4f51b261e7c433c913132e459451e479f8b0e13d42aa8bdf11ba2384437887b1132347c4dc8b3d1bf634c43cf8866910f3cbc005888b138a2cbc007800d040223d415c88871072218c0948587182d48e691a851ea46f479c38d92350dea48dc6638751141f28545028a0d1412242c4c88a0b22ca283a91bc71b078e479c28fc8c10ea242320cbc1970276147a91ac087022a14f42a0846119fe240c2bc82ed028237e4919d231089200541165231888a08a4040522f97162f7a1e3d1e7080e1db43f890c1245e16e4005800f001a0f1a917c76d080e1d745c490b9067a343a74dc51b1d35469677c874aa0271bf434d84a29f331dd480990c1182246947cc50138eea404c3ae522d8426083c12e81e0a4571e1c387522990de1322913c87b1b15480619f9210a3cf21845155037859a40da651c2d5194546de58d919290c321845124eeb8cd246da430d20123ce168c2d085a50af628747d788610e363ebc50e922714360f2c27b89ff05960cac15982b1016a0734775863d13cd489e51692251ead218651785270e3628641238995121e2554516922714360f2c27b91931b2621e443d8b2711d60e9c3a58cb5063a1ea456288610f3a10c41cf8392a44f28b45d08f569c8b145c7225225922a199c28b84b7000e488e0248e88922b1e245f8819105ae146c90a8669009a3a6c08080ff017e2cbc058828d065624522f7c2d50bde001a910caad243f1a646ce4ba18f0a199c25b8ba0a40f0a2c903521d8f0e0b5414a8cf10b8605b4667521b8e3a297a688c6a11a2147c6005800f001a1c7444351e7944a48048f891e724331c6c90bcf5714593cf61988f3ca3cf1c6c2bd8a1d144244ec90b8a2f2432272c90a871d23cd486627a8d5710d627fc591887705962e0447d84d8a42f16dc2dc92131f5d485616b851d1b29484e19892118eda3e62907c51d008e19b468a85c302d6058465e489b8016003c006889aa3e348048f8920d8e3628b2904c2410e2947c67ab87370dea2874510913b24121c748f852098af616dc2dc876d1f5e1b643ad825f2412482e38e8a22a41324c450d86670e21481e3348710a40b0a3c0da8e46a407090c3075201843e28aa8ffc0af0aae13223e6c6c10f99351627a8d44a3b700448ed50b58b6a42d23ddc0910f75409619f9024a08705b482151fb8c6a245a5bec6db00c22df43ac85bd23f547f636d876f0eb216b43ad816d23f73d145f441a78c6e069a022c2bf008938a600e8e28825b2cf4096417f89ea05fa603cd31180d172604885c8824b34c409245ef8f1617ba6fcc1171bf12dfe31b8b7e988f14046234d93879e364a8a1d14317e13c661928f18a23f021c88f50bd801e42f23ddc01b0f7540963739024a087021c8214f8b8f163e2a7b2c7871ec9113678f844c8dd316ec3744c938aae324a630c4f518c1458e31b9162804b14140124e378a0638da7aecf1f1eb93d6e2a28f5a9f131e2c7c443b98f020ee28c9c4f717c1233e37188cea1c716bc8c94fa7a1c63bca4a0c4fb12813d8625b8f609657076459542258f020892715c08b1f4d056e0ad8e2a924b0e5c4924e4785a6391a8eac09101260d822e4c1770b9247522c4c58923f305dc2e746b58d6a092c30a51f795461c7c6b451f586361b143a6421f8e36087a7bac4eb1eea13c2864c51109d6432427451f38e3233bc25c421f8e3a087a8f7c7590eba430436c8bfc9f0714747c151d98a3646de16c8734a19b43343b151338f121cd41658a149d4f1e1425b91ef0e69087e10f8a2c984f1e1428b87351d4e309a7b1d1d90e69) (q (ReplayFast.packedGroup 6 0x2d402082cf18821c6c63a8bf50dfe1c7487a8a5111d623a43f188d91e35409e63a82cf166a13c47ba82b30392150419b8af5022e409a63ac2cf188231d46214bf59e4648d43994b399526295c5528635162a2ce45fa4f1ba16a3c6c71b89e098eb0b3c6208c7494a3294485ad16714852946528909b8aaa35cc82cd1eb17bd35ce4ed868f13ad294630689e11526295c55287491c6e18d418c87e51ae60ac237fc2cf14a21bfa7ebd0cb141912ee2808503139d065627484eb1896065220fc421083e118c25d4041808248627e5c9c51ff13d7e2a08f5f0a7901164758503008930062758f3318023f2a020c0411f9b1c6c7a7c71d20dd3d361678cb69adf437427845d382fa174a63ac5b10b6a138c4e28b34988716c42da910498830cd47a74b75a1be2fea2e9c5d316ea32d25cfc1170e9a033419a80a505d204fc059498389d213ac1cc8195987e1502065c335066e42f2020c1950e3a010439b8129019614447a68fd711aa260c7e68f4d09d63ccc7e580c5165e2d667d68de90557090c0de40cb832a1c74020873702522d6462080cb11aa1cb47e681291f5a0aac0de890323990aae11484a718aa1a0c158844304da1bc2065c1290e3a01045ac8c410e6e37742aa9195022e2d1c39683e9188642bc065857b18d231d417b82aa819704a408b8b47239a13c40658d6e96b31c74020873702523f5c5ac8b9e9fc313a462585389faf1c746208040832b010439b87930e3a04a40ca8511026632dc1678c411e9a2b9c7e58fcd8b6216d40068f4520a13f2e2758f33246a03427a6d195022e2d1c7a685b51e8a002a7a6c117168e13ac57d92351adf33fc6f48b2e98d330ec63a419580821c7439b8129032a012c6208c691ade1cb4394822900223eb462a86832386110c3788e5784c208426b7cb59025131a646a8b9f232a045c5a3872d0e52310c91689451f7e3b22621c0cd066a0cdc4e282b498831cdc8784b9f91aa465408b8b4707d213a427685b51e8a2cba0cac0410e6e1c74094851521e206545acc22918aa1a0c2218c4b0de209b482884e894a3031c5cf4195832a235237fc5151b36353c19a90b480831c7409480410e3637745498a43153a24ec55989bf13022aac50a863323961d344f080ad0a061bfc52b8983825243c44c182291f5a315434181bd088635bc37849838a22235486490b5066a46523a6cd9b018e0b446a785b10f823a12020c71d0252010438d8ddd0f262a4c5218a9d12762acc4df89811556278431991cb015a140c37f8a57196e0b3c5e446ff8752128434d869d22a61d322e4caf505690f1e01b8039056901060f180d705b21c6c3c98a9314862a7449d8ab3137e26045558cb70c66472c52b8ddd07521404250869b0d3a1d3443788550802010462184c6832b030408b84ed168e0fa2094d1e7078e04a42e4832921361c6c5348f4d1fc104ee1c38381027606522e4c1290e3629a438e8a5f1f9a04a42e48c6914091726094871d14be1c6c8bb4129878e17243c391e70252484c860911082531c7438d8129200604a41e385c90e361c7437f90f5142a261c2aa9059242a3f5c88b46ffa3ce0f1c2e4812913061c6c38e86ff14fa2a1c8b28a4a93070c8c16582b305624854013870905de390c4c18c448dff479c1e3832305960acc05a82b1037e1724094871d14a21bfc5ac898709ea362c8838879164e347a5acc4f5151a310454a46ff878e17248f3832305960acc05a82b1037e04a438d86f50e3a0d345498ab3137a183443c887d164e22b430a91fb0c6e295c7e589fb242a1bfc90e802716b1294627a86310cce395c1e58a5114b231062c38c40825317246348a0923ce0f1c2e4871d0e3631a45068a151416285c2aa84f50f0e1bd482c92150cce445c35587110526418403383031f8e0c648808b81003a02b44c48128a22f2fe4475886f234141662aa91ba98d30f1c8f3832305960ac4159918100ce01a482c9061185a415c334921d1d39172638e845b078e479c63487710b92219c888cd01165131a638e83c70e3631a48f38e4f0e36377419182cb170e460405a844f215e441e2aa84f50b0e362c43c887b164e236444b88eb167a1ce489585cf17f22e047858259063d31a638e8ddd078e479c54e8a931556413c559832305962e1c15880b5037e26f46348b8ea20315542c3874b21ff2ba42644c41988232d287ad1a914f943c62228c3d2076449487a8e5ca16f098c105509b880e1db48608d0111e93d364338f0d160223d276fc6391dbd2ca64e28b2f1652331a729ce43045937ee78d8ab29a970bdc6a54de7879a184a6b8c7b717d6010c0d281f29a63043c1774d018b7230e619e875c878f1c741e3474d912e232437e82750e9a16342c58ac5220209e23a6c8eb1192225c2e9874d06ae1bf21e3c71b078d011643787e3104e011260bc33d1601219e43381171da12c0608a9169010e16e485b88cf888a0a0a433c6e3044e233c22286888b9316dc78684430dc22c021e3c3c70b9229a45438a9d148624ec4c089bf0fe23f248e58aab09ea2acc8428633192631ac1e68866981f13d43198c6b079e225c4758c6123ea24346f348678e8e23ac437869d1a3e2b6a2e4c3c710ce377485785550b922a2c51c907d23922b0e61c8bde8b93303c34c85c922ed219e1e3886719e625ba433d1e71586297c51c8a7d20ee) (ReplayFast.packedGroup 6 0xac43189312326304c2ae887910f6236447591a498eb223c6d48f11004a226a621c249047209041734c3f9ace3ea2106c0870116099c6e682ef05ce08340878730985b097c38b4bfd9da6481a5fac29119dd2eee2fb90ef0a792ece57d822304323ea40414b9f8ce6081c1c34b8b85ae064474d4b59859e2cd457a82b2968f158c6b38fd521f62c066b38b53196624ba446cafb1de6223255ecdd513b9276e57d9135049e24bc0068de904863eb24c1c4451de606e46b3492f91aa11147798563077e1a044a7919b07d5233e16880268f833c2c1ae4671a1f641ba300c129022a3d4c8b480808253021c04488ce8083045419b8e431ace42ca002c129000a16cc10f8e670e36010409d876d23de440c3ae444d86521d72020c5b30e36113430087250ce21d7419d8339161a01045fe46f190ce41ba300c08915fe0cf458091988277022491a4041891a437a002c1290082001410f85b10b6a486409d89fe89df0a34388413b8f0e0b2c2e4813b09532714807413b851a0cac09d44139dae1d1a0e3c92f12ea26cc5714045924e25b44d58ae2800b001438e80450e36411a0dec03b006e13c2002c71b008a010409480050a22071c90a84130b6216d471a81bd0c022b9a209c4eb1e66260c61f84130e12004419380d0838f04a4002871b038e010425485b10b6a1c7485e8325044e2ecc8c044a98a2213a427583d907aa104c114905f0e3a2d6485e441389de027c8ca83251bf1001638d81c7008a0104094871d095200142d885b51c6a06f430088da837b16d42d89195064a002a002c129239a240c3e08413002a08a479181bd07d2068486d81df000a12ca209c129082610f486f8d53007512a638d871d008204a455e871b0de1104e09484a92399071e09480410e360b54022871d13b616c42da8b47173e14443368d950aea42f4192828917162eec11181c708252eee65881171c860bbc0dd90b69717011c7238211128a066c5c54b9f85aa41bc00382950cd21454025821104262bd44e28263038e2e2e7df82e6968f04a44ed85b50b621c74020871b05aa2d1c2888d95217a0c948c0843d22b92d1e09489db0b6a16c438e80410e360b5455e8007052a19a471a8515009608441098af5232a470a55ec5b50b6242f45c5832520a1276e38e812900821c6c16a8045157a47344ed8b46957b1c7409480410e360b5402285110cda3ccc6ca84eb1e7230fc3848327064a42f24edc12900821c6c16a8045239a2af4378c71d0082276c1148c5523221a0c22183250de12e2e85e8325044e465456e88d4968f41bc55ec787052a19a48f24aa78112021c08a8081050608b4230917893b704a472e8041207623543e0d195022e0c9c1928b470e6512a62bc810f0a823dd42228036808b0104191871b02520b2c5c380cf0562353c38e80450b6244fc6e6825d04c63a343e04045808a0104191871b0e3a0b2c0948d4f170e033c5c581970562276c3848cad037e41bc3c3838707060a341788fd5138a2a9c21a84a911ba22844558abd1516293c5de91b8957b2af427284950d5618545dd91de957b1cd4274863115792e2e28890c91e6636dc00649dba30210f462a8c2c8f830bbc65683870f0e41ba022c12900820b2c5c380cf064625ac1588c75188226844e29137087e0f7c2a08539021e1c6c2bc846508ce12544a785750f0e0a543348718808301044ff871b0252010410f85b50b6228b42e48a19008a28822e4c0c705a217246a7474d8516073410845d3953a437454940458dfe272a020c04102521c6c38e80450ba615ec2d885b50a3e3c6c50a8a091fae2e2c61845d3808a1c6c38e812917ea144402090f5208d011638d871d00822fd433381290a2201143a6804920061f042bd8c43066a2e7c7b683d50842125c84685d313b62a9c17b916693b7237446b886f16463cb465a8a811e42276a2e9ca9d150e290c55289e10a06174a7b6cf2b15ce139c89647c18e3a1c6c28890c91e6648d43e09161128a3db40de50038ea2310c87a4ed797162a9a618c555186112ce25982ec9c6b111486186cf1dad2fd602081290e361c745fa90b5208d2fd638d871d008a0104094874d032e2fd48b3871d0e36065c84d917e97eb1c6c0948bf50b6216d43a88c4321860034005872d078d300638c870f04c20922528ca5114011bfe2aa9058832f278454989fb004a295a060c1a92381011602281290dfe409c50b40458e3a04a402086ff07de078c801871b204e30042bd85b10b6a030450490f1153a24ec7e489e1148626fc02290ca8183144416c8047239e0a2c0cb8e35197a040413180c120c602c2600c71b0a22300479984e909d60b6491a83d501822cbc573828b038e38d2878ca5122cd400e09480410dfe144438d902721e2282487a85b10b6a28545289002a1eb1d4479984eb246a2cba878c71b0a220b6402390f10ea23ccc91a91cea1e3011c2d885b50ea2473a813c511059e31d48138c411e6642fe0678b2e99632b9c0688cb094a3155452846ff80821c6c37f871d211a04a45fa87511e4616d44604aa78e7242fc55350dfa1b6150286ec63516291bfe37f871d00821c6c86e90469863460c3478c30a1bb1c6c09490b597ea3c6e2d885b51e35400e3a888e69e371d446634bf58ea22fd2528d05913911bfe38e804102520b3c620871b18ea2fd48018129204e)))) (q (q (ReplayFast.packedGroup 6 0xac38e871b000a168c3b78759043e337c8c2833d067642e400790a88057001401588610b3e087a015c71d0e360014015859f0a1a3414275820300821e240658f331eca2fcc597832503a5032e2cf84eb04063f8462585631ace3f5456582e706460c940ca87330322120c2fc4041800a00ac2cf850d09d61c7406580410cce3a9a020c02b000a167c38e871b008241bc87d8e168083167c0204203822a05a438440cb805600142cf8d0507821434275871d0e363f8462585431ace150456581150196065410189831a4e285414282db85ee2802101c541022a41bc63384a681970014015859f1a0a312c2a081150a1a3f846b38acb0ace150c1e084eb0e3a1c6c6cd819301961e1469385f9092e12bc399820d066a2ef417382f104060a165de873911ba228445582852372293c6db8612850b2a2c8d886128407295c54e8ab30c1a27ec4f0803f0a0a2052065c0050056167c6828c4b0a82045438e871b01962c34340906e81971c6c2cf871d0083129c837402b8e3a1c6c002802b0082032c2d085a50406489482742038e3a1c6c82785ef122a285463a875105b5032e01580050f121c7438d80cb0a2e3d945f981d3064e0c9485e84ab0be219c46b341d39faa1c247a9820305ce045408785750509032e01580410e3a1c6c00280cb009a28540e98ed705b63c8c1018751064e331a16dcbbd142e1aec4154203849e46020e9c71d00561c6c002906f168e074c193888c819700ac38e871b000a17bc065832720de074e5a389da81970014015871b0e3a17bc16a8709021e032c7ea806b051e471a065c24f20dd0106002878906460b2c5c382b1019601042d085a5227d01061658323000a1e245808041032214645f98fd50705032e131825d05de0e1c0c8802680830b2c19180050f121c743848b0101422fc40c8851b16762e7c080402b800a032c3c280410b42169441c802b0a2e199c25b87351d1230b410182db01e639148338d66805720e400280410b4a16842bd80cb0e3a1c6c0e9802b177a285428f87511aa5074e41c8005008216942d080cb0f0a260c0258cc717fa19a438d81d29073001402085a101961e1441c85170cce12dc39a8fe51d1120e600280410b421694106857b01961c7438d802b177a1d4419a8e9b130e1c6c38e8bbd1d362ef441c8ff5196223ac3a3886305a21aee35d8ef690c70acc15880b5037e2d6241cca5f149a2a2c8d8873c841b235449740418e3a1c6c4678041208d074e145820d0e210106002871d0196074c4678785166a2ef402084af10720c646138d2d0a8633e44314d2d895e1e1429c8f7f091a1c3a67ccbbd19f234c46db8cb111ba2f7c69691829b6f46cc5274d31813a1a3c17b8a3c99f342748d8809c984f1c7438d8197184e146c7734839800a032c38e81d300822cd40458c431a620acc38d88cf177a12bc3c288390a86309c67c87089a631e143958cee99f302d401382d1056206fc67c4c279f92295c534916f16730ea41f5c4f71145074e3338c2680831c6c38e88cf000a010484783351ea61c24065878507d62ce458090ef004e1cb42fc85f5057212d429a81d3077e0e6c01c4b39966a1c745de871b119e0014020908f066a0b446db8e85056202d40df8b39153e29ac8698f2514b12ce638e871b167233e67b48b59977a2d648dc889d162e3c5c30b8615079646d25acca5f151613dc7924b399f922a748b78b38966b001402080cb0f0a1c7433488d51306309c49784af16b2045c87780270bee2cd42b18d6703920efc148919b0e2d2d6629e85411ace0a445db4b018e12009c159492f965e2d62467c0cb0e360014791824f119e1d4449749838f0a19a48ec492f9e46331c08a86011f4a14f418c82210a8628541768683142e0bc4355809c919f1c7400287510082003c59789c507da0ef45ac82b51ec20b4463a40cb8e3a1c6c00280cb119e41ba46ac2cf1881233e38e85a50e36168485e8b01044e3a7c17785330a6e3af2065c71b0e3a41bc38e871b000a032c74f84a7849e1c247a9810f1f8e260c3988fad11a9093e0348563049d032e002871b0e3a129c065913521f6359a253c005008224bc38480a119f2129c15c88cf056133e628b866d059e26d439a82b3226a17b47c18026925f1c6c38e8005125e16842d290bd209e41bc580c3351d1a089c6e6834f05720ac4168897a925f1c6c38e906f000a1c6c38e8b011e363a7c7a98e67125e276c6598c3319f237346984f1b9d3e3d4c733892f13b608a46198d6719f237348904b01800a1c6c38e804113b6159c6b3822119f2032c5808f530e62260c8724cf999f2359a693d0570d090f4e3c4851719462fc49114285928a01ac693828511aa0f4c85e4ed3957a2782101c66704061c62616ced3185a0d2a75ecebd1082457a74fcf4521f60d2c6b385a5049d105e0058e9e87a712ac1e98b09082d399e2d286009a6342ec49e8d310e612ef65de8e67149920ae5018a0b105646e444e8b17122e281235dd0890d7620aa77bcef715193b5e8a185a5171517be3c286690bde47640254e9b94d22a745598a570c1a1cf2733d1dd1515391e3c287109aa7280c7eb8cb111d5218e86988629963228445591b9212d2eee12e871090c7475c54a48399776146c2f8402b8af616842d2909900163cbc6d488e7001a3c4447a889b1116230435286371072) (q (ReplayFast.packedGroup 6 0x1406a86510e360db430e801517a600342d2811502da33948b48cff11aa2ffa30ec00501a20354328836d0e3618743648d631f2e418408788150d7631cc01c483989aa281240ac20b06d23f0230ec00501a2035430e8087022a05b4206461d8ca20db4105861d0072002c3dfc24f069d1876328836d0026003c38486d50506391a1b6c48f0926189206ac71b01a903e626a8a6481ab034407c871d01aa04540b6916920dd035600280d501f21c74884800c81f3001406a80d106da192c3df8829217a045435d8081088a1a0407c861d129d1efe1b681f700090db638e836c8e13170c81481d286db0db406a80d1000a41bc38485c303a6082c8ca90288e1341bc1b6800501a204540b686bb007211146e08cff05d11aee0b5816d1325129e2e18fff03a5103672982ee86db001406a80d10b4a074c10582991e9e0da636f82270d120d3c222803a8533169484c800b00710a0e130825d0c4d093e13182670c4d035638d800501a2124c2478d3901aa04a640a906e81ab0014068848f0926189446685b10b42022c04480f90e6625fc81e890319fe08b476440d181a2001406a81290ca21e143698e70843f2a3c4ee89f7004a294a0decbf10f12145c2108ca3009104a638d80050f7e03560688005025219440de80d5002a2f4c00681151ebd035600280d1025206f43c2865101aa00e435d8c3f0ac6087c7ea82930532003c1938bb91955087e0688005025219440de80d5007230fc10f829905062f741cc8f61049d0a6632880870432082c173424f843e0014094865101a206f406a86bb0a861c6c31281d30c561aac36a81150e3a0ba418c833703b6260c50a8a17013a1d2417b909d11d621bc8f4421f800a04a432880d1037a035435d8543007230fc38d878505e2090438886ab0daa003c08a870906320cdc50a809d142d06f63648ea2827700540088087064e1bbc10f41299f9a034400281290276195c38d81bd0e461ca47dc815f0ce106f63008670827704a4114871b000a1c7441c831904160cdc08a853d05da150c17883690d0504a6002813b0cae192c068871b049e0a6409481bd1052002a0dec1bd0dbe42f20decc7312b504a670b80650e36021c0948e67010237e40af80b30e46146c2fc413b8e3600140de800501a21c6c70b813b044204a473380811f3a0c645a9854305e21a0c38e83698d562f2404e90ae827704ec0dec20b107104ee19b8e6681ab045c2538afa81a3001409d865101a21034008801517a606f404486d31736032c5d586250396075c0cf8ff1009a0d2c06a87870e2e0db41b483630e6a0bb48f0852091ab019c67e48cf950e13d4534440d800a04ec32881bd0da60654312854107c210320dec13b0e3603440028651037922fe4818579045a050c7644815888622fa09dc71b027620547a748bf8dba2c4240ac8cd0009129e7c98c4e8277034409d84a7064e0c9400644a78e360014253864b20de04ec38d8005246a19c2253c0d10e3600140dec20b064e48d209dc0d1000a04ec1938325041606f486c413b8e36001409d864b20de06f600286570c961c6c06884a7022a045c1728add0379129e00286570c961c6c06885410a7a118422285791e8a05046fc8081037b06f4253413b8e360344002813b0417074c57a8b0d0c4d034600280d10ca220545cd820a902b034438d8f53000a194440a808901161b4c0658bab0c4a0f842418085039648ac3288c431921205600286510417082c40a87870e363d4c0028651107200e435d8903154e003c446c28d10c71b54388420b800a1944105881597a63bc4006420b8e363d4c0028651107200e435d820b07320a0c2a086d5021e189c2bc825d08ca1c4a01cc039007618aa35dc5390a7a04540e983990075082e38d8903000a194431586250daa3734116811519fe0baa068c0050d761c6c7a9820b102a02241f284e909e2145406882cb05621c7439481d71cba466c31248158e36082c38e906f111a0012105c0050e36082c3dfc71d10c51cce1f08acc84171ccc7e641cf85aa073c144820a8e67001438d8f530c021ccc41c88290cae2052399c71b0c9620e235dc0050e3a1aec399871b1ea6397445f808907ca233427484f10f7e14540688729180522fe00286bb0e363d4c38e8e5d0e6622343df923519fe3d2486c47bf920645ac814839b08c215e43df892c911b3d4c300882910c3003c00681bc8e672bec29c853d0e660f94430848d21b630140de473395f614f438d810f022a223486c8bb305ce1cc48b9902909d21ca4399488d8a7a043c08a853915f63bcc21e81bd1f8e1cc48b946bb8d761c74002871b10c723348374861811602245848538905729644fe89e3004a2a5235dc0050e363d4c91a882b0cae1aec67f883905ce43643998223117d20ae38d871d10551aee38d86ba90733d4c3008829001e003401d851e905741bc7a9871d000a18044148815801e129a399c62b0c4a09ac37746bb8e3a41bc7a9871d000a180477984a70cae147c01d867198661b7c006451fa042449a253c3e7224e1b7c73142858c4e07540cf917b1f81087e3179127033e45ea101ca5f152a41f426a41d38c563734312402b8cb20f9c587802a832b123424486248197189c248862a80570f9c01c862a800b0014015876f0b46337c10f833b067a1c743f8804121822e2485c8d0e8083) (ReplayFast.packedGroup 6 0x2a443418d228a67004c31783990ea503462dc85b701a20034299800b0076154c00285891e22271463d88b3050a39ba2c4c64b03a5154e0688c1085331b2c38740d18b6603443718299000a154c6a1865715cd154e0688299000a162403087650ee248443718867048e16cc2bd85530f5920560178bc48aa7255450c8a1d102a0f0426a887910f62c9c44b8552902b34e47aa47ad81a20a64002858900c21d944338a2c882f196420b4589800a1b8c2dc85b70b6609a4132820b18f61a2432b8f668aa72cf45108a29145a44ec6058b46853303444338a2a81a3034414c80050ee235b214cc0d10b660a648f3855311b6431a2a9c76b06620c1417382670eb50a660688d79102a431a068cb530db2034400292110eda194464040d18b6603448f3829907de16cc0688b53156a1bd4123857b20fe2a145208aaf0aaa2a6c53389bb12fa24dc5ef88dd11c221ec44c84d5079a0f3c6d087990b1205dc43285531d1d0a662d980d123ce03445a985b30af641fc5428a6715362954557918918e103465a985b717e619245e987ad0532034451547ad8b6e16e45a98bf30c921b6410580290f5a28aa207c40f0e250346009833b022e00a406884b297e72d4c515833b00521c825e4cd1314712d4e7e68b529767116c5a94b9f944213d450e4b5984f627ea5a9caa3155235a43468d46968f17342c48d108c5b196c3164b3b810e022c1059052966b0a4412244ad895a1c3a588c1d11f852b2e5658540961f0cf43b14b019af62632575c28b22312b9e127868292972a3c53e89d713e241c44a58a3895bb2a4c6d589fa959b0cfc81c4acb89120e647af4ac985a633ea22bc45708a61732553c3d70735293e024841c93b7305c86248db8c16236a4c9c1bf0c2d25fe12d871292b72a8c5578f9921a10fde1e083f71add253e1478cea925f125c575492d852647ca48ac6d919b5236e36c877509dd22fe19f903687771b6c1dd844507ce326c63d43bb877630ac1328060911b18fc54848338dce3e7c3ac83310f2d20563ba8d6c8f7f0a4438947ad849e0a0c17388d50e6712e4389472b87ae1062384cfb508923d7c0338c2e8de31b4483746ef82f60d7235dc6e5219919c63688b0a8c3b0cfc7ec45379b960202299c5b70b72003a270cfcb1b9a395a25eca3f1ea2290a253c76d20dd11962db8b7a850b194414244178dbe20ca209c1d1059e102678e8c9887771b7c34441198a8214e409b8118825300ac09485b9069f0cf477841298056001409486510eda101c86082858da23f02094c02b000a04a42d985b7050a192c32b840907760d3c0054409802a00341f386e71a110eee0158129000a0a1432585b708120d3e19d88671fb21d948374285805604a42db8005050a0d3c005833b0f7d0a1600690b90dce0a121a7c71d005604a42db800507761d941a783bf86763f621ddc02b025216dc00286f1069f003c01c42998dce020c1eb862482530a64015800506d20eec1a7864b077e04a400643bf800a192c14c83bb000a00ac1b483bf0813003c5f48f11002e1b6c8b643bf8056001437280850e6621b472e43bb800a00ac1b48011022e2bec00585410dca110c21a886d117d0da619d8f9e869f1c741a7800d000a00ac094c6e510da04a21a7c02b000a00e41a7820b1f3e003a1a7c6e507c2189214cc02b000a47f43b785a319be2dec38d833b21723cbc007841681f3092438940d583b218a2068c8d519fe2b22015c0d101f21694002802b0ca203542da921d02da04540438f7d05321b248b48eb88533001406a802b01f203442d2811502da19447be836d0e3615ec0ea828519ca1aac38e82f1142e104c50a41d5810e103207cc00501a200ac328836d01f204ee5e9800c81f30354002802b0ca21e1c068836d03a603e42e184e10e6a0b2c1f1820b094e1efc46d40f986da2234006829880570344015816d022a001406a8161010e03e432c8e430e461cac8df40f98e3a034401585b502761c6c2d280890af607541a783c107ce0e646e085430d021aac07c434f81a200ac2d285b503aa350c0b68115027645a4002871b02d615ec31286ab06d202041a780a519ca19fc05382f11b82150c1df820314d62a2455683bb14b10efe5558a6914ae2a1c1ddc4c91046307a1b4c445073607dc6e041d581a200ac2da80d502da045409d9169000a1c6c2d2816b0af6075404080a519ca4604053813f05e210f40598dc10d02483c2a184bf08ca1aac7db83c106d2080c535908710e50da653488cf10e5080e61d874681f3350c85880f915562a4c5348a57150e31743d68c1e81f31d1c475887b01f21a6410141f788ce0efa0eac13b088a0344015800501aa05b46e083d70736119c8c0413b81a200ac0b681150b6a021c06a8005081a021c04486ef002a04ec7348284839f08e4116402b800a034406a802b0e36073c0ea864b1052233485e41d586da082c0e985c307c613848ca867115cd073e002859f0b42073c32c864b0cae20a402689c5165e31d42168b8a839f168410581d30ce216841b4829880571c6c00281f7000a03441b6820b21b2093c1a7828303a603540e7801522e6075417782e70e3a14cc29b8fd505560b54108840900560eec2cf84bd08d1073e00280d106da082c86c824f069e074c01d870907ae0b9c00280d517e20c0438e81bb039e25bc0cb40d581a2))) (q (ReplayFast.packedGroup 6 0xd46b788f509f2223c8e790c51ade23d427c888f05a2331a6bcc6671c9135be279800f001a41e25b2c50b16c935b60a1857688c7118c23385f69ad3251447c82089acf15545594d539902131a679c71119e61c3a431c28310c5351e273816b03a534e62888d3187ba195c274836d03a605ac2764d2d9c521d1a693c2f11dc9348e34c8a789a2722b48a540cb972e363c062900880732ae41f181d10c9e032c3d68fa300720d1c7d090be9a233a240448d15032717c42fc813d0325343e24884209a131e2428b8ca29a03268c03f89c299fb23641528ee499f7161c2be8a1700fe281a67cc6b10c720eba679c4b900d20922675cab30b0229e266fcfab0d0119ee33d852a99b7122c5ab4cb1872a39ea657c3bb1822131a068c6c9105203443134cab8b0e2dc45c04c9b85061c42648c54d14e531ce1f38ff118e529ce5378a790d1e29ca640ca5707522a4a63ac4b5180131ce369870e9847274452e8c2314652f1e1418bc696bb16ac5ae4c719dc6319e4d680e698bb2acc8e58746985f390c79b82e8985b30b45584af18d362bc2616c86f07de11946178c2d1512131c2aa8902985b30b461d4c4f955a30fe34c8902985f30bc61dc71b216130be2808a89185b0fbc2328a95114230b44c189fd03522f0458a4c2d90de278c615c0ad0a0a132a613c6631bc9307e1e283c9158d305e58e8a790a8a2a1a608c4bb149614144ea4bff9aaa0ad415985ab0b4e2bd25fec82517e70aa43cc82f517d50dc61b88a1097d30f0478043718a8a15f427a82d906e21c6c1598aab016a2fa21b8c4f50a8a0b442be85c70e362aac2098a9912622fa452980b50266147465e815f06e23cfa5f4c4d910f22c9c46c8ee317a70a9439c44138cb2104a5b6c19508912d5e0b585be968f2f1426c4b3b8422083c14781ba96532e1455c832d16192c861eb83b108392b7e53c8a6f0b871a6453a45bf8b7e01fc2e14acb95522a6c56f8aa280c701fc03149db89922c742a28a788513022c043828904222bd41bf4977890e124c2fc47bb8492096c12f82e6880321c45938857112a10043dd85d490c313ac062886092cf00ac517495b859e285a481c71b1565219e48284ca8d770bdc13d8ed906b5168e1a6914888cb46bc54a407f80fe11942d1800523fa1c6c3388f4e88cb1194679886700fe168c2328c6f0d761d643ae86e3218a0cf48f3486780fe1da4515846510ce276a397c9670e211aee03f85a316ae1aec430816902ca2db459085410a16312a253c6e323451196253846515524304397446595461cbc25386f5213e119403f85a31d2922060a4811f1b791cbe397807f0b464314253888115962d5a440c72f218a129c68091e70e5e43142538881155e2a8c03f85a30eb21b4486848b38d2a1a5c3e1488d86721d72440c07f0b461d742b28f9c8e5f01fc2d184a714260cfc3ae46bba1ce2d5a305c6e70eb1129e03f87730ed2431a1b7c39d1d690d3e0d682a881a31bc40ed407f869e034400284a70db61d643b890530c1604a403f888d1cb222041b7853d09d622cc397862686df0d3c094807f01a2001425390530db61d643b8860b111a0d0c35d86570c4e0dbc459c90318ca1a0a446c8cd12ed1aee1a780d1000a129c36d812920a63e9c03f86bb07ce31ec3128eb70de3067c34144a7869e1c7425346bb8252001423287710d75129e1a7860b000a034425386f10eb11bb61cc83e6894f182c253834e8c171c6c1a7ca2b111a01fc0688a131dfe182c557895b15460d3c36b90d08c170ce43ae8eff1166182c77f90c50dda2c4e8038af2961f1924312460b891a182a573c0c51d25154e51b8553147d2b2e0b4816515962c82430c00b10c122364468a2a95a71cdc7e44acf833e076a4bbd0530db60d045f4488d911a01fc06888b312ee276a459c8b3218a0cf474e8b0e92ef1b842218ad30a82240c087906092b70ce47868601165122ce3708443221a0884342488d916622344ad48b3911a034445991e714263bfc19c875d0f2e1b5c1a7c07f01a20d3c86248b39456034445986d11dfe284a459c88d0f2e03445bd807f1a024312376ceff067239cc376423b847608b2446c8b300fe03448f3888d15521d9c68091aa91b70bcc1ad4585879e1612459c0d1166247da446caa30e3e37da419cab903a21eb48188b128f5b07448264753806600bc26d89608b0b161426a473b8f761002305c73b0a7116e6554897713f11626554888d14a914ce52a83a915210eee5678a7c80ff034403f80051f3e3d1403f80d10776001404386e702523e7c13485330eb2022c384872509d50eee068808700fe001437381291f3e09a4299808b07762cec7348c7a8777022c03f80050dce03447cf8269010e04a42998fdb10da2c2c837407f81a201fc1dd83311f321d8c37190c6877701fc06883bb067628aa1ddc75d0ec61b643cb407f80fe299c2c480d1077647da2dbc3c118b916263718f45195d154e5188c5d14710eee598858880ff0344268855300fe479c433833b218e1b643b14369836a01aa03fc55309a2021c04580d11f3e20cc1b486e704d214cc7ed908b1f3e09a40458b3b00fe0eea2a9c0d10aa616dc2c4c6d90c1616222dbc55309a2479c43391f68b131d9c64085888b673bf482445898db21d9c3af45538116134437380d11f3e09a404383690a663f6c1328b311552) (q (ReplayFast.packedGroup 6 0x5d6281897912661604726886b164e21bc591889511ba173c772817505fa36f247cc5c70e36454455589dd155a1c74169800514ea3934435886f16461fdc46e8f551a4e3ab22d9c5c718320dc61b88a648537084c10788f904ba0a6c03486871f5616ca613cc2715593e4e30880049b1336245444d3b8f0e329a67dcd3b167506ee0dd806923e52ede5048cfb140921fe28a80c510fd0b4e7c98b7882cb001432c8bf105b201fc0158787052a479490e85390a7a31f45db9091111605941694521800e17bc290470980fe00ac396870909d53f6603f802b13fd3f2e38d807f0056429a4b3c07f12cd3f1e1f186248c171d745bd860b04d30cf444541df84d2077a03dc84300f53f0e58e8eaf9d5e2f7a7d6c86f1dc537ee4f18a451bf62e4c6ab4fa993de009453e4fa79396286c4f38025144512ee25d8d57098e30f44eb48d3852608f44694fa58112062c2d58fb89f1b16ec7c64fa393c2355c5434fa1946e355c4e64f9f8dc21b8c4454c6f82120bba615ca1f1c9a272a5c8c06118de05b45c885be938f271c1d48c2a92f70acc158897b002207727cec56d15b10ade07582b69917322c4454573911a0b4419c82b302d63f9a112c06900ca15cc1124f9993ca27240128a029d0f022404386f280533a1c0148e09198d2c2e4f38643143502960528080805300a47978e7293d3222c2df86d9161503264e689e9004a28c201bc0c9006d387670e8a6e977709ac5dd4f938a22195c1ee8dc91f07124c6a34f7f8ee21de27bac1910f160e227b6ce0917613d9e46c88430e7214b4178810305d50dee389837b0e1d27d64fa868f13e13d4e1bf90e11ea33fac1584f39851a416a5d8cbb121c63ce27a4cb1514353d0628c85fa97e72dcc5f948bd8fea22f279fc90114253ce62d6888a98ef3d0c7a38c771115311e2be8c469cef39dc2964f3782da16fa79ac23f04913cce20190649e5f16b47974ee18c8a3b82798c4930b7d3cbe2d7888a9e5b123c0b5888a881310241678ab08813074432a84089e4b0b348174d3b802a34ea78dc6351e693c5e36686cf11153c465b982a905ea397a5fec2bd035218dc44f88250c0e2dcc22c83a517f93c360af815d0571327e0448c9e95cb2b943414cf78dba33da77dc2f71df53c061638b869dbb0cd476e4efd84f619040f54ef78a8a29ea779c51d008e19b409c8cbd00263cfc04483ed083d217e1d283ab004222ac358892122821d1c47488430a5611cc3d0885f0d1610ba778c6330a96153c34e87c31cbe201c30382a3053e1ad40e14ee98d3229ba747c5811d1e3b9e6918a749db3348c5374ed7914221bc58a82a709993b2634d84009d7b294c6438a8e86970bb4173816506953ae635889289d6f28d45368e6b13a5384619e833b1115328627c8e1109b102fe3c283450e961d1c3cf83190d560acc74680bf0186222c650808098bb317454e4c2f814230ba1d3c5051dc6131c1d380ab1dd137e611482ec95f73c8c3a88f970d021a0c445906124622bec88681411bf13ad6199833111150d961b28ffc9d533fe404384e09d4f0f8c751c4e90b4e351e2768d4709d13a7e53389df09fe295274ec15d0be53a6e8058681105210dc4454e9586da074a749c9df0a0a2952747ca9514fa16045374e85864e0b9a73dc6dd0dbe222a606c32711151abe27884eb07ba1492042c16d1819020e3578aa8810302040428083111539be23290829cd31b24389845d0d01399e738888a9cc712d43874e5d8d921c4272ccfd5064e0e12564c1910a322b2272bc2d70a2a1cd21f9c515018e13b41f984ea930f194490a871d130e1b246b186810e1e0e647f84e538daa1b4c4454e498bee17d425b852297332e642784e478b2229e2714c3db168937de32a81da9bcb2abc1018ab09b9729bc32089ec9b832a4c32089fa8ab329d453289dd15062aac27e857d02fa15242ac8bde852f08e414b4dbd84b204926dbc7730b521d7a447c519008e223a5b8c59116e239fa588c33f06822c444454da98fee235a60cc0471aaa031c60c81611e7d2c363d6803903a22ae4586816905692d362de85bb111509663a382590e950b4e1698b4c9b1f222c2d68f409af7164439e41598b2205626b7c7890e69350646e8ee49a7b26244c689bb0266266a663c3411115327e045834a987b0ea44e74b339e6218524e2c98f1841026e023809a934b2c8c3fb8eac931f208c64348f588ae131a0abc03f02ad239e3d08433229a1f3a460c3230571207e40f8179131d0ee621e8569077230f244dcd77135e173a447c4b70cd61082445c00b2189220e3c187408a3f0a543358c9e806b0a543c58b6a802f1d2469e8ece801f39d42c88d40801b164462c400b801a003c0058035002e1c6c797869923e112a64378e4c806b00d466343c780d23002100c669166500ee3288d62806b003c006800b006a0b2c1e34035801a003c005888309520b3c6bd888f015a00ec01a820111ea147c002888b1af214442e084e8911736a46b7889b126a47c228fc00d001e002c01d89c50ca218aa100c00d001e002c4418d7b111e239c01d82010ca2147a100c8c1001a003c005888b000a26942c882010a9a3aa2100c0ad1ade0034007800b007600d443983cb113635e473582009af3145c6bc4883801e0034005876d1f1e220a6bdc00f001a002c16883c69adf13cc006800f0016) (ReplayFast.packedGroup 6 0x1604593886f0e960964351889511ba1ce42c6831e8233033c00281d903ae3ebc06685b116120462157c3190e9615ec2c08a1f000a0abc806872909d1170616888f90a2a031c6a7800509da3554247816d0b8134d6517871d1446243c4ca895509ea161c5c083191a6a272c16882b3016a362c43c887b164e26e43528c971cbd34d62c384f50dfe39f450c886b059621dc69a4e95819a13c2594cf0b0b9d16362c68eec88fb193c594847c99fb2c9c67e8ee29cc302d47324c19859a144c60c47698ed21b8c7a38f2f0eb938c62858ea29c0b1d943ad4c6798ce13226ebca8709422aaa6e9d14115b503ee00e80fa9b8b434c8eb4d8f91f23712655c4f519550ee603f83b88d770af435d4cb1802a32c26b3c2bf1df5161627a858483ab1b6c5d5411782220752086c6db0d01020608680808223044404040cd819a0202058c1170101004e00980b08237004c08d40118022046a069c01101a52bd61a08af49ab312ac1ec84189a4b15148fc4c5f8116021c2df84a698bb1ddc7a38bb08ab300ac2ac44ff99d63172006c4ff001930e686a8746978b00ac4ee4841939e27544208d58973b2d3461c800a935f1dc479e87590eba1b84199800a9343029c05a80fc8ab3156451f46e39e8e0d046c7433b8ede1b8c19e833b1b1d1b8e3b7875d0eb61b8c797496b8b222812420c9d50b02274a395cd67151117ce4b589a1010116ce1d8872a8b27064428c85f284af222c36e8baa82b7142c5ce40a386463a6448083051e320e041c1829704722e1c4d080a3010208b40ad91711081055626885c70afa16cc83d4041846e3492015c15514a6095c28d85150056010454c8a8314ca29d42a2857d1262375a12bc71b04ae00ac0208a75155615340aa8a5315321c74547863507523b5c45188dd05463b9212bc25702aa294c28084f7150629945f88f1f135d095e015804114ea2aac2a6815514a62a6406b89b712f218c462f8a6509ee095c59384c70752375a12bc4f7079621e445491930b1e136c48b86170b26095c5e24c5f9422317c78f8c5f098628fc015804114ea2aac2a681551d2a2a0a6e2c0c705a204e602691db0271317e555802b008229d40aa8a53153226bc5088c5f14ca0fcc5ffc0c705ae2ffa6cfc0c717fd317e556854d0796164427b8cd310e633f443c4aa18b2246dc73f49af947e2ab4015804114ea2aac2a6815517be237443d8a1105a226bc18c82b31a9e02d45328591210126be5558a3f155a00ac0208a750a9a2f7c50888d71646250c3a590eb14c916ce03f8a7486e3374c47541558056055450880bf06e2130e16b8771065e0ac43ae875b1a06124c6e643718e3a02fc16b871b1556149c55684c306e23d545c380b50b651df67b388e88b672a0c53284f51b163f9c43c4371817e1c741b882d70e362aac3c481911eaa0c8c7a982b1070e0c047f544c385ae1c6c0638b8721490dc638e8a8f017e04cc6848771150605d41b840bf8a3a00ac51f8e0509860b640998a110e3a2a3c02082f714ea16cc7728a8311ae1dbc5918aad1eaa02fc2bd85911aaa2992261c9f71c0a28fc0158a99136e25e4499871d151e18dc17b82bd03521a9402084c314e916b64d483390ede1d743ad85af0b5a3732261cee511ba061e4138e011cc20aa20aac04114e903ee296852b02420e3c56d402b9b8a299462f80fb00562aac3bd815480571df451f80fb154237145328611030e1c745478fe1104e0bdc55689b712f227dc51482bd035200ac1548a75098616444a18ee50d1e0c745ec88d68efb03ec62f8dc514ca1e240aac4f5150503ee6e28aa10efa41ec54180fb164e2254435886f155a299406b89791c0a21dc6c588dd1646325c2aa8b8104b22d445ef85cf02aa26ba3bec0fb10de317c3c4877b1556061e51f88dd15420bdc7728fda81f7317c6cf877d15563714550878920f62a0c16b8aad14ca45444dc84c9073a029c38e8a8f0752294c28e865701f621e47188fe681f7362c26a80b5078203ec3128419030e121c0e94d9f947e2a845568dc514ca035c4db89790e362aac7ed82f70b22250c772831d0636237446b887b16a22d1a62fcaa11b8a299450882d10e3a36645478a5309ee0ea438d8aab18be131c2a68fda98bf2844168871d151e24cc4db8dc514ca2a845568d9914a60ea438d8aab17262a0c20989f70352146c39a863110e22bdc58a4b9389ee161c2aa89b910d62c9c4378b23112a23743a58259093a1ce46cf831e965f1aac62f4aa19c0a1cdc55091fd1e9d2a865978b93147e1c745478a11065e01845504b939506284403f8a750a922e4c28e8e949d7b21bc7624b93965e0b4403f8a750a921c7439a865717be2e4c75e4b2f9b8a1d943b78aab1452284416889a906722cbc38e861f05661d8c5ab848b1e4d3f9e53a8aab15062c9c67e89da965f26a419c81d90566030c7f68b2f2066189274acbdf11ba21bc38e8ebc9b8b284447cc2d10a2a355455d8dc512d623e26e2c51515760f946aa816d0b910abe806832d0c563a541578ffa91f340a4273834688b705b41054175955a116c4ee88f90cb219b40028a5314ea151438d81751555116e22d85150b8e28a45088fbd1576355419b8dc49fc3104c508445b8e3a001443f845b119a105c44548f9955a171c4ee871b1556454447c8a5302ea3f6e53a8e31805628a26dec1a31c61)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d34207862c8b4716d42d8888a890b1c4467786f2850b19443b6861d0da219c45a0870f068212141424573810e25bc68682cb065a340c15982b1019e009c0eb840d017d13964b785730ca213943844573941625bc1658573003217bc5de45738e6e0014539854d027235cc54585c712de0b2c00c8f69219e168c84691b11af62f2c00384c313ea02b401f84c9017e21d45c387e91b7104e639b90471ce21cdc0028a730a9a15cc09c8a3905ee3bb209cc57323621cdc84682d1000a29cc7388a8b12de001c90a8bbd1ed204e46bd8fde9ddb1cdc84691b1040615ec6aa8e1c827339c44b780c702723b6e4c18eeb0eda1702738ca8b151a1a5434b89ab12da1cdc279851b0a2a14748bf90771fbe00147b48ca1079629cc76d887310f22c9c42180fb137115ce4b7876d0ae60462682c129023132862c38d2b00fe4232384c78b1ca639c427744e589ca25bc3c58bf11ae61c247b48f65003212dc38c80bf06e63392384c96f015a3f7c39b83ef0bde130c4fa803f017e1de4094908d1c3a328405a90470beb0b2c5c344e592de1e2c39b8eed1a0a0f941f184ef03163bec0b484e50bf217d425a908b0e6a1c242bb8d6d15fa02fa77dc73716ba422a199c3332001341639b896f1dda34148454ef59ca63f1c0664eed8f16169c2d584ef9ca613bc4454ed587c60f94067813b019936f616680c7167d360e34b868f00892f962688587224528f62cd8be4898728f46de906f208e422c3c384c30ca2340c729870f1ee61894241888a89873b546de8a3d20de27d48458787208e48547b4804d1b062ef40028a730a9a0fac5468a5f151613dc1e58159098642321f5c68f03520ea41f58a629db734ac77a4d839836360c26183f29dab28f46de906f152627ec8b79047211648543c3804d14ae190c6408b15114a2cb476a8c1b1b0623e43f883f29dab29a427b82a1099538c6195832d111528f651e89fb057a290a51ec9f5147a0af451c4a3d93ea1a3c15e8a3c9b7b36f46b982c113e936f64fd8d9b858227823afcf2f0ebd12b632984ac8ef31dd436887789adf35bc0b180109adf44f40b1811a96d30a445b448fd91fa1b0c76d4d359e3a0ac2697c1191455332e4a28682992b1dd4365875b0eb21a042458eb498571b245c8ce230e5e31925bcc655052a329c389878b1b5d2c2e2cb831d0e952b5617b8ee495a33ad45a6875c944f2de41ee8f8315a128761ee8e3094370cac8ac4a19896e1e2c5e38e531755279e0568fc293972df45c8490f859635ba290c48b1e6d04669068f57017f1c7405f8c95139502fe5118a1b1432279c38d8a2d017e19442908b0b0f0a1cd44ff8119059e287456a8d39121e2f7a50dc9e7017e19443c38f6293cf279c2888c2a93cf279c28a8c2a93cf1c6c5168521017e272c02589e70a1a287473e8875105a1c747d385ef1432359c6de89fe93cf272c50d8b0b143202fc32880ad0f0e1c6c5168ccb10e22bdc38e8a230d1e289c3648ca71b62279a665c521099e482a585ca210e3628b4290834d23d9243e46e890f132a255450d8b0b1c5d31360b480d29873066c0db49ad899626b40714b4f8b322d3a5d8c3dd199502fe38e80be972b14546c74adb8a8a311a26eccb511d621ec45584dd172a2d82512c549128315f46268940874318dc44f86a30742209435280a915b50abe2c388dd11d6336448c872d04b22b8a05fc2af017d287e2c085450c663ae4475886f10be131a157c9ff192a0abc512871b145a3e9c2f78f54855f0abc64a8005143e272c38d8a2d0a9a452446e8ad7815a3eb2157c9ff192a272c2828503143628841578a2585961c6c00c90a4855f32544e580ad0a06288427c8a1d0a0a286c4ff8005176228bc5128a1f1446243c4ca8955143234bc4f38ad50c6e2ff445488c711d2458c71382af145230e4358827b0b2e1bf434d8ad6855f286415f871b055e28b477d8ac1229134be7a6878524313256615851513fe0b444ff8d9f017d30ae08c8a1c9763046450e8f1f017d2e7e0c882c9070d2ce632f870e9613075c01b472d863a3252394c6b906361d222d1c76f05962ec41978de304d60ac208cc1190a434864157c9ff0e3628b42a68a1f000a104c2a180bf0f0a194415782d10a361cd2157c6510f0a1c740248fa71af2145c25b8e4507b617c45e381611f5d0466268871b145a1c7405f89ff0232272c73e886f11ba2f7c7aa8a19059600642908fa682331c6c516871d144602fc4ff82d10a36046450c8bdf11ba228490c878513061cd456a86310cce3d2208cca2321462fc43188a23242a260c50d8ad5167102fe4ff8a211a5e1cdc515871d144644ec05f88eb11d221bc46c85a31432046450e8e7d1372272c1d48a1b242a3d5208cc7372276288438e8a23055e17044e58c2b015a00142678d39143502fe6978737145644ec38e8a23144227fc08c807f055e28745cf80bf063f1dc48ce832f0eb63df479840bf9442287c2be8737227628645ef8e6d11ba23844e5886f10f622644dc8c8709aa17341ce8a1b0782125c34c80bf0cce147420c42af80fe0abc1978f13143216ec5ef88dd10de366c61542af8e3a288c76a82af05661cb439384eb0b7a3eea157c0cf1f5e480485141199a5e1cdc515913b0e3a288c51089ff121e26545178d35143a17044e585030dfe286416582af05660ac408c8a1f1856) (ReplayFast.packedGroup 6 0x15342828eae829f035400240bf8e6e411c27b8a1b0796035439b80bf059e07c431a81391ae60abc8bf8fcb14e602b42a68873023216440a742af943607c431a8a8d017e0b3c27b83cb09a21cdc2e383a11942137484641f194360f2c00591670e6e0abc0f8917f074218b484643a18232286c1e5800b22ce25bc39b807f0eda0ce45398cdd161107c634789b312ea1a9405f82cf12de19a427b8a1b07960fbc0059167171a103c39b89831ae6012c15f8f1b21e607c2157c0bf059e13dc50d83cb01aa1cdc54681391ae60e848bf800514e605640f8c119029f16b484640bf89ee286c1f7800b22ce03544b786f50e6e27d42618bbd017e00c40e0814f1ae607c454689ab055e0e848bf83af211a04642038f2f11190ebe1e58bfb16ea22bc456831d10b223b448c81568743002c8b38a1b01aa1cdc0be8a2514e601fc84691b1075d0abe50d80d512de1cdc3b68785211a46c41d7917e83e300fc005916714360f2c5c6840f12de1cdc34786a5035226cc71783a1101a214c45481f307fe245c13884970d561c543b68785211a0abc8bf414f81aa134409c80d507de2ef44fa8737000a32441f540bf81aa0fbc5de84f714360f2c30b88a9113e02fc0a78d73237204e20a7c0d507de2ef439b84c313ea286c1e586171162037c6ff8b01115e21643f388a911b2002c8b3840f12de1bd401f8d8503de053c0f8846f151a09cc6c181570ab62f7a05fca1b079603541f78bbd0c2e22bc3f9919280171cdc845896f09ca4234005917f017e1e1c2038f2f0899002e39b908b09ca423406a896f0f0e171c08c8f7f080e0ca422686d7001627a45ab8167110e411a272c737211603540028a730a9a2f9450d896f0e8613948bf89c113ea26c431886671ed214046428a8d027232d457484ba93631cdc84580d5000a29cc5f2896f0f0e2ddc355870f092e26c427985030e6a0b5c6b949b1936233f444a4b778a9a1d1c10188eb10de39341528d751dc613cc39a49c18e861e1c33482d5052a2ea4653871902e21aac24b8b7689cb1cdc845896f09ca30c468485ee89cb1cdc84584e50d1e03540028a730a9a25bc90a89c11ed130c64fa87372116139406a896f0f0e35cc02480251ed2199c25b8ba10a2e3d943878d150de52f964b78737211603542bd8be5211a001453985810a9a45fc2728f650d1e3da42f789c113ea00946b94be592de1cdc845857b0f0e113405f4ba9852a329c242826d070d2a5e2a88cd6943703545d449c1952e18d41d4921505ae260c0268ea5014e13344388af72129002e9098f8d1b0e002a468c605099919c647488d915a9035639b80d5208d12a625488968c531dcc64486219e5e1d622b9c18b0f161c1425a8e58866716bc19944ef864e234206ac737211603541658a1b01aa13bc4b786510f0e1c3c31284830ae6222a06ac73701aa422a207c6a30d2a2a3206ac96f017e18a44b7865109de03541f78621081e19c47b9888b002a270259fc54d10e52c2627d877893830cdc3288f731886103438881630f4519c632883e70c4918a64b7865109de18944b7865122ce18847ef87370c52423406a83ef07820f84639878522fe18b65f284fb0ef204640948a72881f13bc207462992de0a1468346218ce218a44b787370c422cac15c862d1da918863148671019e0ae431081d10566021c1f284ef01aa0fbc4b78d0705962d743938cf28ce319c4314900d0e6e0f944e0888b06820cdc27780d507de25bc58481d1167e33cc05f8790967f033c77d4b0989de189a4e0c4ef03b2189c338c96f0e6e18b6328908a8c5325bc27787371382422a30ec65503a218a2277c737211625bc72984ef1fbe033c47c8d7316ba45fc08c833705660b2c37f916689df13bc4b78d070e6e1b4484686ab01aa45fc5fc84fb11d21cdc6828cfd14e513be4b78d070e6e1b4484684d11ca61aac06a857322ce0bdc20983ef009a13bc061851b05a2062407f44ef93ea0fbc39b8d73004a3e9c0948a7304bf38742a6820281ab25bc7b480d50da638a206acf6909de18747ef825f12de194c39b80d507ae18940e986ab0da24234683862d22fe2fe408c88e9066e236415982cb186118b66bc8b09009103564b78f690ca618b43388e5301aa222a338c7370ce2422c05f896e8ce325bc3298c03066e045a316cf690ce218b2584c78505a23662338c4ef12de194c68382d10566082c19b81188c5b0f047b487371ae618b4845861d1fbe19c48bf47798a92333426a4671823213f44b78737025215547908a7310d621bc43b88dd19a62f7c846877922cd18b612f804912de1cdc25b862d21162e8428b8785111639440b0905d077918b64b7825f00921cdc84584b70a2e1e1459f44ef8c3a1cdc12f896f0ca618b41e083db07ae13bc8b386711ae60124013908b16122e8428b84b70f0a3cb459fcc511ca12c2605a8fdf0e6e45fc5ab84fd1ebe29cc2be8549199a135a338c0c302763c3a277c62d07ae0f6c39b896f0ca6422c7188787059613bc58482b08c5b187412f896f0ca618b406180490c4a1aac36887371ae602d47ef896f0ce235e484546718e6e42348bf84fd001e29cc682908a8c5b25bc7298b448c3b25bc32983dd180618740678ef48c3b1cdc1ee84ed0a22422a12fc96f0e6e097c167908a881f008c4b7425f83a23f143298c99167e05a44458e5304be)) (q (ReplayFast.packedGroup 6 0xcc63ad875906623cba199c3330e1132963658682994319846534c9d8cd2256c39a445b86da116a648d1d113c92e463648b910d05323633c83fe98e71a644db4c6988262642630c07f12c93146146878b032231fc1c34c3f80d201942bb4c3188260012616c2cd004d309e414888a983b02cc0098f0f056515fe791875111160c9c67286008937126c2bf85cc97cb23643d845838b0634920a9c7a70f861fbc3d0838f02a52f2606382b903b22f244454bd5a2b2451c1594bc98a1e0eba5abc01504bd086e36786830436418249fc93f0e8d2cf68b186c506363aea4fece1d0b223b9a4f9ce8f1bb925ae60b90fe927f25ac503490389620ed421141a7991a13d41ce85cd13e61352079c8ef113223ac43d886f191a13d459e8c61177e34a2070c71d13fa2a545e480f316ae240c54480051dee2a7c31b89c3127e26140c38a450d322ab407082cb142d03864c2893f13862a7c31b8a89000a3bdc0c38a4514f606a490a8d9513c613cc28882c1015a39344518a6b1a3621cc435887110ea21bc1d583a5192e0f3c58b88770f5e1fa407081a6830f06a415e82f717be2374352818697932d5c1f780f3151224fc3088bc9148a1c6c559872b17be28bc50b88dd11ae04a46fd887b0fee29ec47c8a6b210e346c5ea4bc996ae34e45ab8a95179248546274bc994d603cc54489e309fa1c6c5598f21145e21ac0948a1710ee29ec1658bc19cc22e1a5b3c71b15661cac17b84e514b21c746164b578e3a27f45e08a9501e61c6c3958a8901822962415c63d16ce36aa079cac1155a1e145ab8bc90e3a194439a80f310560b4450b4bc98e362acc0798a9f000a29ec2a68bc91b3a29644fe863d1b892f265ab80f30e3a20ac50b82d11b3d2d5e079851b0e3a20aa560cc3f1b3928660628b5c93e3062c72c40f381e61e14556871d152a1dec80d40f381e6199c38d8c27156503ce28b80f3121e285a25fc6570a2e053c25b92150e3a06f40248a1907ae108c25f8ca484bf1a0c343848d088d03ce07984b1092e145c0a7833b0e362f944f88a27242e04a45ab8ac10e36097c5558a3f14ea299417b88c58a9a2d6212fc71b0e3a23146e58dc117920bdc34c825e96b3164410148c5918a41c434c8b591485231637e88c516461d1c70e8fcf0b22348a560c6ab1f9a337c312413982721bf24f8c71b0e3a001476980ad216212f44f88aab127626044df89fb13ea2a747e48dc104f61bf45fe88c693e30bdc4f889f7151e29d40d48ee51582359a4f8c2f70d322a2c4f8907114de1ac431d8ee5193a1bf25f2c14f0e361c7428b873505a2413a5e3c2e7077b0cdc19a888a81e703cc28b8735077a3f9438d814f078f1c7482743bd8a2e108c2108395077903ce28b8735029e0cec1e38423083201247f280f3005617ec2fc85430ada158c2bd848f11aa2f1c50a921f18d20bdc38e84bc978f0cec28b8a270b8a339408c43c780ce145c39a814f076a119c22f905d0be238f407981891a2a222c38d911a829f199c3c284b7078e053c28b86670f0a1cd425b8bc71c8a17c407981891a2a2e865d0888a978f2f1c28b86670f0a1cd40a782d1096e1c6c19d871d097e32c41ca80051af235b407680f309da17e45f289770e1d2f1e0a785170cce1e1439a84b70e363d8472880f30bf617e424783c718622f1c44585a5183930c63338785096e145c39a814f1ca203cc2fd83c70e36001460ec57700ca30025f2c5c519ca27fa0a7c4b70f0a199c28b80491af2108c1ca814f077b1c741de4bd589aa213c2954ba98b82285a588cb11059e32621a0cb8d1ee62eac39383411ef61d8a436c86d08b638125cec71b16ad2e5e3b88b8d8eb63dc43ac4b77891e21b25afc62507ca13ac3b1816904152d5e38e90b0963715ec2e84b098e5a2c6c05b4a8d863a05cc5af46f78dee2422512c3c119a527d68e58a9c93d31cdc4e0c71d15bd26ce91488dc936314344bacd05163925be364868291cb0e9430348638cb62f52139c32f059206445cf838304823d4200bc2bd04e60c6c36080168fcf2c2c3e58eb31c3d1f0675c8c1d171d1dbe32d8b848c5b093c7bc87128c172e5c28983dd1b6a193406284e9092640822d6c86319e502fe79780be8ab729d47268bc486771c7419d43bf85e20b9c08c433b82320efc19d800b0fe1139646e873889bb1d646f18f2e874f15341d343ff8e3a002a1dfc76f0c160efc79742698cb22e1209cc8e51251035636b80bf84d21d72005c737211603540028a730a9a002c8b384dd211a286c1ff8d7302721a3c4d980bf1ed214744b78667208e0b448c1873511ba235c3c2887b164645fc2e091d307d626642c082591029137639b908b017e3da41ff8d730a3a25bc333876d0e6a0b4482343ff8e6e422c1ff84dd211a140c27c917f1e3e3f7a26ec737208e1d0c1ff84f3017e3da44b787372116199c06a850322fe1e1425b8ba10e6a1c3c7f286f3092235e2261cd0f0de511be33384b70a2e1c6439a840f9f0a34421ffc737211603540028a730a9a002c8b380ad1d5d0fae18e8cd4875f16ac6df40bf8e6e02fc84543a1863a1f02157cec10e7107c63b684071f1a2e7205fc737208e02fc0f8414f80ce12d42338e3c817f1cdc0a78a73017e3f7c005916709e6145428689e71ae507c605f8fdf07de25bc0f88edb1b1d07c639b814f14e6002c8b38d73015a) (q (ReplayFast.packedGroup 6 0x1fc38e8051011e295c5348a8714f23f246eb8d44811f350c815807f0db618941e0808f0d3234aa047c4d510f221f446c88570aa60bdc7728ee880a3332c02840718eda2e32037c6590db601b41348a150db609a403f8a0700de0cec32c86db172e09a420b8053176e28045048a050a9205f427e85cf112a210c2958425021901be19d86590db62e5c31283c1082e014c036807f139a27444ea89d313c215f4839877880db18945bb886c80a71b6c5a68b7d0e4a2d7a028c0470535013e022801b005a2b8a022c9bb1326011400289a2808b029c4c389bf03d2267c0488095008a269c11e854909521742022c0a7130e26fc036806f00a201c40278053132624ac0f4899f13760cec4e18591008a13cc28b899b0a9a0f2c0568872808b26ec19d89c3008a26ec047898d0c6219a404940459376261c4df806d00de0144038804f00a6023c4c68991059e1c7439a80450f0a31ca053c987137e26ec047898d131204e44d38983014d04e60f4899f1376264c4c48005134604e44e18591130e26fc2a6806d00de0144038804f00a624ac047898d0122025427a8f5b1282225c4cd886f10f619b428e804713722fa426a41399312261c4df89bb132600144d1854d011e263416c806d00de0144038804f00a624ac0f4899f0122025419d89a7047a13d47ad8941112e266c69e887b0ee21db40f64093936e07a44cf806d00de0144038804f00a6264c4958093012a04e20f6cdcf1de507a6047898d137607a4167899083d307b44d3857f132e264c4dd8005134607a44cd84011c1907a64dd8993000a268c0f689a70a8a20fc2bf89970122025438d89bf05ee2f7c0f488e1138622643b68b1b1eb907b641f89bb00da01bc0288071009e014c3bd8785137e26dc38e81ec907f15fc4cb89bb00da01bc0288071009e014c4c9808f131a32dc38e899b008a00144d18401134e143439a866912cd10061d4806d00de0144038804f00a6264c4958635011e02542a285010802321a2bfc9bb00da01bc0288071009e014c047898d130e26fc2bf850d107d15fe4c389bf011e26344dd857f136e19a400387871cae144438e804b0375264e047898d18d226ea41fc71d000e31cc022464b8eda164e3688b8c8aff383c4dd4465831217ea05fc7730c52322436b80be810302040354289856230b415c424f83220b1c28c86651592011c67692050186240c035813f02820a2444584ab1a2a164a051c2c701460c145d1423d8afa161c68041e9812202542c08549186a1ce20e3c66117ad023e4dd808f03d104e63588138811f023c053ce0f136d023e036806f00a201c40278053038e023c048823d132e1c74022800513461534053899b242a262416080ad18ce13cc6ca82cb1321029e036806f00a201c40278053038e24ac31b81a903c60fbc1d48025162a32140268989114a140416b8b2d134e13340538ea4847b01b4037805100e2013c02981c71256078c15e82f723aa20f4407871d008a18dc58041b7a35a06da0e3c9bb038e07a638d89be838f0144038805300de013c03681e9038e01c4037806d00a6013c38e8d8283d3261c4df807100de01b4029804f00a207a44db899303db1a6402241e98c96261c23281e30d9225bc0f681e91356183c7cd8d63049e1a0455f819f08be3ccc7d587130c5a15fc149822a83d307b44b78987137e11940f18e23049e06fc0cf81db03d220fc4cb82f7047920fe4ca8323202e26ec09482cb0f0e2e1c1bdcce91add08f63d7883f057a47520f6c96f0c9611940f1807100de01b4029804f00a208f40f68044847b1b243078d63157e3ccc1bd862c83db08f42328e2318ca11944c389bf05e2388c0df81e9101a23644dd81291dca268a0f4c1a90126023c0f481ed057a0b0432189971376262490a899a8c97078c038806f00da014c0278051127a264c02289e3130e192a4f1c96f136d264e38e89ba930f1c6c4dd472f8d921a0c34087110e1e1cbc12d848108ba09244458ad900d61d0409b8af918551196038806f00da014c027805108ca01144dd865112cf1c6c32589b692b7033c805464b8d3226fa232c64b137509f66fe827c881329e46698a6882cb062c2f58f172155038607081650e362acc28b895b2441038638e80e108ca1c6c80e8aad0812285a232ca9502ca1194535850d189e256e0b280e10f0a3272232c00514f62a5454f8a590c6a11940b280e109ee0f2c61d871b130619a455989e3009615344ad8e4b114621ac0d18b171326083a4adc95b01c11cae2508c870d3a3b22100cd1b034d05965ce81651512038438d80070e5637ec0b280e10e361cac0038a4515662f7c5d488e111322374437816501c2259c53d871b15662a2453590831eb60e7424b809b0e3a39ba0b2ca8902ca147438d872b1bf6059438d8ab30a3a278c28884f315123c84435820101c2104c50b420190ee038416a8a6b000a29ec50b8bc1145d059638e82010a2a29ac0708b6714b22a545ce871b0f0e0594559872b1a3624c44c38a9e84031c6c0258b670e3a2acc0708a95215a06ee16a8787052a19a41008213033606ea5b3cb6714892ec62858bb099ab12bc249870e973f1e2c5cf4ccd819a0292370c7771e7a1b82198c7770db60cc2370c7770662438c370888a996315345374ac792fa24dc56340998e1e1c443138625095e12dc141809903b5) (ReplayFast.packedGroup 6 0x173c2298040806325441a6800112e203dc4ae80310e36104c4c0814f1bb100c64b4880b10d601d44b0800112e200c4016871d12da104c38d894d130207bc2ff89b881ef01d44b0802d006613dc07b89490e3a25b41d481ed12d204e443e885707fa190c31f894d130625e20f6c71d12da0ea403a896109ee00bc019871b130226e4435887701fb135c6c581ed18c2261207bc71d01ee0aec1f780d7009601d40008971057e0b044ac894d12a219640e88cfa81ef36b403a896109ee00b401783a9015a26b203ac00112e21c7403a871b0126286c4c04075929a00044b88d3912ba1c744b6864300ea25241608dff101a227c6d84075800225c447c8950800325f407e800112c203dc03a896d0c6a18dc4ae894d1e9a254207bc97d01fa00044b08031005a450445488b1113e037c03a896d0436253407b8dff03de0b044ac8e571291086e8a0807512da22bc42c897d01fa00044b0802d0066086c65b895d07520ff438d84f313021cd434c866912f1086e167895083f70b241978d4e83971d643ad8f45169905d62d38df282cb12dc59c40fd92fa1c744b6816501fa25e20b2c1650002258438d87870f0a26044ac89690dfe25242e0895082cb1db438e896d12f21d9434c8980800300bc01981cb12ca00044c2897d03da0cec26f896910f223640b287650ee226044ac854917bd05960e58965005e00cc4be81ed09be21e45938001130a0cec4b4821b00ea25b431a863712ba253438d813313023c844a440758e3a25f2000c97d006600c40e58965005e164426f887d115a2d8443c884311b201d400088f302ca25a438d89810a9214ac29681750e721a943518123000505d60e58965005e00cc2c884df10f623ac43e88ad02ca25a40ba871b130200c45b088791086236447981fa82cb00cc01881cb12ca00bc2c884df10fa22b430d821b02ca134430886ab0d6225e43c2871d12da18d431b895d129a145c25b898319461cd420787168437072c4b28031005e00cc4be81ed1caa137a0fdc0450a921ce4295852d046e114409186a683db16442be80e1067625a20f4c3711d71072e7c9897c82eb1ac43a34165806200cc318897d0c2e22bc3f9816512f2199c09c895c82cb05944b680fd12f905964be8631006200cc32e866312f205d44b4816510a22c5c30b417592fa198c4ae865d12f218c4018803306762b043588619115e1fcc09c416592ba13ec699413989a213dc3a940f781ee25e44b680fd8d321c6c4c040f792da18c4333866912ba39e44a640bd808a135443988790a962c9c412812c814708a41108111021210ec035409b810e02245e3834a80c71c6c3c0809b00c6029c3a08c950a862ac405183b908c215b42338d5d0d021a1c54286cd1e2e16045158229231a0ba408181110a5a0e6c1ea88890782299c55a887b11ed028e3c0809b00c6029c3a080a30d021a1c78b80f7127202f427788d323ce3ed420540f78f021c6c04d8063014e028c3408f170d0e1d0407e8293044a234c0b28389070a00d45d6832d05b9028e38d8781014e1d0405180f701fb01ac09b8f3f145503de3c0871b0136018c0538741052608940b284b721560e1478b832d1425028e3c0809b00c6029c3a089390ad63c8c10d80bd0a620a4c4458bb909de102c8f3409b8f02026c364868101461d0423080f7119a24e42b284b91c2903de36486810f02028c3a084610e36026c5bc89f90d0629545698fab0c5e00940cf826313be076c68190c5088212047878e151fd23192051c09b0d921a045bc804d0e3627e43418a5515a61e041828ad906160c34632843b086e117438a862f051a0dcc1bc802507ce08ac44589df133a031407b40638e361e0405387410146018c2b489390aca24b2051c71b0f02029c3a08a131456405c3a88323026e32cc0518d6f1ddd02f63c0871b00c6369449c409b8d92026a053c71b060a28aa04dc7810ca6329c3974095982e4682049c0530cb2024c3648d3a81271c74209871b209d02467238a68811f17bc0dd406f982e12ec657406d82ea2a0a029c65900a6358c31286dd00da351c2868515012101b632c80530c4a1aac20980511ac62844070806f11d2236404740538e36014420980e10782014c03681190252285450289c9140e02b427c8591167d01b602984170cb20f8c1f282d31116012c03680910b5614345ae8f8702ba072c7dc87271ff1024620980510e36284432c82d30e3a03847ec8c11182e28547a588e113662264056884080db105c44584130cb2388c0e58f8716ba1b24169806d09d61c947c0868080db1c6c7b88167014a30bc4ff40538782104c02884170cb20b64029806d0c4e072c048898301263ffc28a887f018a13ac0b080ff03f61a047348faa81271c6c38e80e11a8628540498a33147228c451b83a90b0e15543da4093812621e45db8838812723644ba8bde81231c6c1e3408f8e361c746828071142901b61e0871b0e3a038435586c90dba2844445806d00de23ac474887b11b2341403884090faa29a2038cf4b0d3232c2037cfd9127d01b638d8515018a1cd45ae879280a70b6432c804707ae0f6c02986c90c463aa2029c04705b2147432c841704ae3a0c099871b0e3a014431381cb017a32f407e8189185e1e4c34083130d06026c48e870c80a301bc06b86590db60b640388bc500da105c5cb80530676)))) (q (q (ReplayFast.packedGroup 6 0xea4282882a84d309046218317026a3b7200cc71d14de1c6c53c85c302663f541008a6d0f121f9c06a881111e60dcc00c8e631866194414681dd1b66281a00cc0d50032013452489ed0e3a29bc78b8269004a274a479c4b50f1242ac78b818b1892281a408c327064a0d8c78b87ba826704cc50347bba15612bc25a89f1111504ce1008a6d02661e1406a87e706f61eec19b83351e2e222c2578f9704551eee3c28cb305ce0ba411082270f76236c0ee82b902c63c5c408888a91b7194472e437b85962e1c191837b202d20563c481911e751f9e38d871d14e51e9e06a89ed0e3a29bc3218637149212fc53844e58d6e114a237c4170f41080650385c701aa27b438e8a6f04021c6c53c8c170b82274c281802511b6292416585111b2a170a100ca5b040229246ae871d14de0ea4070891f0f4e29e2100c0e114b613d42e38d1b0e3629e460b811904020b2c5c380b51b1621e459388d917a6276a100c71d14de171c06a89ed123e28d475b818717be147431888dd11c2049e437887b102903566ae80d514e2104c50340d581aa305c53c871d14de1a6453a86690f0a049c52d89b10e6a0b3c503412781aa305c53c871d14de1a6453a878513061844268812714923424237412781aa305c19d80e114f21c74537869914ea260c4e984f90aba247c1f783a90bde392c6c986a5146a21bc15f8126826723cc53a40d589ca274c1008d5d14f21c7453780d50a2a3bac2e140d59aba29e44828a6d1212038438e8a6f09ca274c100813314920ea42808a5b098e21ac43b869914ea29cc06a80510af61f9a484c71d14de13944e98201026629241d4890514da357453c891f15be3bac28a87a714b508064798a750f0e28d46ae8a79120a29b438e8a6f0402292428083a918f22f7a100c8f314ea1db46ae8787146a19a453c890514da13944e9851d17be2374470886f10f62264484820114b5242660c8a0691e7357447949058e3613944e98983138123ce38e8ed891cf1a7435444e58e3a29bc272850509f2140c5248a5b14da1c6c53c8a071e9a1e142e144e58e3629e446d84e505e2046416a8a790e3a29bc005869914ea19a414a8787194e0e041938f1689cb1c6c53c80ad2452139246dc0ad146a48a476243998732236a203c93d198906960d2837081ab046420380d50eb1221e19c875b092648047c7816b02ce221a290c75b0a421a0246dc3df22b916fe04580870b7d234e245810c919b10cc40381c2917f210c43c488395b2220a459cf391115226e1e5815891030164425487f81161b5c07c415582aa299243ec5bf1116439c3ae486d90da19044ab486d93ee18dc54c40a5855a029219fc33f198d219e5cd8e531ee6222a42cc17704f1020e7e6808290a3222c19b840c8107020c55147d5856a0acc0df87d49083031c45f8d168ec31dd43b0483f8d2e1a541b84839950a299c89c857d00fe29da40ac899034d01d644b8074887710ec34047e794e22f8452447df84f2236a27dc4fb0fdd1bbe17a86ee8fab0c647d847cf89520dc23e6c8a9115a23644768bdb16161f2e20b83708f8f37a41a547c59faa0e0205ec9fd2059000600080bc808b011456346a7808a1a9a0a9c001008a054a079c00101e51f0e00080450fcd061e0228001030d1ea60008045166d03ee000804501f51e9e0228b928f4b00040228ef08f430114578479d808a00045f9479b808a00047654799800201145fe47938002011460f477b808a000478843a7800201141d34765800201146964753808a0004473472f800201145a347178002011472f470d808a00044334157800201140ab47018002011444046e3808a22ca366c04510291aa60228dd28d1f0114354466380020114607465d808a35c213cc001008a09e2085c001008a042a2b0c0450ac1049e0008045024d19660008c068b3b0114000859c8c3700040228ef88ba300040228eb28aff00040228bd8824b0004092412d80020114096454b80020114482453180020114717450d808a368227ec0451ac10e8e0008045074513ee00087a489df00043ce44bb80021e82254c0010f31114e0008045158910ce00080450f9d105e02280010f95103e00080450f51100600080450f8901e6000804500f10ff602287a687cf01143e34059808a01621dcc0450f850e260228ae086e301145f54345808a10ca186c04500021f32185cf170d010b4e4c19215029d0a6e1e584f710e50a5e31e891684d306243c2851b01fe1cd4380816b0bf1095e3478a931902181a11ec6d91b6d08ae38a8c7f0491089628c8a4e84370ad462682b083df1b2c7a386e30ebd07b63358418827315ec2d585a7068a1d2c44582270f3501ce289807281fb0c9417540338eea3e3401940f784b60a5a03ac00104b2325c44d4073896e3e4462880418b4e16ac4454033976a222a000c00112f900c61638b0c805f340c016ce531fe50006017803300ea25840008877005a25a427a80fc805b01d44b0833b130a000443b802f0066137c2c8896502522552000c00112e203dc4ae865700ea2584016802f0fbe00c44ac80411a12145c5f8894d121e25248e880ad09f2038a020c03112b221ac000897101ee25744b4804100fe1dc44b28e4d12920b5c6cc404192d21c6c022886b00ea258427a91ff130a161c018889311ae01cc47989810aaa26e479089090e72) (q (ReplayFast.packedGroup 6 0x2aac01d871d1526006402980011a122a1c4678a1f06b22a72048c87910f62c9c47584c709920e943b2400180a60d045598091003229a4555871d152627ec6e0820f13c213e405682c100022a744fa8a1505961f5405a8e7510f22c9c412869b0259000601d8341041e278405689fb0e3a2a4c00c8a6909f22acc04882c100020f040298657197629a427c83411566024401d874712d6145c899420f80760d040298ab30122006453482d70a3a083c13f829f0cae2fc45438c170232049c494874b0d563f3465d831918663a341ed8bd503b5049e475812711dd0a7e555871d06822acc54987c1153909fe107805305ae0d04555871d1b822acc048827f153a27d47d883190562285213fc341156629a401d865717e2233c315862707821aac62b420f837e014c16b8a151b660462029c3411566024400c8a69155600ec38e8a931276290c13f88eb11d2014c45088ab09e613e44f0829f153a1f0449081bf0782083c4fd916f06bf36ac2628798841f19b402382d9041e08448e28f2a853f0d04559809114d209fc475805309f22784407829f06b3104c50a429f8076195c5218aab0e3a2a4c4fd916f057a285477e82d1037e34d213fc34100322acc01d89290e96285451686ab13ea3f3418c879f0cae32ec7b983d719be2eac12bc8d501b704441744053948629a455583410e3a2acc47588ed10f6232c20480db0d6e0f3c2368a9d0dd6014c4fd8dc11a91036e38e8a9306820064475886f04122acc0488197155624ec06d869d0711036e38e8a9306820064475886f04122acc048819715561a7406d4209875637d20cbc8e9108623ac437854f0992048429640db909a29a41a08019156623ac43d8e75016a102447887b314860244555871d152624ec06d89e1032e285206dc86f161209e4229831b0e2e132c06d80d906bd065e4508341155600ec1f7871d15260b440cb8a9d07a2104c1d2916f1b82181a0cbcaab1566472c31987d4811f1b3473a403b942a023c168871d1526065c026916f041200ec28a80c71a9e2aec6aa82b51d063dba01dc2571a0a1c746408a5715260d045598a69012213dc13f8c1712621ed454e83c1007509fe52b84f7142a023c16883411a0a006438e8c811566146c3c2827f0e6a19442e942098e3a2a4c52b89fb0c86013450a808f05a20d04682801919022acc378851b041223e453484f70c0e09fe44e88db1149082604783410e3a2a4c52b8d0500321bc428d89fb0c8628541688ab3153a27d46bd8208832f285404782d10682341400c8a570e3a2a4c5598413153a18d40cb89f50de235ec28d82099b3e29a20cbc08f1a0a285452b871d15260d044c18a87182e33ac49885c114d1023e1a08a150e3a320452b8a93156624ec4f0804b0a0a065c01280ad099621ac4388875162e2bdc3d98413153a174c31a81a303560a8c14f8a2d041206fc5c786170c2a2aac1e286c5011e13bc3c98a43104205cc18e827f06b1082616782b1041236cc18c827106b6290a12bc71d0cd2065c38e83411a0a00645498a570cd227ec3218257153a2acc3068d7b14d22e5450a42578cd2285438e819704ae23e4534425794ae13dc50a82d10e3a2a4c33489fb0c86013455283411a0a00646408ab322de321412b8c17113a229428d88db90ee2cb473a89a1099519a650a8413142a0b3c38e83411a0a006452b8a9315662a7430686351af629a43348515018e35542bd87d48cd3295c38e8a93153a18d41a08ab30c1a28541678c8113c2012c28280ad099641bc43588710cd22c5c57b86151d02174a378caab150e305c4c786f091a711c420b917490fb3a5c408c4a300b221a2337cd55157615ec1e0866f0e8d1fc625487a08de32a1c60b8ceb18410fee5d8800486831fc437883fb06822c4450a43418e3a0fec408876d0de21bac36d834110571b6c31386831033098c56748118de21c745c686db0da21baa19ec33b110e0cf2378c3fb0cae1fc231fc19b03b90fee1fd87f10b271db4283c6510b250fee3788a9d1556295c1fd871d152618fc19d8a8713c2141c6eb807f182e354c640887110ae1a2c6b58aa500a227ea1fdcaab07f6290c3b886f1153a1c74549868b154a26bc03088d319851bc630887f087f71fc455583fb13f61c74028906c87f7295c19d8a870a0201fc60b8aab1bae03540f1864510223a442e68a690af623e438e8a931aa6320443888cb10ae1a2c77083fb154a1aac1e08c7b20a61bc48254811912e21bc38e8d528fcf206422947a7826a35ba2bec0af0f9d05562bd8155191a15f45c48d051a35170e19f875c8afb2a042be8a6282ab377c0aa8699243615f62c3857d01c201fc06a433d8eba1d6419e86d710f914c60498fca84d31d743ac86d71d690846107823f042104ce1668cec81ab34844f4871d0e3629cc00c876d0d961d6c08c8339140d006608c820114da035438e8a6f0e3629e43f381330032281c34c8a750f0a09a419b83351e2e222c2579209045509a600c820114da1c6c53c871d14de035434c8a750f0a281c09988d50fce09a446d853100d60884721868316ae35bc3678eee8a631c6c53c80e1003228d43f380d513da1c74537820114da1a6453a87850f4e04cc503826911b629c459e86a30d4a053c52482bd0352247c08e8135071245a476e81dd05620b444e9803f0a6220f454684530792) (ReplayFast.packedGroup 6 0x2846b787250a5a04c4444884306fe21bc44a80f71c9a025467689d6824f155447588e910de2364421873902320bc409480d50ab616042968f4b0206405a092c8ef113230840798a46824702b44e740078e3a001a036c1210209001e003803b01c2155468280d50b0201b44858a031416283409285010c6a21ac4378c9718261a8c3528b230fee0e243a582590a5a0544229406d80da001c0918e4e824b280c6438a0a82471e1c328800b01261b24711870f177636bc0ed819f0d0903463f6845280db00ec003806d1a0a0802036c06d01c215542c08a0b14061404643886b164e21bc3fb889511ba14b42e78739029208dc3a5825906a2244c092406d8aaa23a446c80d100da0352068c739025244ba036c55501c223a446c800b0cf21ce411b88ef1132210c2c0852b0a5a1144091806d012b29344938c210d4d01b62aa88e911b21ce4475886f190e0bdc518405399fa23a2003c71d141600ec0038053012a00ec029806d0dea038400280d50b020fbc2aa890b23422724352886b164e21bc28186a31646225464b8d7704b2196204ac06d242a2834505890b0aaa2794500808f8c6e061a036c737078d014e38e8e4f0e3a195c003811901a2002a003c71d000e024c00540078e3a1cdc003904f0076038408c812901aa16043368737052a1e1c90a87110d561d1c475886f0129001e003803b01c2046409480d50b021c74336855500a6147416c8047001601b400a879f04523cac47483ed193e3d9a036d22d1f7e25143e340078076038408c812901aa160438e85550a22023c03688eb11d221bc46c88431c9a2f7c0058ee50a560bc42128c55024e001c50041278cda1cdc55e84bd05b2011c59d8de903c101b6047803b01c2046409480d50b021c7433683ef0e8e1aac7eb879f024e3a3403681e10d621a646be412781c216042888fd70e8e1aac336800714a20b640238ccb2459023e288866d144d014e528803b8e3a00ec88e405180a220aa01dca090076014c3338511144e00140478b0313aa2c7438e8a7d0dea248c0938787146e0bdc15f8bdf11ba238c43788270f6613346b38b73074a06a42a581bb8952207a093c03b00a6199c2888a27000a2c7453f871d14fa248c7a6873513de0b2c31b8187146d023e333851114120b442e0876d0e69014e029808f15121db4504833d0231023e0298005163a055401d8127242a023c51b86ab1585049e0aa8a5d13aa41cc73e8a0910d621bc43b88dd09b228845ef80b50bea28da047c05314fe1d0c52e8005163a03540aa803b1246485451b82f71286080c08c8319063a0c6c5048d890d860b44619843305663c3c1c584ba80a7055452e803b0cce341406a8b1d00a641d490a8a3705ee192c070894304060c643558a0905a238a45ea40538076199c029864b1511014e0478a371a0a03540aa8a5d13ce014a047cd0501aa297401d921516063b8c504886b1d1621dc0708cd31cea02d41e08a0905962d14159832d1ca500ee6828127011e06ec58e803b07e6282201dcddf0e3a0eec53e81f11496350c52e81550076194475087b4824f377c38e812683e31c748bf403b800a29fc58e803a8377023c6ef871d0096275452581bb1f51023e51b808f18222c0c682812d9f860352047c71d1b2e2a0c0478127824e01fc58e876d149629f401d850714fd049e0f88118811f035c070808f0b822822047ca371a8629740aa8d0500a70bdc06a8b1d128633f4101831d063621e423d808e807729740aa893080031c6c0004019938e27aa000c03b0002014c00c8359097d006600c805300760d042bd8dc92109006601d812d13c214741a08ab3150e0004333871d152609fc5348a2d0252006460b812684ff04b44f0805311f22852093c4f50122049c4948259147a11ec397412d825a0d045438a431a0a305c6758e6a825b0d04000805300761c7454992150f0e278469c80ad016e2a1c13f89fb22de0b0450a82cb145a04a45c3812d016a21e44de427f86b2014a05bcd09097d014e01d80010cce014c28b913300a6000401d87850a2e199c39a814f059e2852029c27f119e29a40028341150e33ac60b80190e3a2a4c54e803b0002199c559829f13f645bc31b88a3074a02dc0488053142a26f45c082d111f502de49d89e11f4602b44358873162e21dc1e780b70ea50a7e13f88cf14d200141a08a8719d6305c00c871d152600ec00086671566024402989bd170202d450a8319169509fe0028341150e33ac60b80010076144414f8007148639ac13f89e0853f27ec38e8a9303522a7431b800506822a1c6758c1700322acc49d829f10d621c45918b170fee2bdc4cc874b0a5a36ac0a883a50ea50a7e1a08fa304ff170450a400180761c74549834115662aac000827f150e34e454e800509fe27cc14f86330032305c47589fb22de228442f8daa853f2854000834104fe2a1c6188413182e13fc2e08ae91f4509fe01d80010a2209fc50a83af145a3e54106427f942a000401d8d3900760d0438e8a9322de2aac6e089fb00020fec00c85c70a220fbc559893b153a27d4107889f15ba1a7434d83a50afa1e64521878917fe366c096420f9152231c47488fd22c61d1c3a485970f52105c13d8865202504b641282a9145a0bc41bd4001800204a4516405391de2264475803b024e173c28e88a713c100061a08ab314d2))) (q (ReplayFast.packedGroup 6 0x1c34c8a2900161e143288b90817b1c7403089d7219e02b405e886f1dc6032205ec71d000e23740988789017a282a098c8dd0e3a28e456a80c99a0a035205ec71d016e341465840b78e720464178812906f5028606a854d00c22f7c772811905e20dec064409591ba2b52030c71d00c20462037c5310009018600387370252018405b80a11c9e34243c48517121e01bc32b809481431cdc003833b00c202dc09480d50a9a03840988f4b11ae2c8c3fb80bd014104c6532802b13ba28fc75e8e7c825b001c19d80e1025203542a68f4b11ae2c8c3fb8fdd0b2224a40058b2f0a5502de094851705a612dc3c280b7025a17c42fc8193187e43bc09e815f1d8d04b628b82d30f0a199c39a812d02520cec2e28ce502c223546b68e44825b12dc044819319e23e1468a40b78cce12dc05b8f65037a123c1e9406182520354003851700c23e540968f650b562e82096c0070f0a04b428b86670e6a0aec16986f5029e078c500854d17be0bdc46e88e310de209c3d98051141627240568d67099a2dcc2a583a5037504b628b86670f0a1cd47a682cb029d018639b80070a2e01847ca904f075e0832030c0070a2e34c409480d50a9a0fbc39b8007067603842e3812d097a01844998a8f13ee21b40c3412d800e04a439b87890016413c04ac2cb06460dec15982b1060635bc8b48edd03b901be165832306f60acc1588301060635bc1778263188901865ef88d71646237c4658ddb04f61a6435d8a8b23920c7418d863b1c4e105c37e869f1c050146010801d0999001e38e800680771fdc2964007800e018450580611811001e01d80070eda002c36581ca80770144003807f01aa00ec39b815500de035c38e812d0dea40b427a8555012a237446b88e110de21ec3fb8899112213244dc8e650a5a173c5df814b09f601b204ac55517be1a64545892715b60252096c061140a04b4037802b0e3a01840288155000e00ec2aa8131141a24c451c81191316002a098ca03242a2802096c061140a00ec27a8155000e01fc06a855517be0bdc096877911ba235c4708c3710de1fdc44c8177137214ac2968f5b07e2115c23984a510ca1fac036409589ea155404a8b2710862f9426386a10d3e14ac1c788810759025627a855510f2225404a84c910de02ee64b86a102fd025627a8555112a21e4057817f05fa04c2037c06f20e601840288155000e01fc06a803b0aaa02b4726886b10ea21bc58b88770fd223745068bdf14021dc404a8c91017604647bf844d0d563cc40a38a0510e616144f283cd068a1c7450586370c290256030871d1416001c03f80d500de00ec72680610aaa21bc46e8bdf14020b543b88699142227fc14a82691efe0ca46678f3080df01844e440518e3a01bc0308051000d01be38e80610e6e1944827405180a2002a030c00700de052403087550e3a272c005406182920254168806f00c21c8c1b68bd480c3001c037806107fd0526037809505a2001c0a486e5067e2f520a4c06f000e052419f8b7b000e3bfc3b68f5682931d8c003409580de001c04a8149034f40945a64149800e01bc04a80d9829203643b141498dca1b9c589888a81b30cfc1f2904109e10256003806f063e0254142807f01aa3b9439b85590d321c7484e4095800e0c7c38e803b0aaa0554470889900de001c06c85930129036601d855511c2226483981551846173424b85cf000e237443784c9098e0e7443d806f094237540be80d91462135c1e0865716223eda098c5551dca237446b88e110de1fdc44c84c70a56126c22b8c21071e0eb4424885b0d1a10ba04acbc5184a28fa037c0950e6e001c037831f02aa01fc06a803b0e3a156409881e102920acc05a81a709ea3f720f0c2f71eb1069e2aa8ee511ba235c470886f10f622ac3fb88991122131c8ff8e650a56115c1c78a6114be2f0c47341318e3a001c037831f012a0b44167813082930ce408c4095800e025408c41319eb2001c03f803b0aaa2f7c46e88e310de1ecc2ad82f70d32252a037c1310e3a001c0378725034d01be003807f0076155439b814903c2467427483c117ee1db47ae806f10e221bc42b88dd17be154a0f0c1e1000e0524067807f01aa1cdc2dd8b4d09ce0cfc90082b1039a098c6e68049077e378c3918ee5083e2374437806e83c3001c39381a798ee002a0a4c4eb0b7616f419f87a31f7504c600382d10a2a031c6aa8d4f056a16ec57a40958eda221c4464007812a001c01d80e10aaa1c7408c812901aa16040a481f114720784328813110d6224c7d08c870b8228c4519851d034d04c659187f70e9604c43a341f18b02155439b8bdf05ee235c1018b230fee1d2c12c8b0b0a5614b4756831908ee040c46a84531c861fb4035811d020907860708119025203542c0871d147628e40a8886b11263e8464385c1146228cc28e8667034f13d404881a682a3160459187f70e9609644cc852d02a21ea20a4c119025203541a6878706f60bc4772820311ae2c8c3fb874b02630964295852d02a211dc3d440c18c860302093c6c90015025608c803b000e025446b87f701c21c740938555025203542c080a18a561094631800a812b038438e81270aaa1ce417881190252035404a855b1a3a3ab204ac119025203542c0871d0aaa002c33c873905fa0bc466c8f4b0d321a7c1658b870646405c1bd83bf0206) (q (ReplayFast.packedGroup 6 0x35458e87390076235a111c0bf06720ae411181f504d616fc77f4223800202fc19c82ef057201fc00a83470336071c044816707da3c1c307839d15de06ba0fac1dd0da22c3c3248eff091e410c7e040ed800202fc178833905660ae456681d11d9a0b340fa860f073a03b44b181af80fe2c7463c873881db2d342758eff09e2101436b87da80cf0ce403f8067035e0b9a033c00101da0ce403f82230116099c131825b1dfe3c544d4806705d20d9c13486290b7e033427380c711aa0b7c225866107360ec43994067800201fc19c80ed0446099c77f825b011644f46b7806708960b5c2df84e707360ec430484b90e26431a111c40d045a01946b740ed867201fc16c822301d90b6682f81c681db03b416bc0bf04d3000486340ed859e03b477f8269019e222c36b82d58002382a134c2cf01de02d4000807f01aa24dc5518a671a3220e454284d910f221ec421852b0d2e325c11b40ef80022ad2076c00100fe0ce413489a9016a15ec0b58b4d11163cc406982c901da03bc09c8a671a3229045ef88dd10f61364850865f1a29071e17381c705dd0b4e203860e82c3058434142d186523bfc78a8c5d16aa1ba466d413980021d6c09c8762859f000455742cb844e0cd457542ab8d3a1cea11dc07f01a9069e0bd885881b3069c06c419d833a08ea14fc7e7042d0a1640c868884ff206482582ea84d3067c0d78cbe84cb0224043885084bf05dc18e835c846f10ac21387ce846b37a43438683069612345e341a585e23f441b0844f02f60dc203ec38900f903c618d83eb0b9e35dc1ab8417034a07aa052c0c71aaa13c41f190231a9e0ae41a380f1014a0444595421f868e045a106c32920a508063c08305065208047394207860a1dac194844d04031d6c79881670ead07867a18f3d15a1077e12a87a882171acc08540338eea00cc48a8b4c80671dd46bf8032838f04d400841bd896e142c0c941bb83523bf20d7c7a705dd061e1648bd482ff451412f4173852a071a0b0c0810d010556670806a829b1e2c0a68ad90ada12d42fb83790e29053605184b50f163e24441870b230d028e3c5814c8103089c11080a3111610dc7158080829f0c94606414d9f161d020a4ccf7180a41045cc4141809a306a09fccad1d61035606a8a76827b01046f941399e5e1e5a098c6fd046a11541c4412d9ce62c1c19f412984ea0462070c0e11561049e1958384824705ac74e411980f220da01ec00114250016358864111d623b4450880f1156232c30381f312421bf41ce803d19510006002800081ff0eac1d287990d3a15f2064cb310da22d0430e848f067d02f63658680816f1ce45ed823708b21a9a050c35b029a0d82049c50b012502664b786c90c59006e00d801f03e5024e1ee865318063a9c06684ec80e30a548ab406184b21ea2028c173063a0daa015c8dd11d62f7c00c8551107d00665858e27082d004e0ca86ec800f01a463a4005800e006428d805100561e1400980050ca21cd416880990056001438e8126800b001c030871d00320144026802b002601c43c2851b000a035404982d1012a002c0508f17011612bc054c6831ef21c52050c09511161b3c7a28f6a812b062406180fe80e31e1428d8bf103220b5c07f8071012a3a0c0b583870e163e4204ac2d703221e144598b8a80e3146c0c882d701fe3a943c28089095e2e2c7c885fb0916123c0fb8141073626747874013800e00ac3c2806100a2013400c871d143201c400280d5012a031c04982d71d4a004c44584af0b4e357a009c191018e0a347ba8387055604fc0ef82650342004c0d7409580e2001406a8007003228640308051009a146c38e84eb0b4e17245d780938a9a2ef45018a0b07520b6c76b8d4080e3001c00c8a1900561e14328806f9736394c64d888a8057006438e802b1c7201bc00c802b00c2014402680070a361c741688d9f023204b46d98323102a3a940eb8303183901be00c802b00a2035c38e80610e6e001c19d80e1000a19cc6ed80d517e2153403884bd0d32235c35d895315162c8c18c8a0b1d72353c7ee4051800e00644c1802b0d320064003898300561c7403780d50a36018419d80e10016024c54591c900a2235c5918eb90e8e297c2bd84e909d6288c625839918aa06ba028c71d0016024c03780d50a9a0064003898300560b6428d80610e723d2c08c82f10f122fc40c88f19102a455c05b8327040e2e2c44585a712ee13a46258f2680331c740308007067603842e3801900de03542a68051149a275c86780ad0992002c435886f01262c8c43b88dd15161ce460a811905e2427452f8bcb1bd21e242f78fa50272222c27484911e51014600c8051012a1c7403780d50a9a01840038699014223744378827099e133452986050bde359c51840a18e3a002c049869900de03542a68061000e1ce456a80a1075228c42f78a52814302a42f78a31014228ea054ca531532028628286350546228a04ac0510e3a006403780d50a9a01840038c3d099a21bc46e8ad5139a1a642f789dc80a3018409183a9015a1c7400c806f01aa1534003800b0d32024c4ee89d90bde18d44e68ed70129006638e8061000e02f406480d50a9a006446e8699043e1e140508f9880332284437882700a200640d48129015a0b0426682a901520bf438b41298352273c3218b14819302f409480050e3a) (ReplayFast.packedGroup 6 0x50c57e43f1803a15f204dce8501350896112841884e71ddc13943ed803e1e6a1f4c0210e2d08061958f76817f02fc10041879c62061a1edc6d309590f5e32685b287a7142c6ac43c78eea3db21e2c64d16410efe2a28c868453142c7ca408184520202014c76700510eee1ca8f3286cb057c1b243ab9ca6008a108c0470cb608421ccce0916990e3e29c80d486ff14ec06a437b8a8203521b6c33705650dae70b80d48423074443182111e12326215acdf30082073415a436789e2120c20583e8856b031c16682b486b307bc13480f11dbe066a17cc1ef01e209dc31d82f8800300046d14351800216e21a5c00110710d0e00086ae808b000402243418002392219ec0011bc90cee0008588864b000474f432180023a4a18fc001221d0be60008aca85c7000429942df8002462216ec00119e90b6e000906a85b3000489842d780022dba0ffc00103fd0b2e0008df0855f000416f429980021e3a13bc00113f109a60008a8484c7000449b425780022902111c0010f2907d60008aa283e3000416e41ef80022aa20edc0010f1907560008790838f000439041af80021e5a0cdc00114a906660008a6682ff000429141698002149207cc00113bd03c60008a9a817b000454840b7800219da04fc0010ce901fe0008ab680fb0004515800100fe01f402d910f09e62abc070834d013e000454280d5069a07c204fc001150a2abc2aa805b01c2462439c88d71646027c6aa8a12813f15ec2d18e350f3e1d2c11380b11c6501f6000807f150a2abc2aa805b01c20d3403e857b0b02035404f86ab1e2e28ac30083192312027204fc001150a2abc03f807d00022a1402d80e10b0203542bd8afb1a5d01f6000855500b603841a686790dea34bc05b83eb0e8e1d2c12c879f0d560c6403e8079011e230c363809f2312155439c88dd11c221bc44c88f4813f0004509874b063209641f5809f126e0dc417c8739186e2374470817d06aa203c44c89df0b9a031c7de88d3057227e431e81bf01e101f66bb889511b201f205bc555245d01fe0008a85155e016c0708ab514ce20e403f8084811f0fac12c8416810b155439c8c3711ba235c0be817710f62c8c5a884d904b21b3203fc001069a462203ec73902c22d8a02dc0010cf21bd403f80d500b605fc0cd81af038e021460b8ab5011e24dc5428aaf15222a6c5338839016e24c404f86a3073a01f426340b780022ad403f8c1701aa1bd449b8a85155e2a4454d8a6710721a8c04f893114aa19ac03e84c7074a02dc44b889510f6210c2c786a5000607ba05bc0010b9a309424b89df19fa011c43c841d078223da03ec86b164e21dc44a858f0b9a1a9403e408f800201fc60b8937155e2a4454d808f13f1027e17d817b186d0216000803d145602143658eff05962d32042c6cb010a3a3469740858002071c02d86cb169a1d8c042809f111605a405b84110ce902de3658085035e0d3403f80bd1f5601a422e80f8813f00040e381af069a016c36583d90912120c33a86850e2608e443f40858d962d343b180851a5e38440d7834d0d961a047cb848110fd02163658b4d0eb2071c0cd817f035e016c3838085186634ba042c0010cea2d343b18319069a01fc20884e9010a144c0cc888b182e15c424a8441019a44f404f8343000225cc2208437150a2abc4ef817d055e0bc405b41c78d9634bc619882903aa2bfc5a68fff038e3bfc6fb8c7a83ab00043658d2f18660584414810d084a066c0bf807f03aa004c703865518f6076c5c182f1155e34640f78da90e71075669788290d9630cc08681af069a066c03f8e290ca62d140ea83d71c22095c7d54013802618920e5c3d9067e0ae20e3c8291736222a0d7cd2f0002262c520419b8ece05fc3658b05039614820bfc1af0079051633580470a323a2202dc05b0ee61b2c0a28f450c41051602d877315d902de0a2817e80b70004365805b0066290405b81cb00021d9c55789df00fe035488789e680b7000405b89df150a1b2c340842500fe016c38f81ef1a3a355a05bc001126e1b2c3408425194a17f403f86790dea066c32f805b038e2ad411181f505322abc0f7877511121fd4520886f11c202dc263422380021b2c65286810336071c5338a85084a01fc06a84970e3e07bc42188951eb5071e32f807f0066144c0e3845d09023eac4928e2d127a183a0e3c5130e26096c11c8249008e108421183d91249066e0008a850d961a0452a8daf03ea071c280819a838f000452a8a85084a299c41c81c715363ecc45f81ee83eb3294365876700c641520f7c00100fe035441c8aaf1a3214aa0e3cb0f0c92004a0cdc00114260004365807f14aa2a140638c770ece2abc68c819b0ec60cfc75f86808337000463b8767155e00cc5208743126e15ec5a68841048e27e48c48c37057a066c0bd81771076225424e85cd0932105c2008371106a0c8413b41af8ee607ba0cdc00100fe236469780bf1a321ce2076c00111562b2a01dc03b00cf002c167403b800200ec71d833900ce0ae4131819d197e0acc1678269017e07d476682cd1e02183c887839d231206ba01dc33900ce0ae401d819f04c60b8c206403b8002431c19c82ef05e2019c15c82cf00fe03b4111803b03ea2d3400a83470336071c783860f011213c4275840507d100ee1678067017e040c1788339057209ac77f857b00fe))))) (q (q (q (ReplayFast.packedGroup 6 0x115a12fc3a70335094e25b8c5280170b54019878b001607d413186ab0002192438487110e1e051c14984b50ba201ac08e883e849b0b7c04e41cf8cc21e2c14a818b17ae3962096c4f316860c82083c649066503b6134831f0a0203bc305819a81bf0dec22b846116d9034608b840d07c6058c0b384f080eb094c14f4033806603e403a825704d21bfc08340c18c363b0a019c075006602f413480d10a0203bc0cd860b018200f41348501033603bc0638c1904ee03c412b81f5039e0b2c69782cf067204b415c81ef037e18ec13d86ad05f203b4458883d1192037c37e81eb0b960a8c1b040c1806602f406880ef04d214040cd860b00ea03840008fc90aaa0b7c101803d0af60302068c0331f920934070807504ae09a40fa826305aa1a5c34a855517be237446b88e110de2c8c44c91ff07d603446bb831b0745093608381cf8e6e05f6697803b0079041e0198fc880eb34bc01e810701ae0d3401982691e060b24191834b01de05f411d80e115a60b3c2aa82b3068a21ec44b88eb165201d20bec033017a1c7c1348545020e3c0c077834b0332035c167803b01c233f443c889511d2136412c8d77147a1b32083c03d020e0b3c134831f0aaa073c0838d2f0076038419182cf01f20d3413481f502fa355c697826904c621ac593886f164622d444a88dd0b1a1ce418682f10e8e0b9c2bd8215842a08c633e8425071d073e0838d2f0076038419182cf05aa03e401980bd04d207d41318543063e3c844358871164e21bc59187af112a23746bb858d0e721ec418682f1053a0a8c41f8749202e0b9c20b8137195a091c12a824d0af23ac40ce846704ee183c31881ea82fb0384167869704c616040be82370a56210c44a88e90b1a35dc030874a82fb0b3c54b82ff11ae0cf4097c7f70cf5041e0198ad2809f160473b8746806709a42fe8067176600cc0708d2f009e1e04182848b0a8600f44808323020604dc17380cb059203e46568d57070a21ac11c87f700d611142c0852c81970c8c1738db31e320e0465f81ce809f34bc0fa803301c217f45d986930d2209a41318257009e00f406888eb11d223c4437882710f622ac45b87b301960a9415382a1015e02b41f8825f06b60d741fe83e706e20fa407c85d10fba207470080b9046218c46c5867d033210ac2148391091205dc078824b16c1032e12b826904c6041c2ab83e9099603bc18f85010336032c60c80f10f3209da083c2570bfa09a46ab84c9099a03e407782e30c0a0ffc60c82cb04ed034612b82631d861d241f58b5b0e96125406880f10d8205dc2c083710fda13f424c80af05ea041c097883a81a31d2436083eb16b6114a060c4f31aaa03ba027c0e103ea00f40278257063a0c6c18c826904c605f40778501018e3ef46a782b904ee0aec0df81a901821afc2c5874711d623a44378827116e03442ab80af07fe1332060c1a901ae098c20b804508a61edc1d284fd008603045bf80f082fb0c7418d817d02ee105c200845306e21fbc27e91ff015e0bd4593886f0f9222540838581181505f635f858b0e8e23ac474886f116e47fc068c3e706e220742548217085219f2027c257063a0c6c134826301f20c7c056804f09fa155c22983e90d7e162c8aa404f863a0c6c735804f0b02162c0688106809f02b415f817d063a0c6c7358d5718ce162c43a804f05ea1f4a256ceab0a59129605280c72226120224ec2af0561126612b82630e922d6c24a86ab0d8205dc1b8808d21ed12561f585d10e91123e08a82e889171e0487c4489814a120436a8f72819709a418f85010196066a241c26901f20d0c05a8e3682d305a427444818886107444540c19b7a360413b80c1033511ee16080f8868b02d40638d8b033105de0bd81770f95023601e82cb004609da019c5fd00ce2ecc0468033033203ee096803c811b1d9c3ad803d067234ba019c2690476151427a85fd03ea2ecc349869109a20d2c13186ab0db21b4436b80f11116051c0468879115200cc26a858f04ee0f3431b83450c29023611d8b271086132407d84c6806717f45d982690476151427a81f500ce1a4c268834b04c6225404685ff098e21ac3fb852b1a5e00cc12b8c0b046d023636880f1047609a427a84d1069621e426c80b511521b6436b888b0d56151430a81bf007a0cfc046903104ae39ac07c4477879a0e943da43998d3202f2096c767073204b203dc54d00f5072e0e584ec88ab1b5c3b0441b8d1a07d2203c1d71a690fd622a86fc869308a444542e1884e1d0422b82b305c20d22140c519008e106c71684b1095635a47e88bc681ff161c1fa40918b220242010c02101fd09f613e82808133192404c41618646101a064cc3302c102fe3b380c8806700cc05f446d8a4e171222ec5270aed004629380108237149c08d44478a4e111a06ac53f01a9115e29e80d4816302c406a443f887e0352226c56b01a9112e29a80d4821f043c06a4115822a035221cc43901a911162b480d4888716d406a443d8b4a035221bc5a101a910d62cf80d4885f159c06a44278aca0352211c56301a9107e22180d4883b16c406a4413886a0352208c44501a9054e21e80d4803b00740a9440b8a061bda1fbc63310bd0fd6358866282630fd41fb401b8036197200fc01f026110263218c84880f0b247a943ff80421dea017c653005d0fee1648c8a87e7) (ReplayFast.packedGroup 6 0x1e2c01e804b084e0ddc2b78293009a062c2f580a31ca60a841c082c71a5e240474c8011023608640ee913d11810136019804b06ee0a4c01e800b0f160a841c2404b8a86002c0b980330f1600f4033804b01ca192408387091c6203840c58eb1070a0e0c14982c9023a03e402681990b2239f44358d2f0fee12b2026c18b0c921e2c04980cf179a0d1c5e781b70c1d012e033800b02e600cc3c5803d0096066c05383c70196013438c84850bd6049a026c0e10a861e2c14a8293009a047460d80f90642039a065c0e10a861e2c330804d183603e419080cb05260474073c277033600fc0fa80f1059e02b41608d2f0646319c0b8814b0705032e33082770336013460d80f9007e0c8431880f10f1607d405682c11a5e0c8c1c281710bce039c68987e4814f07d40788543033213dc06580a70c62198413b81430d561c0c14b88a9164e0894150c3231a5d08965cf819f9cfa03e20a1c78b0ec23854070889b023b108c217806a81971e2c25a84af0bd638c4758838504ee0a4c382863d00d61d84217889b01c1029e0788199079613dc0fa85430f161c643878295051a1aac13b863d052e22a44578b270fe6131c26d839d016a183c31f80a708aa0384150889b085d029e71882b8809703c4033817300661e2c01e81f5096e197c0b290fd0e320a34025819905b2029c1e386f2814f43f407c86ab006a12dc167854304c6115424880e1044a0a841ce811d085e131c41f859110d61fac43b87f712220414296404b8cbe1e2c25b8719051a00d487e804902ca0f1c28584c2801705cc019878b007a002c0538f9d00ce032c02584b70cbe142c38c83790bf1012e02583011a5d012e0a1804b009a306c19080f901e209dc0cd863d078e03840008f9d059e150c0fa806b0846052c18a80ad1b663b8c0df814d90d62c5c30a414b807e18f413182bb015a3b8c633886b10ea2c5c3f486bd17f6038c0a58792809737cc1638661006a034c025894f00d5032e0198f9d00ce05cc01e809301ca38c401c8649179a2f3c3078867048630e480f40a7807a002c0b980330f16029c065814d0126219c196818b019e00e42fb8347179a12d40db8e24829b032c019878b007a0f1c0cf814c854700d4025874d0909067e195836309090026004888a829b002c01e8d510435032e053800b006600f4330865f009a306c10d40a7814e019a005c17300661e2c00584af033e032c16e85f700ce43f41b2837915b232e40a6910b091a11a20cfc03302e6002c01e845501c206640a180e501e20004150819f1f3a019a150c4af0f1633bc38782950526124413b806b0846119c2c88225033618f439e419f8c62197c0cd8d7b08463f5469740e5806612bc3c586d31f161c3c3248066801700f401983c70015032e3c585f705ba0de4629400b81c206641788173007a00cc6978fd5060a019c16780d3001609dc0cf80f905b2032c05682c10a86108c2338e7d0b2221d4072882d11fd067e25a878b030e06445d680f10bee066c31e8d7b084505ce019803d02e6019c053878b0e820ddc2ee85d91f160a4c2498e31070905ce38f8033007a0b3c0b986310cbe1924078819f06560a345cf832100660b3c0b986310cbe1924078819f007a0cac1468b9f0f160a9415082a2854b00f416781730c62197c32480f10cc209dc0cf803303360cac1468b9f01f200fc160821b0a8602b4264901510e9067e0cd857b00663cbc02080e10332002c39e4173807a00cc3c58cd51c6205cc0cf888b051a2e7c38c82a18bb2086e0658d2e833f07d4078878b0112021c2d7843d0b563a1c07081991942059413b819b0c7a226c1fd832482e71c2422d808702ce05ac1a3840d1a5d039631886490cbe03c4636819a819700cc3c5803d0646122c03380cb01ca123c80b82e7021e05cc035829304321eec4458493054105ce19180e505ce123c3c584b5055a222c21b8413071d0396245803b06461e2c7ea84b5033e0bbc08a8173004e10d4072838f0546104c4454173896a1e2c15982b906e60dd4151821b0bed034e3c581728197122c167803d0076038400580670066032c245803b0f16034c23e8661052a080424240d39faa12d424582cf0f1603e413b82c101a6039415180410bee17c40b884f30a16066c01f80ad18e10a8e146826b0e2903967ea84b506461e2c6d982b906ea386c27185f681a73f5425a848b007603843c580f903321644069828d222a2f5c07886310cbe0a92069c0f904ee0b047ea84b5091600ec3c582a30bee05c40c5837506f203940698b8685473f54191878b04360dcc5c3897b02d61924384421b896a2f5c38a90690c921bca0cfcfd5096a0c04191878b055a08b4151819f04360ae41ba80d302d617da156c28d04ce1c52151c301045a01040cf85f706ea36ca065c033007a122c03383230f1603e480b82e705460a4c146822d197e032c15c837d02c6009c4458041163d0a8e191878b070a063c0c5801105450a9672d819a85470c8c3c58381058e09dc15d83850316063c0b880e5054642ac25a806b04320bac137811b037e0ab42f08711092e192432f80f1033636141b381988547022c6e6826705720bac08d913c81cb09dc24582cf06461e2c3dd888b0da6121c2498cef03ba17c432f82b909e6066c05a803f01ca1f845938f04854312341c7429f964a2d8214ec115087a)) (q (ReplayFast.packedGroup 6 0x29c1ed8715017a066c1488277004a066427b8408804b05d401280f8809700cc01e802b002e03c40fa80e700960384213800b04ae150c1bb856d0002017c2c881990efe041c697819b0ada0ddc3bf8737095e150c38f8fd11f9207dc0ba863501f20c840128c8304ee068c1488b350e2a0874246849109e20e6c066405f845e1dfc39b84af08d634bc38f8fd11f921a4402f874f06320c6c18e82e9008a01d4081842b0cfa22f4296405f845e098c47588e910de210c02f852b047210ac11b871507e2065c24884cd0f3213cc1ce82e303da09da073c04b01c200040198017084e0ddc3bf802b0a8615ec83482390482017c474874f06320b9c697405f908614b4697810305d9005e02580e1006600ac257800b007a019c05380f10002017c2bd85db0bba175c2d38cd5002e0664318873d0335029e04580890da619247e98b0f0f5a1c4c1f080a70491017e01981f5007a002c015804b00ce03c4070800101ce17942f6801703360b3c34a869708d6022c12b8263018221bc43d805f025a06641d3813d01f104b62c8919280bf098c0fa800b04ae00ac235804b01c20b3c34b869501e203044378543000200cc2e382cf01c2095c13182df067a027418d831d0b3a105c27b8dc7107d005e0fa80f10096038400082cf0d2a1a5c0058067006600ac257846b0a86095c01e85c704c6197c69780c110de04b416f833d013a0c6418e8c2f002e0c6c2ce8133033d005e235808b04ae098c13b80171886105c389883f092202bc02f8418825b150c23582cf01c2095c16f8bdf067a027446f8597063622ec03a8045085619f2073c2cf0d2a1a5c07084af08d6022c2a1825704c634bc060887b1156039c0cc812d0336197c677812f05be2d62097c543023a2da46218319049904b627b8297122e305413b863117ea0472073c54301c211ac2e381070336039c0ba80f90237134416780e104ae0b7c15f833d013a014418d859c820f02240ad80c70379039e23582cf07de039c4748cfd011604f419040e787de098c12b82cf0d2e1a540608b0b1d860c6c20b883f01ce37cc19040e790de02bc77140c191ba23ac06040e590de0e9a025c033005612bc045800b007a08ec3b980290dae019c3af870f0cc20194115402b806600ac2ec85db0af6150c07284350b5201042d5804b18fe0384005803d03ea019c167804d01e232d469788e91ece099c82a40e5805600f401980e701ca00a479786d100ce07647cd40e5806600f4015857b01ca06642a180e10196012e1bb871f009602f2065c1f50016095c01e80cb059d03962a180e481cf00cc01585d90bb615ec2a1803d01ce039611d8427023a039407040e781e206642bd800b013603842368001010e3a1c38a870f0c6235ec0cd865f0cd6019c05e804b0491026e01e8033005200ec697402b807a00cc01580e701c10196034806508b900ae015809b0e3e0b3c0cc85430016095c01e803303ea032c08e8bdf007a002c12b81f5059e032c07285990b3623744378d2f04c60ef472181151116091c10c8417178e20fc12180af0992133427b839d17c6066a072c7431a5e0ef47218115111608641438bc705e20cf4355800103b209ba065c2630b2234bc1de80cb05e20bec41f80e511d2210c25640e584b21f0a065c59116b21ce409788d6813700ac0cc8543007a00cc03380bd0052109c1bb80e10b22012e69781f50d261a440058257007a098c1de83071c860b9c081821d043214b44458889022e058c437882707160acc1f882bb11a21e72015c00b007a00cc015806700520384025800106ee1dfc04d83af1d0e178c285870f0e2a0a4404f409b9be603c43bf80bd0a86222c0de819b064218d464181a301360b8c614409b81e202f40cd863506ee0a1c2b6877f0c260f0427485e30e2a099c12280939fa234ba025c3770efe02f42a1809303360b8c6f9804b01f20c844458e53098e0a1c43887150e22215c24b86310caa35ac13b404b819e024c0cd85431be60ebc278812d01f2178c1e084c710e2215c025827705222e92025c6431b8500ae38f803d0a86002c12b803303ea0b3c34b869501360474065888b009a091c02580f101c2000469783bd01ca031c07c802b04ce096c08d84e90782041c09b85e90e21046e2f285e320a900ae131811b078213a42798ad7005504de12386950d2e098c083811b04ce25fa08dc6950d2e046c5b081270efa1d1a093c6970b2a165c03c8417103a20fc72082fb17b602ac0bc88df11c21f4445d85290cf9046e45487cd0b2a3d9a083c2630c62197c309819b0f9a165460940e5857209ac12e84eb0bca178c38a40cb806600f40058543019e032c07280e78ee6170a072c0f1059e07d40708d2f077a0ae40df82df0e722374455829e819700f406780870066002c0658185026e05bc1de8d2e8197192404d811d08ba119c307819d0e62028e5e38d2e8137150c2e3806900ca11746f980f90146033c1d784f10bca178c285809b0c920f8c38c80a7979e08fc307409b84763a1c82a87151a5e090404d40a38476038416784d104ae222c123804d01e2000469783bd04320b9c17882430406027439c831d11ba02b42ce886f115611e4309836f09990136324886680970cfc11e400b82e600cc3c5803d0016012c02685f7095e38c41c182c904350136019804b0322086a025c00b0066) (q (ReplayFast.packedGroup 6 0xaa000c02501c20004019803d0016005c014871f00be07d4167869700ce37cc07c86950bfa03c412b85c704c601a404d8827115602ac0288b610c2a0f04274811b0a16157c0cd86e30c7a20040d68d6680a3098c06088bb00a1030646f88ed0c361d22028c38f084a098c060867d103a206c12883e7100e01e40e182fb05860142055c1f5007a002c12b8017004a03c401480330e3e0b3c02f869700ce37cc07c80e1000201a404d88ab104e098c05588e911b222dc5ed883f102e032c0608b6081970f041e484e90a16066a060ce41046102ae23588fd0c620e3c5ee860f0346359a04dc6950d2e098c45c88dd11d603045ed874700ee11d441f867d102e085a034c0e11be603e416786950d2e095c1318069013623ac71380c0813737cc07c826310de026c1d784e911160f6412f409b84c6142c072819a80d30b3c07082570a9a1a5434b8263048e01a42cb8595024e03043e6841716c221bc41f83c1015613a42798ee280d30b3c2a6825705ee0cf2033c71f059e03c412b81f50af616a421a80e10ce232d202fc09b01c20664019800b004a00a438f82cf00ce15ec0fa86950d2e17f4078825704c61d0c000805f196a23ac474887b11b2464c5ed819b0dc612dc32f80cb00d2177c0b2871919aa45f2065c85d03321bd4131864700eb379c25d4069833203c465a88eb10f6464c0cd865f096e095c13180750782135427c806880eb078c65a88eb10f6464c0cd825711d223645ed88270d2a1a5c13184210092035c03483cd05be0b2c1f883ed055101a665a88e911b22f6c41f87d711d621ec26f80cb063a02e2033c02503ea00cc01e800b002e00a438f825700ce1dcc070800100d20b3c0708277033203c413180d1079a0f3c03a8ec311d223645ed84bb0dc501d607082cf0d2e098c18d831d082e01d441f40d181e20b3c0cc80e10196038418e831b059e1a5c1318075107e105c25482f7123216646c9842911d2080c260839280eb038418e82cf0abe0bec5ed8b59067a237c2cc88bb071e01d45e840cb9d862dd447588f111561ecc5b081e503ce3b3a034c0e1059e34bc0cc82df118a115c08a838f00d2028c21f83bd136901a60e481b103420b941444067804a07d4019803d0016005c014871f059e1a5434b8d2f00ce066438f82cf01e200ec070800100d2066c0658591236e24a2065c1f508ae043c1c7819b0796435c27b80cb0c6218f43078277036a06c403584390145032e3098b7502b222a418c88b7042a0b9a034c0e1000212dc32f81650bee17c438c8e870a320984877888b091a0dfc16f88c480cf066438f80f11a5e00ec070800100ce0f2c0cd84b702ca17dc2f88e870a323ff2033c2f103320b3c12b81f500ce18c4462838f08ae04d4065831700d209046778448819710e41cb920300d5028e058845680cf098c309805f915a22ac4768919018100ae3ae84dd0dae0cfa014c02501e2005c005803d0066019c05e80290efe1d0407080010056022c02f84370926169c66a8093033218c46bd819a80bf12bc0458089005203843bf85f70be23ff407580f502ea14641708199033618d46bd402b804a00cc00580670efe005c3a0802b007a00a4379805f012712dc38a870f048219ac124405f804a00f40198067005200ac379888b002e1dfc3a0800b0196017c04984b5061e1c3c19b820503fa0ac202fc033004a019c00b877f0e8200f4014802b0de6017c38a402b804a00f401980670052038400080170efe1d0405e80f10016029c065828b039a029c0cd877f0146021c3a080d11a5e3f4418483bd096a3b3401582b10af60b3439e8e3d09c60662068c77f00be1c62065c77f013e001c04940a78efe12dc63f80cb16d61c5413580a681971dfc25b8c7f05160974053c4b70efe0ae415882af01d23d02051c6370c6a09dc0cd828b16d500960538033007a002c01280670c92032c043819d01ce022405140cb9ca6008c7b9888b095e3cd438940a7804a019c324800b007a183c065804d020e01a405340cb804a019c324860f007a00cc0448bdd01a241147cd80e103ae032a068c0e7007a03443118d2f066e0ba40b182b881a3009436880e100ce1924307808917ba00f460180cb9a5e021c044802501ce0b3c00b803d19ca0cdc068838f01960662073c02500ce19241678017001600f401980e70c1e0c4446a803b01c2041c0448087066e04ac0918c0301a210340cc80cb0229048e1ca83bb0c460edc15c8405024504ae3248023161e310c1dd8712820f19247298b0f1ee62eac70c40e7804a019c01e824301ce394c0118c391f35039e01e800b004a090c043819d01cd032e2a680ca81cf02241888317077a31ba053c6491ca6008c5878f731756257c1f08fee804b005c019877f0e8200941838d2e804b005c019877f0e82009402fc4b50125009600b80330efe00f401287150e32394c30f8f0d0bee05b45f340258066002c3bf80170e82009401e805f0516222c053816d02d62fb2053c5f702ba057c5f6405f8066002c3bf80170e82009401e802903ea09dc60082490c92194c381808718fe076405e819b0d221a4c015805f206a36ea02fc7370b8e098c0cc84f708da102449a804b82561582015c5f70be23ff407a82b6804b022c25786d30e2a1c3c12086550491005e005803d0066150c01584af002e1dfc1bb804b0da6) (ReplayFast.packedGroup 6 0x19e412b877f0dea1cdc3a082f11fa2113c25a816301261aac78b814702ea1464232417581f202b415f81990b22098c0cb874f06361434669887310f2153c59388250e1a0aa20b1c591017a098c0cd82e3182a24c431a88790a9e227c0b18606815302a4697414986ee1cfc05bc221046902ce78b8092814f142c1d7822911160cd405383770e7e424a04fc54f1b8d001e04f800680471aac011400f804607443558e5305723c9405a82d9001d02c63bf842702be467a054c6c90efe20a47cb83770e823f4425a8e630caa02a2025c77f09e60b640c48c5b0bf61cfc67240058e3e0012012c50b0c9a02ca009c4b1076a02da002c005002600f4010c257057e0b2c07c82b504ed004e070825700260004002803d1a5e02f405880f103de05241f780250d62171c025820f004206a43d5404b84c6171c13b82b501f202b40258b8f115222b459388ed1616389c394846f008a153c0ba404b8d62067c47588e911da23c4450886f1156210c46587b30d3a24843d28179099a012c466859707ed067e5858e270e5223320bcc59508e614aa058c0b102f21b7c02041798162256c5b24175874a1332058c3dd1b7602c20a4c50b0c6201fc059c3dd1d4501de0d4835e800b0014070404b84ea092c17a819e800b34bc000801307de171c131825703de02f40cc8149036a23ac47488ed11e222ac46587b3009601fc0788613171e379c8c783c1037e00f405981c900ee065c28c84ef100a070c13d81a9000902ce12b82bb057e0b2c07c8277008e0a046b483130d0d01de12b81ef0cf20fbc2e3826311560664078918f0392379c5c7869d02ea0c742778805038609ec059404b833205240da88eb017a000400985c702f2012c12b819d032e035c30888eb101e07bc1f781a100ee00f40ad827704f606a477e81f3038a010c3de8808832f06642c888eb104e21bc16c80f9032e02b47258b7307d1067612b82bf007a0b2c0ce80f8834323c43d988ed119623ac43d819903de095c13183ef03420c746ad803d01f2056c13b827b037906861f7826304ae07bc47688cb11e21ecc0e481990b2223a40d081ad05b1072618d8275037b3a5c34e819e835b044c0d481ac834323b446588eb10de08240cb81a0836b02f40f78257000224a40bc807f125205e407882630cf206d20cfc3f5033d06d648689290e522d3c2198175115201d20bac453108a10cc28684bb074a0e4c22884308293066405e81ef0002004c35586b10d6e1ae40788179029223ac0da81750097012c1a841b5807a0b2c3b7827682eb066447588f10f6621ec40781ef0d6203c435c86ab04ae0fbc0ba831d1ab600f43b7827704f606a434d8e971dfa006c40181c482eb23a40cc859103de1ac407886b90d6e098c0ba8113032e06a416c81ad807a06760ad827682eb1ae435b846e829303c405e81ef04ae0fbc5858e7f00f2105c18c803d10121edc3b7835104ee09ec0d482bd022620346a68efd008606fc06b849c8227227c4728044816f054c23440b38dfa0fd443e40b1808237ba025c25710de209c01e815b01f202b415f8e4b0c060ffa009c71f03de03840cd825704c6000419d82e3017a004c058803d063a0c6c697804b01e21ac405984f30cde0c82059c6b10f2602dc30940b1802602f4171833b03de03840cd825704c6000405980f10162009469740b18d621d2447588f1114221bc45587b3162a2ccc15381a90f4a1332012c42702ea009421a8457028610441838221022a222c05882e704da044a059cd2f0002004c01e804b809606b44148c330192010417480a51fa20c24059843b1999012e19a83bd0dba0f940a44013817a0b8c19d81ef01c2066c12b82630002066427b804b063200f418e831b1a5e004c07886b123f602de454889f164e462c58a401389ee05e42c88e13082e067449486ab0d02381c05b8012833b065c3d040b783fe326405b404b8336066427b80bd05c607bc07082630b8e1cdc0ce80f10d622a848fd88a90d3a1a6c59384c70096132a0cec19b033202f40f780e1000234bc27b826302f239fc2c88b71032e0f0c3f84179884e06740bc41b1821e01aa0d6c6df0dba00244458bc9055e033c5f6419d8dbe1b740ce843d1115068613c869d033f204437e419d8dbe1b740c2c88b022a115a012c435004905e67cb8025087a10dc6134025884e00940a984111fa201ac051810f1bf105d621a802482e7016c000416d8b9e173424d849f02ed059608782e882c706ac347415f82a6039406a415b859a08420acc33702dd019e21f806682971a2c0fa4143883e0e3a045c01501160ecc116406380c6000209bc4110d0104ce6b18e691a6e251a05dc86b164e21bc43b8895017504be57282210372053c22591788257107c0a740e78a1e039a093c28f060208848d34123a24a222c21e838e8137107c0dc809a823720a46198681083e10440a9814f1116041e7ea80da81eb1ae427240518dba0142074c0e90d0103ae3408f9701d3054c03540e780822182072c1151e2e0322068c747125e1732065c0470cca12ac28c8ced1a2a3342060c591079607a2055c10f08ad026e08e8069883e019e21b838e80bf054c1c74051883e1a02015c10f01a900a631d8276800300045a94025884e0e3a00bc19b01f20c8401f8d90801345640044001807a00cc00580250052017c03380010ee6)))) (q (q (ReplayFast.packedGroup 6 0x7bc02f819900ee052a02fc0bd03de052c05e8d2f00be038426880031202040c182826903de03bc2a280610122241c4498843093623a4021408f910a34ba040c18b065a0e1a03fc14f0709013e285804e80ef09a401e80e1000634bc1828f0300be018407c886b1c99017e001832312023f8c74c822701020454087888b00d61a04249805e80b7120402d40618a8a269202dc1430309015e110812e809f0ebc1a4403380061e0c0a78fe306ee00ca025c35116320cea021c34d0b2228f40308e7e806743e4001402b80061e0c87c40038e3e000a00cc45f088d000e001802b003203bc07d82690a02066c077831f09e602f412b81ef003601fc019880d007a30640638277059606a413d81eb037e072a019c0f104d214040cd80ef063e095c131889f007a306403b82768037036401e40198056000c00c805b0065006605e8019000608ec01582690a8a095c0f7807f007a1a6c02182cb057e09dc07c801b10a62254454804b1832066c250804f0ba9012e134854501e21a6c1318199069611dc64988e68087000c11d8257017a00ac134801903de01fc01e85450e86006c406883b10f2225445485830936010c025817b0dde0bd40948360809709a40f7823b0a8a095c2c180f10476126c13187431a5e012c77f857b169a1734123849f02321f7c0b6404b8d5618540df8af31f3e0002021c2690476151424d858304c606641a58e6d192639947ad8d2f01f202d424f833905660ae413c82cd037e09dc0d481ea8037000c11d80bd005609a40f7854504c62c9c34e809f0412131c1dc83a509750066001802b04d2095c00d803d05960afc13b80f9017e056c00c80008037000c015801b0006016c0158032803708ec1348545017a095c0f7804b101a20ec44a803d01b206641a58c931d2239b400d819b01f2056c1a8401b84d207bc2a2849b04ae160c131819906963a447368f5b0b9e066c07c849f034e056c13b81a903e6006c0f58043082e092c3dc82f30711013e1d4840909420aaa025c1ef0c2208ec1348545017a095c1318b27013e39341df84c701f2066c2a583a5007a056c13b835104f613bc3dc87d9109a03640218199069607cc405881310ee22642c1849b01720f4426b402b800600f43b480008033016c0f7823b0a8a02f40cd82e306761caa002c3c109a9000e39b80050006012c015803d04ae09a407085810a8a39ac07c804f01de1404063819b1aca3064078827705963f2413181a9003223ac47488a106bd006631b81a9167a2c2c3a58e2700320c6408987b7057220340218ba6809f1cdc7e480e104d2098c33c86f5014e34bc2a2858100ae23a4477804f0125015e2a28581161609643a58093107622546bb85cf0b9a023c1ab88d300ae082443589a506aa0692053c5450b020efc4358871164e2c8c57b8895161609646bb85cf0a8e15fc0bb863503562c52049cb27098e0e94003c4fb000d01b64b78c7d123900ae0258003007a34bc072802b088a057a015cedd1fa20ba417683370442222c035841f089a00aa027c8990b05001e593800680970014019400790861324036852c80071c7c00380f1014e07bc002826904c6000433c80e1017a02a402585450e8e23ac474804f10de22ac1fb884312421334295869b0d3a05e409083910005012e0258d2f000e0004002822301563f44049844d0e8102ae0a9805f083a4572054c00504d20004070857b0b0234bc02f8093089a02aa049cfd10162000202fc44500bd012e00380f100fe029c002826904ae03840778199069631ac1e68c9303de02f4131825701fe21bc68f869d11561aa2003c71f012623ac43780bd0c22001413480e1000e15141df8e4d0152066c07c8d810079001e04988eb10aa1f8c05e81ef000a09a412b8001000e34bc02586df1cf612040628482800f0004003803d1a5e39ec36e8115077a02da003c001000e0c640598d2e800f00143088007012623ac05e81ef04d2052407040c5818a2b9c27885b70335029e38f80a68127029c07080930e8d02de17482ef1fa219fc22280d4816302dc0354093800a09a40708581069615ec000803d012634ba054c2690b0223a4421852b11d621bc1df887b04c603bc0cc884f19a5029e05e81ef000a09a412b800101c21aac35886b70d7203c400380a9016223ac474886f1086029c18c803d063a34bc05980e9077e39340cd8d8101f1029e437800501c2000407881ef04d205240538545077e3934295819b01f210941ee8d8d17de36041424149901e03c412b819919560f0401e862f037e06ec16b400781e207bc1348257007a067416582bf000e066c171827705ae03e425085010c5e36f41e081990696374426a40b1800a038400080a9000207bc00280e10d6203c435c86b70d5609a412b803d01620c6418e8d2f016615140748e6b01f236044e2819a81d309a42a280ef033239ac048872e81673e5c074830902c902c63a580e0814f029c00040a98d5609a41a58581014f012c69740938096029436f86dd217e0d0a025cf9701d21134184810f08ae12cc24040078c622e141a840059a5e0014070800101521c7c01e877f0ea202c43a08fd1096a001c0cc809309ee012c059819a800f1dfc3a08fd1096a029c0208df3000e17dc7fe83651e1a057476682b303f21c62058c1490001024e0cc8751016202a4078871f017a) (q (ReplayFast.packedGroup 6 0x3c031400b8016066407880e10152000c01e8019059609dc03180530002066c27b802d10f204b4015402d818e33f4015c02b1a5d0066005819901520064078819b01c2000427b803310f204b40164033818e33f4016c04d1a5d0066001803d057602a403180010cbe43f47bd80a6802b0c8c3e2400b800600f40058021000600f415d809101f20b0413b8063002a0002007c661002a0a8a005c003007a018c00580f905820afc13b82571a5e022c000400b807a01f47818d2e800705cc001400787aa339a001c03d000e000c040800b00c6006469780330332003c1578049006a192420384b7005a0f1419b8536801f19245c28ab9191e003c07040339a5e0064001800700c602040058033006b038403180c704ae0b7c0cd819915aa13dc46288dd0d5621ec5128b0e8067192401384b70a3202641eb802d01860cdc10f4027970a2ae41668c8f19310066003806300061924040800b0f1600cc01a804103160cb400c817f1a5e009c1f98129096a119c2fc82d302d60d1a013c18b0f16386c1a081671b4d0066031800b0006001c3c5803500820cb401980490c9212dc1e28d2f0032045c1a38407004e405c7108da6808319247298ff31ee62c3c44583e11fe21c3a01ac78b03220b2479c80350112061a01ac6491ca6399a003c0630006002c0038041006a34bc02f82af017a00f202fcd2f00c6000c020803d066e00e2020c0630c922e6c729888b03a6082c09d8c7d050634bc324871307760b4a003c0630006002c0038d2f039e01b201ac0870c922e6c07340078f16192403740038102002c69780c701c2000c12b82df0002001c0cc85910a9a231456a86ab11ae1a043fb84250a55001e3a880c700822b5446e803d10de001c01a83af09e6143c77180ad01f100d63a88f17111630cc3408c4b08823a52003c751009d000e07880e104c6031c69780810016018c00181990b22153401a819b079613dc8c9829b0f6a21e4056839f108603e42958071084a09dc31e889b03ea001c0a3830a806b031c2a680e1033216443c5865f00be03e473e800110d6029c3fb8035031614b4081807280bf1e2c87e819100e2017c0b3800100e70c9c32f9169036e183c1da83b1020d017e32f80b88007002c3c580f101c2031c69780810b8e018c37a805f0336153403f80f9064202b4771886b10e221d458b87f70f5e215c3f480010ea201cc02081470316073c19380930bee09dc001863d007e038c05a816f02060424296852f00d616542128463016631541e0839b022101ce0398f170272032418190170079014e32f84b70a32014c4478047059a124448187bf00d6063406540bd819e0db2059c157007e07046f6861881270c9c0c5878b096a15cc7ea80c90706369c0f840739e2e222c0a7828d0165017e05e865f0f16024c068805f009201cc0698fd506e6478a02fc0930a16197c25b878b0842240c1ec812911160a3402f40d38f1643f40c8841500810346049850b0f16034c14a851f0252063c4bb805e817b062c3c584b70b56142c2fc40b9814e0002049c50b096e1e2c2f88041051a094a038c78b01a63f540384081801634bc01e80010057039404d8751077a00ac44540579dba222c21e818901860562029c4b70289013604d814f01263c5c14e80238846015c08e40158f16198414a8081014d002e03180a90c92031c0708269002a15242c0800b04ae0b7c06a8bdf010a044c46b8b9b0d562c8c6da80230b59002e05480630172005413480e1018e018c0548649052a002c0768052802b031c0548063009a095c16f803d010a0054697404d80c602a402680b99a5e01b600c800a809b018c036800a802b192405c804d08860454132801501bd006632486c912de046c340893d032a183c55f801880db0a5432486c9128e02f408d806d0c1e100c5f740bd8c9204ca054c06301c201f405e800b04d2031c2aa82630bfa02a447588e910de23645f2873905fa03aa054cd2f04d2031c2aa80f1007a26641a680a90b0205443a5825911262ca43d440bd81de01fc18f40b981ca3b7405c80bc80fb095c03e800080a7014c2c085550e8e0344355807b112903ae37a86790d4e116426340bd9dba016c44580fb066e0ba2054c32301ca024c17786ab0cfe02f43a3409381ca45a4341868101d604dc113841f060602a2045c1270646036c049919715ca022c7ea409386463c0c04941399f2e0552011c747004600f2097c3231e06405c1738cad01ee0e1206dcf01040242fa032d01704fe18bc67b90191ffe053c06d400380060192094c00308b901f6001807c8077000c01d4121800604e208cc003185d044e001833c81ff000c16d40fb800633fa074c0030531036600181da81ab000c0ea40c780060b3a062c003035d02ce3c580b2817f15240a840bd8af60dea05cc481083e0dea05bc339223e3b42059d0ab0f7612d466440a78f163c5c3878711095e029a058c29d0157014461340a981b6222a02fc18f00bd029e146888a810b03bc00180e104d20b3c1a580850331024e09f901681231e2c0c88f39027901fe6978f03007901de001817c80c7000c0e3405f860601fa019c78b052a0b1c04083aa80570a74721811c8007000c0008d2f006600ac1bb822115c9000e01e800300c6017a030c26901de34fa02fc71f00be0004001876b03c2081c697405f817a) (ReplayFast.packedGroup 6 0x36001800503de1ac43a382570e52031c13186a1001a1534713845308661a7c1c480af09760e34266400d89a2171c47e859c8017031c002825700062f7c56a82d50a8610d4024843500a6016c0518f970366342a003c03d000603840f780f10d6209a4063800505be095c04286ff0aaa03e45ef809d0226237c18c857b11963ef46f5835904f609da002c003000a00f4003800b001a025c13b827308f500360058005007a018c006847b08fa09da006c063001a0664001800b000e00f423e8d2f005e00d2006c00b000e001401e8063006600c4007400b800e00f400180c70016317416a400b80c603c40038005000607bc06380e1002203e423d82770026066400a819b001a34bc00582d4802b0044003800508f609dc009819901e2000c0f780e10d62018c01e8d2f000200642c8806e80270014008847b04ee03e4078800303de03843588063000e00f415d80c70026066c31c8d2f0646036c6d985f30b4e0f7c19081bf09d202b400a814d1dc500561ef85a700d2019c21f857521d9004e01e800700ca34ba008c00301c203c4003803d03de031c0c88011033618e403f8199002634bc02081611faa00fc16a401381e200440cd807f03320f2c00181ef0c72035c07086b1000a098c063834d03c60b14417883109ee00ac6c98c5911ba235c2cd88ab164601e48a786188023001c0c880f1000607bc07086b100c600f4063824f1a5e3c0c0b0819905e23f5446280070006018c063801305a9001e01e8003000e005400d80c705aa043436d8c5f1a5e0324168400f88f609da003c269000600140f78263018e0d3407880070476152403185fd001e06641a58c4701de00744358b27017621dc44a8e6501ba173a007c03d000e07ec002803d08f609dc0078d2e800b031c00180110046001419882d4800b000c06382d50022008c36d80630476031c1348549000607bc697820d0af601ec43c88951842066c3268db50c4a066407780048047000c06382d500221b8403185fd01e2004411d800303de098c063834d04d215246978001004606641a580ef188e007443580bb0fee0134483803d05e240fa00ec0ef0696066406382690a92098c4dc806123fe1a7c350805910960eb45df88bf0039008e0088d2f065208ec06382690a92000c07881ef04c6008c13b802900fe03e418f8d5710d62c9c4378b17112a237424d802b0216283c5a687631f3e051c22981c10c29008e6978011001e00f2008c01100c6008c6978025033200f4017c0e10006031c0f7868d03ea16441a6806f0d561ae435b8e8d00f621e44748e7f00861ea427b81471fa6066a012c02f1a5e008c0318011002a000c063806b05aa00f4012805f00de39ec2bd80cf200a407a035c0e1000600540088063004634bc012802f0d56020c01e805f818e153401980f9064230cc05684c910de032446e8d2700bd00be6978011110a00f2011c00316a6004400a80231a5d004600180e103de03c43588011033234bc017859100de00f2017c0031a5e005406382d5005e00fe211803e8017049c08e803f001600f201fc1530136048a017c03d1faa002c11090e88027108c0094019824e04740098fd500d6043c25980188023038400181ef01e21ac400a8d2f005e09dc014801100da066c07080c7069a00f4781806f01f20c842ca8597015a00fc771886b10e22c8c3d787491bc21ea2008c0031a5e0054063806d007a0b5400180e103de03c4358806f0af6142c1d784eb09d208a402783d5044e3b740668bc7026a0042037c0c70a9a03843a3811311d20bc44219017020614b2036c003018e0b54034c05300d204ac0dc406980a60c04671402f9a5e000c0f780f101fe0054063807f05aa03e405681e301c21ac42e38263018e0d3409380530a9a01a40cd83210c721324435887110ea21bc5918b1711961fa446e87470e92389c3d8802b0af6165c3fd882108a6060c017825502621862034c03d00cb199406d832307a60ec48cb4053886a0daa024c411071d010675c88eb11561ac41e580c10c3202d40df842d0079005600380630bfa000c06c826901c20124697805303320d2c5a9804117f2005401e40418332031c2aa800301c207bc02083ef024900560638555000607bc355868301ee005407c8e7d1046102a00ac2c91fd2340c74d801480a7014c01e405f80ca089c07e40538006012469780d904d2031c78180f9009a0bc4097404d8aaa47ac39c4049800e023c01e400780c617f4134800301c207bc06380f10d620124001800701e201fc07c831f04d2031c0f7802901c21ac41a685551e4221ac5938b23162e22544cc87490c2a16340ef400781c2000c0f780f10d62018c2fe8269018e001c024c199069633e45fc80418aaa03ca003c0f100c609a407080c7069a01fc07c8d2f007a001c72680bf10d500d61648191170e061c0b08db31faa075c21180671e1d008e01180b0806700c46c08140805f08cc13e86fc805b3a34341801904420472015c6a10d3e1ec41c44019853a01a4445400f858e310401d832f01b62d347fb40078646036c8cb841d087e0f7c0038168801706c46d340038016000c007808d0d920002007c003001600f48088277058203e403180010016192401e90110d9225bc49e860f0d0200bc86b400b82e6000c01e82bb0152002c07c82c1057e09dc12b82950f16))) (q (ReplayFast.packedGroup 5 0x1c001804a801300f403184d1000607bc063800505be095c0038611002609dc697827b0016203441d88c711d23b3c05083610e520c6400080091dca153446e886f003210cc0068807108e05ec04f80af1c7e353428483f90999006600181ef08e20172006c003000a031c16f8ee511ae1fdc46e88270a9a07bc12b840108a61fbc3fe81050a5a16043a28181003e359a004c005000e003415780510011002e0028257018e23645ef800b0aaa09a2009c007002634ba00ac7ad03a22ae464783c109a5004619c803b0db60042009c7ad1572323c01c400d814a129419a8480800f00f4003800d0002004c15d8005059609dc12b82bf01f234bc0028003067202dc159812101863e7a009c007000200340cc80f1000607bc0028257018e08ec0098639005218cc0cd8ad50a9a2374697886f067239f400e8119002203e47cf82cd018606246604013800200340cc80f1000607bc063800505be095c003823b15aa237447188ab0f6634bc19c80110d563e7c0a38de70d6a184c1e78044802300140018e8d02410036078800303de001c00680110b5218e40cd8077094e013a008c003018e0b54003800d0b520014063825704762b5446e88ab01e234bc77f86ab1f3e2bcc0df8614801b000c0f780c7000a001c0628c770835001e01e80e1000607bc07886b1000a095c003800d05760b2c15f827701f2004c0cc80110c6218e40cd80470a320254063800505be231400182d51a5e026c02b84e1019100460098199001a038400181ef01e21ac4002825704c6031c00385c70d42004446e88df11ae21bc4658b230e5224343a48b4f06a6105c1fa86fd10ca0dc4251855f015e2d22009c005001a0084003400d81c2000c0f780f10d62031c34c80ff000a0b7c12b8263000e171c0748d2f001a066400986310c7218ec014819b002a237446b88e310de209c59187b30e5224343a48b4f001e0c6420b81190ff2006422780550aba39f407c8181008e0b3428c8361020209c40c683690425006635087ff071202bc1a7401581c2001c07880051a5e000c0f786b1018e095c16f88c504c61a8434f802b05aa1bec37c800f0136457447788f1084a1ecc767861b079e166423f40138332038400181ef01e21ac4002825704c6004446e88d711562c8c6f38729121a2d3c25d84328023031c002825701e2000c0f780e10d420664358826317b61a7c01583b9001e23ac4558074801f1ca44868b4f08a5003600181ef0d62031c00282df04ae002c46e88d711c621bc41388ab16461ecc3a38749074215ec18c800d0c7200a40cd8fbd0a1603e41d78d670326068c255888b207213a41ea91610199) (q (ReplayFast.packedGroup 4 0xf400080e11a5e00440034001800607bc063800505be095c00387430012018c01e800b000209dc697827b0c8a066c042800d11d223c446c87b315aa3b3c1b082d5063205c4055843d001d00360028257018e0b7c0048743000600f40008063001602142e381ef04ee191413d8d2f0332098c3968b4f0e52114c01588dd11ae238c43787f70f663b3c1b0831902e200342c8854d1cfa1c04296400d8006031c0cd8007001a1d1c2bd82d5001f00b473d811502de45a417780370cfe0ec4553400d80061aac01680828003018c3a180090006001407481ef018e0b7c12b8263000e002c13b80011a5e09ec042800d11d223b447888d911961ecc5ef8ad5005602841b0854301ea05c405586fd087a246a006c00504ae031c16f80090e86018c0058001000634bc04281ef04ee09ec0cc82630e5a2d3c394840f082e114c434802b11ba237c46b88e30fc6232c3fb87b31d9e0d8400785910a9a003408f852c801f171c0028257000607bc13d800704c6031c01686ab0dba39ec35083f50dfa04541b884a300ae0fbc00b400b800e066400181ef000a095c13180c70c9e2e143558d2f004e0b6400a887910f62364475802b001d002601e8003000a002431881ef04ae031c0038019002609dc322819b1a5e360400580f91076352c50e82688033) (ReplayFast.packedGroup 1 0x500020b2c13b803d000e095c15f80f9000607bc063800910660e62004c00500020b2c13b803d000e095c15f80f91b7a038400580628003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2314743 : (runProg 6 (evenMask 217) (s2314743,get4 s2314743 0) p2314743).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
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
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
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
  intro h25 h26 h42 h54 h58 h59 h60 h61 h64 h106 h122 h188
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u89 := (R u25 Z1216 25)
  have u90 := (R u26 Z1269 26)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u57 (R u25 Z2927 25) 57)
  have u41 := (R u57 (R u25 Z2928 25) 57)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u27 := (R u57 (R u26 (R u25 Z1220 25) 26) 57)
  have u29 := (R u57 (R u26 (R u25 Z1223 25) 26) 57)
  have u17 := (R u57 (R u26 (R u25 Z1225 25) 26) 57)
  have u9 := (R u57 (R u26 (R u25 Z1226 25) 26) 57)
  have good : Claims4 f s2314743 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3491,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z992,(R Z4064 u27 27),Z992,Z992⟩,Z1825,(R u54 Z2554 54)⟩,⟨⟨(R u71 Z308 71),Z3724,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1189,Z4142,Z1189,Z1189⟩,(R u71 Z1988 71),(R (R (R Z2747 u113 113) u118 118) u125 125)⟩,⟨⟨Z579,Z3902,Z579,Z579⟩,Z1509,(R u42 Z2234 42),Z2891⟩,⟨⟨Z761,Z3975,Z761,Z761⟩,Z1635,Z2385,Z3305⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3546,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1039,(R Z4082 u29 29),Z1039,Z1039⟩,Z1850,Z2630⟩,⟨⟨(R u65 Z399 65),Z3778,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u26 (R u25 Z1272 25) 26),Z4158,(R u26 (R u25 Z1272 25) 26),(R u26 (R u25 Z1272 25) 26)⟩,Z2028,(R u54 Z2768 54)⟩,⟨⟨(R u6 Z638 6),Z3922,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1560 u27 27) u29 29),(R Z2271 u106 106),(R u122 (R (R Z2998 u90 90) u106 106) 122)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3996,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1696,Z2410,Z3321⟩⟩,⟨⟨⟨Z162,Z3619,Z162,Z162⟩,⟨(R u70 Z1097 70),(R Z4099 u60 60),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1890,Z2660⟩,⟨⟨Z504,Z3823,Z504,Z504⟩,(R u26 Z1389 26),(R u42 Z2128 42),Z2821⟩,⟨⟨(R u70 Z677 70),Z3938,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1579,(R (R Z2328 u105 105) u125 125),(R (R Z3208 u118 118) u125 125)⟩,⟨⟨Z905,Z4012,Z905,Z905⟩,Z1746,Z2432,Z3373⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3670,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u71 Z1146 71),Z4126,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u70 Z1940 70),Z2686⟩,⟨⟨Z550,Z3878,Z550,Z550⟩,Z1457,Z2201,Z2846⟩,⟨⟨(R u71 Z721 71),Z3959,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1613 u64 64),Z2353,(R Z3262 u123 123)⟩,⟨⟨Z950,Z4030,Z950,Z950⟩,Z1784,Z2470,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3505,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z998,(R Z4069 u27 27),Z998,Z998⟩,Z1829,(R u122 Z2581 122)⟩,⟨⟨(R u71 Z312 71),Z3737,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1194,Z4146,Z1194,Z1194⟩,(R u71 Z1997 71),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z609,Z3906,Z609,Z609⟩,Z1517,(R Z2248 u60 60),Z2903⟩,⟨⟨Z772,Z3979,Z772,Z772⟩,Z1639,Z2389,Z3309⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3568,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1048,(R Z4086 u29 29),Z1048,Z1048⟩,Z1864,(R Z2643 u113 113)⟩,⟨⟨(R u26 Z433 26),Z3786,(R u26 Z433 26),(R u26 Z433 26)⟩,⟨(R (R u26 Z1295 26) u58 58),(R Z4162 u60 60),(R (R u26 Z1295 26) u58 58),(R (R u26 Z1295 26) u58 58)⟩,Z2040,(R u54 Z2777 54)⟩,⟨⟨(R u6 Z650 6),Z3926,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1564,Z2291,(R u122 Z3092 122)⟩,⟨⟨(R u26 Z860 26),Z4000,(R u26 Z860 26),(R u26 Z860 26)⟩,(R u42 Z1707 42),Z2414,Z3328⟩⟩,⟨⟨⟨Z188,Z3632,Z188,Z188⟩,⟨(R u7 Z1113 7),Z4104,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1901 u69 69),Z2674⟩,⟨⟨Z512,Z3828,Z512,Z512⟩,Z1407,(R (R u42 (R Z2140 u41 41) 42) u58 58),Z2833⟩,⟨⟨(R u7 Z688 7),Z3943,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1584,Z2332,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z926,(R Z4017 u27 27),Z926,Z926⟩,Z1752,Z2444,Z3380⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3696,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u71 Z1153 71),Z4130,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1952 u118 118),Z2691⟩,⟨⟨Z559,Z3882,Z559,Z559⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2217 u105 105) u123 123),Z2853⟩,⟨⟨(R u71 Z729 71),Z3963,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1618,Z2363,Z3293⟩,⟨⟨Z972,Z4035,Z972,Z972⟩,Z1795,Z2475,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3512,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1002,(R Z4073 u27 27),Z1002,Z1002⟩,Z1833,Z2594⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3757,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1202,(R Z4150 u60 60),Z1202,Z1202⟩,(R u71 Z2003 71),(R u54 Z2759 54)⟩,⟨⟨Z618,(R Z3912 u29 29),Z618,Z618⟩,(R Z1529 u90 90),Z2257,(R Z2907 u118 118)⟩,⟨⟨Z784,(R Z3985 u27 27),Z784,Z784⟩,(R u1 Z1653 1),Z2394,Z3313⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3586,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u6 Z1060 6),Z4090,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1876 u5 5),Z2647⟩,⟨⟨(R (R Z472 u90 90) u106 106),Z3792,(R (R Z472 u90 90) u106 106),(R (R Z472 u90 90) u106 106)⟩,⟨(R (R Z1370 u89 89) u123 123),(R Z4166 u60 60),(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z2048,Z2811⟩,⟨⟨(R u70 Z661 70),Z3930,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1569,Z2304,Z3096⟩,⟨⟨Z875,Z4004,Z875,Z875⟩,Z1722,Z2419,Z3337⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3652,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u7 Z1122 7),Z4108,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u54 (R u6 Z1915 6) 54),Z2678⟩,⟨⟨Z521,Z3861,Z521,Z521⟩,Z1411,Z2170,Z2837⟩,⟨⟨(R u7 Z700 7),(R Z3949 u27 27),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1590,Z2339,Z3245⟩,⟨⟨Z933,Z4022,Z933,Z933⟩,Z1769,(R Z2459 u64 64),Z3386⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3712,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1163,Z4134,Z1163,Z1163⟩,(R u7 Z1968 7),Z2695⟩,⟨⟨Z569,Z3886,Z569,Z569⟩,Z1481,(R (R Z2222 u105 105) u123 123),Z2857⟩,⟨⟨Z739,Z3967,Z739,Z739⟩,Z1623,(R Z2376 u106 106),Z3297⟩,⟨⟨Z976,Z4041,Z976,Z976⟩,Z1800,Z2482,Z3452⟩⟩⟩,⟨⟨⟨⟨Z35,Z3519,Z35,Z35⟩,⟨Z1032,(R Z4077 u29 29),Z1032,Z1032⟩,Z1846,(R Z2619 u59 59)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3762,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1212,Z4154,Z1212,Z1212⟩,Z2016,(R u54 Z2764 54)⟩,⟨⟨(R Z627 u69 69),Z3916,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1534,Z2267,(R Z2911 u118 118)⟩,⟨⟨Z790,Z3990,Z790,Z790⟩,(R u65 Z1679 65),Z2399,Z3317⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3613,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u70 Z1086 70),Z4095,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1883,Z2653⟩,⟨⟨(R (R Z495 u9 9) u27 27),Z3805,(R (R Z495 u9 9) u27 27),(R (R Z495 u9 9) u27 27)⟩,(R (R Z1374 u89 89) u123 123),Z2059,Z2815⟩,⟨⟨(R u70 Z670 70),(R Z3934 u60 60),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1573,(R (R Z2323 u105 105) u125 125),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z895 u90 90),Z4008,(R Z895 u90 90),(R Z895 u90 90)⟩,Z1742,Z2424,Z3352⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3658,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u7 Z1130 7),Z4112,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u54 (R u6 Z1924 6) 54),Z2682⟩,⟨⟨Z528,Z3874,Z528,Z528⟩,Z1421,(R (R Z2193 u41 41) u59 59),Z2841⟩,⟨⟨(R u7 Z706 7),Z3953,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1608,Z2343,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z942,Z4026,Z942,Z942⟩,Z1777,Z2463,Z3424⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3718,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1178,Z4138,Z1178,Z1178⟩,(R u7 Z1976 7),Z2700⟩,⟨⟨Z575,Z3898,Z575,Z575⟩,Z1496,(R u42 Z2227 42),(R u54 Z2871 54)⟩,⟨⟨Z751,Z3971,Z751,Z751⟩,Z1627,(R Z2381 u106 106),Z3301⟩,⟨⟨Z982,(R Z4045 u60 60),Z982,Z982⟩,Z1814,Z2486,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17),Z3498,(R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17),(R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17)⟩,⟨Z994,(R Z4065 u27 27),Z994,Z994⟩,Z1826,Z2557⟩,⟨⟨(R u71 Z309 71),Z3727,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1190,Z4143,Z1190,Z1190⟩,(R u71 Z1991 71),(R (R (R Z2748 u113 113) u118 118) u125 125)⟩,⟨⟨Z580,Z3903,Z580,Z580⟩,Z1510,(R u42 Z2236 42),Z2892⟩,⟨⟨Z763,Z3976,Z763,Z763⟩,Z1636,Z2386,Z3306⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3563,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1041,(R Z4083 u29 29),Z1041,Z1041⟩,Z1851,Z2639⟩,⟨⟨(R u65 Z405 65),Z3780,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u26 (R u25 Z1274 25) 26),(R Z4159 u60 60),(R u26 (R u25 Z1274 25) 26),(R u26 (R u25 Z1274 25) 26)⟩,Z2033,(R u54 Z2770 54)⟩,⟨⟨(R u6 Z641 6),Z3923,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1561,(R Z2273 u106 106),(R u122 Z3089 122)⟩,⟨⟨Z845,Z3997,Z845,Z845⟩,(R u42 Z1698 42),Z2411,Z3322⟩⟩,⟨⟨⟨Z163,Z3620,Z163,Z163⟩,⟨(R u70 Z1100 70),Z4100,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1892,Z2663⟩,⟨⟨Z506,Z3824,Z506,Z506⟩,Z1392,(R u42 Z2130 42),Z2823⟩,⟨⟨(R u70 Z679 70),Z3939,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1581,Z2329,Z3211⟩,⟨⟨(R (R Z919 u17 17) u27 27),Z4013,(R (R Z919 u17 17) u27 27),(R (R Z919 u17 17) u27 27)⟩,Z1748,Z2433,Z3375⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3686,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u71 Z1148 71),Z4127,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u70 Z1944 70),Z2687⟩,⟨⟨Z551,Z3879,Z551,Z551⟩,Z1462,Z2203,Z2847⟩,⟨⟨(R u71 Z723 71),Z3960,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1615,Z2357,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z951,Z4031,Z951,Z951⟩,Z1786,Z2472,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3508,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z999,(R Z4070 u27 27),Z999,Z999⟩,Z1830,(R u122 Z2582 122)⟩,⟨⟨(R u71 Z313 71),Z3739,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1196,Z4147,Z1196,Z1196⟩,(R u71 Z1999 71),(R u54 Z2754 54)⟩,⟨⟨Z610,(R Z3909 u27 27),Z610,Z610⟩,Z1522,Z2254,Z2904⟩,⟨⟨Z775,Z3980,Z775,Z775⟩,Z1640,Z2390,Z3310⟩⟩,⟨⟨⟨Z88,Z3569,Z88,Z88⟩,⟨(R Z1051 u69 69),(R (R Z4087 u29 29) u60 60),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1869,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u42 Z434 42),Z3787,(R u42 Z434 42),(R u42 Z434 42)⟩,⟨Z1354,Z4163,Z1354,Z1354⟩,Z2042,Z2806⟩,⟨⟨(R u6 Z651 6),Z3927,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1565,(R (R Z2297 u41 41) u61 61),(R u122 Z3093 122)⟩,⟨⟨(R u26 Z863 26),Z4001,(R u26 Z863 26),(R u26 Z863 26)⟩,(R u42 Z1710 42),Z2415,Z3331⟩⟩,⟨⟨⟨Z189,Z3641,Z189,Z189⟩,⟨(R u7 Z1116 7),Z4105,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1902 u69 69),Z2675⟩,⟨⟨Z513,Z3829,Z513,Z513⟩,Z1408,(R (R u42 (R Z2141 u41 41) 42) u58 58),Z2834⟩,⟨⟨(R u7 Z691 7),Z3944,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1585,(R u42 Z2334 42),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z928,(R Z4018 u29 29),Z928,Z928⟩,Z1754,Z2453,Z3382⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3707,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u71 Z1155 71),Z4131,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1958,Z2692⟩,⟨⟨Z560,Z3883,Z560,Z560⟩,(R Z1478 u125 125),(R (R Z2219 u105 105) u123 123),Z2854⟩,⟨⟨(R u71 Z730 71),Z3964,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1620,Z2365,Z3294⟩,⟨⟨Z973,Z4036,Z973,Z973⟩,Z1797,Z2476,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3514,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1003,(R (R Z4074 u27 27) u60 60),Z1003,Z1003⟩,Z1837,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3758,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1204,Z4151,Z1204,Z1204⟩,(R u71 Z2004 71),(R u54 Z2760 54)⟩,⟨⟨Z619,Z3913,Z619,Z619⟩,(R Z1530 u90 90),Z2258,(R Z2908 u118 118)⟩,⟨⟨Z786,(R Z3986 u27 27),Z786,Z786⟩,(R (R Z1661 u41 41) u49 49),Z2395,Z3314⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3606,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z4092,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1879,Z2648⟩,⟨⟨(R (R Z473 u90 90) u106 106),Z3795,(R (R Z473 u90 90) u106 106),(R (R Z473 u90 90) u106 106)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4167,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z2049,Z2812⟩,⟨⟨(R u70 Z664 70),Z3931,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1570,Z2306,Z3098⟩,⟨⟨Z878,Z4005,Z878,Z878⟩,Z1725,Z2420,Z3339⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3653,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u7 Z1124 7),Z4109,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u6 Z1918 6),Z2679⟩,⟨⟨Z522,Z3866,Z522,Z522⟩,Z1418,Z2188,Z2838⟩,⟨⟨(R u7 Z701 7),(R Z3950 u27 27),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1592,(R u42 Z2340 42),Z3246⟩,⟨⟨Z935,Z4023,Z935,Z935⟩,Z1773,(R Z2460 u64 64),Z3388⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3713,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1168,Z4135,Z1168,Z1168⟩,(R u7 Z1971 7),Z2696⟩,⟨⟨Z570,Z3895,Z570,Z570⟩,(R u26 Z1492 26),Z2223,Z2858⟩,⟨⟨Z745,Z3968,Z745,Z745⟩,Z1624,(R Z2377 u106 106),Z3298⟩,⟨⟨Z977,Z4042,Z977,Z977⟩,Z1801,Z2483,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3521,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1034,(R Z4078 u29 29),Z1034,Z1034⟩,Z1847,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3763,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1213,(R Z4155 u60 60),Z1213,Z1213⟩,Z2019,(R u54 Z2765 54)⟩,⟨⟨(R Z628 u69 69),Z3919,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1543,Z2268,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨(R u65 Z821 65),Z3991,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R Z1687 u105 105) u113 113),Z2401,Z3318⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3615,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u70 Z1089 70),Z4096,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1884,Z2654⟩,⟨⟨(R (R Z500 u9 9) u27 27),Z3806,(R (R Z500 u9 9) u27 27),(R (R Z500 u9 9) u27 27)⟩,Z1375,Z2060,Z2817⟩,⟨⟨(R u70 Z673 70),Z3935,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1575,(R Z2324 u105 105),(R u122 Z3196 122)⟩,⟨⟨(R Z896 u90 90),(R Z4009 u60 60),(R Z896 u90 90),(R Z896 u90 90)⟩,(R Z1743 u106 106),Z2425,Z3353⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3661,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u71 Z1139 71),Z4123,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u54 (R u6 Z1925 6) 54),Z2683⟩,⟨⟨Z530,Z3875,Z530,Z530⟩,(R Z1422 u90 90),(R (R Z2194 u41 41) u59 59),Z2843⟩,⟨⟨(R u71 Z714 71),Z3954,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1609 u64 64),Z2345,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z945,Z4027,Z945,Z945⟩,Z1778,Z2464,Z3425⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3719,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1181,Z4139,Z1181,Z1181⟩,(R u7 Z1977 7),(R u54 Z2703 54)⟩,⟨⟨Z576,Z3899,Z576,Z576⟩,Z1497,Z2228,(R u54 Z2872 54)⟩,⟨⟨Z755,Z3972,Z755,Z755⟩,Z1628,Z2382,Z3302⟩,⟨⟨Z983,Z4046,Z983,Z983⟩,Z1820,Z2487,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3500,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z995,(R Z4067 u27 27),Z995,Z995⟩,Z1827,(R u54 Z2560 54)⟩,⟨⟨(R u71 Z310 71),Z3733,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1191,(R Z4144 u60 60),Z1191,Z1191⟩,(R u71 Z1993 71),(R (R Z2750 u118 118) u125 125)⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u29 29),Z3904,(R (R (R Z601 u5 5) u9 9) u29 29),(R (R (R Z601 u5 5) u9 9) u29 29)⟩,Z1511,(R u42 Z2238 42),Z2895⟩,⟨⟨Z769,Z3977,Z769,Z769⟩,Z1637,Z2387,Z3307⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3564,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1043,(R Z4084 u29 29),Z1043,Z1043⟩,Z1852,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3782,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u26 (R u25 Z1275 25) 26),Z4160,(R u26 (R u25 Z1275 25) 26),(R u26 (R u25 Z1275 25) 26)⟩,Z2034,(R u54 Z2771 54)⟩,⟨⟨(R u6 Z647 6),Z3924,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1562,(R Z2275 u106 106),(R u122 Z3090 122)⟩,⟨⟨(R u26 Z856 26),Z3998,(R u26 Z856 26),(R u26 Z856 26)⟩,(R u42 Z1701 42),Z2412,Z3323⟩⟩,⟨⟨⟨Z164,Z3621,Z164,Z164⟩,⟨(R Z1105 u118 118),Z4101,(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1895,Z2666⟩,⟨⟨Z507,Z3826,Z507,Z507⟩,(R (R Z1400 u27 27) u60 60),(R u42 Z2132 42),Z2824⟩,⟨⟨Z682,Z3941,Z682,Z682⟩,Z1582,(R u42 Z2330 42),Z3231⟩,⟨⟨(R (R Z924 u17 17) u27 27),Z4014,(R (R Z924 u17 17) u27 27),(R (R Z924 u17 17) u27 27)⟩,Z1749,Z2434,Z3376⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3689,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u71 Z1150 71),Z4128,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u70 Z1946 70),Z2689⟩,⟨⟨Z552,Z3880,Z552,Z552⟩,Z1468,Z2205,Z2849⟩,⟨⟨(R u71 Z726 71),Z3961,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1616,Z2358,Z3291⟩,⟨⟨Z958,(R Z4033 u27 27),Z958,Z958⟩,Z1789,Z2473,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3509,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1000,(R Z4071 u27 27),Z1000,Z1000⟩,Z1831,Z2583⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3749,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1198,Z4148,Z1198,Z1198⟩,(R u71 Z2000 71),(R u54 Z2755 54)⟩,⟨⟨Z612,(R Z3910 u27 27),Z612,Z612⟩,Z1523,Z2255,Z2905⟩,⟨⟨Z778,Z3981,Z778,Z778⟩,(R u1 Z1644 1),Z2392,Z3311⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3570,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1053 u69 69),(R Z4088 u29 29),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1874 u5 5),(R Z2645 u123 123)⟩,⟨⟨(R u42 (R u26 Z437 26) 42),Z3789,(R u42 (R u26 Z437 26) 42),(R u42 (R u26 Z437 26) 42)⟩,⟨Z1356,Z4164,Z1356,Z1356⟩,Z2043,Z2807⟩,⟨⟨(R u6 Z653 6),Z3928,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1566,(R (R Z2299 u41 41) u61 61),(R u122 Z3094 122)⟩,⟨⟨(R Z868 u17 17),Z4002,(R Z868 u17 17),(R Z868 u17 17)⟩,Z1716,Z2416,Z3333⟩⟩,⟨⟨⟨Z190,Z3644,Z190,Z190⟩,⟨(R u7 Z1118 7),Z4106,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1904 u69 69),Z2676⟩,⟨⟨Z516,Z3830,Z516,Z516⟩,Z1409,(R (R u42 (R Z2142 u41 41) 42) u58 58),Z2835⟩,⟨⟨(R u7 Z694 7),Z3945,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1587,(R u42 Z2335 42),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z929,Z4019,Z929,Z929⟩,Z1760,(R Z2456 u64 64),Z3384⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3708,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u71 Z1156 71),Z4132,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u7 Z1965 7),Z2693⟩,⟨⟨Z561,Z3884,Z561,Z561⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2220 u105 105) u123 123),Z2855⟩,⟨⟨(R u71 Z732 71),Z3965,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1621,Z2369,Z3295⟩,⟨⟨Z974,Z4039,Z974,Z974⟩,Z1798,Z2477,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3515,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1004,(R Z4075 u27 27),Z1004,Z1004⟩,Z1839,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3759,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1207,Z4152,Z1207,Z1207⟩,Z2005,(R u54 Z2761 54)⟩,⟨⟨Z622,Z3914,Z622,Z622⟩,(R Z1532 u90 90),Z2259,(R Z2909 u118 118)⟩,⟨⟨Z787,(R Z3987 u29 29),Z787,Z787⟩,(R u65 Z1670 65),Z2396,Z3315⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3610,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4093,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1880,Z2650⟩,⟨⟨Z474,Z3801,Z474,Z474⟩,(R (R Z1372 u89 89) u123 123),Z2051,Z2813⟩,⟨⟨(R u70 Z667 70),Z3932,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1571,Z2311,(R Z3103 u123 123)⟩,⟨⟨Z884,Z4006,Z884,Z884⟩,Z1731,Z2421,Z3341⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3654,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u7 Z1127 7),(R Z4110 u60 60),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u54 (R u6 Z1921 6) 54),Z2680⟩,⟨⟨Z526,Z3868,Z526,Z526⟩,Z1419,(R (R Z2191 u41 41) u59 59),Z2839⟩,⟨⟨(R u7 Z703 7),(R Z3951 u29 29),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1593,(R u42 Z2341 42),Z3247⟩,⟨⟨Z937,Z4024,Z937,Z937⟩,Z1774,(R Z2461 u64 64),Z3390⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3715,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1172,Z4136,Z1172,Z1172⟩,(R u7 Z1973 7),Z2697⟩,⟨⟨Z572,Z3896,Z572,Z572⟩,(R u26 Z1493 26),(R u42 Z2224 42),Z2859⟩,⟨⟨Z746,Z3969,Z746,Z746⟩,Z1625,(R Z2378 u106 106),Z3299⟩,⟨⟨Z979,Z4043,Z979,Z979⟩,Z1804,Z2484,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3524,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1035,(R Z4080 u29 29),Z1035,Z1035⟩,Z1848,Z2626⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3775,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u26 (R u25 Z1270 25) 26),Z4156,(R u26 (R u25 Z1270 25) 26),(R u26 (R u25 Z1270 25) 26)⟩,Z2022,(R u54 Z2766 54)⟩,⟨⟨Z633,Z3920,Z633,Z633⟩,Z1544,Z2269,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨(R u65 Z824 65),Z3992,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1693,Z2404,Z3319⟩⟩,⟨⟨⟨Z141,Z3616,Z141,Z141⟩,⟨(R u70 Z1091 70),Z4097,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1886,Z2657⟩,⟨⟨Z501,Z3808,Z501,Z501⟩,(R u26 Z1386 26),Z2061,Z2819⟩,⟨⟨(R u70 Z674 70),Z3936,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1576,(R (R Z2325 u105 105) u125 125),(R u122 Z3197 122)⟩,⟨⟨(R Z897 u90 90),(R Z4010 u60 60),(R Z897 u90 90),(R Z897 u90 90)⟩,(R Z1744 u106 106),Z2427,Z3357⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3663,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u71 Z1142 71),Z4124,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u70 Z1935 70),Z2684⟩,⟨⟨Z533,Z3876,Z533,Z533⟩,(R Z1425 u90 90),(R Z2195 u59 59),Z2844⟩,⟨⟨(R u71 Z717 71),Z3955,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1610 u64 64),(R u42 Z2346 42),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z947,Z4028,Z947,Z947⟩,Z1780,Z2465,Z3427⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3721,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1184,Z4140,Z1184,Z1184⟩,(R u7 Z1978 7),(R (R Z2726 u49 49) u61 61)⟩,⟨⟨Z577,Z3900,Z577,Z577⟩,(R u26 Z1499 26),Z2230,(R Z2884 u64 64)⟩,⟨⟨Z758,(R Z3973 u60 60),Z758,Z758⟩,Z1630,Z2383,Z3303⟩,⟨⟨Z984,Z4047,Z984,Z984⟩,Z1823,Z2541,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3501,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z996,(R Z4068 u27 27),Z996,Z996⟩,Z1828,(R (R Z2565 u49 49) u58 58)⟩,⟨⟨(R u71 Z311 71),Z3735,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1193,Z4145,Z1193,Z1193⟩,(R u71 Z1994 71),(R (R (R Z2751 u113 113) u118 118) u125 125)⟩,⟨⟨(R (R (R Z606 u5 5) u9 9) u29 29),Z3905,(R (R (R Z606 u5 5) u9 9) u29 29),(R (R (R Z606 u5 5) u9 9) u29 29)⟩,Z1516,Z2241,Z2902⟩,⟨⟨Z771,Z3978,Z771,Z771⟩,Z1638,Z2388,Z3308⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3566,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1045,(R Z4085 u29 29),Z1045,Z1045⟩,Z1860,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z421,Z3784,Z421,Z421⟩,⟨(R u26 (R u25 Z1277 25) 26),Z4161,(R u26 (R u25 Z1277 25) 26),(R u26 (R u25 Z1277 25) 26)⟩,Z2035,(R u54 Z2776 54)⟩,⟨⟨(R u6 Z648 6),Z3925,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1563,Z2276,(R u122 Z3091 122)⟩,⟨⟨Z858,Z3999,Z858,Z858⟩,(R u42 Z1704 42),Z2413,Z3327⟩⟩,⟨⟨⟨Z187,Z3623,Z187,Z187⟩,⟨Z1110,Z4103,Z1110,Z1110⟩,(R Z1900 u69 69),(R Z2673 u60 60)⟩,⟨⟨Z510,Z3827,Z510,Z510⟩,Z1406,(R (R u42 (R Z2138 u41 41) 42) u58 58),Z2829⟩,⟨⟨Z686,Z3942,Z686,Z686⟩,Z1583,Z2331,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z925,Z4015,Z925,Z925⟩,Z1751,Z2435,Z3378⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3690,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u71 Z1152 71),(R Z4129 u60 60),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u70 Z1949 70),Z2690⟩,⟨⟨Z553,Z3881,Z553,Z553⟩,(R (R Z1476 u89 89) u125 125),Z2214,Z2850⟩,⟨⟨(R u71 Z727 71),Z3962,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1617,Z2359,Z3292⟩,⟨⟨Z960,(R Z4034 u29 29),Z960,Z960⟩,Z1794,Z2474,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3510,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1001,(R Z4072 u27 27),Z1001,Z1001⟩,Z1832,(R (R Z2590 u113 113) u118 118)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3756,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1200,Z4149,Z1200,Z1200⟩,(R u71 Z2002 71),(R u54 Z2758 54)⟩,⟨⟨Z616,(R Z3911 u29 29),Z616,Z616⟩,(R Z1528 u90 90),Z2256,(R Z2906 u118 118)⟩,⟨⟨Z781,Z3982,Z781,Z781⟩,(R u1 Z1647 1),Z2393,Z3312⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3582,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1057,(R Z4089 u29 29),Z1057,Z1057⟩,(R Z1875 u5 5),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u42 (R u26 Z440 26) 42),Z3791,(R u42 (R u26 Z440 26) 42),(R u42 (R u26 Z440 26) 42)⟩,⟨Z1365,(R Z4165 u60 60),Z1365,Z1365⟩,Z2045,Z2808⟩,⟨⟨Z656,Z3929,Z656,Z656⟩,Z1567,(R (R Z2301 u41 41) u61 61),Z3095⟩,⟨⟨Z872,Z4003,Z872,Z872⟩,Z1720,Z2418,Z3335⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3651,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u7 Z1120 7),Z4107,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1905,Z2677⟩,⟨⟨Z519,Z3854,Z519,Z519⟩,Z1410,(R (R u42 Z2143 42) u58 58),Z2836⟩,⟨⟨(R u7 Z695 7),Z3946,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1589,(R u42 Z2336 42),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z931,Z4020,Z931,Z931⟩,Z1763,(R Z2458 u64 64),Z3385⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3710,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1158,Z4133,Z1158,Z1158⟩,(R u7 Z1967 7),Z2694⟩,⟨⟨Z563,Z3885,Z563,Z563⟩,(R (R Z1480 u89 89) u125 125),(R Z2221 u123 123),Z2856⟩,⟨⟨Z735,Z3966,Z735,Z735⟩,Z1622,Z2371,Z3296⟩,⟨⟨Z975,Z4040,Z975,Z975⟩,Z1799,Z2479,Z3446⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3517,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R (R (R Z1025 u5 5) u17 17) u29 29),(R Z4076 u27 27),(R (R (R Z1025 u5 5) u17 17) u29 29),(R (R (R Z1025 u5 5) u17 17) u29 29)⟩,Z1841,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3760,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1210,Z4153,Z1210,Z1210⟩,Z2011,(R u54 Z2762 54)⟩,⟨⟨Z625,Z3915,Z625,Z625⟩,(R Z1533 u90 90),Z2266,Z2910⟩,⟨⟨Z789,Z3989,Z789,Z789⟩,(R u65 Z1673 65),Z2398,Z3316⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3611,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4094,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1881,Z2651⟩,⟨⟨Z481,Z3803,Z481,Z481⟩,(R Z1373 u123 123),Z2054,Z2814⟩,⟨⟨(R u70 Z668 70),(R Z3933 u60 60),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1572,Z2317,Z3158⟩,⟨⟨(R Z892 u90 90),Z4007,(R Z892 u90 90),(R Z892 u90 90)⟩,(R Z1741 u106 106),Z2422,Z3351⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3656,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u7 Z1129 7),Z4111,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u6 Z1923 6),Z2681⟩,⟨⟨Z527,Z3873,Z527,Z527⟩,Z1420,(R Z2192 u41 41),Z2840⟩,⟨⟨(R u7 Z704 7),(R Z3952 u29 29),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1595,(R u42 Z2342 42),Z3257⟩,⟨⟨Z939,Z4025,Z939,Z939⟩,Z1775,Z2462,Z3422⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3716,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1174,(R Z4137 u60 60),Z1174,Z1174⟩,(R u7 Z1974 7),Z2699⟩,⟨⟨Z574,Z3897,Z574,Z574⟩,(R u26 Z1494 26),(R u42 Z2225 42),(R u54 Z2862 54)⟩,⟨⟨Z749,Z3970,Z749,Z749⟩,Z1626,(R Z2380 u106 106),Z3300⟩,⟨⟨Z981,Z4044,Z981,Z981⟩,Z1806,Z2485,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3545,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1037,(R Z4081 u29 29),Z1037,Z1037⟩,Z1849,Z2627⟩,⟨⟨(R u65 Z396 65),Z3776,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u26 (R u25 Z1271 25) 26),Z4157,(R u26 (R u25 Z1271 25) 26),(R u26 (R u25 Z1271 25) 26)⟩,Z2025,(R u54 Z2767 54)⟩,⟨⟨(R u6 Z635 6),Z3921,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1555 u27 27) u29 29),(R Z2270 u106 106),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨(R u65 Z830 65),Z3995,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u42 Z1695 42),Z2409,Z3320⟩⟩,⟨⟨⟨Z161,Z3617,Z161,Z161⟩,⟨(R u70 Z1095 70),Z4098,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1889,Z2659⟩,⟨⟨Z503,Z3817,Z503,Z503⟩,(R u26 Z1387 26),Z2062,Z2820⟩,⟨⟨(R u70 Z676 70),Z3937,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1578,(R (R Z2327 u105 105) u125 125),(R u122 Z3203 122)⟩,⟨⟨Z898,Z4011,Z898,Z898⟩,(R Z1745 u106 106),Z2430,Z3372⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3665,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u71 Z1144 71),Z4125,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u70 Z1938 70),Z2685⟩,⟨⟨Z537,Z3877,Z537,Z537⟩,(R Z1427 u90 90),(R (R Z2196 u41 41) u59 59),Z2845⟩,⟨⟨(R u71 Z720 71),Z3956,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1612 u64 64),(R u42 Z2348 42),(R Z3261 u125 125)⟩,⟨⟨Z949,(R Z4029 u60 60),Z949,Z949⟩,Z1783,Z2467,Z3432⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3722,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1186,Z4141,Z1186,Z1186⟩,Z1979,Z2742⟩,⟨⟨Z578,Z3901,Z578,Z578⟩,(R u26 Z1500 26),Z2232,Z2890⟩,⟨⟨Z760,(R Z3974 u60 60),Z760,Z760⟩,Z1634,Z2384,Z3304⟩,⟨⟨Z986,(R (R Z4063 u27 27) u29 29),Z986,Z986⟩,Z1824,(R u54 Z2553 54),Z3489⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2314743 ok2314743)

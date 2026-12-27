import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2192452 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3416479) (lf 155653) (lf 155653)) (node (lf 56628003266595) (lf 15704342545) (lf 56628003266595) (lf 56628003266595)) (lf 104466222612640) (lf 121510733455517)) (node (node (lf 1302673) (lf 3473719) (lf 1302673) (lf 1302673)) (node (lf 11611234469) (lf 12214730806) (lf 11611234469) (lf 11611234469)) (lf 8486466154191170060422) (lf 8634112179769926238370)) (node (node (lf 118209782161559) (lf 3539303) (lf 118209782161559) (lf 118209782161559)) (node (lf 30239992635415) (lf 136354743648356) (lf 30239992635415) (lf 30239992635415)) (lf 53331750412361) (lf 1117020816129196200)) (node (node (lf 4228128799) (lf 16912523388) (lf 4228128799) (lf 4228128799)) (lf 105015911211163) (lf 999917878962077846) (lf 1007699))) (node (node (node (lf 1089541) (lf 3326223) (lf 1089541) (lf 1089541)) (node (lf 8486285992611741450374) (lf 117657945423896) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 15235375299) (lf 69825498701911)) (node (node (lf 1450129) (lf 3260743) (lf 1450129) (lf 1450129)) (node (lf 16040468655) (lf 116561655005256) (lf 16040468655) (lf 16040468655)) (lf 8560226109437932765320) (lf 13208364209916567371814)) (node (node (lf 84628054252200188107210760) (lf 3506553) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 31339772813353) (lf 139654620758136) (lf 31339772813353) (lf 31339772813353)) (lf 6107586579) (lf 7584178221)) (node (node (lf 8191210140627843104918) (lf 13422362631) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 16980091067) (lf 66526426865737) (lf 136904768684216))) (node (node (node (lf 1368199) (lf 3195163) (lf 1368199) (lf 1368199)) (node (lf 128104984289445) (lf 119858042454056) (lf 128104984289445) (lf 128104984289445)) (lf 117111747322053) (lf 1004422578034032798)) (node (node (lf 29138736029715) (lf 3375445) (lf 29138736029715) (lf 29138736029715)) (node (lf 3557187619) (lf 128657088397396) (lf 3557187619) (lf 3557187619)) (lf 129206509461699) (lf 62129454243941)) (node (node (lf 50031738740763) (lf 1187973) (lf 50031738740763) (lf 50031738740763)) (lf 16711622839) (lf 12544200348022960848916) (lf 62129856929839)) (node (node (lf 15235063971) (lf 917511) (lf 15235063971) (lf 15235063971)) (lf 34638576148511) (lf 136903761928345) (lf 16980345020))) (node (node (node (lf 1286289) (lf 3506473) (lf 1286289) (lf 1286289)) (node (lf 129204361732267) (lf 125356405981236) (lf 129204361732267) (lf 129204361732267)) (lf 56630687883331) (lf 6778806307)) (node (node (lf 7822230220957683957892) (lf 3375457) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11363464596172608782372) (lf 126458467762266) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 5302214727) (lf 66528037642313)) (node (node (lf 1946378261) (lf 14362386518) (lf 1946378261) (lf 1946378261)) (lf 33539064487963) (lf 12617996333166656897094) (lf 140203773452495)) (node (node (lf 125905692565667) (lf 12482723857) (lf 125905692565667) (lf 125905692565667)) (lf 105015911309487) (lf 999920078253867162) (lf 8523817057)))) (node (node (node (node (lf 548899) (lf 3547567) (lf 548899) (lf 548899)) (node (lf 88859811084653856798556166) (lf 16643981329) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1597507) (lf 139103053717661)) (node (node (lf 1433735) (lf 3391803) (lf 1433735) (lf 1433735)) (node (lf 12684992677) (lf 109963645616186) (lf 12684992677) (lf 12684992677)) (lf 99135754527527676485877828) (lf 128108474425509)) (node (node (lf 7895918115861830975622) (lf 3359091) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11437233557518980268054) (lf 15435956326) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 101553901350691461298487312) (lf 109412288176132714901618730)) (node (node (lf 4228112407) (lf 1105937) (lf 4228112407) (lf 4228112407)) (lf 855787295844155546) (lf 48934106603593) (lf 679987))) (node (node (node (lf 565253) (lf 3195157) (lf 565253) (lf 565253)) (node (lf 22542605918217) (lf 126454038577176) (lf 22542605918217) (lf 22542605918217)) (lf 55530236715075) (lf 52232909938719)) (node (node (lf 5570224147) (lf 3424585) (lf 5570224147) (lf 5570224147)) (node (lf 12819226791) (lf 125357748158536) (lf 12819226791) (lf 12819226791)) (lf 1663051) (lf 13208364209366475784230)) (node (node (lf 119307817394325) (lf 3416479) (lf 119307817394325) (lf 119307817394325)) (lf 66524279136297) (lf 14295916691) (lf 8389484621)) (node (node (lf 10625756950164884652048) (lf 14362001415) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 139100906021037) (lf 53332287234073) (lf 8389615707))) (node (node (node (lf 79791760605864921497911300) (lf 3178785) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8560118009301034123400) (lf 128654135607336) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 7822338331541218279556) (lf 6510338141)) (node (node (lf 46731190542357) (lf 3490133) (lf 46731190542357) (lf 46731190542357)) (node (lf 12282405043) (lf 139652204838996) (lf 12282405043) (lf 12282405043)) (lf 1053955576194228418) (lf 66528037642343)) (node (node (lf 120407194837147) (lf 11275378728) (lf 120407194837147) (lf 120407194837147)) (lf 12416622761) (lf 121510599237829) (lf 69826438324327)) (node (node (lf 12013887651) (lf 16912449543) (lf 12013887651) (lf 12013887651)) (lf 69823216672815) (lf 1117012018962432152) (lf 2089087))) (node (node (node (lf 1417349) (lf 3260715) (lf 1417349) (lf 1417349)) (node (lf 102816082649251) (lf 136351522422836) (lf 102816082649251) (lf 102816082649251)) (lf 98531217821732469624815622) (lf 7181459523)) (node (node (lf 47830433718291) (lf 3514795) (lf 47830433718291) (lf 47830433718291)) (node (lf 11363464596172608667668) (lf 138553095848026) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7449731143) (lf 136904835916005)) (node (node (lf 10537361557) (lf 1089632) (lf 10537361557) (lf 10537361557)) (lf 67623924883483) (lf 12617996333166656798742) (lf 1076488969238724782)) (node (node (lf 125906229469349) (lf 14227767313) (lf 125906229469349) (lf 125906229469349)) (lf 140200551866527) (lf 1810525) (lf 8389533793)))) (node (node (node (node (lf 1597573) (lf 3178765) (lf 1597573) (lf 1597573)) (node (lf 127004935774371) (lf 17046683665) (lf 127004935774371) (lf 127004935774371)) (lf 13356277955) (lf 1135028616763637916)) (node (node (lf 1695919) (lf 3350935) (lf 1695919) (lf 1695919)) (node (lf 4228259887) (lf 12483035194) (lf 4228259887) (lf 4228259887)) (lf 99135754527527676485861384) (lf 1044961022799544484)) (node (node (lf 1253401) (lf 3506547) (lf 1253401) (lf 1253401)) (node (lf 105015777091751) (lf 15704391786) (lf 105015777091751) (lf 105015777091751)) (lf 5839167571) (lf 130857656139978)) (node (node (lf 12819112095) (lf 11274616839) (lf 12819112095) (lf 12819112095)) (lf 33539064504365) (lf 66526963769431) (lf 1728691))) (node (node (node (lf 1613957) (lf 3277079) (lf 1613957) (lf 1613957)) (node (lf 89464347790445215167578120) (lf 138548666662936) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 55531042054213) (lf 122610245099727)) (node (node (lf 12013707411) (lf 3195211) (lf 12013707411) (lf 12013707411)) (node (lf 11216124826914795126800) (lf 136352864600136) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 12175328513094859710530) (lf 128108608413863)) (node (node (lf 7969714099905612644488) (lf 3441023) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524279119897) (lf 14698569923) (lf 7584129069)) (node (node (lf 1335331) (lf 786439) (lf 1335331) (lf 1335331)) (lf 16980091061) (lf 136903762043093) (lf 8523833403))) (node (node (node (lf 7379454313395251101828) (lf 3522851) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 58826892337187) (lf 139649252048936) (lf 58826892337187) (lf 58826892337187)) (lf 8412670172896167501956) (lf 53332555735073)) (node (node (lf 99516071190675) (lf 3424599) (lf 99516071190675) (lf 99516071190675)) (node (lf 12550856883) (lf 126458199326806) (lf 12550856883) (lf 12550856883)) (lf 13758980293) (lf 66527500754985)) (node (node (lf 120409073901723) (lf 12214902838) (lf 120409073901723) (lf 120409073901723)) (lf 136901614280873) (lf 990910679573217428) (lf 69826438324271)) (node (node (lf 29139809902627) (lf 10200743953) (lf 29139809902627) (lf 29139809902627)) (lf 12819325103) (lf 104576584825608357357961242) (lf 17114710206))) (node (node (node (lf 1679533) (lf 3391797) (lf 1679533) (lf 1679533)) (node (lf 1053937981860438178) (lf 109963377180726) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 118211393167559) (lf 15772459235)) (node (node (lf 47832446984211) (lf 3457381) (lf 47832446984211) (lf 47832446984211)) (node (lf 846777897163571348) (lf 15704342624) (lf 846777897163571348) (lf 846777897163571348)) (lf 16040730831) (lf 136904835915945)) (node (node (lf 12684894365) (lf 15436128358) (lf 12684894365) (lf 12684894365)) (lf 94905178124557991190806554) (lf 119311441748119) (lf 7584211025)) (node (node (lf 8412526040113757855876) (lf 14630469649) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 12819341497) (lf 51133398294605) (lf 3195139)))) (node (node (node (node (lf 1335443) (lf 3162383) (lf 1335443) (lf 1335443)) (node (lf 127005338427555) (lf 100065759117336) (lf 127005338427555) (lf 127005338427555)) (lf 13624729795) (lf 53332690034767)) (node (node (lf 401425) (lf 3342661) (lf 401425) (lf 401425)) (node (lf 7449468967) (lf 12483166266) (lf 7449468967) (lf 7449468967)) (lf 128107132035269) (lf 57731273482279)) (node (node (lf 48932092846103) (lf 3408249) (lf 48932092846103) (lf 48932092846103)) (node (lf 828762948696850582) (lf 16643981424) (lf 828762948696850582) (lf 828762948696850582)) (lf 6107619411) (lf 1071985919098699946)) (node (node (lf 14966579355) (lf 12214255623) (lf 14966579355) (lf 14966579355)) (lf 11658900734476825231388) (lf 66526426882073) (lf 136904835801273))) (node (node (node (lf 319495) (lf 3473689) (lf 319495) (lf 319495)) (node (lf 101716168335525) (lf 102265856147496) (lf 101716168335525) (lf 101716168335525)) (lf 125907571876035) (lf 140202699612319)) (node (node (lf 12013756563) (lf 3359055) (lf 12013756563) (lf 12013756563)) (node (lf 797232803100295312) (lf 119860995244116) (lf 797232803100295312) (lf 797232803100295312)) (lf 120410282221763) (lf 1044962122311188646)) (node (node (lf 1269787) (lf 1106053) (lf 1269787) (lf 1269787)) (lf 101717107974297) (lf 46734814781461) (lf 1957999)) (node (node (lf 87650737709102135901454371) (lf 15435874311) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139100905971869) (lf 136903762043033) (lf 2072701))) (node (node (node (lf 237573) (lf 3260711) (lf 237573) (lf 237573)) (node (lf 58827831861283) (lf 116560312827956) (lf 58827831861283) (lf 58827831861283)) (lf 47834058006599) (lf 1859683)) (node (node (lf 117110136316053) (lf 3359067) (lf 117110136316053) (lf 117110136316053)) (node (lf 12550824083) (lf 138552827412566) (lf 12550824083) (lf 12550824083)) (lf 14832738501) (lf 62129454227497)) (node (node (lf 981886983952629915) (lf 13422862408) (lf 981886983952629915) (lf 981886983952629915)) (lf 16711622809) (lf 1761367) (lf 131407411994831)) (node (node (lf 55528357437477) (lf 12080021521) (lf 55528357437477) (lf 55528357437477)) (lf 12819292319) (lf 122610379350171) (lf 8523849849))) (node (node (node (lf 647185) (lf 3522869) (lf 647185) (lf 647185)) (node (lf 4094042157) (lf 12214599734) (lf 4094042157) (lf 4094042157)) (lf 127008023044291) (lf 15504007363)) (node (node (lf 100615582834835) (lf 3408231) (lf 100615582834835) (lf 100615582834835)) (node (lf 1499191) (lf 17046683744) (lf 1499191) (lf 1499191)) (lf 14966972615) (lf 128108474212521)) (node (node (lf 14832607389) (lf 1089648) (lf 14832607389) (lf 14832607389)) (lf 103916399648923) (lf 122609976533143) (lf 925777)) (node (node (lf 30239724216359) (lf 15301640209) (lf 30239724216359) (lf 30239724216359)) (lf 12819308705) (lf 68725987057749) (lf 3260675))))) (node (node (node (node (node (lf 286725) (lf 3449251) (lf 286725) (lf 286725)) (node (lf 56628540137507) (lf 15704662122) (lf 56628540137507) (lf 56628540137507)) (lf 104466222547104) (lf 139103053766861)) (node (node (lf 1433745) (lf 3506487) (lf 1433745) (lf 1433745)) (node (lf 12684992683) (lf 136351656640566) (lf 12684992683) (lf 12684992683)) (lf 8486466157489772093574) (lf 1876069)) (node (node (lf 118209782145171) (lf 3441003) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638307581975) (lf 138553766936676) (lf 34638307581975) (lf 34638307581975)) (lf 62128917192783) (lf 1925227)) (node (node (lf 6375612447) (lf 17046683653) (lf 6375612447) (lf 6375612447)) (lf 102816351084699) (lf 999917328870719638) (lf 1007667))) (node (node (node (lf 73733) (lf 3358995) (lf 73733) (lf 73733)) (node (lf 8486322024707362447494) (lf 119856968712216) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 8338874188302428700867) (lf 53332690001951)) (node (node (lf 1712273) (lf 3342663) (lf 1712273) (lf 1712273)) (node (lf 11745452199) (lf 117661166649416) (lf 11745452199) (lf 11745452199)) (lf 8560262138234951729288) (lf 108202919607636519910162470)) (node (node (lf 84628054252200188107194376) (lf 3539321) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 31339772813337) (lf 139654889193596) (lf 31339772813337) (lf 31339772813337)) (lf 14430150867) (lf 8389484645)) (node (node (lf 1318945) (lf 13422878792) (lf 1318945) (lf 1318945)) (lf 103916399665325) (lf 48933972287513) (lf 136904768684216))) (node (node (node (lf 1630343) (lf 3277083) (lf 1630343) (lf 1630343)) (node (lf 128104984289417) (lf 11275075624) (lf 128104984289417) (lf 128104984289417)) (lf 125907840344261) (lf 1144036915530088606)) (node (node (lf 46730922074131) (lf 3391829) (lf 46730922074131) (lf 46730922074131)) (node (lf 3557187603) (lf 14227996756) (lf 3557187603) (lf 3557187603)) (lf 129207314800843) (lf 66527500755045)) (node (node (lf 50031738707987) (lf 10200743941) (lf 50031738707987) (lf 50031738707987)) (lf 101717107875993) (lf 12544200349672429617172) (lf 69826572574823)) (node (node (lf 11476983971) (lf 1106032) (lf 11476983971) (lf 11476983971)) (lf 69823216705591) (lf 1117012018962530504) (lf 16980345020))) (node (node (node (lf 1417361) (lf 3522857) (lf 1417361) (lf 1417361)) (node (lf 102815948431523) (lf 126455917625396) (lf 102815948431523) (lf 102815948431523)) (lf 56630687948871) (lf 7181492323)) (node (node (lf 7822230220957885309060) (lf 3408225) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11363464596172608782356) (lf 128657491050586) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 6375989323) (lf 66528037642281)) (node (node (lf 4093878293) (lf 14630469637) (lf 4093878293) (lf 4093878293)) (lf 33539064422427) (lf 103366625961301253300994070) (lf 140203773452463)) (node (node (lf 125906229436579) (lf 12483436602) (lf 125906229436579) (lf 125906229436579)) (lf 105015911309471) (lf 999920078253801626) (lf 8523751521)))) (node (node (node (node (lf 9518817198302440767492) (lf 3383707) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88859811120682653817520134) (lf 16644186232) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 4765294659) (lf 1135028616763703500)) (node (node (lf 1695879) (lf 3440955) (lf 1695879) (lf 1695879)) (node (lf 846773498580123812) (lf 116560715481146) (lf 846773498580123812) (lf 846773498580123812)) (lf 99135164195684672269221896) (lf 128108474179749)) (node (node (lf 7896026202252887867526) (lf 3391859) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11437260579666835849238) (lf 136354877866086) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 114912858317001) (lf 131407411962059)) (node (node (lf 86441664369572614550798358) (lf 1187975) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 846779546229620890) (lf 66526426882133) (lf 1666398938913718322))) (node (node (node (lf 1122437) (lf 3162391) (lf 1122437) (lf 1122437)) (node (lf 57727649128487) (lf 128653061865496) (lf 57727649128487) (lf 57727649128487)) (lf 46734412128323) (lf 69825364451407)) (node (node (lf 82814444134824463330082835) (lf 3457353) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16040452263) (lf 126457259802696) (lf 16040452263) (lf 16040452263)) (lf 58829979623499) (lf 131407277777123)) (node (node (lf 101715094446217) (lf 3359103) (lf 101715094446217) (lf 101715094446217)) (lf 66524279136281) (lf 14698602707) (lf 8389484589)) (node (node (lf 10805829785) (lf 14362402902) (lf 10805829785) (lf 10805829785)) (lf 139100906021021) (lf 66526963769369) (lf 8389615675))) (node (node (node (lf 110512261243017) (lf 3211553) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560118009301034107016) (lf 11275206696) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 8412634141899923931268) (lf 6510338137)) (node (node (lf 46732801155093) (lf 3539285) (lf 46732801155093) (lf 46732801155093)) (node (lf 12550840499) (lf 119861129461846) (lf 12550840499) (lf 12550840499)) (lf 1679437) (lf 62129454243913)) (node (node (lf 102814874558611) (lf 12080021509) (lf 102814874558611) (lf 102814874558611)) (lf 12416622745) (lf 119311307415701) (lf 61030076833871)) (node (node (lf 15235113123) (lf 16912539772) (lf 15235113123) (lf 15235113123)) (lf 69823216672799) (lf 1794139) (lf 14093884496544365527102))) (node (node (node (lf 1679493) (lf 3178801) (lf 1679493) (lf 1679493)) (node (lf 129205167055019) (lf 138550545711156) (lf 129205167055019) (lf 129205167055019)) (lf 98531217821735768159698950) (lf 7181459491)) (node (node (lf 30238650343447) (lf 3342691) (lf 30238650343447) (lf 30238650343447)) (node (lf 101716973740197) (lf 139652607492186) (lf 101716973740197) (lf 101716973740197)) (lf 100949364644900102929465414) (lf 128108608659657)) (node (node (lf 12684861595) (lf 15301640197) (lf 12684861595) (lf 12684861595)) (lf 94905178124558541550665770) (lf 12617996332616565440534) (lf 1144045712696787118)) (node (node (lf 125906229502117) (lf 14228267092) (lf 125906229502117) (lf 125906229502117)) (lf 140200551833775) (lf 53332555817045) (lf 8121098337)))) (node (node (node (node (lf 1204359) (lf 3195149) (lf 1204359) (lf 1204359)) (node (lf 100617059377319) (lf 17046839422) (lf 100617059377319) (lf 100617059377319)) (lf 13624713411) (lf 1135028616360984732)) (node (node (lf 927837191354318982) (lf 3547567) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7449485359) (lf 125356808634426) (lf 7449485359) (lf 7449485359)) (lf 119310502125765) (lf 125909249589412)) (node (node (lf 31338296188951) (lf 3539315) (lf 31338296188951) (lf 31338296188951)) (node (lf 105015642742935) (lf 136355146301546) (lf 105015642742935) (lf 105015642742935)) (lf 6107603027) (lf 130857656139946)) (node (node (lf 14966595743) (lf 11275395112) (lf 14966595743) (lf 14966595743)) (lf 33539064504349) (lf 53332287348761) (lf 15168323762))) (node (node (node (lf 1105927) (lf 3375385) (lf 1105927) (lf 1105927)) (node (lf 89464347826474012186542088) (lf 139648178307096) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 55531042086981) (lf 140202699612375)) (node (node (lf 10403111059) (lf 3244363) (lf 10403111059) (lf 10403111059)) (node (lf 11879702701) (lf 138551887888456) (lf 11879702701) (lf 11879702701)) (lf 12175328519691929477186) (lf 131407143297191)) (node (node (lf 7969822186296669536392) (lf 57349) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524279021593) (lf 14698569875) (lf 8389533773)) (node (node (lf 2617548835) (lf 1106016) (lf 2617548835) (lf 2617548835)) (lf 16980091053) (lf 119311441764505) (lf 8255266907))) (node (node (node (lf 237585) (lf 3162407) (lf 237585) (lf 237585)) (node (lf 58827831877675) (lf 100067638165556) (lf 58827831877675) (lf 58827831877675)) (lf 1630279) (lf 6510321697)) (node (node (lf 117108257235091) (lf 3473751) (lf 117108257235091) (lf 117108257235091)) (node (lf 12282388643) (lf 128657222615126) (lf 12282388643) (lf 12282388643)) (lf 14832738507) (lf 57731273269289)) (node (node (lf 120409073868947) (lf 12482723845) (lf 120409073868947) (lf 120409073868947)) (lf 136901614280857) (lf 972894631594852500) (lf 69826438291535)) (node (node (lf 55528088969251) (lf 10201735192) (lf 55528088969251) (lf 55528088969251)) (lf 12819325087) (lf 104576584816600607743361050) (lf 17114579134))) (node (node (node (lf 918828892453732484) (lf 3424565) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1053944579064422562) (lf 116560447045686) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 127007486189767) (lf 15369789635)) (node (node (lf 47832447049751) (lf 3506533) (lf 47832447049751) (lf 47832447049751)) (node (lf 828761849185206420) (lf 917600) (lf 828761849185206420) (lf 828761849185206420)) (lf 13893198023) (lf 128108608430249)) (node (node (lf 14832378013) (lf 15704342533) (lf 14832378013) (lf 14832378013)) (lf 105016045559979) (lf 122610110881991) (lf 7584210993)) (node (node (lf 1368103) (lf 14630920282) (lf 1368103) (lf 1368103)) (lf 12819341489) (lf 68725718605909) (lf 3219847)))) (node (node (node (node (lf 1597587) (lf 3211535) (lf 1597587) (lf 1597587)) (node (lf 127005875298467) (lf 102264782405656) (lf 127005875298467) (lf 127005875298467)) (lf 14161600707) (lf 69825498701915)) (node (node (lf 663569) (lf 3162439) (lf 663569) (lf 663569)) (node (lf 11879702699) (lf 136351925076026) (lf 11879702699) (lf 11879702699)) (lf 128107668906181) (lf 57731273252903)) (node (node (lf 31338296188937) (lf 3424633) (lf 31338296188937) (lf 31338296188937)) (node (lf 855785096552431766) (lf 16912449648) (lf 855785096552431766) (lf 855785096552431766)) (lf 5839151171) (lf 7584178277)) (node (node (lf 12819095703) (lf 12214919222) (lf 12819095703) (lf 12819095703)) (lf 12685107381) (lf 53332287332425) (lf 16712007896))) (node (node (node (lf 581639) (lf 3490073) (lf 581639) (lf 581639)) (node (lf 128104447402149) (lf 109962437656616) (lf 128104447402149) (lf 128104447402149)) (lf 117111747289283) (lf 140202699579599)) (node (node (lf 14161240211) (lf 3178833) (lf 14161240211) (lf 14161240211)) (node (lf 1466419) (lf 14227865684) (lf 1466419) (lf 1466419)) (lf 129206375243971) (lf 1071984270166769830)) (node (node (lf 50029859676187) (lf 139269) (lf 50029859676187) (lf 50029859676187)) (lf 136901614297269) (lf 12544200349672429731908) (lf 62129856929895)) (node (node (lf 11208532131) (lf 15436144742) (lf 11208532131) (lf 11208532131)) (lf 9298010295745849426076) (lf 136903762026697) (lf 1024061))) (node (node (node (lf 368645) (lf 3375401) (lf 368645) (lf 368645)) (node (lf 10994520702001000833058) (lf 117659824472116) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 56630151028807) (lf 6913040483)) (node (node (lf 117110136348821) (lf 3391835) (lf 117110136348821) (lf 117110136348821)) (node (lf 6863008549520194945170) (lf 139652339056726) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1695823) (lf 66527500738633)) (node (node (lf 981886983952621714) (lf 14227767301) (lf 981886983952621714) (lf 981886983952621714)) (lf 136901614182553) (lf 48934106488855) (lf 131407411994799)) (node (node (lf 55528894308389) (lf 12080783412) (lf 55528894308389) (lf 55528894308389)) (lf 17114325175) (lf 121510733439179) (lf 8523849841))) (node (node (node (lf 647199) (lf 3359031) (lf 647199) (lf 647199)) (node (lf 401453) (lf 125356540198966) (lf 401453) (lf 401453)) (lf 127008023109831) (lf 15504007331)) (node (node (lf 118207768879251) (lf 3424615) (lf 118207768879251) (lf 118207768879251)) (node (lf 34638441930775) (lf 126459138850916) (lf 34638441930775) (lf 34638441930775)) (lf 16040714439) (lf 136904835670185)) (node (node (lf 8117414157133615939732) (lf 16643981317) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103916399583387) (lf 999917878962176198) (lf 925745)) (node (node (lf 56628003282983) (lf 15302008932) (lf 56628003282983) (lf 56628003282983)) (lf 12819243169) (lf 53332555767837) (lf 3285391))))) (node (node (node (node (node (lf 548869) (lf 3482023) (lf 548869) (lf 548869)) (node (lf 56628540203047) (lf 917521) (lf 56628540203047) (lf 56628540203047)) (lf 104465954111648) (lf 139103053766813)) (node (node (lf 1695889) (lf 3522871) (lf 1695889) (lf 1695889)) (node (lf 11879686309) (lf 138550679928886) (lf 11879686309) (lf 11879686309)) (lf 8486466157489704943750) (lf 13134550210374361710628)) (node (node (lf 118209782210711) (lf 3285391) (lf 118209782210711) (lf 118209782210711)) (node (lf 11437260579666835947558) (lf 139653278580836) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 62128917192777) (lf 7449960491)) (node (node (lf 2080595991) (lf 17046741118) (lf 2080595991) (lf 2080595991)) (lf 855787295844221098) (lf 1777753) (lf 811091))) (node (node (node (lf 172037) (lf 3490067) (lf 172037) (lf 172037)) (node (lf 8486322024707295297670) (lf 10201333784) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1613893) (lf 52232909938767)) (node (node (lf 1812111379) (lf 3375433) (lf 1812111379) (lf 1812111379)) (node (lf 12819226795) (lf 119860189937736) (lf 12819226795) (lf 12819226795)) (lf 8560262142083443769480) (lf 13208337187768711561254)) (node (node (lf 119307817394327) (lf 3187075) (lf 119307817394327) (lf 119307817394327)) (lf 66524279136309) (lf 14698586323) (lf 7181475917)) (node (node (lf 53328528793625) (lf 14227767303) (lf 53328528793625) (lf 53328528793625)) (lf 103916399665309) (lf 66526426865689) (lf 8523849851))) (node (node (node (lf 40134926082057) (lf 3440925) (lf 40134926082057) (lf 40134926082057)) (node (lf 6789194545579406164104) (lf 125355600674856) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 125908377215173) (lf 1144036915530023070)) (node (node (lf 46732801122323) (lf 3424597) (lf 46732801122323) (lf 46732801122323)) (node (lf 3959873587) (lf 136353669906516) (lf 3959873587) (lf 3959873587)) (lf 129207314768067) (lf 57731273498697)) (node (node (lf 10404224882845128286226) (lf 10201636888) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136901614297257) (lf 121510599237843) (lf 62129856897103)) (node (node (lf 12013854883) (lf 16643981319) (lf 12013854883) (lf 12013854883)) (lf 69823216705583) (lf 977398781112287384) (lf 16980345020))) (node (node (node (lf 1679505) (lf 3162411) (lf 1679505) (lf 1679505)) (node (lf 129204227498147) (lf 128654940913716) (lf 129204227498147) (lf 129204227498147)) (lf 98530627489893313900199942) (lf 6913024067)) (node (node (lf 1237015) (lf 3440993) (lf 1237015) (lf 1237015)) (node (lf 11363446580124630417428) (lf 14630649946) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 7449731147) (lf 62129453998121)) (node (node (lf 85837127663781805736280084) (lf 14630821978) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 67624193450011) (lf 12617996333166656897046) (lf 1144045712696983758)) (node (node (lf 99517413531813) (lf 13422362641) (lf 99517413531813) (lf 99517413531813)) (lf 140200551866551) (lf 990912328639266970) (lf 8389599345)))) (node (node (node (node (lf 1204357) (lf 3178761) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 16912449553) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 5033730115) (lf 995415378645057692)) (node (node (lf 1433759) (lf 3178813) (lf 1433759) (lf 1433759)) (node (lf 1433647) (lf 117660227125306) (lf 1433647) (lf 1433647)) (lf 99135754527523827993837576) (lf 127558718603460)) (node (node (lf 7896026205551489900678) (lf 3424627) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11437260579116744491030) (lf 138553901154406) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 114912791199888) (lf 131407411962027)) (node (node (lf 10805829787) (lf 10200743943) (lf 10805829787) (lf 10805829787)) (lf 855786745484361882) (lf 48934106603545) (lf 1859795))) (node (node (node (lf 1220741) (lf 3211543) (lf 1220741) (lf 1220741)) (node (lf 89462576903014139050622984) (lf 10201464856) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 55531042021443) (lf 69825364451359)) (node (node (lf 10134659219) (lf 3490121) (lf 10134659219) (lf 10134659219)) (node (lf 16040583343) (lf 128656283091016) (lf 16040583343) (lf 16040583343)) (lf 58829979639883) (lf 131407277777095)) (node (node (lf 119309428007061) (lf 3383707) (lf 119309428007061) (lf 119309428007061)) (lf 31339638497305) (lf 14430134467) (lf 8389533797)) (node (node (lf 10805813401) (lf 14630469639) (lf 10805813401) (lf 10805813401)) (lf 12685058221) (lf 66526426767385) (lf 8523833451))) (node (node (node (lf 6198790635083801870468) (lf 3277089) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1400875) (lf 136350717116456) (lf 1400875) (lf 1400875)) (lf 8412670170696942895236) (lf 6510338129)) (node (node (lf 46732801187861) (lf 3359063) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148170915) (lf 14362083414) (lf 12148170915) (lf 12148170915)) (lf 5167996997) (lf 62129454243881)) (node (node (lf 120409073885339) (lf 12080685108) (lf 120409073885339) (lf 120409073885339)) (lf 16711622837) (lf 121510330671253) (lf 61030076833839)) (node (node (lf 8338730055520019054755) (lf 17046683655) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 11732696719070832476190) (lf 52232909840411) (lf 140203773386943))) (node (node (node (lf 1417373) (lf 3260721) (lf 1417373) (lf 1417373)) (node (lf 129205167022243) (lf 139650057355316) (lf 129205167022243) (lf 129205167022243)) (lf 118210990497987) (lf 106993846205060452603936802)) (node (node (lf 47830836387863) (lf 3375461) (lf 47830836387863) (lf 47830836387863)) (node (lf 103916265447589) (lf 15301640288) (lf 103916265447589) (lf 103916265447589)) (lf 14027448519) (lf 128108608659625)) (node (node (lf 14832345243) (lf 15301910628) (lf 14832345243) (lf 14832345243)) (lf 94905178124558541550665754) (lf 122610110882003) (lf 1144045712428351662)) (node (node (lf 6641602578041397330052) (lf 14362001425) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 140200551833759) (lf 68725987057755) (lf 3162371)))) (node (node (node (node (lf 1335431) (lf 3244301) (lf 1335431) (lf 1335431)) (node (lf 127005338443943) (lf 92369177608216) (lf 127005338443943) (lf 127005338443943)) (lf 14161584323) (lf 1826911)) (node (node (lf 139273) (lf 3178821) (lf 139273) (lf 139273)) (node (lf 3154468903) (lf 126456320278586) (lf 3154468903) (lf 3154468903)) (lf 128106595147973) (lf 127558718357668)) (node (node (lf 48930482233367) (lf 3252619) (lf 48930482233367) (lf 48930482233367)) (node (lf 855785096552530086) (lf 138554169589866) (lf 855785096552530086) (lf 855785096552530086)) (lf 5704933443) (lf 130857655943338)) (node (node (lf 10671579287) (lf 12080021511) (lf 10671579287) (lf 10671579287)) (lf 68723570860085) (lf 66526426882121) (lf 2039929))) (node (node (node (lf 73735) (lf 3408153) (lf 73735) (lf 73735)) (node (lf 89464347826477860678582280) (lf 98967321215016) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 97926681079912863791333380) (lf 122610245099679)) (node (node (lf 12013723795) (lf 3260747) (lf 12013723795) (lf 12013723795)) (node (lf 11879702697) (lf 139651399532616) (lf 11879702697) (lf 11879702697)) (lf 120410416455883) (lf 1071984270166999238)) (node (node (lf 7969822190145161576584) (lf 1105925) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12416639157) (lf 8043744303020015894674) (lf 8389533741)) (node (node (lf 6644080675) (lf 15301640199) (lf 6644080675) (lf 6644080675)) (lf 16980091037) (lf 136903762043081) (lf 8255266875))) (node (node (node (lf 368657) (lf 3211559) (lf 368657) (lf 368657)) (node (lf 58827026554915) (lf 102266661453876) (lf 58827026554915) (lf 58827026554915)) (lf 47833655337027) (lf 6510223393)) (node (node (lf 117110136283283) (lf 3490135) (lf 117110136283283) (lf 117110136283283)) (node (lf 12282388627) (lf 14362214486) (lf 12282388627) (lf 12282388627)) (lf 14027432133) (lf 66528037642341)) (node (node (lf 837756402579759250) (lf 12483338298) (lf 837756402579759250) (lf 837756402579759250)) (lf 12416524441) (lf 990909030104334484) (lf 69826438291503)) (node (node (lf 55528894275619) (lf 11274616849) (lf 55528894275619) (lf 55528894275619)) (lf 17114325179) (lf 122610379350227) (lf 140203706269886))) (node (node (node (lf 253969) (lf 3473717) (lf 253969) (lf 253969)) (node (lf 1417261) (lf 117659958689846) (lf 1417261) (lf 1417261)) (lf 127008023060679) (lf 15369789603)) (node (node (lf 84022336846697872777953286) (lf 3539301) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 846776247694688404) (lf 16643981408) (lf 846776247694688404) (lf 846776247694688404)) (lf 14966972619) (lf 136904835899593)) (node (node (lf 12684861589) (lf 15704563818) (lf 12684861589) (lf 12684861589)) (lf 105016045559963) (lf 122610110881943) (lf 62129856913457)) (node (node (lf 30239321546787) (lf 786449) (lf 30239321546787) (lf 30239321546787)) (lf 12819341473) (lf 51133398294557) (lf 3227907)))) (node (node (node (node (lf 1597603) (lf 3244303) (lf 1597603) (lf 1597603)) (node (lf 127005875364007) (lf 109961363914776) (lf 127005875364007) (lf 127005875364007)) (lf 15235342531) (lf 53332690034719)) (node (node (lf 1187977) (lf 3211591) (lf 1187977) (lf 1187977)) (node (lf 11879702695) (lf 138550948364346) (lf 11879702695) (lf 11879702695)) (lf 128106595131529) (lf 61029808365607)) (node (node (lf 84628054252200188107210772) (lf 3449251) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 855784546461073558) (lf 17046683760) (lf 855784546461073558) (lf 855784546461073558)) (lf 5839151123) (lf 8389533803)) (node (node (lf 14966579351) (lf 12482723847) (lf 14966579351) (lf 14966579351)) (lf 12685107373) (lf 66526963769429) (lf 16712007864))) (node (node (node (lf 1122439) (lf 3522841) (lf 1122439) (lf 1122439)) (node (lf 128104984289447) (lf 116559507521576) (lf 128104984289447) (lf 128104984289447)) (lf 125907840311491) (lf 140202699579551)) (node (node (lf 7748434236364146507923) (lf 3211601) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691421747) (lf 125358553464916) (lf 3691421747) (lf 3691421747)) (lf 129207314784459) (lf 1071983720075411622)) (node (node (lf 50029725442067) (lf 1187845) (lf 50029725442067) (lf 50029725442067)) (lf 12416639145) (lf 12544200349672429731860) (lf 69826572574827)) (node (node (lf 11476967587) (lf 15704342535) (lf 11476967587) (lf 11476967587)) (lf 1564735) (lf 119311307448473) (lf 2072796))) (node (node (node (lf 630789) (lf 3408169) (lf 630789) (lf 630789)) (node (lf 10994736874783114616866) (lf 119858847760436) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 56630687899719) (lf 7181475939)) (node (node (lf 6641530511650192507012) (lf 3440987) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1482805) (lf 14630518874) (lf 1482805) (lf 1482805)) (lf 5436465227) (lf 66527500738601)) (node (node (lf 1286173) (lf 14228168788) (lf 1286173) (lf 1286173)) (lf 1531963) (lf 52232641470487) (lf 140203773485263)) (node (node (lf 55528894341157) (lf 12214255633) (lf 55528894341157) (lf 55528894341157)) (lf 17114325167) (lf 122610245001371) (lf 8523849825))) (node (node (node (lf 647215) (lf 3408183) (lf 647215) (lf 647215)) (node (lf 368677) (lf 126456051843126) (lf 368677) (lf 368677)) (lf 7896134315035445444742) (lf 15772442819)) (node (node (lf 100615985504407) (lf 3457383) (lf 100615985504407) (lf 100615985504407)) (node (lf 31339772698647) (lf 128658162139236) (lf 31339772698647) (lf 31339772698647)) (lf 16040845519) (lf 1117020816129425576)) (node (node (lf 1302559) (lf 16644087928) (lf 1302559) (lf 1302559)) (lf 105015911276715) (lf 999917878962176150) (lf 7583965233)) (node (node (lf 56628540153895) (lf 15435874321) (lf 56628540153895) (lf 56628540153895)) (lf 855787295642878112) (lf 121510733455565) (lf 3326211))))) (node (node (node (node (node (lf 548883) (lf 3514795) (lf 548883) (lf 548883)) (node (lf 88858040197222780681601030) (lf 1187952) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 103366442483872) (lf 139103053717709)) (node (node (lf 1302663) (lf 3359035) (lf 1302663) (lf 1302663)) (node (lf 12685025453) (lf 139650191573046) (lf 12685025453) (lf 12685025453)) (lf 1646665) (lf 128108474425541)) (node (node (lf 6715326495144419672198) (lf 3482023) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11437260579666835947542) (lf 128658296356966) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 101553901283135817486237712) (lf 61030076801099)) (node (node (lf 4228112411) (lf 139271) (lf 4228112411) (lf 4228112411)) (lf 855787295844221082) (lf 53332287348821) (lf 811059))) (node (node (node (lf 303109) (lf 3178773) (lf 303109) (lf 303109)) (node (lf 1384489) (lf 125354526933016) (lf 1384489) (lf 1384489)) (lf 46734143692867) (lf 69825364451415)) (node (node (lf 1812127763) (lf 3408201) (lf 1812127763) (lf 1812127763)) (node (lf 16040452267) (lf 13422559304) (lf 16040452267) (lf 16040452267)) (lf 8560262142083443753096) (lf 13208364209916567142438)) (node (node (lf 101715094462601) (lf 3219847) (lf 101715094462601) (lf 101715094462601)) (lf 31339772715033) (lf 14295916739) (lf 7181475885)) (node (node (lf 10625473221738958618640) (lf 14228185172) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 139100906021045) (lf 66526963769417) (lf 8389615723))) (node (node (node (lf 79791760533807327459983364) (lf 3440927) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8560118005452542083208) (lf 126455112319016) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 125908377247941) (lf 1144036915261587614)) (node (node (lf 29139004497941) (lf 3473749) (lf 29139004497941) (lf 29139004497941)) (node (lf 3691405347) (lf 138552693194836) (lf 3691405347) (lf 3691405347)) (lf 981897982156300482) (lf 57731273498665)) (node (node (lf 10404368998033204142098) (lf 11274616837) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136901614297241) (lf 121510330785941) (lf 62129856897071)) (node (node (lf 15235080355) (lf 16644104312) (lf 15235080355) (lf 15235080355)) (lf 69823216705567) (lf 1117012018962530456) (lf 16980345020))) (node (node (node (lf 1286277) (lf 3195179) (lf 1286277) (lf 1286277)) (node (lf 129205167038635) (lf 12080513076) (lf 129205167038635) (lf 129205167038635)) (lf 98531217785703672605851654) (lf 6913024035)) (node (node (lf 30238247673875) (lf 3490145) (lf 30238247673875) (lf 30238247673875)) (node (lf 11363464594523139899412) (lf 136354072559706) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 6375989319) (lf 66527500509225)) (node (node (lf 10805813403) (lf 786437) (lf 10805813403) (lf 10805813403)) (lf 32439015923739) (lf 12617969311018801217558) (lf 1144045712696983726)) (node (node (lf 125905692598437) (lf 13422960712) (lf 125905692598437) (lf 125905692598437)) (lf 140200551866543) (lf 999919527894007962) (lf 8389599329)))) (node (node (node (node (lf 1335429) (lf 3227913) (lf 1335429) (lf 1335429)) (node (lf 100616656707747) (lf 16912621692) (lf 100616656707747) (lf 100616656707747)) (lf 5033746499) (lf 1135028616763703452)) (node (node (lf 1695903) (lf 3277119) (lf 1695903) (lf 1695903)) (node (lf 3288719399) (lf 119859250413626) (lf 3288719399) (lf 3288719399)) (lf 99135754527527676485877768) (lf 127558718603428)) (node (node (lf 7896026205551422750854) (lf 3473779) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101717107957927) (lf 139653412798566) (lf 101717107957927) (lf 101717107957927)) (lf 1728595) (lf 131407411765419)) (node (node (lf 10805829783) (lf 10201653272) (lf 10805829783) (lf 10805829783)) (lf 1548349) (lf 53332287348809) (lf 1859763))) (node (node (node (lf 1351813) (lf 3227927) (lf 1351813) (lf 1351813)) (node (lf 89464347826477860678582308) (lf 136349643374616) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 46734412161093) (lf 69825364418591)) (node (node (lf 10403094675) (lf 3539273) (lf 10403094675) (lf 10403094675)) (node (lf 1450033) (lf 13422690376) (lf 1450033) (lf 1450033)) (lf 58829979607107) (lf 131407277777063)) (node (node (lf 6789122479188201341064) (lf 3408255) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524279119913) (lf 14430134419) (lf 7584129101)) (node (node (lf 725166411895472272) (lf 14630838362) (lf 725166411895472272) (lf 725166411895472272)) (lf 12685058205) (lf 119311441764553) (lf 8523833435))) (node (node (node (lf 7379382255801213173892) (lf 3424547) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 25841543503907) (lf 138549740404776) (lf 25841543503907) (lf 25841543503907)) (lf 8412670172895966150788) (lf 6510338081)) (node (node (lf 83417800140907063963435012) (lf 3408215) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12148170899) (lf 125358687682646) (lf 12148170899) (lf 12148170899)) (lf 630859) (lf 66527500755017)) (node (node (lf 102815008776339) (lf 12214255621) (lf 102815008776339) (lf 102815008776339)) (lf 101716973658265) (lf 990910679573217476) (lf 69826438324303)) (node (node (lf 1351717) (lf 17046757502) (lf 1351717) (lf 1351717)) (lf 12819325111) (lf 104576584825608357357961290) (lf 17114710238))) (node (node (node (lf 1679517) (lf 3375413) (lf 1679517) (lf 1679517)) (node (lf 837765199746654370) (lf 102266795671606) (lf 837765199746654370) (lf 837765199746654370)) (lf 127007083520195) (lf 15504023779)) (node (node (lf 47832447000599) (lf 3391845) (lf 47832447000599) (lf 47832447000599)) (node (lf 846777897163571364) (lf 15435874400) (lf 846777897163571364) (lf 846777897163571364)) (lf 14966989007) (lf 136904835915977)) (node (node (lf 10805813397) (lf 15435874309) (lf 10805813397) (lf 10805813397)) (lf 94905178115550791936065562) (lf 119311441748167) (lf 925807)) (node (node (lf 8412490009117514285188) (lf 14362484822) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 9371806279240076607646) (lf 53332555816989) (lf 3187075)))) (node (node (node (node (lf 1597575) (lf 3326221) (lf 1597575) (lf 1597575)) (node (lf 127005875314855) (lf 98966247473176) (lf 127005875314855) (lf 127005875314855)) (lf 15235326147) (lf 53332690034775)) (node (node (lf 270353) (lf 3195205) (lf 270353) (lf 270353)) (node (lf 4228243495) (lf 128655343566906) (lf 4228243495) (lf 4228243495)) (lf 128107668906183) (lf 1892455)) (node (node (lf 31337759301641) (lf 3375481) (lf 31337759301641) (lf 31337759301641)) (node (lf 855785096552530070) (lf 139653681234026) (lf 855785096552530070) (lf 855785096552530070)) (lf 5704933395) (lf 129207784521898)) (node (node (lf 12819095707) (lf 12080701492) (lf 12819095707) (lf 12819095707)) (lf 11658900734477227884572) (lf 48934106505241) (lf 1693419987324829752))) (node (node (node (lf 188423) (lf 3424537) (lf 188423) (lf 188423)) (node (lf 89464347826477860678565896) (lf 100066832859176) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 117111478853827) (lf 140202699612367)) (node (node (lf 14161207443) (lf 3342667) (lf 14161207443) (lf 14161207443)) (node (lf 11879686313) (lf 117661971955796) (lf 11879686313) (lf 11879686313)) (lf 129206509478091) (lf 1071984270166999206)) (node (node (lf 7969822190145161560200) (lf 1089543) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101717107974313) (lf 1744981) (lf 8389435469)) (node (node (lf 3422871587) (lf 15301927012) (lf 3422871587) (lf 3422871587)) (lf 139100905971885) (lf 119311441666201) (lf 8255135803))) (node (node (node (lf 630801) (lf 3227943) (lf 630801) (lf 630801)) (node (lf 58827831894059) (lf 109963242962996) (lf 58827831894059) (lf 58827831894059)) (lf 56629748359235) (lf 106389051217826615441096736)) (node (node (lf 117108525703317) (lf 3539287) (lf 117108525703317) (lf 117108525703317)) (node (lf 12550824099) (lf 136353804124246) (lf 12550824099) (lf 12550824099)) (lf 14832771277) (lf 62129454227529)) (node (node (lf 981871590655615122) (lf 13422362629) (lf 981871590655615122) (lf 981871590655615122)) (lf 16711622825) (lf 990910679573102740) (lf 140203773485287)) (node (node (lf 29140078370853) (lf 11275477032) (lf 29140078370853) (lf 29140078370853)) (lf 12819292335) (lf 122610379350219) (lf 140203706269886))) (node (node (node (lf 385041) (lf 3506485) (lf 385041) (lf 385041)) (node (lf 4094009387) (lf 119858981978166) (lf 4094009387) (lf 4094009387)) (lf 127007486173379) (lf 15772475619)) (node (node (lf 84023517546408279781031942) (lf 3359079) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 846777897163456660) (lf 16912449632) (lf 846777897163456660) (lf 846777897163456660)) (lf 16040714443) (lf 136904835899561)) (node (node (lf 14832345237) (lf 917509) (lf 14832345237) (lf 14832345237)) (lf 103916399648939) (lf 122609976631447) (lf 7584211025)) (node (node (lf 56627600613411) (lf 1187936) (lf 56627600613411) (lf 56627600613411)) (lf 12819308721) (lf 53332555767885) (lf 3252619)))) (node (node (node (node (lf 873787397950718084) (lf 3260687) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6715398561535624495238) (lf 116558433779736) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 14161633475) (lf 53332690001999)) (node (node (lf 1319057) (lf 3227975) (lf 1319057) (lf 1319057)) (node (lf 12819243183) (lf 139650460008506) (lf 12819243183) (lf 12819243183)) (lf 7969930299079227113608) (lf 13208364209916567371846)) (node (node (lf 84628054252196339615170568) (lf 3473785) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1515577) (lf 138555109113976) (lf 1515577) (lf 1515577)) (lf 6107586627) (lf 7584178253)) (node (node (lf 14966841503) (lf 12483354682) (lf 14966841503) (lf 14966841503)) (lf 12685107357) (lf 53332287332377) (lf 16711876792))) (node (node (node (lf 1237127) (lf 3162395) (lf 1237127) (lf 1237127)) (node (lf 128105521160359) (lf 117659019165736) (lf 128105521160359) (lf 128105521160359)) (lf 125908377182403) (lf 1144036915530088654)) (node (node (lf 1220629) (lf 3342673) (lf 1220629) (lf 1220629)) (node (lf 3959857203) (lf 126458065109076) (lf 3959857203) (lf 3959857203)) (lf 120410416439491) (lf 1908841)) (node (node (lf 50031738724379) (lf 1089553) (lf 50031738724379) (lf 50031738724379)) (lf 12416639129) (lf 12544182333624451366932) (lf 62129856929871)) (node (node (lf 12013838499) (lf 15704580202) (lf 12013838499) (lf 12013838499)) (lf 34638576148527) (lf 136903762026649) (lf 2072764))) (node (node (node (lf 9887797121271134814212) (lf 3457321) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 102816082665643) (lf 12080382004) (lf 102816082665643) (lf 102816082665643)) (lf 47834057990211) (lf 6778806339)) (node (node (lf 7822122132367603810436) (lf 3490139) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 93089501971846011145191444) (lf 125358956118106) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 5436465223) (lf 57731139051561)) (node (node (lf 2214830107) (lf 14362001413) (lf 2214830107) (lf 2214830107)) (lf 34638710399003) (lf 47834326425623) (lf 140203773485231)) (node (node (lf 125905424130211) (lf 12215001142) (lf 125905424130211) (lf 125905424130211)) (lf 17114325151) (lf 999920078253867210) (lf 8523817073))) (node (node (node (lf 9961593105864873607174) (lf 3424567) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 11879686315) (lf 128655075131446) (lf 11879686315) (lf 11879686315)) (lf 8486430125394151096454) (lf 15772442787)) (node (node (lf 118208171548823) (lf 3506535) (lf 118208171548823) (lf 118208171548823)) (node (lf 34638307680279) (lf 15301738596) (lf 34638307680279) (lf 34638307680279)) (lf 8781650092566125297862) (lf 1049465172316979368)) (node (node (lf 2214846487) (lf 16912449541) (lf 2214846487) (lf 2214846487)) (lf 105015911276699) (lf 972895731106496662) (lf 1007715)) (node (node (lf 30239724199971) (lf 15436226662) (lf 30239724199971) (lf 30239724199971)) (lf 104466222612656) (lf 139103053766869) (lf 3350935))))))
set_option maxRecDepth 524288 in
private def p2192452 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25ec5e3894b05be21bc43888771016200440388f7114e23243bd8bd190da255a3bdc5b50ef6114c34f477b805200945e5857f12b6143c29f446980b20614000829504b60d9c1b18869028e08ac0f981150226039449d893301de07f43bd897b1772252c2348bcf80fe2f0440c4bcd8a2614fa5e5c5230b5e15fa234c29500b6000c234825d10ca2f063f78bbc88d303bc0fe822b022a044c5e087ef113611a45e4c957178721b439fc8ab09d7201448f879688d312b40028933090e11a45e1873f09d62f1640589170f2d140e4b5866f0dd61ae2275c8b909d6259c28189768e7f1cfc4bb4bc38c32259a5dcc027004a0b7c3cb8b9910e11dee4af896f055e096c1b4836306ce068c02d8059127600a40138025004600144998bb712ae1dec03f8819103a1fbc3fb884910d6227c235848d114e200443882df178a252a3bdc2af0346016c02c893b004e0094001886d114e200443882df12961dec12e8865069a1fbc424886b03522f0c158486d8052008c5dc477b895a016449d802900460d343bd886d0ff621340d485010c321244452880b11b2194c3cf85cf0b62144c4ad4bbb8762101a3bdc05b12761dec158486984560a5402d893b000624cc41f884110861fbc3f987fb103620b442a886900fe09745dd8bc112952f1e164833b06312f06435884917820abc0d1805b00b224ec5e2c1a905620d345e1c7e9080e0ec44bf4bc1977a25ea5dfc3b10f7d2ef6435884900b6016449d81a90fd60ac25ddc1f3022a044c0728029004e009401182df10de21c4405880111ee229c48c8bb501de07f44af896f0f2e25ec5db89571773123426f8490976f11d437785b50d721e342bf4b4388ea1bbc2da8b42976b000c000893301ee083423186630e961a7a12dc05b00b2000c000814504b6210c482886897670afc1ca82e097630af419081fd05ca1a945d7c86f175b24b447b4bab89b201ca5d4c4310d092e9e3d985130f152e9629185b10af92e7e27d8b9e974709b438c4ba184221bc435c4b9f855a024a5c8c4c504da007a5b8c73b15dd0e2e5c8838b15e21e9c5b84b9d8cea1e4a5cdc8ef173324a448c4b4f81e603c45a74b97944a032c52f4b9591022e4e48388fc97230e2c57887a715ee1ecc56e860313ee25a43028073171b0ea43df4b7789ee1f3a5b6c0b50f250e2e5c68af707162db413389f712d22ddc1d58073171f134c3de4b7796ee2e365b6838b04d609b413389f7136625a43d287a915f22b7426284c3097a2dac00f809300e62e340a982d907d205e41c34b8d96da0e2c135826d13ee26cc4b487a50f522be456e84c51706007c5c5c1530bc12e2640288f0970f03bc1834b8583fa0c125bfc45d144a17045534b798aca14f45b7cb7f11992db64b489b3071609b45b68b6b15ba1ea45b78af696db0e2c135826713ee26cc4b48b6d16f22be43d287af15ee2b740a88153029a024c5ae80730e22180c27e85de96f32db44fb89b312d22dbc57b87a915ba05440a98b6916ba1c425b7cb6f0f7d2db65b78b6d0bce2de25b6cb6f071609ac136826716f227dc4d989690bca2e0c57c87a515ee2db4302807296df0e2c135826d13ee26cc4b4837b16de2be41d08af70f522b745b585e7170718e431b8092970319dc3c94b7f901623025bec6930d1a1bdc0f64b758d7e1e6a5b7c38b06f609b413389f7136625a43d287af15ee2b741d5807316db180c2f28b6b8a6614c400f438b93ee25a45b68b750f1a1e3c1c58b6f16d62be43d287af15ee2b741d583a90bca2dee301807296d72dbc5b68b750f1e0e344fb89b307d22daa5b7cb6d16ea1e3c1c5838d13ee26cc4b48b6f15f20fa41f38093096e130c5bd4b75936627dc5ba8af916fa2da43894b7d96ea2be45b689b312d20fa41c4838d05ae0b6400f871713ee25a426284bb16f72b743d48af707560ea40394b7596da26cc4b487af15ba1c5c2628b6f07162dce16b82d9003d2dbe3d28af707562dba5b6c9f7136625a45ba816b16e605440a98b5d0e262da457c8b6f16d92dce5b98b7596ea054c5bccadd0f522dde3df8af696eb25a44d98b7505ae0dfc00f8b5f15ba2ddc3d781990fa62be25bac96913662d741c28b750e252dde56e81570f5205b43e08af696eb065c4fb89b3055a024c27b8b6c96e72b743d48af716da27dc4b4816b075201cc2698add0f522dc63de8af696df27dc4b487a50f5e2bdc56e83a9097a01ca5b6c9f7136625a438b87150cfa19fc00f8153029e2b743d78b6915f12dae38a8b698ebe1d740494b679036204e02f87f310252d9639d86a096c71c6c5784b618fde03143f6c7ed00152d7e33e84c50e2d2d7633e867f003d2d6e005805f0fda24944084b59924a1fb25abc92d10f52d5626186370bbd2d4e165839b070d2cee3c78b3a96a310c45534b4f840608145a6c00b00fe1fc4493881a9697206c03f4b498e5a2bca5a3c909125a245a5a2c41708261c425a1c4a5094613542864b418a5a14bc00f4b3f84221ae259ec1010afd2cee10b86b896730b8459bc1cf0d252cd621f8692966710fc2a94b31888a1a32597c0d90aa52cb6231861f0a0613aa595cb2b159a169c5514b2b8b2216545534b2996522c0458586c116312ca65948afb0d922bfa594c6c30daa2c22593cb2716522adc2c88aba965316742c58acc964f2b1456b858715e92c960aa800d00e5) (ReplayFast.packedGroup 6 0x4499820d12a6051442087f310360e6412d896f0f2e08145dc8919123e01fc4b58801100a21c445582e510da252c4ab834907362e9a1ccc1f3127624cc4328b9b00fe08144b7420d92be251c0f9893d126a009c0128021041a0e6412d896f0f2e245c48c880b1002221c438836b05ca0e3c4a58349177225ac0f48ba7009e091a5dcc65b16592e9e49a802103d20bbc3c782cf059a1a4421c801e84b700a4011825b12ae1e5c48f88051156123422986b90cb219bc596896a8733251c0f9805b00b224ec0148027004a008c4998865173625bc102807f10321fbc424888d03521e5c48b8919123e202c4008805110e21c4455836b05ca0e645d38957176b12442828976974f1be44bb872d12d52e6e014802304b6255c4bb8797123e20144558363892214144b3420d92be016449d8933052a0d8c106807f116a2062596c029004e1a145cd8796841b2f1410648b98c66160a106cbb912960a5402c893b117208343f7884903522efc3f3897e9173016449d80031266082442988b58fde21240d488a18fd625da432c8a112de00a401387971232247c400880511de22ac43689570df225ac12ec65b0d09083602d80590006000441f8865028e083412e48a184b62f22106c74b0cc623dc484869f08a6116c4ab8bcb174e256a03ec07d0d7e0834077894f17ce1fec4bd48698f7e25fa42cc935004220c616a82d3003d0a3e48a8856841b01f435f81f312be08344bd828f129e1fee1a0879c8d331b4c5f48956851f07cc106897b01ca07f45eb896e8457140c3ce420d8da221a44b7407d845607cc08a8113030a0394013802300fa03bc4a7820d12f60a3c11b885d100221c434c895305a20d0418c4699978e13ae44f894a85bf0afc172428f929e07cc02c893b000224cc14784eb05be01fc40d87f3108218960a287b7028d13ae0f9894f0d320a3c5e3894b00b224ec000893305be01fc40d87f31082051415f855d17b60dac259c80b110d0b7e26d893d126a0d0418d83d907ae024a106c1150226009c01184eb051e01f407781150226061449d8933179e06141068bc5051e061402e805b00b224ec00280011172233447b8bdd028e20fc42088430fde1fcc3fd884910d620b442a88b503520ac45da874509662cb2106c28f000624cc1068bc110a501f611581f3022a044c0c280e500b2009c011800112660b7c4a780f7105620b441887ef0fe61fec4208859114205140a387b700fa25ec5e3894b113e21c4400885d0c4a08da44fc2bf10cf009c01282e48ef70d043cf462583e62f1c4a582bf0aba2f6c40586250d330ef41a0831a8abb0abc0d1855c8c4b0abc0d1888706d615761c78341080d01f6013802300fa07ec5de84eb846e11ae275885e80fb257c0f98029004e008c0028003126625bc106825b00fa0a3c4ab846b046e0d9e246836910c10b7e4af822b03e60454089818501ca24ec0148023000a24cc180830303fa07e44b7886706ce25ec5db895705be1dfc3c0855d1002229c3bd455d8052009c0128871118623bc172853f0d0a252c4ad896b0b621ba41a687a085bf0abc0d18059127600a4013802500460014000893305be01fc40d881d0fe61fdc420889f028a11ac24688a5114e202c400888710e215741b542df855e068c013802510da2294453880b1002221c438862506d60b7c4a9894b07360d342034625855e068c01380250abb0e3c2038503869a0b944a544698dd21e6a1b3c0e5030a044c08a81f303f207f4433896f12be096c4ab8367127624cc5e74369900e22b21b3c11502262f0a12dc029004e0094234847512322f2c400895b118623bc29f87850d0a140a115c1f3022a044c0c280e5004e009414a825b06ce0d8c1b4822b0c4a07f44a78bd90d7e1a6436986d10d36255c4bd8bc712960b7c437880b119a24245f4895f17da15743c54bed8ac214444ad8beb8b761e6a5f4c5b50f352f664a7818504b60d8c1b38115022603945ec4be387b6260a312c22b030a0a5412d836906c60d9c0f981150226039402c893b004e00940018001126625bc5f1894f041a215442b88590fe61fdc3fd8841103a20c40a3807f01ee189428c8bd90d7e2f9c4bd8bc712960b7c437880b119a24245e94be78dc625da5f2c7cb11a224744984bd9804e0094011823710ba217c400880510e2247c5ec4be392de07cc08a811301ca03bc4af886710d225ec5ebcbb712ae1b944bb4bd1869a1e72327c64f12cd21a635f86dd0dce25ac4ab866f08ea1ae2433c95f12de24ec014802700460014499823710be21844028807123e22b423489570ef721b4246807f08d6207448a889e88d32edc5eb422b830a0a5412d836906c60d9c0f981150226039402d80591276000c0008933045621a40a38469129e1dec4af851917a22f6c40588cd12122f7403f881b0fe6219c12e8be18cc61e2a5efc95708ba12325eec5190c4a118c2b04bdb804e0094437891717b30b7c4a58bc717af1e5c4bd4bd18a32253c14a81f31276009c0128003126625bc106885310ae1fbc3fb881d00fe18945de897b178e252c16f886f10e2202c40088cd1212229c5e886ef17a52f563378b3097a7158422986b90cb21e2a3bdc94f052a07cc072805b1276009c0128003000224cc2ac80f7105620b441788310fde1fcc3fb87fb10ce207442c825d00fe0834331874b177a)) (q (ReplayFast.packedGroup 6 0x94011821112ce258c41589471142252c17288711002217434c82329143009c011834d0f3e1a642d8823312b6218c5e68809119520ae1ab89770f3a1afc37d86f712ae25ac32d8bd88eeb25ec3b8c8a112cd1d5630387bc842324f449a852b0c6617842f3858303421f5c20c84d309e62da4264420d8ee2124203ec95f00fa25ec0018115022606140728059000224cc108894f01ee20ac416882f0fde1fcc3fb884910d6210440e8145041a051a3a9c5b10f41083602d80591276009c01280230ea6251c3aa896f035208344c1861b1676252c15f82e510de21c44058801125621743e5822d04661dd414982b0967708344c1893d126a24ec0138023004224cc5e388b5043a086c1ec8b410126136c23d807f0afe16c44ad8bcd1182230c4058801125621743e58293045908361a083db062e0c6c3c8821d04191d564a3811100b624ec013802500461a5c59d898312ce186c601894b057e0b94437887110162004495885d0f9608b43a187550561300e1a0893500420b245e388b50552088400c81bb05de0bcc1d780df180316c43cf4bff86761e7a59dc1a3126a0d041ed831706361014169829d04411d4e1a2875312de085c378831910b211e459d475380b224ec013802512662ffc4c181a90c3630044a582bf05ca21bc405892b0f961d4c6014c01927a24d449d802112662f1c45a8213041e0f645a0809309b601fc3aa87cb1256202c4608bcd12b62e942d884f90afd2f36014802517992ffe1a281a307b60c6c202823d0f392fce35f895b17df16c43cd421197a6252c108894717de25bc5f983050f0e1e241a68bff0d7e1e725ffc029004e0094011823310ba200446188ef0a7e1a144ad896b0b622ff637487a097e7009c011887b1016216c5f94bfb804e008c5f9c2330d7e2f425f7c6990052009c01280230466216c42e880b100221ec47b88c3060a1e1c3c486a50a7e114c4ad85b117cf148c2bf46998d7e1a62108cbd3129608444b78be38de221925e9c027004a0af4172830517932d5c437486586a21e72108c96706ae084415d8787057a0b144a5895307363004177879d03d21bec4b5895717b225da108c96700520094182821110f616c4405895b1182194c2a1485387aa2d4a327c80111f108460138025060a21ec405886f05ca252c4328c010df61bdc4ab896b0cb62f2203ec95f00060454089818501ca0164000893300fa253c07b882b105a1fbc3f9884910820514108896f10a6193a45ac2c9066a0c5a429c21700b224ec0d4833d0fc211ae5f1831a842311ac108894688d7016449d885305760afc4a58337062e06a41ed846a90ab19cc349485380b224ec0d4833d0fc2260c1ed83170592252c5fd8bf284231b44108407d80fa193e4a38be7042111ae3f089828423009c011846b046501f602c893b000201f41628145116a20fa105c3a70f7d01f6182887b1016245c105807d12de008449a821116820854106846f93061f7c4bb420d927a24d4106863b0c7a024a106c93d126a160c23d86b301260f7c3ea420b8f2e2ff403ecbfb0f2d000e08a8113030a039403e820d01de11bc42987830f021afc4a7894703e601640138025000600044998bef12960b94437880b119a193c2b084530d36082c4b788550d721fcc33b884112e61ed40a2485381ca0614089811500fa0834077846f0d7e253c4a3885312f6215e1a2879c90a7039403e820d01de253c4a38853057607cc602485381ca0614089811500fa0834077846f0d7e253c4a381f3030a039402c893b004e0094001800112662fbc4a582e510de202c466890917f6082c4b7885310aa1fbc3f988491082051c28c8bd30c2e06a2237c94f128e07cc09c893d126a009c0128bff12f60d145e383190636252c15d879105a221641de8953180e0ba44388801114e11bc4b788570f621ed43db898312e6258c1f58b83098a179a237c8590052008c3788b3b08a611bc604c48d12ad301e1c7839510d1215e02c893b004e0094001800112660ba4437880b110e23341b58295040e215442b87f30fee210440e814717ba01fa5ffc94f128e07cc5ff82bb180b0cf418c4c038eaa01fa43cc80910f12ffe5f98bef12950836106895f00fa251c5ff897b18031afc5cd4bff83e62fec5fec96f17fa25ac36a897697fb1afc33786b908ea255c370897697f71b244bb4bf9876601ca106c07d128e07cc08a8113030a039402c893b000224cc106894f01ee20ac41687ef0fe62124420814517de252c15f8bf312f60d1418d81a917ef0f6c4c18bf58fc625da5f9c027004a1e5c48c8bf1925221c41724bef85920cdc18c420d80fa251c08a8113030a03941808303041a25ec5cd86fb0dee1bc44ab896b12ee25bc32d8bd912cd2fb629f8bdb900e23225ecc029004e008c2828bd78922229c4008bcf91de1a125e4c029004e008c34288ed11de202c4008909114e1e2c246850f178b114c2bf4bc38a7e2f064788907118d2ef61728bb991922e9e474887697370d5c3ce4b2d914e21b649488c290cb0d443d04399971221d2106c94703e600a40138025004608343bf87810f2e2cb448c891f12d620044028871118622ac172853f1296256c1cc86f906c7255c1b18976873307a4088893d126a00841a48247009e111434a420d8222083212dc92d125508364af894703e6016449d8027004a) (ReplayFast.packedGroup 6 0x1e744958946927725fc3ee896692571afc0f982170df61bdc4b7895712d6117441fc65b0d4908c618f8111114a08c44a5832d128e1df6417879c8463229442d8029004e008c1648bc707922ffc0f983d70f3a1afc4178947046220fc4b786ef12ae25dc3be8490907f24d4014802300421a5c110801903760bbc17983af01be16ec5ef482f8d7e00a401186990df62f7c4b7481b9036256a1b0c023004a048c41c880510be22ac26e894b00ba20d44008871004e0d043fb895306c20b923fbc3cf16d11376014802700462f1c19d81f30f3a1afc5a182331682255a17fc2d107ca0e1a03ec05d12950166077894f0b0a16643bd897a800b000c0c280e500b2000449982ff05f203dc41687f310820514002807d09ba11be198846e89bb00940118123106a2004438889f08df252c1b1c8b507b611ba1afc63b05cf1d843e742df88ea1ad203ec07d0009051e16f894a800b01640c2800112660bfc17c80f7105a1fcc4208147028a257c00180e50052008c4bd8005077a0d7c1e4894b06c6017418f832d128e1e743cf86bf0df616c44ab897712ce256c2828bcd165a124202ec027004a008c09182e910d220d2002c97b00b20614000893305fe0be407b882d0fe621040a38145105e1fdc40e88b112be000c0728029004e00941b1883f063e1e7c2d8896712b617ac28985431182230c464880b1002201c46c892b11c621dc002898307b60f2418b831b12960aec19682e70f3a251c1c7823d07fd001602e893b000a24cc30d85cf0cae137403f84b10ea21f2a446c2a9012520fe01480250046048c41a880110e2230c44f894b17fe16c44b3895b0bd6150a1b1c97b06030bfc2c2877a85ff257c001894f06020bec18182ff0eea00a40128023107e048c41a883910022014438885f115608ac35f8b4306c520fe01380250b0a30244a58bb717e2217202dc05b00b200040a2883f0fde0e5e4468396976f16145db8c0b8f362d0e01380230d7e1bec5a14c09869a1e7a5d8c027004a2f2c3cd879f08a611d435f86fb0dea0d344b7894712d6252c32d8bb090d324a4438430180060394012802310d20bf41808bf3024620d441c8801100a21c445587750226255c1158c0512cd08ae01380250455301601480230d7e2ed25facbf512cd140e01380250a061e7a089c5b502252fce03e8bf312f52f5e0138025174a18543cf834d129625dc172886f101624ac3b787ca90d3000c09c8029004e008c6028869063e0c9c195894712f61e7434c86bf0df61bdc4b7895712d625dc4b385050cb62f5a603c8a711df24a44774869805200940118123106620d4405880110f6230c1828789057a0b1429f894b12a6256c1cd8c0712f621a4429898290d31f644344c078b622fea602c58502322fec601c07d12f52fee01380230f3e1e6c1a683570d7e252c4a382bd04660c145fbcb5710b520ee474883a97e716145f9411382261e6a5f9c79b02262ede4ab85a912cd044e0f98bb70225246e401891a845b249441f411392de1bec0fe894680fb16ac4b3400381ca044c001807d01de08b25c1cb8307b60f3c5ecc98317a71ec44a94b83927a24d45e9897f0f521eac3d2896312a6260c168838d0fa60c741518b8297a724f449a877112a61ec43da87b7130625cc4b187d10fa61d7c5c1477185a22f4a312c05900021892116c94f0346259c5fb822c855f00a4013802310361e743cf895b0d7e16ec1198957128e123422e869912dd08ee1a0879d127a0ec41648bc705de101c11d8285057108b64a78027004a008c3b8897b06820f2418b831b12960aec172887110022174202879d055e08f41164bd387420e1a5c8c7d9130508b6116894696d30b4418b4b438466251a40dc029004a206a5a0c48d128e117410b896e967707a437c868e9143111c039481b8a2214fa1e4c2c906760c5a1b2c87504660846402885e83531e2c437892d121101f60d181850272039449e893500b224ec01080011266257c03e8211077a0d944a9814510821fcc40d882d01ee06a44c187a50f5e1eb41e4897f12c625cc03f83a10a56136c1c3838905b209ac5c880930c6a179a108c07d12be000c08981a30272039449e8935042220ac4c187b10f5e1eb44a9896312e60f4c1e8852b012618c442cc4c30bcd20ae49e893507aa0f741ef895301261ed431d897316d21f3a108c1a913061ec43d2895312fe2d4c1d0894b070e2f4c168894e835308444b187b70f52254c4bf811587421efa03ec07d077a257c08a8113030a039402c8029004e0094011800112661dd40d4894f01ee0d0445a882d062e252c3f982bb0f222164172884110e221dc0a38801100e229c4648bcd12b616c43d0857f0d7e114c2368c0883530ef400181150226061409c811101ca24f449a805b00b224ec013802500460084000893305fe06a44b7882b13060f0c1e48953028a2d4c41f884112961fbc3f982e510d6206c438807f1002136c42e8699128e0134116823305621b945a189569057068c0138025004608444b18699128e20ac4a582e510e221dc400880710ba23241198bcd17e520ae5fd834d0f3e21742d8880112b6230c5e646998de22e6a0d4c3bd0272016c02c893b004e009401180010d32260c1e183c912a6051441f87ef109221ac0d4882b128e2d4c4a582e510e2200442e822d0fc60ac234cc1a3004e))) (q (q (ReplayFast.packedGroup 6 0x1f3a602c38f0f89300e288853c968f1e2c5a3879697f7086c35e4bf98992179a5fac6810f252fce07789d297e30ec417a4be790f624b44194bdf8f6a0b143c54bd98bfe1ef23f8c9270fe12d9e5b3807e97af03dc24440c7818e0b8a5e9c9fb179f2f1c50148119022017a5e3c71b140d2ede2c285b50b8227bc4e98bb58a222ec6065853c8fdf1bcc19989d68fdb1fbc3f64b9988ba15825c8c92117b614f25c1c0cb05c5107e3c9841f1682176c3de425384a609642e885cf027e050c25784ab16b52dee20984d1089d2dd629285e08eab1efc3aa8b4296d302d40834b43876a2fe25a0cb8f098d257e3e787d307be2e7a4a9c4d90891251e55385b5159924f626c844e90bf217c49d8a3b0db22aa249dc6e50dae2912410c8211326292c51d80930d961d84523482192761b9436989c310422c2249dc9a3155e024c36687611555217e42f8afe9267281c495c7e31425234635f802f0062256436986df116b25c44b6889f8cde1a42447c7bd0f7e0ecc4204887865a0114091486395b616c4564485f955e1b7c52546058a56179c2ef8583016618140aa48418c0a2dea41cc3db0fa520d61d882f0905f11cc35a482b8f1a154a410c7610125206e2d98be690132e643cb41df83be200e33a868e841f083c18c47ff920e22aa3f9c21b06311df621f868c8eeb0a24039465586a61e72329c1f30631189640588cd0ac10006000897a88df0e3c3df40018002250c312895f06b200a4011879d0d7e1e7c2c285c10ca6255c23789668ca716142df881a8c4b00044a185b90f3e00041ac89428abb2474468450396de1582275c92d119913761a9879e88d70d4c1e4c5b90f3d0d9e40f8905111d0d8e0f986a6855f0edc3df423b88ba1a7a0a3c6710f250006000877480bb19c4347402785960e6c177400380fe1ffc41040018006039402e80ef129e00040a3894b004e0c7c11d4027929e051c4a58783004e0094172887110ee2004403885d114e23241a087f7055e254c0f987b108d5051e1e4833b0fee0f6c5ec400180ba000c000831f028e252c11dc32d128e08ae01480270f3a20bc34c86bf0dee229c4b7896b1002196c5e7414781ca0174077894f00020c7c088896707920f6c4c183d907ae0b2449e87dd12fe0ec411d82f102de06ba089c39506d903de47b892d1149000601180250006039402e80ef129e00041a087f712a603dc091811312960d043fb8953057e1e7435f8027004a008c172886f10e221dc4058801100e221c42e88a711920abc3be81f3128e0c6c11b83bd0aba0db2089c05d01de253c07280030682008c01287f712a603dc09181a3116a0f6c1eb8983047624ea07bc027004a20d441c8801100a21c442f88ab09ba051a03ec78f0e25017600180e512be01f402e89670f061e040148027004a03dc2d885b512b6255c29f88c311922004403887705ca252c1a68367045620ac4a789830fee2f4a07bc7830a0621d443b8805100e044c464836312b501f64af800300fa017618085b512ae259c18f802900461e7435f80f712960cb44a386990dee01744b740f7863e1e7435f83010b6a255c2d8895b12ce00a4012802301ee150c237c8c31002229c5da40f78bd217e407b897e80bb25dc4b5850500ba301c2484301863e1e7a03ec95f0006000407283010b6216d44b3895b12ae01f41de836786c6230c4648801100e21dc115894f06821fdc1e484eb12a50d8e01480250a8617a42fc87bd12fd08ae1b1879d04560d341b34363914e301203ec9670b62256c2da895700520094011807d06c619542a188c31192200440388a710ee124435f879d04560d041a6894f06cf0af44a54363804e00942f485f912fe1f041c783b10742252c4a982e9057e21cc1b68803111501f601480250046048c41a88011186150c2f485f912fe1f041c783b100f90c064af800301ca00a40138025004630243bd894b129e0af41b1898306020c0c1b3895b05ca21c443b8801100e20d442e88a71192048c605854312ae259c3288b7509210d9e3bd894f0052009c0118523176215fc3cf879b12ae114c1ab86bf128e0d9c11943639812252c3bd894f057a00a4013802506c6256c1728877100e23245e6853f12c6143c319857c86c730244a5877b129e0af4089880510ea140a180cc0912961dec4a782bd005200940118bd70a06256c43888771002201c41a88c90246150c329896682271e6c35f85230afe114c014802310be22ac24689570ef62d0c089894e80b3104423f400380b2000a118c3a70f8904660a9838c81ef0ec43e040038006300a002c80910c5000e4af81190b0a30244a5877b129e0af40018303176e217440088710a05000e2c280e502322fcc5fd400181ca04e4002800101de2e0c4a740018eea08c40c280050c4a21043f9882d1266000407b895f00060c043c0877f0052009c012831f064e0c8c4a3894b18121e742d885b50d7e1bdc4ad895712d60d865e18ba886031e0c3c08029004a008c0918835100221c4461853f12b616c428142318602300a02dc5850f350016001818501ca0014077894f00b208c402d897a84bb01cc223869280bb00a4013825c80b711bc09c80250046048c41a880110e20d8c4a5889f00ba254c1c7805b05fe2e42118c00501de253c001805901ca0d8418f8bf513060f6c11883c90636202c4a588f7065a) (ReplayFast.packedGroup 6 0x241c45588fd091e1a7c022865b13ae1bdc4fd4c3b8f3a1d5c5f9c6e917a5107e1de85b113de161460a83d513be278c60b82c511aa107c5f94c398b76279c36586e513fe1a644eb4bc7978e27ea61bc5bf021930ce1ea87d291cf23a44734bf3863e0d645f9830698331ba4337868e982b028404f83db181b0d042024bc587ca1f42071c0e310032d6450740e39002038c04280810bfe19025acc9f70fd2281a405c00b16b22122400c8011426202c50787dd13ed23de1658386915b036409b480b81c6021404085ff0c892006503806100ca18cc30889f701c620043f58a0a900f1cec402c6630d3d20062918085131601844a085b10f3e1e6c40089d706b61bec37b8351068a1bc4402857f00b211fc2a9801b01b92016040898b00ca2504083801b015a112c2a948018b621e6c35f879f063e281c4fb852300c2250440089ff100a27ec37a8c0913ce276c282834106b2277c4e981fd057a16a402288070466073c456880b114a30da456c9ff010a262c43d8c3306121964072857f00b21a4a403c85b10c2202c403887b115a0c2424780e5178920164ff82270f361e7c50386830dfe201460489db03b623dc3e883f10f7d23de4ed831f0142027c3e683410806277c1c782bd05c1201635f88051812276a478c3bd0fa1201643a880511e221bc40588f70cb6028c04e81db0d0a1c6c2128a03093e30542298c0c900316c43cd86bf0f3e0c7c50389f70a4601844a08c190dd2279c4fd8505068230241ac89df13b6274c0ed82bd0b52011461a88711002229c61bc491091e109422985530afe02b406e4c2f817e30ba61ac46f05c130ce43d88f7060a1a841de8c318e721f42617c4250aa530b6615879281c7019403080e3125618cc306492b9256281a386c70d071924ae49589f698471ba43b64c198146027423a86ef0b6a12925dbc5b50f412e4606582e4970307f435048fb857a032c4ef834713a5193e0fe878b0d42193c485487f923a21fa466c91d11f518960ed82e107322ea219bc5a501962e443cb40f98cee1c42071c0850102191c03280610c26020404286410bae27dc07c8c190c2a038c08689eb13de27dc2c385110bd2027c04e8081131601844a083370c4a006416682d301c2276c4ef810f025e274c5c085c48c4b1e743c789ef0b0e14442f4898b128218944fd8bcf119a1d5c4ff8c2513ce125c2e0849b0846274c611801e919b1e3c04180630fa21c641be826e8c4b1afc3c789ef010a262c03189410dd21bd44ff848313ce281c22e85050ac2233440588a509121094211801f059e2df219bc78f13d627bc4fb85870106262c3cc83370b8219541a3835b13ce2edc616821f0c4a1a3c4fd46258a22309421889ff0a761ae446084530c4930b64f3878f13de27ac042898b003a071423e868f0d7227ec61289fe976f018c4a081bf03d90cde4f589ef13ee161c4e985c5066e0d344ed43378a220cdc5db4c238a220b3c16a89db13be2e066058bb68fdf235420fc8e91105038e60c87930cb2020404286410bb227dc4c58941170227fc20f86730cea19c400f8a0301c604363f78a0a81c727bc4f585110102262c030894118460d641a68341021a038c05e4c238142027c20284070f3a0ef41ed83d507621bdc4ef89e313b6275c0fe8321057e2f7c182890b125221f220fc9ff13d627bc4fb858701f218542f480a1013e27ec61289e718462de45058bcf0f3210143e683d5083d30ae00c801b0d012e063c98b81185319bc5e94c27919e24a44854c258a221174218856116de14ea611c0a3013a308c20e84170941308e051809d010a262c0328941090a113c2504c218592307e337879281f303e460dca0b16f327dc3f7c7eb140d03e63cf80f913de27ac30a85e9013e02740308941063e0d344ed87ef13a604c41a3835b017e03844ef89d700360af43cd89eb13de028c04e8085131601944a08b7913f6113c0ed82e510ee201c4648c030b12279c3778485093d2de628886f50dd2279c4ff858908ba140e2818c028fdf0d344ed85110b1a032c60183379182202c4668c170682277a07cc0e513d627bc28886150bd2028c04f809d066e276c07c8a0b0b16159460f88cd017e032c40589d31182245c09b853b063e10943cb86bf094e279c373835513ad03e64f585e90c2a0cdc4ed80e513de144407c89d30b1a032c5bc40f9813e027403089410fde03e41a380e1026d1fbe04f809d0102262c08780ad06b204da19bc09f013a02044c58c21066e282c5ff810d06a604da19bc0e513de1444051809f013a02044c5858b0aca233440588c1122e14ec2128337021a04dc18f834f18490cde21289ef0b16308c167801b01f2274c19b87ef13ce10c44fd82f303d2275c1998c1a8fdf028c04e80851316129c24f86bf090a1fbc3cb43378146027418f8337184b1e5c4eb86bf0dce129c4f34c23813e0274040898b0212043c19c8136984303944f78081131602fc056810f17fe282c2c58c1f8a222de260ec4eb122d306e37387969833175403280610c19305e077856498172304077880b119a1592210cc0b05c5107e3de80850106018c20f8420982b021404180630fa21f3c3df87bd08420dcc20fc26f0392072c20f87108843021403287150e26175c21084c6982710c429d4c118a2214ea607c1c10f25303639c869e981713ac4374c078e72)) (q (ReplayFast.packedGroup 6 0x281a4f7c33f13dd0ac604c82b0834f025c0d340f5806e03d2104c0390411081e01c820688cb00ec23244678076119a21ac02908692da633d8ba0808f008c023450981361422283c09b0a0d01260118048819f00940674953869a009a49ec3491825016602180588a1b00c44a94485806224f2241c03f16d11206021848488fb010c23e447f80861202226c04309050ae6021847e835f00c42264051807a0142051c0a30a19037601680dc81bf00b406f40e1805a0382050c0a10571013601e804c809f00f4027409f813e06ba5cfc043173d041e01f8106821300fc084410b807e042a111c0410445087e020821e821f00fc0874449806211220f8c02f03e10896020822484430104110444f8062113a225c03108951146018845083df00bc0f741ed805e07b2302c4d10c092dee0188b7a98f31bdc3d04c778b32305a63ac04b026931ce26185de97c3130c38b490b9252242c5f04c71898619dc3ac871098df130c27f4c6d86462e1a635cac918d31f7455d4c6786ae2f4a632c1930fa5318e025813690e724744394c6182ce1002613c26707091c2e385807e98372aec6138ac50fce306a5b9c45d16e5201622e880498bf13cc3884c5d8bda2ae262cc2bd01de0c8c18487ef0ad1309e561835717a6309c55e4c578cb62af2627c71d158d1fc63f8800a80fb01f41c24c4b8fc62aea44bc927112d311637d879c98871fac55d4c298df630a261dc04b025d30de0e281c3070930b60778a1e985317043d0474585020e121e6c2030cce1a821b3c7450e8e01fc1b383cc984f1cb460dc115158d30561368384982707a40134bf38a561e4a5efc71b15812dce5b9869e97a71bdc3ce4bcf8e3a2b025e3c7e315852ede37d8bb6978308f42024bbb8df61e82509cac314262b1a5bcc51915712dce3c2856696d7110c3464b5d81ca0c6a492c0bb1859226e492889a94271cb455e4a0b842e0c52503c21b0639280e07785970acd1826304860700e527fe2c38c1093f70bcc177817501bd27be1ec80fd062d27ae018869093cf242c3c549e38bd21ef24ebcb2d09192236020888c931700b401885529267166c2898c129257076c47dc43101c5232615f82bd14dd231629185b10aa121ee1f688718c7a1f4a418c19b0b05206632d865d160d20065ef8c27182d1c2e49288188c0b104c26442eb8f16309c2b0406180c2306a086c2bf05c1038e29d8bc10d0902161f2831c80c731342b0406193ee24cc030880101c6310a030ca0700c2043440085ff13d614444fb858700c627fc07185e912561f4c04283bd177630541ea89db13be278c15f8c3b13a617041ac89e70f3a141422e82e90d9627ec37b89d703fa0c843538b9506090ba6360843109122cb429d40858e721d0c3e78a12810709b438b4081923a2312031c06301c627dc49980658eae1f3a031ca0300c61ba45e340638f3630a40318a03140e1c745074063821a2fcc5e789fb0f3a0c7c4a0898b00c60cec1a989df00ca1a4417581e316d61e4a032c9d300c203bc2ac810d0bfe17144f585110b0a020c04285e9084a124c29d86b511821dac4968c5f10f630da031cbf3179e27ec3ce858513b61efc18f8061021a17fc4f585110bd20e3c346868f084a073c29d88c911d221dc17488fb05c10186086880113de2de45058c4f0b7214ac03287931316038c030858301022da44a08c5717a6262c4a0808101c604344f7880116f2282c29580650f2601842c18c4f0b722da441882d10c0a104c16982c900c62df2032c9ef01c62de4505810d00c2313c38580650ce62f4a385c0e3021a27bc29580610b0625044c58b5d0166179c38580e3189627da032c52b0b0616e4040898b010a0194630810718c62f4a030c9ef16f2282c62785b513160214030841d08fe19dc614406188a604344f7852b01c625044c5879318b2277c62285e700c20dfc1c18b730596317423c841113b627fc5af89ef16f2282c62785b913a60c8c08688010bfe27ac065852b0f260aec2da89e71406284c3a48663140e1b2c34f88f9125221c4172871b039e1a4c4fd4c45821a27bc2958b791416313c4fb808300c625044c5808500ca10642648c450b6a262c042841908fe01942648757126520de48e883698b331646328830989f038c5bc8a0b189e2002632c4190bcd22a648e88a8910b224c4424c458f261c4438984c503923112631c9411316007c4188b9c98c3006c0598bf898bf0ef462ec0e30fa50186040806118b702e40aa48319282262c4184c598102018416882d502a9315e295858302060b441698605098a007a62ac2c90f25107e1688792821b27dc20f810c98a71174628c5610d3e31365c988d2883f313420f80e3189f313c6218a12989f27dc3f18a06989b0184032861098971f3c4994c4988ba311e2828488988b2dcc1374c438f7e1e7c1f887d2974f148c2bd48c391922e9c17148099012230a620c9190f2d30fe3f7830698770c8c61d4bbb8142027c1a68bba987b006400e8534987703bc06582bd18060c1c61ccb57118130de18382bd058a276c10589e286070c0c3534907860e2d3c182481d903a01fa47ec45d0acd107e4f9806100ca27dc3068c3713ee038c4e98b79141616c44f785190c2e107c49948ab8f32101220fc5b113de16ec4f385850f9e1f4c39c8a070a0a30e420f879d187627fc22e856111a6) (ReplayFast.packedGroup 6 0x6060c481810241353e00a88e89a9b005448a4d4b90ee20ec08f4d49888a153a086c10d19de351e0e88b5a8a3b147405385649a8b10fc2a745178a2e031429e481f9726207a312c65b0c49350e3cf86f50b8910ae385842b1695350632e8a649a7f299439e8a66980b17a46024d3d88621232215c81108561fc269dc6211a391946579873d15e1145643b883b17b621d43ff8b890196167c02284310a2a221c32884909a731c2c5a5881d0fea2044684842a9a5317046944d378a222b6a69ac5b9199934ce2db84750afd08de04a8099046d145621886df0a761e145d4429385260a64117442b8a2a10ac29d4d318b6a331a697caff0e7a2bf2696c65d15a534ae1ac8341143134a637a879a9a4f25844a283c986b20f22692c5c1198d348e2da84a69a43145433488249a3f19fc13287129a3b14442b24d1b8a22209268cc2bf072603341714d17802e004c0204d15899e1c22689c6710d25344602284909a1f13d43024d0d8cce2d32685c6e90d192cde2128b369a1317ec2fb88129a0f0cbc677c2bf19dd14e617287850a721a125dec0cb177a2ec2405c80b034d2ec62cf8bb09a0b14843fa4d038e362b92680c9fd13722d9a67fc1db185d33f638d8b1c985f23bc4348685185e0b9267dc1010af933e63348cf78a3e235267ac1fb03ee2d32679c4250d1933c6080831699df0e440eb82e096832d0430487bc99db0d045384b418ce21efc14482830d261c4c38b843f09ee2d02129c88b11ba094c1b54ceb87222042674c6710f7a1efc34684d919cf05e43064ce5843e06ec3474ce399c22aec2c48aa699c3161c2c78aa099bf073c3474cdd86b21e8a66dc3c3060d336627d847c99af305c5404cd58cde1ba435a4cd38dd61a32668c527087e108a667c5bf199b0d1c3cf4cb182862d6a653cca71961332e2df8cb8999314142474cc78dde1e6a662caed159e185c56f49f393e6005c009801511b5330e21a800b1131330632d865d157e1d5c5604cbf910a0c1265ec65b0cba2b843ab8ae299770afc46a4cb986b21e7a65bc71b163505fe0bf80a702be051265ac3470f3932ce3d887b715d532c627084cf096132be1698220995b2e3c21184d90f7932a6330865f0cb600ec29d8c03086203146544cab80761384654c4670016228a653c7f51165329632d88d49947297430b8a5a99432aec55c8617156d327e64f8329065e294a64fca35064a28da64ecc9d193e2b743138acc993f186c3108aca993b2be456d861715d5326e16283049933098438a4c978c7618f400b44ef89de13e42524c9581b60ebc1784c938326027a648c2a705560732647c2190d7932361368712991713d43884c898f561e9c54b4c87808600fc2bf4c858e3a28b2641c4f9090132063d487a715c5273e0cc81548e47273c588872315fd27ae01789ea98ff1414022848e98fb00bc01682f298f719fc321c2cd0f2518fe321808f0c7d30a604580870c8d30963d587a5153d26be293867d0f2504260ce81088f071e043c185650fde0c222ccc599135d304e0ce810e96e319e435a49e796e22bc204ec6d90dc62c02028c09d00a1273e38e872d15f926fe006800f05b516664df8acd0b3228924e5c55302ee153a4e3c103062d270e3d487ab151d26fe2c885ab144126ee48e8591126926de46d85ed1239266e00c82cf133526ce3968a60935f2bd456b8593145d26ae0378154934f00bc01682f69347010c02086bc8abf157c1844965837a25924cfc1db1765266e06a899785e60bc414481ee93271bbc3d0498f898a108a4c4c5bb13031bd43d04965850207b249cc5891849007e4bc801e926b258449a492d92ba24b2494c9511251249e4c08926923b25a448e491592fa2452489c985122524464ba8910921f2564487490d929a2432484c945121124164b8890491d725b447548e9929223a246fc95511bd236e4b288da8ee30f3c3b840939282024a46cc93f11b100f6015803c806724dc019489180422242028c02b00a10136015804c809f00ac0274047812a011a024c0950091011e01a8046809300d402440939272024a00bc0170125005600a80928027004c049401f9386007a49ac9ab003d24b64d3801e9253266c00f49279396007a48ec9b3003d24564e3801e9227273c00f4911937e007a487c9a3003d24364cb801e9213263c00f49059376007a475c9b7003d23a64c9801e91bf267c00f48db935e007a46cc989003d0226044801e810f021c00f40438086007a020c041003d00f601e801e806700cc00f4891926a007a045c08b003d00fe01f801e80bf224402f400b9122002a03fc90500fd1fe648287f88feb24543fa480f922a203a458c927116120a64938828904b247441241b9923a06e246ac92913cd224e49488da911324a44444823925a208a40ac92d1029214649688d8902f224c40b483d912620f2055c8e90155213e47488de908f23a446a478b92261e2a422c9110f152096486878a904724243c5481f921e1e2a336c8eb0cd906e642781b8902f21440dc418b908e062a0b2c84502c902ae41280aa902b208c055407f903e01fa02fc81700bd1ff640a805e80171ff400547f98ff2002a3fac7f500152e8e33f8ba284a71ed4129422b86ae08aa1b3c74306cd189636f8624969f00dc5a749258172249219bc331066d257e021895e97430d6c6144a0785a6)))) (q (q (q (ReplayFast.packedGroup 6 0x1afc006800f002237f449382bb11d2076c43b88f510f230d243bc1db08620aec5d487850f7a1efc2f4838f05c221dc5ed853b0b3625a26f6c00d001e00446fe8927061e16d43cf87bf068237b26fece03061e37ac6fe4dfb8fa218f431d83dd012537e62dc8cdc9b4f369c08f4df588ba201a210c5110b1a032c2108c169bd30044007800d0dd235a64b68d198e36007a187c30f137f26fc4c24b25894635a425349bf92d20044007800d0fc6007a4a0cd7b12d90c3e4b08969001a003c0088d19124e25046fc85e9061e0b2c168890d12a226fc592895d1be60d644a24b25937e0c7c4b0830f05a225446fc800d001e004468c8927164a25a44a082bb0f221e3c2ff898b0b7616fc46d85850f322564484851913d603bc60b896d11ae2214184830703e60ef43e8873909fa11f435c890508ba196c3628c50937f258418782d112a237e4006800f002234644938b25059624344b4894105761e743cf86bf0b0a26fc4828de90bfe16ec2df88db12b2242428c845d17320c8c0778c5911ae07f44428949060e2f4c1de896d0fa2196c39c8c509bd3019c035860d0c6e18e42ec809307ce1f441d08c83854e0e224dfc00d001e004468c89270f3e16143ce89611bf22c9418782d118262544165890d12d225042f482bb005a00ac37486ef0de225b400f895911d214144df895d0b8a37ec09788e50346195a4dfc3210b0a0044007800d0bfe16fc46d89090a3203bc60b88d7110a1c6c1838911077a0d8e3ab87d0861f37e4006800f002234644938b250f22019c0358e070fa213f41b18763012618e40ce860d131616ec23e8e09061e1e74357831a861f1e3c18787990d710d8e006800f002234644938e070fa21ce44b08df9164a25a44a082bb0f22019c0358905190618e40ce88db0c1a14644c585bb0b0a16fc4ac89091732235c442836312a226fc6f480ef063e0d4418481fd11d10d8e2c289591732234c5c9845d1bea1e7418d86bf06c537d64ac845d0b0a1e3c008800f001a0d143cc88e913d623444b6865b18a1320e4b08011001a003c4828df91a32249c5928c831c0e1f4427e895512d2250415d8031005601ac04986410ebe0aac2ff80a312ea25743da86630a22161c6fa88d505d6233c22e8d1d121e0394250849f0f320c6a703c00d001e004468c8e07124d2c9670387d292831e44008800f001a18543108617130a236c3e787d3055a25041f4837f1c16024a4a0c7cf0fa60ab43c8894100d2019c0358e0907da024c5928e0b89ee179a704cded0f7d381e1ea83db1beb26fc6f68df49a333464701ce0312d938161ee87d09a331e3c68c4e038022003c0068e018e5a007a6ffc433085a2d6a6fec78f002201ac0178d7a9bf3003400780110f7a249c6fc89689bf71afc2888011001e0034040855d119a14ec218896d0dd21bdc48288e908ba2e640fe8615180e1a9a6fcc011001e00346fbc7e9003d37d61a689a69be7161c2888c1716de2ec26f8c66318a137be27a85e49bdb003c00683b107420b6a6f5c7910b62262a6f4c9bf0762269a6f3c011001e003407783071106211c60b8d1d0a3224b45ec88da9bcb03641784de38ace378662686a49bbf117436980450d4a377607b848e9aeb11742cb8045140635d42474ddb88c2118c5a64dd9876e0ee40394bab8f7e1ef41db83b917551dd63df87bd0d1e05e43ba4dd7910a1e2a6eac5131ba717ac5d84dd18a22163406588c30a7d373e47c86a09b9b0e1c141838c9b971e1c1704dc987ca0e126e3c38b0f6e2a426e2c7ab1b870e2c54849f793ee0054009891c9b830cec18a4dbf872a17cc5dcc2e3177214f2013c34b004d36f633c867b12210a5e1838297061136ee28d84550acd36e606082c305c522862a8855302f222826dbc6f90096128a5b2c66316c936d600a8017007d36ce0e78bb29b6315fc27c80589b5f026c04a849113c936b628985d09b57162c68e4da98daa29126a5c025004600044338d4b1285369e41e88d69b4b0a1c0504da38e3a2c4a6d0cbdb1089367e24a84110895367638d8ad29b371fec5424d99977214fa6cbca450e3629226cac035007226d40ed82329b2708dc0ed89f89a3300bc01886928157144c15f80c5028602aa5b0c03b006e159a023c80d008d22fe02f88be8cdb0afc6778d1905ca2d84408400b801619b2669c66f19a535563378d549b2317c429d4d8f8b1e11746c6c69f0f0a15826c5c733102136260fe8c9a83ef199c0fb86a09b0f104c5eac4d1089520ae3758bd48d2316ec37a844510561a42407c80f0ff9133e267810c9b0b35d42444d8388aa35e26c0c66f0e010a461488234930317044c04d7f8e5a2bb26bec4d10bc935ee34786930dea11225c1c32d170535e628d85609aef1cb45134d7589d622926b9c72d15f535c62dc87a09adf14442b049938b82264a6b6c1cf183135ae19680c719de204a6b4c4ed0145359e4e785e49abb35742ef4d618d26259438b45ef8bde35826b2c4f90c89358e33f87929ac304fc2e84d5f808a12326aec1990bc901fe0d3807f1099356e25487109ab305a405780dc9aaf05a42aa4cc9807600d466489a09aab1bac16f4d099a122d2a6a9c453091d031e15f8393018d35465c986a6878f0f1c1e28b4a99b70b1466d49db93b6004c00b8015121931762fc8c5c930f148c2a948b7896222dc02f89870015) (ReplayFast.packedGroup 6 0x194e0728652927f189c2b249378eba1f3a479c5190c2e1592049c4fd012523c6288856691b7177c27e871091871d7445ac6370fad21c61548220901b0f6c3e8450989be14223e0c7a712151a6e2c68c168d23144c2f9853c8b6716cc4c34209851e08222a2c26b07ce0e3228ac1d71a8d0fe637887a087eb1ecc331884487e7032c2c688c317690f2e289858d176a189c605413181961452034c11f17ce0c22033c1fd1b9d00c60fe845d18b100be0ed86df1b3100b610f86bc80570f2c0758306804314942aa400d801a26fa008c65b05d5003e09981ab021d00364a8830f00d200b4008800f001a00bc01886910056249c03383bd07aa0f741ef826f012600844a682f307e20bd2010c00d0022003c31b88db0c76258428c89b709ea13e44aa87ab0c2a0fcc1ca80210e2a2442010c2c5127e24dc010825310fe209418286590cc607cc35e897080d72214184406780621f42015c0310fa21a4400680311bf6304c4a8806718fa25f4007801117e2243419189451c1a38644a48699063e00ac01783dd044a0fec122406792a200c43488dfb12c2003460986150022003c5f8890d057a019c48a869b0a1e1f441de83dd07be024c31b8535137601ac48480ef187e305a035c02d005601ac3e0854502660fe4098406b805a00ac1fa83f1025d019e007800d00222fc448682bd1bf6258430a806700d61f441de83dd07be024c31b8969101a25146658e0d0c1a0fd43e0480d8b26379a34dc9510d2200c4478800f001a00445f8890d057a185418787930fa219641ea83dd07be2554049863b09f218dc4b088db13761edc28c878b11aa0bac4428919060a1e5c0f986bf0d361aec4b8469180621f3a2e4c71d003d150e2898dbe87e70c94190897d1292319c70140c181e61592018c95107e61a44018894d0022003c006896d122a25a4008800f001a2fc43f3892680630044007800d07e60f7c0188871126900c6008800f001a25441f9869112da245406089790d7e00c401786d50d9222d2060c00f002200344b6891507be019c03580c10a8617243064543801e0044006854311e5172631c87d281830044007800d12da2454192855913761e5c48b84eb12d205f4046802d0056030429288db0c2e31dc2b28543128a039449381ab026215143de40c18022003c0068915064a15644dd879712320af439c830f00d2262c06089710eae1e4c4ba82710cb2384c46a40c18022003c0068915064a15644dd8797122e13ac48f8b9312d224fc01083cd018225142de89591b1e117430f85670d3e1a9c3328b4e8183248441d891709d62d5c0078011001a24542ac89bb12d20c9415e893f126e008408880ef182e172414b83090ace187c24381fd1bb61c2c060880d0092047a4b6c3df0022003c00687d30c2a18f40ce819312d2258470689090b26305c46988d717262214077873900560044007800d005e35a448682bd06460c240f98de912921a646338357048e24144b686bf0df6349c34f845d12b137a6007800d002200c401781fd12e21d5c00f89751bd2227c7084e0d805a00ac1ac812e9b7f032c6df4d69861e00b40178e168d230fcc348895d87be1f4a348c011001e003431c863d1c290fce4a883f3054e0f743af87631ad2383c008800d001e241400f895112ea198c3488e0d12291a46287802d0022003c006802f18ce1f4c474895d03fa24b44c58691199616142d88959121225a44b085051bbd383e4ba8e131c1e0044006800f120a007c018802f0d2a1afc70d897d18ce382c4744e1b8d7e198c63e8e0b11aa252448c86f90f2e386c4ac4d6987e61d7c6b44e13861e0044007800d0f4e1ed44938e1d11bd2576008800f001a144c288895c87e72544007809309fa1d843ae82251c260044007800d003e24144ba873907e538761ea83a107092fc6187802d005e2fc270dc5a712d131f6187831f064a31f270cc30f063e0c8463ecc7d12990fce331803100560044007800d005e1a5435f871d124e1efc1d083b10fa6255448683bd07e60fc412288e903fa0c843508b951935385e1a682f29c1f0044007800d058a383c1ea88de9c2b236c28c89609c27024c3ae8d6992ea0044007800d1ad1384638d896c9c1f0c3c008800f001a0b1415e88df129a0e6c1c2430f8022003c006830f122a007c706c7eb12d1382e39d86630c9d37f615080a09bdb162c6014deb8b6e15f2693c011001e003432e865b12221d5c4b849eb8a260cda4d3c37704dd257649a863311b5250610983d7063523ce3de892691a31efc4934877833e06641c445438fce25a2187c30f129a150c4d38011001e003400f83b1124e1fa44b44543861e0d344a6451583b61454172430f861e150c3cd8011001a003c2dc89090f3a37ac4ae878f13d625b42c285b5063e032c6fe892712b210c4479887706ae252243bc9590576076c4688d988a8700441878deb0f1e01ac01789411bda256435f800d001e00446fe8927061e37ac4ae85590862349c0658877064624a44b4801f13c614142d18543118e21b43ff88e30922046c32b87e30c2a20e44c24d9988622ea417287851b3121de6f68959061e37ac4ae8431001a003c0088dfd124e0aec43b8e091212032c2d187bd0f7e17a41c788c30a8523ce15d88f311ea2f6c43c82e3180a150a704c5b91c0f0d6c3cf48779bda25641878deb12ba)) (q (ReplayFast.packedGroup 6 0x13a5cfc061173d01ce03080729d6b11cc35d4eb380c226dc0098017002a010c35d4eb180c218042fe80729d5f03640b881731bca1e442a848fd8b2a23f2756c34319e1353603080171a993aae3e88de706393aa65d68b571d121e1c1844ea794f207f45774ea5900e2e541834ea38a5e041a1d1c06107453a862bd85830b6e041a6a7c061002e353a722c06106321ae472286b69d3f1c7458348f589ee14ac2f388b90bbe13a60b68e64872f0e5c3f287e715e50e5e57a87e9163109e605681068307116c280848e82c70c840fe86c70cb6076c34288ed11ea2eb45ab800510f2383c35283050612060c11782e105ca13a40c4827902c61c2c1cb4e9d8556087a74dc58f17313a662fe85e49d2f2c6c3d28b1c9d2b1c5c38882a704dd3a4e03080150026005c46f4e918e221c5433f8e8f854a09ba746ca990f6e2b92447c061111d3a2e1ab879e9d1307f436986a49d0f11742cb8e0d189b31342b44e8582060c72741c7630fad39960ca8e6488e311c42bd432b8656294a740c3ed07d6276a73fc71b14c139f638e8a649cf719745a34e7987be0f744ed49d7808a275a73bc8d5125e1f2a73ac289070939ce1a083149ce329541628a529cdf134c2644e6d9526076c51c4e6b8bce177c0b681549cd301b43094e6795321cb45494e6581660552731c0610fa639143e74c478dae10c42cd8c469cc31b143608aae937f018400989be9cbf196c72f4c0b94ce302c5314e5f8d3e1b1c3608a4a98bb317455d85f315b9397607d80e1026d396e3d98e59903e201a483c5110b0e0bac3c5846308c222144834e57854a1c4a72ac19d1bcd394e1f58e4e9ca318ec49b4e4f8ebe1f426c2c5870a221b0422e84310a0a36145cc4e4d855a1da2725c71b162939260308015002e004c4934e478946129426a844e9c8b066c5cf4e4383b62ef2705c04b0495379e15589b780c226da65bccb7160532a62888ca8938f1b347054131865a04c2210c2bd08411d9e16a89c68ecb01840b480728c1f1d9404887668c17182c037860e805f1b7c01741318dbe04c26edc03b1bb533d601c8cf49bbf1cec6f34543857e150a680c5971bbd1086191842080ff025c03f4cab92de34022f7c7b70bdd103e2078caa99f31ecc67c4c8b89fa322a706c6cb1be9323e33d8c8e810719fc041427b8eae09ea4a0c33d128137261688dc899a319cc668496d89e638320e4c1c912d925860de89609b7b19dc6de4e41960e38fe38e8b089c7b018400a8013002e241265bccb7162920be417898780c2004c00b8015130d2236030888c936f00544db4e3b83da1a4a71cc83d11951f0e1d087c29c6f1bd43ce4e358dea2f42719c33507b60c52718c6f517d1261600c81e3130938be16b87929c5b148c3c94e2b8ade1e6a714c2d107ca0c5219cc2c902020ce418c4e27803203721b2c04506ca2e42684c7471a1112061648985090200641d24e25987a1e4a711c0cb06460b8a710c1c5043d157e2af8c169c3f01ac48041ef837a07ba70ec5bd0aa1386e05f82f6917314ac45c4e198032038270bc3d50fa1385615e830897ef0c245fb823298db0af46364e1380360372708c5bb198d383e32d86a09b830b246e04d3b8b0e34ea706c419057132be18b8caf06353816374879c9c0714c43c94b8b8a662e2a6fdc1e305e937be26285de9bd330f45ce4de78d96198c6c4448185e602b44c2441d883a120211fc31d047e0c5a6ecc78f067a0c5a629c51118a5373e20b844e9b7f054c2f24b59882e112a507c6cb1b1101865ac8a0f00c21ef26dac8d510fa2e1a5b6c8cf182d02de05b8b6c9b3304dc09a80ad021d157e3c4855e97ab2d145ea43a5863221c418b43a387460e940394d8f85ae0b644944d8d975a13ac6c64bb58b1a2ed26c4c59718a5351e2918d469af319d43494d698e5a29ea6a3c5b10a9d341629985311251147e28f8d049a4f095c3844d17842a1ada643ca7f0e3a2a0263ec35f18ee277c31e895c98ef1d8c70249df93be00540098017125130a62928def16e9274e05b81089213274c00a801700262422008c2bd0021302e39d8a6497e32f0c182830703fa03bc5144bc395a236245464bab893614325bec7b711a92d0e2058d78968319dc3ab86b4801b00345d549fb801a37624dfc00d1b691dd600687749143003445049b7801a345a12ec00d04b9269e0068b408113003404449a3801a30a2043c00d010d00fe006803e811700340454041801a01024c5c00d190d010e0068042930f00344d14609801a18224c2c00d13f51d56006875492fb00345a1488f801a223a420c00d108125e60068b7c80e70034039497582f205b41c44969801a1e444b4497189a2131a4b6c283134d25a62d88c8684e709cc1454961850209ba2b3c16f0805139e0b9809e84f719dc35e41d98cb607640c1827a8527159c273856484f733d45a5822f04f6204a0c1c1fb05261a8208ec0ed0aca060c08e41d983b2074c5ad4959801a010401f82bb057a0afc494808511bd255637787fa8127032c4aa400d92f225a400687eb0fc625f44c283410125255636f8431178600ba4a8c45d129b146430b85608c6b18d42be49498572160a187c1050639024e006830f07b620e4049819d062d251614e84048127003418783db10720c543e882ab012524fe28c893e805f076c0178787175110a6214865f0d09) (ReplayFast.packedGroup 6 0x178c30284bd04da112438986eb0ed93dee16b82a904d207327bcc3e707d200527b5cd6707de2dec7b5819f1e9d3dd63c687c506ea17927b5c5e302a23d3e1e880149e8f3d3c584447f9e8e11fa6b3c01d00323dac3c68687089e2dec0378d670bbd3dae1f78f6b1eea1bd46d14f77984a1ec454e4e57855a395a7bac3ef16f63d6c00a82ad0e223d027b9cb231edf3dbc582447f88fe2c8a7b8cb231edf1cb458e4f6b803a06bc22486750d1601bc2688f379e6e3d6e0cf81970bc53cde00c8015111a055415285e50f2207321fdc3ed07d600521f7c3fb07de3cdc24d808f0a4a0064614855102d305a40aa4f379e6e0fbc7b584471eb612727b6cb2b15622b5c2c78af49ed7023c1fd83ef003a0064225806f02aa30a27b4ca5f0fba29b279bcf3707dd3d9e24d85509ea70afc08944b58d7a07143c943ef803a0fbc33a868b1ea612d46bd8da2989f2b046278ac2826b04cc09a816f01c13d9633186a09ec72b0c2888ad49ec32b043318abe9ebf1c745784ea79d4e290a7aec52b0af53d4e7a987bd093b3d3424e4f5b92fa1f127acca8d0a222a2a7abc49b092a15ea7a9c3ef0d1619d41fd808f003a00647a9815500de05ac3e28f559af63cca1f7c3fb0122023c00e8019089e2dec0d7806f093605547a983ef0ef6368a7a9c6370bc5303e44780de88ff1e943d68b1481bf11fc06f8b1f0fc22bda23fcaf916421f9c59140df8fb21f7457a402785ea009c06f43fb85ae11fc2928b9d08fe30a41ba87c507aa0fec27a808309e71c8c24ecf5516350fee16b8da308fe14946148375029a0e0400e80190bbe12d4279844b00e62e9c24d849d0aa2303c1fd4f43960627245068b0d149e2a145358163857a058a6f8cb2315b2188457b4d99963a2b543108af287f7023c14583f707f60f3c4a98d9901b9304e33d879288ff368c1ea801d1e8619d437a868b089211fc03784d10c62020c717850f0f7a304a6efc6a7155a11745694c138c2a1bd437b80510dd2006435f8ddf182616146f88f531eab2c8c3f18af69ea71afc37a86e91e9237c656a8b1d16122c447a887491be1377e7a68ab316362b6458a8b0d1bbe28c2642cc8514553d46584845d155d3d3e38d8b069033206457e866315f53d367a48b1d1e971f745794f498fb63d22609cccd1826254c1ac80e102653d263f48af89e8f1e943d38b169b471ef4799460f9b462c6223fcf470d1619d41ea82d7003a112423f84d10106178c30783810d5e07327a3c67505ae2fca7a2cad70c422bd27a1cb7b01063d063de8cb69e7f2d8c5764f3d957a2b0438d8ac29b3b2b3c6ce8ad49e7728ac79cc71b144d39f673e8f39143e164c55d4f398b0e16345124e7d959a2adc2cf8a2089ff39f4533447f8d1619d416b801d0892134426a85e309fe0e0423f86b103993cde31b852516ee177a79ac083196d3cce1cb8b1b163e1fac57b4cb78e4632da73fca671cfe2992798c31f064a0c644ef4f2f9c0223aa796c19b032a0e321ddc06f00e20eea6f7c5311bdd3cae1df83c116950d260f4834905ed3bbe00a8eee9cb3198c72c43d7856a0f5c202455f919e21f42af4f298a4a30a430285e49e4f223c5914f25982214ec2898aca9e47099438b4f218a32185c2c885609ad335a45424f1f8f260b3416780429e3b1e3c1794f1b8e362a0278cc0d90b6532c609f8cb09e2f29fc38d8a7a9e2b0aa410f4f138c7a18ec4db4f1195aa1fac5664f0f94622c6c63f8af69e1b290c3718af29de31c7454c4e858c7a18ec742821d1de21e3c1698edb0d793bc610e831d1de215e46474e8585aa004c10e8e849e17040419f831a88e316bc2384f09813e1012122c04f04893c1e1f583ed002d3c162a989cb01b9084e109831a9e0736745674f018e362b3a77fc71d14d53ad63b08eb49df30fb407e831a9d772b5475d8ace9a07340c5714edb88f2010a082c1051db53bc6187831d1d0a3b6c7718ef9007d0c3e1f6830e9ddb3bb47784efd8e3a2c8a77dc72d16453be623c86bc9def0f3c1c34ef592fa1efa775ceeb16393bce25485ce9de3067c27e82ad1ddf004c00b89129ddb13f40cf82ad00293bae58b8ed98e362c123acc75b0eb226fa359c63d020a0fb40468a070d663b642c1852f010d3ba62628e948b9317244884ee7802e004c00a89349dcb1fac00f4ec59d8a2b62284c48d0a121242771c67b0cf200fa142c28501413b8676e8ad89dbf078c1794edd9d8a2b4a76dc7610ec626fa76ccc970a5a160a76bc3e50fad3b5616782cd12250a7614e80a09da71c5438881cb04dd3b461ef87d09d9f17cc2e943af875e0eb40394ecd8a4a2dd42ef814d097a01ca765c5310a662412764c65509ba170437f4ba78b622e9a613c3a9184d3b1e3da87b3151d3b1638e8ad49d871bbc3ce4cd98d6e336435c4ec18a463afe3aa8ad90fce2b321dcc7630fa1097675f83b70772097275fc79105ea151c3e2439f8e3a2b4a1cec39f073a01ca75ec4ab16cd09763c6825c9d771cb456c4eb98f7a1efc1d486089d6f0f3c18a4e1d8fa21f4c15384fd002501860698e1c801b018400649fb80c227ea3bac0610ee9228603088a084bb018412e49a780c2269a00ac0610029004e0308012802f018400b4c9780c2325a304c0610c11208603088208eab01843aa495f80c2257a4bec06112f921060308840809b0184026404f80c2))) (q (q (ReplayFast.packedGroup 6 0xd240cf87a51d6209942ff849d0bfe067c31b87d88f4b13642428dcf1916005a06fc0610f4a17fc06f849c84cb099400a867f17c1037e03082a501be1e9421b8eb10bfe126426c8d9f07be0f74448875d002a1f62448cc6f1a3e1f667488e488f4b2dec242801b0a62059a318ce4900263ea206fc4d908a2361c22585250c02179c00d80de8bc735fc57b43e18cb21af440c437f8826059a1becaf70b222b620b3c1670bcd0dce04781970c0a179a1b8c5ff196d0a964478cb684ef3d1c57d416782da037e0cb815480c3059c152827700c21a1c72b837306e210fc2928f7d06fa0dfc7d7808b01be1ba43b685e30e250df6292837f0f9a1c4c1be879286ff14945ba837f028d0dce3e283a907560dcc03984d10e2d0dc603083e106e21bd406f437186e209dc15280610d0e395c1f08f970c6213f461180de86e30f8415280610d0e1a2c13b8def06e212f46bd80de8bc70df40a343e187aa09da1bac3a305e9018613b87d90a4a01843e283a907560dd46be807280c30f843ec8f7d04ee26ac0308faf054a059c35f85e3086e3e1a2f1cf7d1f5e185429283bd1b0e18c42f2873909fa3bb41c080171c921e9438b890f01be196433b8e3d0f9624c4466823b1f2a3b9a1f0c7d91efa09dc4d580611f5e0a940b387cd0c6e2d143de889111d501864d587d91efa149413b82a502ce024415683e707c2178c3188d8709361254030855104f22f2c32349ab8fb23df413b82a502ce37bc5c58b75011223ac04583750f8a22467008e488fb309dc152816716f63d6c6df83710bc618c43e684fd002e1f647ba871706e61f123ecc1af0116037c377876c8c631c4438a878d070217922f1c2ad168a02221b8c5df0bc61e341c0871684ef1ef431889ab087e059c2228f7d054a1a1c72b842504ee322c009892713563df415286310d0e395c0b38425087e111413b8c8b06db004c6fb89f684ef149472b86bf16ea177c5ac813902d2055426188df0aa20574036816b0b0a3a3c3e28713124e09dc48987d91846245213bc7ab0e722d64487803f0082010c01988d91122177c26183bd117209ec49a8e3d003e1e4c22e82bb13ee141424488a7114a22245d68d8d06e20db4353861f0c460a5413b870b1b1526ae15286310d0e395c0b389ab033e322c00b801313461bd400f8b550f7a39225aac19f00261f946a649ab854a18c43438e5702ce37bc4d186f516aa2d643de89aa96b314cc639801296ab065c04385330bc126ae49389150fca007a4d1cf9719321122318c7bd1f66059c15289ab1efa14947db86310036004c61484fd02d23d9c5ea46319f66059c15289ab1efa2d542928b59093610dc31889a296b3361c2f2815500de01b45ac8e9496ab3ecc0b382a513563df42928b551c92059c15289ab1efa3ecc2928b55002e3a460098f2e97ab2f54748844a9f6f14942ef85e11b0e05a47b34fb382ce0a944d58f7d0a4a02441568349168a2f54044849b092a15440b480ad16ea2f2c1ee864693572dec7ad834913563d3c2ef8c8b09fa373c748c0711d2126ae5bd89ab002e1794227878d193301c474a4349855a326474842a58f7a3d041a48687054a14947948f9d86fe1e4a152c1671e821a2c1a482a51f3a3ecc37a8f97093a36fc7b58fb5802e17247244fb386923ec61ea80de9f4b2e2c7c985de854b0244152829f07de18146df85e501120dd40a6843d1f493ebe00984f51b7f14cc6df43498f7a0d226afcaad14922c1c5698d5f14553e667cc8b229e6f3cdc52d4fab952e3d645378a951472271c54c4f3794ce29545298a6514b228d479b8a629f373e6c5914fa785ee05a42f24349869212727d1cfa3159134fe69f8a6c9f2f1344209844886933d040b38fa70a4a11142238f291f3a05a41ee83db1e821a2c34381671f2e1e4c31b87cd0172261c16d83af05ee0d241a687009f4f0f741ed8c891f3a1a1c7d58fa6978729d45e18a3e9f5b2bcc5778af114f23e145214fab9912143c29885331e9e3414493891111be0b147d486e90dee007c71e89c71a9d3ea66a687e713ed3e9e7ce84251f2e1e4c31b87cd0c660aec00b80131c92261c4fb8ee71222241449685870bf214443318da118213e9614580729f472ad42c48ada9f432c5c55a8b1d15b62c3c22e85110cc61cec6284d5f88ba357a7cfcac1156e29cc5508abf143e3dfc5614f9d811e18147ad4f9b962e3e6638e8b1c9f2f1e4c2f085df01723e4a7cac5b113153e4e3028413011539b67368a549f232a1c1928a6c8c6318c400b801313153e3e208847c9f1b1444628402d8de200b27c5c013003d3e262cd8acc9f0f3cbc4934f8583fa2d927c1c7e115e520d616488349ef72c7457c87eb16413dae31b85df1e9f14c4299808a9357005c00989ab089d1eb67a787b10f5a2a5a7a7ca9f0f6a2c5a0b4c0af02d132266448a9d0f6a2c5279bc2c51acf14444e343ef8a6214cc044416782ce0fbc6b38f7d1e9d059e1f78d671efa005414f82a5055a3dac33a868b0e263dec3028f291e6e05ac0b387c51e661e642034f8195662c545868ad9163628c47bf8a8480632c245258aaf150228b40188ad49eff03bc7434f7d833e065c5ba4f7b8a4a00642a881691e513dae7b5867f1cad3dae0468d670a4a007400c8f2902aa05a40378f670895359e1f7801d1ace3dac33a868b1ef23dec00a8151033e) (ReplayFast.packedGroup 6 0x9943b6823100c20bdc6c385250aa203541188f8704623cd217bc0d501b61db416582f68edb0b2c3b2c6870f251216165879285ef11041d18073070a098c7c3402784ca0b2c03082f709b212141d1868b11ee308c0a9802685ef099403082f70eca08c46df8f351f0d1d96132868b12a61342013c2cb0736009a2afc7111abe1db2268c26504623cca17bc2cb09a22dec1d1868b070a23dc1ba81530eca099c1318f9284cb157c13282f6916b1c6c5494891970e30bc43e48419b1a0e922afc2f717b20bdc3d286f50a1a1ef2227cfa115910eee51a8b8114a50bde24e87a500c20eec17b86e90dde361c22581af00de13642928f1b0f261aac3e843bb8f4a2f643de87bf09b2121442082890d0e35ea17bc0610f4a1afc1dd852505ee113c24d84950df624543cf8ccb063e0d341a087d3119218544488b0315ee2c345278ad914d62a142af8a30912323241f7849915fe292c5798ad514ce2a04516855f8cb6076c0fe859318b230bc2af44998fd235fa227c5251b0e112c24c806f1d3218e431b89cf01be393c49243ef9ae62c2217bc7a50776149403086870d161bdc37a84470f26332c3e987d10c2a18e4319863705ee0fbc3bd844f1d62175c4488f81101300c43f48aef0fd22a9c5668a79144a3dfc57843ef90121e641f78f1b18c21792018caaf15e62b54533858f006122466af89ab00260b6a227c5250aa2224405888b505b61d7c00a42f798120d341d7854b05ed0fbe3cc87d30fa222d431c86370ebe3bb4009801505b50eee03087a507de113c0d7806f00e2126c37d8c090fa61f441dd86391bfa0ffc2018359013d268e28889a28bc7178c57949a38b0e038a1f7c7a500c21a1c34586f51af614347cb806f1e361e4c3e987d10c7218dc1f789a30ed1338e6718aa31f122ada791cb1b0bf22bca78dc7910bca357462d4ef190da3042624cb0d15b22c6c57b8c4915653bb64db89bf06353b9627c82b89d2302cc01f4d379e8a2c8246dcd3715910ace26188da85170acc1454e8f9bce0c6a302c5e10bca18dc3024e8195a2305c5144e71938e2852086c66502192e363d58b8c97af2f5c3534c6182d63182700ca71173229f26e7c2c505d5303e5788b6515dd0fbe3c88c9107dd159e0ba856693473e5c4d18d5f002922d63028c0f1169367e1628a829b1b02b401f4d8b8fd63cfa5efcbdf157935f653d8f1b14fd357e38882a70e2d0cc61928331143109863af82610e2534b600a8f2e9a3f0ad41ff4b4996922bb2607c4f70c092e361ca836e935719fc79148918bbe22442f2499b95b22c345cc8ab2919323247384891833205a23eccaf5145e167c5624631953a0f0c542400f826e266c00744999b0e112c26c85de8703076c53542658f7a17fc24240df80260552030c06109b2037c13285310826105c1c083730c6210fc3ec849900da045430947498e921d0c39e8b068e932c243a48b108c63037c13283810a620dcc20b841300c21f6424c8b8d196d1266420849c84cb224406f806109b2303c13286870d161ba46bd8eb107aa18c2132cc0f00c2136406f8d9f089e112c2ff8eb1093212741f383e913560992607c06109b2224406f8c0f0d0e1a2c6bd85ff07aa1272607c06109b20dc4227489181be01841398c0e8fb314c468f87d88703105c20985310e2e395c5a283810bce067c4484d1f87ce18dc00b4c6f94f60c945304c0f9f62037a5eac2670e2d1f667ce85e684cb09943ec4373833e0dca5d5cd2d159d26ae31b875d18dd24563198f5c86eb0b2c1ba46319cae099c389871709861db22edc3810bcd09ce5c6884081bf018426c80df0d0e1a2c1398e570bb624543188bd51af524560b38c8b033e005a404c549175518c660785db84e6037c3438e570d16018426c880902ce176c6bd85250c021524758879307b630241ef82650c6120262eb87cd0e21176e030827302ce176c2ff8f328c630b6c62d88590025059e29881668bb726ac593827301be1a1c72b868b00c213642f484250d7e143437586f9122a18c43c885330bb61c443ae8d1f04460f7c73c80151011347e1f68e8107f6379c404c9bf1dce35347988809125918c672b84d907be223c309816d0bce130c3184915922a1e442ed8c230e2e184c03982830f7d24563c98c7b059e2454772891c99331e4c63d82cf010d26ae13980df0d0e395c030852b0f26059c4d585491d6215f40cd80b504ca00fa0b3c01b098a059a4d5c50d175612547ae427384e60fde447849c86ff2c643f18af484e7037c139843f0872104400e801b06fe067c03085d50c2a1a2c34384d90bd2109435f86330f9a18dc3c98f07111a0b6c35e800d0c2605dc0bc82f71e661bdc1a98f9f1cfa3e0476e85111822230446384eb0ffe15846af871d1ea109ce03089ab0bfe127403089ab1d6217fc2a480df06fe067c34586371e661e7c1ee83f107ee00541394c73859a0b3c4c547a5911e3cca1bfc0610f4a006c298837e984705dc0bc82f48f4b01844d587a517a92f867788a9c97ab17fc24e47a580c226ac30080df0a4a1a1c1b9879318b61e925bbca8d01de286a5accb1515662b645868e0d16352d5615687ce9357037c345868700c2223c4d54809901230424d5c4d91ea91e962f38b770c090d2616289c681bf018415280df033e175c1a487a5168a224627e80168f4b0a9403080df0bae)) (q (ReplayFast.packedGroup 6 0x29cc5298bb1143131ce530865b14c52e2e047808d0ed123d63318ef68b5f13ec47a42b39bde0acc73440b58a4a2e2c2d78d731c5a154c4e58c73137e03fc05a80dc9e8b3d9c3eb4d2d8fa60ab46964f078fa60ab47a24d2d9e0e0fb46964e658eba32da5fccf631eba2a0248ac5fd0c0214942d78d73122a39942368bf89f070f741ef8e489eff005c696c0131a593df654e8ac715b22a1428882c51045184e1f480870a66184a7bac9db072a3a4a148c7ab052100865ba8021032e05a27b3c6711cae1c4c4b086929def1ed477b4f5d858a235273ac9fd1cea27927adc015002e23aa7aac3e50fa521ae7aa8aa88bb317644354f5595f62af40d78ace81bf037c00b8bf89e8f0fac3e84f4587da39227a1c6330336065c2f38d73139d3d061aa84049e6b323404440338cfa13140194c4d80da3132798c3df0c721f524c7c531131d3cbe07d803e8b570e3c1d082e3057e2a7a2d2c5ab0b4a2aea791c325150132ee3d88cba9e371c6c54b449f8146127a77bc2bf10450c2e442830a9dd314445394ecd802e27da29cc8ef10d214e446a4ecb95220afc52f436f849a0dba73ac09b012a27b422e848e9c37073c70d4e69803a19f4774491d925a17e448e45db8bb61c52646c67f1919184e16c86129c833ac47664b8b8cfa13145c54d4f8026353a6e1c7b11b85263e33e898e9b7f00ec01c86a483df0a040f74da3804e2cba6c7ce41161935fe06a8020965f16f4597484185921a4c17986730cea2102597c525165d35ce2c184970af90c0e2ca845d06062dca6b3ca59064a29ca626c52501b63132148c395057e0daa0fdc1fb052118be31787ca9a9b0cb408f4d0585a23bda67eceb116e93166559845d15b109ce13987bc8abf14c426284230e2213ec2af4c4d9d6215525c5c46d0845184e0a98b8b1b9a0e1c2f38eb102f2134c30949138d26259448981ec9847004c6a64c15802a005c0098ee70b2a243a5ebc2d11b1d2d8e73a81ec939f25b42c14949802e26fc4a4486b9b9a3ac2158c70b10d60ac2159c0711cd10706159859d03810d9619082bd03fa0d92489c289071124161a68996900b1ba465b47df8a62005c0a885e68bff28fc5688ad314ea07f47b244d181121da2228cabb0a0a2a82132cabb14862bc46b38a7880c328f40fe8a72804f009c03087d307ed07960f282f2829b196c11d4027804e13643d2814d00c20fdc26884510df60992268c3f700c2009c3d284d9029a1bdc132c88f0c2601b40b981790c0905363d2802709b201842ff8265029a18cc24e42658dd21bbc22584d10939053601385ff1d6218042a487a50bb21364030879f029a332c1ab8c930dfe10dc13285c9073a09fc20145d585061c5a2e4c39d0711107e402845d189905360138eb100c21e942ec85d50c2a1ba43b2843f04ca053416c891d003e24d44938905083e17223edcaed16c62bca268c6370c720ee400b42638fbe3e0a0a6c2d704c60e32013c0270a62104c3de814d0bbd11062688a6a829b009c20984170066368c030814d093a110465b4605880637f43e844418c7214c4302801b139e01bc209801d0d161d943ed834108811f6e16d834d075e3e9a12fc4fd0ed505360138413082e00cc29885e51aba053424e863704be005a2eecaed0fd22bfa268cab3158e293c5818af7026228c224dcac315aa2a042108a2c89330b2c1cd834d053510f637b8cb684bf097c65b429b870a0a6c1ff425f8d1610f41ce825f00e5110663089ce85672a842d38aba851711742c48f8c84bf097c14541c18b422a9a0d7c511173100ce2988d5d0566357c00b402780c21ef401387d30939009e1328da30f7a00cc1ae802700c2109430a84d11a1e36fc6ae85dd0c6e18cc3e88de717ae0b5c60980150eca09a41c28793073a07040d7849b0df611043cf877b06b23d0c24c824594ce2bcc56a8ac304da2a046f98a2c835f09140d745dd84ca00cc3de84d11a1e36fc2ee82d70eca32da227cfa3089d177649389130fb6007a268c06104ca177424e84d117af24746fb892696f72bfc58287e315d926ae67e8b04924b2c5c57887e31621091637f8ccb056a0d5c122490d94fe2b4c2108a2a89130e0c38b441f884a1afc34386f70dea051c20f88e9121e363c282858f08ba07f424488a5175a13ac35287851d35177604185dd0461236616b8c1484630b5c11844d18c720b640a985451f5d0e8e33f8f86870305441c6416389f213f435e403384ca0d740138061084a1e343c885250a66368c1c083a3035e2dec37d84d10106357c4868041007e23ac01988d90116021c765801f11d20c744ef872d02c513467a083a38a4a368c1c085330a561e443c6826500c2109435f86f70dea3e5c1d180830e2224b4020890f007e3b2c49a801f11d21ce42c4831d08ba2474682850503fa2f5a1d1c7bd1b4614941c086f5004e018435f83a309a2127247bcb1d14a22a1c3b6c2bd138d134634587910f1a13423a2c0f716b113463e987d10c6e32443b443a38a6614ac3c8850f121a0104487803f124e3b2c49a801f12220c7422e87a71a0a0af472c43818dd21bbc0d743758702293a17bc71b122109b67918ac2846309b41c6402784ca01841658027046213642a68eb107461d141ba4231804e149413282cb046213443b682f70936152c3cc8d8705e61e4c6df81c11f0d0bde01385250aa2) (q (ReplayFast.packedGroup 6 0x189418f835706820d6434480df15ee2bb45488af914be290c53c8ea7133e0f0c5e48c9a81bf232406f879b0b6a110206fc8550c6217e406f48918cb610c424f462580421e72220c44110aa18943ee8a9e8c4b1f744488f69160a29443128ab481bf232442a863101be3d6452a8e6d177a286a318cb2315b218c446640df9ed21f744488a8714a20c8406f48cd919225fc4e48a0d16062c8c5428a4f1be229ac32d8f770642241a448c3951ed121567d18ac690831e741ac85c50f351d160108bd08d133ebc586464d951a28e45448a1b08ba14140228ddc8c87117428282e88c3f1e7c09785c48993006c29984c90bcd17fe2e08ccc89e716d43bd449f9b4214ea010c88f00410ace3f18aee84772dec38d892482db3c6c54941678dee0cec1598c5480430084033cb09161a1fa457740218f4a1afc03386f50dee12740b3816d00422acc5278ad915ee11742c78ccb1f7a1d14787402180423efc46487a500ce05b437a849d0dee08ec64484ff09e61e9429281670d7e1f4c3e783bd1c9a13dc2f3813902262a345378a8908ba127a089c113111623343f48fac89e7059c3d28ad514962abc5798a811622332c0fe8663006228b43268d0084771274013823a89d3073c68944718bfe2e545e1426186420cb450c416d80421e9403386f5093a059c35f8fbf1192098458d8ac715662b64288845d1f7a05b2130c7a500ce1bd424e81671f7e009c274823b9f821fa43e987cf12be0f741ef875d131e27da0b6cc891cb22c520a6c663016b207c11d40678f4a019c292814d0b622e945d3849d02ce3d5c238846d0a9e154c48a8d8d1d6219fc13080b4829b1e94033852500421afc0a685bb0df612740b68a9d16362c0c5278a6b06ea196c15f8839150a0c847de8c2f162a23e47c2416d8bba00843d2814d0df6019c24e85bb0e5a05b2268c8c9146a294c1dd8b9517e105b632d85250d7e2a6456a8a4b14ce076c15f883919961e7c3e98a81145a0c7c1de8890829b12740b685dd0e5a053224fcccb1f661f4c50d8a97077a03bc1918ea4829b1e94033849d00421afc56a8aff155e299c41c8a8119961f4c3e78a2d077a1ce46368b950299019e3d2849d00ce14ac68481678a56398a033c021093e12740b3806702db2c6c5818fbd1c95019e3d286fb1192399c3d5806715fe2af45228a7b159e14444e384d080cf1e9437d86bf0e5a196c54c87ab180e019a0b3c6bf02ce127c01088c9093a1afc0b68aff157a2a4c5548acf0f5611742888e5909a33ee457e416d893a008435f816d0f9d127e24e87cf093e3994783449f8e4624dc69643a3802623aa0b6c7390e5a196c54c8ad51ec62abc53387ab029a0afc40f4167960609f456341558cfa0e8a06fcac915b60fcc519402182da009c24e80210f4a0d340b68eb102aa009c0f58d130bfa14940f28c4d02ce035442a80de83cb19d4321416783d63c74349402180421f4a0aac16d02ce127c0138155196d037e043808b0112037a0aac7a50a4a31ec1a88d730df631340f281551f0d127e0b3816d09e6009c3d286fb1f520d442928c4d02aa079463d8f8683cb35fc16780d503ca3ac20aac98f02aa11320b3c16d0f4a1bfc2688cb7004e149463d85bb165e153c2a9804d0bfa035424f81670fa5127e021808b093d13460b684d1196d157e3a4873b162d134601387a50dfe16ec292855301aa31ec7c3867d0abd0ace344884082db1e9430f8027093a0acc7de834d1e621f4c3e78f8309ee05b43c686890bce05a478e416d89ee1a4c0f184d11ed6179c3c9816d18b522e60f18d788567127430f8fbf056616bc274cc890f4a1bdc37a86bf0f9e1ce47db87e915222bc455386630bbd0ace30f86711f7e12743d286f51e8a14ac27482b30f2616e478f8c99090622e27a2c49d0f4a187c37a80271f823d143af875d089a263c3f487d307be27da7a2c0271e893f064af87d30f9e263c1ef83dd0eba3e2e00a8f8a9f7f20e424e4ddd9bba1a7a7dbca991622198c0334f438e3a2ab24c2c2cd130935ce29587a51ae61bec731c7d30b5e1f3c7a18e51055a25226b9c52b0f4a1bfc684c5b51ae6398c2bd4c4988622ad230fcfb7196d09f657b8ad90b0e144432d8b1b141a27244bf8ab3086211742828d8518920ba430f8623114e22944778bad1752053413e8d089f6f3edc24e8fbd8fa61f3c3ae8f829f6f3edc65b406794962a045fc80669f772aec3f48ac29f6f3ec47db8f6e9f731f4c3e783dd07be1d747adc0131eb53ede3e987cf07ba0f7c3ae8f7e9f671f4c3e783dd07be1d747494fb18f9212727d7cb0f0fba2bba007c0d906a616fc0074fa98b6213a2185ca0301de0c9c18588d69c37211c42248ed88620d8415d882311da23045d48e1b0a7d0d8621882f105de02fc0e783609f4f06ec02045df94862b3455d8a7908ba14442ef44e98a5613a42be4fa38fba2b224b6c01b020d13a62bd896d09d116be3e785af0fa53cc65c58f309f430c8453445df858a207c74445af8b5e3932274c5df09d2179a7cfc0ef1f3b0c9c1844f95857e39627c9c3dd07be308a68dcd1b15ad07860f086929f1b291c5248663147a28fc5248a350a223bda264c4f709913e265698b8714553d7654a8a9915122a5c6fa8a8c89a314cc2988f4f09a139a6568873b15a90556047801b097e05542f34e2d94c21c6c5334def94f2) (ReplayFast.packedGroup 6 0x2c5452786630d9a314c55986f51a521fec5188261150a03bc15e81fd0f06271a1b6c88f00ce0fdc1ea854517c2230c3098e49002e0db2281c5110a05184e2a280151ef2184a696cd430f3934ae34980270d1d32662a288c30c263b9a5ebc5451186184c71e4085936e005c4df89df17ae021263fcdcd04e12fe622e8c7e97c318e41f487d2979f0af453c4ba384e6019a4e9c03b006e00e46f147df8986151472483e90c250e8e26183a30c263d6c2a2c9d305b2054c2a2461382a208c430943a387ce3de41f480170745184e04686390c2613143ef49d38ebe09ac4e9867d0bb7131438c44c38c6e230c261875d17463d3c2ed477f8cfa380a1a1c7ab0f622c8a033c0670f4909f643e830880cf223c033834304fa37441fb86630cb6223c3c3877f01be18dc31c8c99179e3e0c58a8e4f1c912f3e06f86370c720d343ce86bf1b8234ac30a85dd17a61bd401382650fd22f3a132caf304ca2d747664bcf96222a045258aaf1ea207f40d788d317261a9c39c8b7f9ece1f42351c7e914cd177e31b86391cf2393c4ed427d84fa223c033427d9ba2223c24e888f01be185431b863904fa2f84696427d9b820d343ce8c09179e09f47628d2a84fb1afc2c2851104fa2f4c37a86a30f562dfc2ef8aa696ff1eac3f48b7e8d473e0c5428a4f13362acc3e881fd11a6117439c8b930d452dfe5fc8a8114962abc7a888f91d1109f6288858504fa1eac6fb8a79058a35e45bf82ea84fb14442c2827c9bef1eac2fc87e91bed37061a683db1b822504776427d9f0639245428b030fa209f43af8a31191235e26fbc5110b0a2bfc54089391af22abc2e08a2c979f30845638ac307ba1f443af8bce9ba3297c5338dd11be31f8c5364dd181be299c31b86391cf2276c3e8875f14ca223c77f4d7f857639cc4644d79858a386c60b494185561f421a1c9410f49084e1a182129a130d5c5dd4bfb8e861f2a4a0cbfb1282223c68480669aeb2bbc3f48b089a13223c684849c9ae71fbc6364d098c6e18e44478d089a5b2a5c5ae8e929a572b4c5ae8ee69a13198c66b83dd0fa21d7c58a8b111a031fa45784cd78026005c76680151bee392264ccf6116ba30824a0cbfb19322bbc4a08b0f111e1f7458649418c6e18e45688abf152a2bbc30a894119ae223c5864c9999322fea679cacd0fc62b52674c7e3153d32661fb86390c6e326454c8e9307ba1f443af888f152e1c7454e4c998c6e18e464c8615128233a477383dd0fa21d7c4478ee099d3223c6748af315ee3b341ee87d10ebe3d7a674c51106b2161c66b8f830f3a1e7c3e886bf0b821ce4628845d1565335e2c3851106b20afc3d582eb0fd23d444c08f7f0e462d761ee8e4e928318e431b8615111e39f44a08acd15b21fa456a4941857e14444a08e491f0628c43e88de70ebe322458a88d51002233c5428d1d06822d724a0c511057e0e543d588d50f16233c43c8d1d01ca335c5128ecd182e2e0c53c89411485335e15f85110f56208c46085f9176a1fa45164c9998420f743e8875f111e313a63dcbb51465316e3ee8ad898ab28cc60b8a869843004c00b8c20989b08bc3b98e0e921f004c00b8015121d30162108c051be530b61ad8bd29843005449649258e762b0242bc6fb10ad0ade28d846105d5079e15b81e71249301e221807297f7037c3d245fb819a17ec29e4bc9819a14f2181c6cf06050f4628883d0971b0fac5c64bc38d9a3e12522c5131489269e5ec89a6975f1d5c33b836306be1f3c31e8e57130d076636381d884a71ecc12946438cc6396a1e8c59b0c85059e610816685630264158429b87a20a6a5c6c7631d0912d633d84b496f707f47544b2f8da635d224cc3d10931024e2d18092948b1ea476749f7934e33a20d7c589035d274e3af8f348abf1a5c2af49cf857e2e324cfc7ab1ea5263e33d8bfa87af0cf41eb46c38d861e5a4a8c58f12a120d62928e9883c319d40f04335866a20d24b8c2cd1dbd15de2bb89d29293104c4b84915902620445a589150fd924961aa8e0a923b03342fd8dec922b1d1c10086a0919b39f47b18ad5145a366466b48039d0229f206fc88f01bd16be57f8a67145a2abc0988a4a89e330b455b40df81be12740cdc0210f361f3c2d787d31ca21d7c0cd424b84961b4c3658a4a84972abc3668a3a848f13c40f482258496091c15a82248d1319c462a44f183c6200a06fc02117a200843fd88c901be13c45868ac715b22a142888b1b093a3ef46338c89162a271c52744f1893a232406f80210fa61f3c3cd879d18ce257c1de83dd07be0c7c1ac85c509e21d7434444f186b2013418f8739119232243b48f3709e212842128471119a0e547d5447195a22b5451f86cd08e123361ac831f1f7614446e88d2b142a28ac51689c7145121562e08cdc8e8b0d643ce46899eea005c73c8ee7002a004c484891d07e624b2268c67109a118c665a85c48c4b19c467944d18d1e1a347cb83759abe258438b4093865a024a06fc02101be20e43e987cf077a1ce43128a9d161a2b1c5818fbd16362a1432d86c10f3a1e6c13e8c890b5e0b1418f834d06ae28c47be84d106ea21bc5c8462581be1f3c39c88390c4a0c7c1a683571cce17743968b0914ce2a04525865b133e1b1c5d78b8084fb2c3458d86c10b72170413e419b8a5616d44a481970336273c2f34441851201ca06fc0210e8a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x845ec8f3289ff1b8455444c98dae2c0225fc66f1a15066e1f583b88233034c2a941139b0e1c52084c5bf1c0d02e62dd8d08804311240108c7701ba005c00989b7002a02e4021827a81bb18dc17340b9804231dc5ec8449002600547da402197b2112466585250172196406e80910c6e30cc41c87d30f9e066c01083bd0e721d7427b8bd10f3a1e6c64485e711920c7c1ab85850b7604e4238882102122c345278ab3150a11dc5184109919204245848a950226298a084c8c909fe04245258a2d155e11dc54041098226193454840dd81ba02e43c7865917b21124665801307ba2d740b887d30fa2387461586150c66379c150811902aa39cc08441558dea2faa084cf8102122f440188d7f1d3e00c47a1871d190e2b4c5248477145504267c086ab01aa202206ec4490a4a037431b8c33097d037606e80b917b21124665810902aa13240448675196d132605c80dd17b219cc65b4155802a005c3b489df0d021f4463383d50c720b1446f40dd81721d5433881548173112429287930172006416b80dd002a18dc25fc7cf09ee39aa06ec449017212fc292879317b206fc166801919960f743e882a101ba1aac6e040dd8ace037225fcb5d002a18dc49b40b98a4a1e4c22484bf0172175c3be863718521f3c2fe84c88efb149422484bf0f2602e42eb8bd90162332c00983dd0fa20a84355879b196e1a342a48f288d57149401385550aa6139c45545d796ba004c31b8858897f112429285d70c6e022c25f8c331cd5175e29287930892332c08485d70eaa2d7400b8e3d1c921aac4748c671efd1aae4ef8ccb1212005c4b4893501de007c15d86cd064e07f4184888111062e4c42386ab0efa243c4aec47708ba1e14501477d8dea3dfa3adc5930d9a2fe2355c9df1996242400b8969126a03bc5e8879b05b616142dd83d50fa2243c39c8b728213112441c83db068218cc3e881091d1d175e2248ccb0bae0d5c3cf85b10b7605c400b89091c7a1da44ef8ee7121e007c48887cf01de1854743417186ae0f7462982b50fa610140b88c928baf14943c982bb0892332c31c83dd01121f4c3e8863305421aac22685d717a20b6c08a877d196d175e29286ff19a2009c2eb85550a9e159c3cc8f088d57332c21b85bb18123c1231ccd4f002e242471e876913be007c4888bc30fa207f41938901077a32fa24cc3db068232ba23bc45d03fa0c9c0778e1f1d11112631c895c882f1d6c68b42f788fa33c2139c68f0d1a07b4038844884332a2454c86e5147101061398be104e600f420b86330c6e010437782f708ee086217bc01d002a11f43b18c8e843309cc20b803d00821ba431b86ab002e26dc7ad801f008609ec17b404184e6105c31b803d0432010423bc6ab0025086633d82d7002a3de43b18218808309cc20b8637007a11dc3378041093233c223bc273082e18dc01e84770d570f9c1dc4477802e3d6c00f80410e3636f220bc273007a38bc721841708ee0b9c00a4477807a1ba413984770d561f3a23bce43007a09cc7178477002e261c7ad801f0eae0bda721c03d04e638bc17380129c5f0f9c7414417882e005423bc03d05ce09ca20bc273007a105c33c866f1b7a007c044808b0e363d6a20bc041082e34b47418016882f1d8423b86b4824f19bc3c684750b6a105c2bf87a1024e0132714c08d010e0b6463f436d86da1e72711c8db1a3d382e27c84fd0d69380e58e8b050dae2ad263fcc7f071937de5308acf14f631b45134dd19b42299a6e0c68f196d36865618f631b1f2bfc5168a4b01262aba328c651158531ee5648c7b15b535c6557873d1559358e6978b049a872b1c57b858715b109ce139849c9a5b33c44468b9f0d6d010602080430d712dae5b580729a3f2b2455a8a6d14a228cc0498b048b5f16bc57946518e7a2b021c0c65115f1086635b821903860e047594cf18d72379c35a4c998d6e13ec35c4c5b8a221a6a08cc2d90231314e1ab8d1e989f3ba453a48f7962e23dc5364c21857a388a06fc35b18f100f601e83f70c6630cc06f4bd788a612925b3c973137a28045b3496b92d626d44fc8b66979f045424e4ba386462e42033c101068e019c678493d8cea38ba461c78901251f7e16b8d628f4f032c09144d589aa2a842cf8a1c89ab166c2d48a1e894b129425184d50145184e37d860586b635c2123c6f706a2091a2f0c24b1612291c3728aaa8bbf0d145e945458bce39bc2f044178946105c72344c3819601a224cc4110d1907c614481f0841f0404107438b8b6a3422033c88d063100fe01f8041063100f6033803d07160f5408a8ad919323b721d1c171013d0e2e01e8acd15b6223c62d42659b422ec201ec067007a254c1cd834d07ee0f543ce849907fe0904142403d84ca00f45d18cb6810b29447218a32807b0994033888f07ee0f543e984c30a8a1f7c5f083a317ae18542ef8613002e3b3461089bf010a17e400989391be600f4487890906b2170409a426584ca0d3403382cb07360bc44a981eb127a0fdc60483d50c0a04a4696436d86b21712132c88f06da313c1b6888f1b1e019c1fb836d1e620f543e887d30c6e379c6298c670f4e297c1c58bcf04c91e9e288806707ee0db479883d50fa21f4c31b8de718a61ce430a888f0b0e230c3f48a67048a2c4454082bd1a52198c3d38f5105d5314e1a08e28918714446338a6b1636) (ReplayFast.packedGroup 6 0xd2e1a58c2a816b146405a44ff8ce213be3de868d09b21dd2224c3ed002d0c164928ac2860710c450e41fb89de12920fbc4ff155106263d9890a81bb19c46b04047922e2d5c0fe8329123e2e4c36886a10f0e0c2418281890cca1a9c0fb84eb04220c0c07780f11bb61fb402381fa80871ce470b401f8bd6144c5de40179d9a004c61187eb089100565ee86c90a322e6422e88fd0c521d1a009c017002a004c00f8c15002a004c00b89bf136e23444ed8043197e24a2021c0150026005c00f8535101203740108043103619044fb87690f9d14d600b8015002614d447480dd173514d600b8015002623ac00f80431c7a1b044ac853481bb010c71e80150026005c00f89bf136e1afc46889db12b232fc4ef80dd121e1bec37a8d4f11d614d60fe832103b63dfc49382db10d230d216dc85d11f2313206ec0150026005c00f8809008638f440d8ee708ba1afc01089f30a3200540098017003e16b416d80dd0ed21cec33187cf0c2a314216dc9b7137e32fc468802113e6010c71e881b1dce00540098017003e1d547668641125a14d430b8d8518663d6c16d814691a300540098017003e2efc404ce490fd23b32021c80900863bba404c015002e004c5f1801e80c7018c3534043802e005400980431011206e00a80170026007c4688ecd0fd2249c3f18eef0b72242440d892d198e277c5df89db004227cc6ea88cb199b21e42378c20998f3b3400a8013002e007c4df89b70fc63bbc65fc34113170f6c18d48d1802e004c00a898b0a5627cc40d892d1d9a007c1e48c090ef624244ed89df1baa232c43c8c21071e1fa4468495d83fa0c8415e80ef12ba26ee3f78e14903716c440d45ad8b5a243c4dd8585002e0054009881b1dce163c76645ad8b5a26ec00b8015002626fc0218bcb1dce3b342c98ccb121130567778be38fc63b324ddc015002e004c49685ad0b0a1e7c766859f06b2242240dc523131516b66118015002e004c02189bf1376243c60a85a10b5a24b440d89089377308c00a80170026010c4df8ecd137616745e5892c8a37146c33488d4969f154c26c88c48e8f03c45a786a70d4a1d1c686493b97c624ec3f18b04927711ac65f893b0fc628ca65fcd310fc62ad249dc59f0bd6144c49d84310a0a14ec46387ff1a221f8c5284c958cde3354649ce9d0d7117560bc867d0d26136420985d500e5323e0108ae4948b27c40108a1089c71ea400380a5148a36b427184b096f3188430b8a87004229da505c7e3150d1d6e28f875a8473335423c8d550cde1ba460c81bb047209ca4d1c25706d5048641e812091b7236c01082499346092455b49a384922de2185ca1b15122a3451c8f590615048e71c8122932f016413c41098b62148c4d140b98b62148c05c8bef0f3e042437b86f106a20d140568997134736c45d249978b62148c4cb8059811e067402c8ba6932f09e408385510036181c22540ad8a46154c78280ad003620b65d28ee50afd1cde077859311e504662df8529023119fe4a88aea826b040409a4655950e2c3c0fe8e148a3f229427589508a3b115c22d8b4c881331745748af70bd62b1a1d3c4d5154e168c51243618cd623520e9c51f103903d6378879c807f0d1c30b82c903a62c445df8b1b0bda00fc5d08aaf199e2b0c49c8b090cee1bc4505403f83a62c4401f8ccf0cfe0b242ac85cb1c4900fe3418bbf163617b43d481d305920d1c17c81110a32185c4cb80bf01b20344561803f0b0e300c20488c110a2173c2e88c03118213ac2818d1d0a3a13840c280f5105a22c439b84b083a715640e9886d191213720e9c7b30cba0b241a385190c2e15644bb89c1140a233c6478ccd0bfe1954667858519122abc35f8ac3118225442f584310e4a0d844288b0913460e9c2e785d10de22a6425787271496074c6584c8f8e061a0c65b4c898b9616142e085bf155e2b0c21885eb1e4931d60ce8640980f079c60344238f1e1e442114c5387be1002624cba1177e3cca323cadf0e5a2b92320c6410042191a615c3b10801092628985111595085610a82b50491142e239850b09412fe65728af311e62b525f0c0210c821f52505ca0b042e391206dc0db00da0d3464a87911daa10fc2aa860909392dce1a68c94826f036c1a985bf1d5e04da5a8c51315d5261e0108a8e92d319c434981eb03c63a54269807284c7098c7bd4911959231245824449802e3e2a06ec0170026005448840218042223c3d2803d01ba31dc2248cd6926f06ac7a049358b0a331c671454582a215122d2c5a5143e167451248f181fe37aa102c7470409237e0e1821e8dc31ff440887f50dc203c414b4281850209c2102c2051c1d1b8e01d803711e226a2370c70b0fda03c414946db8dc21b8c51d4331813a2c641988afe813b02746d48a4c89ff1c6c55644c989922c6457f86db155d132627f84c9156122ae55d8b5115d9216600d885889ff1b5427f485988da3a82311caef0d922bca060c623018120be5ca8bc290431ed432e82ea90131f5c7ad89b704f6346448847d78dd219bc67844178cee1bc420b477d9af228ba367ca910b0e2a32355c65d1ded11462288ac28c9b3e3c3464639956e2b0c5508df5157d18de33b882e8c6727646c989d486631b74525432b86620cac50b41979716065c3eb45e786aa31d215bc665056d175e36486cf155d159e028812e8043)) (q (ReplayFast.packedGroup 6 0x148c4db81b10a56143c3c68ddb02be2b245758a33156a260c4e68a11163a375446088c709661ffc24e8303161e221c6de8b050e36311c398872f162e202422b87bf18562a7c66e838f171e32cc658836f0e2d221e291817102be14ac6ed849d15922bac5198dd5119621e40658a51065a16ac3df430394661a645288d1f065a1ba43fd868f039e2e420afc523178e057c295817f8fc62b920afc50f136e148c0b88ddb09aa06c43d785eb0c360c0c6f0849d0fc637045578977138228145168a4b1622032c6ea832d008a23044658851107a21e42e785d1110e047c25784ab02be029c3fc85150cda210c0bf4de18fc6363a181c5eb0f5e148c4db850f06ae36f41818bdb0ade12743f18aff1612196c6bf8b69822a2a622b7c9b716d215bc1fc4ddb9be2299a6d8c2bd17792e4657c8ac915d628cc5c88a86860713545d8853b0606289a666cae5155e28b45338a990b46150a648cae50f662c4261cc7b315d1242e35f86cb049639840ef8aa88ebf36c4578456d94f2290c578876d15e50fee3ae875f002d0fd61fd847b131d05c66518ddb0a4614ac4db87910a1e1e340b8890b0c2a15b431e863b0f361e7c00b86bf063e0d5c5ae83dd0fa21ce41538c91039e0d941fa8ac11456299453f8b91857a007a1b2ca2315c22ae45528a5d14ee0d9452043f58f660fd45318a67146a294c4e3871d1192045453543f58f660fd453982bd1ba50fd63d985eb07ea36a46f7866307770af41dd43f59182232c5ed885110f20fd46d68b9102720e34464490b8a4605c426a8ddb0a561e343e98c3307be0f7446480171ca2242c5408a7d14e629dc50c8a5314e2141436580cb1baa231c46587ff10f23c5c6338a37065a344459b82e49217376c3e983df07ba005c72887cf18660ef439c852302e21354295850f121628a45708abf14c636a454a83230a86232c6668b0c9217335c4648c3918ce206441188c11b6238b46f0890b15c9378679e85eb1baa3ce44874db19b622b0261cc5e11ba60eec3318a4914562b8c532832d1baa30e45c243bb91aa208c47c88c117020eec50a8dd5148105c66ed852b0a1e2bbc56e8a5f14f2371c15e8de10b5a2d740b88af115e6271c5214de19bb629e415e852b15ba371c28787d311d639445798af1138e290c63387da9bb71dec2b68838925b24b45644dd7945639c45144dd3958628f45608abf138e29ca6e0cc67134e1a6e006869a9b7b1bdc0ef492595ca28b400f8a668c0b1bdc302824706a224926d8ca2b15c637545324da994522b845778dd314c5369e5478a8b1436375452a425f9e26097a6c9c2c9059e3b6c6264d87895a3af2645c67706c601940cf8c8b0c8135fe15f88449af711746f08b989ac3045446443d995f6358455540fd802e03f41ec8cae9ac3298c52380931451353e55285131541350650f8513144534663c487850a322a945208a2314ee11dc5704d1795b614645754d0d8732076c00f8aa69a1717ac24f47758eea296a67bca7f152e29243f78a2a99e3076c00f40bd817a021a673cd4114c1337654f82bf14d902160428a6c99af3b1c54b87b715c52d465a88ac88acf159c2e24cd19496290c3f18a51194731dc1af8ca30771331e3e98ca387be005a64cc83913de324e60987d098f7290c3f58a4a836f199c46a81b70d490c0e1818a1e989b324c35a4ba38d7e1b3434a81e914990ce619c8c4c90f73944729887b002d27ce52d8ca30c42008453647ef81de0c9c60b87ef19b51a6e4f98ba28b03071434d44a583f612942bd8581011e3a8a626cc3d03c931160cf8640889f32742274c358dee2192615c7bd19ce1efa611c06d0c1907b633a81ec972b2e545c24969859a0b3c043400d84161ef43df800d02f225a260ac7d30fa22e2c609c4fd0c812f963f7873697c71004203829f01412e8e33887bf0f7a05e403982890baa35ea5b7c6f10c0927ce3de8b8f09b2037216cc2d9010d277e64c864d0d71276e00e80191f4e1abc347462f95f2156429b888f15d617ac2c386170c5e2ad43df83a1153e0ec453682bf111e32cc57586170b0e17ac2ac85130a6e319c1b68b0f12a2233c4368893031214ec2e78b17084a12a406e436d8dd20db4234462f8dea34a45e887fb0c5e29b24dfc2c51bae326a4dbc52f0a5a021a4c2c33d0fed04ce2df835301b204ca4acc5bf19b924b62f58aea92530d5c62249278ab2113c2b2874917c924965db804e921f2abc4998afe92171c6c56f469b987a304a1f4ca5f159a28945da8b6f0d350f9e1af83b907d20f9c00b43b986be1f4c1dc863d002d0fd65118a1914520fd4515490995ca2a045848b1107eb0af41fa460b808204543054799857a2e8a345c58d1b4e34720b3c5b90f3216c44c286e9059212041d2868b0ae2059a47ec66519ed23ae1ef83dd002d23a6347868d03d6111c03947d994661cf451545a58b4a1f62468c017043e058a418c66f0dd61dae7058cf081133b6c35e8089111914ce35b8c990ed514c62998531010d022e53b85eb14f102260cf8830810f021c0458089002d05260a485e490370e741e984028733032c2d181db06420af45c88399005d20263968115164518be46d8adb18f62dbc62a43c7878e18bc5a54775944228fc5518ab701262b3a36ccadf0db22902350c1bb043d09f6072827c8b5b18f431d80168a6b00dc01c8e151331) (ReplayFast.packedGroup 6 0x20e464c87d109fa190416482d518ea06ac629840507660ed40708dfc8007010c2de8ac3005a2c64131802115ca17ac30b8f330ab23d8c2c88111138225dc03f82851e42030400180f109b62f7427084df08be2c2463b801703563b441ef875706962c446488a670b9e0af446e8893104a0204471866b0bf6202c32b407f8086061417c85bd158600b458c826300422b942f586171e6615647b184870b2227044bb88cf108e21b4449892113fe1e5c35f8bbf14ce0af428b810f18ee01fc5888c9119f2173c42284ab0cd61974661407f8eae3b4431b40038086061417c85bd158600b458c826300422b942f586171e6615647b184870b220a1479080f108a6000c460886d17b624643cb86bf177e299c15e810f0d2e2d044288ae512ee2c4464885cf104619ac2074003805a3ccc58c80430b7a2b0c001891d177e299a001c02d1e66000c2658ef4800700b458c859104c600845728617008616f456185eb13fe2d0c6f6828501e215647b180c11e4206147998487022228144e0897700fe080c283865711ca239c48d87970006299c0678c49104e292c44d86d108cd000e58c859115ca185c2f589ff16860a1407880c11e420be450289c112ee0af4087869708ce2274451889710261fc4001843503ba093c0ff8ca90371043e35f810f1651080e45d88bd1136080c385407f834e01fc424884b1136080e3f68829112e204c23382c70cce080c12780cf086a0774361881712450a162ac8d3b17f2008458e424b8f1e0c640e383a481c3038461d4187853e0a120c2c02d16320ca41928a4b1892299a021c02d0ab2170c01687551e6500b6088802d014e332c65c85850b722b54557803d15ca2bcc30b8ac3161217ac49c8aff18ce010a087c9f71211010e557803d15ca185c5618b090bd624e457f80430882043a021ca4b1612092c5618aaf007a2b942f5845d129a233c43689ff085e109c2ae88e511a62e4c44986170a06144c50289c112ee36b42e781b702c202943f687f5109222cc280840d0962061c0c281410e06107c54c8043124d140603d85010a57069c32b44418d360dba206c8930a2636b42e781b7014a1fd467a88b3103a1a9c3a684b0859f2c24557887f0aba38544a880e502122b520a6c0e51c2904de06b86010aa1046628c814c821f2c6c3d48c8f1d2d003e06c83530b7e014409b88ad0266063c08c846b021e003c16784471bca1104179411982660d4c2df88ad031e046478c810e84db0af432d83210d8e33fa053c359014d096e2e885cf02c210345ad40a78b821e7a01fcda3007900b60168b1d04da096c1a38e0515fe0f2456a8af3014e00fc4478ae4814f096c1a389931c0a03d442f8a4b079200b46cc8af315fe2abc6678ac308622b542c48f63163a27044bb8a6703b6045454c87b1057e022438187bd111e17a45728c1101c6230432f866109d621442b28d6f0b9e36b40538ca684b72a040168b1d04b609b67a58b1a84b70f2401683590f3e366457985851d86332c7b18ac31c0a2c7408a8a990f622bfc557843115320b141e180890cee1ef444785e915ca243c460825b10a21f2c2e787391ab50226588888f0cba342c572402d87922b540108ae50a3209b458d8d25155e0d6463b8ccb022a0db43ce879f158624d454c8e8d15e62bfc21886170bd6322446084eb10a2173c254852b150215841628453093e00b4044452b87b61f4435787611df23bb226ec3e50d5e1f42136c41715020f240108ae50f521ee456a851906b2332c7028ac315e6177413685870a5613743d18a670dde1bc415e8aaf121e292c21888cb0642076c24f88790f76372a295cccb15860f2456a8af30b0e008457286170f7209b41ac8e050bba105c3d485191912230427588510ac2173c22984a9196e00b633b875716ba09ec38c86b5038600b220bc7b9068e381465b83e387b60d8a07dc0fb1dc50a9600e84791929022632e8b1080cf0d1c08080670f221fcc4db4067868e16e467d8b3d08f60a940cf80890f1e019a152c767054902262dc8b3d08f633ec0cf8067173e0b4c16a8088854b3b6c2bc8a06826b067c69640df95862c7406f8a2d17361bc437b8b09007a2bfc32d8ae50f5e37542898bdb1afe2f3c54c40df8c262b0c1528ae50a2617ac58e87af0b72037c57f82dd121e23045ed8b6f1612196c4118d7f05760af454c8a811d5a04d459e8cfb07c63592152c5b901be00f429582a518e2105c00b48878b8216ec5168dd5158518d6010849c87f329e45bc8a7486b70d6c1fc452b8a5616e407f863490130b346c94191880e0ffc0c884e68ae3312c561447f88f22dc21b7c36f004211fc3d6856f97b2010207ac35b01e914be5698a2b17ca3e221b7c36f075512ce374866f09dd0eae6408c3916290dbe08a8cd681670b441f28f550fa213f45c587691d560a9c6e4838d075602cc0ab42a9946a271c532420f8552088a0b8c71d15c504d60af89b70f220d1c09a820f00a104d62dc85230a5e0d1c09a415f8a4614bc296850f0f1a057c5128abb154e297c0b88aef06de290c0498aed0dd21a3c7d38e2b0d710dbe1ab856e82e326dc291815f15e6242c0b88af915760e9c52f8a250196370c3c8850f093a0dbc6de8dc115e215b433183410ef615c43fb8319152207cc65d88f916c90dbe55d88ab15da14fc32d88c110460454765415f82e2))) (q (q (ReplayFast.packedGroup 6 0x2b4167888b0522273c795813f102518a637a8cb68c032c3458d873b16290a9637482a48b8700841fb40278cee2fcc4b48809098a11e401384228b1b1b440c48c408a9b16c437486f501590ede1db81eb1142154c178843f12d10ede2a682f28147111437a85bb094e128c27680a285eb19cc59a40878c120edc30481eb010e0bd42a6c78f166a25a2043c60903d6153434981e1010d150e0388e3a8a5334cc2db80ff106215ea271c7eb14cd112e57282d71baa299a0b8c17115c909e613c896d0896154a268c175071111c65698e6908e1129632d843117da35fa130c261142e0c9c529436787da0244046836687db33944ef43bb95c62b045158a6514920cb42a143ad869a38121ccc401080a0eb405043678c9a1f5a1b0c5190c5203b42b242998d4a0a6434f43138b623022185c2bd03523082123c15116a508a64c78103062619e435e4219911a1aea104c0cb024506ce163836081f706cc2bf857b01fe03ec3b541b38f1a2cfc4db41af88f203520cdc49f108a10c44238195998a21aa0c2c5cf0e0e235200dc01b032a006200dce91032a006a08ec8eb0b5a1f4a027c04f030a1bbc08e87fb14dd0616300811d14de2a640c2804f033605b454b81af1d260fb41dc852915261ba43188468835f2a6402782e70ec213e42948cd5152505b65d78c8a823b013c08e86e9153205b454887e3153e03e4127810b06c613d4622411d97a20614545874514360864546858d16ee0be47ac81af009e1a5c4f0899d14aa23240658323176a23044658b5709d620f443c8e15052e0a4c08f811d0f3206cc40e8229041108663a28a1b05f22a640c28a8b009e34c454485a317a229541238a3907322a4c15282190a0a2a42123c699009d0866027866f030a1a3c0e7874514362a2451c804504322a2c52a82730f3206ec43a86b90ffe354a0c2c755153a061454c41af835e2a62112c5bf1c2506be5488ce9152217a40108a8f0bda1ef454e41818dd21342027c18114362a642e1804f0dea1d1c01e8a9513c2267454881af063e0d041a6835714de23246d38a39009a230436681fd175a2d5c18486c3170a03ac2da84a506ce114c35341af8b8638dc0274181809e34a42e1404f95321d1c2e183bb152206bc2e2877b14de2a5454483bb151a11743a38a8b007a2a3c28985c31436013c5018181119e1bdc6de8357048e21a41128a55039e1e620c0ca89143628e40228a8d08ba2a2c2c486cb13c226740fe832716ee2dec501830b1066234c0c083671aa10eee5448a91152a1b2c3a38a8b007a2a3c28985c3035e1f8c54f824f09c62a5c331871d0e762a743b38c67177e0d0452a83bb14dd1d9e54a874715161c7454e803d151e1f8c54f85c3035e286c2cd85eb0a262f4c51c8045177e29546d3832d019623044658123175a20f40d18bc3023e29bc07283db1316251424c47478b862a543a38a390ece0d045488989153206bc50d87a10b621dea3d0c7a31511028e22280a316621a5403881ec8ecf170c3b3834d13122a246658a1b15321d1c51c8a9515221e842d887a3951a33a43ad89868f4330243b3ca91153233a466585c302aa2a243a38a3914de29541908a99152a07f450d895d151a16c40568109049e039454b882f1c291d1e1ab8bd30b85021e33980868d9f1ce440646c383fa2ddc18445c38b862a4231bc4250159170e2e18a990fd21d5454e45c38b8618063008a9e8c27208c460853c8c032a443f18a988b87170c7338a9c8b872a4c54c8f1b1516170c5488bbf14aa093c0858b5d151a1b3c30a8601014e286a300ca8b007a2a3c2f58bb5180a230453784eb06820f6c42b88f301ca32ba2e1c03d151e2a4c54a8a8915322a2c38d8a97152216f41278a8c8b7b17ac1e841af86b22a5454c8ccb151600f4547879d17a60f2469486bf151a2a2430b81af11a61fa45c98a9d0d363d722bcc5bf0f4114b637b868e8a531a0c45a44e38a52335a070ca9d01c200844e1407b8a261ea42e885cf09c6051403d84b087ff0f6c19e83fe84bb09740f181568a5300843d642e5858603141724527858a1fd43f8881d1e56268a111c5b10c81083e10789410445141e0ab87928247048c29e450195ee141458d44e19b7e245212dc02504b5137e0798746802b165400a40b3804202ca265c7b51f290b6e36082da83ff15640ff44678d922e8a0cbc199032d117e6338f32850b14b4142441f8a5a2162207c935164d10360a78e28880f14c47d241378a4a04da102c6c1040903e63ab80f885ab149c6a242638f2a098a169c0211979055e29382d481ab0b4c0ab408781aa021a0a5c14b010d053e0a780868207040c04340d381a6021a068c0d1010d054e0a98086816302c404340bb8176021a16ac529010d02be057808682af0b54043401b8036055a0adc01b02b5006600c8156874f00640ad41078032041a1d2c62901e636aa1a5cae915ee185c56c4343819e051a16cc7e915c90b5e0168a2c853f13541d38aba850b325c2bd424f96ba042c728863d0025080e7dd8ac682172d743e787d30eba0f7c00940b7816e042a0ffc8031c0215945cc80ef14390776512861b1445061e2038187080106e62fc8bb0830b1fa4548410f884a36da070c343184a2a72067c2d705b101fe2ac8617191e3662021c6dd1cf5000e2ac802d1632010c2de8f3304c6000c540833f07b6) (ReplayFast.packedGroup 6 0x49c06f808900561ce4064818515b61f3c1678310830b061406487b901be00ac39c8cb719aa334c249879a830b0224163818503a50b1e0108f2683a7032409380890056074c5f588da83a71ce401580df024e032416381d30f9e0c463e8819f0c8202447058eb50cf61a6410f41d383a6032406f808900561ce43378cd508e620ac182862f15910c366b78ef1119d0c163e781350fa10b1e39c80df024e0324243836f162a25fc4e48a8515d20d2c65b868319aa114c4158d43158e10242b08503119e21b44498c110ba2173c26680a5095e1c1c66182c705d50b7e5668a7915ba297c3148a24859f1f3c3e883eb033e1e7400b831109f21aea11cc3470af108664478f9a819300ac093884100562e6c01580df12b2049c06482190cde0d0439c86b719aa1a347c7809119c9083627c87ce8193032479d8127011200ac106823917a229b211dcadb1f3e2a1a11cc73906de008470b8bd10ff6013c3cd8a5b19ce297452f8a5313e6161428c8d78841b00ac3fd82dd0192022479f8cb71dd6049c06486311e05049e06f802b041a022439c81271dd50866015879c841b1ce401580df0cde1adc3ce8bd117de08e20e9c0891dd5049e3cd87cf0fa23b441af85730431037e06480890e7210f43e787d10d3e049c06480df0e76022421e87390fa20ef4015879d13ce00845e887fb06ae14ba093c02b0e89037e015879d06b20224064843d00561ce43ce89e714520084570831f0fa20ef43e78bd11c2e1fec1ee835714fa23242d68a4715a22f945f840c98056022458e873917a21f441de802114ce1b0c1ed864c811300ac04482d7027e2c6c44780c9030a2a040e980df15aa03bc31385190aca235c442879d063e336c5b440df81121f240158381041a049c06f8bd11a7d049e106874900561ce411d812705bd08ee3e48089027e2c6c01587490702223c064820d0ca2144c39c847f030a2a04016823b1532082c0678d3f02be307c167423b85ae292c193802d058a2f444928d6d0b5d08360158bee83a700ac02d418580561fea09fc7c91e99022639e80891a022c52044c88f01921cf43a487c900561e745e887fb0f361a6418f83591a7e29fc2c28a490fb20af40448651027e2b4c69883811a1a007c6b68d2e827f144c53f8627079633dc2f487c2811300ac3fd87c90e921e6c2c2879d06b21a6444780c917de32745698519030900ae01580890eaa04fa0c2c11519ed00ae0c287c900560c14588402b830a04fc44780c90a26194428c87890f0a143c3a486ef1ae21f243748d630de21afc39e87510e9e27044bb8a0505ae292c56a80450b62083469f81db065a30bc42e887d04661dec540802b03ea074a106c185027e223c06485130ca214641898ad481932b9439e8ae2811306143288089061a03241068a2a819306143288089027e1f2411d8d3f0416013c16287870e921ba46b186ef1ae21afc1b7873d05ae2a042d180c8841b06143e487490dd2358c3778aad0de229243c3813f0d7e0dbc2d180931a7e082c02782c514fe032619d83b111d902260c286510f921d243748d630dde04fc447836f061a022458889bd12e628045718aad145610c42d1820d10da2354398853f0cbe198406187f50a7603242f887fc841b06143a486f114921bbc556830d145601142d187c90dd2358c2188b110d7e229c1064089830a19443e487490dd2358c37786f1027e223c35f836f0e7a19744bb8a0505ae2b945258aaf11aa168c0228431114e1c9c3928089093e14242fa88be861b061401687c9060b1f8c1c0423b830a19443a486e90dde1bc416781850e921ba43e4823a859f00b46c741858d0e1b3c1868ad1027e223c57085190c0229f42af8aef160e1ce476887cf0c82136c3e883bd0c2a1afc1b78115177e013c60588c9059e233c46988d711262e4c4428c6d1452029c66586390bd60612167c88f15c214645848b070e8226e44fe896f06de1cdc51480a719960b3c670830511e603046c185eb01e21c2c5a587f10cd63bdc412849f1182094c21785fb19d50c3636786870c0204fc39c855f0fa20ef43e78615111e2efc605864d061a279c39d888315a629fc423888f15c6146474d8737155a029c515430d8abe04fc3438115009e180439d8a7f058a1b3c569888f15c614645008973137a279c39c8ed10f9e190426d87d1077a185435f836f18da28ac0538ccb059e338422e895105d60adc469869d1726137c186464d85ae2b94579864d15a91b3e39c855f0d871f443e7869f87ba16b2182c305157d0b3e1678aae8d0f1ce42af87cf0d0e31dc2d646878c0204fc39c855f0fa20ef44478bbf0ede19e616b8ae515e62b54533864d950235cc39b41f783ee2aba318c7390fa20ef4447852f0e362b7c5138a7b17ca37da297ca6514922b8c53f8321057a14ba314c51906460af46da46018d9e157e58e8b17087a1ba438d8d62827f201409f443d8abe2c3a09fc13f0c021fa44f342cf95561cec556413f8e9204fc3678b1c827f04fc54042b18d0e154a09fc6290d7e04fc21e8a4a827f1ce43a48b1d1c2e013c1628b0900422b9458886630e961d3455782d7138218041b7804503fa0c9c23b8ad50e521cac382813f0b620c1428989bf10460f0442d82b1046904fe39c8749163a385c0278af300422b945848b110e9600b45028977138230246058ccd1586)) (q (ReplayFast.packedGroup 6 0x36e4077802b0b7616c42c2868308e6222434b86e9113e10fc66c81f31c2a220c423829306c236ec293800a806321a415880311c0a1ba41b5403180563d3463380a1006205721b5c68f063e36ca018c78508e6224c43682dd1aea198c333866506d62bcc588802d110e093c57981cd00fe00c21b5c7ab0e6a1ccc3f48d011362259c0858cb10c2a17420e6c36b15a905761588c670f5604fc0158f4d014221a415f82dd02ba11dc5d981cf0d1e1bd40e6824f0216185446a80310a320dae3f48acc85631eac01582bf0cb219c40e6c8d50a2614647dd85b11db905762df85b911b62352050c13f079600ac1ca82bf014221a43dc834117a638146ba87e915ba290c0ae83c90b6228945c1820282bb0f6c56685190f822bc40858e53016b1f4424c875d18e90286015858508e6224c434886d0f560e5415f82dd06822f4c57982d712ee27045728e051496112c2f68b09065a3eec0638db90b622b5428c807f0b9e0adc267402b8ef604fc43483950f720afc16e835d08fe0214010879f0f360c7c1ac86f505c600ac1018b970fd23332015c79b10d20e5415f879f063e0b8c05f802b0f1a0ac2015c13f08fe0214234879b1aea21a41ca82bf0f3e0c7c17180bf1766073c37a86bf06b2008444487b90d26111c0e6861102e605e40ae806d0142093c084802b190e039405a81fd1d4e04363f48a4a816b35d470a888117263eb47b287e9162102864348395057e0b8c433813f010a008423988890f5602841de899f0c9a02943b787e90e6626c456e8aef154e2b34521810d0169028620180a11bfa083e048808d17c107363d58395057e0b7446285510a1e1e440ab820f039a09341b583bd0fa6185401887e90ef229e45218aef144a2a9c5978acc88ff0d5c63c447785ba098451b8323142911ce50287e913e9113e3968a04887b28243f28a04880f00844d643cb8bbe02121dbc0210f4a021437b87a4870314c42038d0f0bc90d7e3df84ff1a261ef42ea86f90a190aee3c782bb16710526298817902ea052426280bc8623034c2a94289851205d4039430381aa1e4a167cbbf093909e62258af28477293c58d8a6b162a1db454240ed81da1272093c6710d1e1a344b284430872049a117c42519a503b608a80ec830b0fa455d40ed911e1bd4042804f1a521fec7188249193a39f406d87e314f2290c51287ef1599036e5258a2d15021fbc56a405d8ce201741ba868d1292110c21c809112c2049a042c0db010a1bd406484ff09390216167849d047600f45a88ac914a22c140c28a6d01b608bc58e808501da32cc08a804e810b294406d818514da08bc11d803d16a22be44968ac9160a17fc042811519b908be19680a7146503b6587865b0d8e076c54380ed057a07f429c885b045e23e43b98b8084db033c3c9423b81b6029c528818514da28cc19680db0dde2c140ed8f730eaa223c3fd8b90837316d46044185960a2c745df8efa81b706e45368a51047609e406d82cf0b8a302206dc34d14662ad457c81850cde1ba45fe80db0b89061656d8b0f0da6061458e80c90eb62bac01e85250d11036e06d88e8837309e4519823b05ba0c0c71188db15922b6c55a8af90c5e2c8c0dc88c109d60db413643039e9a1d5459142cf960a1d547b84279999609e2163c43f068509e611d805115922be455a8adb0b1e2c74064849d0a0a0d64317888f0f7a2c145758c9d125a0f444998b0f118221b433b84eb11c6347432b80e50346187c0bb860d0f7e01c426983a10762386474a426d961e00f433f424b81b20eda11dc3c9156a2be45288a330b52074c564849d111e2c740648aeb125a1a6c3728505160a24444998b2d1a2104c64618130843316c4234420b8a4616c45d3857f033a09e20e9c7550939061e13688f881db03b45434185950e2b6c2cb81850f0a1e2423b418595b62a1c077845d03fa280c6f188d70f0e221411d41278e261c5c27b84c681db0af441140df8ada2bba064c0c9162e2c7477e8af915922c5c58e8089111e03b45878663024e037c528892901722ad456d8d17193a1b2c0c240df961e223c1e48d1701bd061622e858f18a1037e11385bf0ef6037a095c6f5088a1d4c09585b2824f2c5c0768b0f0cc6223c5648b1d011228cc0c28a51030e218c6048126830f022458e888f162e198c5198185009a29445758af90eb62ad40c38bbf14d9061e58e8b1705ba028c76c4185925202e455a8adb1a2e32745074127946629b41968b0f15922b6c4318bef0a461dec5438bc311f224041368885160a19540aa854d01ca0422076cac9162e2c7409386e91db103a607680e91699049e44787fb12b21a645e88e1117de1e6c5438a3314a229b456d8d17193a161415e8c551dd6235c337888513be07cc11d40c9962e14dc57c80c904322d444968f990ff62a1c0c2869917a21e74536831f06b20af40428b050cde049c181418596a22c3c5cd80df950e2c5c58e836f01be2942093c62f1a622b6a064cb17019226aa06fc8f70692082c02740c98d7e2be429b8b1d06de1ba437b86f5161e3e6c01e8a51156a2d44496844f0a0a166c0648a6d11ee0f241a08a33008a0cb45d880cb118e232c09187ff107a21e40d18491023e16ac0c3842501ca092c34940c98d7e1ba437a803d089e2d4437b8a511f362c3c58b8b1d06de082c0278349150e1bdc0b38c088113) (q (ReplayFast.packedGroup 6 0x146435f8039006a00dc01d8b611bc6025c469865b065e1ffc5c989b513221a9c37c89c113421ddc247400d801a04862c889b0801b1e543d289ad0a321afc01c80370076378c331865b137a26d400689c90fce26c2071c6750ce60c4204bc797183a2d8203cca670552298a03bcb1b14ce11dc6664075956e17ac566405793861edc574405593e6297a029c6f1009319dc3ab86b5041a0c12011c00f0046203c024400f940a003c0908a10801f11cc5068097001e27540b28a0908e6283450283570f3a1bec03a807700aa01e4029805717a625ac08a89e10f3e161435f888f13e2038c12781ee81c71edc03a807700aa01e4029805701c632ac32d89ed1cea14641b48d7e81c70594504800f0d32275204dc9b708ea14a204cc3db10721f4449b84fd1826379c785409585a23ada007c00f141207940ae8a0d001e282404a832f012f2efc4ec409582ba2834508875513d229144fa85eb001e28242ce807500ee015403c805300ae038c65586d10132025404b809b0f2e247c490821111ce08d432b81fd0c2a20e44ee415d801e10f209fc2c91c65003e00781f11421003e2398a0d001e27a4071803d13e2144c10489e500ea01dc02a807900a6015c6558a050d9a089c04b809b022a2efc4fa89e113b2166c2f587b7027e27e434d8b67069227743bd883902ba1854472865682431f8c4fa400f93ea11cc506800f111e27c2007c20913ca01d403b805500f2014c02b80e3195628141138121001e27443ad831313d9003e2df8bff001d04864ec81eb13a20cb409041eb841227940f5858f079227b20f5c20913ca01d403b805500f2014c02b80e31956281436683c913da147c73a41218412279403a807700aa01e4029805701c632ac50286cd012a025c4e885a90eb627b42d880ad03d6042445780e5024108262398a0d13ea07c452280a7177e27444ec832d0eaa025404b89e90a2617ac2cf820883e327d43f18a0483df1c6c5b341eb9b5e18dc73a415d915220dc0718095012e161473a85b90b6227444f4832d0f4d04fe03a807700aa01e4029805701c632ac32d86c71256166c4fa411b849e1c8a071c15d141a046c0718227027e07c43df413f82ba2efc506411b81c6073c08d89e502ca282450286e5027e08dc18f8e04827f1ba4337886106d211a43468585027d046e08d80e30dd619bc11381651412335435c82ab0ff61a8208dc22708ea2814415811b13d227b404b809b01da1f240108a4513ea17ac30b85870cae2394040822f1e4907963f089f481c7038c0b28a0881c7015403c805700ee014c03a80e316ce281438d8c1913f1057602a807900ae01dc029807501c605745b341e3810e1f1a0dac6dd0f2d057638e8a04827f10946d7411798c2006a071c0e308e62832071c0e3022e13fc4fc4117940a045c08dc15d1411045e071879d0eaa223c3fd8bd1063e0d644f489f513e227744ec89d1057a33c2071c0e303c62822071c1b5027e0c7c0718677044e0ccc194832f13a227744ec83b1066a0b2417789ef03de045c08d86ad0e25078e50289f502da07563f18084836b015402b807500ee01e402980e312d6113c506413f827e059450486ef13ca281402a805700ea01dc03c805301c625ac3968a0d13ea166c3aa89e8827f059450486ef13ca281402a805700ea01dc03c805301c625ac35f8227027e18cc43083691b5e10c44f4872d0eaa283209fc05500ae01d403b807900a6038c4b5813f140a1cb43df8a0c827f04fc5024165940a05763f589f4827f0ec43968a0c81c71bac4f286e914121afc07189d9065e04fc4f2815d1411038e3748a090dd6279435f80e302ba04fa071c6e914120ccc07189d0827f282433b809501361e5c48f82110ffe08dc59b849081c7038c3748a09063e0ca44ee82c913de046c357821b043a045c00b82f305e207ac1cd83af04de12dc38a411b8cee1af43ac8318822f19dc357821b043a034400b84c10e21038e35886ad08a61bac4f286e914121afc33b813f13b2045c0718453012a026c4b482c908f227744f683290b2a046a08bc117141104fe2298a09065e04fc0aec5a713e904fe04a809b02371cfc24741178d7e025404d81e303ca045c24787ff123e1e5c18f8333065225c44e889dd01b234ac19c41178b42165476089e881c71e4c4db841b18be11f2064c0cb094902160648e8b010903260e980851252021463380c90b722c1456d8ab515922be40428b1d093a223c34c8aeb0b7a2c3a064cab51592161457c8085130627345088a33027e319c4478b0512222bac5a8892d163a032470186991266141438187bd161e230446388cb0102182c32d82e908ae116c42887ff10f22a7c071872f0e6212446598bbf0f7e29b466e838f019607541718cb10236045c40a85d302ca22da09fc08506ae2f4c7b940a18cb62b3a005c397001604fc12687e915fe028400587ab0e463d3444482bf049e07340ae85190eae06d2126c00b169106d66528d7482bb1f3c3e883bd033e0a44320824d09ea1c5209fc021001604fc7b7400b801604d63dc86348017002c050c2d915b900c61b1810b0057382c09a400b8f5600ac05088690f720afc01884090bda16c42dd85bf1362259c53c8acd144a2a9c28c832311aa2ecc32c81cf00162bbc4ae852d1485002e28c87ab057e23544348323176606d40e78659072a) (ReplayFast.packedGroup 6 0xaf41628a6b10a62a72179c7dd01090bc60aa80ec85df059409042e98fc6299a171c1eb10850b66584865b15fd0ace3a182b2856327dc37b869a855f315c55f429b8fc62b32050c0a115a10a4e0ae80e083ff28f450f8ab7154203a6369845d03fa03bc2cb83271406378c46b878700d5003e0fe845d03fe28742ad8f9c801b003400780e88523003c0068d8684b70034007825a84df003c00683c684a7003c0068514849b0034007851c808f00340078046802b003c0068014846f00340078dfe846b003400786e0845f00340078d38843b003c270421b801a330a108c00d001e32c2106c00f001a241a0ecc00f001a0762104c00d001e19b20f8c00f1ad507be006800f085507ae00687f883cb00343f841b5801e00341294165801a1fd20aec00d0fd904c6006800f16950486006800f103903ee007800d0e15017e007805e81c3003c408409d8fba29e204dc45d0b12140a04bc199182501a65df803a80af367c54d403f8f3a1e7c2da86fe8077015c0704039803615fa01bc3b1055e2f8a01ac7950f2e027452581b515fd00be23a8d550136276c35c40278de611d42db80fa801b26c400689c50fd62702006c0370076009c4d4800d09d626c401a89a50a22161c01c400d918200344dc802f13421bbc4d8803f00422f444d689951c2226946ea8d25131900d600689b9005e38444d0402f804e26a401a8597131a332c017403580d2273401389a9006a18844d84035936200ec01389a9006e15a446987ff1382121c00689b9006a1414664848b0dae109425f89b480d327042438027135200344dc8037007600844d689b10a3205742c7856311a61ffc66486e50d322642017c9b1134a00bc4da8027135201a44e040398ac634ec0ae803880d310c42c48511006e00ec62388a7114a21b4275853b0c92158a017c02f131a00344dc86e90e8900e620389cc805f00344dc8039063e38144da89a50862009c4d485890a2200d401d802e8073009c4d489a50b12144401a803b007226d4218802f93821b5c246802f114900e64d28027135200344dc86e903d6144401a80370196047c419802f89d62d82013c00d13721a6404b898d001a26e469889a100d226d44c8802f0b6226c44d28131132a270438d89bd175e009c49d89ac805f00344dc8d31134201a44da86df012e26346048995065a365442e88ef007226641a08c01134a168c065802e807301a400689b91a6226844da86df012e26341968d9510b62d5c01c80371c29025e00689b91a62268403489b5007200d401b80670b7211ac4cc8995057a0d6c4c883210dbe076c5fb4069812e0d044cc800d13721ba40908995057a01a43cd4121869a025a034c097063e00344dc86e9007200d401b85850b6216e44d2898d00d2032c0f54097801a38144dc400d824200344d4809702ca26d436286c713420e2c4c84165801a26a409080970d7e2fbc4d28039006a00dc718879d0f36268418f85850b721b4c4c689910bbe30d44cc8995057a130a04bc00d135200e401d80970cb2198c32d89bd136a0794353873902ca27343a189c0812f048400689a91b7e240400281e503de07c44c880971b2a0cb46fc898c83e307bc6df81e5136a240444288ff06d2048400689a904122edc0f889a084130c7c1a2853483e300344d48121006a00ec0f841ef9b7e07944da88ff06d200344d48121006a00ec4ca81ef07160d444d081f198021e7c4d285851a7907be09089951b7e07944da88f911de240400689a90d2e26440f7899906762ffc0f88c010b6a073c4d28ba9134107be00689a9024211ac4c68885000a00e401a8037064e0c2411982c5039e08220f2c901110a001400689a902421a5c01c8035006e07944ca8c35132207bc11981cf03e2266418482c50413254c02741f188d60cec600848083df00344d4812108d6263461a8991063e0c9c3ce879f02ce26620f2c901110a23fc41d812103ca26940f789990a6a0c7c1908bd3132107be090800d135238c44d08035006e34d42ef898d1322032c2d18d4c83cb2214090800d1352300418f83410a69048609089c482cb1f3c3e88e570b5904864e087eb1361016e1cd82cb18660a6c2d6400d80b600344da86c11381003609089ad0a3200dc01d816502ba15ac46b888500b600340f289910d9a27020f5cbd1132907963ce831f0bbe219429a899482cb271402d86c91381016e09089ad0a3200e401b803b00b627240ae856b119e234c4498b930d4a1a9c32c86630e7226f43d489b10e2217b4779415d8c2e26c202dc15d138a04844d68519001a00e401b803b02ca26f4331805a82cb05744e28121135a14640068039006e00ec27f89b50cb6016e02d8de282bb04844d68519001a15640ae89a50b161b8c4e988cf0cc6196c43689bd136a059427f89c882cb162c2f98625182105764d887e70eaa2722090c021007f27344d887e3138100364e089b1007600e435f8165136a20fc47f884706d205744ca865b001a271434b8037024207944e9856b0b26185c4c6803f1359079628c89ad00421f8c4e64165801a271435f803900761bd44e089a11362163c09088a5175a13ac352878516c1057600689c50d7e00e401d89b5107e23fc4808369000a270404b86fb136204864d0858f1991025e35f869713221bfc6ca832d014e2632006c121001a26543ca87a5135a))))) (q (q (q (ReplayFast.packedGroup 6 0x140458d869707921e7c1a58ad913363614469855d1606026c22f8b9311ca02fc5ac8657021619c40d1813309fa31d42b3406994622c6c6338a4f15662bdc010806301ee29ac5e883ad00b60d346048069161a013c3ad8ad9049e30040b38b15158e2a14289834881ef2bdc5598a310b52319c527804516361b94280802100c60b7410c8b0d0eb62b641278b1502462fbc600854d068210945428d1101ee2f0a091c36f149e0cb416e8af70042018c2048ac70a263754065823b1196048c1ed8341107a068c08f840508020394143829d063508666338a4f065a0b7457b802100c619bc374821900561fec5638c331192007a10ccc67149e2acc58d86e50a021ba43378af70042018c10c8ad90b1e1a3421282391462344445284eb0e6e366a11cc6e90cde086463389df0d1a10fc17b823919c9007e66f801e86b728b45798ad51502299c39b82df8016233a166c2cd1bf50b4e03f8af2851305ac00d40c5818a0334149422395de05fc56841e1948605fc51f418d95e22b4c0bfc6210c2e0214010806282e31ee424e81cd0c2a1f4c1cb86151866013c1ed83f9058a0ef4085802100c6185c57885190f7200ec0b88aef0f82233c47c817f0172198c0108af31786290c5d086fb17a20b7a0bfc10b15e20084031851908ba383450182d682e318541ee83df05ce005a0adc3df126d011e36880470f2d038e2c2879516562c9c2cc815b0b2205c4576844502fe07840c68d4901c6181c34982890f7d06360f085470f7905fe3ca8f3282e3056c2c88af302e21cb41be41718f2a1d5459341698f1a15420adc7951d7e2c9a031c17f02e22ba41b58add06b629040318adf022a2efc52e815b0eaa1ef4127810b16ba2ae42f48acb049218540b483b312fa2e3c76980f905a602d41b48a77154a37cc0538a2282d305c43df8ae882b7018c6818ade812f042c5e88c090b761bfc1b183df04c6088a046c05b069a025c04683df031a0e6204bc169074e056c4b4890480b70d344298c3300b6025c70b436b80c60d6c36c8ae4822f0d043fb83cf022e34121b4c59b12550d6e1b489e306b50da61b4840906b50d4e6a3835311890d6e1ad8ab906d305c43aa8ae886b70d6c5118ba1154a2b9456e806315be03d47048ae107a22b2a1b0c0530e450d6e0318adf12522b9438d8ae306ae044429b879f0b8a2b74117c24f03a905c60318646815325945b1406398ce29040bf8add045e2a940548ae10da60d6c0b88671049e2b2c2c7845d016a29dc1b081fd14ba018c099ced10e2213d432040638c2a014439c875d00c631d468c8133049102d61278b5d07b602d20b8c0a902fe05c40c18a7686b705fc0858171107229da0b8cae301520d8452e8bbf06b502a60bf866f0dd22f4452e80a915d200c40b8402b8dd219bc01583658dd21fec3378c6718ee0ee41f64361815208bc552817f15ba319c5208ae103fa1b4c1b0810b049e1854565858f12ba11745118ccb15721024124830d00c6109439c8e1716fd0d8657180a906b72ba438e8ae4815308bc56e8c670f2a0ac4054422f82fe2b746338a4102aa34a471886f5157209245118acb17a21fec52e8a7708ee0af41178ae509fe11045718c05138e185457082e70fa6257c1ef87d6845f0af455c8add15d210241f98df3072a1854619804e82ff02140bf8adc81532b9c57287e3010a12cc054818387b620e43bd87d1182a16b42ba82ab197d02a657382dd15ca1f8c04284b315c2045402782bf15c60dbc5208aa50dca258c53b8321069207f45e1812b11f223fc48083bd07820efc436886906d2221460a8cef06120f2402c80a91446135455c8365008a031c0e88183045d0ac64d382b085df108c067428f812202343204107820e25b45fa406580ca0d8c7c9826389ea03e2103cf7b04c60dfa090c121051e081a0fccf651bbd07d60fa81f905dd0d4e4cb810886a3017c44c40d9888a128c25384ed083a2cc2041c0830291034e06c80d30ce625e206cc5bf06a6036212bc257096104ae5ca8bc281732a9430b8aa680b302e42d88523015a2fbc3b2810900b2120a05cc0b9014604ac026424b982a09fc7268ed081b30364125897102ad0d1614b829085ef024404682f6867738843c9407f80fe2b5219cc0ef13761cda13fc641002e2d543e941e18aae154c30481e102ad04ae09580a284af22c40984247954e290c3728af283970fac22441518d26360434a41498ce20dd4349400d84ae096400640d18ce619d4068412d867205440e5812d06e22dd2096c1cb07a6091c0a4801d02a214940c983451aba0e0425c85550a9e0cec1ce85c900da09fc709812d07f90d160c983d302a23ac42fe85c904fe206a0e5c3d30292054429284c51aba20d475882670b9105260a8814919fa033c1e98dcc8293072c0678525033e06742ec81491ab9072e0678151011e14942a2819f071a10340e58792829305441c38dcd097a08c40a4807286730ce43d2433b803a02342928eb104e2357443b84b907390ce60a8808d0a4a24f419c8eb119fa35740cf833b0aaa0d1425c84c500e609c40ba8876868b24f41a1840c8677149421f83431e510ce60a88525067210fc067834306e6373219cc525127a05441e98dcd0f1e0b2c34686f712250cd629881530bc90cce02b882286272bd456b8d370c2e00845734311993e29347d08a82860b) (ReplayFast.packedGroup 6 0x29dc07a8a1915021d6c53a824f190d0166045801f14fa03d4108804d146e28645408a79014629c40ec802114ee1d6c53a8353010e0162051c0a30b761114043825d0a9d07660ec8a788117007c1088a7300a62a1451b80f5143229e42cf803d011629dc2898bbf022a294c13088c9043f032c01bc46f1771007e5408a79043e084412287e3150a2a1c1ef87d30326007c1a68036803f29e43f18a87043e09145428ed10eae29fc1ef8115111e29dc1088a3701ea2864529826111921c6c53d86e90cde0d94708801f14e5087e540821f14f21f8c543827f0ec20b9c27a84f901f233546be42458fd229e210fca8118fa282c53c421194f2084454287e9150108463aa80f514f20d5c633879f0f3a1bec0ec85c5049e35f20ecca0b150103d6665894f14e6014c5428a7915020d640ec8a7b0f3e1e742c285c10b721afc53883f914ea313c2188d8514fa03d451b888f177e045453b808b1e4a294c53788c1118e076c49587b710a22e2421486610ba2083e398872f042107661ac898114e229cc0298a850f3e1e747028c2d0d3616e435f8a7d14fe02241fc8a750cc60a2a0dccc93107106be5628513031103460688f1c835312ac2f885ce82cf2ccc1a1416584c211dc51a407b8cde0bda034c2bd161200b45168aff1496076c32d81a90f31014e0b3807b037201a40d78a8100a62c2403d816702ca008403187a90a26083c3028a4b0bc207f40ec804f058a093c0448b110cc6207c7b2420f843e01ee0b3805300d2059401080630f5201ec0b881d90fd2083a114ca71155628ec1a48aac8267042c338813318261f340d58104841f013c01080630a2614dc5848ad5150200b451685871af22f44604865b0b8a1bd457f41d982ce016c0b2416782ce1a8c03d41678452014c03481650042018c289807b0792093c6428dd517b61fa448440778b0e0c8403b400f8042018c2898a191452250c50b8a1508ee01dc51381fd057a0adc46a878b104a208c175849f10fa233c46e88c108ba003c06085cf0a2e17ec09384cd0436094c515881704aa09441484077857a0adc32d801103b623543c58823093e118c42e88cf11f221e4460843301820b942fd81d880a70a1c10782dd050e01dc0b3853700a605c403481650042018c289807b0bf21ee437782450eea35a46bb8df313650b7602981670a6e2f4460486ef0b89083e03b853700a601a40b2872300421d5c33b820f01061ada143c6e917a2014c114c17102ce01a403d85370f721fa4122407798ce0d840b2405382ca01dc029872318ce01de10f86e900ed087e08d816480ef059401083e7009e093c29b816700f601a469884d517a20eec3dc871d00ed083e010820f0d6e087c7108e24835f1fa403d410586b2101420082871bf9020e2c08f1480d3059403484170105019e0338347182632d43578ef8810701a40b28083035e041411487d4835f2e342d641058ec21d8c08281cb002e281c35989b7061e06bc2c1422983960fd423d89b70452160a041c0690a6e0d043bd8ec30b8901a60b2808302ce14dc3bd80690b89059e03d87e9005901a642b80688107020c0b2887b0e45020e1e4808302ca21ec633807b0a6e13540b28021190a1fec04a877b02ce013c1dd871d14ce33341968a4a84eb1b7c1b4425b94ae032c50e4145814a05840a2416585e601ea04dc32703b636c203dc7b9093a2d243dc845f013601ec5a48af31ebe049e01086f5024d026e03d8e351691020e37a87fa80f72d2404187b900f61272041caf30106297c29b8c0906721712041ca2501960b7429b829f1b8a020c7a6802100c6317434888c11196214443c809b009e385c04a83d5186629e430a8c2107d217441c785ad0272320a04ace1706823d5404a87f709fa395204dcaf30f720e5415f8b830e5a290c22f8aec81071ee4289863500c501ee6948aa706b204446e289670a6e00841e4879d00c631747028ce304922b340b886bf15de2e6422e809b05ae233c469830d11262e4c2128427085e17442e78e0d036e02940b084a915e207ac0b2825b010619c442188b304ea3a541ae807a86733d241278f5e86370a7c50e8a1f144e350451285eb1121045e2b783a1022d0c161838be7023d0bde374836685e3196c32742db8cb607f418082bd11aa0b6a11dc5bb1775061e32d8187170108e617b83ec8433168c4eb853e807700ec24e40f788fe0bc2046c7130546237a01dc08d1b360084046803b15ee1e6c2da85bb0b820d2c56c8409158e28c46f98bd114d5023601d86f5196e00ec37d8a4f0dde2c3407b8a8503fa2bdc0108063049e0d2c56c808d0f3e3024180835914d60ce4518408d8042018c28c803b0df6293c3778b0d01ee2a140fe86f51606196c57b85850b7617042048ac7146237cc62d80ef064e29ac4678783011a0c1446a40f7807600fe37786fb0dea0d0401f806980d202d605a810a80d30f6c60a403b81ee01a401d824f196d00ee01d80f700d22c0c10c865b16362acc36b8af7146216a4010806306962b6462c85191b121ce46188e1707b6013c6e78a84807703dc0348b030432196c58d8ab30dae28c4010803b07561e0412783d506962b646188d8884332c3407b806902da32da091cda5080103de58d835901ee2c347028b030e362c54085836304c63e0a07bc02100c6332c563851315662bdc2cd840906b2)) (q (ReplayFast.packedGroup 6 0x13c162817f02861e5451d8113143a255c0778327029e018c28c88f30fde233c46b81e9112622142f78b8706120a5c1de83c103fa2aac1b18aad0eaa00ec2f685cf0e560a420a7c021111e00cc042414d86ae08ec50e814d14ae0d5c11d8aaf18ce2aa43968bbf007505360a687370b86018a0a6c013009e233c0a5c00b016d008e07784211be6032c2fb83910726008c34541438026013c3ca87b70f62050a06bc68d087e035a0a3c7cf1e8e16b20a1c063004207a209bc66304c904b60a181d88187030c10d412788ba146417541138b1e044a08bc02100c5044e2c98a1c81ff289c1788a1481f3018c18d8a2881d71e7c43d85c480bb004c37a805c81b31cb401d40d3856200ea068c00501a2093c51f875518ce3aea068c00501a216c43cf83570eaa29240208a4a81a3001456a8a3f15a6319c7804005800a1d5412781cd0075001600280b78eaa00ea002c1fd1dba03440888327000a1b4c05b40d199963212002c5b103fa004c0278111064e02dc022800518122994056800b021221f40a640b78b62004c02782c5181202b452b8109001609f2002c08903fa004c02782c51eca2404002888504660c240e780e5016e0bd4391407d858a069407583c102820c2443f818a80b706f4140401380b601f40098115093a0f5460a4095919e2542037c5bb0dea036202dc11501a201bc02d85230b62025400e843f05aa272c07c80d31d7203fa069c55300e2034a07fc5c30c2103e62d880950a4610fc2a989cb0ce6121470940958a4624f404a40b78b62148c41640958a4602546c685b10aa6033c3b28bee812b16c4291807d174a15fc27c8155057101f634c80b700fa1ba404a882b097e10fc5f780d78cde08e205bc0b701a300ec0098722816f3ae403e40af94b62b3c51f8bab04e901f602d806f80a6045401d405b80262b04561811500831c7401d40138026045401d805300822af43968ac28083010403e80848083025400f806f022a00ec02980131836010402d824f024e092409981fe80fb045401d8053002631a2037c1150076014c0098abf18d61d5c70b40398af6160c2dc848280273ae4129801302ae1494068803b02163d32009c7df0072004c03e814f07f63ae424e40398026094c4d7867d07061c5c209803912ea355a01cc013135e0e0c33e8717082612ec3ef806f0596089475c86108027094c03e8169135e1f7c00980af016e154c2aa8eb9007102de21d811300e500e62dd806f007600e44d7807d0a92184425d82ef09f611343ab8f4c815f094c03e8169002626bc1658ccb1c2501be0968b5e80671f7401d401384a601f40b4867d0fbe00e404a801302ea05dc06b816f071200cc3e280b704d61c3c0578437087e152c03740af84a601f40b489af00720bbc4e584fb0b76113400b875702a5004e129807d02d2004c209870f12ea1552009c25300fa05a44d7867d00721c5c1bb80af0b76004c07c83fb0eba1134211854918ca05ea009c039012a094c03e81690cfa02bc2df80b70fbe1c5c09689af06ee357c31f80130f8a045a009c54902e60bbc0d084fb002502be129807d02d201b44e5855102ce10dc304806f80763d3407c879f0f360d5c37f403980fa094c04a85230fbe00e4037814b02d101be29185b1139601bc33e8437087e104c208820b1abe15fc2bd8137050a03fc27e86448073148c3ef807d04a600e4039818f015e051c0b4c0cf0e1a09b20a3c523007201cc0c789af05960f2470940af815e26bc33e84bb091100e629187df0b62094c13380390a9e23140b481138f1e033c2098bd48073094c29185b100720ea41338071022637340678b5f0c21044e12985230b6200e41d4826700e21f7c1bc81130c2100e6133838507121e3c0678bd516be106401c407d991a055c03e8267028e1e3c067825d0b621c445a284bb139601ca12ec07d028e0e0c067878f04a63234096826b04ce055c04a8711168a12ec26080730026272c2df80b70fa218fc0d0817302de15520a9c63f0341051e75c8c8d02ae051c70b808502a600ea12ac5191c3615920a9c7dd0bc504b61358267025a3904758801709ea30a419a83830efd01f61298c8d00fa044c3c785db019d044e4d78153071901f61298c8d022601f40b4c9af015e0e3203ec07d0226094c64681570f1e0b2c06787190826153c2df8e131ab2134203ec25304aa0e7403e4113822605a412ac4d30e2905a6129811312ea05a2089cc8d02ae15442aa85bb058e044a0b4c71304a601cc64681570f1e19c4613861102d215542dd811284a70f543aa8116831f16c45a741179e9a00ea04ac0951e9a045a04fc18f013d09460298c6a8127297c55d8a43154e024c512424584f22b0a08bc117007508962a782250aa908c634085068423013c54d41e9810a2c820ecc4af09560a4a0cfcc7705ce331a08ece5116ba0472031c06315ce2b743f58ae482d71efc4be8b8f08860522070c71f01c103d620f8f2e81a323641188199003305ac00c40a387b6262c0ce81b8813b0a241c6408b855a067c27e8016810f07a40688b3a80b307ac4264033825a00cc0678153071a30a41358016803f0164542801f14f61cb454040598eaa022a00fc01f150e016404e8a84803f022c00f80f5042201340438a710dea16ec22280d91a462c9426b8d46810f01641088a37003e29f45428a790042) (ReplayFast.packedGroup 6 0x14ec28b80bf084e00fc4708657034604bc0728c3f1a3900fe5ab84eb1f1a326c06081f4807b003c009804f1182232c5ab84eb1f1a21e41838c9b1b06030443380f103e900de00f80530076050c00984771bae01a4238402380a600ec29b801d18ce1a6c03185130026060c4648143003e01e4007859b0bd60f2423b821f1bad00760318053007614dc0428023003a319c34d87e30a6e018c2898013009e2c241228a67162223d44604023810a003c2cd85130286004c02787e316120b5c0648a66803b1f8c57f400f801e2a9c55781d50082003c550805300762efc00780411542014c011829f143a004c027801d058a00ec4478063154e17ac6a78a5704b60c8c01b40238082003c1e4802307be09fc01e836d033e098c0fb403d8082003c550805300760f2401183df04fe136c1de888f154602e43a286bf19c6004c027801d058a0be46a78063155e2a9c4ab8143155600c45548c67026608a2018c2b70bd6196c12a88d5108a083424f80f305fa23e44278433040a2d9412b85ce8047007400780411542014c01d83c919c60d643a28013009e0b144478063154e17ac6a781430fa21f4c27e8c1318ea06ac202810504861bc4633812f15562aa405f865b0c250076007801f19da0f6c3fd88390fa213f400e83c900ce06e463a828f014606ac5e08cae803b0104007801f0ef60f6c67680eb0b8a0ee40c1400f803a003c00f8341007e1e72007c05d003a010401886fb0dde00f40078bbf18123b2401d858500a605c4058400f808200743e4803d11b6017401886ef0df6050c009804f009201bc0538e7d004601c40078a5b142e31cc6bc400f9cfa1f2446d80710162004c02782c50042018c0358a25144217ac007406b80d201aa038c013009e0b1430a810b018d01ae5678acd00ea026a034c2f918b603bc60288d71d4e01aa011c0410026013c5218a3f03c2285451a80231479012617c81650b820c0201ec0a70082007402e8031049e022437788190b6a302437d86bf0026013c162802100c6050c13b806f0f7e0e3c79e851300f20c2c07f403190aa2fa4009804f058a1f2446d80310c2a1e740858357018d00c601887c911b62f44009804f05f239f401e803b0f3a01243df838f07e2126c3e88055156e2af450f8ac11982200202ac2f9121a36742108f3880931f2446d8bd1007a00ec3ce83571cfa00c402487bd016217a41f4800f159e288404d8a3e801f0be40a18c05001e053451340318f92236c5e881430026013c52d805514b2297c3a28587142e35e432c8ce7006231ca02ec01d0042018c3e480410286004c027868318ce34a437a8e310ff62f4473e88db003e232401e803b0f7a01742f48069018e01c452d894b142e29944008c5b0cd619a4467886d11263c9429e81a90185031e0a1861505a607840c6819f138e088a038c79d063e1fec0098bd1119239f43ca8d4b00d21f2446d801f007a00ec3de85e918ce00840318143009e06140388a21147e2b4c0658dd5177a2ee446081d103ae0e4c42885cf025a36b2038cbd10f92236c3fd801f007a00ec3de85e9030a1e7418f8013119239f43ca8d4b00d2319c01080630286301416b8a151456375c3378071119e15842298c950d7207146f440718286004c027886d10d2224c28d81b30a7a33bc0d480c480d32f443e488db0ff6007c01e803b0f7a17a400988c90f3a0c7c73e8c670042018c0a1804f156e256c50f8ca1147a13c452c8dd31582305c0cf866f119e235c705864110d2224c442817d018e33bc1a285ce807b39f4009804f00a605c455b8a1f14b20b7c60b401d8082007463380ec803b010406c88570ff601a44aa82cf007a021403780a70ef6125c64e80d501b601c41d983b5053a027c438801d187a071c18140f78026013c15f82e91d95027e1a08317013e3032038c3410f8e064414e8071184503563c7879101aa32b461540db9cfa00f4124806306820c5418c83bd01ca036c07b893f05362fe207bc03d0286233c2ae886d126236a45fd824481b700f403181430026013c55b82af14b20afc12a40d9808201a406c80db0076010412840db8dde007c04280410026013c44780a70d32103c3cd8249193a036c3f18947144a1fbc52140d9803e01a4042803d049201bc0538e7d193a02c406c82d9177e1ef42f487e307d1036601e8c9d04920214009804f003e0f0c162814311aa39dc46782b3119902c601e82490286004c0278ab7143e0abc6bc406989e634c401e8063010a007c2da8e8b181215c40a1851300d21f8c52f8a4315da076c16d8aee80d3050c0348a6680df00ec0298a12808301bc02080b1010a16ec3aa803b01ee1f740a740b182aa02c456a80d9159d02c62dd879b0d7e38440aa8d0918121dec00f8523049e022413b80b114962bfc0c38a66816316ec6848155049e365c2dd877b003e332c604801311920554708879f063e093c13b88190112148c3cd86bf170207f44808885061203945e5846d092a272c2a98e27016208c2089c7e9007501060378aa30226093c5568aaf0eaa0102089c085154e1f8c557406f82262a9c70885bb0ab21e7c1ab8359009a01bc0a740d98eaa03620a7c7550bc5044e089814f0b761dea0a7c75500761fa455741139996044c3aa85bb0026013c2ac803b093a00840318c090fd20d6a0a6c65b1451044e00f814d0026))) (q (q (ReplayFast.packedGroup 6 0xb4009865b0bba30d40864013801e11742cb80010ab2002c01d81711732234c5c98143119e2f4435f802100c6224c01685ed0b9e06dc009804f0ba205046c48dcf1af60a642728120805b00042ac800b007605c45e886bf001e11742cb81430026013c5218c6715da196c6c48dcf18620f6c00f40238f9200760e9800d801a002e5df8001801e121c0058023005a0f2414f888f00c6007434c8001010a004c02780f719a215c4289803703021ba43378e050ff60c7c00f82a507861a3c13981b1037614cc35c828d08a600e430d862b0c5a07741238967172e04c40228219060a109c07381e48073007400784870016000404280230d32223c031802d079203dc2b880370dd219bc3fd82a504e606c434781cf003e004c02783c31c0a0c7c0c080890a26334414f81430f9624c4497808110e6224c5e682450ebe06a43f18d210412297a01bc5130b5e1f8c019c09315d900b600e80230d32223c00080850016003c2438013009e338c64e824906da217c016801f078619e462587e3006500b600e80230d32003c243800b06da217c44782490002327467180850ef617140168c4b007e00ce5768a431156297c4b3888f00c6003c0a18013009e076c3de85e911f63c94330865f118221441078dac80471274000c00b0002003601d805304050006006801f003a1a64005800f090e328c0cf807b0c2a00041ac8dd100461efc5ef838f00aa39fa011c01d033e328c00686990042002c33b875706c63b44041816304fd000600e819f18ee328c00686990042002c00784870f3e171401183df010609fc27c827b003a067c651869918ee002c00784870f3e171401183df04fe13e4045800d0042020c1de802d00f61854124840f002623240318143009e1e5479f87bf071e0f845ef85eb015e0954412849f000206d42188afc80471f4401e81ab1825003600e8341194600da005c00b111e04d401d400b8046007434c800f00c600cc0a18013009e002c1a0877b0b0a0104044803915aa0b5c4bb8a6714962bfc1698b110a320afc32e8037010a208473b8cbb1dee209412a845508b20f14497886f120600341378d1503e100e6019801d007e00e2020c75507c6127201fc3410f2a1f8c01b81e88017018c3aa801f199600cc0078013009e00ec0e6817106b614643f48a5f144a002c2cb8b6c807b048c202403980463cfa01bc7fb07b6067c3e886af014500ce05b802302363d32011c01d0dd2003c243866f18ce2fbc3fd80d6803b170c00784870f2a018c00e8023006e296401e803f0066185430d81e9049e01044af81830f9e0f245c5815f0072041c2c14041849e004c02782bf18ce0f2451e8a1f065a2afc5608ac303061f4c00f83bd025500fe01180370b0a003c2438cb909a900ce00e8023006e2964019803d158608bc79e4033803a008c01b8a59007a2afc031800f090e00cc01f803b0792319c15884510112178450f8a3d008a01240c180411bb9012600e8037158607540114041947a0cb4560800f090e17840448ac30026013c15f8abf12b6050c00f8dd300c22e04095852100fa24041df824d04b2074440b403f8026013c7d1824f0792319c1dd871d158500ce01e8f61049e02141588032807b004c02782bf157e018c00784870286092455b8ce319422e64467818911aa002c56080d3055d00de3aa80370076008c3f480631aea003c009804f14ce2b540058094806f008c01b80850eaa00ca01bc5b10ab2003c243824f0ef6007c0688755160e38fc01d4023803a003c24387950046156455d8aef0b6200dc0f480d10ef6007a01bc5b119961dec009804f003e0f0c2d88ecb14be003c2438a25015a0c8c08480e5060e052c43e4023803a018c0078013009e2aec52f8aef159a1d546658519007628940b8800b0b2e233c5cc401d80c6003c24381430026013c29b80530a2600ec00e8af314be2bbc76586cb0046338c566845d09962bc415887bd15da17a44484023801e014c01d801d15e62bbc36580131d96297c29b80630a26121c0a1804f07920a7c5128b97094a2bb4633869b1486037c5788045065a0d043318ef70c860624419845311f2047c06a8653181d007629b80630a26003c00e80231612091453388c117b613ac4a88ad5049e060c48440238046003c282801d00c617ac01b803d0216093c30a803f14b6298449c8a62807f14dc745800f090e171408883570f3a166c0318013009e0afc01f80a10456012468e804101ca007c4c5823d01310126007859b0bd6144c0a18013009e233c2ae886d1126239429d89330a2e17ec6d68657084e2bec0a081a70cce0162020c0a1001e166c03185eb0a2614dc2438013009e06546c18d1d018224cc33080f1118221b40f5885111c621342f7852a807f003c2cd80630bd614dc28984870286066a01ec01d001e166c03185eb0a6e144c24381430026060c40c88c911aa211424f88cf17b610c40ca853d15f629841e480cb063500de011801d00c617ac29b8513001e121c0a180130dfe1fec3cd8745003e23242e283d901f2093c154881904c9008e007850500a600ec00e853700c6144c24381430026319c34d85e10112060c00f88c900f2008c1258071182a136c1de8037007a0c8451f8a470232292201ec3590a6e144c00988c90286007c03c800f090e01442cd85eb009e11c401e8bcd0a7a) (ReplayFast.packedGroup 6 0xac15e8891003a1ef43df897d171e016626c8149000100fe0418059007d021e000808380b60c9405a400780b60cac003802a80d716dc2f340618b6e318a02dc05b0089017e0d681170096025437c87bd013a01cc5b581df09ae129c25081150f1a1e3c3398129024a257c05680bc80b729e405a87eb1e45003e19780828013057406240078646008a000c00f007e1d5402480c3003e010438f8721016e003c01f8663010207a408b87b30182014c01685eb00b6001c01d859b0012007c02086cb022e00b428980490e76198c3d987bf177e0e84015802f008a01b40008e59118223e422b853d079a0092017c83907b6051c04b8f0a8013045c0168513003e198c3d9805300a2008c3df8bbf071e0e84015830b0422375402288c11072214406a4007890e02040f480b70182045c02487b30186007c33180410e421c7c02d855900a600b42f585130e76003c01f801d00a200044118845104a23e4460884f1206001c2c280670012150405f802f0c2a187430c80c70362017c06280cd005622e4166844313f5017e24385130e76198c3d9822d113603ec02f85d3095e0094232802b100e021c366805480bf1ecc2e68d27028900be05f81170bd6144c3d980510b9e36b409c80a502c207640d889b7018e00bc06a8f2f017a033c10840098092007c0208559090e001c28986630f66211442785eb0e76014432585cf1b5a12bc2568435112a226444d805f08ca04ec09e86a901f6080404d40078f66198c2898825120621144278823118217ac39d8051093e14f4030861d0c3201ac0038009095e102c2e987090d52058414a81ee80d7109400e8051086a225444c889b00be1194066880700d600aa030c5130f66173c6d684af01ad016e029802d0bd6144c00f8051007201c4030803701a60adc46e882300b636b446084870a7a035e21a816106a1016e038803b0072016c09340d5822e17ac28987b30c2a16b46d685cf0bde0a340a0829081a700dc24f40c3801e00fc05b801d0cde030c068c6ed09dd030e061808103d2003c01f80b7003a1d5433781170f7a1efc651897d09b21a4c064c543037e02bc5ce40c3801e030a040c7c900b900be017801f0ce610e423680810d1a2cf402a86bf17020112063c9b719f615f447880f4805f19bc375802e818b1c8407040c3977e00fa060c0c1001e00fa060c11504220afc5df802a815b066405640b78d0602da05dc461085a0c3205cc6db14961b9c55740b78092010438d801c816b00ac2718a5e816304540b540138f0a004a04fc7b3013d02be2e58c3c815b172c0ac40638c06018a005c3d5130a0b4418e838d03860a8c110877106c6002a009c7870025011e194804681530f6c0dc40a7867e03f2050c1cb1d55027e28981a8804b0094062409d8df2301a014c029046d026e014821a81333c4401c40978556097a04ac6f903cd021e1a780868127188c029409198de0072045cd67005902267c881e8810b3c34029408398f60152040c4391b6d01f63398675020501ee0808212800300040d7407980020c4203ac001066101c6000831280df00040a8406d80020cca032c00100c9015e000805680d70004233406980021322033c0010b4901860008d1a80bb0004103405b80023db202cc001072d01560008a4c80a7000457a4051800225ea027c0010b8d01260008b12808b0004541404180022c6201fc001163d00ee0008ab08073000456b403780022c9a016c001158900ae0008a6880470004517402180021c0200fc001161500760008b008037000437e401980022ca2009c65f0cc208d2006c00115062b5c3be8a9a801732dc1f282d1001a0c740058c371b920bfc151805b0026088433787930d26105405d4013801a2612005c2d107ca003418e800b03860a8c1bd8c7e80170034009800b05a20f9426e831c8017003416883e5002608fc1c6831d0042065c005822101223aaa009c00d130a0b441f2838d001a0c7400c8013032e3aaa009c2d107ca003418b8a070cde004c347401987ca0b44010808f0122002c11087610cde382c76b401385da02a2006c3e505a20084006809d0709003600683e505a2008400982a71789004e63f827100da006a006c3e505a2008400982690019004e796800a801b00347aa400f8002183a006c19d0b5a304c5e2400b870a00641c640059e6600063ca800f090e000400680050016008c0f4810b0d3200ac04b400b8026002c65b401380020eb4002c00d016e00141f78005006e35d401d4005801e121c34b8013044e00b437f80371f62007400784870026089c34b802d0dfe00dc01d8001001a0d343ca81e9000a300400f8ad5016a0e7a00ec00f090e004c1138697005a1bfc01b803b003a1b4c00087950ab2165c0b8803903d20edc031851901d22e6400f88d3027e0f6c05a8b9303e630c40fc4039801e121c00982270d2e00b437f8fb1006f003400083b103c500b65e880008027004c00ec2d7001a332c00581131449004e0068001069a004c00e802d0042018c28c8c01147d00b600e8a4303aa292a00ec01318ce00b400e8c67005a14641fb8062805b0004006834d0042018c005851918023aea009c1110d2e0004006834d001e121c009802d17a20344600801f147e04fc16483db047a2dcc04f402d802600760428001001a0d346008cf280270074000800b0076)) (q (ReplayFast.packedGroup 6 0xb408a80230bd6084419682bf1779002600380090f7a1efc4be83a109a60162004c0070012020403c81e88013001c022801d0016007c32d8019001200e40288041001e02040f481170eaa045428c805300e200dc016821100ae1cbc2f587b71b9e02ec006806d11aa09542318c49118223e407980f100561cc401f821c801f001c00f8039008200ec3aa802d00a601c46c2400b800e00040b6805c8013001c02e811d0001001e5df800380ba045c3e480b500161d540048003001e001c07188db00263584008897714962c2456a8a810b1a011c58887390085004e1ed80a90fa22e2c27f80b10041004602e80b500160024001800f000e038c00d891709d6247c5c989190eaa1f2446d8013022d001e02e80b50006003c0048755022e04740038a4b15e62c245618b110b3a144c018858d01663582003c05d023a02d4001800f0012002c3de8755000e0f6c41c802f028e16b431d863d00ce139c150801b080624641c7897d10d2136415d80a100fa15dc3c9400780ba047400180090eaa045c6b087eb14f2290c5778dc715762bc428989c68007002402e800b0f7a17a43aa80b5022e1f2403c801101c6236c6b0800715022bcc5848ad515860b4c6f98a2d0006005458887b30cc60bac24f8453021e3d4200ac75509fe010c1fd835f0482056a003c05d001601e43aa87c90022236c0718007001202d408b801b1232247c48b8b9309d6004e3f5886914f2259c5778dc7159a0af447e8013002a1efc0358aa6802301740058079000e00243de85e90eaa02d408b811d0022005c5408af316222c2456182bd0f66198c289884504ca23545ed8a2d123214f41aa8797017e175c02f806080231ef43aa858500ce07041aa805f0022318a00bc05d00f2001c004801700371e5c3f58092802f017403c8d61023a00243aa8117002e144c621401792321fac009c06315dd002602e87bd0bd21d5405a81170f9231dc651819f01c6236c30a800907b601e4054808f032600f419f804d009e004c04c87eb145a2b0c06583370a061afc5eb80b880270214032400980ba002c009819f0c2a1d543e48ca311b6038c3378c770f7a17a405a8117000e006c00b817d1ac200244bb8a8114962c4456a8ac3004a233c48c85610f2e114c35f8c4d0d7202bc19d40258f6621b44348893036633e4601809f004a341c02d400980ba328c00d800701c600243cb87eb0109005e08b80171826234427c80af0969002602e8117016a002c3aa87bd0bd2328c3e488db033e185400987eb122e13ac48c80e314f2259c6e38af1159a2aec15e81b319f20e94004805a8037002c33780d080271d5c021400b80360174005801301660f6c3e88b8b1072012c08b8c13005e1d540338d8b0061006e025800b00360174009883907b61f4427e8739016a003c03a81170f9221ec3aa8e5301c6236c0538035009a013c48f8b930052009c72f803308a607ec6d0402795da2af40138a26806701d4014804f009a006c72f845303f61fac019402995de2afc51480278bd60cda005c05d002620e41ed87d109fa02d4025800f022e31dc6518363002e038c63a8199006a002c48b802915fe2b5428c80268053017400983db06c6362a009c05d016a012c0078075022e004c0398aff14962bcc58880290eaa2b0a014c59d0051004e03f80b50096003c03a8755022a004c4648aff00d2196c584407f80ba02d4025800f00ea045c65180e300f61f6c3aa8f3d0fd62bfc5258029162101ee0cf8c770eae19dc768808d02c6005a025c05d009601e641c83db0fa213f403c807f17161da4609807b056a0f5c1d183fe80ff0cf41ed88390fa213f443d8e5307f61ef463a8193062e376420081c90e2e134c4be4079867a20e465182170145012e02e811700e6001c05a8a81057a012c00c8aff1612196c0348b110f662bcc3aa8ac30b3a144c5a3406980ba045c3e48755023a236c07181150f2e2a645be89188097017405a807315020af457f8007022e328c0cf816d15e6038c03f8ad5162214643d9865d11aa0bac12a891908a603bc3cb8a2d0d7e01a4025800303f501ce3aa80138fd6001c02e80b5022e2aec2898013023a1f6a009c0e315da29e44b38abb1b8e2b3436a801280d70e3c4be82e1088613a2032ca2514be27ac55d403195862c445848a9914ce292c28982bf001e1632004c2c50a262464490886d0a3606cc01f800901e202aa009c797122e13ac1d2891910da00fc0188b57057a004c46a405b90da016c28b82e280c7062457840138e62004a02dc51310da224c29e81451b59010e3de87bf02f219c4389871105062e3c039402983b61ecc289865d0f2e010c48c82c1058623bc43687270d0a00a401fc5130bea2f22018c51308663642013ca990d562c42003c007000900460bb8010800f001c77a40118b6e012c72e806a800f020c03c8007007e012c18f87bd0bd2181c26b84d9011600443798027042a1284285803900e200dc22980170a0606ac05f8c3b18ea067c02e40118f7a181c04580630a26020c01f80530082016c01582bd00a2007c043811504221edc02e816b023a024400c803900e200dc32d825500220bec2318030807f020c029803f0112020c3f18040807f00fc0418065003e045404a4065810601940004095822e020c10887b7007e1d5404580530bd600ec2cd851300b6) (q (ReplayFast.packedGroup 3 0xb402e81170a2600043de802b000e011415e800900aa1ecc02087bf138e25f41d9801f09b2002c3378ca30dd603240374001800600b4015805300120154003804500a2007402e81170bd6144c000807b023a045400f803900e208443db80768003000c000400b8d1a07b434a4007977e002c0038053001200ac02e81170eaa1ef43df802d0bd225f41d08513171e136410880dd0f6e0afc024800d194600bc00f8137004500363de87bf12fa136441c83db0fa213f4004801318ea19bc50385428017001c0048055003a01745df802b03b6000441c83db0fa213f408b87c900a6002402a8e530eaa0d8c08e80a711b6) (ReplayFast.packedGroup 1 0xa2efc3aa8003000e0024000805d022a002c024807b09fe05ac010400b8006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2192452 : (runProg 6 (evenMask 217) (s2192452,get4 s2192452 0) p2192452).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1444 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1448 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h54 h58 h59 h64 h96 h112 h120 h122 h123 h125
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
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
  have u32 := (R u96 Z1587 96)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2192452 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3331,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z911,Z4005,Z911,Z911⟩,(R (R u96 Z1636 96) u128 128),Z2362⟩,⟨⟨(R u71 Z301 71),Z3577,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1089 70),(R Z4073 u120 120),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1796,Z2537⟩,⟨⟨Z510,Z3792,Z510,Z510⟩,⟨Z1336,Z4150,Z1336,Z1336⟩,Z2016,(R Z2698 u120 120)⟩,⟨⟨(R u7 Z694 7),Z3936,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1468,(R Z2221 u123 123),(R u57 Z2924 57)⟩⟩,⟨⟨⟨Z35,Z3390,Z35,Z35⟩,⟨Z947,Z4022,Z947,Z947⟩,(R u65 Z1685 65),Z2388⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3647,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1146 71),Z4102,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1848,(R Z2616 u59 59)⟩,⟨⟨Z552,Z3863,Z552,Z552⟩,⟨Z1377,Z4166,Z1377,Z1377⟩,(R u57 Z2083 57),(R u54 Z2757 54)⟩,⟨⟨Z735,Z3955,Z735,Z735⟩,(R u96 Z1511 96),Z2237,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3443,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z990,Z4039,Z990,Z990⟩,Z1730,(R Z2430 u112 112)⟩,⟨⟨Z424,Z3707,Z424,Z424⟩,⟨(R u57 Z1225 57),Z4118,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1890,Z2648⟩,⟨⟨Z596,Z3902,Z596,Z596⟩,(R u96 Z1408 96),(R Z2142 u58 58),Z2810⟩,⟨⟨(R u65 Z828 65),(R Z3971 u120 120),(R u65 Z828 65),(R u65 Z828 65)⟩,Z1546,Z2269,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3514,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1034,Z4056,Z1034,Z1034⟩,Z1760,(R u57 Z2497 57)⟩,⟨⟨Z472,Z3758,Z472,Z472⟩,⟨(R Z1291 u58 58),Z4134,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u7 Z1971 7),Z2664⟩,⟨⟨(R u6 Z638 6),Z3920,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1434,(R Z2191 u59 59),Z2849⟩,⟨⟨Z878,Z3987,Z878,Z878⟩,Z1571,(R Z2325 u125 125),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3339,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z921,Z4009,Z921,Z921⟩,Z1640,Z2374⟩,⟨⟨(R u71 Z309 71),Z3591,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1100 70),Z4078,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1820,Z2571⟩,⟨⟨Z522,Z3833,Z522,Z522⟩,⟨(R Z1346 u59 59),(R Z4154 u120 120),(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z2035,Z2726⟩,⟨⟨(R u7 Z703 7),Z3941,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1478 u125 125),Z2225,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3413,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z954,Z4026,Z954,Z954⟩,Z1696,Z2395⟩,⟨⟨(R u1 Z383 1),Z3654,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u71 Z1153 71),Z4106,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1852,(R Z2620 u59 59)⟩,⟨⟨Z566,Z3875,Z566,Z566⟩,Z1384,(R u121 Z2100 121),(R u54 Z2761 54)⟩,⟨⟨(R Z763 u32 32),Z3959,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1516,Z2241,(R u57 Z3111 57)⟩⟩,⟨⟨⟨Z164,Z3469,Z164,Z164⟩,⟨Z1002,Z4043,Z1002,Z1002⟩,Z1741,(R u64 Z2438 64)⟩,⟨⟨Z434,Z3713,Z434,Z434⟩,⟨(R u121 Z1246 121),Z4122,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R Z1901 u69 69),Z2652⟩,⟨⟨Z610,Z3906,Z610,Z610⟩,(R u96 Z1412 96),Z2154,Z2817⟩,⟨⟨(R u65 Z835 65),Z3975,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1552,(R Z2274 u112 112),Z3211⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3522,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1041,Z4060,Z1041,Z1041⟩,Z1770,(R u57 Z2505 57)⟩,⟨⟨Z478,Z3763,Z478,Z478⟩,⟨(R Z1295 u58 58),Z4138,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u7 Z1977 7),Z2675⟩,⟨⟨(R u70 Z664 70),(R Z3924 u112 112),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1448,(R Z2195 u59 59),(R Z2855 u120 120)⟩,⟨⟨Z886,Z3993,Z886,Z886⟩,Z1576,Z2329,(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3372,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z928,Z4013,Z928,Z928⟩,(R u65 Z1670 65),(R Z2379 u112 112)⟩,⟨⟨(R u71 Z313 71),Z3613,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1118 7),(R Z4082 u112 112),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1825,(R Z2591 u122 122)⟩,⟨⟨Z527,Z3840,Z527,Z527⟩,⟨Z1353,(R Z4158 u120 120),Z1353,Z1353⟩,(R u57 Z2067 57),(R (R Z2747 u118 118) u125 125)⟩,⟨⟨(R u71 Z720 71),Z3945,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1486,Z2229,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3427,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z974,Z4030,Z974,Z974⟩,Z1707,Z2419⟩,⟨⟨(R u65 Z402 65),Z3663,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R Z1187 u32 32),Z4110,(R Z1187 u32 32),(R Z1187 u32 32)⟩,(R Z1875 u5 5),Z2630⟩,⟨⟨Z575,Z3883,Z575,Z575⟩,Z1391,(R u121 Z2107 121),(R u54 Z2766 54)⟩,⟨⟨Z792,(R Z3963 u112 112),Z792,Z792⟩,(R u96 Z1520 96),Z2252,(R u57 Z3118 57)⟩⟩,⟨⟨⟨Z190,Z3486,Z190,Z190⟩,⟨Z1011,Z4047,Z1011,Z1011⟩,Z1745,Z2450⟩,⟨⟨Z450,Z3719,Z450,Z450⟩,⟨(R u121 Z1255 121),Z4126,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u70 Z1938 70),Z2656⟩,⟨⟨Z622,Z3910,Z622,Z622⟩,Z1416,(R Z2166 u122 122),Z2821⟩,⟨⟨Z847,Z3979,Z847,Z847⟩,(R u96 Z1562 96),Z2299,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3564,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1053 u69 69),Z4065,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1777,(R u121 Z2519 121)⟩,⟨⟨Z490,Z3780,Z490,Z490⟩,⟨(R Z1318 u122 122),(R Z4142 u112 112),(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u71 Z1994 71),Z2682⟩,⟨⟨(R u70 Z673 70),Z3928,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1454,Z2200,(R u54 Z2862 54)⟩,⟨⟨Z897,Z3997,Z897,Z897⟩,(R u96 Z1614 96),Z2334,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3382,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z937,Z4017,Z937,Z937⟩,(R u65 Z1679 65),Z2384⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3641,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1129 7),(R Z4086 u120 120),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1837,Z2598⟩,⟨⟨Z537,Z3859,Z537,Z537⟩,⟨(R Z1372 u123 123),(R Z4162 u120 120),(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u57 Z2076 57),(R Z2752 u125 125)⟩,⟨⟨(R u71 Z727 71),Z3949,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1507 u32 32),Z2233,Z3098⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3436,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z979,Z4034,Z979,Z979⟩,Z1722,Z2424⟩,⟨⟨(R u65 Z411 65),Z3680,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R Z1212 u120 120),Z4114,(R Z1212 u120 120),(R Z1212 u120 120)⟩,Z1883,(R Z2644 u123 123)⟩,⟨⟨Z580,Z3898,Z580,Z580⟩,Z1404,Z2126,Z2806⟩,⟨⟨Z814,Z3967,Z814,Z814⟩,Z1526,Z2259,Z3158⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3503,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1022,Z4052,Z1022,Z1022⟩,Z1751,Z2488⟩,⟨⟨Z463,Z3733,Z463,Z463⟩,⟨(R u121 Z1261 121),Z4130,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u70 Z1949 70),Z2660⟩,⟨⟨(R Z630 u69 69),Z3916,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u96 Z1420 96),Z2170,Z2844⟩,⟨⟨Z858,Z3983,Z858,Z858⟩,(R u96 Z1566 96),Z2306,(R u64 Z3265 64)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3570,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1071 6),(R Z4069 u112 112),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1786,(R u121 Z2528 121)⟩,⟨⟨Z503,Z3786,Z503,Z503⟩,⟨Z1322,(R Z4146 u112 112),Z1322,Z1322⟩,(R u71 Z2002 71),Z2689⟩,⟨⟨(R u70 Z679 70),(R Z3932 u120 120),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1460,Z2214,(R u64 (R u54 Z2873 54) 64)⟩,⟨⟨Z903,Z4001,Z903,Z903⟩,(R u96 Z1619 96),Z2341,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3333,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z913,Z4006,Z913,Z913⟩,(R (R u96 Z1637 96) u128 128),Z2363⟩,⟨⟨(R u71 Z302 71),Z3578,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1091 70),Z4074,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1797,Z2541⟩,⟨⟨Z516,Z3805,Z516,Z516⟩,⟨Z1339,Z4151,Z1339,Z1339⟩,Z2019,Z2700⟩,⟨⟨(R u7 Z695 7),Z3937,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1471,(R Z2222 u123 123),(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3401,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z949,Z4023,Z949,Z949⟩,Z1687,Z2389⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3651,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1148 71),Z4103,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1849,Z2617⟩,⟨⟨Z553,Z3864,Z553,Z553⟩,⟨Z1378,Z4167,Z1378,Z1378⟩,(R u121 Z2093 121),(R u54 Z2758 54)⟩,⟨⟨Z739,Z3956,Z739,Z739⟩,Z1512,Z2238,(R (R Z3104 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3446,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z996,(R Z4040 u112 112),Z996,Z996⟩,Z1731,(R Z2431 u112 112)⟩,⟨⟨Z425,Z3708,Z425,Z425⟩,⟨(R u57 Z1226 57),(R Z4119 u120 120),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1892,Z2649⟩,⟨⟨Z599,Z3903,Z599,Z599⟩,Z1409,(R Z2143 u58 58),Z2811⟩,⟨⟨(R u65 Z830 65),(R Z3972 u120 120),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1547,(R Z2270 u112 112),(R (R (R Z3208 u118 118) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3515,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1035,Z4057,Z1035,Z1035⟩,Z1763,(R u57 Z2499 57)⟩,⟨⟨Z473,Z3759,Z473,Z473⟩,⟨(R Z1292 u58 58),Z4135,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u7 Z1973 7),Z2665⟩,⟨⟨(R u6 Z650 6),Z3921,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1436,Z2192,Z2850⟩,⟨⟨Z880,Z3988,Z880,Z880⟩,Z1572,(R Z2326 u125 125),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3341,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z922,Z4010,Z922,Z922⟩,(R u1 Z1644 1),(R Z2376 u112 112)⟩,⟨⟨(R u71 Z310 71),Z3593,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1105 u118 118),Z4079,(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1821,Z2583⟩,⟨⟨Z524,Z3835,Z524,Z524⟩,⟨(R Z1347 u59 59),Z4155,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z2038,Z2738⟩,⟨⟨Z709,Z3942,Z709,Z709⟩,(R Z1479 u125 125),Z2226,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3422,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z958,Z4027,Z958,Z958⟩,Z1698,Z2396⟩,⟨⟨Z391,Z3656,Z391,Z391⟩,⟨(R u71 Z1155 71),Z4107,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1860,Z2621⟩,⟨⟨Z567,Z3880,Z567,Z567⟩,Z1385,(R u121 Z2102 121),(R u54 Z2762 54)⟩,⟨⟨(R u96 Z771 96),Z3960,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1517,Z2242,(R u57 Z3112 57)⟩⟩,⟨⟨⟨Z187,Z3470,Z187,Z187⟩,⟨Z1003,(R Z4044 u120 120),Z1003,Z1003⟩,Z1742,(R u64 Z2441 64)⟩,⟨⟨Z437,Z3715,Z437,Z437⟩,⟨(R u121 Z1249 121),Z4123,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1905,Z2653⟩,⟨⟨Z612,Z3907,Z612,Z612⟩,(R u96 Z1413 96),Z2158,Z2818⟩,⟨⟨(R u65 Z837 65),Z3976,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1553,Z2276,(R Z3237 u59 59)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3545,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1045,Z4061,Z1045,Z1045⟩,Z1772,(R u57 Z2506 57)⟩,⟨⟨Z480,Z3774,Z480,Z480⟩,⟨Z1297,Z4139,Z1297,Z1297⟩,Z1979,Z2676⟩,⟨⟨(R u70 Z667 70),Z3925,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1450,(R Z2196 u59 59),(R Z2856 u120 120)⟩,⟨⟨Z889,Z3994,Z889,Z889⟩,Z1578,Z2330,(R u64 Z3281 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3373,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z929,Z4014,Z929,Z929⟩,(R u65 Z1673 65),(R Z2381 u112 112)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3620,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1120 7),Z4083,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1827,(R (R Z2592 u118 118) u122 122)⟩,⟨⟨Z533,Z3841,Z533,Z533⟩,⟨Z1365,Z4159,Z1365,Z1365⟩,(R u57 Z2070 57),(R (R Z2748 u118 118) u125 125)⟩,⟨⟨(R u71 Z721 71),Z3946,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1487,Z2230,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨Z88,Z3432,Z88,Z88⟩,⟨Z975,Z4031,Z975,Z975⟩,Z1710,Z2420⟩,⟨⟨(R u65 Z405 65),Z3665,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u96 Z1191 96),Z4111,(R u96 Z1191 96),(R u96 Z1191 96)⟩,(R Z1877 u5 5),Z2639⟩,⟨⟨Z577,Z3895,Z577,Z577⟩,Z1395,(R u121 Z2109 121),(R u54 Z2767 54)⟩,⟨⟨(R u1 Z795 1),(R Z3964 u112 112),(R u1 Z795 1),(R u1 Z795 1)⟩,(R u96 Z1522 96),Z2253,(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3498,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1013,Z4048,Z1013,Z1013⟩,Z1746,(R u64 Z2451 64)⟩,⟨⟨Z451,Z3721,Z451,Z451⟩,⟨(R u121 Z1257 121),Z4127,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u70 Z1940 70),Z2657⟩,⟨⟨Z625,Z3911,Z625,Z625⟩,Z1417,(R Z2167 u122 122),Z2823⟩,⟨⟨Z849,Z3980,Z849,Z849⟩,(R u96 Z1563 96),Z2301,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3566,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1056 u69 69),Z4066,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1778,(R u121 Z2522 121)⟩,⟨⟨Z493,Z3782,Z493,Z493⟩,⟨(R Z1319 u122 122),(R (R Z4143 u112 112) u120 120),(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u71 Z1997 71),Z2683⟩,⟨⟨(R u70 Z674 70),Z3929,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1456,Z2201,(R u54 Z2863 54)⟩,⟨⟨Z898,Z3998,Z898,Z898⟩,(R u96 Z1615 96),Z2335,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3384,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z939,Z4018,Z939,Z939⟩,(R u65 Z1681 65),Z2385⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3642,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1139 71),Z4087,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1839,Z2604⟩,⟨⟨Z544,Z3860,Z544,Z544⟩,⟨(R Z1373 u123 123),(R Z4163 u120 120),(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u57 Z2078 57),(R u54 Z2754 54)⟩,⟨⟨(R u71 Z729 71),Z3950,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u96 Z1508 96),Z2234,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3437,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z981,Z4036,Z981,Z981⟩,Z1724,Z2425⟩,⟨⟨(R u65 Z412 65),Z3689,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1216,(R Z4115 u112 112),Z1216,Z1216⟩,Z1884,(R Z2645 u123 123)⟩,⟨⟨Z584,Z3899,Z584,Z584⟩,Z1405,(R Z2138 u58 58),Z2807⟩,⟨⟨(R u65 Z821 65),Z3968,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1532,Z2263,(R u64 (R u54 Z3173 54) 64)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3508,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z1025 u5 5),Z4053,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1752,(R u57 Z2490 57)⟩,⟨⟨Z466,Z3735,Z466,Z466⟩,⟨Z1263,Z4131,Z1263,Z1263⟩,Z1958,Z2661⟩,⟨⟨(R Z632 u69 69),Z3917,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1421,Z2179,Z2845⟩,⟨⟨Z860,Z3984,Z860,Z860⟩,(R u96 Z1567 96),Z2307,(R u64 Z3266 64)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3572,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z4070,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1789,(R u121 Z2529 121)⟩,⟨⟨Z504,Z3787,Z504,Z504⟩,⟨Z1328,Z4147,Z1328,Z1328⟩,(R u71 Z2003 71),Z2693⟩,⟨⟨Z682,Z3933,Z682,Z682⟩,Z1462,(R Z2217 u123 123),(R u64 (R u54 Z2874 54) 64)⟩,⟨⟨Z905,Z4002,Z905,Z905⟩,(R u96 Z1621 96),Z2342,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3335,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z916,(R Z4007 u120 120),Z916,Z916⟩,(R (R u96 Z1638 96) u128 128),Z2365⟩,⟨⟨(R u71 Z303 71),Z3579,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1095 70),Z4075,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1798,(R Z2565 u58 58)⟩,⟨⟨Z519,Z3823,Z519,Z519⟩,⟨(R Z1344 u59 59),Z4152,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z2028,(R u54 Z2704 54)⟩,⟨⟨(R u7 Z697 7),Z3938,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1476 u125 125),Z2223,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3408,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z950,(R Z4024 u112 112),Z950,Z950⟩,Z1693,Z2393⟩,⟨⟨(R u1 Z373 1),Z3652,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1150 71),Z4104,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1850,(R Z2618 u59 59)⟩,⟨⟨Z560,Z3866,Z560,Z560⟩,Z1379,(R u121 Z2096 121),(R u54 Z2759 54)⟩,⟨⟨Z746,Z3957,Z746,Z746⟩,Z1513,Z2239,(R u57 Z3106 57)⟩⟩,⟨⟨⟨Z161,Z3454,Z161,Z161⟩,⟨Z998,Z4041,Z998,Z998⟩,Z1733,(R Z2432 u112 112)⟩,⟨⟨Z431,Z3710,Z431,Z431⟩,⟨(R u57 Z1229 57),Z4120,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1895,Z2650⟩,⟨⟨(R Z601 u5 5),Z3904,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1410,Z2144,Z2812⟩,⟨⟨(R u65 Z832 65),Z3973,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1549,(R Z2271 u112 112),(R (R (R Z3209 u118 118) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3517,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1037,Z4058,Z1037,Z1037⟩,Z1768,(R u57 Z2502 57)⟩,⟨⟨Z474,Z3760,Z474,Z474⟩,⟨(R Z1293 u58 58),(R Z4136 u120 120),(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u7 Z1974 7),Z2666⟩,⟨⟨Z656,Z3922,Z656,Z656⟩,Z1444,(R Z2193 u59 59),(R Z2853 u120 120)⟩,⟨⟨Z882,Z3991,Z882,Z882⟩,Z1573,(R Z2327 u125 125),(R u64 Z3275 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3351,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z924,Z4011,Z924,Z924⟩,(R u1 Z1647 1),(R Z2377 u112 112)⟩,⟨⟨(R u71 Z311 71),Z3598,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1110,Z4080,Z1110,Z1110⟩,Z1823,(R (R Z2588 u118 118) u122 122)⟩,⟨⟨Z525,Z3837,Z525,Z525⟩,⟨(R Z1348 u59 59),Z4156,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R (R Z2061 u112 112) u120 120),Z2739⟩,⟨⟨(R u71 Z714 71),Z3943,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1480 u125 125),Z2227,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3424,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z972,(R Z4028 u120 120),Z972,Z972⟩,Z1701,Z2398⟩,⟨⟨(R u65 Z396 65),Z3658,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1156 71),Z4108,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1866,Z2626⟩,⟨⟨Z569,Z3881,Z569,Z569⟩,Z1389,(R u121 Z2104 121),(R u54 Z2764 54)⟩,⟨⟨(R u96 Z777 96),Z3961,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u96 Z1518 96),Z2243,(R u57 Z3116 57)⟩⟩,⟨⟨⟨Z188,Z3472,Z188,Z188⟩,⟨Z1004,Z4045,Z1004,Z1004⟩,Z1743,(R u64 Z2443 64)⟩,⟨⟨Z440,Z3716,Z440,Z440⟩,⟨(R u121 Z1251 121),(R Z4124 u112 112),(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u6 Z1912 6),Z2654⟩,⟨⟨Z616,Z3908,Z616,Z616⟩,(R u96 Z1414 96),Z2161,Z2819⟩,⟨⟨Z840,Z3977,Z840,Z840⟩,(R Z1558 u32 32),Z2291,Z3257⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3548,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1048,Z4062,Z1048,Z1048⟩,Z1774,Z2511⟩,⟨⟨Z481,Z3775,Z481,Z481⟩,⟨Z1306,(R Z4140 u112 112),Z1306,Z1306⟩,(R u71 Z1991 71),Z2677⟩,⟨⟨(R u70 Z668 70),Z3926,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1451,Z2197,(R Z2857 u120 120)⟩,⟨⟨Z892,Z3995,Z892,Z892⟩,Z1579,Z2332,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3375,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z931,Z4015,Z931,Z931⟩,(R u65 Z1675 65),Z2382⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3632,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1122 7),Z4084,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1828,(R (R Z2593 u118 118) u122 122)⟩,⟨⟨Z534,Z3854,Z534,Z534⟩,⟨(R Z1370 u123 123),Z4160,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u57 Z2072 57),(R (R Z2750 u118 118) u125 125)⟩,⟨⟨(R u71 Z723 71),Z3947,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1488,Z2231,Z3052⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3433,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z976,Z4032,Z976,Z976⟩,Z1716,Z2421⟩,⟨⟨(R u65 Z408 65),Z3666,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u96 Z1194 96),Z4112,(R u96 Z1194 96),(R u96 Z1194 96)⟩,Z1880,(R Z2641 u123 123)⟩,⟨⟨Z578,Z3896,Z578,Z578⟩,(R u96 Z1402 96),Z2112,(R u54 Z2768 54)⟩,⟨⟨(R u1 Z802 1),Z3965,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u96 Z1523 96),Z2257,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3500,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1017,Z4049,Z1017,Z1017⟩,Z1748,(R u64 Z2455 64)⟩,⟨⟨Z457,Z3722,Z457,Z457⟩,⟨(R u121 Z1258 121),(R Z4128 u120 120),(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u70 Z1944 70),Z2658⟩,⟨⟨(R Z627 u69 69),Z3912,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u96 Z1418 96),(R Z2168 u122 122),Z2824⟩,⟨⟨Z854,Z3981,Z854,Z854⟩,(R u96 Z1564 96),Z2303,(R (R Z3262 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3568,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1057,Z4067,Z1057,Z1057⟩,Z1780,(R u121 Z2523 121)⟩,⟨⟨Z495,Z3783,Z495,Z495⟩,⟨(R Z1320 u122 122),(R Z4144 u112 112),(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u71 Z1999 71),Z2687⟩,⟨⟨(R u70 Z676 70),Z3930,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1457,Z2203,Z2866⟩,⟨⟨Z900,(R Z3999 u112 112),Z900,Z900⟩,(R u96 Z1616 96),Z2336,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3385,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z942,Z4020,Z942,Z942⟩,(R u65 Z1682 65),Z2386⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3644,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1142 71),Z4088,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1841,Z2607⟩,⟨⟨Z550,Z3861,Z550,Z550⟩,⟨(R Z1374 u123 123),(R Z4164 u120 120),(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u57 Z2080 57),(R u54 Z2755 54)⟩,⟨⟨(R u71 Z730 71),Z3951,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u96 Z1509 96),Z2235,(R (R (R Z3100 u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3439,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z984,Z4037,Z984,Z984⟩,Z1725,Z2427⟩,⟨⟨Z417,Z3690,Z417,Z417⟩,⟨(R u57 Z1220 57),Z4116,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1886,(R Z2646 u123 123)⟩,⟨⟨Z587,Z3900,Z587,Z587⟩,(R u96 Z1406 96),(R Z2140 u58 58),Z2808⟩,⟨⟨(R u65 Z824 65),Z3969,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1534,Z2264,(R (R (R (R Z3205 u118 118) u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3509,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R Z1027 u5 5),Z4054,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1754,(R u57 Z2493 57)⟩,⟨⟨Z468,Z3737,Z468,Z468⟩,⟨Z1269,(R Z4132 u112 112),Z1269,Z1269⟩,(R u7 Z1962 7),Z2662⟩,⟨⟨Z633,Z3918,Z633,Z633⟩,Z1428,Z2183,Z2846⟩,⟨⟨Z863,Z3985,Z863,Z863⟩,(R u96 Z1569 96),Z2317,(R u64 Z3267 64)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3574,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4071,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1794,(R u121 Z2531 121)⟩,⟨⟨Z506,Z3789,Z506,Z506⟩,⟨Z1330,Z4148,Z1330,Z1330⟩,(R u71 Z2004 71),(R Z2695 u120 120)⟩,⟨⟨Z686,Z3934,Z686,Z686⟩,Z1465,(R Z2219 u123 123),(R u54 Z2875 54)⟩,⟨⟨Z907,Z4003,Z907,Z907⟩,(R u96 Z1634 96),Z2360,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3337,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z919,(R Z4008 u120 120),Z919,Z919⟩,(R (R u96 Z1639 96) u128 128),Z2372⟩,⟨⟨(R u71 Z308 71),Z3589,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1097 70),Z4076,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1799,Z2570⟩,⟨⟨Z521,Z3830,Z521,Z521⟩,⟨(R Z1345 u59 59),Z4153,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z2034,Z2712⟩,⟨⟨(R u7 Z700 7),Z3939,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1477 u125 125),Z2224,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3412,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z951,Z4025,Z951,Z951⟩,Z1695,Z2394⟩,⟨⟨(R u1 Z379 1),Z3653,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1152 71),(R Z4105 u112 112),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1851,(R Z2619 u59 59)⟩,⟨⟨Z561,Z3868,Z561,Z561⟩,Z1383,(R u121 Z2098 121),(R u54 Z2760 54)⟩,⟨⟨(R Z760 u32 32),Z3958,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1514,Z2240,(R u57 Z3110 57)⟩⟩,⟨⟨⟨Z163,Z3463,Z163,Z163⟩,⟨Z1001,Z4042,Z1001,Z1001⟩,Z1736,(R Z2433 u112 112)⟩,⟨⟨Z433,Z3712,Z433,Z433⟩,⟨(R u57 Z1231 57),Z4121,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R Z1900 u69 69),Z2651⟩,⟨⟨(R Z602 u5 5),Z3905,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1411,Z2150,Z2813⟩,⟨⟨(R u65 Z834 65),Z3974,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1550,(R Z2272 u112 112),(R (R (R Z3210 u118 118) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3519,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1039,(R Z4059 u120 120),Z1039,Z1039⟩,Z1769,(R u57 Z2503 57)⟩,⟨⟨Z477,Z3762,Z477,Z477⟩,⟨(R Z1294 u58 58),Z4137,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u7 Z1976 7),Z2667⟩,⟨⟨(R u70 Z661 70),(R Z3923 u112 112),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1445,(R Z2194 u59 59),(R Z2854 u120 120)⟩,⟨⟨Z884,Z3992,Z884,Z884⟩,Z1575,(R Z2328 u125 125),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3353,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z926,Z4012,Z926,Z926⟩,(R u1 Z1653 1),(R Z2378 u112 112)⟩,⟨⟨(R u71 Z312 71),Z3610,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1116 7),Z4081,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1824,(R (R Z2589 u118 118) u122 122)⟩,⟨⟨Z526,Z3839,Z526,Z526⟩,⟨Z1350,Z4157,Z1350,Z1350⟩,Z2064,Z2742⟩,⟨⟨(R u71 Z717 71),Z3944,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1481,Z2228,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3425,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z973,Z4029,Z973,Z973⟩,Z1704,Z2401⟩,⟨⟨(R u65 Z399 65),Z3660,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1163,(R Z4109 u120 120),Z1163,Z1163⟩,Z1869,Z2627⟩,⟨⟨Z574,Z3882,Z574,Z574⟩,Z1390,(R u121 Z2106 121),(R u54 Z2765 54)⟩,⟨⟨(R Z787 u112 112),Z3962,(R Z787 u112 112),(R Z787 u112 112)⟩,(R u96 Z1519 96),Z2251,(R u57 Z3117 57)⟩⟩,⟨⟨⟨Z189,Z3481,Z189,Z189⟩,⟨Z1005,Z4046,Z1005,Z1005⟩,Z1744,(R u64 Z2445 64)⟩,⟨⟨Z442,Z3718,Z442,Z442⟩,⟨(R u121 Z1252 121),Z4125,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u54 (R u6 Z1915 6) 54),Z2655⟩,⟨⟨Z618,Z3909,Z618,Z618⟩,Z1415,(R Z2164 u122 122),Z2820⟩,⟨⟨Z845,Z3978,Z845,Z845⟩,(R u96 Z1561 96),Z2297,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3563,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1051 u69 69),Z4063,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1775,(R u121 Z2516 121)⟩,⟨⟨Z484,Z3776,Z484,Z484⟩,⟨(R Z1317 u122 122),(R Z4141 u112 112),(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u71 Z1993 71),Z2681⟩,⟨⟨(R u70 Z670 70),Z3927,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1453,Z2198,(R u64 (R u54 Z2861 54) 64)⟩,⟨⟨Z894,Z3996,Z894,Z894⟩,Z1586,Z2333,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3380,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z933,Z4016,Z933,Z933⟩,(R u65 Z1676 65),Z2383⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3633,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1127 7),Z4085,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1833,Z2594⟩,⟨⟨Z535,Z3858,Z535,Z535⟩,⟨(R Z1371 u123 123),Z4161,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u57 Z2074 57),(R (R Z2751 u118 118) u125 125)⟩,⟨⟨(R u71 Z726 71),Z3948,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1505 u32 32),Z2232,(R (R Z3076 u58 58) u59 59)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3434,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z977,Z4033,Z977,Z977⟩,Z1721,Z2422⟩,⟨⟨(R u65 Z409 65),Z3670,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u96 Z1200 96),Z4113,(R u96 Z1200 96),(R u96 Z1200 96)⟩,Z1881,(R Z2642 u123 123)⟩,⟨⟨Z579,Z3897,Z579,Z579⟩,Z1403,Z2117,(R u54 Z2770 54)⟩,⟨⟨(R u1 Z806 1),Z3966,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1525,Z2258,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3501,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1019,Z4051,Z1019,Z1019⟩,Z1749,Z2457⟩,⟨⟨Z460,Z3724,Z460,Z460⟩,⟨(R u121 Z1260 121),Z4129,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u70 Z1946 70),Z2659⟩,⟨⟨(R Z628 u69 69),Z3915,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u96 Z1419 96),(R Z2169 u122 122),Z2843⟩,⟨⟨Z856,Z3982,Z856,Z856⟩,(R u96 Z1565 96),Z2304,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3569,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1065 6),Z4068,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1784,(R u121 Z2525 121)⟩,⟨⟨Z500,Z3784,Z500,Z500⟩,⟨(R Z1321 u122 122),(R Z4145 u112 112),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z2000 71),Z2688⟩,⟨⟨(R u70 Z677 70),(R Z3931 u120 120),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1459,Z2209,(R u64 Z2867 64)⟩,⟨⟨Z902,(R Z4000 u112 112),Z902,Z902⟩,(R u96 Z1618 96),Z2340,Z3322⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3386,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z945,Z4021,Z945,Z945⟩,(R u65 Z1684 65),Z2387⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3645,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1144 71),Z4089,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1847,(R Z2615 u59 59)⟩,⟨⟨Z551,Z3862,Z551,Z551⟩,⟨Z1375,Z4165,Z1375,Z1375⟩,(R u57 Z2081 57),(R u54 Z2756 54)⟩,⟨⟨(R u71 Z732 71),Z3952,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u96 Z1510 96),Z2236,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3441,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z986,Z4038,Z986,Z986⟩,Z1727,(R Z2429 u112 112)⟩,⟨⟨Z421,Z3696,Z421,Z421⟩,⟨(R u57 Z1223 57),Z4117,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1889,Z2647⟩,⟨⟨Z590,Z3901,Z590,Z590⟩,(R u96 Z1407 96),(R Z2141 u58 58),Z2809⟩,⟨⟨(R u65 Z826 65),Z3970,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1545,Z2265,(R (R (R (R Z3206 u118 118) u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3512,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1032,(R Z4055 u112 112),Z1032,Z1032⟩,Z1757,(R u57 Z2496 57)⟩,⟨⟨Z469,Z3739,Z469,Z469⟩,⟨Z1290,Z4133,Z1290,Z1290⟩,(R u7 Z1965 7),Z2663⟩,⟨⟨(R u6 Z635 6),Z3919,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1431,Z2185,Z2847⟩,⟨⟨Z875,Z3986,Z875,Z875⟩,(R u96 Z1570 96),(R Z2323 u125 125),(R u64 Z3269 64)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3575,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1086 70),Z4072,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1795,(R u121 Z2532 121)⟩,⟨⟨Z507,Z3791,Z507,Z507⟩,⟨Z1334,(R Z4149 u120 120),Z1334,Z1334⟩,Z2005,(R Z2696 u120 120)⟩,⟨⟨(R u7 Z691 7),Z3935,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1466,(R Z2220 u123 123),(R u57 Z2923 57)⟩,⟨⟨Z909,Z4004,Z909,Z909⟩,(R (R u96 Z1635 96) u128 128),Z2361,Z3328⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2192452 ok2192452)

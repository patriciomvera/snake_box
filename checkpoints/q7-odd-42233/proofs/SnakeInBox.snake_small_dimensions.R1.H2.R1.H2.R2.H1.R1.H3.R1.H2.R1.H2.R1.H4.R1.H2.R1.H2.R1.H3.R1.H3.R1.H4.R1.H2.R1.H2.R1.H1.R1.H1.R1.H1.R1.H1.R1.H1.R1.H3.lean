import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1833036 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3162407) (lf 548883) (lf 548883)) (lf 7449468967) (lf 128107668906183) (lf 53332690051153)) (node (node (lf 14564139159) (lf 3490139) (lf 14564139159) (lf 14564139159)) (lf 828761849185206420) (lf 13893198023) (lf 1080992019110232232)) (node (node (lf 14966595743) (lf 128654135607336) (lf 14966595743) (lf 14966595743)) (lf 103916399665325) (lf 12617996333166656897046) (lf 140203907735787)) (node (node (lf 126455112851618) (lf 138552827412566) (lf 126455112851618) (lf 126455112851618)) (lf 1597507) (lf 68725987057693) (lf 1711436585663037500))) (node (node (node (lf 385055) (lf 3359031) (lf 385055) (lf 385055)) (lf 62125695688745) (lf 12175328513094859710530) (lf 8302034753247350751392)) (node (node (lf 50031738740763) (lf 3391851) (lf 50031738740763) (lf 50031738740763)) (lf 12416622761) (lf 132506252353743) (lf 130307900334251)) (node (node (lf 12953329821) (lf 139650057355316) (lf 12953329821) (lf 12953329821)) (lf 9298010295745849426076) (lf 119311441764553) (lf 9372026984762366017710)) (node (node (lf 8560081976655523119240) (lf 1966192) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1613893) (lf 139103322218701) (lf 1720444884026638398))) (node (node (node (lf 10403111059) (lf 3506497) (lf 10403111059) (lf 10403111059)) (lf 1080961229026328744) (lf 7315497035) (lf 1053968771877191842)) (node (node (lf 1946378261) (lf 3424627) (lf 1946378261) (lf 1946378261)) (lf 103916399648923) (lf 5839151123) (lf 68726792478765)) (node (node (lf 15235063971) (lf 123158187999296) (lf 15235063971) (lf 15235063971)) (lf 140200686117051) (lf 1794139) (lf 132507057856721)) (node (lf 129205167038635) (lf 56630151028807) (lf 69825498701911) (lf 3547567))) (node (node (node (lf 14295670933) (lf 3260747) (lf 14295670933) (lf 14295670933)) (lf 12550824099) (lf 15906611405) (lf 1071984270166999238)) (node (node (lf 12684861589) (lf 3383707) (lf 12684861589) (lf 12684861589)) (lf 33539064504349) (lf 102762974726248130400632900) (lf 1135039063399170220)) (node (node (lf 98967322140834) (lf 139651399532616) (lf 98967322140834) (lf 98967322140834)) (lf 11806208975238511067168) (lf 999920078253867162) (lf 1859795)) (node (lf 12684992683) (lf 963883583378350274) (lf 140202833862863) (lf 3227925)))) (node (node (node (node (lf 1597603) (lf 3522857) (lf 1597603) (lf 1597603)) (lf 11879702695) (lf 128107668906181) (lf 12986944728738600517712)) (node (node (lf 14563844233) (lf 3408225) (lf 14563844233) (lf 14563844233)) (lf 1396149973103820838) (lf 16040714439) (lf 61030211084331)) (node (node (lf 12819095703) (lf 102266661453876) (lf 12819095703) (lf 12819095703)) (lf 139100906021021) (lf 122609976533143) (lf 132507192058063)) (node (node (lf 26940786663461) (lf 126458467762266) (lf 26940786663461) (lf 26940786663461)) (lf 5033746499) (lf 123709890978005) (lf 14020088509751603462204))) (node (node (node (lf 1433759) (lf 3506487) (lf 1433759) (lf 1433759)) (lf 62126769446957) (lf 129206375243971) (lf 1013430876934635680)) (node (node (lf 102815008792731) (lf 3342701) (lf 102815008792731) (lf 102815008792731)) (lf 1581241) (lf 1008921229322191048) (lf 131407411765419)) (node (node (lf 1008911880453079196) (lf 117660227125306) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 35738356244511) (lf 14564384969) (lf 9372022478413690945710)) (node (node (lf 1400875) (lf 131956831289446) (lf 1400875) (lf 1400875)) (lf 112713432342723) (lf 9298167940976811344076) (lf 17114710206))) (node (node (node (lf 7748434236364146507923) (lf 3227973) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1466419) (lf 6241755205) (lf 56631493189671)) (node (node (lf 4093911069) (lf 3252619) (lf 4093911069) (lf 4093911069)) (lf 105015911211163) (lf 14698586323) (lf 13429788191944845393964)) (node (node (lf 12013887651) (lf 131954281152576) (lf 12013887651) (lf 12013887651)) (lf 140200551866527) (lf 12765561280206010400794) (lf 1085498367919587504)) (node (lf 129205167022243) (lf 56630687948871) (lf 69825364451415) (lf 3178765))) (node (node (node (lf 5838659603) (lf 3424597) (lf 5838659603) (lf 5838659603)) (lf 33538661834773) (lf 5436465223) (lf 1071983720075411622)) (node (node (lf 1302559) (lf 3506559) (lf 1302559) (lf 1302559)) (lf 35738221977645) (lf 121510599237829) (lf 62129856929871)) (node (node (lf 2751782947) (lf 1736788) (lf 2751782947) (lf 2751782947)) (lf 106115691421857) (lf 1810525) (lf 8389566549)) (node (lf 15906250925) (lf 1035945575865442498) (lf 122610245099679) (lf 3162395)))) (node (node (node (node (lf 17717329929) (lf 3260715) (lf 17717329929) (lf 17717329929)) (lf 12819226795) (lf 7969930299079227113608) (lf 12986944728738332016672)) (node (node (lf 828750302433935496) (lf 3514795) (lf 828750302433935496) (lf 828750302433935496)) (lf 1515577) (lf 53331750412361) (lf 61030076801099)) (node (node (lf 1318945) (lf 117659824472116) (lf 1318945) (lf 1318945)) (lf 139101174472877) (lf 999917878962077846) (lf 140203773485287)) (node (node (lf 89464347826477860678582308) (lf 1835104) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 13624713411) (lf 121510733455565) (lf 16980345020))) (node (node (node (lf 1543675923) (lf 3440955) (lf 1543675923) (lf 1543675923)) (lf 132503030849709) (lf 129207314800843) (lf 6913024035)) (node (node (lf 102815008776339) (lf 3408241) (lf 102815008776339) (lf 102815008776339)) (lf 34638710399019) (lf 1080987069898653896) (lf 1071986469458493610)) (node (node (lf 2886000675) (lf 128655343566906) (lf 2886000675) (lf 2886000675)) (lf 8523358271) (lf 15101272277) (lf 13577312605488510992432)) (node (node (lf 58827026554915) (lf 138554169589866) (lf 58827026554915) (lf 58827026554915)) (lf 112163609419970) (lf 9298154428528259072156) (lf 3187075))) (node (node (node (lf 1243022086335799314) (lf 3375433) (lf 1243022086335799314) (lf 1243022086335799314)) (lf 483379) (lf 13758980293) (lf 13208364209916567142438)) (node (node (lf 6241624093) (lf 3375485) (lf 6241624093) (lf 6241624093)) (lf 855787295844155546) (lf 14430134467) (lf 139104127639757)) (node (node (lf 29139809902627) (lf 117661166649416) (lf 29139809902627) (lf 29139809902627)) (lf 1144019871287591070) (lf 122610379350171) (lf 1085497268139327664)) (node (lf 3020251173) (lf 127007083520195) (lf 69825364418591) (lf 3293453))) (node (node (node (lf 14429642899) (lf 3408215) (lf 14429642899) (lf 14429642899)) (lf 93091568025196665124454420) (lf 6375989323) (lf 57731273269289)) (node (node (lf 6375612447) (lf 105564391079976) (lf 6375612447) (lf 6375612447)) (lf 68723570810925) (lf 990910679573217476) (lf 69826572574799)) (node (node (lf 6912548903) (lf 138552693194836) (lf 6912548903) (lf 6912548903)) (lf 106115557171377) (lf 53332555816989) (lf 1900760)) (node (lf 8707709976289488486564) (lf 57729259987013) (lf 140202699579551) (lf 3178785)))) (node (node (node (node (lf 1417373) (lf 3391797) (lf 1417373) (lf 1417373)) (lf 16040583343) (lf 1663051) (lf 123710025113761)) (node (node (lf 972878685320429704) (lf 3457383) (lf 972878685320429704) (lf 972878685320429704)) (lf 35737953542185) (lf 62128917192777) (lf 13355938164155175485482)) (node (node (lf 1297089471455674396) (lf 126455917625396) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 7084401006900703232156) (lf 48934106603593) (lf 140203773485231)) (node (node (lf 128104984289445) (lf 138553498501216) (lf 128104984289445) (lf 128104984289445)) (lf 15235342531) (lf 139103053766813) (lf 210015244632158))) (node (node (node (lf 10134659219) (lf 3375425) (lf 10134659219) (lf 10134659219)) (lf 132503030833321) (lf 1053962173398221003) (lf 15504007363)) (node (node (lf 837756402579759250) (lf 3506545) (lf 837756402579759250) (lf 837756402579759250)) (lf 105016045559987) (lf 5704933443) (lf 68727060930667)) (node (node (lf 87650737709102135901454371) (lf 109964048269376) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 8523341871) (lf 15101272265) (lf 132507192107241)) (node (node (lf 102816082665643) (lf 139654889193596) (lf 102816082665643) (lf 102816082665643)) (lf 1630279) (lf 53332690034767) (lf 3326211))) (node (node (node (lf 99516339626131) (lf 3490121) (lf 99516339626131) (lf 99516339626131)) (lf 3959840787) (lf 14832771277) (lf 131407277777095)) (node (node (lf 14832345243) (lf 3473789) (lf 14832345243) (lf 14832345243)) (lf 35738222026805) (lf 8043744303020015894674) (lf 1135039063399416012)) (node (node (lf 99517413499043) (lf 126457259802696) (lf 99517413499043) (lf 99517413499043)) (lf 35737953509409) (lf 122610245066907) (lf 811091)) (node (lf 4094009381) (lf 118211393151171) (lf 123710025195679) (lf 3244303))) (node (node (node (lf 10805764245) (lf 3539287) (lf 10805764245) (lf 10805764245)) (lf 103916265447573) (lf 14027448523) (lf 15638257833)) (node (node (lf 6375596055) (lf 119858042454056) (lf 6375596055) (lf 6375596055)) (lf 106115557187765) (lf 990910679573102740) (lf 69826438291535)) (node (node (lf 127004935774371) (lf 1753174) (lf 127004935774371) (lf 127004935774371)) (lf 869299194305118368) (lf 53332555767885) (lf 15571026104)) (node (lf 7449485359) (lf 110514274869385) (lf 9371954918371161129118) (lf 3457315))))) (node (node (node (node (node (lf 141841429446674) (lf 3211559) (lf 141841429446674) (lf 141841429446674)) (lf 7449600047) (lf 119310502125705) (lf 53332690018337)) (node (node (lf 12416458901) (lf 3277149) (lf 12416458901) (lf 12416458901)) (lf 846776247694688404) (lf 14966972619) (lf 1925227)) (node (node (lf 10671579287) (lf 131952670539816) (lf 10671579287) (lf 10671579287)) (lf 103916399665309) (lf 12617969311018801217558) (lf 132507192090831)) (node (node (lf 126455515512999) (lf 139652339056726) (lf 126455515512999) (lf 126455515512999)) (lf 4765294659) (lf 68725718556749) (lf 1711436585662906428))) (node (node (node (lf 647199) (lf 3408183) (lf 647199) (lf 647199)) (lf 62126769446959) (lf 120410416455883) (lf 1013431976714764448)) (node (node (lf 50031738707987) (lf 3457387) (lf 50031738707987) (lf 50031738707987)) (lf 12416622761) (lf 132505178579145) (lf 130307900137643)) (node (node (lf 15100813469) (lf 105565599039546) (lf 15100813469) (lf 15100813469)) (lf 9298023808193998979228) (lf 14564384981) (lf 8855513644349823500462)) (node (node (lf 8560118005452542083208) (lf 2064508) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 46734143692867) (lf 139103322218653) (lf 1720444884026638398))) (node (node (node (lf 12013723795) (lf 3522881) (lf 12013723795) (lf 12013723795)) (lf 1080969475564880044) (lf 5436448837) (lf 1892455)) (node (node (lf 4093878299) (lf 3473779) (lf 4093878299) (lf 4093878299)) (lf 103916399583387) (lf 6107586627) (lf 68727060930637)) (node (node (lf 11476983971) (lf 1572928) (lf 11476983971) (lf 11476983971)) (lf 140200686117039) (lf 52233044189211) (lf 132507057856689)) (node (lf 102816082649251) (lf 56630687899719) (lf 53332690001951) (lf 3383707))) (node (node (node (lf 117110136348821) (lf 3178833) (lf 117110136348821) (lf 117110136348821)) (lf 12550824083) (lf 8707854109071898132676) (lf 1071984270166999206)) (node (node (lf 14832345237) (lf 3408255) (lf 14832345237) (lf 14832345237)) (lf 68723570860085) (lf 102762089264516544363790356) (lf 1957999)) (node (node (lf 98967590600869) (lf 117661971955796) (lf 98967590600869) (lf 98967590600869)) (lf 11806208974138999439392) (lf 999920078253801626) (lf 1859763)) (node (lf 15906218155) (lf 1035941177416278210) (lf 140202833862815) (lf 3277077)))) (node (node (node (node (lf 13020446866) (lf 3162411) (lf 13020446866) (lf 13020446866)) (lf 12819243183) (lf 128106595131529) (lf 106389051217826615441096736)) (node (node (lf 14564139157) (lf 3440993) (lf 14564139157) (lf 14564139157)) (lf 1396149973103820822) (lf 16040845519) (lf 59930565173323)) (node (node (lf 14966579351) (lf 105565196386356) (lf 14966579351) (lf 14966579351)) (lf 106115557138605) (lf 999917878962176198) (lf 132507192058031)) (node (node (lf 22542605918217) (lf 131956025983066) (lf 22542605918217) (lf 22542605918217)) (lf 6644359235) (lf 123709890977997) (lf 139104127525053))) (node (node (node (lf 1695903) (lf 3522871) (lf 1695903) (lf 1695903)) (lf 62126769446953) (lf 129207314784459) (lf 1859683)) (node (node (lf 120407194837147) (lf 3285391) (lf 120407194837147) (lf 120407194837147)) (lf 1515689) (lf 1080978823360118984) (lf 129207851638955)) (node (node (lf 1335331) (lf 123157785346106) (lf 1335331) (lf 1335331)) (lf 69823350956091) (lf 1777879) (lf 1974385)) (node (node (lf 32438613270563) (lf 138553901154406) (lf 32438613270563) (lf 32438613270563)) (lf 117111478853827) (lf 8265136760400524181660) (lf 17114579134))) (node (node (node (lf 1220629) (lf 3342661) (lf 1220629) (lf 1220629)) (lf 434227) (lf 7315497029) (lf 13208364209916567371846)) (node (node (lf 6241394717) (lf 3449251) (lf 6241394717) (lf 6241394717)) (lf 102816351084699) (lf 14295916739) (lf 139104396091627)) (node (node (lf 15235113123) (lf 138551351017536) (lf 15235113123) (lf 15235113123)) (lf 864796144299262110) (lf 12765570287405265141786) (lf 8892402629997261095088)) (node (lf 837765199746654370) (lf 12027736546106405347394) (lf 69825364451407) (lf 3195149))) (node (node (node (lf 5838725143) (lf 3473749) (lf 5838725143) (lf 5838725143)) (lf 93089501971846011145191444) (lf 6376005711) (lf 1908841)) (node (node (lf 2214846491) (lf 3539327) (lf 2214846491) (lf 2214846491)) (lf 35738221977629) (lf 121510599237781) (lf 62129856929839)) (node (node (lf 56627600613411) (lf 126458065109076) (lf 56627600613411) (lf 56627600613411)) (lf 106115691389105) (lf 53332555817045) (lf 8389566517)) (node (lf 12684992677) (lf 1646665) (lf 140202699612367) (lf 3195163)))) (node (node (node (node (lf 13490266249) (lf 3309867) (lf 13490266249) (lf 13490266249)) (lf 16040452267) (lf 8560262138234951729288) (lf 12986944727638820388896)) (node (node (lf 972865490509791368) (lf 3359079) (lf 972865490509791368) (lf 972865490509791368)) (lf 4362543157) (lf 62128917192783) (lf 61030076801067)) (node (node (lf 53330676293663) (lf 119858847760436) (lf 53330676293663) (lf 53330676293663)) (lf 139101174472861) (lf 999917328870719638) (lf 131407411994831)) (node (node (lf 89464347826477860678582280) (lf 126458870415456) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 15235326147) (lf 139103053766869) (lf 139104060407996))) (node (node (node (lf 1812111379) (lf 3522875) (lf 1812111379) (lf 1812111379)) (lf 106114751783081) (lf 129207314768067) (lf 7181459523)) (node (node (lf 120407194820755) (lf 3441009) (lf 120407194820755) (lf 120407194820755)) (lf 11584834534455804051498) (lf 1728595) (lf 1062978719843958954)) (node (node (lf 3422871587) (lf 131953878499386) (lf 3422871587) (lf 3422871587)) (lf 8523341883) (lf 14564368585) (lf 13577312605488510795824)) (node (node (lf 58827831894059) (lf 139653681234026) (lf 58827831894059) (lf 58827831894059)) (lf 116561655931074) (lf 9298167940976408625308) (lf 3195139))) (node (node (node (lf 1243039678521843730) (lf 3408201) (lf 1243039678521843730) (lf 1243039678521843730)) (lf 417827) (lf 14832738507) (lf 13208364209366475784230)) (node (node (lf 10805813403) (lf 3391869) (lf 10805813403) (lf 10805813403)) (lf 846779546229620890) (lf 14430134419) (lf 139104127639725)) (node (node (lf 29140078370853) (lf 119860189937736) (lf 29140078370853) (lf 29140078370853)) (lf 1144019321196232862) (lf 121510733439179) (lf 958563)) (node (lf 7315234859) (lf 118211393167559) (lf 123710025195735) (lf 3326221))) (node (node (node (lf 14429708439) (lf 3424599) (lf 14429708439) (lf 14429708439)) (lf 93091568025198314593222676) (lf 7449731147) (lf 62129453998121)) (node (node (lf 2080595991) (lf 109962437656616) (lf 2080595991) (lf 2080595991)) (lf 68723570810909) (lf 990910679573217428) (lf 69826572574767)) (node (node (lf 6912532515) (lf 139652204838996) (lf 6912532515) (lf 6912532515)) (lf 106115557171361) (lf 68725718605909) (lf 1900728)) (node (lf 1433647) (lf 99135754527527676485877828) (lf 9371954918371161194702) (lf 3211553)))) (node (node (node (node (lf 1679517) (lf 3424565) (lf 1679517) (lf 1679517)) (lf 8781505959783715651750) (lf 58829979623499) (lf 123709890961617)) (node (node (lf 972878685320413320) (lf 3506535) (lf 972878685320413320) (lf 972878685320413320)) (lf 106115288703145) (lf 12396716465226540220488) (lf 131407546245347)) (node (node (lf 10805829789) (lf 128654940913716) (lf 10805829789) (lf 10805829789)) (lf 9298023808194401697964) (lf 53332287348809) (lf 140203773452495)) (node (node (lf 101716168319113) (lf 139653010145376) (lf 101716168319113) (lf 101716168319113)) (lf 14161633475) (lf 123709890928845) (lf 210015244632126))) (node (node (node (lf 10403094675) (lf 3408193) (lf 10403094675) (lf 10403094675)) (lf 132504104607917) (lf 1679437) (lf 15504007331)) (node (node (lf 981871590655615122) (lf 3539313) (lf 981871590655615122) (lf 981871590655615122)) (lf 105016045559979) (lf 5704933395) (lf 62129722712141)) (node (node (lf 11208532131) (lf 116561118134336) (lf 11208532131) (lf 11208532131)) (lf 8523341855) (lf 15101272265) (lf 132507192107217)) (node (lf 129204361732267) (lf 47833655337027) (lf 69825498701915) (lf 3416479))) (node (node (node (lf 117110136283283) (lf 3162443) (lf 117110136283283) (lf 117110136283283)) (lf 12550840499) (lf 15906513101) (lf 131407277777063)) (node (node (lf 10805813397) (lf 3506557) (lf 10805813397) (lf 10805813397)) (lf 35738222026797) (lf 1744981) (lf 1135039063399415980)) (node (node (lf 99517413531813) (lf 128656283091016) (lf 99517413531813) (lf 99517413531813)) (lf 96716463925156082222497824) (lf 122610245001371) (lf 811059)) (node (lf 7315365933) (lf 127007486173379) (lf 123710025162959) (lf 3260687))) (node (node (node (lf 12416376981) (lf 3359067) (lf 12416376981) (lf 12416376981)) (lf 103915996881045) (lf 14027448519) (lf 16175145161)) (node (node (lf 10805829787) (lf 123156577386536) (lf 10805829787) (lf 10805829787)) (lf 106115557187757) (lf 1761367) (lf 69826438291503)) (node (node (lf 127005338443943) (lf 126458199326806) (lf 127005338443943) (lf 127005338443943)) (lf 869299194305052832) (lf 68725987057749) (lf 15571026104)) (node (lf 3154468903) (lf 119311039013063) (lf 9371954918370892693662) (lf 3178789))))) (node (node (node (node (node (lf 1335443) (lf 3309863) (lf 1335443) (lf 1335443)) (lf 91277957943850287122169894) (lf 128106595147913) (lf 53332555800609)) (node (node (lf 14563942549) (lf 3318163) (lf 14563942549) (lf 14563942549)) (lf 846777897163456660) (lf 16040714443) (lf 61030211084387)) (node (node (lf 12819095707) (lf 138549740404776) (lf 12819095707) (lf 12819095707)) (lf 139100906021045) (lf 12617996332616565440534) (lf 132507192090799)) (node (node (lf 126455515504802) (lf 123159932829786) (lf 126455515504802) (lf 126455515504802)) (lf 5033730115) (lf 68725718556701) (lf 1711436585126035516))) (node (node (node (lf 647215) (lf 3424567) (lf 647215) (lf 647215)) (lf 35737416605737) (lf 129206509478091) (lf 1013431976714698912)) (node (node (lf 10404224882845128286226) (lf 3195245) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1515701) (lf 132506252353741) (lf 131407411962059)) (node (node (lf 123708011454621) (lf 109963645616186) (lf 123708011454621) (lf 123708011454621)) (lf 1564735) (lf 14564384981) (lf 9372026984762365821102)) (node (node (lf 8560118009301034123400) (lf 2080894) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 46734412161093) (lf 139103053717709) (lf 140203773386943))) (node (node (node (lf 12013756563) (lf 3547567) (lf 12013756563) (lf 12013756563)) (lf 1080969475564880040) (lf 6241787981) (lf 57731273482279)) (node (node (lf 6241361947) (lf 3506547) (lf 6241361947) (lf 6241361947)) (lf 105015911276715) (lf 6107586579) (lf 68727060930605)) (node (node (lf 12013854883) (lf 126456722931776) (lf 12013854883) (lf 12013854883)) (lf 140200686117023) (lf 12765570287955625001034) (lf 132506789224625)) (node (lf 129204361715875) (lf 47834057990211) (lf 69825498701903) (lf 3178761))) (node (node (node (lf 954862087519248530) (lf 3375445) (lf 954862087519248530) (lf 954862087519248530)) (lf 837768498751226002) (lf 1695823) (lf 1044962122311188646)) (node (node (lf 14832607389) (lf 3441023) (lf 14832607389) (lf 14832607389)) (lf 68723570860077) (lf 102762974726248130400632852) (lf 62129856929895)) (node (node (lf 1368103) (lf 119860995244116) (lf 1368103) (lf 1368103)) (lf 106115691421881) (lf 990912328639266970) (lf 1728691)) (node (lf 11879686309) (lf 1035945575462789314) (lf 122610245099727) (lf 3293461)))) (node (node (node (node (lf 1122313) (lf 3195179) (lf 1122313) (lf 1122313)) (lf 16040468655) (lf 128107668971721) (lf 12986944728738600517664)) (node (node (lf 12416458889) (lf 3473761) (lf 12416458889) (lf 12416458889)) (lf 1396146674166186006) (lf 8781650092566125297862) (lf 59930565173291)) (node (node (lf 14966841503) (lf 109963242962996) (lf 14966841503) (lf 14966841503)) (lf 106115557138589) (lf 999917878962176150) (lf 140203907735759)) (node (node (lf 57727112241189) (lf 138553095848026) (lf 57727112241189) (lf 57727112241189)) (lf 6644392003) (lf 139103322218715) (lf 16980476124))) (node (node (node (lf 1695919) (lf 3359035) (lf 1695919) (lf 1695919)) (lf 97318524526761) (lf 120410416439491) (lf 7181492323)) (node (node (lf 102814874558611) (lf 3309935) (lf 102814874558611) (lf 102814874558611)) (lf 1531963) (lf 1080987069898670284) (lf 1071986469458690250)) (node (node (lf 2617548835) (lf 1523770) (lf 2617548835) (lf 2617548835)) (lf 4362592303) (lf 123709622493385) (lf 62129856946225)) (node (node (lf 58827831877675) (lf 139653412798566) (lf 58827831877675) (lf 58827831877675)) (lf 117111747289283) (lf 9298167940976811344028) (lf 140203706269886))) (node (node (node (lf 46732801122323) (lf 3162439) (lf 46732801122323) (lf 46732801122323)) (lf 3959857203) (lf 7315628109) (lf 13208364209916567371814)) (node (node (lf 4093878293) (lf 3187075) (lf 4093878293) (lf 4093878293)) (lf 855787295844221098) (lf 14295916691) (lf 132507057873101)) (node (node (lf 8338730055520019054755) (lf 139650862661696) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1144019871287689390) (lf 122610379350227) (lf 1085498367919390896)) (node (lf 1053937981860438178) (lf 113812943986883) (lf 69825364451359) (lf 3244301))) (node (node (node (lf 1252047977422446610) (lf 3490133) (lf 1252047977422446610) (lf 1252047977422446610)) (lf 93091568025198314593337380) (lf 7449747535) (lf 62129454243913)) (node (node (lf 2214846487) (lf 98967321215016) (lf 2214846487) (lf 2214846487)) (lf 68723839311925) (lf 119311307415701) (lf 69826572574823)) (node (node (lf 3154452519) (lf 128657088397396) (lf 3154452519) (lf 3154452519)) (lf 106115691389089) (lf 53332555817037) (lf 7852433461)) (node (lf 15906218149) (lf 44535120453701) (lf 140202699612319) (lf 3244315)))) (node (node (node (node (lf 13423149193) (lf 3522863) (lf 13423149193) (lf 13423149193)) (lf 12819226791) (lf 8560262142083443769480) (lf 123710025179345)) (node (node (lf 972878685320429716) (lf 3408231) (lf 972878685320429716) (lf 972878685320429716)) (lf 3825639465) (lf 53331750395977) (lf 13355938164705535475786)) (node (node (lf 53330676293661) (lf 123157382692916) (lf 53330676293661) (lf 53330676293661)) (lf 139100905971885) (lf 1777753) (lf 131407411994799)) (node (node (lf 128104447402149) (lf 128657893703776) (lf 128104447402149) (lf 128104447402149)) (lf 13624729795) (lf 121510733455517) (lf 139104060407996))) (node (node (node (lf 3422724115) (lf 3277117) (lf 3422724115) (lf 3422724115)) (lf 132504104607919) (lf 981897982156300482) (lf 7181459491)) (node (node (lf 120409073901723) (lf 3457393) (lf 120409073901723) (lf 120409073901723)) (lf 11584834534455804051482) (lf 5839167571) (lf 1071985919098699946)) (node (node (lf 6644097059) (lf 138550948364346) (lf 6644097059) (lf 6644097059)) (lf 69823216705583) (lf 14564368585) (lf 13577312605488242360368)) (node (node (lf 58827831861283) (lf 138554572243056) (lf 58827831861283) (lf 58827831861283)) (lf 116561924366530) (lf 1826911) (lf 3219847))) (node (node (node (lf 12147925139) (lf 3424585) (lf 12147925139) (lf 12147925139)) (lf 417811) (lf 15906480331) (lf 131407277777123)) (node (node (lf 10537361557) (lf 3416479) (lf 10537361557) (lf 10537361557)) (lf 855786745484361882) (lf 14698569923) (lf 139104396091597)) (node (node (lf 1315075283132653602) (lf 123158724870216) (lf 1315075283132653602) (lf 1315075283132653602)) (lf 1581121) (lf 121510733439131) (lf 958547)) (node (lf 3288703013) (lf 127007486189767) (lf 123710025195727) (lf 3162383))) (node (node (node (lf 118208171532435) (lf 3473751) (lf 118208171532435) (lf 118208171532435)) (lf 101716973740181) (lf 6375989319) (lf 16175145191)) (node (node (lf 4228112411) (lf 116559507521576) (lf 4228112411) (lf 4228112411)) (lf 95507501207548606221221916) (lf 972894631594852500) (lf 69826438324327)) (node (node (lf 6912598055) (lf 119861129461846) (lf 6912598055) (lf 6912598055)) (lf 7121298999747529801888) (lf 68725718605901) (lf 1769656)) (node (lf 3288719403) (lf 99135754527527676485877768) (lf 8265145767599913156766) (lf 3244321)))) (node (node (node (node (lf 1679533) (lf 3473717) (lf 1679533) (lf 1679533)) (lf 1450033) (lf 58829979607107) (lf 123709890961569)) (node (node (lf 1269787) (lf 3539303) (lf 1269787) (lf 1269787)) (lf 12953526453) (lf 123709085573325) (lf 131407546245323)) (node (node (lf 12953329823) (lf 131953475846196) (lf 12953329823) (lf 12953329823)) (lf 9298023808194401697948) (lf 53332287332425) (lf 140203773452463)) (node (node (lf 128105521160357) (lf 1884262) (lf 128105521160357) (lf 128105521160357)) (lf 15235375299) (lf 139103322218709) (lf 210015244501054))) (node (node (node (lf 12013707411) (lf 3440961) (lf 12013707411) (lf 12013707411)) (lf 132504104607913) (lf 5436448843) (lf 15772442819)) (node (node (lf 1286173) (lf 3359091) (lf 1286173) (lf 1286173)) (lf 105016045559963) (lf 6107619411) (lf 62129722712109)) (node (node (lf 11476967587) (lf 117660629778496) (lf 11476967587) (lf 11476967587)) (lf 106115691405487) (lf 1843417) (lf 132507192107185)) (node (lf 102815948431523) (lf 56629748359235) (lf 53332690034719) (lf 3449251))) (node (node (node (lf 12147990677) (lf 3195211) (lf 12147990677) (lf 12147990677)) (lf 12148170915) (lf 14832738501) (lf 128108608413863)) (node (node (lf 12684894365) (lf 3539325) (lf 12684894365) (lf 12684894365)) (lf 68723839311931) (lf 48933972369429) (lf 1080994218401956012)) (node (node (lf 810742502202319010) (lf 131954818023496) (lf 810742502202319010) (lf 810742502202319010)) (lf 11806208975238779568176) (lf 120410684874907) (lf 679987)) (node (lf 11879686315) (lf 127008023044291) (lf 140202833862871) (lf 3293455))) (node (node (node (lf 12416458903) (lf 3391835) (lf 12416458903) (lf 12416458903)) (lf 846777897163571364) (lf 14966989007) (lf 16175145129)) (node (node (lf 10805829783) (lf 1376296) (lf 10805829783) (lf 10805829783)) (lf 106115557187741) (lf 52232641470487) (lf 110620845065368920025317422)) (node (node (lf 127005338427555) (lf 128657222615126) (lf 127005338427555) (lf 127005338427555)) (lf 869299194036617376) (lf 53332555767837) (lf 2072701)) (node (lf 7449468971) (lf 128107132035271) (lf 1843297) (lf 3227941))))) (node (node (node (node (node (lf 1597587) (lf 3375401) (lf 1597587) (lf 1597587)) (lf 11879702699) (lf 128107132035269) (lf 53332555735073)) (node (node (lf 12416360585) (lf 3375457) (lf 12416360585) (lf 12416360585)) (lf 3825524759) (lf 14966972615) (lf 61030211084363)) (node (node (lf 14966579355) (lf 139649252048936) (lf 14966579355) (lf 14966579355)) (lf 139100906021037) (lf 122610110881991) (lf 140203907735783)) (node (node (lf 1384489) (lf 1785946) (lf 1384489) (lf 1384489)) (lf 6644342851) (lf 105180088500219139439820828) (lf 14020088509751603462204))) (node (node (node (lf 148439304618014) (lf 3473719) (lf 148439304618014) (lf 148439304618014)) (lf 62125695672361) (lf 120410282221763) (lf 1013431976446263456)) (node (node (lf 10404368998033204142098) (lf 3309933) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12953526441) (lf 132506252353737) (lf 131407411962027)) (node (node (lf 15101075617) (lf 116560715481146) (lf 15101075617) (lf 15101075617)) (lf 4362592315) (lf 15101272279) (lf 9372026984762097385646)) (node (node (lf 8560118009301034107016) (lf 128658296356966) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1459208065542299714) (lf 139103053717661) (lf 17114710238))) (node (node (node (lf 14161240211) (lf 3178821) (lf 14161240211) (lf 14161240211)) (lf 1080969475564863656) (lf 7315529805) (lf 61029808365607)) (node (node (lf 2214830101) (lf 3539315) (lf 2214830101) (lf 2214830101)) (lf 105015911276699) (lf 14430150867) (lf 13429734148749316948012)) (node (node (lf 15235080355) (lf 128655746220096) (lf 15235080355) (lf 15235080355)) (lf 140200551866543) (lf 12765570287955625000986) (lf 1085498367919587536)) (node (lf 129205167055019) (lf 56630687883331) (lf 69825498701855) (lf 3227913))) (node (node (node (lf 1237015) (lf 3391829) (lf 1237015) (lf 1237015)) (lf 1482805) (lf 5436465227) (lf 1071984270166769830)) (node (node (lf 8117414157133615939732) (lf 3473791) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723570860061) (lf 102762974726248130400518164) (lf 69826572574827)) (node (node (lf 25841275035683) (lf 123159530176596) (lf 25841275035683) (lf 25841275035683)) (lf 106115691421873) (lf 999919527894007962) (lf 15168323762)) (node (lf 12685025453) (lf 1035945575865450695) (lf 140202699612375) (lf 3227927)))) (node (node (node (node (lf 17717067785) (lf 3244331) (lf 17717067785) (lf 17717067785)) (lf 11745452199) (lf 8560262142083443769540) (lf 12986944728738600452128)) (node (node (lf 14563942537) (lf 3490145) (lf 14563942537) (lf 14563942537)) (lf 1396149972701069334) (lf 1712209) (lf 59930564976683)) (node (node (lf 8191210140627843104918) (lf 116560312827956) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139101174472885) (lf 972895731106496662) (lf 140203907735727)) (node (node (lf 57727649128485) (lf 139652607492186) (lf 57727649128485) (lf 57727649128485)) (lf 13356277955) (lf 123709890977949) (lf 16980476092))) (node (node (node (lf 13825851550) (lf 3391803) (lf 13825851550) (lf 13825851550)) (lf 106114751783085) (lf 129206509461699) (lf 6913024067)) (node (node (lf 120409073885339) (lf 3375473) (lf 120409073885339) (lf 120409073885339)) (lf 34638710399027) (lf 1080987069898670280) (lf 1071986469458690218)) (node (node (lf 2885984291) (lf 126456320278586) (lf 2885984291) (lf 2885984291)) (lf 4362592287) (lf 15101272277) (lf 13577312605488510992464)) (node (node (lf 32438747488291) (lf 131957099724906) (lf 32438747488291) (lf 32438747488291)) (lf 117111747322053) (lf 9298167940976811278492) (lf 3162371))) (node (node (node (lf 46732801187861) (lf 3342663) (lf 46732801187861) (lf 46732801187861)) (lf 3557187619) (lf 14027432139) (lf 13208337187768711561254)) (node (node (lf 6241361941) (lf 3219847) (lf 6241361941) (lf 6241361941)) (lf 855787295844221082) (lf 14698602707) (lf 132507057873069)) (node (node (lf 1351717) (lf 116561655005256) (lf 1351717) (lf 1351717)) (lf 1144019871287689374) (lf 122610379350219) (lf 1085498367650955440)) (node (lf 1417261) (lf 118210990497987) (lf 69825364418639) (lf 3260685))) (node (node (node (lf 10671546515) (lf 3359063) (lf 10671546515) (lf 10671546515)) (lf 93091568025198314593337364) (lf 5302214727) (lf 62129454243881)) (node (node (lf 4228128799) (lf 102265856147496) (lf 4228128799) (lf 4228128799)) (lf 68723839311917) (lf 121510330671253) (lf 62129856897103)) (node (node (lf 56628003282983) (lf 131955623329876) (lf 56628003282983) (lf 56628003282983)) (lf 106115691323553) (lf 68725987057755) (lf 15638143161)) (node (lf 15906349229) (lf 48933166964805) (lf 140202699579599) (lf 3277083)))) (node (node (node (node (lf 147339658756124) (lf 3375413) (lf 147339658756124) (lf 147339658756124)) (lf 16040452263) (lf 8560262142083443753096) (lf 123710025179297)) (node (node (lf 972878684649324680) (lf 3424615) (lf 972878684649324680) (lf 972878684649324680)) (lf 4362543145) (lf 62128917192781) (lf 13355938164705535475754)) (node (node (lf 1297071879269629980) (lf 1474612) (lf 1297071879269629980) (lf 1297071879269629980)) (lf 139100905971869) (lf 53332287348821) (lf 140203773485263)) (node (node (lf 101716168335497) (lf 131956428636256) (lf 101716168335497) (lf 101716168335497)) (lf 14161600707) (lf 139103053766861) (lf 2089087))) (node (node (node (lf 1812127763) (lf 3350935) (lf 1812127763) (lf 1812127763)) (lf 106114751766697) (lf 1053955576194228418) (lf 15772475619)) (node (node (lf 120409073868947) (lf 3482023) (lf 120409073868947) (lf 120409073868947)) (lf 11584825526706189451290) (lf 6107603027) (lf 1941613)) (node (node (lf 6644129827) (lf 139650460008506) (lf 6644129827) (lf 6644129827)) (lf 69823216705567) (lf 1777877) (lf 13577312604388730732592)) (node (node (lf 10994736874783114616866) (lf 139654083887216) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 116561924391109) (lf 53332690034775) (lf 3227907))) (node (node (node (lf 14295408787) (lf 3457353) (lf 14295408787) (lf 14295408787)) (lf 3959840803) (lf 14027432133) (lf 128108608643271)) (node (node (lf 12684861595) (lf 3441021) (lf 12684861595) (lf 12684861595)) (lf 1548349) (lf 14698569875) (lf 139104396091565)) (node (node (lf 99517145063587) (lf 1638472) (lf 99517145063587) (lf 99517145063587)) (lf 35738222010401) (lf 121510733373595) (lf 958515)) (node (lf 7315267629) (lf 127008023060679) (lf 140202833862875) (lf 3211535))) (node (node (node (lf 117658348609682) (lf 3490135) (lf 117658348609682) (lf 117658348609682)) (lf 103916265447589) (lf 7449862223) (lf 15638257865)) (node (node (lf 6375596059) (lf 117659019165736) (lf 6375596059) (lf 6375596059)) (lf 95509714816837451367415836) (lf 990909030104334484) (lf 69826438324271)) (node (node (lf 10847144907794660253730) (lf 123159664394326) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 869299194305118384) (lf 68725718605853) (lf 15571026104)) (node (lf 3288719399) (lf 128106595147973) (lf 9371954918371161194654) (lf 3277089)))) (node (node (node (node (lf 13691617436) (lf 3506485) (lf 13691617436) (lf 13691617436)) (lf 35737416622121) (lf 12175256455500821782594) (lf 1013431976714764496)) (node (node (lf 50031738724379) (lf 3359083) (lf 50031738724379) (lf 50031738724379)) (lf 12953526453) (lf 123709085573321) (lf 131407546245291)) (node (node (lf 15100813471) (lf 138550545711156) (lf 15100813471) (lf 15100813471)) (lf 9298023808194401632412) (lf 123709622509781) (lf 9372026984762366017742)) (node (node (lf 6789194545579406164104) (lf 1917034) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 8338874188302428700867) (lf 123709890928797) (lf 1720444884026638398))) (node (node (node (lf 14161191059) (lf 3473729) (lf 14161191059) (lf 14161191059)) (lf 864788446912544936) (lf 5167996997) (lf 15772442787)) (node (node (lf 2214830107) (lf 3391859) (lf 2214830107) (lf 2214830107)) (lf 103916399648939) (lf 5839151171) (lf 68726792478797)) (node (node (lf 12013838499) (lf 119859653066816) (lf 12013838499) (lf 12013838499)) (lf 106115691405471) (lf 1777865) (lf 132507192074449)) (node (lf 129204227498147) (lf 47834058006599) (lf 53332690001999) (lf 3514795))) (node (node (node (lf 14295474325) (lf 3244363) (lf 14295474325) (lf 14295474325)) (lf 12148170899) (lf 15906480325) (lf 131407143297191)) (node (node (lf 14832378013) (lf 3359103) (lf 14832378013) (lf 14832378013)) (lf 33539064504365) (lf 51132995624981) (lf 1135037413930401964)) (node (node (lf 94569275629730) (lf 138551887888456) (lf 94569275629730) (lf 94569275629730)) (lf 11806208975238779568160) (lf 999920078253867210) (lf 1666395640378834994)) (node (lf 11611234469) (lf 127008023109831) (lf 123710025162911) (lf 3178773))) (node (node (node (lf 14563860617) (lf 3440987) (lf 14563860617) (lf 14563860617)) (lf 846777897163571348) (lf 16040730831) (lf 15638012073)) (node (node (lf 12819112095) (lf 126455112319016) (lf 12819112095) (lf 12819112095)) (lf 139101174472891) (lf 12617996333166656897094) (lf 132507192090855)) (node (node (lf 95668787273890) (lf 131955757547606) (lf 95668787273890) (lf 95668787273890)) (lf 869298094524989600) (lf 68725987057741) (lf 1711436585663037532)) (node (lf 4228243495) (lf 114912455614601) (lf 53332690051161) (lf 3309861))))))
set_option maxRecDepth 524288 in
private def p1833036 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2dee02082ce96f31c1c3d34b7789fe192c5baca1110e92dce132876696e32da441f4b258a362c925b7cb1b0f312db6176876b0f052dae39a8b69916e22d25b3c3c309320fca436c4c70a15207e436881f04dd2d96195879a96c71bb41e18b6195561e6226cc0050012136250ac28b142a0a223ecc7d9004d2d7e547860c911f22444474b5d8d721dfa57dc007016e2bea5adca270d2d2d663b2843313ba0b2c2b34b5785ae1e0a5aac2e30f052d4e3568763059d2d46437888693b3000c4ec87f0969f28f44684b4d8e5e237e46f8b4b91c222ba5a4c7270d592d1e12d82ce968b2ae43c14b4395721e625a0c60d0f062cfe4698888967b1b94316864a96770c941444b39849609b259bc3250f512cd637187a89667016c1414b3196221d9a597c6a705a92cb62958abe965714a43bb4b2982e21932593c51d164b12643044b2382e21eee3af864d0f7622fa590c331155e2c7e1448b1d91ca209646588249637239444bc8cb112d2c6631b86ac962f21dc4488828962b022c040804896270a2445f88d510452c4600280070c812c3e43888d5117d27f64fe8b00961b0a9404d4b0b84561cc2584c4b509c12c1e3738798960b135c05c4b0385461dca580c4b509c92bfe2c6879095fb10dc2af4afb886e159a421c6410ecd1f063e0884295f310dc2b24af78dea192a57ac5c10f312bce25a857b09ca2a6c3c34af189321cba577c4990e6d2bb61e1864e95d71bd43264ae9864e0a2a573c6750ee51ece46787b28f971f2c01349d58786126439788af11c22752572c24b05152b8e089832f06c1277e16c835e8f931f2400b47b18f62277a53dc3c309fd22b62678a7a8dfb009c37e87dd110a22b2570c1ad036a151c2a2809f0146107420d89da8f3f0cac3cf485b919a216a18ec39108a20ed218dc31d00320c6a56fc4c90ac129ce56e8a550daa29ca56ec7910f1e169c54147c38f0623443e188df139d29561898a5495b71c2c0be8662958f0f7c5634ad988c2007c2d186de95af11741da4ad59342255c33988fc95a71c2c3a74ad1959a1b5c36a89f5003e2b3e1898790959b1e343c7831113eb16644fa453b8a76189a565c3d50cc129b62928a6c94531c2c5144ac98ea208343a34857916e215a563c7090cc12b161dc8668958705941444ac186662a6255fc2a50ee92af6152877295771dfc55cca4d11a12ade38087a6956b1adc3994ab391ae1dfa558c5c1155f0cc43ce4aad8b822a64555ca4709fd21ce465887293fb27f427f486f91c221ba24ec49d08c52aa618b8315155111b61e1864a88d711ac2364aa98daa007a553c25b05f209f2552c2e30569214644988e110a12a8e3b186ae954302dc2b34a85899e2a12433c86711aa222237cc6f90f312a7e05b82d4953b0c3c3c848098f822022541c6d515051ef63de881a95371ef44344a998b821e7254bc4890e9d2a562f78a938e361e9a548c799151f29344434a598f5229643d54a8d842a00ba545c6750ee12a2640c883a88db11b43cc4a87853e1dd240cc8d510312a162e9850c95071b5c00f4a818cf61dc2410c82111c220e23f4c8cd0fd1139e33f8a4e88ef1e7423b879a89c7138c3aa84e68faf009c05387d70fd7233c3f54a7f8866159253ec2dd0f0529ee2f284310acd29e633c8a77854e1dca53ac7070f5129ce2d2878c91a723544694a718a4e1dc2537c5230eed0ff629385dd0c4e143428884d108f61dc41fe83e294db131c2874a6b8a521dc2534c9d7102d299e1a089d08f771eec44a4a658b6a1432531c4c70a3e17742864a618bd2144a52fc6e30cc5296e2648a5a94bb10cc2b34a5b8b12158252cc5f114af1c3c0174a558622007a3dfc7bf10d9207e448881e94a7214c528c8d510cd293e1518776949b238446f42738bce144a135c26b0eae09ca525c2b3105b1f0c41648598f7e2162524c4ff0f46291e43988cb11c9291614f87729487177c3134521898e14842874a418fde20464558810947f0934171826c947b23844494a3b88ba007a51cc0e50b5e114c23086b2946f14f43ba430b8616007a51ac4b70ebd28862298a209467131c291850c883f0e1421f841f074e216c4668846946312245124a2f8e3a12240174a2d83921ad2515c1790cf21992514c709005d289e468889f91c2227a512c219005d27363b589cc944711540f1801e900f11542b241918322224c4708806944311543c64a1f8eca0b042b04a1d816a00ba50dc1b905a128661a48347005d285e38687a6942b01ac0348a0e9427209c508c8b71131283e0b98175138b27140014a0d80961392505c0b70ac128260b88288940f0f0c29f895493fb27f44374a0587862552501c5ed140317ac01749ff8c6e1d9a4fec7c310c927ee2b289f989ae27de26a800a93eb165c00f49f38612274a4f8c309060e007a4f7c26113db098c00549eb8d5e1ad40f78455003d27a605789d293cf10ac00f49e58e32278e38b802e8f971f5c3dac0170f6a1f2a4f0c6e50c99277e3d7800293bb18f421986b293b7000c00b87af119a1f224ecc8cd0f5d275e470882093ab224c32549d38da61b4400f49d184b60be416749cf86661e6a4e6c2ed0f01272e1eb850a93930f344e3c42d073d271601387b3119e1f5a4e1c7d7004d1ef63de88d693830e4c1c886ac89a71344269800a937f05e433249bd80c213d24ddc0d5003d) (ReplayFast.packedGroup 6 0x125c24987ca98b7084c10b814c98b305f43344c57839230743574c55983a1ab2629c02d09061ad445281ca98a3121c241839e989f121c1f44aeb8c5a2baa624cc471891313637286949897041c05c4c49955e248a61bcc371341311e199879c988b122c3938c43805217ea2fbc63f04ba1d9a2f9c5f7005617ca620c4cb0c7a1d9a61fc10b00ed30f631c8660987709743b3814104f930e613f828504ba057a61bc6b9133d30d64c88af38ade261a470c8d50b5e13c246ac4f501c613c2467c25f099a1d9a462c591118923361c883ad118d230e002825f1185232e5aa89169193006c05c48c78d5a2294370415d827a0572462c54f0b2a229400f48c380b62306140827f03d6057a45fc533117b19dc3bb48b7864e0a5c1ae48ab88660e7a452c6ad03c61ad20aec1df02b922461288327052e05c4144882190420d72442c29702e200440c948378a2e2bca00bc837002d000e41b8002804f221401347e5910a1f923e7c8ab0f9d1ee645587b890c322ac43047b791921eda3fec8c90ff91f9e46487e68fc323243f047c791921f1a440c8cf11492176467885c901b233c406480b919a202a400c8cd10011f7646587dc90fb235445f487b91aa21f2417c8d5105d1f6e47087da908b238443d4205908a0812419c845106521de4488880902b224443b4139916e04e23afc8c70ebd1fe6462875e8fbb23043af47db917a1d7a3e9c8c30ebd081640a820482731fe409c40278fba009a3e7c7db004d005e3e980168f9b1f3400b47b98f9e005a001c7b900051ede3db8002945b18fc5164af38ed22bca598c04516612bee26b8afa8b031dac2c04bf785562fda5aac76b16a92b6e31d8ada947f1dac51f4a2b8c7628aa553c29f154d2e8e2288ba28f5f18bc318800302aa1ebc46687fa986703942d98c31803a0c8a617c48b08fa1d3a616c74908fe1d42615c4310c6e1c4c3564c2988621232451c8b71145309e009809a984b1a8c2b2481b9196206a450c8d51141308e0698378984303641674c1f820e0b3a60ec6cd0d9e007a60dc1c105991f563ea80269833078c0e64c178bba1eaa2c0c58105e61e0a100c20304020a2260ac33b0b8e1e723e8c017110a1f42609c5c9097a13fa058c0b10015304635c8780981f15bc4b24c0d8e92116c3a748b5916a22dc4464c0b91a621c2604c0df003d301e55c8b5c980b019c14647b38f66000a551caa30599212646488489807071c1664c0185fe1e3a5ffc53f0ef52ff601d80d500c92fee0a2814305992fe646f873097ef004c29f809897eb15bc3bf4bf383be0b325f8c1730c6219325f7c6f50f312fb60e482cc97d7122c0174be985ae0dda5bdc26316f52f9e1e7850a97cb133c3b34b4b8e5e224e5a5889297c710bc1cf4be1821600ba5efc4bd12c92f76398878117b7234c4584bd985aa0b3406b89ea8db7009c3ea87c48db31b6400e86da9663011c598484d919a21325ebc25106660ad25eac01b00321b725e9c4c90b261e4456f8bd18abe07bc06b8a21003d0d3e084810d14650d361a7802906992f3e46b888b0b021e0c064860c979b0cec2e8879c969b2d344e74bcb8eb62e065c0879a9793169c2d2801e978f16842d1801e978b06740cd84169787006c00e831897771264372866d0d721cba5d9c51716112ebe22d84a8973b0a5c52cc251064e0a2244cc67d16050ff651a8a59146a2c4c5e2870f04161e9c2ee8bb30cfa2f14105870f0f4e177451a8b13176616d41a181f314320c945dd83fd1786226245fc8bf0ebd22663358baf130e250c4ce892d11fa1d345418251052e05c43658b9d017a0a244cf879115ba208c413862d0ad225a446a88b7096e20bc43e88990a8e2b842a2864d01420acc239841b05b61f2a5e2ca3517862c4c01785f102122f1426883e30a5614425e2c5f1021214ac2864bbb946a179c26787ab0f4e2adc387802f020a04242b085670a26165c5dd43fd946a296451a8a190a560ff25e1ca350e0e2de454586750f5217c45e0c507151a199a5dfc70f176f0d1c3d44a358bde285a1fec3fd0f1e1b2c54587710cfa1ce43d387a90bce17bc2f88add005e0c941a18a34962714a454043fd96261c3c3868701176e0ff42f384cf0b2e1eac01781050212159c2898bbb872a10da1fecbb701ca2c4c386870f0e0e2eec00e802f0be21eac07f810907fa28cc2d54bbb976e0394589870f0e1a099c18c8bbb177b17c40174bbb8e1a1c3c5dcc7ab068a00ba5dbcb130f1a1ce45dac52b0ee12c4e3d387a90bba17bc2f88bad16261dc4294834b04162ece3a4874f0daa12a2589c7a90f4e17bc2f88bad0bba179c33a867b0cfa2ebc192834b04161d343c586cb17422ec451acb99049626744cf89691286261c47e81710c5a28d41498b129763131c29184f2975f1d0425484590f192eb61a1802e975700bc50c85f10f552ea60848512974f001c0048b72873715842b1839b086d2e9606b85648fab23343ea4ba3872210da5d0c0e115052c3e3af8b0f09fd2e7e29b8770973b2aa448b4b9b922e2e663b68968972f09341364b9596ea13fa5c9c22b0e6d2e4616b8786971f1dfc5c6ca9b09c121a6465886897171c443d34b819702239a5c4c6ab0acd2e161258b6d05262e125c3c1410c8121564658854970b235c5c1c825051520ae422882a970328443254b7f8d560b525bec0450171)) (q (ReplayFast.packedGroup 6 0x32561548c94831b0cdc3cc88e5049a238c417882519c62b340c6879105ae0ad4079828a831b09343cc88e511d2223c4738b69112e20942b48599087a063435b897915a2274c4d0899f164e1cc44ab81890a522bac426899c99c723ac3e08cd31285337e16f8153172d32f61998cbc99bb2394471882f11d61f0466e8942831f1cbc0c78732997b150447e879911ca238c41788eb0f82337440d82e1049a337c16b826f056a013405387ef0fd21fc408b88e9111e1ee42bc860d0a2a32f266fc54111fa1e6447288e3105e23ac3e08cdd10360b843c8878f0b32250c66f866b15062b541548bfe99c314fc426418d831a319a66fc8e716d2088635b8a8313421cc4397822118b9337640d82e1049a0cac16c835d172e09bc15a82b3043e08940a8804d014e1fb43f78811036e1edc66dc4b90c661f72435cb6910d53366267852b0a1a142c03980710172159c2408395086e002c4e98cd78c7e06fc3574cd5896a1402669c2d919a3044c1af42e1849a0b84667c04f04dd33363fe815498d323ac3e088e3105e239440d824d06560b6415a82b304de0d7401980a703ea31a2665c26f01820ad23f5c69708821a6215bc7eb101a06dc15b8033014d331e05f89a3198e25a23ebc1fd0fad2f463c8878d17a21582664c9d30f1d331e1568ba4998b120c5d14bd3997e0ad25d2c5930f221e340f784c917a62e94070801f1442159401d8c4a974b07bc264859309e613dc299845f0762007c1c88ba4817f02fc48b4cc38dfe198205fc0bf132132fe41988ea992b14ac3ba456d93261bb44cb40bf934a325405f88fd0ada32d465f4cc18dda273a65fc79d06561f922b6ccb50ada261a643c579092915b6643856d0fcb14ac65e456d91d61f04471887b105e239440d824d06560b6414c82b5172e09bc159835d013e028c0a88153043e06dc409880f0fca1f44029856d096e15143ee838d0f6d321e64388e5197a1454471824d195e23a4447887b12d212dc2b587dd0a8e183431a809f014602844ec8116997b1dd41548942990f23ac3e088e5104a206c1268c86992b32544c84cbb8b6a019c5194c95992a245a65bc4c50f6d32564d280bf192a32dc47e45a78f1e1e442d389d29973005c4544cb79346261c4cf85bb0a46311c3ba813911ca23ac1488943103620943e0832b05b20d745cb818918cd325647e89a5017e325465ac5bb130d32ce24c86e70e5d325664a866b1963148c3b84c958a46311c3b888e716d232c44ab8677192a2672658cc95133a2a2c4d084990dce1cd411583ef90be250a1f6c3ef07da1822657c633195b130c43e4cab82de05ac4e24ca98ada125624a8608994f08ac1ae4ca582e22baa651c42110b61f2221ec517096a2394474886910e610f43ee4ca1911e182243fc83110fe2b841594a918dda2a445934c9f81ca16aa64ec4ff16a22c9264dcc9b12ce14644aa4c9b8a2e146c4a74c99948e1e6264bc7c111d532566238333052a05c458e8c6699270f0c5bb4c9184560a641ae477b85521dea647c333051532364718798991712241f04c8988f612a205fc98f0be60ab405f88fd122e26941268c4711ca23ac40d88250f82217c4a18c8786560a6416c8b9706ba06241444c8584421cd2641c6751339320619b83350f95224605189da90bf14dc63e484d8cee1dc209cc3870b4e16944e98a550f1d02fe05f8325109a04e4496484f8a7e1dd209cc13908d326444bc85b7130d10f644784ff0796182209cc13912d20fc64c8838b8a2e25e20d8c22b112104e64b488fd1322245c4bc89870f4e15ac12684b50272294443d887d09ca13842a2838d009a10fc0d884ff10de221c30484670716217c4ce438b96f21c444d0899f164e18d4001c3a70006212a0d8c56b09c210fc272804d071a0e2c1e5846f111a2da442f838d0dc626745bc87111342267c31a868b109e0fc43974139896a09342b58871111213fc28086090c1a11a4076838b0fb61fe43e9886510ee13942708545009a0e0c1f68443074e211c42d87d50f6210840b68151036204e21c5c56b0c1211a41c583cb10ca21142a38545014610f4640885f8c6218b442f4c81871626745bc87111342267c5938635109d0f2e1c5846909ca138402683ed08860f2a426c84d125931fe126887c909b25a44c7884d12f131f61548774909b261c25a8991122e26942b58517049a1e7447288e311d221a443987dd10f6223c2708b0109fe0e2c2a28609087e0fb4026884c817f1eac05f4c7b908a227c5708696817f02fc4964c7998d2029263bc7b70fd902fe48b80bf12d10e1e3c687910626274a05fc24d131e26444d28979130e15ac25e851718ee294443d887d09c22c042a38545070e0134050843f017e13fc63c884d88de0f2e1d38847109a1ec431883ca817f205443788e9110e1e7419a832b017d31e627f83ed0c12221c5268c468fcf1f9c3ec4c7791c6311a63acc4718e721f44714c7194420e7c22f845d0f1931be08b87f78f721fda427c46f0796000c427485f88421edc42f4c6d92ce25942db896298d71fc408b40bf896e15ac304860d08d61f3c3fb8117017e031c2a384e510d221fa634c7eb1385263e4c78c69130a17244bb4c698b7617044ba498f9336260c2db898e98cf094414441bb83761ac2632c5ef1779318e23e84870829318619382dd06b9317e0e48bd898bb) (ReplayFast.packedGroup 6 0xadc4da894b06560b6414c81fc856f14f44d085b5055a353c2e882b7103220ec4a1832b194d17461488774856f0adc12689870b9617342e8896912860cac16c8ca704de20f441c804d104a2934036879a8ba309344a182d904de25e40258d3e856f09342e885cf0b9224fc19582d90532329c41e883b1072206c4178a4d172e09bc66f82b5066a1e6c0a880c1056d353e2c686230f1a1e4406e8d4d83de0c620b6c16d1345352e264858909e505b64d0829519ca09342e885cf0666353447288250516319c27e806902da05a43ee8d4b0c6627126a6c9cf0dce352e188899e9a9335244d089431a770a6469d4d49817e351e29e8c7c9a8b1e6458386ed134d0e1e297877486230e1c2d183109a87177c2ed802e83fb07f46534335866a1bcc3cd4d41874a0fca69fc59d098e13ca188c38719920c445e347c58dce1e6a008c7c5002134f6316887c9a770cac6538c970f3934e621584aa83fb20f441d8839103620bc5268cdf172e0ad40fe82b2994f0b646534d378a360f0c69ac64b0eb213fa699c6750eed212642487cc8e6f089c39b4d3185ca34be36287809a5b05c4633416b8c6205ac3264d2b872234a622883b08c1f223c30747c78f8e1f32693c49708961cba692c3bb1a3d3406264859309e504de09b8d009a47206c13741fd88ee1e6c0a880f703fa20364e186e710191ef63de8b549a431ef41374d1f897e13fa68ecb55167e182268dc56f16a934663e888129a2f2c944ab4d1593421bb44ce4d13896a13fa15bc6e7056e270a45ec53f1179272e29489ca9a230cac648c2d91921343e195879c899b13340054d0d98961592685c38f07ee0ec2635cc6b0abd33362b88ccc8fef183430480ed022e125c3fb4d098a36126459280cb0c21341e31f8766999b027c2a34ccb8866002a562c1651589323e083804898d7041c2b24c0f81aa13da525c82f1075220e22687b4901b20340db446b85ca1e040e982b2817f02fc48b444784a2323a19bc79d066a0cdc3c1877f0c1211ac17284470f95207622784a8817f02fc4d244dd8af6303a05fc99109ba02fc19986f7130d1f5e3ea80c718d51bde2b785bb16aa2ae43ce4601822e1f543f845c781e600dc05344dd934a13744c84587849a0b8c5aa8781089a292c2bf80c5019e0ad4137881b106115fe2c387b91105137626e8541017e0ccc37b88f50992341c12682e31996171c3ce88e511c6206c469882f172e2d5415981d1025e15fc2ffcccd0f99171e665824d05c6171c2e285ff11ae234440d882d149a09bc15a82b30f3600cc3eb45ff8b8223dc2da824d05c62d542b485ff0c02148c5d88cb109e221b4025866b07420ee41fb826f11e6207442b83f28def25a437b8d0785221f8629b87748def150412682e319961bdc46b88d1103620b4526826f056a1e7401985c7014e1f843f646f7999609341718b550f0215fc52586f70f3a2394471881b105e09bc15a80330f9a1f863f080528def1bdc665c24d05c6160446b88d1103620b466546f78b8a171c12682e316aa1e042bf8a4b0f6a1f444e188a70dee1e6c47288e3103620bc67482b48def1bdc37986c6949709345254d0591b6223c30644958afe1252260c03109821402681c4910c21340634681b699ff1f4445386c699fb2e5c66f8cfb82a2276a67cc4c1006e1402674c24d19be09bc3dc80330fde029a26ec9a5017e0ccc26e89909023093417187cf08ee2394471881b11a620bc1708cdf16aa0ad42c18cf90fd21f223e7c24d05c61f3c3ea87ef10222d543c085830b0a1f24525ccdf03a6292c40b4811849a235c468881b105a33e415a44dd8a820934171857b16aa235c468881b105a293415a82b30f361e7454c81fd0b6a171c2e28ce90a2a147426e88f711e61f3c26787ef0a1633e41eb829111fe1de4376867b1205137646b854105c60a540fe881b049a2e5c66f826f19f2054426e87ef0fba204434981b699d315ec5aa88d1149a1e742e285c70f360b8c126882d056607f415a88d7103621a42a08cf70f9e270c3f780a7009e09c4272812f19d133e612682e104de01340534cf7897601342724cf594221f4a679c5cf15561be2235c5c508d502fe05f891699e32474376891899df246c373891c99db170466a40bf932202fc4d14ce9897212ec3d94cc7822208741bf4a658286072a0c6c82311c60a2c3ce806714c902fe663818d017d339e56789d3159906360c689a498d312d44c1481f864e25323f3c81f160108062f2802e80db0a2c10087e700d911ae2358608831b063414a88fc831b063463488fc99b314a442642219506274c1104c6999d231a467185b50b8233644bc84cf17a216645418ce699b30ab43c7878d1786166466c831899d71bb44a24cd98b8216d43c685990dc60ab466c4a41814e29040db4cd999b225e2671ccbd0f3931a66748c69066e338a674cacd159e2b44673c9d319bb2684373899e98d3150466e4221928e1b9c4a4418d91fa06342e385c118d2273c47288e710362da41708cdf172e0b5c16c87910f1e1664110894298d3273c47e8153031a17042e285c711ca239c40d8b6905c231a45668221159f1664567422195a208844bc8ad50cd629aa65ec32b128531a6472881b05c215046348942831b23f4126879911ca23ac40d87c119be32f419b8cd3031a2e5c16b87910ad2250c21e8ce592f2))) (q (q (ReplayFast.packedGroup 6 0x34fe31f8e108a3f1c446f141d38a3e34fa09bc1d3026d29961078a649c9712047254acb959600ba676c971137233b44c04e7585fe1e42739c2d7009609fa738c57b176539be3b582ed16730a4c59c435986b218426d5c76b1b5539b63b780929cd717045834b3b90562cec3d44cb38ce632ca37cc2dd1afd17162e286f89cd301841508280937f0f844df4e678ed60b8c3c04e65866237e2731c14502fd36566ca889c9cc304f40af4835860a1e4a17bc83505ed397e29a84f29cbb07243574273899e09ca72dc7011cb30d043d44e5789f213cc26583b09cab2d143cd4e538af61dfa728c5c1096a15ec27f8c0b0efd393e0b1814c99db145c6764e4d8b762aba725c39507c53926365878c9c8f21cc4728ab09c8b1dac176824b04dd390e2c287829c831da42c18e3f874a138268fc2231a3d38f61a8814305a938ee26a87669417135c5054e3985ba1e0271bc4330abd38d61cc83e29c670e641f44e318d6e1cb43c982d706b938be05b82d2971f1ae43b48b8e9c5b28444738af49c5712d46494e2987260ed2713c0b70ac938963b48bbb0af622c44698b5c9c470e4c1d84e21872637c270fc25119e9387625e8c731ba5386e5fd817e9c33026c04c803900ed385e03084f29c2b0c1412d82cc9a5327046944e13926e32944984a4b864e094445b8a4b056538460e486b29c1f0c04181801e9c1b19e45274d35947a21bc69a4e0b90ee23a2704c4c70a4613c265bc46101ca007a261c4c3196d31e670385a3178e2a0c183878e81eb152c2a280f5018a31e2703c7910f1a0c24541431793a60c5c3c844958ea61aec20d869481931254304860d092203243e54e05952a37fc701c02f0be238061a287aa9bff1c741a187a89bfb09740fcc25f001503be3cd847701de07e44e14d6b899235ac56f4dfb8a2e1db40278df710ce2c02430c42110c21fba6fcc24b05260a226fbc1150afa18326fac8ed1232247448581b1121134b64bd8d2d1251347e11487ca87070e0c68f4df381ca03641684df188be0ec26f7c5c90f3137b622884349bd7035c05c4de9853e0dfa6f3c0db06f5379606c80ba9bc718dc3344de184fe0a0c151815e9bbf12645a6478985da1e2223ac50308ea14026eec67b1bb714e43b84a3f8a7221323dec7bd147d362e31b87151b15376638887a88e771cec3124dd78bd214322e7c5cf0df1375625e85c90a01374e2e4879c9ba312f42db8500961315ec5844dcf8abe373624586ac9b971c5c078c5eb0f5903be07780f10f39090e10582429b931dac11582ed17b907fe469883a83ef07fc0fb4dc7826604b413641f783ee0d726e2c03113b5370e3b485730f05370625b857309c936fe1158dbd89321cd26ddc2e902a609b26dcc2e904da07560ea835c9b6f07444ed47c78af62d52007c7c7001d36d641d8db391a62db26d8c21906a136be0e3834705a936b62b486229b570bb4198824b05262394475881b104a1f0413682891b5306246d3c2ed06b936961258293065e01ac1454cfb82a633ea667c76d05d6333a4efc293064e277a07ec0fd00ed368e33c87769a0716fc6814da18cf61de26cfc76b1a421e026cec17f0cd103e619d828b01f21e72697c2f11a5d366e26484f6906b1ee441a4d998b061dfa534c28b14d209ba6cbc28106ca0a0a6cac82b0519364e035850085eb1ee441a82f496471b943168b2299a7083412043298652334a222c443088a2c226c8c0d1019a2c02029c5cf00a5363e2eb87aa9b1b16dc5924d8b838e1aba6c4c3310511361e086810705a136162f08a169b0714ac6c0c2ab0ee935fe11588b69afb0f0c59e4d7b8136025c07e81289af312d453d8b51164d35de33186691aeb19dc1f04d7386821eaa6b8c67f0eed35be3ed88d09adb1d9409480fb1aca15826b5c4830ac935a6106837c9acf04141a54d65820204a26b1c1710c5e0a3403487b69ac30a946afc06104fd357600d80190dbd356e5ba864e9ab321441fa44178cf6105a6abc3c7079227126aac315062e007a51dc78f0f1a0c5418b8a3a9aa30c1c1848d509aa720ac3af4d519792007c22f878c9a9f2e942c987910f1a0c1c1848cfd88be007a66fc4a70c51330e371874897a70b3c0f082d497070b740d84b61968e0b4c1088c1893c318dc66148118c7218ec005480d851607fc14647cf8c5a27822c3c6ff0cc515fe2e489788aef12dc2a3433584761d32011c02311f905b609781d1036d014e37883bf16c1008e0b680bf00a626841998295004503de062857e804715dc171824d00460cd42bb8587102e03da2c3cb550ae61f3a07bc57716aa16142c182e30ae609345e980f701f20ad45c188308047008c01285cb102115de171824d0bfa33f42bb833591ae234440d882d149a28fc66f82b3056a0cd43cd815101ee20322bbc5770b0d33f62e584771572161a674c04d19f9014e29e82e3049a2684199879d11ca238c469882f16aa1e0469882b3056a1b0c35c85d110360934171826f147e054406287b90fa21f8c40981b7004233a42b980529067079c12045778b9a172c171824d16aa34c42a185750aee0ad43da8833138623ac19a4bd385c609344088ce917a60cd23e7c2e3049a20b452682b5066a11dc07b87ce9a9323444228544994f20cc46e40538146027c029416d82da23f215bc7bf0ff107f625a88f482db093405f8d4902da) (ReplayFast.packedGroup 6 0x357a7aec99f0dea26727acce71001219ec1d94f4f8bd61c347a74e7184c239c42648f6b1ad60af405782c91eb23db42da85e5090634fc6a28409081619fc1d78f5d003d3c2e1518f0a9ed3257c7b489b49a8b26844d28d4511ca225c4cf8f7992f226746be89569eef0a8c13e4f6d84c239c42648d6b057a02bc16480090abe108c24083b1003e3c34204840b0cfe3d767ae8f6c9eeb26e44c085c113313dce4d28f5f9ebe25e27b8c9930b8225ea7b7c9b712fe17044cb4f6d805a00ac0f8824506d60dbc70c4f6b8c761d9a7b4c9b9130226c44cc89ab1d8e35f27b3c9a907862572738cf5900120e8433583b5063a0ecc22b8d3f07ee19dc33f8f610bca1754738878d134539c62da83251ce13d964cf862d13393d760a087669ce33d5c7ae8e710f3a239444b899f133a329447e4f6384c21d9a738c983133639c44b94f619a7e16b42464f5f8b8226427aec865149a3d6e3ce89a49eb317ac7ac84c90abe12143d34f59801217ac130802d076a0c741d9801d0abe158c33b867f0ec20b240c1814d1e1e058a7abc76912d13d562bd89909ea730dc5cc88d31ea327343bf893b0af625027a7c55f09920ed41d9845707ee12327a6c309003d3d2e00f842b18a93d2612d86af0d9a3074400ce0f10013d1e081804100ed3d162ca8bb09e8726ac2b989888643006c00e83209e83098c16a4e3789aa38da79fc45708ba18a259ec62d16793cf618a86d70f1d3cee2648d6b1746159229dc4a70a753ce638887ac801f04540074e318ad238c2448c09f11213cde10a817e9e6b1ae46e44f3385c6399c798cca705693cbe38787a89e5b0f740054f2b87ba19a2794c20b0e993c9e245810d14493c9638a8713005d3c8e3a7874703d208fa790c4331d9d3c7e1158bdc9e3b18e40054f1b83ca090278cc47b07c114c6298859b09e5074638d871d005d04b61e9851081df04b40fd81d101dd3c5e25a8b0e9a83350478ac2a906ed350623081e9003e03646f982cf040e098412086cb03993026153837706f208dc6044cfd888a35022a4c5730a910c2e186830a93cf2ec470480e119f91fee3fd85609107132456f87fb8abe02bc4f340ef82ee1fec0aa40cf8662191c31780ce81970bb441e88d711ca369c1af89cd16da075c07780cb110536b6176883d11ae0d7c5b681111b593c4e41287dd0c5e2852023c3070eca1e3c0f18de5008e0b4a788c4d700153c3e55e8abf0a7e1a02544c35d151209b2786c52310d9306e1838c1a9b8f16743c84dc58a662a02067c2ed0ed60a4c125879b11ca238c475881b104a234c3e0828905162db44e68db904de371c067844d1b892dbe37a8b6f15d53c2e0ab827c95531e44554878c9917198c6458664838b07140174f098e3a1ea2783c2fd05f6007a782c761145a1abc4f981ef08aa1b820ecc307179107560ec81d49e0706f41664f018ed6245a77fc7030e0a00ba72fc0571cbd0bd60ed82f49bcb0b4c16681051bc93bf616682cf03823bee057801e9df316542c8801e9def12f42db8a7a8a4b131c29284f49deb018406e80df1abe1d942794ef39aaa1e3c0f682829de316d43d54eef8ec2117c23084f693af26dc1988948851b28f44eb8ec50eb60a325c0c7530dda19b45c04eed8ed6008a775c6230c4e11642554ee981ca0c7a773c1ef03da0a12772c1ff1c713b8e02e829d18713b8633b853f081d3b7e4e986ae9dbb0c2418382bd003e27d421585629ca71da47294edb97b61cba76cc485099e159c139855f1daf036473b4c1f821a307a248c3c109220fd261ec7630cca30f42cfc21702fd166e2cd859f003d3b5628d8a7a9da716442b24ed186621e82767c6b30d5a084c0e54ecd8d5a1ac431f8ecb8422072a764c5970b3235546644317862e1e322e7c8e51116170457a857b0ed230542e786fb0c122f3c3c1877f138611140ed87b49d8f284447386ed15e93b160b886710c9d323e3b187610216323a761c481072a10d2760c6790cc53afe130800a9d7b1c743d64e77820639da75dc6b912353ae62b9877e900302bc16947fb90021fea75bc2ef04520d7275ac1090091309e1558c269d6711e440e4eb1866609441474eaf96861dfa756c77f15722aba755c619024a30743a64ea9896a12dc48885e712253a9e5b28ab91c713a96293850a9d4721f447187a29d4338e474fcab91a1d1bf652688450f3a1e642a2820308e61bf274ecd750cc53a6e21983e09d3309444844e9788a610da74ac5170b6e1822574c29315d13a4e25a8d6f0efd37d6485890905ba37d2748c10906953a3e00c85b29cef010405c49858f5639dc3d344dd8e3200ba1ffc4dd12ce15cc4c243f987f20ffc2314e8d83860b32745c479089e12b2744c31d0ace157c06c845d0b652cf667a8b3c9d0f04a406d8013012d3a1607083229d0712d428b8b0f0ebe0f241e3882b14293a062f78e7f8e2e1e9a73ec7190f5139ee10c87229cf3104c20a845707692eb61a28bac9cef04245184e1180260692591c217005d1c8626e877e87971d641e5471f8cde2c8a011c797004516b638f802d0e4116a62d4801b0b590f2e3a983ca8047099c01148cd87262332681c51b1a0534be3b58d2e8f131dac3c44dbb853236ea643c51d190d314e2458c5295ef18b457b4d7d8cda35f26f1c6f50f3537063b48dc099ef1db467b42e18eda0b8262cc63b18b1)) (q (ReplayFast.packedGroup 6 0xa8c34040438762102c33b80431622402a807c935129626ac4da81b112094036738883b125a250c4d086f911f9010e3b3900b0086024a805c0770125402631586691ec93ff67c784c907ee3ff40038391200d3ff67c784c920060fdc2ca845d07623ff480486770f4e12142b38b31017139c67d68e70a013400c01750079cbe159a801c02b020a2e8c2b34ffd87ee3e3c2ca84c9005a00a45d18567017219dc5984f8f87ee117456b8e291ffa3e3a7ffc5fb005a0d4a7fec4d50012001c7fbc78f1f9335545b94f8f87ee11741db84091c522b5c7a7831d1f1e15a433d867713463eb47ab83251f831dfc4688a4d134a3d743cd4f8f9eae001c72f84d5064a159c2da810d0f4a179c2f585d7151a19a47b28fc09ce3234c3bf89a29cbf036408280b89a53383c14143f79f923ec469490031cbe3fcc1fb8e711ffa34ac7ff4e5f9f92132469483f71ce208647c78ff71cbe34aa802cdab155d400e69483f71ce238dc800ca0b00153f267e48d289fff3c9c7fb4ff98cf619dc3934ff78d5a1ac43b082c90ac93e3e10c89c100153b36082800b09ae1582694cff91ce20fdc7fb8fb109923fec7668007005e35ac2458f931f1e34a2766ce7107ee3fdc7d884c91d9a3ff61d5800a9d9b34ac2b280b9003600647118ece9a5334a476683b09ff713242af85611a563e4c7c74ff99ce20fdc7fb84c904323fd44e08d291cbe002a7fbc31d1f223fd401789f90abe314c2458e291d9b00747664ff5843206ec7664521941614842af4ff3805e120c713c4d71c4d2cce12f8b329fe326c44d58ca512093fbe7f789710eda247a7f7c76b0ed2243a7f6c52b0a15384e4978e1311dd3fae258848c9fcb3f944b94cef99de2482696cd2d11ed3fa64cb8993132a3f2c47d4fe792523bb44884fe592c214644c14fdb93661ae44db4fd9849a0b6415a4f9f8eda02fa72bc91d1232243448a891b1c4a243a6efc02d06950fde7cf83f71ce23cec05b82c709923f1a290c39100150fde3c68f9f1f6213247388e570a420d4c7ec8fdb1f620d4c01685fb17620fdc7d6866b1bbe26927bdcb691ef53f8e05f8fe19e02268a7bdc957133e23f44c88cb31341148672b8f9f1f620c94335852106a600b410c821504163f643a685b50ba6101c22b8e231ef63f7433445219cae3e7c7d88353005a08641058fd70e990fde1fb83ab0a4200e601c800a9fb714bc7ed4fdf80b6002a7eec3f71e653f6e2798f931e753f667cf84c9005a3e9e5d1855e9e670e3c1f04e579f3e13247388f3b020a3e9c2f587a50bae3f5c01781051f260c94105874d1e660eac1d685371cad3cce04e800b008a13cc598876f0cf2230448b824b134624b461b8f329faf101c22b84a89f4f3e7c79d81051f2613242af845107223e9a7eac4b516ed367633c8d9c9fa717540174fd18a3a25da7e7c9f90aca3f3605b800a9f9705c43e74f9f9f3e3f2618e8e7113f2159405b82c71f8f002c1c987669f3f39c47cf831d1f220d4c18e802f1f8b17ac4fc855e9f870f0c78b4f9f863a39c44fc85651f3e00a44648677166237ac3c94f9f80520c7473889f90aca23242af83250cd63f0c7cf4f9380763e4a7e1c029119210242da89f9064a175c2f386771eae3d945988fc10726002a7e0c7670eea0924148899d12f2264474189689f6b3d5c4d2879d11c6234c4d18c371eb13eae61b878091930ecc1db800711913ea62038457076d0c7e00d801d063d3d3e1fb838f076539c67388f4f1f6200bc7d58fa91ce23d3c7d8802f068e3cec15e879309922e8c2af85b5015e098419e820b042208641928f6b1f6a3efe3358f9d0cfa268c61b8f01134a3ef63ce8fbb91c6234c7dcc7811f6f250c17689169f6b3dac0048fb51e161a041d7801f02b207c27dac67b0e9a115c1d84fa99ce23d3c7d88fa9005d3ece28383e09f6304340828ade9f5f08ac4a14fad986e268a6efc92d1342267c4c889570dce377a7d4cfa91f5718fc7cd4fa980523d3c2648009000a3cec05c8f9300363e9e7c783b09f4b098410a8fa3838605327d0c349005d3d3e7a78e7100120c94335831d076634fc1fb8fa1021a00bc1a38f9f8cee3e7a7d0cd3f064a19ac2b180b5005e08641a38c591f3f19fc7cec9a51bc723f44ce899f1bc62c6c6524f4f801200147a78761076a0c7400d8d0d0abd3dbe3ce879b1ede1bb47b84f9b843208443574f4f9ce23e6c20383f700120ed418e8f9100363d3c00e802f041608643a68c591f3a19fc0b14f9d82ae3c3a7abcf5713453e6e00483b29e9f3d3c7c8c10d020a158a7a7c005005e2a3405c82110aca1d940a64e719ce23d3c7c88409005613240028d6b1f2613ca7ccc9a31f2f3c047cac0bf12593e4e06a80b89f1724644888915124224747638f8a9f2300ac7388f4f001200141d8801b017235aa576c983135a2bb44b04f8f881213ca552c24d15493e366be889317753e2e48c8911123635f44864f898cd205143b34f87812e026406d80649f0b18b43264f8392de12d44bf4f8192da18b44b54f7f899e142a7bec40907ee142a7a7ce71005a00ac0048005076a0c7400d80b91e9e0d4a7acc77f1eab3d544b44f4f8bd6158a738cf591ce2002433d83b108a23d3c264855f0bca19d42da8d3f0cf60c943358f7b934a357c472879c9edb23946afc89715ef267c4bc899d12ae0f0c57b429d853a) (q (ReplayFast.packedGroup 6 0x4f4359900d134542163b0902f050605046f050839b1e25a44c8857b13454206458873094a73f444928935125624bc493893314a624a27e8cc9b12a23f444b15047a08e2602807d00f129541fe4da857b132d415682a89aaa0fb007483d831f053e2a1c3d48281010a334c1be507b854a09f25bec7650aca31ac5be4e9f9d3e29f283cca7d15722d925cec171173941de3c1901312122db44914b67935626044da899916ce257a83ad01320c2242264bcc9716c941ce26785d30abd41c66878ceb0f313efe7f88b1b1f7d2bb649b89b3135a241c634825102e218b457687d2a0df1d141be506d936225f44ca8b0912d92fae3ce8beb0dea419a835c93300462472020c04100153aee75d891c903f207c49b4aed94222bb2530c4cf14c141a649a892b0af6249a833c92f06562512634cc6912e540ce2ec90670ac5407e8198b65203e24aa833c0fb0c49373e2188dce845f08bc0f84353838a0d4a6e6c4311b9933ae6758948a0cb035c5be43538d5e2c8c1a950638ac215942f58ba283af1cd40eb872e94a712641e18b0914a60fca830c2ed1245308e06b8c229a5b24a449e83271a59417e4b5896312ce3b544a7505d8eca316c4fc4de781c2379a823c9770af6258a078cba3208e03c282dc7311f5f3ebc47e5059805e3164005505780d2355a7e3c5d91f8d41562bd8992a0a702e40e2848b0ac5414635682130d65413e4e7892ca09b41343768c4712654136623892ea0971ac401681ca99af157c21884f31ff6335c824c0290e4d3f1e2b1862101f602e2421c8431e763f1c2795047890a2e8a7e9c5d91fa541164218f3b09e617b47c950438662248a820c63f038a1aba81fc63f037e1aca819c94d127a2bd44a0502f8abe3f1c2b24cd78ac226ec01d8cd700153a661258e989ff325f44ca8beb15313f1e0838f929f830f1c27f48c3866624d207ec3331259025e04d88c301fa025a7dfc935135626c437a89ce997b32f44964f699a560ec422e855e97d724c41958946970f164c56b4aa18b122b5a421c55f1ff600ac5d143f7864e250a15cc2b90dda1b9c4d342b993521bd44d740438086210c5f584d520060e4c1c783910012001c1fb845d0ad20c947fc858909de13a42c98ef907560ae47d68aa11f7e00bc1008b871ed23f047e3825b1e012e1e6ce876709162e1a7dfc219042a19a43408fbf033a1dd27dfc33d064a34a481b8fbf057a16d42b342b98086210c26a839307ee3fe477c84ef17d6400c1c78391001219f4817903306a20bec15c902b02c240ee14f827e85730fdc7fc8ef90086210c26a839317d6400c1c8838f205e40cc1a8823b0012001c15c8fc6a06719f4105876720560ae2817c347205e28043d3847f005d3fe6021884317d61354801839307220fdc22e83b70cfe19dc3358aa11ff1409e2ea848c9ff30c947ce4aa189aa2804819484390860fdc22e9039008615a41928d0b076a0ec426485890b263be420386770382409c81287630c7e2a842a785571e1a0b4c16b8e0f1fc2268c4d28b451edd2a8635882191ff2122c550800aa04f0d1c1a49027005d08061008f0c970f0b1c2b3484387ee117481c80430ad20ed41d884c909de164c77c867f0cee3eb44218fe120762e1c4d184190efe40f67b288d91146267c4d08c4d1339210e12d8d2902b2210a81dcfad064a3f847e089a2970f0d1c1a08245207640ac5c38766a057096c815503b85721d9c32081bd143207c42f582bd0acd40e633d83b0a06f084410581f0a06b1ae44a44beb87260e4426a86b31f3627041648567021a2faa500c347140140ce2b382c70ecd40c60e086b2a05f0d1c1a4802f0bd61c342465003821a400a816c9ef0ecd40ae1308160a0531d8c31f9010a04f17ac38b8c289eff179c7bf4d2984b634a2812cf9b03821abc35984310e4d0ae616282b903e1408e086802e9fcf3f9c4c150218a9e1ab42458726a03f2bd44944df59bea247a80ec54f0f4a1ab2803c4d5200d07e63b385f703f1401e0038433200d3e7e49b89731f3e248280dc58f003d406608685e5151a00bc10c8668a02f25444bb897d12f638944bf501592e212d44c04fff924e25cc011890e9ffb24745ae891a9feb038c07282829f1f26c44af8981135635f44da440b84321e9a1b6c36d0c4d0d4e0a6800a8087010c1fb840b0a9e3fd40868353021a2802205c3f71ffa102c7c74f97817e3e5c49a4f8f90be0d32205c3f700863e3c7fe84ef080e102c204845d1a1640541a283431ffd40563d3821906963a4407f8092919f233c005500f85b2403a809c2e305ba242a808c04900153ffe4f18c29005d3ff618e8ad7000e13548034fdd925a29f44a14f8f88ba3f741db404387ee3e3c2c480431ffa04347ff8ffd021a0fdc0218f8f1df2164c2778589099211742f28a8d005e0864808834d20260eac33f8f991bfa0a7c185827ea027342c71183b10cd21d9c00380090d020994153815b06160a12808cffd0bca04341fb8f8f005e08642c48fd700863be419a834c9e5308647944ffd80860fdc7c78ef90b2613bc2c4845d1ffa0eac33f8f99069a0a7c18588c3050a402e0ac800a9ffb0fdc22e8f8f1fbb132469583b1000e401a021c3f71f1e13a427785950b12132422e8ffd021a1e942f385eb1fba2a347eb802f0eea082c1a1874d0252010c003800907560e4c3b3866904ca) (ReplayFast.packedGroup 6 0x40e47f08fad134640f47d54f038f1a3c0a800c9791342269457b8ec713213c0e0e58e8d16ce0d4c662856505860b040578c6b09da010c8548f6b200217ac0178767028e3d945df8fe105ae19ac78183b30cfe42d43d44f039eca3f8416b866b1e0619fc1d7801f03ce086c85ac9a30dc63eac46b8897133a42ce59488fc9e073c0c1d8500183962d9c7468353198a159416084ed05ae42a47b585b5200242c67f090a3934a0ae43cc88e311a63eac4d1500186a6072c2768b671d1a33142b280af0cf640e41d98f03803a217c1914e8d86a62d9c0e584ed00861e4c74685211df609847814e8d998a389c63590010bd6002c1308e8d005d40066628565015e31ac2da9001215209845fd82cd037a070c0a5801f005e121c24585e50baa19a47f08fad1a8a0ebc4d190a31eb142a66628fcea003331463585b50cd619ec33a8fcf04c20b340e1802f0bca26945bfcd5f11ca3d743cc435396ce072c8008b7f1416157c2b087fb143e02d40f58431001618fc1a94b7f8086072c8548fcf0086072c8548b6716fe42ae4f68766a003072c0218bed21564002857c2cb0d6542ae02181cb17da42ac7e750ad8d660b2c3b350ab8ab627b416750a99a7e156c5f94b7f8ec6156c5bf4bed84c22fb2853c2c30d652fce1308bf2a14b08fc3a650a391a229344d290a185721e6277dc55f0ac2114477d509f8662251a84ec0b505a92fe658386e717f1426e243848b0cd13e3e130863b1f4605f40174ecf837a05325b3c1cb0992135c18e8ecf0f1a2d9a7a7cde313492d9e26490991f1e0ed400e84ed076619fc0b1867b0812006c7a7831d1f52135c3b281cb0086002c3ba909b059e02d45b3509b85520c8a7c7c4c9076619fc33d83b5003a4264276804302c6135c3b287612136002a7b0c24b0e3d2d9e3b28761059e2fec2ac8f611f452d6e35c8b5b182121465b388511f1d426e3d587a90bd6316c39150998cee0eca0cac1950435424e1988944a0ff41fc4b7504b85da30425f9c1c905a913b60e5804304b6412c276845d09de3be47078bf31a5113b682584c90396096c849840909da1dbc69582810ece389c0a0800aa127424c8254de392860cc46f1509784b61d9a84ac2a30ee9424e2648e16a1233dac005429d84b60be414e504b95ae072c021831d1c4e20d433583b507663ea47a78f57003a19ec33f86772096002c69f908f05f24202847c25b059a423609e907aa1033eb47ab899d1346268447e8943133e3d54372822b1ce24202825ce27106a096c6c79053001634fc7b285ad204e00bc0e182cd05ae0be482582470572267410d81650c9a268c44a88d31f5541562ac82d4a0a702d42ec8562934f26a44b589a720aa2e3a825c9b9135a26dc483894d13663f6c80fc6e51e3d3e8e7d1802e9d9f34fc0054cd78d5a414439341cb83962e1c3c64b7d997a378a0e5c0f11d9e335c0e5867916fa3e627fcc9a51fcf3f847f34b7d8cee34ac1d8801b08ba2df433c84c9210613b43b78f6b11813dc6659899e8397335c76784c901e2412c33d90391a56006c00e845d2106148c2af856518d6312c2fd8005166200b438181ca988700b46214e139c26407c7fc8c490dea3dc2825ccd71d9e03c48298d2b0762006c00e845d209501e603c83749a8b26947af8d44a097132484185230abe15946358c45189617ec002904b1661072e0e586b0a1071324839d02f09e5414e33f80f119ae3e6433f8f0ea01b403449646558caa26e266bcecf09922a842978d4b19ae19dc7e34fe7925a008c48b4cd79d9e14bc6a58aa10992335c33d8fc699af3b3c2978d4b1542132466b8fc79a5640ba79ac2a70ee9335e767852f1542101c79a8ecf0a5e352c550908701e219fc7e389a51d9e0ebc2978aa10992335c2da8c4911862394412908312593f1e767852f1a96016c2648aa11f7e421a709c8e5112e42247094fbf8bee002a767c0f11eae0ecc33f908d1f2e0ecc2048fa915ae3b3c79ac1270c513b3e84683b30cee19fc33d8409076a007400d831d1f522b5c7ab80f11e6a3a644d28ecf1ffe230c839862b0ec23f9c2af84b50b6a1f744728c489e6b19ac4d28f351f7d3b3e5a486ad1d9e1acc26b8fc720a542361d98409157d422e49690898666378a842cb4f16b9230e74c8935135626d4482891f118605c437689cf052a2c7a49bc9b9126e42144904f358caa3cd47769013123a246447681b11215421e264902f1e762e8c0158f929e6b23bc49789371266242449189310dda3cd2842c76b017d420e776891911da2e744854b49a0a2373c5a44655926e26b44db89071706253218fc53d150d03c6021831f01e219dc69583b10766006c22e84c916fa1d9c32a87a8863f2e9456b878c81e3010c335831f2106421c204867f210a1dd414f87ab0f5217b42f580f10ad2268c496899d1342232c46b889709ba267c7e588fc81e31eac2f585ed01e21ea2843c4c91a560ec47b4801b1da617b42f58c4b005e39f459850859346010c33f907d21071eac52bc7a90bda17ac52b507d925a2674806c9a11fbf23f47bfcb8312850c862fb8fde81e31324279902f09ba03c218fc04307422b5c1da83b3063a3d3c00e84090cf619fc7bf831f150e1ea41908cd31e290c7e6c79083063e3d5c4b48991134641dc46b8869176625e218fd083063e006c5be801d210a00747ab907d02be))))) (q (q (q (ReplayFast.packedGroup 6 0x286c4fa4beb8cd616cc06f80e51be64204103837a96ff0ea40ca8b6b88ba0eda52bc96f123a1db483543a9832a15440218ef907520eac52b43a9832a164c27480f10bce08042a785b508ba342c7118beb20a20ea251dc9a5134239c445888fd12ae3dc44c8454d9e0e0b421d4c775192a0a947f0907281e306542a6845d14760ea44fa878f060e03c4003800907263f22586c97f12c625dc4a888f7127a2c9c24c822b16d622321d4ca3b0bda17ac0218d8f040206542a7845d0cd62c342d9801901be039471483b70cfe19dc01783a920a24202586ca3b00862dfc1008a3b032a3be4277859509d217b42f580431b1e15442a6845d161a03c4003800907260eac3b38681212a099261fcb2513412c365e98b0d075627ba586cbd304c630fc340802f03720b447838d650556025251dc201032a117458689f50b1a164c6a28c4307260edc33f86772042334c51d8d0d97363e52669c66b18023d3a586c201032a16d422e8b0d1886334c1da8e29076e19fc33b8c4520423d62669cb0d1886065422e8d0b04023be46a2800907263434669822f1b39334e58681951df235141d58d0d0cf200541c984ef09d2334a686cb0d032a3be46a283ab040219ac6228d0d1b9b40044ce4d45832a15440218a569a1b06542a789c10d6207040e54b0d840206542a785b508ba15a4550858907263f4c1db8f5720a219dc4d290a11ce2238a52bc1cb06a70d4c4f68bd2840306542a7854d08ba010c335867b0cfa19d46858e23076e0054274859509de164c2c48a571a8a17a4100876720a234347cc8a871aca2c32686d02b1a1a3d3a6a2c19508ba19ec1db867d0cea19ac6a289a510be378a6a2c19508ba19ec1db858909de13a433e80151c46334e6e685fb021604040494c4b924a23cc4ac8b9d1271308e109820f0cd12dfe2f585ed1e1200ba50dc30714350d4e13081bd05a906561a9800709aa0e441c9822d032a157a529cd9d0d01269e7e8893512be26ac4c0899912e20f0c2e082511e2d0abe2978622845b1e4c2b28c6b0ece0b046f5419596fe0d4c1c8839309da135400380430cd606541168d8f20c617b46258deb0032034c15783ab0cfe19dc84083a986f6334c3d442afa0c6312c00d83b70a6e4112116c19516fe16d41a98391072613b4021822d055e0ea2464c9a501fa3e721d4c9a501fa3ed2157c22d055e0e4426a80071f52232433f86770cd615941d48f4e919300a446443a99896308c069876f0c5108b61c884d5000e0eac11684d50a5e210a157c5b5074219ac7e9822f075221447ab8f590cfe19e47e88f652146294c7da82af216921462f285e9005d0ea67e9839109aa001c1d5822c845f122c392422d8aca31ac8178843189637ac7a2876f0032351461c8f98833b17640174195845e0d4c1c884d50aca02bc6358b7f072613b402183a10cd60ea40ca85eb0bce00bc0ce822d0cfe19e47e88851134e425c72b49a79fa221447a988951eae3eb44d08f5111ae21a47bc906c845b19ac4d38f090d0106761c9838f07560eb43b3801f05820b2c5f4822d03e206743f049a78cee42021d4c22f06a60e4426a8565015e31ac5bf85b5072613b402183a10cd606542f585e70f5200bc8608f090dc63d9442f83a90cfe25a47e88851202e12d44d390c596ee430e1e18956875300240b08681075234320cac22f06a60e445bf85b5072613b40ca8f571f5a26944d089a3133e3d543738eae9a8b19e46a24ff18dce26827acc393071e00246ce89a50cd6428447288e3112e234c7f88fad1eae3d620cac22f06a60e4426a8565015e31ac5bf85b5072613b41c7800900860eac0ca802f091617946ce8d44a183096c17c829f1e7d08be1a984d5072231ac2ea802f072613b40218d8f0aca02bc5bf85b5045e065426a8d8f072642ee7ab85b50ece096c839d07321633c0c4d2507391c6234c4d189a1133e245c8258942832b0e4c1c783ab075a007c5f48679045a16b40ca82d71c1e42c25f4c1b90d021d9c160902b03e208ce10682090cd108be2da885f1eae08bc33c82a704662fa4851422f90be08ba79fc2cd040e0dda117c009045e096c17c8aa7059a077c0af422f87263d5c2da800902c208bc33b876705823cfc3b7861706f13cfe1db81271e7d08be34090a307520b5c1174d0d9e0e08be117801e97d717a41004b7f86a60e445bf867b09aa001c5f583b7003634325f5c04306a6001c26a8391072613b45bf90730cea19ec2da866b2176148c52b8beaa1770d4c26a8391072613b45bf8842a16f02fc49a4beb97d626925becb7d134941ce33a867d0cf641cc1db801b1896418c845c9a50cd6422a839d0730ede1594611cc2318952dfe1a984d5072231ac85d839309da2dfc85b50bf8cd63d3a5bfc6750cf60d4c1c8839309da135463590bb0cd632545bf50bd9eaa1e0a5bfc9a50b6a2dfa85bd0b7134942ee2f58bbf005d42e6160902b03e142de33a867d0cd6378a464c8c90ac92fae7b68beaa16b255c4b489791f8626725b3c7990dea2d9a1fbc3f712592fae5f587989fab0f0c28c8fd4a153383c166503d85f608ba781c79d16ce2c1c4eb422f837208ba77dcaaf12853a3625a8a7a832b06e40ca81f09b9f11f4245874c96cf2abc4a344ed89aa31ac6e79051005d0d4e5b381cb09da0d4c74682d71e06157c2908efb143e10642288f6b060e) (ReplayFast.packedGroup 6 0x1e9c2c68dde9dfb12142b14ddf8abe121473d87aa948312d44bc442d8056377a05cc02b000e10b405c856680eb100477e8075005d07d61ae835f03ea03ac5204efd9dfa002a88dc489090a3e7288cc02b00521c8a88bc1ef05053b662448ed8989b18b462648a58862229288ac7ab0432133c87a8a311db200ba882c92d05ba250a881c0ff021202627c1cf8322053fee7fd9104a227006c2308b04a2230f0c887cb9d14263b12886c34900163c5e26b8f169f2703ec7c9510b81fe0d2a884c4530acd441e4938beb18cd366e56f8d9b020a3e4a882cadf1f26366a86ec43121b918060768600a207094443e5101a1fe255a529c55114a543fe4ce89691d1a25e287ec7a70e721e3287dc9431c7224b287ac5e70212041487a8566a1f33d547ee50f791fa2e744a150f588022fa2092c5d70b1e049431250f3868e43c662f800aa1df404c3c044ed8c7a10cc2764b898ec202dc5c48e2ea0e71abc3b182d48fd700643f54f8592be3e1483950ed8bce1e9a455c4d5115543ae4c09047127a29f449450e980e2002a3fbc7f719a9439e0e090e113ba002a872c9d30b32438e4f98790a1c3070471750df98fe3232856c29b061e27d40ad8237215a09f412e8185042a0dda612c0af184a2002764cec9062d43764528882a1b73b9c77c50d9839205325f3cbe71bf920763a6881d0d61435e3668eb4a1ab057c0a0813d20d5434e40c8b38a1a30984169506d8e8241b454150cf84220b3a866c24d0fb53aae11a87051d552c162af8b050ac5432e0258b009e77208c1444ba18b262b74724878d15062e8406b8f3b1b35432660e87050375431e783833d06f542b614d815b033d2c4658890a984c61d9a851c4c909e142564848d0f1215390e2528e4284731b3c11c4f21801218f479050818c7a10cc4525073924a29f449c5039815e38a481c906d81ba189275ac42b1a7d3a3e1318e8f1d6a00ba835c80108561aca400c25b1002007a11cc301047207040ad81f09e9b133c05b82631d1e22b416a85e9038e00ba62fc63f04c2317a78bc2631d1d220e77c88829dfb18f42198f169cc33bf460d8f4c9c871b340218e42915718f44554e438d9a10ac2c5846299a327d43fd4b7f85e6390a296c4c90a5a2dfa17bc7b505ee33444e141df83be3982831c24b10f9411649786f512613d1602d8d9a941f09447ec8ae901e600dc5074f1f805617641cd4c119146239a158c8d311420ac46084c8185ba3c7a02ec05d050926f626489bc8803144c200850c8fd713240318f4485cb0b8c12682b285630b9417382b10fd6320281cc7fb0ac61d9435182d2a04f1e743cc89d70dda424a80dcef915bd3e167c2895e9faf10dc7134fc9815e0c8a7dacc0b16d93e761cf800a9f0b253c2bd89549ef717ac50b4f79858e10b42b34f71860e27d27acc171194a092c5098d88943b098416a821b143938be1318e2e99af10cc1cf86ad0912335a7a9cd3f0392053421886af042e1c9a7a8cabb0f353d1677c84f69e2f0f3c1cf4ecf89aa15842af80af084e007a747c0b714162f4c16785671df238a407284530b6514d62648ef90a6a13c24e4c9c9001539de17d8bfb1d9d1036312840d0c4539c63b282d498073e6c6014e298b16406a5f4ce4b0a252dfe2c484f094a72f4c77c4a3b885a00ba1d8c01d1d1d072e0f58322832b133c2b380b7037a06e400583d9076903c614f88c08087072c33b8679002a065422e88c90b2a132469580f10ace010c73b84ef09d20ec40038b7f0171193633c86770e4a294a021c1cb032a117446484c90cee388c69580f10ace0ec400485890b263be42778d0b0cf219d42b48043215a2fa46a28fad1b3a0ed47f0871b147510267bd88d8876b135401780b50acd0c767af8efa839703c402187ab08122b3407881cb032a11741db83b509aa19fc1d4831d0ace16640038e290cd6193405c802b19ae2df2326c1cb032a11741db8409159a19fc18e89f51c5219ac8188f4e8813065422e81cb076a135407880430812363c74444098c9a072c0ca845d076e0ed426a800708123ea418e80f11d12159c2c780b901f6189a326c1cb032a11741d48f57076a13547d48e29063a342c0788569008619ac74485670b1e02d400f90310b5a123401781b90b5a3eb47b289a51ce20ae44ce8895116219340b2821b043a1cc44d04f158666207a72bc8f712f625f40b88f849c271d942aa8bd29b9b259c24c894e99a7383c12d907a97d705c447a491b92362db44a343538942409a0e5c0f100861eac0e5433582b60a020e5c0f1032a11746858f0d0b120cd42ca84c90cd60d4c0e5800707220e4c1d58567017200ac66b8dcc86a703c40ca845d1a163c342c483350b263be42778569008635147f08353134a39c44718f7321410d4e77c83530382277219ac0f1032a11746858f0d2072001c33d867d1a56162477c85950992010c335856717d6334c05c802b00523f5c39483351c262692669ccd31e9d3516694825b03be42a2669c23b1e0e3c525f5c67b1a5613240788567032a117433e80151c4640e477c84ef0b2a13a44e0905120621c0c0178e7716ff03ec04943539df20d4c3b1863f1f9a2f4a1a9d0310aae0d4a464c677076d0ea633d83b68403078435940f1832a15442a7845d008619ac10080f10ba6179c2f285e907522dfc33f86771c5200bc66b88c917d6)) (q (ReplayFast.packedGroup 6 0x3a44e14aed9f623fea507c327141d2a1617089a094af016c170866b0caa26844ab89a512f23d7c13a899115ea3b1c47288731a6d1956264858905623fec6958c6a80b70b8402d80750ca92156807893480eb133c03a46558072016c7f082e10caa268c33f8e99134225a447e8979096a1c7c4cf89e30c3919564d182e100723a6402d8fe10cd615044d0896912ae25e41e184b5167a267c4f185031b1e10b43d38719069603fc29e8eea8a073f447f089a112d224b44ab8917132225e47aa89431fba12d41e1824d1af2235c2e1886910aa21cc3ee8b0119fa140c317911e80b7195433f805b00723f841708a251d3219ac4d08287925a25a44ab89a512f209d425a83330a320f0c82788e500a60a1a512c4cf0abe392c7f6465585c200e47fc40f19dda245a02dc56900720b8402d8655054e016c51b80f08cab09d432a48c3936a1bb44dc427584ea268232acfe10ca91fae01590488cab268c83b88d1149a1a92078c67f05c203c41d7c52b15d90cd623086e081e3268c67489a480b700e4170805b055203c213ac6ed134903c632a8a570c3a230a02dc2e10d02016c29c877480b73e6401cc03905c209d433f82a3066a03c402d8d9b0f55016e170803904ea0cd433f82a301e2016c2c88ef902b61f0c3ba830b09d60a12078c4c91449016e26485f7054603c433f87eb00b60ebc005433584ea19fc01c82e10cd60cd436c804305620cdc8004335854619fc26482e1066a28966958f690086157c1d686e109de3b9a19ac67f066e0a8c26487eb075e3efc02dcf4504be016c19a8ef8875f22ac05c83e684eb00e417086810a6609d41d78a870f871eac3d3842d1cf50ebe26485f70f86010c1d783ab0dc207bc0f68b3300151f0e26485f70a6613c427a805b0016401c3d5461d9fbe24b213ac0390cd609d45be829f0c391a9682789a48c3b00e417086810a661dd2200c2b90dca26ca13ac2e10d02132413a8043075e0eac37081ef03da2ccc7df427585c21a0429984c909ea016c2fb800b188209d43ba42b18992162429784f0848f25b44a789671f1a258a092cd590c9500e64d1812501e20b8449689a1134a1bb47ab80390cfe255c15182e1134203c44d2866b150a2bb482789911eaa14543e188e711d2126483c82d716d2223c39a8613198e250a01cc2e101e226943358039211103c626782e100eb1eac76c87a721ea3a0451240398d02133c294850b079e0f4c5f384011efa17dc3b38ed700ea060401c86a50d5603c41a6821b048e07960f281e7050504964d18e1f1eae0b843358f7f1eca049449689a112d2267c4bc89a5226612d430e867f12ae2bdc28c83c3112a014c59e82b1179518763359088824b363c3d391191cf644bc23f84851e1e0a8c3ba842d0616049400f8b05046e18741bf4f7f9c3e3d5c17089a112d224b47bf89e312860b740d888fd054628da7bfc979096a24b417089a10cd626943768f7f0cfe255c28c83c300a6413c199825111ca0a1e43988971e26140c14386509eff0b844d0892d0d0223f47c98f7e9db73b6c3bf4f938a722a1a70fc9a3125a0b8470f8fad1eca3d5c4b4899112f209447494e1f9c3e0b843358f930cfe44e67e882a31eae26944ab89a112d226447aa8979078612d424c89e31fba235c46d886910aa21cc44784e507ea140c309804b001a019c08880909f2724b41708e1f134a268447e8f7f13c71eac3d38343068a278a7c1c9031f0625244118b9c9c3f0b84173892c99d33f444ab89a112d226447aa8f5f1af225e2603c9a1133e26447aa8979180e39aa173cf5721163d5c1aa89a112d226447aa8f5f12f21bb428b8c471d5e1f0c47288e90d8a0b9c439888f0fed0b864ce8f93156e26944d18f93156e19ec33e801505c2387c19b892d1fc6025e03082a50a6e025a19bc52315d90b8633d8337150a3d5c33e895712d224b447e8979096a146489b8917049a0b8c8378943197a0a64065886910361f74720826f05c218bc67451378a7a2afa895c8150ff141be33d867d002a0aa4093853d0132189c70c810920dd44962c78064a1173d54822c9431ebe3a7a556c3c3155907f60fe88f695db133c576850c866f3d5c33e867b12ae25a449689911eaa14748228f5f21fe21c443988d3111623945e78336a08b23f449684fb19ca250c7ee88d7104a2e727c9d12b0cfa422a70fc4c90b12296c29782af1f2613ca542c527099e2a14576c50b1c963b5a4adc4fb1eca3d5c5769045224a23cc4ad894f124a12d470f8ca4a24b11b444a889d142220ac47387a3224a12d4894887ca24b249c5f58251051e13f43e95045a26244d482286f5096a0f0c8928900a26b256c37a8960a2673d744d2513192da1bd44b9512f8056006c2c58423160944ae33e866b0f563dec3d386e30e1e00bc1a2899d1eca24b489590b2a25b24d44af89052222252a895c89d105643da894c2511259449e264859317a13b663d38ed90f5544961288cf51d893b6676c8e7a9daf157c76b8566a2470b745858bdb0f094486126876d19221f043af511f806212d416e878311a2093402787db0c621edc3f687cd014e1b14798455393ea154c369903e913f227c4574a6980d201345344e938af63a4a798c25105ba38e41938f30a23b121421b4efd935237ae4a48b9d1205377e2c687a72232377c26b8aff0f5637ac77e8e7a9bbf) (ReplayFast.packedGroup 6 0x2bfc3c681ef12022f0c42c8318985b296c0068abd105a343236ac19f001a1b54613ce490b1a309a36ac19f15a207f436a858d15fe1e345e18a8301ba035c31284a107351b560cf800d0daa309e5e58be88dab2b443c68bd10f222a0c36a84d501ae1dcc2b1839b0556447401684791e452fa62cb859913ea2a0c3c781e716652f2e29f877096671d4461684a894b7067c0068a5b0ee61e9c3d5821917d2339c1a581051796166466482d705562cca5f4c00d14b61dcc15487c294b7067c56881fd156e00343b987a70f5608641a5810514b612cc5cd82ab125a250c7b28e99133a1d7c4158b9d11f9296e7bd8ab717a2159c2cb859914b610dc5418009073a3fda5f3cbe70ce219b44814be792ba19bc4794bd78cde23ea5c6c53f184d2df629e87ba967b0cac16e883d11ae23941ae8e390f36087435b8cc2965714f4567c2a50ef12a8602a827e84532e4c114800e87e70a4c12690771a3a2e1446b85bf07e520b6155877286db1da45c69076839f10b43d6419f9346073c0068a71033d0a1e26785270a1a2614752419f833e073c7ab800d105a2674496836d12f2255c1e189a10cda25a425a892d04a20a1c59e89e3133d0db629c836d0ef2269414f82a701e1290629e877a86db14e43bc8d8f1c020d0c1b6849f005d20b60e7853d1059171e412825117ae1f7415985c7026e05d4758482d833e26844ce800d0ef20aac30e453b904a36b220bce3911a220b416e83271e620acc0198db6881f0ee4247840e833f067c15481cf001a29c4496899d039e067c148800d128625e4193853d054a0aac20b891711fa255c5ce83c3104a443c0658f65156e269220bc4a70a76187c0468417082a0e3c55045038a7a1de207bc46b01ee0ad20e7c1cf0552067a0e7c9a31482140c0e782a320f9073e2818a41039e1e5c7ab800d0eee26744d08f551fba235c44b852b0a7e25e44ab8d7d0cda267c89c861c8a072904281899d05564032281c503001a2cac1d74503933a290400689a10a822ffc281866d12ad29060e787ab1ef62eb44d181cf0f563dec3d3870f001a1dc45be877305220c9455b8a41054626747b28f5721f2235c46888251a5a441c25a91290fb529060e787ab1ef61e9c387800d0ee22df455b8f5714822b3a5bec4cf0a5200bc082810917d2159a520cf6514812b3e7ab90f894833a6446b87dd148225a23dac52b0eed073e0e782a50f6929a63ee80ca941b348c065440d896a343c11bcc7f11c5073e2068237039d214e0f5801e846f00343bb85291449073e4d18f55039e08da410c52b0f770aac3bb475d84921d74506827e8f6b24b41558fe2881b15a400681cf176a08de4968f57134641144d241cf833e0a7c1538f98824b1184092419f801a1dca092c4590ea1023e5fe809080eb19c447e403995ea2692006c039174a00e420687b5001a163457f878d03de41b448083191bbe035c5e5400d8f6a00e420687a70f56086419286e30cd62b3c33f867d00ea023c74c87c306963a4407f8105179615a42cc89f51992245c4ce89a105560b5c0e7818717323f444ab8969128626444bc83c309320a4c53487e700960244006812507ea1ebc8698852811f2b3c33e840d0f6a00e43d587a70dc619ac56682a719ce0d1474c87751eca39ec2428821222627d43c58a5b046e07b472f837f0ace023c259819f02ca245c5cc87bb13392bde0d8899c959f00e42068acf15ee1f0c3d587a704320d2c0828b7d17971e9c3c6869d0ac52df601c840d159e2bdc3e1859919920b5c599c92d13422674598c943160b06c447e4a5b9662296a57bcacf0d022bb6154884e959f1ed401c840d0f4e1eac10c867b156e2b4400a90fd0b2e16641a58e9101fe041452d8065150b39b40484a5b800e135c88e85668f6b103401c81fd1d921ed404487c290431eac3c68bd51041295e2cb89f51aaa07b43c7485981ae03741cd856308f21892206c03914ae21642c68aff0f1a41b40f7890117860c6436e80d701ba158c3128431081a12aa480caff0b1a2b3c52a8a2108b640cc582485990b2240452d4859950a19fc4ce8fd1125a255c4d28969132225e41998858950b295c542872b125a245c4d28b9900450ade15b84e0950b2a1433d89a0950b00e43408a5b15fe1634836878c94b7343452bc0390cd624243da867f120226740fe8ec9200124262c68aff0f1a355422a845b2066444a044c2a3159a2a7485689f5157e022477349018cfe0eba42cc4b5155920867c88b048f6b00e439ac1fd1e1d19564a188fd134a3d7c1288171052e2c820fecf3d13ea2aa201cc039133903a60fe88f311ee03a4480452d904237e227ec0bf12110cde29e812705523bac0158e1881d318b402dccf508d900e617080e900ea016c01c8fe1066e19fc27e8f96866f016c19b80e993460b84074867f00b6268442f861c89fb162429684070c4a296c07d8ffa81d3268c02d8a570caa0b84340818700723f843358a85125a255c48b897913220f0c126851b0932217c4a183f7052613f4074846d0eb21cd47ee856915be3fec08287aa8e6b235c4688f130b7e34d2377c04309e113f64a1829307ee24b412686e30dde1eb457685691fba2e1468e88d707e713f478940e99286126428d892d0cd6225444d889711a6216444788b31fba160469883f307ea1cd469385690f6a003c1118ffb1a06))) (q (q (ReplayFast.packedGroup 6 0x1e4425d8a551732116c4b4837312f212d43fc88151ab2255a1b9c5390c520dcc3ba44bb8b1a1e343c881ef04ce2f0c18c80dd01c212ec26f895d895614f431444df89be1db44ae8c69171a008a4aec4df0eda09343af887d1056238c5c68a0519ea25746f54a05929a2e74483495d8dda1e8a26fc93b12c625cc4b7832b0dda1e8c47288eb112e1f0468888f5171a253c336846c897716343c882670f1a07bc18c80dd049a1b2c5cc8969097225e425a87f910fa20544718d591272258489a879e847b12d43fc887d102a238c6ac823c897314e466f418b801a003c13385d90baa175c2da89691fde062c25d8979096a12e428c8fe51e0a257225dcc7f0046269225cc24d096a2c3c1e18f671e0a25820c5c3290315129e33d89568653290409382a90a7a3c2c33e80151c31062e1338fef049a17f42a080f70316260c49e89811d3e0cac16c85830b0a343c47288e310361f74469882f097612e426f846b056609c43e6812f0f6d062e25a824d04ce0ca43fc87db10fa205446888e31ab243bc01786b7047a062c33d84a7159108f649c8d0f12c103de1338fef049a24ec4b9897105b23a7c1958ea11a1e113447188d3105e03da007c00d001e26745028baf125a08f43a98267017e16d411b8fd113463d5488082e318161e0a502c92d047a099c3a98a05017e08dc4d28cc31341281611e875304ce28147b28d0d0cfa309a502c9a32116269211ec5eb0bda281411e4baf99ce3d921b6c36d126125f61b6897c940b00bc1a187a90e323d9220bcf8106db3df4017423d8b6a25a411e836d12f224b44c8894305b2145c4d081b111fa0aac63f877312ae19ac114436d92d216d44968979134626443ac875304ce145c2bd90771a3a235c4348873079613fa11ec9690bda17ac2da823d125a00bc79789a313220db44bc43f38e9e2ebc3a4436d8af6099c8098517064a18c4317875b0eb21d4c3158f6512863e6c14983f30d6e37ec1b68d9f0f7a110c20b423d8c563d943808e490d9640743d4400f933a00340078979125a25a425a876d1efe08f42da8267049a281467387dd10fa23944388d590b6a02fc850823712c128163b685b504ce02fc11b8fd114093416498892b126a41a435c8d050efd3dfe2f585ed12d216d44bc84b5005e0aa43ba853f0a2a1dcc33583430f521b8c8624f7d868639f211ec92d04ce08f2502c24d140a3f0c4af4f0b8552368629f8da0847b0aa45688fef1ede02fc11e867d185e17ec0868f0a9edf17ac2f68c63805e12461a18f2e801f003c496418b8316269211bc53f002619fc63185fb021604045fb418b846e41c2007c00d031625a42da800f12f10fd626f826e801f003c4a142299ab221cc445887510ae2da41e184991af215a42bc878d07ea184435b822915dd003e4d0800f081b0b64582400f830e0aac63f87731fa219ac4c8876d049a0c9c149910112ae21c443a887910e60f0c24c8d791032215c3e0888b07ea18442bc8db9001d062e0c5892c86531db44a58981081a26e20c5c00d1eb220b44bc85b5049a25a43b68fd1096a062c49c83c3161d062e7e8876d049a0b644c8910112ae23f46fd887110ea21e41e186710532294440c885714221f041368dbb19fa193c19487c903ee062c24887d4905b19f44164f598cf62f2a79fc0070012099279ec77d208e260c74f893c940b09343b584b50daa281458747fd8eda1f243e687b10ffa013413782710532055278ac76d009e15f42724f0b823a0df2782c6ed21bd171e19985c68b9f145c2e74d638c62358a421c4c910853c0e3cb8f6e9ca31da4728478b8f16300274ac30d1d29397e1ee8e5e9def19bc7e54b098a2e2c226f6c63d1bd9152625b854888031cac20049e79202279a76ac71121da18dc6ec8a950f4e17c476a4ef39e7a2f1c5544c7f8cfe31fa776c7110f4e175c31b85e10f52043476aca8d0cd200bc10886b51f361154761441784a2105a3fbc5170fed10f63b6843c910b3b544424843908613c2749c7691d253096612801e9dc71e5c7814e8f816e3a3a3aec7570eb914b6149852c8fcf1db43f34aad8a362ab276cc019207133f628c8cfc9af314746bc4cf3879233ca5f4c58d17d13b5e8378a409da70a647ac4ecd867a3cfa73bc2611ced3b1e31d8f889a830724782478b8f16350275cc01d1de50a360b8828c9d2b00647714dfb8afa37ea5b0c25b16c13a3619e90c0939327e44e44b7f8ed62dfa6a2c01d1a8939b627790869cbf18e480c4b098ed22c2270fc10d1d9937b63b090289bbf09847d14db78ed23ae261ec009187936b62b58e9495d3092c5744d6f803243226acc5191d1934d638c90f28803190c2004d2d9fe6282a693d0071c6d28060868a0084bb097478549e783de279a691c51b1ded340e2648ed298af18fc62b4cf5855a3c52143c5d3050d331e2c990a2997f1d8482e4cb7890e3eca535c2c120c9296e1c88dec920307bc65b46d5849a1db42bd8d6f16a90ebe2e181130c19067e6b79076801b00340cf86d5120232fc52d8a6b075d32fe673858d12122bfc3c68bc313a6035c06e87710ac6189429c84310955296e36a8cbf14b626844ce8cc392f23f444b48f5f12ae12d45b14a5b94b6067c764890094b7296c0068c7f1a1932fe52d89a498ff0aac5ff4c2d86562d9465f8fd88dbb115436e4901833e30b442cc58d1212) (ReplayFast.packedGroup 6 0x33e1258293019e12e239ac5ed06921eaa173c8f505322fac1258d88804b009417380f70c3a1adc8728f65133e26744bc894313222684372873512ae31fc47e866f161622cc44b90b28e6b1b9424c8d7d0cda2d2a30ec78d1ee21e3a012c91705ce00944d18991134a25a42bd899d12f2250c13a8b6d15722bd2012c9a305ce2e6c07b854112d225e44a189911eaa268425a851705da171c61b899f0f122e3c46b8025106d171e2e3861c804b26844cf904b11b2236c5b488a3111e0ebc012461d9432107c01784c18c3a098c05b8dae883f02d45f98734804b21cc4ce8f65083e1f7401285bf049e130239ac0290bda195488646db8cfe1eea32ac4330769187638c81c71a6a18f42e7c4330d69171e2f58dcb08621c5c51689f91f8a159c1d8833505921ac2260c4ff0982355a20fc9a1133e30dc5dd841f189916161d8833485cf03dc17385839c0e165c2cc89f115061e3a282c263183e2f4c742804885cf245c4d1897912d20b9c4d284b5128626447af8f550a2e2db446b88db10d221cc4478b09220213fc30483a10cf614fc20745038f3a1e6419284bb8dc6317a25cc24b06620a4c53444458c7a38ea20bc029016a15842b3845318660ec42d982d301c63a3c1b68437001207321b6c4330392002a185c96312ce24ec4b8897315622ae45b642e781ee062e5df8f7b0316091e2f6802e83172efc7d087aa826f00342ec85d50bae16d4123802f133a07cc044829f134a25e44b48f57096a04dc25d818a826f12d429c81370ef219ac0c58c470c62239447e8275104a21cc44b817105ce19440359056848f26744bc800d048e175c4d28089053e00342eb85d50bb200bc1998503046a19ac33e895b1d56390c185837e868714f470c41a7834e24b2123c67b048d0b9e3ac85050c923ac2123c539159d069e4ce8917001a175c2da8969034e07f42c68317134a0ae44bc8cf50f4623944398d5912ae14e455f41a792f200342eb8f5712d216d42a084b5034e1d6c4a189a3134a0b7474f8ea10656343c2c1858511ca238c469882f08d61f243f4880b0b8d069e4b4800d0bae16d47ab89a5096a062e1288c74830b069c0d18209030903de4ce80f7001e062c5d789a3001e03dc0c58917068624b41238baf05cd0d0e496800f01ee062c48b82470eb225e44d2899106662ab47858956848f18b45d7800d0bd617b420b8247175a26c473e802e848f2a1c00685eb0bda318c4be85b5134226447aa84448317267448b892d0112062c12389a301120b9e17389a4848f24b44bc808903163d5c12389690ed212d40c5800d0b6a291433d8fd1132209443fc87db161e1f743df88d10786173c4b0424793723c2c4d3418b81120a7c00685b5150e17ac2f685150316091c25c836d005e24cc49a868306861da468287a9022235a2044c0890e6912e614f87730cd62a1c12384b912fa25fc4c090470d061b9435c8769202e1dfc11e88d7112e395a26fc8951d8912e625a85151eae12e41288a07161d12e64d1857b134211166bc853f12ad091e543802f12e225bc1a187a90e3214fc123418b9ede003207bc99d125a03dc3ac800d001e062c4bc89a5197a26445568957046e19520c5c91703163b247b2418b801a17b42f585b5031625e2114c5170c6218bc3a982dd0af61e0c46b88db10d221cc4478b091602356466a860900621114001418b92d2268c4a18991031607cc017418b8a2e18c43ac875305ba15ec3c188d711b621a4439888f1602335427f83af0062355a07bc99d125a003c4b4818b001a03dc2da89791322245c78782a30ee619ac33f89430a2e255c11489a081ef00340c585b501ed096652888d310fa2d5c3ae42578a2e15ec25a876914fa235c46d886910e61f744478b0916020e0c12c82571bee1ec43ef805081ef03dc4d14329910a2b8c36d40f78ed203dc7e8832912ee411c4a8897f21d62cfc59343298ed212d412887db161e23441e18f8481ef03dc3b4861d1f0503de07b823d122103de25a80f7047b14fc27340f78ed203dc48a418b801a16d40c5823d03fa24844888b9b212a12d44728e990fb908f62da823d046e0ca44dc894b120a338c58e8b9c865333d412887691e7a12d43ee88e51eb508f667a823d130226644dc895f096a2ab211ec7691e7a094411e418b801a16d42f585ed031607f44888915121600bc5cd8f2f064a3a647418297105a23b20c5c00d03163d6444c894312f223f48888956833f44b44c0418b922a3aa448f8fef01ef15ec74c819e801f0034007818b125a175c2ec85b501ee26745d78969134a12e419484bb8eb225e44d089570a322d8a25cc2670a720ca409b80f181e2268a09bc2a71ae103de2eb85d504ce03dc2c68aff0f1a07bc5e1831901ba12e43a9813712b912e67248f64826f269425c8c7f004503de3ad87530bae17542ec85fd0b6a150407b84bb005e26b44a289ab03e6419c74f8ea10f3a160c2c288e311a620bc23582e50fa2204c09b44bb8a8216d42fe85d701ee12ec4d28cbd12f2255c3ce8a471ab112ee2a085b50bfa175c07b84bb134a41c447288e31036234c41786310c5e1d6c3a98267134632f44a188cb05c62dfc23585830ff912ee29c867b0ef22694148875b0ea6268c4a18b3d104a033e0678d888317062c4ce43738cfa1eea0c5c92d001a003c2eb85d50b6a09340c5858d0f1a)) (q (ReplayFast.packedGroup 6 0x943408d0d054a1ed208ac025159204520fac28b088e410a0ead04d19c6410c3d0411583aa150401286fb001a16d429582ab157e1de44c889b30cd61a0c08a89a483ab1bec00685b5004a133c29582ab0f6a07544d28239057223944ce88970c960ee4287806712d226444a189a1057208e447288e9111e239c5b48825125a111c4ab851d09320d643df41d7927620d448741d58efa26944c88943133a25a44d086830cd61bb44968ce311ce23a45b4888f12ae147424c8c871bee2d340eb8cb90d9104564a18b9b133a268474c892d19c6239447188eb1036209444b882f0f82245c19586ed05b230b415989df15d22ce45f88293022a00dc0ea81f4963f24ec485876d017e248a583cbe7135223fc3398958936326c448f89ab1da62412572c5671d2e15824d9c9b312d11bee37d852b004912c62af848d0b2e12c2325cf650cd6192c4ce4ad195aa26444d0899f12ae23f458388df1b7d29de34087708df71bec6c0825892b70a4c14b88ec915b1e4c23189f0906b0a4c57242398472424c11c8bef213d201e4a288f1128e05c45b7422d845a1e4c21389f08df7009426786fb04b617dc3b38445106a002c7a680b7030a22b42f4802f1b62071c7178e0f060210ac40386b08df725a45cd80250df61df44c8857b12b618f431f800b134a29dc5c48c33141529de05b88ad0b6a17a455a802f05ae071c717495b8df61df40128a7712b62b440054af583d6058a568c4cf1ec529de1318a76959f07b40b1495d899e142c725855e92b71bec3be899112ba1adc2c2895b1c6d2b2629486da94ef133c7a680b7115a29dc05b88ad099e282c20b8c330b0a300c0174ab5968a409a556c1ef064529de2f4802f038e3e6c71789fb83de201a4adc5b5134a394c4688a4d204d1ff622f83b68df7268c1bbd0e50c3903de3fe9030804b00944bc4089963e1e6a01ccd210f05009601280f701120ddc12d8aa705f200e41a088990b8f077c166403992d226441bb8025053e03dc12d82f904fe012c0448ad11eae145c2e389a30af62c044328a4d226600e22e3c2f9154e01fc13d815f0d9e439a1bbc08901ee062c4ce802501122b444b489911eae268c13d857b0a2e12d448b89a511fa092c2e0829519e610f457a8bcd0df61f647859101216a21e44158d6284f719f453b4089804a03dc13d8aa705f20a7c04483410ee63a341bb81991e3502264ce802504f602244b489910a2e0a7c07b825b05f209fc0258f570b8e15ec5808865149a269413a8af48b8f009413d8089134509ee01280f70b8e09ec4ad896913223eb41a087ab0b6a3d94556891913f626aa556c2a90a2e3eb41a087a90dc63d943b987750cd638ac4d1853f121a27ee1258e9292b70d0417f8e750b2e232e604878a84f7171c5cd827b1f5a26444b489a30af61dfc4688a4d1196269213dc99112d2009407b8e75159a27d40f485c7134a0aa428b8e750ad20bfc1bb837f064a04442e08b5f04f5171e01280f719ce171c0128ce7132225a44d189a5133a26842e0857b0dda2bd448b824b0879232e2e090a0910b10c44fd402592f225a446580f703160092037c735005d009601288cb03fa01bc4c882a50a2e12d47b28991134a268c899857b110a2bd2465c9691342256c03780f7004a232c4ce8f57132223f44d1899f1dee15ec8424a69933a250c47e89a3133e19bc80f495b92d201bc07b80251196256a503cecf0015281612a87b692b7268411e895a936726844adc99d1322268c4ab8e25133d232e12d83050f22295c83d415993ea056483d4401880226b213dc5c104710976439910084b326744d089a511fa19bc6f1423985721e82037c0f7004a097403f818b00dd01fe12d863f039220dc7a48703005e02d416990d71c1d01be01280f704b6256c46581851886097407b802504b6256c03f88cb00de3bfc0c280b706a200bc6968bd3059e11f448090a480df02dc3b0825b00dd061605b8761171225f42b3407f92b61d84012825d01ee096c11c88cb016e01fc62181c70ace10ac400407f81ee009412d825d03fa256c46580b7054619f43bb85150ec23d5c50283511a5a3c5c16785690b6a0b5c4d9825900fe061212cc7610c5609ec0248067096a335443882591345281607b802504b6256c46580b70ec201ba4fec4b513f926ce4b3893b12e625c45a28ab080df01540378048906f1c140e38f4884bb03dc012825d1d92171a12ec0f7004a09743b0863d0c7e20d441b8f0e934f077c0af81eb1c5d20de11e89a3134a33a44ce4835860a20d4870800a906b27d441a86d11849097607b802504b6256c0e4825d134e3d4c0a688370306085410b8bd8906f25a435b80f704b63ddc15182d70502012c4c888371345269e07b802512b609744c88f570392055c0ac90d510021adc19a8455145a1b8c6228563016a36c45f682d713461e044688a4d007109760e4825b060a385412e82d3015e274c83d902521a9256e07b895b004925f62158e0e900f1b8419a880680ff015403f804892bb13542198b4919ae41448108e8892b7096c3b384451e21232e222800a91470f0c762488591c609663b48258880325344dc89b71366241c7ed84010cde3bdc405c89316151ff62ab82d08f7f19b46de46078ad20d741b082d70c0e2ad43c9441f8982372c20f802e8f772f4c0e6475d8b823b423acc0af05a9) (q (ReplayFast.packedGroup 6 0x390c10d83a920e602dc39442318e9e1d1c10382310436357436f8aad08aa117c1668e2f0ec61d941308f9c84371b3460e83b7015e3d04394418181d22fac5d7802518f23d5c252866b03020c9410889a3134a086c7d487411bc600b41f38029004a410445586af001618ac505861b0eea0a4425c896b1276243c29d82e6843726941a98f288303129433580e9005a0f9c5f58baf004a31e478b81811f521ca47a741818f4238a40dc82310e9a086c4808180894b03a401683e717d62ebc0128c791eae268c4d285c7094a0edc5a3820b042a1d242c78bf112d1163e60e86cf17de163c26b87fa97e33d9425c4bef805200b445586cf0016058c31f8dde968f00942e384a518f22d1c30d8770968f04dc50380af003e08c43a4821b155a06065fd81808e53317c455800a8b8f1d3c11883e59c521e82074cbeb175e009463c8fd3180a03a412d83e50e7e1ca41a887a10b16383c2e38cd28e531ce4021873f00562fbc1f3872901fe01fc72188ab0c4a383c00590e11c510f960128baf17d603a47e983e5094a12840178e0f04b602d41698a2383be41ea1f2c25b07ca0d445f887a10e9a162c71488ff83da334a1f2c8ff016a096c5f88b4717a60b543a683031c52288c82940e9804a2ebc7e98c0501d20f9439f835111ff03fc29e86268deb3a3c00543e581d200945d78beb1fa630143358351134a02d407f86f50c4a0f9471481e903ce077416987630d5e378a37acbeb175e009463c8fd3180a26940748351021202d433584a50e821bd42b48e291bc6268c7ab81c10d5e18ac3b18ded05a6012c16b84b912762d2448744b992f2250c48b84b509711bd605a8a0b20a63c7c2b0836d0ec21aba1f2c9a50cd600943a68353985a378a074c025175e31e45f58fd3180a19ac0748bef134a00bc3818de281d300945d78c7917d63f4c602866b1eae268c4d28c2706a608fc0f4874503ce2fc40ee8249154603a21a9c02506a612840174353934600947e98f570e9a30b46ae8aad06a60b3412480e98f4215a448b80e91eba23fc72a40e9a126427c37a80e91da6250a1a9cc191446002401783e506a530b676c8c1c984f2ebc0128fd3180a26944ab8969004a31e459e80b5134619ac29e811f0c4615a47148bd304923edc7ab8c271eba3952613cf652126427c37a8979096a016a612ce55134930160128c038a7a1dc25f8c23f03ba079c1664bef80562cf43944beb975e00945f4c67d16f92f9e3a78bd98c2a1dc25e6ce291d9d281e09b8e710ac10686014802d04262c8c16a82cd034202bc0e541a784161d3a09bca0b038606e4503400f801e069c48b813712590d0e717800a824f0aa409383429777036c1bf4baf804a2eb629e8d8114ed2e6671487fa971f10cc71b8e29120240c25c6c33112852e263cd88e311a6245c4e6894296df0ae43cd4b6791ca1f745afc24b122d29a605a8a6920a52d5e58f80b514163e442b08e1f06da1d945a6cd4105a52d2e07f802b1f2234e43104b4984960a4c01c4b3d963e02d478b8bf300152c7e014802b0ca929a6310844f1e3d18762c68aff0c3a27c422d87a18a7a187a08acfad14d22682012c025022a179c3d0800c944b00ac20b47a18bce1e9c3d5873514621e824d9c01b00321b824d8c897165125f6898896a928f1014005478b867e0cf401744fd805600a405a800b076a0734229854c822b009464a8114851b1e2c73a4115822a13f40fe828d001a16d47ab89a5126f3124497c8e311a643e44d144fd804a0a3400685e50b6a045427e892f162624dc5f4867d1a1924de26787910f1a2f0c54180d70aca10dc0038009073a09945f244fd9fde104c85b8937017e13f458f88ef1b563122497c025051a00342f485e5022a39244fa854f1ade00ba47fc2ed12850a3608a828d16260092364c57b0d91201e86782d28ce324ec47a8dab121d192e3a88747041a08fa1fac3990f410d664be86b0851b0094325828d0a560a943bb866b1e9e096c2678405088a230402ac05500150a364d288ff0c960094267852b06b20a344b5896d11ea253c48786711da50d664a2893911e2251c48586f50c5a092c338829502e22ca4403889d0b6a20ac602850c851b192c08a858311fe0094497852b1fde133c1468993122a265431683f4851b192c08a858311fe24bc2bd828d0b6a08e447288e3112e234c48d8b6d123223b4486867119490a3632581150b0623fc012892f0af614ac7f78015099e142c28683b91c96019c0398567015e2ff4094809b05223d941ac83f511a22464476828d121924be4d5894b120a257c33889b091ff04541bb8025099e101432589a311fe16d44d9892f127623d4802890e80e301c428749b3928223ec8028914925f250c2bd8aaf11c6234c1ac48ff804a14ac2678a250a1614341d88e4b00e201cc77f800b0ace18f40578f4a8f7f3d5c85e47a1899e3fb23bcc5f70ece0614005464b8c96045237dc8d303190fd612582ed06620a4c0c688d3103221f41fa87828d930d644a1464b804a104e33e8820880b0984683435996da245a11ccb6721261e720eac4150826115c2564115934a08e4012852b022a1bec00685b503aa23944128d0d054a1ddc1ac8efd12650d660ea88eb0f82239441284cf06b20d8687b892c86b3251483388ff125e0a5c115844706c2019c088850f080a026211cc1150df6) (ReplayFast.packedGroup 6 0x1d9c2b0801904b635b405a8f4717fa00bc3ae8015150a30f23aec67902f619923acc00d13de002c1d9876709721c945038137197e02bc2ae82cd08c6214a3a2cf17001a2cf471b800b0b8f171c62f46df87c2185682c85c78e2a00ba0a3c00d028e155e31b836d0b2e0fd657d881086db00345058810828f0db407b89f51c261d9c0a382490b2e27c4118856907320fd225dc33101110db60a3800d1416155c25d867706da1d9426a800b0b5a1c9409b8cbf059a0c1c70a81628b5b198c0be8143213a00ba25dc00d0aae282c0a384af17a21d9426a83e10766002c25c8725140e04dc65f855d115a385456744b98cd241640a1909c8733267c7f889a4828f003425c8399001a19e40a389f51c261d9c07b89ef07a212ec332817b076903de2cb89f113ea16644e981c101ed051e00683990cf2282c2ab836d09aa002c0bc86630e4a08340a3440192f210044d2458f92c6259c4b984018b821002201c777080606921b6c7670abe15841b689ee8aaf155c3b28e610da210ac3c990a70ac5155e3b38cd1143e14363698792873300341cc84b98c6e204457d859714150e660068679073215a42cc89f51c261d9c124826104c6096c00583cd097212ee4fa83950aae198450d87248973003433c83b502f6198c37183f587ea250a200caab0eb90fd648b896912f226444d28f5f087a1d721e9c96912f226947af8d12879b274c5ac43998cf2282c1a184d50abe15841b6c395016a0d663328b230cc10d0e1f08a2b00150ae624284810cc106562cb89f11c35009633184890cc9003600780250bae00346c783490f4e28c430e81950a721dc43ba867b1432127c38b86270db2010c0468410832b009400785d7001a062c5d741478cfe0aac70840e9803a162c3fd400f801e3254012800f0ba6003426785271d4a051c074825b0ece0e640ca84e704b2096c3bc4195804a174c006825b099e3a94293895d1c96162c71485671c1e02dc0aed00b20f5051e2e984cf0a4e14347528b130ee21dd44ae8e4b0cfa38a42b3819500fa189c25087410e8a38d485c876681d3009400785d3001a18747f784cf0a4e143475280e907a60f3c0ae85ad1622002c13087670296051c1a1832515920ae4200434384c2287416682d503ce3f220aec4cf080a43a2074c025001e174c006861d0a4e25742b480e91fde268c4d28b8d0eb103a6012800f0ba600342678ea51c96159c05b852712ba38a40ca861d080a002c1fa89dd0d6a1adc37189a3134a2e345c4400f804a003c01280e902ba069e29c8c7c82bb00940748539150205720c2cdb1034e0d420aec15d09720d0c12c802506ee06141ac88ff0dc10d662c5842b20a6389c6d88351145a0844005863d0d69061612d836d0c7e18f400580b7030a17542ec802f1b6208441ac880686db3e6c81283cd20d60d4471484d706da414a1a1c4b902ba009411882d7060a383c1808f5704b2162c4d1842b1c4e163c35b89a5171a0d0c3c085b511a23b3c526800b09761e6a2c7c42b1c4e3ad4276800a8a7719bc58544b982ba0094074853909cd0f367cd902506a238a42ec87fa86872e341d4415d81d200940ae8325173614ec1a183cd0b1a1e443c684b9060e27c415e845502c615943b08fa513f10d0e01280e902ba14ec5cd832506ee25a441b89a512f212d436f85c70b1e0d0c6788ceb0c2a27322c7c6b70b1e3e6a2e3c5b5096a26941a8802b0e4e2d5c2b48e290382171c3bf86158c2a235a2e3c6b70b8d20de4d589b91296247c48288c312b6092c400c17101111e862ec80ff14d11d665b788e311a6246c3bf8ffd16da40d2394c8071c5e3afa1e6c9a505733eb415c89a306873eec3cd4183849631ca0aec183173603a4012834312d214ec4d189a5171a25e425a86df0b6a05741e646df9346409c4728615904a250c4ce80cf122d05760e38f1702ba2fb4166800b0ec610cc71b8b590d6a15a435b86e31ea1057678b81c702ba38a44808e1313ba251a0aecf171c6e287c005815d0c7e316c62f434381d20ddc63f825883072e6c0748025097225a430a8183134626945c68979096a0d0c1e6cf6516ce2dba1a1c245068600bc2ea8f17079a09845f681c90c7e05740a643cd893e17540058161079a18f471b8c29171e15a471486e3038207c43cd86b715751856012853b8a721b6a08ac2d7022912e67e9861c8687176459e42e784c62a7a0aec15d0eb2072a074c02501d2003a11dc4a10baa1d3c11d836f1c52189203ac07512ad086e44b818192f2255c4ce88a311f903a65d7802501d22fa400a8ed70bb2049a074cbaf004a2fac074818104361c1485f8b2a84372ebc01280e903022fac10d821104160b9c1a190be894b383c15e890108aa158a1a1c83700fe390c31e8e0f06850b9e606874911fe200210dc02d07ce0094173866b04363d3a173cb2b004908c612d8a23059901d603a899c830303a45d7802518f23d5c0c087051eca268c4d284b912d106060748beb175e009463c8f57030216d41188325041608444d189a5094a19ac3ce88e511c62094469853b05ce357c2e3c6af0b1f18ac25c42e792d624ec173890e8a771adc7dc44a597ce00921d4c79d06a72ae43c04231830216d4074802d07ce2ebc01282310c2a0d4c3b84231830216d4074802d07ce2ebc0128c7904620d4e335821b134a3db411c421b838e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x214a3aec71314591d161b682610ece1d1473a855509611d1609b81470dbf00b40158350896309842cb89f513e210de0de82d286db04dc0a389f9032a1d9c7bc800a828f00340a387610c6e12c41b680b7079b442457d4147826e1e2c0a3800d086e3d5c33c83cd0dbe26944d18745099e301a3a2c2610012003484b84171f1e058c00e83b115f91b7e00684370cee19e41e68261001200140a3813703921bd426786df016a0b4c6a0865b029a07ac0b184a520d51bd6130800d212e105c0178f8f159e362a21bc137079a09840048147001a155c19f8417099e1dc421b86f5106d10de0068557016a0cfc130832503920b4c21b8f9112021aca21bc2d7001a1dcc1488771099e00242158e0f1a821b8c21b86f58a7e0f8221bc66514560594461879b11ca20945af8288882f425c20b43cd826e1e2c4fc8147001a1bd44d28137120e0f3405a80b7151a19a47968744879b003409b83cd0dea241c2b3856108a610dc1ca875d0c991bd64fc8147026e1bd405b82c9001638dc2c289dc8deb051c09b85670ac2114c21985850b663e6c07186f4879b051c09b800d0aae0f3441b89f9016a425c5128567072a27ba1e6c0b5163e002c26b83cc8aaf0d645468a310cc50f3684b85610ace30cc22984330b66002c0718263100e3a3a0a3c00d0aae04dc0068195028e00241308f6b17ca0f3448388ad0cee0f8482c8669016a050c16989f10b2e28842b148ad826e00340a382611ed60f344838663151a0cfc05a88ac920f086439248ad801a04dc0a3826117ca0c940b2817902860b4c16b8305115a230e4db894d1242230c48348ff8d2a30443cd43cd84c23b742a981c90f2627a41694147832a27dc0ca81470ece0b1c2b085670b320f3400583950c9a08643aec2150cd10f361e6800a832b135c8544147801613543b38277058e16642b383cd072a20da09bc00d026e19d42c18f170eba133c4088ac70a5206540a3475d826e160c78b800d0cea20443ae802b005a1c240128acb0cc20f6c23d800b04c22fec47f874f06e21dca47fc2d707721d9c25989a51fa21de43df88d70ff721cc1e947799eea26644c0894b1c8e13fa3aec00d0cea1d7427ec2a90ee506562c18f17001a19d40ca800b09aa09dc1d884fd06b200bc1e882350e160fca3aec583001a19d40a3800904c22b6c2d6802f0dfe02d45e982cf05aa050c33283e10eba006c072839a8ebb0c8c1fac2a51b41051e2c18f17001a19d40ca800b09aa09dc0a38395076a159c38580af0cc616cc104846108b21d2a13bc55f0ac202d41ac83950015065678b8277183a002c05789f914b9051e2c183b1001a19d4332866100161c2c59184d5039a02d484b8c3305a104de0068147039604dc78b84b1099e065209bc00d028e072c78b84b1026e0fd43bc88a28cbb0f54770451387b6271a258c81100190fd61fa800d028e072c45143f5826e00340a381cb0b0a09da0e5ca79051904de0a3800d06da04dc0e58e75114508860128bfb1e0e118c23f847b0cc104de0a38e751416003409b876509aa088400586d907ea19dc41b85ad0cbe1c941068cbf0426281c166855d05f23c1c17d83f902c60a9c0d243f5828e39d411086d9026e135450584af07c21d62110c137028e39d4505800d167a171c4fb4137828e282c006855f0ac202d4110802f026e27bc8484137826e39d4767839505f61d74166902b0db240f2110c147141638dc3fd82fb17da002a0a3c00d028e133c11083f51e2e161474488110a2630ac258452984c23daa289c00d028e133c1fa8f1710223a24110858504ee12c67b183b100163cb41cf84530b6637cc61181cc87eb00340a38221099e165c4f883f507be142c289852916f6204425843f58b2e197431b83f48cbb165c26780f715f60652110c4cf141620440cac76704c23cb47f64147801a051c3b186390c76002c05b8f1714162f4c4fa4147828e00b4015800d044219dc1ea8acb08fe19740ca8f1711fe002456b8ee091ff27e474489c8832b19740068147005a00ac1108677004a0ae42cc89f5032a04a470985671e8e2fda18ec96912f226447af8917087a0c7232ec147001a088433b802502ca0f54505865d001628ac55e89a5115b245c12588ac918708ac29648ad92863d7c4ad8b208443051c00682210ef212c4451cf5710a512c6006802d0056165c4fa83b71c261d9c130826313de446c1ed8a3b09611de661580f70b0908860a3865d04423d5c00681470396214a3a2cf570ef11976016802b09aa28ec2af4221801a051c0e58a0b13de002c1d988a31e321204456856304420c148474221844219e432e88fe844300940b281790ee60a444d28bd50e8a33bc1108f5f04962c82451ca0b0016003451588a3060a08c2451c147141600344f7800b114628ac461865b090a158c47fc791060e0b0c72748c3828e282c006800b0cd22fec4f88423091a116c3c648a3801a282c0a3800b1456072c33086e3134a1d164a18f5f15a1072e50587131c6e43c20a3c00d028e3c5c4088147039616147ab874510a726943bccc0713450c2e185890e8e8b003413bcb3d1b1600ba0e5c1471e2e00343a287790cee1dcc41b83d113de002c3b385ad0e4a32fc5038137015e0b3413b81ca906f199433082170e491de63bc83e1072a13542af4779895e051c3a286d91e2e00343ac84d51d9e) (ReplayFast.packedGroup 6 0xae473b8e290441023611281970012003403f80e9034200b4015861d011a19e484c86d9046604dc0a68e0f06a208c20a6c423093904de006807f01d200ac0168197044a08cc30e81a1011a1b6400490990cee19e41308351026e06f457a814d0586158c24084850cd106f613082cd059e06f4057855d093a007a09bc13717f508ce71483511c250236112819704c20024006807f01d20684016802b0c3a009415c817902860d4416a8bfb0aaa1b6404683b3026e1274707413795aa0b5c7ab8fad13460e6409b408d8a720f5424f87771cf2023431042259186065a0f5c3df1d4906e624f865c832f003407489f900fe068430e81970db2010c289902c832f01fc00680e913f200b401282b90abe159c2c580b700160f6c1cf866108fe05fc1db8539082a065c3bb41a18eba10c438988a513f238a42af40e980fe0034074819b8cea300a0a3c1c10d9e1aba074c07f001a03a40a38009044a133c0cd8a79034219dc1f081eb005e3e3c7468af5037107ae1308009000a00a419f87250971068641b87710a720f820cdc225099e051c130800901d200340cd867707c206840dc8f8f005202d439282d3028619a20dcc261027604f41198668834308942678147001200340cd867707c203a403f861d0cf2098400281b91f1e00a439284b9064a268c0d08e0f0a7a162c3d041b985ae08942678147001200340cd867707c201fc30e80e90db23eb47ab866b000a04ec0f586691c521b8c4838759091e268c3c088d911a22da4526872f136e275c0dc419b828e0984074800d033609dc7c78029016a1c9416981430cc509de130813b027a198c119c9070599066e112800d00fe133c0a3800901d220dc1f085390eee1874152826103362bd47c780290e4a16b419289a303430e641b3419b84c205e47608725041a316c483819b03410896461814683730e643cd414793f201fc30e80e9001a051c36c8679212e023c0b0800b044a2f3481e82fb005e02d40dc422580fe187400680e9011e002c0a38679212e058436c8fad1eae19ac1128767134606e405a82cb005e08cc2b48e290efe07c446e821d0f8209dc4eb891d1292240c14b8da684ef1dfc46c8b6907321cc2119cecf0abe07c41ca82328373023c0058679212e058430e86d90ace15841ca8e290c9a06e481b82d0844b01fc30e800d212e03a47d68f570cf219ac16b8767143e15a44d1878311b22da41cc836720b6275a0a3c0e900fe187400689f9106e023c0058277072a38a41da8567044a01fc30e86d9001a198c1068e29037227e484b814703e205841558a36828f00a40a34225837200a484b820902f61b640b081f1028f29ac3b3413786ce275c7d78bdc81d300340748005001204dc33b8529099e0f8430a800d00fe03a409b8529099e19dc33c861d028e07241308009000a02d41698d410cb60bdc0a684a50602435209bc00d00fe187407481470392098409b84cf0aae0cfc05a82d3044a1b8c1b784a51d6a383a1b7c00d0aae03fc08483250012001417b8bf713460d9e48b8943134a257447e42f781fe04240068343002a14f45a59125012508960e482610c3a051c2ab80b51699051e59e85c6826f230c074c9f9001a01fc30e80e9173204dc0a38a0b21c200bc4808d8a828f002c219802f0e2a231a09bcb1f215501fe00681470b0601fc3b0863b0c6e204405b8a0b011e159c1d8802d0846246a047c0b7079a282a03fc00d028e19d409b8745000a00241308adb00fe00ac3848ac7004a2b2c33081790276050c78c801506a201dc553874f06de0dac1b3808f05a501fe00681470cea1d1456d82610012160c09b8325055a155c19f80b5082e12cc267807f05ee0f841cd858f1c1e0c04252843b094608fc112865f0e95089616b82670256198c37182248b1f098484682d287370a8c6d042f784ce09840958675055a198451586650dc6050c16982d71c1e10ec112c9a50f36239447188e911d621cc469888f0f821efc7ba8999130225c4482894b19da180c6fb84ff052e0d74034821f044a0bdc3e483c50f6101fe3a28137028e160c130800d0cea155c19f8417099e12cc07f8109016a01fc004832507360b4c0a186650cc60ee41f086e317ee26944c8879b11c6234c2c786030d9219c2301c9e912e1163e4d287790d92163c49d439b98660e6c1afc01b186101fe3a28261028e160c0068675026e0c9403f86ff13c2072462b875d0cc60ee435780af0aae05940bc86b705a60cfc37a82d70966133c4d28fef13920c2c4b985151a660a444f4877f0752235c46e88250f82271c2e0860306be24f24f4c9990a2e26024b9c9731ebe0ea24b9c973130127267f79047139226644b8851712e527263c083a911ae20942e089c7928237e448a49739eea247c4a584ff162e37e24aecdab0f3510064a1840113211d1600681470cea27e43a28709057219842b383db1f991d160a38583026e003433a8557067e042405a9097082e159c2b0824904c615a4005839514c20db618e89a4828f00340a3802d06da1d8431c863b0c6e002c05b8a0b0ace114c3a283b1123716cc0e680e51c5d1d160a3836d0ec2003431d8639001602dc2b38a0b08a618dc016802b026e27c47178c1918020d421b6c147001a0db43a2891b099e1d744514947855222f23aec4310eb9246e1b688c384c23dac00648ad9fde)) (q (ReplayFast.packedGroup 6 0x65603f808f0bd20234057800d021a072c2ec802b0b6a06540f583b907c20e5463583b1066a1ab4371819683d701fc04785d90bd206547e8808d021a02d40578bf3001a072c4e88fef021616d433086e312d20694005826305ce012460f86a900960b5c6358569041a06744c1899b136e07ac4b0420d936a26044af899903d72c044338b24834b10cc1cf8b6b18d506765a28798832f3f444d287990ff623920cac00d128e0232057c07f011e17a4006810d016a02340e589d11fde1764429408f80fe003404780af09aa135c267819500161d742fd41958ab2133c26a8765001a17540f589f882fb077c16940af811a023c673807f001a0884057875d005d02be006807f011a023c67380af044200bc67382210cf204ee0bf909a815f03dc110802e811f023403f800d011e072c73a833d0aa200bc11784b1090e367407b408f80fe0034047876509aa135c2678559001607ac2ea88a2811f0034294800d011e1b640218fad0cee19e4046807f015e26944d1813b13de002c05b88a30bca00bc40382d7029b10243df413b800e144c017813b1e5a17ea057c00d011e19e484b81610db219dc046807f0ba61754017833d207a02bc00583e118460b9a057ce29011a003403f85d5005e0cf404786d900863eb433585b502760e542b280af003e118c30c876714d60dec4d0821d133e2fe44d2413b867a308c1cf855b084e1532047c07f001a03dc0178557011e04ec3b290548277003403f80f70aae00bc04782e7026e0d640469097027600241308f8f02fa0b5416685510ab63c1c36c8af5054e06941fc83430766174c25784628277003403f80f70aae00bc04782e7026e0d64046800b032e0e5409d837b0c2e1dc209dc08d1e0e162c2b282c10ecd023603f85b5001a023433a858301ee04ec004826115b600bc2ec85e9016a043460f82d517e616b416b81430dc619941dc814d096626943cc88e311a61efc3018778829b425c619835f15f104ee006807f011a19d407b85830b6a27e484b813b0dfe27840a3866307723d2c0b280af029a17642f4820d001610cc1e88c6b0d5a3f442b486b7032a260c634894d124226e427f8c0b0f1106561858fef033a2394471882511a61dfc0ca419d9fde0674469877f155e252a0cec823155e06544a08e51127905362ab814d005d04ee006808d13f2425c2c1807f027600a42ec80b5041a002c0ce839518d60ec461981cd1b0d0676006807f011a04ec2c1867513f2425c2ec85b50cc219943718165134a1e6447288e3104a234c0ca8fb70f7d065648f8e65129504ee33a80f70aae04ec005802f011e0b9a09dc67501ee001c01781970e1604dc5f340f7890e122c330408d80fe0034046819501ee00241308f6b17ca15640f58029021a2fcc39285ad1aea12e207bc19513ee003409d8195011a01fc84b87670492067401485d90bd202d4086800b01ee1c941168d9d072a31ac2b4836c81ef03dc53f422d827601fc046819d0bd21764006819500161d9c12490970b6a20dc1dc83d1072a3f446358569063a260c634899b136e32744b0419d801a01fc0ca8767033a002c01782330bf63cb472f8c23045a286c16889f5046227c2116c00d032a15442ad822d073e117c46442338b1a2bfc4f88a6b0463109c2b2419d8016065c1ac858d072a2bfc53585648277023403f800d02761d9426a84cf0ab206740f58029021a0b545f981430e4a35da0f5c02f03860b542ab82190cee0f8462c419d93f204ee0068529001a425c046807f027606740f58221005e02d4106800b086631ac2c286ad00861964455422591a2293477d419d801a023403f81eb033a08866c58715038e1ad42ad843313f61ca20f5d0bb00fd03a60748780832f17ec7968358827704ec046807f001a065c0f585fb06b2155c7a68f2c83d7065c09d909700fe02d4086820d001610cc635858518661ab416786e3001a1dc428a8773086631ac2b485e90b6a0c2c0f583b907a20aac56a8b0d096a10020f5c00d03d630f2106c10b021a14120f5c5e9086622ac635845d046e0eda0decfb70f05065e09d808d00fe003441b81970052310c047855705ce3cb20cbd0971fde023403f85b5005e02d408689a51dc6238c4698197037327bc0d0c7bb05a9065e7d68395134631ac2b4877e82770034046807f0bb2155c0ce813b029b1c540e386b505ce332a09dc00d011a01fc2ec855706b2425c7f7802f011e0b9c005838f072a04dc5be81610db23eb403f85b501d2268c3bf8fab0ad20b5c2b281f1015e007c5ec8462826f0834104866281d3234452690b0811f083c1098662811b01fc006802d2136121c24586610cf202347318766811b00b4015876513f2156471e407f801a01fc30e808d0ec218e431d8637026e19d4074813b011e002a09dc00b0e1208ec78b40e98c6e18ec31c876102761874074413780fe003404686370c7618e43b0813714f204ec00681eb0016282c56b81b9002a0cda09bc00d011a18dc3b081370277023c408413780fe1874006808d0c7618e4074c02b005a002c1a88f16811b01fc00680e9011a19d438484a10e9e1d1c0f483e4811b003403f80e9034200ac30e8197044a133c0468a79026e049e33b8015024d04de1308009001a00943b987710276050c29c83b30db204dc1b2836b03e20b4c71480af029a007a09bc0250276) (ReplayFast.packedGroup 6 0x217c264806f0c6e1c4404781290bd617b401e802f1e66308c0a086ae82531c4431b8f39039e349c1f0851f0cc23b1c10a8d9c807b01bc0478039099227fc38886370bd617b4462818509ee40bc01e8cca811f00e426489ff080a130413181290016280c32a406f8072217c04781f1011e01bc110803909920c2c09f82791ed2001c00486390ece30f41518264827f01bc185808f1a5600e442f85eb0bda3ccc0fc9083005e1c7417b408f807204fc545806f1a5600e4264830b048a02dc7b48639011e0ed2122c06f0616132401c85291a5617ac2f68f3303f2389c122430b8086353c36c42459e3a0d620fcc5910b26388c36c804306b104fe01c806f1a5608843b784e904621cd47138f3310220d62037c03910be01bc09f81f18cea1c1c17b8770827f01bc110803910be132429b8cc709e213d436c8ef903f20aac02b831b063a3dac0a4813f03e20914016802903090bde11887a70f5217b41a5821505ee155a170c6790ee10886170803915ce0c2c3b98ba504410c2e26482e100721dd427485290616148211acad5046a23645b48b0b11f9073e38d81ce867b1c743d343378c720f8218ec265001618e43b3406f80de0c2e01c812714050bde3338639196d0b861c3803910be132429b82e11b4623542f680151aca3862037c039016e08c403742e78cf21dca170c3870072217c264853703f234cc6d18cc709e213d47d680151fc215a402582f722061eb437189a305ce0b844a442e792860b9c45888d30f123ff217bc0db1c310b9e56a905a85c32474161c2ed16910ae6176878904960a4c6904279871e3da2094c4c9025109de449853a825317ac38b843121ba159c31e8fcc81b704a406d80df09e508ee005805709e907e629b84c91c2e018415290db0a6e0a944de80430eed021e29984e68073058401c808706ee107c0c58a010f4d062e38b8a18810f217c0c58087174a37d483e8854831708ec01c81f90316097e152884e847732c42f391150f4d07e63d587a91b9617b426e418b90be10b41f380870072217c26486810ee2062c3d38d270e323da41a58e911b3607e408284eb1bd9062e26485f710be17b43d2834b0422062c11d82479a560504358423b91563d14005418b9df2153c46284eb0d621d8c0f69116810f062c01c8ab70bae371438087a91ef6217c26480870422082c40e86cf1df2050411bc53709e105066958e210d6900e642f84c9007200b42f58f7b0f561e9c242855f0ace3be411b82c7057a0b243b3814102c314dc6c04141a24e1b6412281f102823c3c0b04237807217ac42f8f7b0f85086e4498dbe807300e410d8723048e1e9a10dc18b0a6e1dc45d08039048e0b820cfc34b0f4a04142b38ae5000e00241ce8b72810f1e9c3d485ed069500e6043885f00722e846e28bbf0e1e3cbc876820b07e619f47b2819f0a6e2afc4218fe10ad2086a11ad1050f09086e7b290770436235a0cfc19f1355021e26485890562175c7d3403990be132404387a9068e2e9429b8d810eea2afc11a82911d3237d40258e6d10aa13c42b4803920264182043c85f0432084c3d585e70a6e021c08acd4f198d021e29b823500ae1dd40438abf0ee2360426482370ece1a0436c8fe1008613c42c88551095a1044627800904ca045416842379c661b6434080430a6a104400e84ac846b1dc42648d01044213d2119c5330db508c62f58a92845b083401740398ed600e2110c6d9008508362f68e0083d703dc15c85668373097c3b341a59eae3b245cd419598ce24ca074c07f0e6a03a20c2c009005e0f8438e8c58829b0a9445e40e980fe03a42f5800d005e049e38e8bb681d3003403f80b7152600ba05bc3471d7902be7d7835c811f1c6c1ed8660811b2a4c50c407f801a01fc04686390c7618dc04780b5021a065a047c00d011e19d427e80af011e160c0068675011a18dc31d86390ec61d8403f8811016e06e4016870b1886201c07481270cce2a340ca41278a12141c02482790eed03a61af8c331fad02be006808f0cea01fc07480af1fa503a6006807f011e19d45ec85d5030a03a401782e7040e2b4a074c00d10220232047c12701d2003404686370ec601fc04786790cee06942f28811016e00bc19e880703960b5c7d689a5029a268a0d2c00d011e19e409380e9011a18dc31d863900fe310c00589a7154e22b456682ff183238ba047c00d011a18dc31d863900fe06942f2808f0a0e1dc20d2c12701d20034046863b00fe17ec62184870916199c53c817e824f03a4006807f0ba629e409381a481d307ac074820c843b209441a420d801a19dc04686790c6e01fc2da820c81d301fc2ea800d011a1d8c40880b7005e201c03f800d011a18dc2da82d7043a3d5c7d680e9134508762c689f11442389a0f5c00d011a18dc03f85b5034a07ac24385fb07ae141c3bb82ab041b26941cc8ad1128507ae006808d0c6e18ec31c876300fe023c016800b016e06e61a881a0834b003404686370c7618e403f85d30baa376c1f0808f811e2a344838666811f023c01786670016065610782e6811f08bc10982e700150236006808d032a023a0cbc0290371065633a84fc815f1c2c11a8ad3181a1864863408f80fe023c05a810d015e2fcc4fc807f011e043405a80af17e6003404681cb0bb2065433b876704c6002c21981a518d619641d883350d59))) (q (q (ReplayFast.packedGroup 6 0x23a2256c681196112a67be8e811c051296716846c894714bc6a5449f8952007411f449d934a00e44c3448f803216ba240cc41119d11fe16b819c88eb1d8426a84d7001605e464544639c9a261a0bec25b1c0e0c143c78a831fea03640be44498cea2af2221c5c11532291c689441198d200e4132c41104ca258a21bc81f19ea410a20fcdc11345105e3cd8799082b15fc198893e882309945ef4401929615cc49d4137826e2b4a1fdc67d149d0fe65e98e85059d0fc62ce8244843b2abc198821d11c907d641c8a4d107a20946248cbb03e90f9e4e790430f350f9648a8941066220d21efc261086d0f5e3c886d3178d0f364b489870ad626421e2c3ff131a26642b58970825b176c09643b78f1e1e341838bc6876b18cc36343b3849e1b1c31a887c87630bb4506438787321a921a1c7630eca0e7a143c5f5007217ea139c4610b5508c6132823109c9099625b84b512e908c61ff856b131901de0038076845b1e3422d86288137132c266406380c60a9429b8ef50135064614b817103222ca20f8c30f0f1d05de3c7878d0b423552013c177100620143d98027097e16fc1e284fe833f0bb41158db506b90656176876b06622db406588dd103620943e0826d1b523622032c7170e220f8a01cc19500ca175c01c800d04620cf4116419583e201946c7803901d2175c006826504e61e9c371832504623bb442c8b79050e3d5c7d6819f0ec2135426b87730ee20a4429c822107c22b543328165128638e41a188d7104a06520cfc065007203a42eb800d1dda07c46c7833d1ace1e9c1188ae506b2002431c866502fe2c0c0cf41f180ca00e42eb800d16f207c44d04343990223f20f8c03900ca003477680e90bae21645bc87a70dc619ac33c8f571f5a07c4458905a84e700e4074892c84cb01942eb8039001a03a477688591345083669e8f3a83f31afc36087cc83e71b0c6cc41858816305a0acc515109a3f42032c185007200345c58185076a019413987aa80cb00e40068ce1007203a403283b5041a06143d5800d0f4e1c1c7d689430dc604140158f5702b215a483f856109aa135c0f88969068622c456a81f882b300e400681850f4e1c1c03283b50dc603a4106802b1eae07cc26a84d706862b540ac41f3807203a41da81850f5604142b08065041a0ec47748567083200ac5728009001a1e9c3838fad0dc607cc0cf83b702be08d633c8b0283f307e4585857b11f505664a18fad03e222c40fc82351341019601c800d030a1e9c3d58711076a09cc1da83b3007200340c287a70e222a4c3d58b79079a1d9426a84d7001609942cb8159170e12b4770806482b327d418a815880cb00e400681850f4e1c443d583b516f208341e684d709aa002c1d98a2b01d224b44a180150ec203fc084832504f21664032809101261dbc332816513423ebc1c38916879b06143d583b5020a08341d98039001a1e9c38886e315262de407481f317a2400c0cf85670ad227d452b84191d160c543c786b71dc20ede4b4894313220a9455e82850cd619e402583b70ea626844cf895711fa1a5444f8dbe876f3f444d0897912ae23f4580886b1b7d0ed601c800d030a2a4c0f9802e876700e40c287ab001a1e9c3888a2f04e604141ac8a9309aa33841f042658f1a1e441328f908437086c594439b816a2b92094c8d3105e43e4094433587620cd47904273899e0424082835904e50dde0a1817e842b1f343e487b7042a01a4406436f8dd63212113c6bd044e1cc210ac7d50f6201a423a40258c7605e401241f3830a00e419e800c831f170c6c941858bd617b40178039030a00346ec8039001a18dc38c85ed0bd6179c10a82110aae147c35a86771d35061601c81851bfe00320c2c5eb00720614387800d1e5e19d410a820b1516199c1f983fb15a506164d085e70bd600e4006818f030a03a40a6818512d224b45cd866b0b6a31fc1f8871d06ed06160c28ad4831f26844cf836f007203a400685eb0bce063c0f9814d1fa107ce01c800d0bce17ac074836f031e16d40a6871d03e60614496897912860e6c3ab8f571322255c47e8faf064e0ecc5778dbf0d6e1a243c782d714950ece14b88b31176209443987c105160a246928d1315c601a40b483bf13890e6e4c8895711fa3ebc14b832704a20e6c41e888b11661be45928aef1b7e38c44d1439b896a209443987dd0512344c3158ac4831f0fc45cd871d0b6a063c33b892d18fe0dde74c894312f20c9c25a83770c56198c48b8faf02ca0e1e16c852c86ef0c9c4ad8b0f0ebe0ee44158ac30ccd063e5cd818512f2255c4a18e99125a0ddc48b899111fa3ebc16c829309320c9c6bf8a4b151220fc346869316d2063a1bbc4b5125a245c47e832722410dbe01c8968830b19e40c2436d9b9a25ba13cc79104f21e321b3c99312ce25546ac897686b30d642b34365951a155c685866886b312041ca8ae4866f1a545138faa863b052c3b3431b8892110c30441ff9a6207fc75b42f7802a0242094c129123d070e130802f03862864166427997aa3532132c1ef0db909166a88790816702cc5724221902226fc00541f9936a2414585894a83e33eb446990fb1345073e5788990830b1c740bd8663066e199a09fc9391afe23ca094c9351fb2252a01ec6390a2600ba01cc03d0a66213401c403d807a179c047ca3300df2614786403d8072) (ReplayFast.packedGroup 6 0x5345cd40538f2209cc3c7400f92d217ec4bc851907d62e6c028872b0eaa003c4d28039130e014c4c88469079a12646bc8609133a222c444888d046a21cc43d8b6911fa2b5427f8545077210640b3894317261c8c35b86e30d0e2c644cf41679eae2e6c09e80510e561c6c0f886d30aad014e89b8b9a801f0fac5cd8f57027a014439587970536059c4c3800f00a624240d28177046a16d44cf86b715aa3ebc5fc40539eae25a40b38b9b027a0a6c65e894300a217ec4bc87550a32014c49689911ebe126454c84af11ca238c47388e911d615e42be8873105e2da444787c11a4a18440898d1f03560b6c1ab87cb0de6181a0d5c757056a0acc67c80a70fda1fbc3db81ab0f71059e4b48b9b1eae04f414d8cbd00a217ec4bc87550a32014c1f585410b9213346e9899d11ca238c47488eb10e621ec450888f1a4a059c4c883cd1b19059e3e08b9b1eae04f465e8943125a0144395823511fa2b547d7816705ae35fa0b3cf57173604f449680510e561d54289899f19ba12540d68bf90d6e1e542b4854715c2028404f88910f96059c102429b92d217ec4bc851917363d5c0288601130e1724266899d05362a1c29e896911fa3d5c5cd830f06aa01444bc87550a32014c4c88e9506de33244cf4601861e1e5c0078acd15fe339c14d86b71322267c38e88fc895f12bc68741b5836a22422fdcb2d173505160a285fa86df126433985191cd6239447388e910e62da44478cd506de1844684860089c716dc6bc43f59c161512028c9a117360fd4394852b00a107f614f816f861e1e3c1878a830dae1d0c5dd8c3880a325a47ab8b9b113223f4392899112ae14740fe83cd027a24b44c3876d0eaa1d4c4bc8469054a2af4573866b133a43fc71583c310e221d4528887b142215dc2a28ccd0c9e0284051847302de1f5465587df070a01442714729957e2e6a392cf571de62e6a2f1c78d193e1e3a0d6c7530d7a06b434b405980b2002a2f0c5e10bc514d651f8c170a4e17740c285f5152a14d2391c6731b7d1c7673588df19651c6e01c8f57173644dc258470b8f561ea488c870989160a1a382c6c3112109061bc837f04160902381cdbf11be2d9237cc6791041178e2f1802e88db1d4c2368b1b1bdd1bd63a988fe8d931ca4403814913d91a961f08f19152d1a4e2438be08b5315cc4c3430d8d960c344d1434d84b60b4a186c7010dfe1b2c60e869d0e0a1c0c017830d01fe043408287390d3e2674349834d05a61d942b387730ee214f429b808b0b52039a349c0ff0e7a0c9419f837f0d263a6449686a511ae20941488a09054e23f2352c6b71cce245a349c73d01fe37a2346c2511aa6319a186c0ff021a1b8c4808f910e760b5c3468303061a0d32346cfe1064a26444d18af318491a2e3b086af090a1aca344c76109a2133c22ac6af0d6a115421a418383062aba338c7a70f522efc811465d88ba13d232dc05f01ca13ca32ac9f10b4a381a0eac53f002619fc7c38bf7000e3a1c01583e903a91946445888910d2234c20f8e731b8519364d088e9111e1876593895688cf25d4233861d12a118ce16982cd020a0d4230eca8f0c31185e49c8d791289119e49e8e4d13050ebe1d78609014a119c43045d7905a25a42eb856905ce31fc6c189910c2e255a30ccb2712fd185e4bc89a11af2267230ac82310e23f0450a42e785560b9a301c2610bf713647b545ed952a17b22faca95143217b63d58f09177917ae4a7896512ce258c1328fd11b1a2d4453d45e98e3231922f3c8b50c11175e0748d8308d1171e78388ca8b8716ec75745bf85fe39d4600828d0da23022118c87310d209947e883670462417a2d6ca9b1b8116ae0e490d08b3f15bc6a48bf48b1f18bc656413b827600ba2c5c1ed02bd155e31b87110aae147a2c3c8b50e6516162dd89668b07269465a89908ac70cfc166419983320dfa2afc10d17510a6e33c829b0ee5055e0ab809a815702ac2b2455d9e0e0cfc1bd42558c6e161a064c5bb182a080c06440f584a609543db841d01e9156e6e98a471ba915664a68039127d155e53286b48803252c49d8401096e35246db42038f32080c3ce45558cea19e40114549893215bc76d453b805e178473f4535a2163baa289c7910b463322250c6b113d61d341ce84a1086914267248bc70d961e3c0f0858d0e0236142844361904a0d82284c78d0d5e1ac42d0863d0869141e21687a909161eaa22fc45f09e10c1627884f308be26ea09ec3050f22141c09e80390b2601fa283c3050f1e1e44230825b000a141c664801f16c200ec75c45078032038c6f0413d860a1e3c3c8846104b637940f1801f20f6038c09e8de08a0b16ec68741858bba0612275c3150f1d0f5e1db89f307ad13a60b8879b011223943ad89b089cf2e5432844dd9baa172464c44cd897a17245b143b18ed60cc4149824b076113066e3859d03de1e3225fc2a315cd12e627a845d1761127e1f9849f1e4512c654e81f108972f5413943b58d7a1cda1d9cee518c109a62cf8664802f2404072863d08ba0e44100801e8003234c52884b71b861dfc27081db019a112c3e487b9002e1f8c42588a909620004028826907660ed443e400180020e9a258ca51096e1384225887b07461b1c1d98051006a00cc43e868b0a910ece52884e1089633dc1d987b088e3000401985490aee11c421044af9942)) (q (ReplayFast.packedGroup 6 0x3d9443e88231b12269203ec643030a131c26784d100fa14441f1847b005a1224313861f024616c400e8461214901f603e86230ad2269415a89a2830b13446c285dd030a0f8c01780730a2103e639580230c862eb44c8406d8dda12ea032c5dd1d020194775807d0a21011e321890b11da2484678833109d1008e01186f91339008e64a899100da016c4d088fd008e008c4a1404794e2016c29a86808047245c29587750522131c267805b001e2694198802301f20b5c3c88bc7008e24b207cc22b06ba24b441c83d7149a1f144cf406d9322325448b88fd06220b6c0d58943098e268c198822b052a092c00784fb05da36ac6d384770f3620f440d882504de03e4036804d12d106ae14a8357035626921abc4c7099e25ac4a289ab1e8626b40cf85dd064a1eaa188c19b13390b6e26384cf131625244b789a9136a06ac2b982b5136d06ae0cd852b0ee2177451b81ab152a01f477542b58496065614c819485430ffc2d68b6c853703fc77541fd889609e20f3cb3f1b85078647d89951ec2265a0e2c4d3038a1a220bec27908960f6a0b7cdd9171604342838286824b0f0c6ad8a7a80b7049433d895700b605bc092867d0cf600540f3809703c20a840be82b50cea23f44968943041225e423489a5078614247b2910e80b7016c0f8c85f12d1079e263835682fb320c092416f92d2016e14d81250cea19f433584db001e016c0b7817d03ce31e41888e991eca0b6c44a899d226642ca0f3c17d02de0ad42c181e682fb049402d867d03f905be02d81250cfa0aa40b7805b092207c4017817d142d07c6092805b04c60d1439c87ab03e205f62da81e680b70dbc1fe81250cfa016c63c817d03c216d4189c7ab142e0d2410b405b872e0dbc26d800f0626016a1edc78f1786178a02dc3fd0536049433a866b03c23a642da87a7156e1b8c7b2897900b62672189c36f07fa136c14d82b5024a19ec33a867d226e11a41894397894e04921b8c3270d190dbe1b7813d056a049433a867d134a26744968987128643dc41288e51c9a3bcc4c8436f856a07844c3836f0afe26921b7c1250cea26744a181250cd619f433a82b503c216d426d800f0536245c5af88fd0b06269414a817118f2149c1988ed3040a24b44cf883105b21a3472482b30c56168c0d48edf0e7e3bfc08f862685370ad414d814886d716144b2436191f212dc47a429b89660ad45398357053625e21abc537024a2cb43ba81e10b6a28cc436807b09e613d42d28d0a85b73d9443e41e783c20ad4092867b0cea19f4335891716be23f44ab899d02e20a540f389a507fa29cc4bc826512d214641e18d5909ce21e43718b3a83cf049433a899d0cfa23f414a817103ce0a241928333051a24b20f3c1250cd619d44ce867d11fa05c414a81e713220ad44c3867b12ae20a440a8d2319c9079e63c8311125a267c1998c6714262baa0f0c2b5024a19d433e866b05b60ff448b88fd1286261c4ce89a502e23b4c1988df9133e209472486cb11ca1e3c72687a301ca26443718bc70b4207840f384a085b7049433d895705b60a8415a81250cea19f447e892d12f2250c4c3899d21ee0f0c414910f102a3d946918e490b3a264216dc969024a19ec4ab82db1c0e15a4092867b18f23f4400786750cfa19ac48b8b5f11fa25e44a1899d22020a541e1887110ea21e44fe8a511032215c508882b009e33f46dd81811ac61f32189c969125a25e44ab899d0a3243dc58b8a7a85b7049433a867b0cfa25a44ab89790a3223f449689432202267458b8b9c856b049433a8ba100190a8632a8adc853712f44c34149930e12dc4b441258ee214fc5cf8771105a049454181490f220c4c5548e070d960a6c29e852b0822269474c800f0a0e085c13187071eca1f4c508818085370524554882d173e1e5c3b88e070a7a3432139c991153225e2134cc8f1021081e2f087aa8293049436b86cb15b22f240a4873d040e0ff43d487a704c61dcc1b5820b050e08fc2eb8506840f20b409286cb0dae2b644fa8bb51792081c55e8b5f0ee2263c7b28265001e21f443885150a7e4402103c1250d961b5c56c8bc902922a0c5738449055208fc10582071be634320a4c82d0291098e3d4810d0f4d05267ac8148842f00bc143870f0f4d05261318273042e2af43b981250dae1b2c56c890115060aa41f9870f005e0ff45e4891713ea092c4b48797082205243d5834908d209a20a4c5b5021a05241344273985e285a134cf65001e21f4411887112f2312c6ac899c829303646f982cf02920732131c1250d96085c7b28abd0ee2145436b8bc9001e27d456c8bcb0a56263c48b824b216908f608687a8842f2af40928a8301be036436b8bc913ea1b2c56c87710a2a1dcc2958ce10102099411e87630eca085c294826302ce002c1dc83db07e61b8c3838a29131e17cc0878325134a29244bc423d847a002431c8767072e059a11ec6a5047a1d8431d8b15001508f63b384d902cd085e3b18f3f0d4a322c33082171cc508262bf8986840b0d844ce41258f1a1e3c0728771024a007c0f387510c3614fc59941258ee6039400e81250b42169422c83710c96175c44c8318835b085c1048748835717743d386590a210696318887d0266193a0b3c2690cc10176150805c80a3363445a8722801f2e6c0b38051001e255c3958177847a3c3a0b3c00f12ae) (q (ReplayFast.packedGroup 6 0x117468585af0bba21b2092c129006a26744cf8c370fc2003c00681491a7a04941fd8b5e825304a401a8c3706e6135a094c895104626747b282a905560a944a180752166245c3719133166e37e201ac99d1eca267c35f86c10a2a14f429585370a7e26447aa8979001e25a4006895709aa12d41e18987097e13444fe887110ea00d4528887b14222c242a281290d0e04cc32944d789ae19ac5ff807489af1f844b4800d130e15cc0a4899d1eca267c3ba85150a7a14ac29f8469097e25e44ab88711faa21ec3438544824b1f840068149133a3d9447e81710eea145429e852b0a7e11a44bc895700ea0492012c039001a112407480251f3113562e081ab08d113467e88265001e13363fc8815097f11a488044bb91fa0a5c4a144a5894a25e2081c4bb0206001225dc0410206001a253c52f1515115e0a680968897115c22544a18ce62e4a24ac533109912462b584e288eb1bb423a447b8a6e1dea037c5dd00de298a23bc5370eed11d614c824b06622002000ca510002370222cce67194e0b92225c4ab08f6176c436444381361d9a19bc683066d108e3cb8ab48463003c11844118f2e409a1ffc05b0e150ff602d853487e719b44ea43e7801e3ffa0cfc299033d0b0e3b582c287c7003c390436d89a20db20f9c76903e5065e0588196838b27e429041bf8992071205dc0bb037d0f4e3b5904a872f1c4458c40bb8aa627e2056cce70109002e056800a80af015c0054045808a002a01fc03f001500ee01d800a800f001c05d4005800a02ea06ec66d1a6d034e06e80d30b550dbe4bd866f11ed0db6632850a862b2f6c577431195e22c2c49c42db91f637244a0428f80be14dc0494285930225ec49488f7170624f2117c22f06920d1c29d4273827e2492117c7ab0f521c642f042218b762622106c37f06f2082c78d41eb878612f43168d3d09bd071602f859509e506fe26585a517921b4c81f81bf0d1610d204bc015165a025a0bdcd2b02f506e62b785c282f723346f886ac8253151c2a280c1070a276a08fc5a7060e27cc5e4878c81df18dc3888dd91dda2e2c0b78263068e04ec14384831459038e31b87111efa147c35a866102863672038c8110cae01c205cc0611af502ce5c68fbc80ff00f4012404992160cc4490403d8a6e0b82012c00d055622f400680ef004a19e4016817b1d82199c31c86f907c1009605980b90556003433c803900fe003c042802f02ba047c25f8e99004a16d407b85e50c56269462488e511c61f7446990f92029009601c807f001a19e415580b9016600bc0ae811f097e3a6401289f9086e03bc0428e89007a002c0dc87630df204a404e85670ac20d6421186670b660594071820d009223940338825051d04a64d284370252238c13941b980722b1c33081eb1fa20ee404e81b882bb0aac0ae40b3855600340ae8039001a071405c82ab0cf201fc0078085023e12fc4d280b30b6a24da106c9a5086e09ca0dcc437025221c41e94129801e04a2059c475005602cc4088ba7044103be05c803900fe021437180ef17d206e20e2c4cf0a5601cc6eb41b9801e269449783e682bb14f46d1411f807202143da88a28173003437c808504f6003433c8a41017103be07780851f5a00e403f800f134626944a183991d4e24b2077ca79001902ce26b8007005602ca05cc039114502160e285970b1a27d408f800d007201fc1b780b9159a1dd452a81e905ce0dfc0428ee71a1902e61b781c513ea047c00680ef062a02e43b18aa1102102e60e289f501de0c5408f800d06de057461d858d05b61d9c0dc8dfd16d602e42958f2d0a16153c1a140b980b6047c0e2858d00720b6c03f80b90072083205cc11f038a27d4077831502ba00e403f859900b600343b38dfd0ad2163416d836f06da0a1411780b91fa210dc33c8837134a0ee4188897908862642117cfd10096016c00785b5188608bc1cb86790cc226941dc831113fa25e21cbcc43045e16d47e8804b001e269473183111dc619a447483b9111e27f44c8861912a10db60778a57038905763b284d509ae0572188cfd11276258c1b6892712ce170425740ef838a163416d805b023e0034321803900fe0c440c389a50072267c4d08e99122e24b421b89430f8a23944128df911c620bc40d800f05b22ce407782b286df07142c682db0072047c03f805b05520aac1528311886e0c421abcb710e450c4600780bf06223e7a0e2c05b023e00e403f81c50a7a1dd455f82a904f1071608f800d05ce00e408f807f001e071454e8f94838b00e416d805b023e01fc0e281aa862324c44958933124623bc49286e70f8a237c39141c5925a2b544d0894313220e640e2895685b7047c006803900fe053463f8d0c841b268449689a512ae2b544a189910732071638188fc835700e44d2418581d2047e29b8114811b02343d540f99cea30041a084610b8d01f663f8bac80cb0b4c40381cc8047325407c802308262682011c0230c8614ac032805b14ed019601180f90a56131c00784cf09a212cc4c8807d123a262c4a4896f136a240c12582930ae60ad40b889b70bba28dc60b87a7064a019410689ae80fb14ac538877511fa250c48b8643030a0a4426384b3049606ac03e8eff0e7e047c521407d8966131c1488643030a092c0d584d100fa0f8c0e280730bbe144203ec5db00f906ae0b88643001e) (ReplayFast.packedGroup 6 0x4042113c589016a176456f421f801218fc0da4207931616ec4cb4153844e0ba40a988b3103609aa0ffcbb30a2e0e84304840f1a250006000887083c3015c27941d3820a00120dbc25b090207244f585aa836b1abc3598485086904660f0899281ef0dbc72b40db99ba046405c40b7805a00a414380b681731b8c05c81b701b60e643d387a9021a0a1c016848701ee199c31d82e702fd05d635c8bf482d3131c2918bb1098613d206dc1b701721b8c1cc87710f4e1ea41318a95178102e60db867712ae036c59680b90dc60e643d487a701b631946ff81230bde19e41318e9904f226840b484c70a4616943ba829100e20d9427a804b122e02e449686e30f520c943d385b5006219ac4c8894305b206d41ae872d02e906d64968085107a20ec40d882f10f6261c13782b3133e1d54037417591fa250c7d782d915de2dc445b4169806202140be40db8cee255c4d0839900621b8c05c82630f4e0a1c33b8679010a036c09e80970962141a06dc0b9010a261c33580b907321b8c3d482630f4e16d433c867700620a1c016846512f212f404289910a36121c00a8325133e23f45af89170dd60a540ba80db01f2217c496800f079a25a486687f90fba21fc15b8865102a364416f83a5031e1f2a06dc295097a146c4a181b505160a246d2806700d205940b489c30cd21ecc3b086390c760eec587800f0a6e036c02b8092836b12f424c851b104e20a45b48815111e0ed40c78d0919521f2a0bac67911fa267c24c86e30c561a148048d9d02ca3b1c14484d9104e217c5b484a1128502e60ba899f134606d44ab80b9073200c47d689a10dd21bac4c8898706aa12642b7885f07c625a446b88db0a3a21a444786090c26107c2de87d6817302e401883988173267c0db8fad0cf206d433589a10172264447e81d315e6268a0e9c9431fc208ac4d18957062a2d7205cc1b7036a19e4335899111fa3eb44d189430456005403183e311b22da4577895680c70a9429b8063017106de4d0899d0dca267a0dac9a1133e19dc372899c82eb00e41cc417389061ad20aec637029337f45f241418eca13c2093c5b70b821562091c7a70f520d1c63240c794262822023c91911da1e5c48e866f008d008e2938abf0a4e17f40118a71018e1dd45d68071024604640938917125a003c2aa41278a4e0edc0c287fd07ae40b41ee850b18e20e7c2ed84388247149c0e9859d010618a42258e08818f325406385271b01031e0188ff90a4e1dd4063811980622692063c0310a4e17f40118a710d0201c408c8fad018d04661488527205a10143b383dd0492142c28785b50ba6177c09d807b1e4a308c6c586b50cd21adc0a0841902ca14945908401127d028e12580a2818f0a444d289171286268c5af80a386621bec4e6409f8c6e40b2023c90b1232256c023406f925a09e42b48ae08063351c018806f040e0f0c3868a1880df0fdc49691370062016c4d18fb71fc2245c4a1829316be00e44c3853d0bfa1dc4545867d133a23f487b8823104a234c40c882f0b1e20f47378dbb05ca3f640978891013e028405185750f661edc3c387f3101e1afc08c81b7043e0d6a018d1370a7a00c44d1877100de003c6e3859d098201f413c83191dda048c02f8bad0c52101c27c407d8b3a371c29e877507e227c427c8083045901be03789a1226e2d7c03e8127045e26744cf871f029101f601c8987018e00c44d1806f226e2d7c4a189170a7a24b41fb850705b201f44cf82790ad221fc2da87ab0f4e086473d834b147e0a6a03ec92d0072261c4a180c7106244dc48b83f71fb2028c050809f05b220f44d082930bfa3bb44ce815d0c5e18c43d987f300fa3ebc08c835a80fb3bb403e415d933a250c89b891700de0a4c1b8814980fa23f2063c06f226e2d7c0638127045e3d943ee40c7904a206c4348031134601bc89b891712860a4c5af853d125a0b64137826d1b0223f487b899d1dda28fc1fe899f04f2255c4bc85690b3a25a4026804f19b6146471f8cfa8063268489b891712860a4c7db8f01029224b41fb80311dda00941d9815d1f5d00c64d08149125a44dc7808917052607fc01c898716be26740d881b50d0601bc063862f0c6205cc40d882504de09b457480310f5d05ce41888d71fb21c144e640c7852607fc346887d0fba1f6c0ba8173107620c446b881713be0acc4e6826f018e06dc3618d1880df00e40378986836b267414989a103fe267c01a8f650dca0cdc22c8f31083a106c0da4149a26e3c0401c898716be049c1178f651f56235c3ee806f829212f4037897884bb097446b437182e20dc2103cbbf040d049e04681270bc112967b2899d2266255c4d284a5132100062b9800089871174711449d977e28d45d543fba2661e6a092c5c10b6e127201ac035004b1df461b83fb096a00941e28c37096a25a433a8abd122e3c045738a8b055204944a144b58a6e2a2a1fdc19b186d0f0e5df85e10f4d07e605a89d0826712f42b78fb509fd04a658e8ac0824b14544cf86bf0d82092c29e852b132225e426a84b505262db46fd88d7104a21cc66d87dd1b4a18d410a4035986e00d41b988fd133a30dc0b88f590efa00d44ce899f02522064092829105520aac15289431f6e23f403a8f01122e2d7c737826f1bc634f40a8804b134a12cc01c8987029212f4261897903f21dc427a84f3017a))))) (q (q (q (ReplayFast.packedGroup 6 0x3c0b08cb10d022bb40f1804501ce250a022c00f011e17c42f78c65010a016c0918347042608044f38bd503860b44166800700890806007878f03b307643c640e78efa016c59683a5001e058447e822b010a261c4cf81e3011e16d406d80e7125a09e42b48201122e1a3c16c8a4a84031d543a9905b18f622ba0f1c00f02b605844d2808500b6036c03780e70ea6261c4c888fd0b76428447288970731056e02d800f0b3a14bc03e8dc70f1a07bc5ea8abf10be0c620a9cd870bf104ee01883ff00b608cc73d8262816b05c405a40bb803a123a038c7550ea6324a037c00f0a6e1dd41ac833f05723f8433a8419001e01c43b18765017601bc4c8859d00fa09e2037c33f057210647f0835900e21d8c3b286790cee19d405d899f01b6003c08a8987128623f478083a501ce1d543a985fd02a61e443c78bc90d6e078c58588b1115e21ec4508a4d0d2e39344d2813b00de16d42db8ef1067a25e41a7834a82771d8c13085f5011a02dc6c3813a82a73f8400782d702a624b46a889f10b4a13c20a9c8fd024f255c4a183571afd02ee00785a7023e196c4e98201063101c615c833f001e3f8408a898705220d6433c88fd1e0219d41d2867701ce01c44bc815b0136132c09580bb0f1a1e4435b8df103de13e402580e113a60c6400f80db12ae01f421d8991133e107448b851b093216dc3ab875512863ebc0288723024e054c2b888b30226209443982148177003c04d8979130e23f478083a51fc215a42ce80bb1322036c4ab80511285056e00787671ed618e40ad80571c4616942794071801e131c038876686b3217c007433f957e0c8e29b800e85c326643b5891485732e7c007426d9afe23f211cc4990bce2bc2119c287005e102c3d541278b0e1842073c0e70cd6003c02d8127039b003c3be83a5039a255c3368227807a26720fcc03908d10736119800e81cf19ac7f08b0301cd049e56a85330ee1039e7f082a50cd6003c3bb853300ea2b9c56a40b59c9a2c746c440ab80be039a045cfcd04d901fe2648029016a02ac00481cd00fe096c0d0810d0ace0e743b3407f839a02140e6808b0156002405a80290992049c2da810d03421d8c29b807f11c6234c0fc826d09e107e67f08569032e268a03fc039134a08e403f8ee30f3205fc33a8a5e824f00a405a81cd03f2022c11380ab001200ac2648adf0ace0d642b48ba3073a268c29b8fe10072065c4688a4d006a269426484f500960b84093839f15620ae448a42e18072269411c8ee305c219d40b341f9899221441ac8f0c839b02ac2648b1f086618f46358ef9038240c40f78d868117047419f80b501162b7c2c8854d06ce406a040c08100f613d2045c323067e07e40558009016a1324080839b18d609b421384f709e20734783854d03ba022c1ba439b82020cfc05a8ef90b2215341b3c1dd0ab90c8e19f80ab016a13242198c6b1a063be40e0854c832f00d43bf40ab816a02ac56f8593203600e44f78bd3067e065c0e0829906023f8416b822702120c942b484c9134a0d3c20290110096268c3c188d1149a1e74093839f05862ac448a40ab832e27bc264810d0216294c0558c6a832f27bc05a802b09920e6c08682d5063a065a055c0b5059e2f4c2158bf30156007a0e6c0090052132477c81cd18d613dc6c3842713e20384783832283ff223c0ff41d790f6234c00783c516ba1dfc3c185470a8a1b1436180c3071211bc65141d5934a263c20888e5104a21cc13283b303ae019c474888f134207547e8905f06ce0ed42b58d8d087a24321dac98914f6254a0eac9a1134a07541d041d78a020f9428b893b0662075a1d9c98f134a25dc4ba897b12c624f44bf89110ad60cc441a847508ce019c47b81d585560752067c911097a244a065c2930196209406743a59342016c4d143a1933a250c47e8475122d05560aa8194873f26041d8891087332ca44ce41279282049c49e437f91d2223c61f42b5922223dc49e82b513010dc6486895f11e60ad449c4195922e2d7c4a188fd032a268a1b7cf27047d0d9669f8453043d08fe3a68f29047d0d8e3d482d506b7041c38443378d6a120c22a4315807212c2174c1030a1d0b96187824109d60dfc0f4824085bf1ea43d38f9b18c90ade17c825b1ae63b34632429b9b2a193a129c25314090a66014863285173b0c463427182aa06f211dc4ff10e626444458d1682b718ec11d415782b6055c734415b80c239a40ad853083530a641b1416d8c7a10cc27690311c5105562d48968825f00c44d089430e0212a409740f180622642053c0a711a603c401889911a36261a097c12f0f4d008601089a501e2234c3be8031078a2d52097c7a9064a043417282870352120c35840f1804206aa053c9a5004300844a1885f11a6029c4b487c71321029e09780a7001a1df41338a410cea19e4078412f8042250a053c98712d2234c1718dc28043008439588d316da20bc1958aa5018a2734226876b049a11ac3e888a70d8e1a0c01a402191a62db4417832b154a03144e6844d05ca1dac126846b10320b8c13880330fa21f243ff88130fd200841498b96804304bc0aa8b6d018a0cac4d083d3192205b441c80210de6293405385430f3d09c63b5826f04e20a6409785fe84db27e40e28cc50ac909ae24985b90c1108be4698b7e845b438c3c640ab93f2039407080ab0866) (ReplayFast.packedGroup 6 0x1dcc0fc81590cd600d4019c23912ad00a64c8808919c20b9c0128b7913420cf4046857b0ed23f7446c88db11ba2da444787c1171600a455e877120ea14ac13981f9164d00a633580f4804b0b9c6708089004a19d43b88ae70a560aa40144025811204346708039130e26443b489a1004a325427e82330cd6121c24180e3006a036c06140259322268408685b505ce33840448039130e12dc2bd84db01fa0ab41a385f5005e05642418ad5128625e411d80330d6e0092019c991011200e44c384b70af61da426d83e30b3e235c46c88d111b60e244348b69108a223c27284e10622151c6fb8033087e02e434183ae81fb26840868039130e24b421682871daa2cb401a80db15aa078a07ac035062103ae2bd81e7164d000e25b857b0ed2370c5a088d711a2236c4348845111e139427085450a8e09ac18d8b2700660e1407583a70006211c3f4885b0faa02d421086eb035e2d6a06ac9790193145c68983cb1b59030e2a4895681832a444ce40b5806603040524089811205244c380c9132226942dd84b70af61da406a88e311d2234c43d888f0efe065c3c185450a8e110434180c303b602d206ac991134a16ec25b857b0ed21e743cc8c47064a1b8c49680d510ca21a442288d70a8a151c3bf81970f06106404e86b701e903564d289910b761e6406a8d1481eb0b5c5a940d5932215ec4d285bb0f323d743418c15040612dc3b4872b12ae267428e8e410b8a13844e183a310ba220421085450b3e21dc36388db03b61e0a064c991134a05244c385bb096e0354044857b0ed2190c064872b01fa235c4688a4d108a151420c8137006a305462381b90f3a080c37e84730d221f6407a87dc826f19d44d2863704f61bfc4f082550d5a1b34644813702fe28b41ad40fd8cea1dfc0cb86b704f61bfc12a8747035a3acc0bf81430d61032606489a50b7608d43cc820301fa26842bd87690f061dfc0ed86f103e6245c60a85810f9503f64d285bb0af6089446d40c9934a16ec25b857b053e112411a879d064a032446888450a8e02744e880fc819326942bd87690efa1e0c3bf81db0b761e744ab851d01920ccc1ac8650846b15ec3264225911e07fe30e89a082bb036c5a181968293136c074892d001a02244c8877d0af61da44ab815d11c623a44698021111e065c48b86370892268459385b503f20cd40a4415d934a136c074892d001a1da43be8c4703f2057448b80bf0aaa20820aec9a501d224b462385b5001a11241c3833502b903560448991134a136c2bd80d5044a261c00680e903fe24b421b88d31532250c4bc8251099e14ac0c68297052623f411a8916844b03544d285bb1df503562bd88e311a607fc06a898683ff1da426d80e91fb903562bd89a50ed2238c46981970d061e0c3bf81db11d2223c43d84b70b7615142a38441018602d64ab8b2719fd02264c889a50af61da426d8367001a261c2dd82f301123a7c4a1408985e626441b389a509b600344c385bb125a089417980b5132231fc1b380890cf6269426d800d130e16ec3be857b0ed2370c16b853f067207fc15a82a501a90ce677d89a485e70d9c4c88c7f1e16022205ac99118fe0d9c5898089934a136c00689870b7615ec3b4825f122e092c4d088fd052a26743768171016a3abc0ce879901121b1436182f311d20ce419d8c6f18ba183a1b3ccd906ea19dc63f8991134a1df426d857b0ed207e41bb836704be18dc7f380e906f20f541e883990f32140c371866308aa071c0bf4399932207e433b857b0ed214fc0ff897886f318dc0b386610cca09840a186e30e262c8c23f856286ef3c2c1bacc7f132226943be857b04be06521b3c76909b6301a1adcc47125909de4c9899711f619bc4ca80db0d7209da150c4db0542261a066c4b70ed22944469887b1c8213843c18b5d074603343e687c90f6e216c2384025872e009208ac9a306b604520c2cd1f06b9045629e8775055200c402d8023180619ac6c089a1226e26945d688fd1f5e250c48b8185125a155469d800f022a08220c2c031134a0f5c1db8185133e1adc1048bf886b700c44d289a300b628fc29c87710eea19fc89b82a9074226820ffc8e503fe23a2094c129088d0ca62998d70841f083c1bb4213852e226c44e881510121f04194402980621c1c5bc802904250b6e419837883c70b6c476890b122a078c64042db814e22c418882da866b03a419a8e3686b3096c496435780de1bd213bc993132e23ec13b8fe8869702344c741f983f23dca188c31115e223ca110c56d040e1bb4110431587b22f8a15bc76109e50a663c78bd500a509f6018885f05ca0c520efc29f0062299c6b982b706b6396206ac25b04fe09f40ef834d05320354002800700a90b9602d829f061e0b9418b80df00a507fe434887303fd0cfe1558476867b1b8c3d340dd912e21cc06e402d868627ba014c02d00520a1a18cc4d90bed0ae6376866d08d9098e6238cbb088d08563a989a1133a3eb44058b2884271e9c24f847d1e45080612d8a2d1c1e3782047c25b0392110a037c06f011d078e3b5856f1d76448c485408f867e3f82037c06f011e070c47e800f0272250c02d89a1023e169c49682d715ed070e0b0800e82b714dc55f40e786562692047c05b00de056c0f1808f07fe0c94007875702c226843f0899f11fa0a444ce80c7818e3bda047c05b00de)) (q (ReplayFast.packedGroup 6 0x26820a4cdef11c6234c4e68916828b03a4301406580ca374a0a1cc2100a504de4f889f314421ab2099c63d0d42002c169412f8ad625a207ec0fd1341031601089a280e302144c384bd09f6228443d83551eca016c06d877d022a04bc0378991133e1a5423486bb0d321af42a58545018a1f243f4807112ae04dc099860518fe3ebc0d488fc826f19bc0e688fc82672ddc1e487cb036607ec05287cf16ea33e2038c51b0cda01c2097c085130e12f47b2906281bb03744c841138012132c2218393046d03f64738b690622264207ac2eb04dd03b631f8e5c81d718bc32387b10e5e125c3e440e39bfe2a4c5dc40d581f60dea066cbed17e6041c06b80048197122c3f585f88187098486c40b98002268a04ac5070275022633e833e80b307245f6835f043d01564a1899d00622694010852f00aa0162032ca471825015601889a50a5e131c149824b066201540c685691b65016602c858900a901664d2833112f21dac4c384bd01950156198876b0762032c02584b309e500864b48001800244dc0008d470002019402c84db000200c44d287690a7a008c01080e9130e09c402a88d1055629346d18209204d008602c8001122e008c29e877d09b600c44d2892d1ff2008415588e31b463124006820880cb14f43be84db006226940cd8373001a055202cc0011bba1df400080310a72097c02c86db1ff1016600081a7000214e436d80010062269426d825f01d2261c02ac5730efa0652012c24b06620a4c0c6400180022cb40124033883234fa012c0331322009400081f900aa24b41338943133a25e41148256806726440128001006607e44d0857b150e14fc4bc899d1af2255a02ac03313420154000808903be07e401289910af6016430b893c80b301543be80010112096c0fc80250072261c4c8857b09b601644bd8959164a03ac152888b05ae09fc025823080b300cc02a802500b22c1c26d8fd10efa02240fc8039130e12dc4c8857b0ed201940758b2705de222c44488970462075c0d280cc80cb01544ab405989b601547e880330efa0004044825b03f200e44c389910af60a8c32881fe80ab015401980db004a07e400080890072261c25b89910af61da40cb88d711b621a44398897111e268429f82a50db603dc28b8dd109ca1834033804b0222025202ac4db011200e400083190d06096c01989910a7e268415286db1182012c02a83810716000404482ad03f2099c01c8987096e26442bd876909b613944328a5110d221bc422888911ae2f3c2a2854712f20f8c6e181f319f20ebc17a40339eb200ca027c507047a085a019c4db009e3f4401281f9011200e44c3803300b23d9405c8065125902e625b876912f209448618b0e80cb01640278089000200e426d825b06262efc03283630f521c2408381a109b20c72032c04f01120c4c000825b03be226401c8059006a009426d8fd103f226442bd87690efa1e94338847d00ca13643b3814b01720dbc6ae81d305a60b5c12e87868173006418081d307bd0196027808906261e94338847d0002096c02c8899004a00e44c3899100ca007405c804b1a5207942c5874c81733d9426d8fd1096e15ec3b484e510ca28f40c04065809e022418987a50ce211f4086800104b6077c02c803503f222640128039132215ec3b484db0efa08fc6ae80c3009602e4118876711ae19043c3800705ae0192061c15f0002096c1528280817300e43b484db0efa012c01f8231000e235c5c8806480b3013c0fc8089000222640128039132215ec3b484db0efa2adc38087a9021a085c24180b90d6e1b3c60e86cd00b20c646298201009608c455940598ec618fc31e858b00b2365c100842c81732adc23e84830e021ea444c86ad0d62373c31f81dd1d96077c11f404f965a0002001c29511e100060008d830066000400180890072261c25b876916be23f44d0871f133e12a47408fb7128606c449681230e322eaa019c0251339000e0448001004a245c3b489910af600e44c384b70066092c00140338072261c3158f6509522adc38085b518ca048c16f87a9042241d435b86b50f0e10646a4400381121cac01c8987096e26442bd87690fba20c446b8b6d093a24b417187870d6e04bc01a4001804a022401c8987132207e40008979122e145c25b857b0ed2000c46b88d111b621a44398845111e13945848cf71ba2151c3068383019203b43ee86d5016a093c63b40038af62db44ce8491000500064bc8001134200940448039130e12dc4c88769122e00cc4ce8d2310e22d7c4a180a71a7a24b472d899e8067255c78589428003268401280890072261c4c88979006624647ac8001121900ce4c8851703f2022401c8987096e15ec3b48b6d05da0a8409988d711a2236c5a0886910e621144478113161215142a38dad07da0c6c23780d509361b5443187e90169000e28b84b70af61da40018a5111a621ec11784e11a5e07cc2a2838510920e9a001c517096e15ec3b488711112000c272886911ae2f3c69787f68007145c2bd88890c1a21c46e880ed1a260f1c027804d0fee045c17887f1000618c43d840018a2e1da46918491000100966708025011200cc53a89a0806726443958025011215ec26d8dd905ce17b47788b351fa200d456a80328053051479b4025811226442bd84db19c200945bc89a1067a00a41548c9513c6) (q (ReplayFast.packedGroup 6 0x26c05586ad138210a400f853711a902ae08f804913de02ac1c7800318be026c11b804913de02ac1c7801b0ec6000c62f80410382026c2cd853701c902ae00d81c7016600bc35186b710be012416582bf13de1d8c00181c106860eac1d6801f01fe047c4d1817b015615a42cd80df03f2022400a828f02161eb408289a48157046c05540ff8092096c08f8fe08167006c351804913de096c0018c5f0082070404d80b3020604241a18f0107560eb407f4109871e13dc5e48fe0820702cc35b885f009227bc00d81c10006317c04d8103071e121c27b87ad0ad22f242cd89a5134607e4082cead1285040e059801b0d4601244f787630006317c02081c101360d0c1d583ad01fe1df40bd85310f5217cc2468741173d03fe4d1811500b61ea42f98fea8167047c00d86a30d6e217c02489ef04b61d8c0018c5f0082026c4d180ff119a31443d689a504123f8405940ff8ec6017c62a40ed873e24f2069c13901ca0eb446689c101a6007c27980df0ee21d0c1bd40e589e2238423084530d59034e09c83ad119a270400f8de70e861dc2024c00318be3104024819a80af12f489585008093000c62f801b0382012416780e5003e310402b81088093006c0018c5f013631040e0800b0076007c024845d019f14dc27a40498006317c620819a8083071c0e0807f11063be401784831ad63f3c16584448037000c62f801b00561d8c2e789ee805731047e682d48037000c62f801b005600fe620803b05a900ae015800318be026c3b189ef0d6a0e4411b402b8036012c00185691be600fc00f802b03de274c60e82cd05a2268c2d7876304b6040c01886b50516217c53689a503660124067402b98be2a8c3578e0f13e23c1c3b1863d00760fe200dc02b003600fe23084530d61006e001802b1be6317c04d801b02723c1c2d782cd154614bc4f78c1d119a13d2015c00318be026c01f84f28037000c62f809b003e006c8168edf028e233427b84f50a5e16ba00dc003003e351462f809b0ec618dc60d8041001306bc2d74003823e000c164800901360b1c620803b0886041400d81a90082002c7e6802b0dbe00c42d784251dde1ac2020c2b7007f13dc29982468057006c00182c9058e3104004809b1f9a00ec00581050352268c2218637057a28644d2802b0d621adc777801f03da0a0c0d78fe10b0602ca015c43514b6114c27b401b80060b1c00484430c5631047e689870136002c020803b057a0c9409c878b068240ec01589a51fc2245c00d89788057148c5d88169011e04b42d7401b84963872004c003058e310416484050c7e13240e9801b036a002409c81b7080a131c00483410992269400181d3058e1e2c06c80d3130e12cc31f8c41059202745168337083211e40d6898f0a9621ec47185028013000c164840509920b1c620863f03a6006c0da81050352115419b86df156e047c4d94003864a068401f802b080a18fc0e485ab098e05040dc821f1a7e03b47cd868b003a114422786e31e4e00bc3c58a1901fe0d7c4d281ad00b6263c4d082430e4e1e8c47288e7104a2da40dd800902c6059432f8ee10186092c73280030511030e485890d0e4623b2004c405098e002451581790cf20f8420180c30a662f120ddc9c7007a05940b141b9834200ac2d58141039218fc01f89870d6e27cc4d181bb06820bf47838369134a27ac22d8fe10dc63c9c31281b9132106ee01585ab13e61adc16b8405098e072431f8009007e06844c38325155a06ec0e68a190e2e0cdc55b89b2839b268c0fc89a50a060ea4471818105c106ee01585ab13e600fc55681a1039218fc00480310dbe11540dbc30d136505060e4890106c900ae04d885f036e310431e82c50056148c1a781a90d6a0e44086c39509ea01ee287807b0ee900ae08f81b718820b1431e885f013600fc0d08987064a268c0a086b50d661b8c0d486b7061a00ac07f810d0692269429b841711c6234c43d81bb0ad213c41d583ad1fc212ac0d6815483773d443aa806f0ed615142e489108283268c0db8c4110be026c01f81a1064a0e442178a19134a14dc0a084f50ad2012c067c419130e06cc48880cf0b920fd46e941b7823e268c04d89ef10be00fc192819b0ad2015c808806712862e1448b41b38586250a0d7c1a51345042604d85370cba066a047c523097100fe12d8c41011e0be481d85ab007e0c82047c1a1130e04f44d1832502121d84259809b098e023c2d582d71c1e0c0c0db86e31e4e06a407f8349134a1e6c47188d310f6069c1b28d3f0832113c0d681f9186a15120d6c52f0c41069e4d186b708c2116c3c08785186a0c8c310410984b6310420290970642404408481a7035206b40e082bb1bc106b61a686b11dde383a0d4c9e51b61069e355834d1c1e114c22884f6834300e4264807f080a069c1a881a104220d34707842b1a05069e264878b110a10c42c88ef90ace3c1c0e08f2705a61d8c45241a18992101403f8039064a0d446d881a10aca10cc0cd41a580aa245a0d0c039134a1324202811f134615a42c48ef921021b2478082d712021e0c0dd88d10a9e29343ce81f921d228ca02ccaad00b1066e04d853703c1058e0618af50a1a058a061c63f0185065e1d2899d0cde23f20c0c8d310f615bc5fa875500de15120afc9911e0226942048bf482ab2fd43c0891505da25020a5c9910a92) (ReplayFast.packedGroup 6 0x7c0748143100e12cc169869f000e396407787a70b6a28642328325130e003c4b48b5f128625e448b8991133a23f4149851714123c4c74186151052222c52888150191001e07489a1134a00643c580090036001c1d0401b9d3a0fa200cc02f0dbd002e4e9822d01b227cc02d876500161a7c16882190316006400d848b09123fb200dc69f0d3a27bc00180e90e4e054c00d4019800603a44c3800b13a608b406c89f30d3e0b440c589a5064a1a744f7824901be175c00280170da21b4c0198159003225e41dc8064806703a409e805b03aa00be1548240801709244e9822d0006175c00289f3002e04f402d80e9001600bc01981d50f521e9c1628173143100ce4f7828d058a1e2c21786b4805f002c4f7800513e6000c11685d713a6036400f8017027a016c0748669072a1ad40e382c503961ea4004400b93de00144f98003045a175c4e980d9003e005c0918f2b0015007e1078f3705a1002e4f78003045a175c02d800b079e00763408bb4801709243b289d3017a1adc09e805b000603a400e801f0abe002a00fc7650bf23fb200ec05b000603a44f78249000a27cc4e98017017a1adc09e842f0d6a0b14005c5bf0015006e3b283dd13961ff41a1401986861ff44648c7f02cd005e3b18132801726942c1841111ca238c47388eb10f62da43e089691342206c4c3800f096e1f7448b899d130e003c318894313220f34198821d05262c842a38db9006e19140754009934a261c0048b5f03a9002600383b907a23f444bc8b8d00c9001e6ce8660800b00144f989d30b5603641164005800603a40e483650f19000e08f80170006001c04d8bf309922fb404e82d7019a261c25980090036268c0fc80050016278c4d2801d003234fa00ec6b71e020d4c2814019934a07e437184190a9621ec6464005802e00240fc80070992261c001809b17e62fb406b800501f6027416b80cd0966006c3718e0f0f5626943cc88e311a621ec0d380330a95005e001800701362fcc2648bed01ae001407d8141019a0aba005cbf317da035c02c40078012006c3718003080a005c00389ef205a002c01d8fcd016218dc35389e5059a006400e807d0b360bec6a281ae803b15a416b89a5131e056c00e85a513463f840ce401d93e216ba00cc4050336001e00b8003188218f416580070d660e4400c8df3181d006600b8c41059618f400386b3072210a42028041003208dc08f85ae8033005c62082cb0c7a001c35983910a5e13d40258072800f005c62082c10596096c004801b0dc6000c35b80191be611844e9801f1fc207a4017803f003a128c06a8006807f268c2b4801d0062128c4d28eaf082a3d42017c003002e310416580191be6096c4e98fe108c21adc004801b0dc6012c277885f003a00c41588048803b268c2b481f90b5e3abc0d54019846e1adc00b83ad075600644e98c1d0a6e13cc620825b1fc2002400d86e300061dd43b8885f1b02020c34087130e2a12ac017862900fe07e44d18987000e041c0aa87ab11a2017c4d240198036005c00c80a91dfe047c37040178036000c01f80170d3e0b440f78901046e0eb400f80e10a6e13ca00bc003003600fc620801d00ee033c1d68017003d01de2028003003600fc020801d1882096c025853700e6047c4d180770382007c1d684f10ad2217c0d9891680ef18f416886b314720e44278404180822772039cc4104b6002400d86e3006201f40b6885f009326940768987006226942e48049102e017e52687988093096c1f780490526245a024c3ef022a096c7228916803b017c001801b007e00741c886a91be613da00ec537080a000c00d803f0c7a1acc02080191882096c00486e311aa13cc1d585691792166c06f81f9003a01244d285f3021e3bfc3cc897913220dfc4ab40499fc2268c4c383970e021dd43b88681054e012200ecc4104b63f844d189870012006c0338077021600744f18701009326844c881bd11b6223c015c9791b1a255a00ec1f90dc61dd44d282a905561e641b882b511ca1374412851b07c9002600d8003098e10140248009003a002c01f401d898e148c46a80190c7a0e441c790510a1e142c0df805f0a620db4039848b0bf1002602484c7080a006c0018009003e023c00e802b007f27bc597902c8057131c20280490012007c047801d0a46006c620863d075a10a412d8e09005a0c548288d030ad22f242cd83cf07ba00bc0398a330bd204044d280cb0826005404c82a90329007601d8c410c7a10a485740098092131c20285230006070400484f1176200fc00bc76313de0e4481840098006131c291804900f200245e9876313de40c400b810c8013000c2638523009201e417d83070602070400e840505823104015809f001101e60e082cd05a21d8c4f7903113ba0e541744049898e1014291801b00061a6c072869f0d3a279c2219097205a0b44024801f13a630740f489a300f615a4055802d09ea0f3c02580230176245c2a88a330366020403c40ab8a46131c1d5838f0046142c2a880ba80f7148c26384f117620e3c03d4049803237cc182401b8006317c04d801b0382071c02080490ec6096c4f782bf0156148c05980e5003e23541d5838f0a160db46a189a500be2ec40698569179205ec209819481cb118422f40b38d5a270421488d5003d02ae00d804913de1d8c0018c5f0382)))) (q (q (ReplayFast.packedGroup 6 0x26940fc90a111c6234c00486d9006500de016802f1346000c003802b003226940fc801f0ed60572017c02b002e00b400f824b000a001c001805b010a39d407c828d01b6261c2b489a5131e0c944d087a311ca238c474886910e6225c43d888f01ee12f42a2806f1d46046442f80c91f01005e00b8943005a00bc2eb89691cea02e2017c537002e3cd44a1402d803e0454000800503e2015200fc0171286007c18f8916803f007c02d89a3000200ac016885f121d00b600380050006077c522866b0cf61292015c0171285007e00b89430006001c0028019003e04f45768f8a803f245c4d18003000e00140fc8019134a428447188d3053a0026000800301d225b40048964803706641064019800e001400183410e15005e002899d0032005c4d280310072261c00380030036016c6e289a303f225e401a899112ae06044388d228037006400b89a5006200e44c3801b1346001c0fc800301b600147b2899f12f200d44c889a103020fcc44a89571dee14cc36d88fc803700c40038005000604f41ff83251342267c48b8b5f0526031c0b088fc8033005c4d280310072001c0028003001e26744b48001134604f41ff83251eca25e448b846913222d7c1498e82802f001c4bc8017000a267200bc003002e268c0428987000a001c08a833100b63c0c47184bd0032092c06d801b133e0d5c69e401b827a245c35b8003010a261c25e8007000a0cc402d8f0311d61f04471887b11ca20944d08797131e0ab46d2801b0ad21e4c16b8070802f005c0018034802f0cc400b8797000a000c1fd4017802e0cc43cb80050006267c8998356802f238c469800106621e5c002800700061dfc3c080d105de005c074897d12ca25b44b18f8111fe15d420e8e1d04a61f3200bc8e311a61e0416b89cd122e096c6b04007800a000c6c1800700b612744d189a5006a005c2638523192a250c6f188fd052e19ac0518a6f054a245a00bc0070023016c0624007803e000c06d8d83192a001c4d1813d132202144c38005032e3d944a1899f122e26845af88fd133a09647d7895b02e23bdc10d80450322225444e871f02a232bc40484c50f6200440c94007803e325400180db1b0600143be80170072261c0158943133e268447e899d000e19bc10a402b800a000c13b8940803f32546c18005000600c412c4017800a360c64a800304b100264b78967001e05d2003c175169e3bda002c005000e1adc00180350f1e268a002c003000e00d44d186b703b20012003c0070cea2e7c0024007803e0024002800301b600ac00b8085130e1254003899112f22b544ab802f0a3612f44d08499116622e445d823910e6223c3e085690ae2349428084ff031e18443c8878d048a01a41dc83bf05ae0c1c36e802d02261f840cd829102561edc3fa87d9022e088c196835c80371514037801a805f2b544ab81cf1341005e0028495002e3f844d1800301b6007c0048ad5005e00e44c3814b12ad00be004802b003e268c0fc80030db2005c7f080db134a05743cc856911ce2da4017803702be261a01bc0050067132429b86ef08f500ae64a802b130e007c001808519b2005c7f089a301b60024002802f196222c418588d31c1215a40de402b8bea00aa017c99115aa0c444d0402b800a12544d2800301b6007c0048ad5192a26442dd80fd0f31007e002801f094e3364011401f8006005c0188115000a129c4d2801f130e036c42f89790292250a00fc005094e01f40188003099216241588529038a022c36c85d50c720e3c0218836802f002422b8004801700d40c04009807a0012003c5b506950016173800512d200044d1808d0b6a04542fa8159028a02dc07c800300b6036c09e80e9130e003c0bf8299061235944d08ce1002a2644003804b0012024c048876f12f2002c1dc81670cce09a4384400b8ad6344c439888b005500262da84b700ce1a4c08581d1201225e4280805710ea092c5b480c2800f12dc2b584e514a22224015400592d200044d1805b022a03a4001800505fe0a62002c94312d200044d189a5027a03a44c384b7001e0ab4002856b0b76006c48b400592d2000408a89908007001408a8001000625a2002c00500060312002c0050006002400589a5002e001c600813d00b608b43c785d705ae007c20887990c6e1b8c09b401f81d20ab447587c11342250c4c3800f0662256c1ae822b11da0d8400d400b8246062c2f487aa800b16d4002800b13490016003878f000e300400180e9130e16ec4a08331027a2454149824b0b9a172c02d820706d60b5c4f8843b000a1e6c47288eb10361f046678184800b0c24002800909a6016c00180e90dc6088431b8767057e3b7a004c009002f15a41164009800600242eb822c8013001c00180e90012005c4ce83971442178a00bc019002e000c0748265130e003c15689a50036001c60089428037092c1498aaf043a060c59088e511c604d440d887b0a8e151401b80f3071a1edc3f680b501ea029200cc13d122d002600b800301d2001c600813d122e1e3c16b8008802f000c07485b5131e002e3d3818b0f5500264b4805b0496190c132877d032e07544d0824b128625e44c888fd1f5e0a4c28b81710fce14b40268325065e0cb459a84e70792355c109816a800f000c02d813d045a15a400289f313a6005c005876709a61b4c2eb80df01b2) (ReplayFast.packedGroup 6 0x45426d800f096e0fac2664015801214744c380050002045426d800f096e0fac0018f651d3221f44388c95097d004e4c3856b134a16ec005c001001203041d2400992ae2bb4002400790be00164a180050026000c4968327004a0a4c004882518ce00544d28039130e12f400580071d32005c0e187dd0c92267200bc023024a21cc00384ff0a2e146c15589690652255a009c003125a0c9c0128293001220946338165002a269401c8987097a008c092887310360b64003800b1d32005c33c82ab007a003c3ee8b970c56053c33281a30772004c64d84fe801300544d280230072261c00489a1000a0494445800718fe00b2002c00512f100560118009004a0a4c001892d05b20c9c0038187000a002c74c801712f226847af8ac102522c8447288e311d601ac0348873105e1f0415981f7026231fc4ab851b004e1bb406e4007800a002c0018009004624b400389a512f223f44a180151341001e4a1800b122e0024001892d13420b641368007000624b4004800b000a268400e802310762104053888f134603bc24a897904f204942b48d16800f267400489a1000e268c01b8942800f190c001892d001200144d0801d000e169c16b8b30803b0074010801f13450086007803b007200ac4c3401f801e00ec01c80050012002c00b8003004203bc0fe401d805e250a002c0050c8600d40048d83003900164ce8005001e002437c89a1003e00ee00580170067000c7ca401f8df200d40048ad51daa007a015c001005624ea00fc039130e001401a80090016008c00b800302fa00ca002c9431b06000c496803b006a13ec3218005134a005c19384c70a46002c74c80090046256c05f8047003e063416c882f13423304036813f11ca2e0441283c1077a283a01dc0250076089c47e403b801226744d08293000624b416c8327006a00240118c91107a20e44128a4d04c6049c4d28ed501b500de0058003125a41d4582403592862b2466c802f8016000c49680091342267420689168057000c49683270012002c01180010ade25bc487819f11e900960058916802b049469d89168013002400a8ae70522016c4d180230072261c2b780010016000c4968025121e24ec05387bd104620ec52c8c610556062447a4025896a002200ac05b000624b400580171fc6005c4d2805b13460004001892d0016008c00a890f1276029c19588e30dee343c4c381f9099e14ac0124015807a00260088089002e002402d800b00063e62004c0110a6e016c4d180230072261c2b780111b8a002c00190750ee23c0433e8009006a1e1c10288d68017008c00b8003125a00ac152802f00b636844d180150002003c00683c512d6253c49d8a7d130e235c4398d2312c6104c005402f805605dc0158023002a00344c3812f12ae00ac00a800d130e26840118017133a2cb4017849112f100ce00780db13463eb40008549129d005600b806302c20052017c96b18da17aa016c16112d215ac30e402b80562cb44bc402b8046005c001892d005a003c01789870056268c1e28001089224ec4b78a7d11b6223c6c6814d129d00ae4a184fb05ce00b400b814d1fa2016c4d0802f130e008c0928003125a00dc0198887149a141401d802b134900de173805b13420534016802f130e008c00b8003125a044401d80370056039a01dc0db12d2255c2b5805111f900de173802d002e13ec0a68fd100b62684152802f130e003c0118125000624b418b802b0ad226942578d0f0ab63734472806710d2432c17b40338c2218342b58dcc805f00b40628ec9010900b601e845680573b540b74023802e2642010c01700060f6a00fc003125a094441c81f5149a0034231400b80b6268c0008969133a13ec00b80050015005e00b80198042045200bc52f0eea0a9408a8017094e069200bc019003e005c043802312f1007e00c852f000600ac043801f000624b408a8031134a14bc00c802b1c1a250c16e808712ae13ec4c382091342055c030899d0eca0ae42798569084500ae00c8017807a005a00cc943134212ec00c8023000624b408a8031134a00ac4c3897905ba0cac6e988eb0f8202ba015c003003214bc00fc4c91a9616247e382b0803312ec08a8031134a006445f8943000624b44d082dd065623f4115899d06ba09d464b4019854a04543be803100063fe200bc1a50229002e02d8003125a025c7f14005800a25e4005852302c229da005c5230ee219f447e400780060252002c007000a16d401881f90a4628cc7868067077205c40c38003125a09442e88f6500ea0a6a003c0050b6a061c01889e3001607e2002c187000624b400280070012002c49e897f03620a1416b85a68017148c53b80098062000c55b8701009e3a043d484c70a463194108820b048e207446a8c1c800f00142548978800b00c400180051346001c1ff813b10be10b2003c18700b612b2002c0f112f21f94001892d0072261c5ce800b1045000e003802b005e268c000800310be258a001c02b005e268c00080170006217c47a4003805600bc4d18001000a000c42f896a8007007c004802f13461dac000802b0496000c00c80e9130e25b40f58f0b129d006642f802a8013001c01681f90056005c00280030032269485088e5112e2684004899317ae3fa2004c02f134600dc2b4856f130e00bc4d18003000e0014016802b0032)) (q (ReplayFast.packedGroup 3 0x240718dff1c0a29e401c8013000e00341a280290466121c28f80050012038c702801314f237fc003800d068a08cc2438f27007200a419285b504ca000c74c8987001e24b44c8829905ae40244b4856b0fba21fc4cf400d800a1ea4006811d0e11004e0038010801b0b6c1be40098012001c00640098012001c4b44009800204544c880011346016c4d080090932004c002801513c612a42da8917130e000c496824d002e0074004851d0ad6136c00784b7000a0d54001892d10e221cc528887b1116138467b8f150aee182c1d1899d0142045c31889d8803b002428e8001022a136c1f584be802f002428e89870002) (q (ReplayFast.packedGroup 2 0x40628a45000e19e400c80ad192a000c4c78969134a0f340058990800f001400080c5061e02b400c82e50531000e0028001018a0c3c52280ad00320a7c13e80530242006c02e40018006003408a8007000200c40098005001229e41f3400d800a0024003800d14f2003c019400d800e031400282a9000a) (ReplayFast.packedGroup 0 0x1442f8011000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1833036 : (runProg 6 (evenMask 217) (s1833036,get4 s1833036 0) p1833036).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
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
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h50 h59 h60 h61 h64 h76 h91 h114 h122 h123 h125 h128
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have u27 := (R (R (R Z4070 u50 50) u91 91) u114 114)
  have u124 := (R (R (R Z4150 u50 50) u60 60) u114 114)
  have good : Claims4 f s1833036 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3498,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u7 Z1129 7),Z1833,Z2437⟩,⟨⟨(R u76 Z563 76),Z3739,(R u76 Z563 76),(R u76 Z563 76)⟩,(R Z1319 u122 122),(R u71 Z1997 71),(R Z2696 u114 114)⟩,⟨⟨(R u71 Z721 71),Z4043,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1512,(R Z2193 u59 59),Z2834⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z4130,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,Z1640,Z2345,(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3572,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1170,(R Z1875 u5 5),Z2483⟩,⟨⟨Z596,Z3803,Z596,Z596⟩,(R u76 Z1415 76),Z2045,Z2733⟩,⟨⟨(R u76 Z777 76),Z4062,(R u76 Z777 76),(R u76 Z777 76)⟩,Z1532,Z2251,Z2854⟩,⟨⟨Z1000,(R (R Z4149 u50 50) u114 114),Z1000,Z1000⟩,Z1693,Z2369,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3618,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1212 u72 72),(R u6 Z1915 6),(R Z2537 u114 114)⟩,⟨⟨(R u6 Z638 6),Z3837,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1460,(R u57 Z2080 57),Z2762⟩,⟨⟨(R u65 Z828 65),Z4094,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1564,Z2276,Z2897⟩,⟨Z1039,Z1752,Z2388,Z3339⟩⟩,⟨⟨⟨(R u76 Z463 76),Z3666,(R u76 Z463 76),(R u76 Z463 76)⟩,(R u121 Z1260 121),(R u70 Z1951 70),(R Z2641 u123 123)⟩,⟨⟨(R u70 Z676 70),Z3881,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1487,Z2138,(R Z2805 u114 114)⟩,⟨⟨(R (R Z895 u66 66) u114 114),Z4112,(R (R Z895 u66 66) u114 114),(R (R Z895 u66 66) u114 114)⟩,(R Z1612 u64 64),(R Z2325 u125 125),(R u121 Z2942 121)⟩,⟨(R u70 Z1091 70),(R Z1794 u67 67),Z2416,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3515,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1142 71),Z1839,(R Z2456 u64 64)⟩,⟨⟨(R u76 Z568 76),Z3759,(R u76 Z568 76),(R u76 Z568 76)⟩,(R (R u27 Z1344 27) u59 59),(R u71 Z2003 71),Z2704⟩,⟨⟨(R u71 Z729 71),Z4049,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1517,Z2214,Z2838⟩,⟨⟨Z952,Z4134,Z952,Z952⟩,(R u1 Z1653 1),Z2356,(R Z3184 u64 64)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3578,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1178,Z1884,(R Z2487 u128 128)⟩,⟨⟨Z609,Z3817,Z609,Z609⟩,(R u124 (R u76 Z1420 76) 124),(R Z2059 u72 72),Z2742⟩,⟨⟨(R Z789 u72 72),Z4080,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1537,(R u124 Z2257 124),Z2858⟩,⟨⟨Z1004,Z4154,Z1004,Z1004⟩,Z1720,Z2376,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨Z417,Z3635,Z417,Z417⟩,Z1216,(R u6 Z1923 6),Z2610⟩,⟨⟨(R u6 Z647 6),Z3854,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1468,(R u121 Z2096 121),(R Z2778 u50 50)⟩,⟨⟨(R u65 Z835 65),Z4098,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1576,(R Z2301 u61 61),(R Z2907 u128 128)⟩,⟨Z1048,Z1763,Z2394,Z3372⟩⟩,⟨⟨⟨(R u27 Z490 27),Z3710,(R u27 Z490 27),(R u27 Z490 27)⟩,Z1275,(R u7 Z1965 7),(R Z2646 u123 123)⟩,⟨⟨Z686,Z3885,Z686,Z686⟩,Z1492,Z2154,Z2809⟩,⟨⟨(R u27 Z900 27),(R (R Z4116 u50 50) u114 114),(R u27 Z900 27),(R u27 Z900 27)⟩,Z1616,Z2329,(R u57 Z2952 57)⟩,⟨(R u70 Z1099 70),(R Z1798 u67 67),Z2421,Z3441⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12),Z3522,(R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12),(R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12)⟩,(R u71 Z1150 71),Z1847,(R Z2460 u64 64)⟩,⟨⟨(R u76 Z574 76),Z3763,(R u76 Z574 76),(R u76 Z574 76)⟩,Z1375,Z2016,Z2712⟩,⟨⟨Z739,Z4053,Z739,Z739⟩,Z1522,(R Z2221 u123 123),Z2843⟩,⟨⟨Z973,(R (R Z4140 u50 50) u114 114),Z973,Z973⟩,(R u65 Z1673 65),Z2360,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3593,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1193,Z1892,(R u57 Z2503 57)⟩,⟨⟨Z618,Z3827,Z618,Z618⟩,Z1430,(R Z2063 u72 72),(R Z2750 u125 125)⟩,⟨⟨(R u1 Z804 1),Z4085,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u27 Z1541 27),(R u76 Z2262 76),(R Z2881 u64 64)⟩,⟨⟨Z1017,Z4160,Z1017,Z1017⟩,(R (R Z1742 u66 66) u114 114),Z2380,Z3318⟩⟩,⟨⟨⟨(R (R Z442 u2 2) u12 12),Z3652,(R (R Z442 u2 2) u12 12),(R (R Z442 u2 2) u12 12)⟩,(R u57 (R u27 Z1229 27) 57),(R u70 Z1938 70),(R Z2619 u59 59)⟩,⟨⟨(R u6 Z653 6),Z3873,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1478 u125 125),(R u121 Z2104 121),Z2787⟩,⟨⟨Z847,Z4103,Z847,Z847⟩,(R Z1585 u91 91),Z2306,(R Z2911 u128 128)⟩,⟨(R u6 Z1063 6),Z1775,Z2401,Z3378⟩⟩,⟨⟨⟨(R u76 Z504 76),Z3718,(R u76 Z504 76),(R u76 Z504 76)⟩,Z1294,(R u7 Z1973 7),Z2657⟩,⟨⟨(R u7 Z695 7),Z4035,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1499,(R Z2164 u122 122),Z2814⟩,⟨⟨(R u27 Z907 27),Z4121,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1624,Z2333,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩,⟨Z1105,Z1802,Z2427,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3564,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1156 71),Z1852,Z2470⟩,⟨⟨(R u76 Z578 76),Z3789,(R u76 Z578 76),(R u76 Z578 76)⟩,Z1386,Z2028,(R Z2726 u61 61)⟩,⟨⟨(R (R Z761 u8 8) u12 12),Z4057,(R (R Z761 u8 8) u12 12),(R (R Z761 u8 8) u12 12)⟩,Z1528,Z2225,Z2847⟩,⟨⟨Z990,Z4145,Z990,Z990⟩,(R u65 Z1682 65),Z2365,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3614,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1202,(R Z1902 u69 69),(R u121 Z2528 121)⟩,⟨⟨(R Z627 u69 69),Z3831,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1455,(R u57 Z2072 57),Z2755⟩,⟨⟨Z814,Z4090,Z814,Z814⟩,(R u27 Z1552 27),(R u124 Z2266 124),Z2886⟩,⟨⟨Z1032,Z4167,Z1032,Z1032⟩,Z1746,Z2384,Z3327⟩⟩,⟨⟨⟨Z453,Z3658,Z453,Z453⟩,(R u57 Z1235 57),(R u70 Z1946 70),Z2626⟩,⟨⟨(R u70 Z668 70),Z3877,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1482,Z2112,(R Z2800 u114 114)⟩,⟨⟨Z876,Z4107,Z876,Z876⟩,Z1604,Z2315,(R u57 Z2926 57)⟩,⟨(R u6 Z1074 6),Z1783,Z2412,Z3385⟩⟩,⟨⟨⟨(R u76 Z554 76),Z3724,(R u76 Z554 76),(R u76 Z554 76)⟩,Z1307,(R u71 Z1988 71),(R u124 Z2682 124)⟩,⟨⟨(R u7 Z704 7),Z4039,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1508,(R Z2169 u122 122),Z2823⟩,⟨⟨Z928,(R (R Z4125 u50 50) u114 114),Z928,Z928⟩,(R Z1636 u128 128),Z2340,(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩,⟨(R u7 Z1120 7),Z1829,Z2432,Z3483⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3500,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u7 Z1130 7),Z1834,Z2442⟩,⟨⟨(R u76 Z565 76),Z3746,(R u76 Z565 76),(R u76 Z565 76)⟩,(R Z1320 u122 122),(R u71 Z1999 71),Z2700⟩,⟨⟨(R u71 Z723 71),Z4044,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1513,(R Z2194 u59 59),Z2835⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z4131,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,(R u1 Z1644 1),Z2346,(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3574,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1172,Z1880,(R Z2484 u128 128)⟩,⟨⟨Z599,Z3806,Z599,Z599⟩,(R u124 Z1416 124),Z2049,Z2736⟩,⟨⟨(R u76 Z778 76),Z4077,(R u76 Z778 76),(R u76 Z778 76)⟩,Z1533,(R u124 Z2252 124),Z2855⟩,⟨⟨Z1001,(R (R Z4151 u50 50) u114 114),Z1001,Z1001⟩,Z1695,Z2371,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3619,(R u65 Z408 65),(R u65 Z408 65)⟩,(R Z1213 u72 72),(R u6 Z1918 6),Z2594⟩,⟨⟨(R u6 Z641 6),Z3839,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1462,(R u57 Z2081 57),Z2767⟩,⟨⟨(R u65 Z830 65),(R (R Z4095 u50 50) u114 114),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1569,Z2280,Z2898⟩,⟨Z1041,Z1754,Z2389,Z3341⟩⟩,⟨⟨⟨Z466,Z3689,Z466,Z466⟩,(R u121 Z1261 121),Z1952,(R Z2642 u123 123)⟩,⟨⟨(R u70 Z677 70),Z3882,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1488,Z2139,Z2806⟩,⟨⟨(R (R Z897 u66 66) u114 114),Z4113,(R (R Z897 u66 66) u114 114),(R (R Z897 u66 66) u114 114)⟩,(R Z1613 u64 64),(R Z2326 u125 125),(R u121 Z2943 121)⟩,⟨(R u70 Z1093 70),(R Z1795 u67 67),Z2418,Z3417⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3517,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u71 Z1144 71),Z1841,Z2457⟩,⟨⟨(R u76 Z569 76),Z3760,(R u76 Z569 76),(R u76 Z569 76)⟩,(R (R u27 Z1345 27) u59 59),(R u71 Z2004 71),Z2706⟩,⟨⟨(R u71 Z730 71),Z4050,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1518,(R Z2217 u123 123),Z2839⟩,⟨⟨Z954,Z4136,Z954,Z954⟩,(R u1 Z1656 1),Z2357,Z3204⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3579,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1181,Z1886,Z2488⟩,⟨⟨Z610,Z3823,Z610,Z610⟩,(R u124 (R u76 Z1421 76) 124),(R Z2060 u72 72),Z2745⟩,⟨⟨Z792,Z4082,Z792,Z792⟩,Z1538,(R u124 (R u76 Z2259 76) 124),Z2859⟩,⟨⟨Z1009,Z4156,Z1009,Z1009⟩,Z1721,Z2377,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨Z421,Z3641,Z421,Z421⟩,(R u57 (R u27 Z1220 27) 57),(R u6 Z1924 6),(R Z2615 u59 59)⟩,⟨⟨(R u6 Z648 6),Z3861,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1471,(R u121 Z2098 121),Z2781⟩,⟨⟨(R u65 Z837 65),Z4100,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1581 u91 91),(R Z2302 u61 61),Z2908⟩,⟨(R Z1051 u69 69),(R Z1769 u3 3),Z2396,Z3373⟩⟩,⟨⟨⟨(R u27 Z493 27),Z3712,(R u27 Z493 27),(R u27 Z493 27)⟩,Z1290,(R u7 Z1967 7),Z2647⟩,⟨⟨(R u7 Z688 7),Z3886,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1493,Z2156,Z2810⟩,⟨⟨Z902,Z4117,Z902,Z902⟩,Z1618,Z2330,(R u57 Z2953 57)⟩,⟨(R u70 Z1100 70),Z1799,Z2422,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u76 Z187 76),Z3524,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u71 Z1152 71),Z1849,(R Z2461 u64 64)⟩,⟨⟨(R u76 Z575 76),Z3784,(R u76 Z575 76),(R u76 Z575 76)⟩,(R u27 Z1376 27),Z2019,Z2713⟩,⟨⟨Z749,Z4054,Z749,Z749⟩,Z1523,(R Z2222 u123 123),Z2844⟩,⟨⟨Z976,Z4141,Z976,Z976⟩,(R u65 Z1676 65),Z2361,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3596,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1194,Z1895,(R u57 Z2505 57)⟩,⟨⟨Z619,Z3828,Z619,Z619⟩,(R Z1450 u61 61),Z2064,(R Z2751 u125 125)⟩,⟨⟨(R u1 Z806 1),Z4086,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u27 Z1547 27),(R u124 Z2263 124),(R Z2883 u64 64)⟩,⟨⟨Z1019,Z4161,Z1019,Z1019⟩,(R (R Z1743 u66 66) u114 114),Z2381,Z3319⟩⟩,⟨⟨⟨(R (R Z443 u2 2) u12 12),Z3653,(R (R Z443 u2 2) u12 12),(R (R Z443 u2 2) u12 12)⟩,(R u57 (R u27 Z1231 27) 57),(R u70 Z1940 70),(R Z2620 u59 59)⟩,⟨⟨(R u70 Z661 70),Z3874,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1479 u125 125),(R u121 Z2106 121),Z2788⟩,⟨⟨Z856,Z4104,Z856,Z856⟩,(R Z1586 u91 91),Z2307,(R u57 Z2916 57)⟩,⟨(R u6 Z1067 6),Z1777,Z2409,Z3380⟩⟩,⟨⟨⟨(R u76 Z507 76),Z3719,(R u76 Z507 76),(R u76 Z507 76)⟩,Z1295,(R u7 Z1974 7),Z2666⟩,⟨⟨(R u7 Z697 7),Z4036,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1500,(R Z2166 u122 122),Z2815⟩,⟨⟨(R u27 Z913 27),Z4122,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1625,Z2335,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩,⟨Z1110,Z1820,Z2429,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3566,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1158,Z1860,Z2472⟩,⟨⟨(R u76 Z579 76),Z3791,(R u76 Z579 76),(R u76 Z579 76)⟩,Z1412,(R Z2034 u8 8),Z2727⟩,⟨⟨(R u76 Z766 76),Z4058,(R u76 Z766 76),(R u76 Z766 76)⟩,Z1529,Z2228,Z2849⟩,⟨⟨Z991,Z4146,Z991,Z991⟩,(R u65 Z1684 65),Z2366,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3615,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1204,Z1905,(R u121 Z2529 121)⟩,⟨⟨(R Z628 u69 69),Z3832,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1456,(R u57 Z2074 57),Z2756⟩,⟨⟨(R u65 Z821 65),Z4091,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u27 Z1553 27),(R u76 Z2267 76),Z2888⟩,⟨Z1034,Z1748,Z2385,Z3331⟩⟩,⟨⟨⟨Z457,Z3661,Z457,Z457⟩,(R u121 Z1249 121),(R u70 Z1947 70),Z2627⟩,⟨⟨(R u70 Z670 70),Z3878,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1483,Z2117,(R Z2801 u114 114)⟩,⟨⟨Z882,Z4108,Z882,Z882⟩,Z1608,Z2317,(R u57 Z2927 57)⟩,⟨(R u6 Z1077 6),Z1784,Z2413,Z3386⟩⟩,⟨⟨⟨(R u76 Z556 76),Z3733,(R u76 Z556 76),(R u76 Z556 76)⟩,Z1312,(R u71 Z1991 71),(R u124 Z2690 124)⟩,⟨⟨(R u71 Z714 71),Z4040,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1509,Z2170,Z2824⟩,⟨⟨Z931,Z4126,Z931,Z931⟩,(R Z1637 u128 128),Z2341,(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩,⟨(R u7 Z1122 7),Z1830,Z2433,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3505,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1132,Z1835,Z2448⟩,⟨⟨(R u76 Z566 76),Z3756,(R u76 Z566 76),(R u76 Z566 76)⟩,(R Z1321 u122 122),(R u71 Z2000 71),Z2701⟩,⟨⟨(R u71 Z726 71),Z4046,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1514,(R Z2196 u59 59),Z2836⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z4132,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,(R u1 Z1647 1),Z2348,(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3575,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1174,Z1881,(R Z2485 u128 128)⟩,⟨⟨(R Z601 u5 5),Z3811,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u124 (R u76 Z1417 76) 124),Z2051,Z2738⟩,⟨⟨Z781,Z4078,Z781,Z781⟩,Z1534,(R u76 Z2253 76),Z2856⟩,⟨⟨Z1002,(R (R Z4152 u50 50) u114 114),Z1002,Z1002⟩,Z1704,Z2372,Z3257⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3620,(R u65 Z411 65),(R u65 Z411 65)⟩,(R Z1214 u72 72),(R u6 Z1920 6),Z2598⟩,⟨⟨(R u6 Z642 6),Z3840,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1465,(R u57 Z2083 57),Z2768⟩,⟨⟨(R u65 Z832 65),Z4096,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1570,(R Z2297 u61 61),Z2904⟩,⟨Z1043,Z1757,Z2390,Z3351⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3707,(R Z472 u66 66),(R Z472 u66 66)⟩,(R Z1263 u91 91),Z1958,(R Z2644 u123 123)⟩,⟨⟨(R u70 Z679 70),Z3883,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1490,Z2140,Z2807⟩,⟨⟨Z898,Z4114,Z898,Z898⟩,Z1614,(R Z2327 u125 125),(R u121 Z2944 121)⟩,⟨(R u70 Z1095 70),(R Z1796 u67 67),Z2419,Z3418⟩⟩⟩,⟨⟨⟨⟨Z141,Z3519,Z141,Z141⟩,(R u71 Z1146 71),Z1842,(R Z2458 u64 64)⟩,⟨⟨(R u76 Z570 76),Z3761,(R u76 Z570 76),(R u76 Z570 76)⟩,(R (R u27 Z1346 27) u59 59),Z2005,Z2707⟩,⟨⟨(R u71 Z732 71),Z4051,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1519,(R Z2219 u123 123),Z2840⟩,⟨⟨Z955,Z4138,Z955,Z955⟩,(R u1 Z1659 1),Z2358,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3589,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1190,Z1889,(R u57 Z2499 57)⟩,⟨⟨Z612,Z3824,Z612,Z612⟩,Z1428,(R Z2061 u72 72),(R Z2747 u125 125)⟩,⟨⟨(R u1 Z795 1),(R (R Z4083 u50 50) u114 114),(R u1 Z795 1),(R u1 Z795 1)⟩,(R u27 Z1539 27),Z2260,Z2863⟩,⟨⟨Z1013,Z4157,Z1013,Z1013⟩,Z1724,Z2378,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨Z431,Z3642,Z431,Z431⟩,(R u57 Z1223 57),(R u6 Z1925 6),(R Z2616 u59 59)⟩,⟨⟨(R u6 Z650 6),Z3866,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1476 u125 125),(R u121 Z2100 121),Z2782⟩,⟨⟨Z840,Z4101,Z840,Z840⟩,(R Z1582 u91 91),Z2303,(R Z2909 u128 128)⟩,⟨(R Z1053 u69 69),Z1773,Z2398,Z3375⟩⟩,⟨⟨⟨(R (R Z496 u3 3) u12 12),Z3713,(R (R Z496 u3 3) u12 12),(R (R Z496 u3 3) u12 12)⟩,Z1291,(R u7 Z1968 7),Z2653⟩,⟨⟨(R u7 Z691 7),Z4032,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1494,Z2158,Z2811⟩,⟨⟨(R u27 Z903 27),Z4118,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1619,Z2331,(R u57 Z2956 57)⟩,⟨(R u70 Z1102 70),Z1800,Z2424,Z3445⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3543,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u71 Z1153 71),Z1850,Z2466⟩,⟨⟨(R u76 Z576 76),Z3786,(R u76 Z576 76),(R u76 Z576 76)⟩,(R u27 Z1377 27),Z2022,(R Z2721 u61 61)⟩,⟨⟨Z755,Z4055,Z755,Z755⟩,Z1525,Z2223,Z2845⟩,⟨⟨Z981,Z4142,Z981,Z981⟩,(R u65 Z1679 65),Z2362,(R (R Z3210 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3602,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1198,(R Z1900 u69 69),(R u57 Z2506 57)⟩,⟨⟨Z622,Z3829,Z622,Z622⟩,(R Z1451 u61 61),(R u57 Z2067 57),(R Z2752 u125 125)⟩,⟨⟨(R u1 Z808 1),Z4088,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1549,(R u76 Z2264 76),(R Z2884 u64 64)⟩,⟨⟨Z1022,Z4163,Z1022,Z1022⟩,(R (R Z1744 u66 66) u114 114),Z2382,Z3320⟩⟩,⟨⟨⟨(R u76 Z450 76),Z3654,(R u76 Z450 76),(R u76 Z450 76)⟩,(R u57 (R u27 Z1232 27) 57),(R u70 Z1941 70),Z2621⟩,⟨⟨(R u70 Z664 70),Z3875,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1480 u125 125),(R u121 Z2107 121),Z2793⟩,⟨⟨(R (R Z868 u2 2) u50 50),Z4105,(R (R Z868 u2 2) u50 50),(R (R Z868 u2 2) u50 50)⟩,Z1587,Z2309,(R u57 Z2917 57)⟩,⟨(R u6 Z1069 6),Z1778,Z2410,Z3382⟩⟩,⟨⟨⟨Z513,Z3721,Z513,Z513⟩,Z1298,(R u7 Z1976 7),(R u124 Z2678 124)⟩,⟨⟨(R u7 Z700 7),Z4037,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1502,(R Z2167 u122 122),Z2817⟩,⟨⟨(R u27 Z916 27),Z4123,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1634,Z2337,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩,⟨(R u7 Z1113 7),Z1824,Z2430,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z3568,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1163,Z1869,Z2474⟩,⟨⟨Z580,Z3792,Z580,Z580⟩,(R u76 Z1413 76),Z2039,Z2729⟩,⟨⟨(R u76 Z771 76),Z4059,(R u76 Z771 76),(R u76 Z771 76)⟩,Z1530,Z2234,Z2850⟩,⟨⟨Z992,(R (R Z4147 u50 50) u114 114),Z992,Z992⟩,(R u65 Z1685 65),Z2367,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3616,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1207,(R u6 Z1909 6),(R u121 Z2531 121)⟩,⟨⟨Z633,Z3833,Z633,Z633⟩,Z1457,(R u57 Z2076 57),Z2757⟩,⟨⟨(R u65 Z824 65),Z4092,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1562,(R u124 (R u76 Z2268 76) 124),Z2889⟩,⟨Z1035,Z1749,Z2386,Z3333⟩⟩,⟨⟨⟨(R u76 Z459 76),Z3663,(R u76 Z459 76),(R u76 Z459 76)⟩,(R u121 Z1251 121),(R u70 Z1949 70),Z2630⟩,⟨⟨(R u70 Z673 70),Z3879,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1485,Z2121,(R Z2802 u114 114)⟩,⟨⟨(R Z892 u66 66),Z4109,(R Z892 u66 66),(R Z892 u66 66)⟩,(R Z1609 u64 64),Z2320,(R u57 Z2928 57)⟩,⟨(R u70 Z1086 70),Z1786,Z2414,Z3388⟩⟩,⟨⟨⟨(R u76 Z559 76),Z3735,(R u76 Z559 76),(R u76 Z559 76)⟩,(R Z1317 u122 122),(R u71 Z1993 71),(R u124 Z2691 124)⟩,⟨⟨(R u71 Z717 71),(R (R Z4041 u50 50) u114 114),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1510,Z2183,Z2829⟩,⟨⟨Z937,Z4127,Z937,Z937⟩,(R Z1638 u128 128),Z2342,Z3158⟩,⟨(R u7 Z1126 7),Z1831,Z2435,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3508,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1139 71),Z1837,Z2450⟩,⟨⟨(R u76 Z567 76),Z3758,(R u76 Z567 76),(R u76 Z567 76)⟩,(R u27 Z1330 27),(R u71 Z2002 71),Z2703⟩,⟨⟨(R u71 Z727 71),Z4047,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1516,Z2201,Z2837⟩,⟨⟨Z951,(R (R Z4133 u50 50) u114 114),Z951,Z951⟩,(R u1 Z1650 1),Z2351,(R Z3183 u61 61)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3577,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1176,Z1883,(R Z2486 u128 128)⟩,⟨⟨(R Z602 u5 5),Z3816,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u124 Z1419 124),Z2054,Z2739⟩,⟨⟨(R u76 Z784 76),Z4079,(R u76 Z784 76),(R u76 Z784 76)⟩,(R u27 Z1535 27),(R u124 Z2255 124),Z2857⟩,⟨⟨Z1003,Z4153,Z1003,Z1003⟩,(R (R Z1716 u2 2) u50 50),Z2374,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3632,(R u65 Z412 65),(R u65 Z412 65)⟩,(R Z1215 u72 72),(R u6 Z1921 6),Z2607⟩,⟨⟨(R u6 Z644 6),Z3841,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1466,(R u121 Z2093 121),(R Z2776 u50 50)⟩,⟨⟨(R u65 Z834 65),Z4097,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1575,(R Z2299 u61 61),(R Z2906 u128 128)⟩,⟨Z1045,Z1760,Z2392,Z3353⟩⟩,⟨⟨⟨Z474,Z3708,Z474,Z474⟩,Z1269,(R u7 Z1962 7),(R Z2645 u123 123)⟩,⟨⟨Z682,Z3884,Z682,Z682⟩,Z1491,Z2143,Z2808⟩,⟨⟨Z899,Z4115,Z899,Z899⟩,Z1615,(R Z2328 u125 125),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨(R u70 Z1097 70),(R Z1797 u67 67),Z2420,Z3425⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z162 u2 2) u3 3) u8 8) u12 12),Z3521,(R (R (R (R Z162 u2 2) u3 3) u8 8) u12 12),(R (R (R (R Z162 u2 2) u3 3) u8 8) u12 12)⟩,(R u71 Z1148 71),Z1846,(R Z2459 u64 64)⟩,⟨⟨(R u76 Z571 76),Z3762,(R u76 Z571 76),(R u76 Z571 76)⟩,(R (R u27 Z1348 27) u59 59),Z2011,Z2710⟩,⟨⟨Z735,Z4052,Z735,Z735⟩,Z1520,(R Z2220 u123 123),Z2841⟩,⟨⟨Z964,Z4139,Z964,Z964⟩,(R u65 Z1670 65),Z2359,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3591,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1191,Z1890,(R u57 Z2502 57)⟩,⟨⟨Z616,Z3826,Z616,Z616⟩,Z1429,(R Z2062 u72 72),(R Z2748 u125 125)⟩,⟨⟨(R u1 Z798 1),Z4084,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u27 Z1540 27),(R u124 Z2261 124),(R Z2880 u64 64)⟩,⟨⟨Z1015,Z4158,Z1015,Z1015⟩,Z1730,Z2379,Z3317⟩⟩,⟨⟨⟨Z440,Z3651,Z440,Z440⟩,(R u57 Z1225 57),(R u70 Z1935 70),(R Z2618 u59 59)⟩,⟨⟨(R u6 Z651 6),Z3868,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1477 u125 125),(R u121 Z2102 121),Z2783⟩,⟨⟨Z845,Z4102,Z845,Z845⟩,(R Z1583 u91 91),Z2304,(R Z2910 u128 128)⟩,⟨Z1057,Z1774,Z2399,Z3376⟩⟩,⟨⟨⟨(R u76 Z501 76),Z3716,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1292,(R u7 Z1971 7),Z2654⟩,⟨⟨(R u7 Z694 7),Z4034,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1496,Z2161,Z2812⟩,⟨⟨Z905,Z4119,Z905,Z905⟩,Z1621,Z2332,(R u124 Z3098 124)⟩,⟨(R u70 Z1103 70),Z1801,Z2425,Z3446⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3563,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u71 Z1155 71),Z1851,Z2468⟩,⟨⟨(R u76 Z577 76),Z3787,(R u76 Z577 76),(R u76 Z577 76)⟩,(R u27 Z1380 27),Z2025,(R Z2722 u61 61)⟩,⟨⟨(R (R Z760 u8 8) u12 12),(R (R Z4056 u50 50) u114 114),(R (R Z760 u8 8) u12 12),(R (R Z760 u8 8) u12 12)⟩,Z1526,Z2224,Z2846⟩,⟨⟨Z985,Z4143,Z985,Z985⟩,(R u65 Z1681 65),Z2363,Z3211⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3613,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1200,(R Z1901 u69 69),(R u121 Z2525 121)⟩,⟨⟨Z625,Z3830,Z625,Z625⟩,(R Z1453 u61 61),(R u57 Z2070 57),Z2753⟩,⟨⟨(R u1 Z811 1),Z4089,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1550,(R u124 (R u76 Z2265 76) 124),(R Z2885 u64 64)⟩,⟨⟨(R Z1027 u5 5),Z4164,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R (R Z1745 u66 66) u114 114),Z2383,Z3321⟩⟩,⟨⟨⟨(R u76 Z451 76),Z3656,(R u76 Z451 76),(R u76 Z451 76)⟩,(R u57 Z1234 57),(R u70 Z1944 70),Z2623⟩,⟨⟨(R u70 Z667 70),Z3876,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1481,(R u121 Z2109 121),Z2794⟩,⟨⟨Z873,(R (R Z4106 u50 50) u114 114),Z873,Z873⟩,Z1599,Z2311,(R u57 Z2918 57)⟩,⟨(R u6 Z1073 6),Z1780,Z2411,Z3384⟩⟩,⟨⟨⟨(R (R Z526 u67 67) u91 91),Z3722,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,Z1306,(R u7 Z1978 7),(R u124 Z2681 124)⟩,⟨⟨(R u7 Z701 7),Z4038,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1506,(R Z2168 u122 122),Z2821⟩,⟨⟨(R Z921 u3 3),Z4124,(R Z921 u3 3),(R Z921 u3 3)⟩,(R Z1635 u128 128),Z2339,(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨(R u7 Z1116 7),Z1828,Z2431,Z3472⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3569,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1168,(R Z1874 u5 5),(R Z2482 u128 128)⟩,⟨⟨Z590,Z3801,Z590,Z590⟩,(R u124 Z1414 124),Z2042,Z2730⟩,⟨⟨(R u76 Z772 76),Z4061,(R u76 Z772 76),(R u76 Z772 76)⟩,Z1531,Z2250,Z2853⟩,⟨⟨Z998,(R (R Z4148 u50 50) u114 114),Z998,Z998⟩,Z1687,Z2368,(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3617,(R u65 Z403 65),(R u65 Z403 65)⟩,(R Z1210 u72 72),(R u6 Z1912 6),(R u121 Z2532 121)⟩,⟨⟨(R u6 Z635 6),Z3835,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1459,(R u57 Z2078 57),Z2761⟩,⟨⟨(R u65 Z826 65),Z4093,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1563,(R u124 (R u76 Z2269 76) 124),Z2891⟩,⟨Z1037,Z1751,Z2387,Z3337⟩⟩,⟨⟨⟨(R u76 Z460 76),Z3665,(R u76 Z460 76),(R u76 Z460 76)⟩,(R u121 Z1252 121),(R u70 Z1950 70),Z2639⟩,⟨⟨(R u70 Z674 70),Z3880,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1486,Z2124,(R Z2804 u114 114)⟩,⟨⟨(R (R Z894 u66 66) u114 114),Z4111,(R (R Z894 u66 66) u114 114),(R (R Z894 u66 66) u114 114)⟩,(R Z1610 u64 64),(R Z2323 u125 125),(R (R (R u57 Z2929 57) u59 59) u61 61)⟩,⟨(R u70 Z1089 70),Z1789,Z2415,Z3412⟩⟩,⟨⟨⟨(R u76 Z562 76),Z3737,(R u76 Z562 76),(R u76 Z562 76)⟩,(R Z1318 u122 122),(R u71 Z1994 71),(R u124 Z2693 124)⟩,⟨⟨(R u71 Z720 71),Z4042,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1511,(R Z2191 u59 59),Z2833⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z4128,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,(R Z1639 u128 128),Z2343,(R (R Z3179 u61 61) u64 64)⟩,⟨(R u7 Z1127 7),Z1832,Z2436,Z3495⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1833036 ok1833036)

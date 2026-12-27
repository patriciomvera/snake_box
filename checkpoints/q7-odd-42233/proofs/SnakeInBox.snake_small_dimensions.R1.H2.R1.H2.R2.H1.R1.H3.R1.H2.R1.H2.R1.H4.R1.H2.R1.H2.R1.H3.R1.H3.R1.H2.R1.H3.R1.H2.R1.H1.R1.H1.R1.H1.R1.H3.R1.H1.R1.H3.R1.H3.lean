import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2476952 : Store4 := (node (node (node (node (node (lf 548871) (lf 1387137825643986964) (lf 109412288176133265261609034) (lf 3252619)) (node (lf 663569) (lf 1564735) (lf 811059) (lf 12214255623)) (node (lf 6375858207) (lf 5167996997) (lf 3195139) (lf 12080283700)) (node (lf 8560118009301034123400) (lf 6241820749) (lf 3506487) (lf 8560118009301034123400))) (node (node (lf 73735) (lf 101167352037526) (lf 68726792478797) (lf 3539325)) (node (lf 85772108734596) (lf 12819341497) (lf 136904768684216) (lf 17046683655)) (node (lf 87650737709102135901454371) (lf 5436465227) (lf 3195149) (lf 737352)) (node (lf 90673421238059478307651620) (lf 69825364451407) (lf 3490121) (lf 90673421238059478307651620))) (node (node (lf 630801) (lf 136901614280873) (lf 1135037413930401964) (lf 11274616837)) (node (lf 1261021641035644936) (lf 6644359235) (lf 14020088513050138345532) (lf 15301640209)) (node (lf 125905424130211) (lf 5436465229) (lf 3195163) (lf 17046683738)) (node (lf 7449468967) (lf 6778806307) (lf 3391835) (lf 7449468967))) (node (node (lf 385031) (lf 1548349) (lf 17114718415) (lf 16643981317)) (node (lf 4093911069) (lf 1695943) (lf 115457101795695841518534718) (lf 125354526933016)) (node (lf 11745419427) (lf 122060287819926) (lf 3195179) (lf 11745419427)) (node (lf 11879702697) (lf 16040927399) (lf 3359083) (lf 11879702697)))) (node (node (node (lf 1335431) (lf 103366442524836) (lf 109412288167125515646877738) (lf 3449251)) (node (lf 1543675923) (lf 8523341871) (lf 8523800631) (lf 688135)) (node (lf 14966841503) (lf 6241755205) (lf 3326211) (lf 136351522422836)) (node (lf 7181000739) (lf 8389369885) (lf 3350935) (lf 7181000739))) (node (node (lf 1122439) (lf 101717107974313) (lf 8389501005) (lf 3441023)) (node (lf 30238650343447) (lf 17248542881) (lf 1024123) (lf 11274616849)) (node (lf 93469629776035) (lf 7449731147) (lf 3326221) (lf 16912449608)) (node (lf 11879686309) (lf 17114587295) (lf 3244363) (lf 11879686309))) (node (node (lf 1417361) (lf 16711622809) (lf 7449960527) (lf 12214255621)) (node (lf 119309428007063) (lf 55530236715075) (lf 140754468700348) (lf 16643981329)) (node (lf 6641602578041397330052) (lf 5436448841) (lf 3277089) (lf 139653278580836)) (node (lf 16040468655) (lf 1876069) (lf 3375457) (lf 16040468655))) (node (node (lf 1433745) (lf 8389107757) (lf 7449747505) (lf 17046683653)) (node (lf 12684894365) (lf 1477224663142137864) (lf 140754603065566) (lf 139648178307096)) (node (lf 1384489) (lf 12765696389844770185290) (lf 3178801) (lf 1384489)) (node (lf 434227) (lf 130857454583974) (lf 3285391) (lf 434227)))) (node (node (node (lf 172037) (lf 846777897163456660) (lf 130857655943338) (lf 3187075)) (node (lf 29138736029715) (lf 12819292335) (lf 25233924214) (lf 15301640199)) (node (lf 10625473221738958618640) (lf 13758980293) (lf 3482023) (lf 12214501430)) (node (lf 3020251173) (lf 14832730268) (lf 3227973) (lf 3020251173))) (node (node (lf 40134926082057) (lf 12416639129) (lf 139104127639781) (lf 1105925)) (node (lf 12282175639) (lf 1153025970829459632) (lf 8255266907) (lf 12214255633)) (node (lf 29140078338083) (lf 100949364644900102929465414) (lf 3260687) (lf 15704342612)) (node (lf 15906349229) (lf 6241787937) (lf 3457359) (lf 15906349229))) (node (node (lf 1679493) (lf 8254890027) (lf 69826438324303) (lf 688133)) (node (lf 7969822190145161560200) (lf 55530505183301) (lf 69827243532351) (lf 17046683665)) (node (lf 25841275035683) (lf 186923151433796) (lf 3227943) (lf 138555109113976)) (node (lf 12819226791) (lf 1603340847750594596) (lf 3490145) (lf 12819226791))) (node (node (lf 1695879) (lf 12685058221) (lf 1657385143260282928) (lf 1105937)) (node (lf 14832607389) (lf 58829979639883) (lf 140203706269886) (lf 11275026472)) (node (lf 1333088032240467976) (lf 6241869901) (lf 3391797) (lf 1333088032240467976)) (node (lf 3691405347) (lf 16712016041) (lf 3441009) (lf 3691405347)))) (node (node (node (lf 1220741) (lf 11437512784544503578646) (lf 7315742765) (lf 3416479)) (node (lf 46731190542357) (lf 17114325151) (lf 136904835801273) (lf 16643981319)) (node (lf 2885984291) (lf 15906480325) (lf 3178761) (lf 136351656640566)) (node (lf 7315267629) (lf 8523604059) (lf 3342663) (lf 7315267629))) (node (node (lf 684626317392527492) (lf 136901614297241) (lf 139104127639725) (lf 1089553)) (node (lf 18143619768341) (lf 1153024871049330848) (lf 68726792364093) (lf 688145)) (node (lf 55528894341157) (lf 14966972615) (lf 3227927) (lf 15301640282)) (node (lf 3154468903) (lf 193520355377184) (lf 3473749) (lf 3154468903))) (node (node (lf 918828892453732484) (lf 11585104751533025017898) (lf 16040943823) (lf 15301640197)) (node (lf 10404368998033204142098) (lf 97926681115943859833552900) (lf 14093884496544902529086) (lf 100065759117336)) (node (lf 100616656707747) (lf 1777863) (lf 3424553) (lf 100616656707747)) (node (lf 26941189365801) (lf 129757943210180) (lf 3391845) (lf 26941189365801))) (node (node (lf 1187857) (lf 16980091037) (lf 974947) (lf 11274616839)) (node (lf 6375612447) (lf 12175328519692063694914) (lf 17249050873) (lf 138549740404776)) (node (lf 128104984289445) (lf 68725718605909) (lf 3522869) (lf 128104984289445)) (node (lf 29140480991253) (lf 61030211084387) (lf 3539313) (lf 29140480991253))))) (node (node (node (node (lf 286739) (lf 11363464594523139899412) (lf 109412288176133265261609002) (lf 3375481)) (node (lf 1187977) (lf 4228309039) (lf 1666398940256026674) (lf 12214919222)) (node (lf 10805829783) (lf 7315497035) (lf 3219847) (lf 12080332852)) (node (lf 8560118009301034107016) (lf 8389369941) (lf 3359035) (lf 8560118009301034107016))) (node (node (lf 188423) (lf 855785096552431766) (lf 8389501029) (lf 3359103)) (node (lf 98966516703364) (lf 17248542909) (lf 8523849851) (lf 17046757502)) (node (lf 11208532131) (lf 6376005711) (lf 3244301) (lf 15301640264)) (node (lf 11611234469) (lf 69825364451359) (lf 3539273) (lf 11611234469))) (node (node (lf 368669) (lf 136901614280857) (lf 1135037413527748780) (lf 11275378728)) (node (lf 1261025489527685128) (lf 6644392003) (lf 141304224653533) (lf 15302008932)) (node (lf 125906229436579) (lf 5436465225) (lf 3277083) (lf 128658162139236)) (node (lf 7449600047) (lf 7181459523) (lf 3440987) (lf 7449600047))) (node (node (lf 647175) (lf 4094074925) (lf 17114718383) (lf 16644087928)) (node (lf 6241394717) (lf 1477224663142154308) (lf 141304358887647) (lf 128653061865496)) (node (lf 12282290339) (lf 16711884953) (lf 3309867) (lf 12282290339)) (node (lf 11879686313) (lf 15973810374) (lf 3391851) (lf 11879686313)))) (node (node (node (lf 10872733828) (lf 103366442524820) (lf 130857723322570) (lf 3473785)) (node (lf 1812111379) (lf 8523341855) (lf 2039929) (lf 1106004)) (node (lf 1318945) (lf 7315497029) (lf 3350935) (lf 138550545711156)) (node (lf 10994736874783114616866) (lf 68725718556749) (lf 3547567) (lf 10994736874783114616866))) (node (node (lf 1237127) (lf 101717107974297) (lf 8389500973) (lf 3473791)) (node (lf 10256524826167014998022) (lf 17248526521) (lf 8523833451) (lf 11275477032)) (node (lf 1351717) (lf 6375989319) (lf 3162383) (lf 17046683720)) (node (lf 15906250925) (lf 139652943691934) (lf 3260747) (lf 15906250925))) (node (node (lf 1679505) (lf 136901614182553) (lf 7449960495) (lf 12214902838)) (node (lf 6789122479188201341064) (lf 46734412128323) (lf 139104060407996) (lf 16644186232)) (node (lf 8412490009117514285188) (lf 663629) (lf 3359011) (lf 136355146301546)) (node (lf 11745452199) (lf 55531981545509) (lf 3408225) (lf 11745452199))) (node (node (lf 1695889) (lf 8389107741) (lf 7315529777) (lf 17046741118)) (node (lf 14832378013) (lf 1663051) (lf 140754603065534) (lf 98967321215016)) (node (lf 26940786663461) (lf 12765696389844770185242) (lf 3211569) (lf 26940786663461)) (node (lf 3557187619) (lf 15973531814) (lf 3342703) (lf 3557187619)))) (node (node (node (lf 303109) (lf 1499191) (lf 1941613) (lf 3219847)) (node (lf 46730922074131) (lf 12819292319) (lf 25233924214) (lf 15301927012)) (node (lf 725166411895472272) (lf 14832738507) (lf 3514795) (lf 12214550582)) (node (lf 4094009387) (lf 16913244316) (lf 3342661) (lf 4094009387))) (node (node (lf 79790579942186610048679940) (lf 16711622839) (lf 130307900350669) (lf 1089543)) (node (lf 12282224791) (lf 1153025970829459616) (lf 1007723) (lf 12215001142)) (node (lf 29140078370853) (lf 13893198023) (lf 3293455) (lf 16643981396)) (node (lf 3288719399) (lf 193520355475536) (lf 3375445) (lf 3288719399))) (node (node (lf 1417373) (lf 4228276267) (lf 69826438324271) (lf 1089620)) (node (lf 6107144219) (lf 55531042054213) (lf 69826975227999) (lf 17046839422)) (node (lf 30239321546787) (lf 186923151433748) (lf 3309863) (lf 139654620758136)) (node (lf 16040452263) (lf 1603336999258325028) (lf 3514795) (lf 16040452263))) (node (node (lf 1433759) (lf 12685058205) (lf 202317522141232) (lf 1187975)) (node (lf 1302559) (lf 58829979607107) (lf 141304359002361) (lf 125355600674856)) (node (lf 1333091880732508168) (lf 8389369947) (lf 3424565) (lf 1333091880732508168)) (node (lf 417827) (lf 136904835899561) (lf 3457393) (lf 417827)))) (node (node (node (lf 1351813) (lf 11437512780695877238806) (lf 68726792478821) (lf 3441021)) (node (lf 46732801155093) (lf 140200551833775) (lf 140754200363224) (lf 16644104312)) (node (lf 6644080675) (lf 15906611405) (lf 3211529) (lf 138550679928886)) (node (lf 4094009381) (lf 6376087583) (lf 3408201) (lf 4094009381))) (node (node (lf 756683911430455428) (lf 12416622761) (lf 139104127590605) (lf 1187973)) (node (lf 18143619768329) (lf 4765294659) (lf 1711436586065690716) (lf 1187924)) (node (lf 88253503491431971867082756) (lf 16040714439) (lf 3408153) (lf 15704342618)) (node (lf 4228243499) (lf 193520221159456) (lf 3490133) (lf 4228243499))) (node (node (lf 253969) (lf 11585104751533025017882) (lf 16040943791) (lf 15301910628)) (node (lf 2214830107) (lf 13691822212) (lf 14093884496544902398014) (lf 10201137176)) (node (lf 11342766243) (lf 14967054535) (lf 3457321) (lf 11342766243)) (node (lf 3288719401) (lf 129757943210148) (lf 3424613) (lf 3288719401))) (node (node (lf 139273) (lf 139100905971885) (lf 974899) (lf 11275395112)) (node (lf 2080595991) (lf 13826097355) (lf 141304291885304) (lf 139649252048936)) (node (lf 128105521160357) (lf 51133398294557) (lf 3359031) (lf 128105521160357)) (node (lf 33538661720085) (lf 59930565173323) (lf 3359091) (lf 33538661720085))))) (node (node (node (node (lf 9518817198302440767492) (lf 1387141674136010772) (lf 109411845445267746617638954) (lf 3408249)) (node (lf 1319057) (lf 4228309023) (lf 8523817079) (lf 589831)) (node (lf 12819112095) (lf 5436448837) (lf 3227907) (lf 125356405981236)) (node (lf 58827026571307) (lf 6241820701) (lf 3391803) (lf 58827026571307))) (node (node (lf 319495) (lf 104465886920854) (lf 7315693645) (lf 3383707)) (node (lf 1237015) (lf 17248542905) (lf 8389615723) (lf 10200743953)) (node (lf 11476967587) (lf 7449747535) (lf 3260685) (lf 15704342600)) (node (lf 12684992683) (lf 12913288357382577569822) (lf 3162443) (lf 12684992683))) (node (node (lf 9887797121271134814212) (lf 12416524441) (lf 1957999) (lf 12080021509)) (node (lf 1261025489527668744) (lf 1613893) (lf 140754468831452) (lf 15704342545)) (node (lf 125906229469349) (lf 5436465225) (lf 3178785) (lf 136354743648356)) (node (lf 11879702695) (lf 7181459491) (lf 3277151) (lf 11879702695))) (node (node (lf 9961593105864873607174) (lf 4094074909) (lf 1144045712696787118) (lf 16912449541)) (node (lf 6241361941) (lf 1477220814650114056) (lf 141304358887615) (lf 136349643374616)) (node (lf 12282355879) (lf 16644776088) (lf 3457325) (lf 12282355879)) (node (lf 797232803100295312) (lf 15973810342) (lf 3457387) (lf 797232803100295312)))) (node (node (node (lf 1089541) (lf 101167217803412) (lf 130857723322538) (lf 3506553)) (node (lf 1812127763) (lf 69823216672815) (lf 25233924214) (lf 737287)) (node (lf 2214846489) (lf 7315628109) (lf 3416479) (lf 139650057355316)) (node (lf 95669055742114) (lf 68725718556701) (lf 3178821) (lf 95669055742114))) (node (node (lf 1368199) (lf 136901614297269) (lf 68726792429613) (lf 3506559)) (node (lf 10256632915856606773254) (lf 17248526513) (lf 8523833435) (lf 12080021521)) (node (lf 29139809902627) (lf 7449731143) (lf 3211535) (lf 737364)) (node (lf 12684992677) (lf 6376104017) (lf 3342667) (lf 12684992677))) (node (node (lf 1286277) (lf 4228358171) (lf 8523735119) (lf 589829)) (node (lf 7969822186296669536392) (lf 55531042021443) (lf 1153060608667254972) (lf 16912449553)) (node (lf 8412526040113556504708) (lf 663625) (lf 3195173) (lf 138554169589866)) (node (lf 12819226795) (lf 59930162274341) (lf 3440993) (lf 12819226795))) (node (node (lf 1302663) (lf 68723570810925) (lf 202317522370640) (lf 139271)) (node (lf 12684861589) (lf 58829040083011) (lf 140754602934462) (lf 11274879016)) (node (lf 26940786647049) (lf 1810525) (lf 3309873) (lf 26940786647049)) (node (lf 3557187603) (lf 16712016101) (lf 3375473) (lf 3557187603)))) (node (node (node (lf 565253) (lf 11437260579116744491030) (lf 7315742821) (lf 3375485)) (node (lf 46732801122323) (lf 17114325175) (lf 3080313) (lf 15704342535)) (node (lf 1335331) (lf 15906480331) (lf 3547567) (lf 125356540198966)) (node (lf 7315234859) (lf 1826911) (lf 3211591) (lf 7315234859))) (node (node (lf 79791760533807327459983364) (lf 101717107875993) (lf 130307900350637) (lf 1106053)) (node (lf 819742003801809030) (lf 1153025970829394080) (lf 1007707) (lf 589841)) (node (lf 55528357437477) (lf 14966972619) (lf 3326223) (lf 16912449620)) (node (lf 4228259887) (lf 193520355475488) (lf 3391829) (lf 4228259887))) (node (node (lf 1679517) (lf 4228276251) (lf 13503584176538449985582) (lf 737285)) (node (lf 6107160603) (lf 55531042086981) (lf 69826438225983) (lf 92369177608216)) (node (lf 30239724216359) (lf 186922681532436) (lf 3375401) (lf 139654889193596)) (node (lf 16040583343) (lf 1603340847750348836) (lf 3309923) (lf 16040583343))) (node (node (lf 1695919) (lf 16980091061) (lf 202317387923504) (lf 10200743943)) (node (lf 2214846487) (lf 12175256455500821782594) (lf 17249067261) (lf 128654135607336)) (node (lf 1333091880732491784) (lf 6241869853) (lf 3473717) (lf 1333091880732491784)) (node (lf 417811) (lf 136355080077480) (lf 3482023) (lf 417811)))) (node (node (node (lf 1613957) (lf 104465954168998) (lf 59930565189709) (lf 3473789)) (node (lf 46732801187861) (lf 140200551833759) (lf 140754200363192) (lf 16912449543)) (node (lf 2886000675) (lf 8707854109071898132676) (lf 3227913) (lf 139650191573046)) (node (lf 7315234853) (lf 8523604047) (lf 3424585) (lf 7315234853))) (node (node (lf 237585) (lf 12416622745) (lf 139104127590573) (lf 10200743941)) (node (lf 18143619751945) (lf 5033730115) (lf 1711436586065690684) (lf 737297)) (node (lf 88255274378863047984037892) (lf 16040845519) (lf 3424537) (lf 16643981402)) (node (lf 7449468971) (lf 7181475939) (lf 3539285) (lf 7449468971))) (node (node (lf 385041) (lf 11585104750432842235930) (lf 140203773485263) (lf 15704342533)) (node (lf 4093878299) (lf 1630279) (lf 14093884496544365527102) (lf 10201235480)) (node (lf 11745435815) (lf 1630359) (lf 3506473) (lf 11745435815)) (node (lf 3288703017) (lf 127558718357668) (lf 3457381) (lf 3288703017))) (node (node (lf 270353) (lf 139100905971869) (lf 1007715) (lf 12080021511)) (node (lf 4228112411) (lf 1679437) (lf 3162371) (lf 100067638165556)) (node (lf 6789194545579406164104) (lf 68725718605901) (lf 3408183) (lf 6789194545579406164104)) (node (lf 1387141674136125476) (lf 61030076801099) (lf 3391859) (lf 1387141674136125476))))) (node (node (node (node (lf 1335429) (lf 846777897163456660) (lf 109412288176133265261412394) (lf 3424633)) (node (lf 1450129) (lf 8523341879) (lf 8121147447) (lf 1105992)) (node (lf 12819095703) (lf 7315529805) (lf 3260675) (lf 128654940913716)) (node (lf 7181017131) (lf 8389369933) (lf 3440955) (lf 7181017131))) (node (node (lf 581639) (lf 12416639157) (lf 7315693613) (lf 3408255)) (node (lf 30238247673875) (lf 17248542897) (lf 8389615707) (lf 10201735192)) (node (lf 11476983971) (lf 5302214727) (lf 3293453) (lf 16643981384)) (node (lf 15906218155) (lf 17114587343) (lf 3195211) (lf 15906218155))) (node (node (lf 1286289) (lf 16711622825) (lf 8523735147) (lf 12080685108)) (node (lf 119307280507029) (lf 46734143692867) (lf 140754468831420) (lf 15704662122)) (node (lf 125906229502117) (lf 663631) (lf 3211553) (lf 138553766936676)) (node (lf 12819243183) (lf 13060772240729089523746) (lf 3318163) (lf 12819243183))) (node (node (lf 1302673) (lf 8389107765) (lf 7449976913) (lf 16912523388)) (node (lf 10805813397) (lf 1477224663142154248) (lf 141304358756543) (lf 138548666662936)) (node (lf 6715398561535624495238) (lf 52233044189259) (lf 3522861) (lf 6715398561535624495238)) (node (lf 3691421747) (lf 15570878630) (lf 3309933) (lf 3691421747)))) (node (node (node (lf 73733) (lf 103366241058964) (lf 129758144315562) (lf 3539321)) (node (lf 1220629) (lf 69823216672799) (lf 25233924214) (lf 1106010)) (node (lf 2214830105) (lf 100344827939109294114947140) (lf 3449251) (lf 12214403126)) (node (lf 128654538801323) (lf 16913244364) (lf 3195205) (lf 128654538801323))) (node (node (lf 1630343) (lf 12416639145) (lf 110016824868412175078228012) (lf 3539327)) (node (lf 10671562903) (lf 855787295642878112) (lf 1040507) (lf 12080783412)) (node (lf 55528088969251) (lf 7449862223) (lf 3244303) (lf 15301640276)) (node (lf 15906218149) (lf 6376103969) (lf 3457357) (lf 15906218149))) (node (node (lf 1417349) (lf 4094058523) (lf 8523735087) (lf 1089608)) (node (lf 7969822190145161576584) (lf 46734412161093) (lf 2089087) (lf 16912621692)) (node (lf 1368103) (lf 51132995510293) (lf 3227941) (lf 139653681234026)) (node (lf 16040452267) (lf 1603340847750594628) (lf 3473761) (lf 16040452267))) (node (node (lf 1433735) (lf 68723570810909) (lf 202317522370608) (lf 1187847)) (node (lf 14832345237) (lf 58829979623499) (lf 1153061708313116862) (lf 11274977320)) (node (lf 1333091880732508196) (lf 6241869909) (lf 3375413) (lf 1333091880732508196)) (node (lf 450611) (lf 15638241449) (lf 3408241) (lf 450611)))) (node (node (node (lf 1122437) (lf 11437512784544503578662) (lf 8389501035) (lf 3391869)) (node (lf 29139004497941) (lf 17114325167) (lf 141303956185305) (lf 15704580202)) (node (lf 2617548835) (lf 14832738501) (lf 3383707) (lf 128655075131446)) (node (lf 3288703013) (lf 6376087631) (lf 3227975) (lf 3288703013))) (node (node (lf 79791760605864921497911300) (lf 136901614297257) (lf 139104127639757) (lf 1187845)) (node (lf 1253401) (lf 1153025970560958624) (lf 2072701) (lf 1187912)) (node (lf 55528894308389) (lf 16040714443) (lf 3211543) (lf 17046683732)) (node (lf 7449485359) (lf 1585318752055590944) (lf 3424597) (lf 7449485359))) (node (node (lf 1679533) (lf 3422904347) (lf 17114718443) (lf 1089626)) (node (lf 6107127827) (lf 97926681079912863791333380) (lf 14093884496544902529118) (lf 98966247473176)) (node (lf 10846892702916925472774) (lf 1531274456545656852) (lf 3408169) (lf 10846892702916925472774)) (node (lf 1450033) (lf 130307766132901) (lf 3375461) (lf 1450033))) (node (node (lf 927837191354318982) (lf 16980091053) (lf 1007735) (lf 10201653272)) (node (lf 4228128799) (lf 12175328513094859710530) (lf 17249067257) (lf 136350717116456)) (node (lf 101716168335525) (lf 51133398294605) (lf 3506485) (lf 101716168335525)) (node (lf 1482805) (lf 1925227) (lf 3506545) (lf 1482805)))) (node (node (node (lf 1105927) (lf 104465954168982) (lf 59930565189677) (lf 3506557)) (node (lf 99516339658901) (lf 1144019320927797406) (lf 140754200232120) (lf 16912539772)) (node (lf 6644129827) (lf 1695823) (lf 3178765) (lf 688200)) (node (lf 7315365933) (lf 8523603999) (lf 3457353) (lf 7315365933))) (node (node (lf 368657) (lf 16711622837) (lf 1067481769849749676) (lf 10201636888)) (node (lf 1261025489527685140) (lf 6644342851) (lf 1711436586065559612) (lf 1187930)) (node (lf 99517145063587) (lf 1712209) (lf 3490073) (lf 16912449626)) (node (lf 4228243495) (lf 6778806339) (lf 3359067) (lf 4228243495))) (node (node (lf 647185) (lf 11585104751532353863706) (lf 140203773485231) (lf 15704563818)) (node (lf 2214830101) (lf 1468216364241534982) (lf 14093884494345342271550) (lf 10201284632)) (node (lf 12282306727) (lf 14966907031) (lf 3522857) (lf 12282306727)) (node (lf 11215841098488869093392) (lf 129757741613220) (lf 3506533) (lf 11215841098488869093392))) (node (node (lf 401425) (lf 1135011022027194524) (lf 1007667) (lf 12080701492)) (node (lf 6375596055) (lf 5436448843) (lf 3187075) (lf 12080185396)) (node (lf 8560118005452542083208) (lf 68725718605853) (lf 3424567) (lf 8560118005452542083208)) (node (lf 1387141674136125460) (lf 61030076801067) (lf 3424627) (lf 1387141674136125460))))))
set_option maxRecDepth 524288 in
private def p2476952 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12ec3ac83d08bb718242ed453d8c1214f245ec4f7116922ee27b849e91730a1c10c459d8c12167244cc281113122de25584d8916b115c27448b3895a20ea458c7e70929227644e8764915f0fb41f245f38bea17ca456c34d05c522ae1a688a988da143c2f848a7891a20cc1a848a5828a228e1f783dc906b20d41a9482388ae208a450c4150bb91e260438085047e1e22297c52f00c9227e44d889d8fce12322e9c4f5108917462e985d09137129420b84ba9133029410c489789ee021c042829504660ada430c4a9097d1d9625488608c4700143b285448bdb188c31285ec912b1f942e548938472033a303c5bb0b9a143e28786070929224614a84ea90570d8c415488f8096011c1c848838956220a446c3ed07b11e363c68064911716ec405848c9113026c100457f8c1215fa3dbc13703fa1edc3c0485790ae124a405c80b0c0d2136035884d0815221e1698350910b021c041823710a1220e22384d68fc30ef420a84470fc20f42436c241093921ae42086ca8bb3058c1f545d782c60f9a288c3530a2216e228bc6230a2e175c1e8450d8922181428685d907a1208e41183cd0d8e17761de83d08a2314442ee83d09047105436343cd90461b2c1e68247047e1aac09b86ae879b1b1c1e6850d10461b2c2f7886b093a13dc3698415088e11b41a686b690d71b1c09583cd0a1a208c365886b10da1aac09b86af0966189c2f7857d010e021424b82b9056e09d414086cf08361adc44184470da60a5435981ef042e05ac43c48838502220c3e886b3052a1364369488382d611ba440c1ef043121b60438083110121ae41186cb02561b1c043808310d61abc09b886d0d5522061f8818290d711dc1de823f10d6082435d826104ea1b3c20d8383079e13043acc7590bb521fe116820890fb0fc4355487b869a11b243cc34d08e9208e41183cc90ef021c041815f02f921d613a820e90e70ef420e82d5079d21c6047820c90df19bc31b8079012602643b347ab8f5614f2436c3f1048e060a435c6b710d30b4c35d43cd879a1b1c2ec8867877a10541e743cd879a1b1a280c6130a010f362ec83bd079a1adc42e86ba8a5b14b40324865812e07fa431c41510b9147e28f804490c3099c25f484f82be213a42fc09b06a5217616983ce90b7099c25e44ff8f860f3a27ec4ff09f92166246809b10af18343e2835290ab026c0ff475b879e1d6c2ed4189879e1f041a84187830e06241b5836901a6035c17982ef0ecd214e23d809b026e08022d2c6110b4921460af81808f9709e43e5484f845e0872426c77305f5212e27484ed05321dd2424c0310189211e1cc873c908b0a54276484384ea082a420c485091920fe41a835482b3056411047cd890e1f322cfc5f50b3d20f620983d890771f2426b4839829e0faa41bc163044120d624a88338f721812418c1ad00b120be0a783e4905b0d8c124849e9057090c24f482986c6127a413c7b30c2920961b184a08ae315c4411c50d1043181424a432586460c9240ec0150022208229ac28709b5142e032850b0a6920061a683b88fc3207426b47b190020ba22dac6510c9a1f842da850d0b361ec22ddc34d07650ec61d882e88a2708042bb85130b760d52410c38306ad207e0f382008c1f09d4264455f8c1e05c428ac5150abd15663048558903b1ecc2eb481b8f861e0240cc39d09bd205e14a87d6902b1d642b948138eb216da408c7ff0aad203e1d3880d88c213a23e3c15f0f8d07460e880769017143c2e64809845a127a403c39d07720c9619284d6900b08fc24f48038c3215c23d8c015001e1ec2400c59b0fff18642ec47fd8c1a14fe2e9853e8ff7143c30347f98a1e181c24747f7890e12423fac2810fa1150630985408fe712443da84da8fe309d411382b28ab714442ad443d887a01623f7c4f70fdb0fc43f5c24709391fa611782228fcf18143f2c6190c2d1f8e1f683e28fc3005400883548fbf07a4100457b87da12822aac57b0a2e15523eec23f09391f6e27b849c8fb30e6426d47d58faa15c23ebc227043d1f56286855702e11f4e117829504451f460f782168aab15540b847cf888a0f923e6c605092115e628a85788f9709dc02c47c98f6a12423e3c22904411f1628985ba8f870d543e0c5dd0bea16e23dfc2010f7b16ec2e985768f77166c3dcc6190b691ede3b485748f6b180c3d9c6250c451ec61a682e88f5f0f4c3b884928f5b181c3d5c6090be11ea62cf85f50c15154630085508f4f13e43d2c23309391e8e12c85838a2e160a3d0c22704411e7e27a84c48f3b07a43cdc013002208023ccc233093d1e5e2d0855c8f2b0fb424d4793889a13622d0c5130b411e462cf85110c1612523c7c431098d1e3629785978c02165a3c5c4930edf1dbc2b8478984ea0ae23c3c22d04411e160f4826703f91e0e18b80588f030b4c1e9477386261dca3bfc5a50c2216323bec3dd07b60c6416d477586761dd23bdc3bd082a100a3bcc15b07e20f9a3bbc48509b1178631285e08eeb075403b4773862a13123b8c5d90edf1864302475f8ebe00123b6c08f06a51dae09583de8ed314442ee452d8a5a148602285038a06148227ec4fd00091d9e002804509fa184428f47658c2213f23b1c6250af510e621c843700b11d86244828709b11d7e03285010c2614b23aec52d00c91d6e25d87598a1e186a3abc15f07cd) (ReplayFast.packedGroup 6 0x254e1b1895186a6026c36a494f8cf2190435481e9110618a431384830a9615944a383c5030e0dac1b480d301ae035417782f10a0a148c2978263051209624a6c2bb05b1252e24786f6883b04dc1de848f0c0a180c3ff88030f660f4420e88c892930d34223846c8fc304dc3f049478786159a4a2c111077519c633886e692870dc44a0c349076524fe1ee83d9035e052249ec0b1043d24ee131813303f924e6119870e926f0d3439249358e0e1114497493391061cc2497c431081613142638773125d24c621884c5098e0f6418b892f81e20e421a1c09b06de0d4a198c2870432085c05480a7029e055428283e507ce14bc22282dd05e20d0c198492d83b611ca20ec4db09ae114420e841f04ca24ae1458929851214b2493c34d05cd2496040807d0771248e35f80090b5d248632a868d0d7a1bc439e813709222444302491f83d2159a2f0c5330bc2061c201491d895e12d43a04279898a132413c8438923714e42974919829e05ca48bc5670c4d245620984c49227044428485488b17044417b858b0a9124460f487b91006159c10088c9077e0f0404e809504c613f428f890f8702243616a83508b530bdc28285a892030efc480490b8cea1a9448386de92131514088490786de0ecc1da83250a4a152408880db01be0dac1a985b70b851a7e26d89070b9a172c2b985650d3e2322483c4db05120a2c0f483b3076a0c94085875d0566161413087cb11920bf42b785330a620da41df83bd05ed241633c86410d52121426d828b05121234481c36f0c0a18343dc85650ace17441a9836b06d20efc1e083b301160c843af490187821d7a47ac58505ed1a8e1da8807070214b234fc24d06d51a6e1b9873c8d2f198434c86c90dca0ed41d9810f021a1a4e1a583470a591a0e34186e88d1f00c40ba468b86e61d02343c1cf03a604a20b0c16107d501d603a83350822069c0c646838a6a1b6233fc4a7094a1cea33dc3730e7519de29a88830e2d19ce1de83ce8a6b122429a4671869a00c41734667803600641064029810600a2321c41708461d0a31dc4a9097612f413383730e0518d61b985ae8c6312a43b284bb08461c12312c2670952108c309881509791866017802d07d5180609286008c2704dc3c24609841a082c0d6814a834f102c0d384108c03068c0a4400b8ca6002a2ffc64b0bfd17f633385fc8bf7198c2fd45f58cd617d22f4c65f0bd1175632785d48b8f191c2e345c18c7e17022dfc65b0b7d16c632185b08b5f195c2d740778c7601da2d5c63b0b55169e31c85a6803f18cc00f4589801a1622014c017005100e600b8038801f01ec007403380f600ca01bc07b006d003e010800e806700840194037804200da03bc63500ed0026004807680171a2c00545ff8d06002a2fec69f001517ee34d800a8beb1a8c00545e98d2e002a2eac6870015171e33f800a8b8319dc00545bf8d26002a2d8c67b001516be347800a8b5719cc00545a78ce2002a037c06f001501b6036800a805f00bc005402d805a002a00fc01f00151626318800a80e301c4005402b8056002a022c589008900162c4800480cb171c03245258bd21492284c5e90a11141e2f485068b1717a42d545058c0214122a7c6010a9d14e630085388a3b180428e45858c26169a2b0c6130ac11536309854c8907182424145678c3217f22b2c6190b81152e30c85848a63189429841218c4a0482299c6250b7d06862c581a0866317d4198430f8bea0c3a294c5f50a51120e2ff84828a6317ec24143c78baa0f1a198c5b106610c3e2d7830e8343159c0d045298aca0682090c54b0241019629980648a4b14c403240458a520112291c523008914262928044800b142400245078a0e0012282c5050009061e25981868fc312ac3f0475988461d62403c485100d22ce24288b2909700bc425484d891223d23f5c4f310991d861f987ea8157008c055411180fa044216fc4af0ec1077e03f81de8277004c09d413d802604f2056c0230159055e012815685b3009c16f42d7802a0b5a01ac01505b1003e00780348067003c0194037801e00da442c4a30eed1e2627c878880770fc44424029805200ea050c0190141028e00c80a283cb021c0f24039805200e2089c08502251dd60178774816b00ac05a4167805a059a16dc01d05b5053600d814c8297006c0a541498036052247fc2e107d517962fa85e48ae718242b945e38c32178a30bc6170c0914ae295806491fb042c1dd48fb85ce0ba415d82d891f30e2413784be91ef070c0e0821691eb0a3c479c39f09b5025e04b826f03fd23c6199840a8a4f01142e3852691df129420b84bc91db0dcc39645018a0200122b5c3731135140e0ef80450a0615aa2c8c6010b2106ce0da81b3042d23ae130808f03fd163e309858e91d3105439848e785ba0f8a472c4a706e612ea30bc6190c2e12f2471c45709e122ce1cc88b291c31f942f748df8826103246ec15f0439236e0f7828704b523660b1822491af0154029843e91ab186c2e68389097e03841da48d388ee11fc468c4910ede07f2467c20d041203b4050477d8efa00741ee45fd8bfa120a466c2d30e41074601681d091970ea42764611902205c2295c6110a5523260f481fc8f830d443e083d2918f13cc27448c5894a106c25d48c3894612ea460c42305a622fe25d881306a116de30485b68eb3)) (q (ReplayFast.packedGroup 6 0x181430185650f660dac1b484db09ae09542228567125e0ff4383425786de0e6424686050c0615943d9836b09b6035414482551205034e380870306de0e64069870504ae1c0c1cc8883126a135a12bc62d0ba216ec37f40d386de0e64356867d01a60d4c2d987b90a661ecc2e5836b06d2220c26d84d707660354194828904aa0bfc28585310b5a0efc17b40d386de0e64356867d0c8a169406984db04aa0dac2e185b706a20b4c37f40d383ea07cc1b786290c4e18ac2db856506a20dac16682d504ae034c12784fd0a3e04d421381dd0a5116961b783990d5a19f432285a509b614d426b828b05121bf4119849f06c61b5c37f809305a60d442d985330a620da41df83c106521d7a2d2c36f0c52189c31685b7090615942e88351077e0f041de836b06d20ecc16a80d7064216a21a4c4910c0a180c3dc85650f660d441b5836909b6135c06a8301065224a2031c44705bd00060f4891d000219a435086d10df61d5439b874106de018c3a984910c0a182c30687b9100615942b385f30ba2217c1a98351034a027404a82bf0b4a0e5c1cd86230e92195c46482610f1e1d3c1e2850709fa15241a4851e8caf0b1436886a10cd204ac09683df09fa141420984310a3e14bc3a78305089611b2311c1371221169615f836907660c04190851f0b4a13f41e282f680c71cdc1b786fb03d2018c3a4853b0dd2163e0ec841d82560ebe1f6877c83430dbc0f481d910be04b409985b30f7214cc29885cb06d60da41d980d301ae0b0c17f876680c707a409b81d9105a1ba2000c91d120a06840008399073e0e7439686550d1a1af439f80630e72124430286030c1a1ee440187b30ba2188c3ae852b0a8a0694102885f06a20d4c04e852106930c144a24205870a0e0429041a583d224ea000c1a509221814301860d0f66174426b800100c61ce439f8445125e220c39d406389162482000c4db05120a2c49284d70aca1ee40f4836f0d06241c2b3836906a20d4c1da800100c60ff4180809d0b150696482872d0e6a123c3028603100615943d984db09ae08140d2872e86630dc42904205888a24bc49941a58d121ae432886530d7604dc464841d049a1cc413c836d06d5068648e81a10e6a1cfc3a88399034a136c29a86830e361b9c1198828834b0e641b786650d3a07a431486270c5a16dc24185650ba2217c1b4836b0dce034c06b80d506c61f8449841a183d224740d081a507320e7c1ce872d0caa1a3435e873d06621ce4311875d0a56163c29d86df013608140ec885f026616e42de859f0af207fc132851f0e4200c4167834905d1081604d81e9075e0e141c0851f04c604cc102856f0aee14c43e2853f06aa212415f82d68c470a2426c844508a624bc39d453b86c61e52198c39903d204dc19881d90c450cc61cc83af0c4604dc35e868d0caa026c488853b10921c820d2c1e9123a14d426b8445034a1cb432b86bf0e7a1c4c1198883093e1cec1b1892f04f21b7c390873906da026c09b82d304021ef41ab41a5923a135c22284db05120a2c0f481a50e661a64364836f0d06241c39385cd0b9616dc241856506a20da416983fd0e8a24bc3a541a5923a135c22284db05120a2c0f481a506de0cc4341893106c61b84485892f0b9a172c37184830aca0ff41b4468386de07a404d885f0b6616f4299857906d609340ff4331826e0cc41b181d912161b6c317c5cd05a616dc1a84331893e07643cc82490d05076604d87bf10bd069626b84450a6a1aec32986b90d121c4411981a50e6209e41b681d9125e1cba0ecc4db050204dc34f41a587ee24ca0d0c62d0ba2189c2b286290b6e07a419887330cc21a64364873d06de0e64241885f06d60da406980d701aa0bac3f08745030e1d2c4978431098e131420780f1034a073c1c8818d062e04941ef41878586189c2b2862f030e0f1417782f107f6140427e851f0eba098c09981d903411f8616183bd0782140400285470b5a04441db82ff06420bda198c62906620e6439687e10e720fb429e85b709360d8c36f8721013621241d7885e86630cc439687e10e7218a42b985b703d21e541b186df013608040958355058a25461f683dc922f0e044a047e18d7e195c31485b703d2245c1de873b04f20db442f8623905a1b7a198c62d0ba218a42db87e10662188c1b7885f12620d8c1d9834d0db524c624d8953093d188e397873112a224c2198c6290b6e25541b186290b6e189c0f489470c5a17442b285730f360cc41b7848306d6217c1da83c501a6035c06a86750c460442198c6290ae607a43cd862d0ba2249431389470afe18ac39786890dba1c7c24183c507da1e94198871092ab126c24f895106de217c4a9c24907da1b824a8c3ed0e5d1f863f0813703d2245c31485731192098c13281e904021e6c31685d10c4e0f041df895106c624944aa809b12a5255649286bb0ca61a2439886dd0e3e09e4048836d0a0a0ecc1a4852292a318a42b981e904021e6c31685d10c4e127c4a8809b04921a944a9c6751221254635d86530e6209e41b6894f8b761c7a482c1e90df21bbc3788399129e1bdc3e484d7088a2414379892f11061bd2482c3991209253e37883990dde0dbc33c86410d5207a44a786f512a216cc29987b30a620dac1b484db09ae035c06a82c305121114194892f0a5e1bcc1e0850492a3254c24f824912a1) (ReplayFast.packedGroup 6 0x14f43208699089a0c1c2bb813303b115de330809b0a7a02dc34b85cd0b6e15da320c09b0a7a12bc249863b0c1a174449a426588620f7a0fdc1e904ca2192030c09b073a0e7c25781e9092618ec3028061100607ec100453d810201f403d83bb018a14f42e6463b813607a4249878b0c0a18343dc88030a7e1e74100812d12c2008c01080c08b171ccc445871e8a7712bc26d828b0f160fec24886050c1a200c2e8879d076a0ecc088854706961482210c021124e1a120b7c4af0d4605ba1fdc4910ede1a7a127c11112e9000600084a90a761c341278700832b09a425e819504b10d26227892c860f0a2c144875c860707bc45c42c389b60a2414584bf09760ecc49a8269060e14b2127c6ad0c8a0e0c381839906921c2421086290c4e18b43f285650ba218ec25f836b06d2067c181826b049e011424185ad05860fec17b832107651086381839907061ab433e86450a6a136c26b86fd05160a244978705084218ec25f819f085209ac126852106d61d7429985c91269108630d86150a660dac1b480d704aa0ca4480848286930e641c186ad0cfa19141a484210c52189c31685b70fca15942e884bf06d60da413580d701aa093c2c5848286930e641c1848d10ae181404c87e5069209a425f44218732136c144828b0d5a19f448385cb0fca0a2414583830d5a19f432284bf097609a413587f90b9a18a421045458d5e00242e34421926a14ac2108545060e251229dc0010c821bec29d87368b170b0c1da83b302220c842a2858b078a13f22c5c351076a0ecc182858a8cdb0e0c476464183d2000413384a90cda1aa432086790de20dcc1cc88470eca0a2c144861b0c2a15cc29987b3119207fc26b86ef012a120c1b4811b01f519b600084a90cd91e8e4928935076a14ac06f890885ff0e6449a83b30eba148417f83688cdb07a4133866d108e195434686bd0e5a0e0c3b286150b061ecc12c84d909b61e4c0de839f0f45211e1b983990eca209c26d479b8c3618543fd87b3091a211c26d466d850e2594336872d0e220dcc3b2861b0ae6184c497872e8cdb07a413383830eca186c30a861f0ae614cc3d985d10f36232434f81a503fe04b404a895f0732135c1b4848306520ff4161897d05ee16b4022866d000925f617f83b292bf02541c187650c3e174430a87b30c3616dc144828b0d1a1af44af496592ca1cb4399837312fa1d9207dc32905861d7a06cc0fb011a03624b6c0fd12d925f630d87fb108125ee00485b092ef00242fd409791f2205404b4941870e2502210c52112ee1d72176c289051607a4133839d09aa14bc3ae85050a4215841768421078610024bcc44d09ad25de1ce8935064a0e1c48983b892eb1a4c1dd4973816203324b8c2e90d69195e144828b0cad25ae144828b12d525be46481a5025a1d9a4b5c4910c0a200c0d285210eba0e744b546578a42195a4b6c1e9034a07fc284808b0a8603624b5c6290b9a151c4b5875c8f171e2c0d2496b864a04441dc453b87061d9430d87fb0ae607a4133848d03fe184c3a9809b0e9214ec374411f859e1caa021c1e90c3618542b984830b06096c12c811f07fe062c021813301b2025410147a383d2099c292852b0a8625ac3b284bd07160e3428f81a5032a1e8c2b7496b83d2186c30a85730b0625ac12d494b87fe062a40ec39f07061d9430d87fb103a252a4b5c1e90d3e07fc04a80d892d302541a9481d87061d9430d85b7103a187c2e886150f661fec2b981e904ce1234464869f034a07fc34c86c9025a02544af4967870622724b2c3830eca187c2e886150f66186c3fd85730b6e0a2414581e904ce232434f81a50f3607fc0968095091a1a64364895f92be24d61ce893492bf14ac4af875c92c7111c383488191021bf24b0c52b0eba081442b80990126257e28f82cb0a0121261e083bf0a0115de102885e876315dc29f87c50aea167c04d803105a6221c1d8884892b7054c295875d0a5e141428f82050595255e093818c8d4712443028803034a1a7c30685d10c061ecc257812d03f6255c145828909aa1a8a4aac2db07bd254e0b1802c92770eb417146a392760444351416f83d2124430288030402026c0d2869f0f3618342e886030f66182c2ad877709b60e7c1ce816f0a561d742a2851f040a04441a583ba838301ec03f817482df06dc0e0816e878f159c1aa82bf078d114e24886050f7225520fdc4910c061ecc26d839d073e136430288030d3e152c3dc812d002607a44a9854b0f7204cc0968137002607a41c082050a4e1d742b38453037a0f1c15f825903f60d524a9c95312b60d444aec2bf0acd256e28385050a8614bc06c81bd04bd2566295875d0a3e081416a835692af124430288030d3e180c3d987b909ae13641cf839d05122556295852f0eba147c10282cb0a0a254e04a885685970b2c1a8491b843223dc48d80aa927715142a3852b040a24d619283b29267172c2dd4931905a1b8a497c3ed0f4924a616983d49243111c3a14911849208cc36c490b85a60d5a482c82d0c7d240e41686e08f7f16ec39146bf826e0f4234fc1e904ca02740ff4657889a1d722b0c5410ac2062c12e808b01b116a601882e88b4b04dc3c588c88a5304dc1ea4257889e1d72069c439098d000648e80010e1a1c0437586450cfa1ab4385870301a61c2412b8705091a1c04381836f0732))) (q (q (ReplayFast.packedGroup 6 0x1f942f985d1037a11b42148423049e24f436b424f869a00c42d485bb05ce0aec1c48383006b00d42c885228243003c38682870dfa0a2414582810dd6000408f86ff069a1ab433e844d0a16166412886d70062093c090861a84a308cc49e424f895e06f4144867d0d5a0a2c226852b0c8a09442ce824e84b7077423a4251895e06f42268445069a1ab433e8645006216a417382dd0fc61c1431882d1071224aa127c5cd11aa250428f41bd84d205b621584bc8003003c000870b09f2047a090c59d0a75047e007870d023e0482044c1ef0432246c044808d04b6215a08fc7090e021bac356867d0c8a047c0a8c3990e05047e1a6848d0c1a174430187b30c16156c2f984af122e16ec26d84d7070a047c226892b03ba1a3c0ce84748243003c37f411f895e136c26b83b905160a2422680e30d45003e021800f023e15e4310868b0ec9047e39b83830eca186c13386fb095216dc0f481ff012a1a7c36886a10cd20d4424182bf023e25ba007c04300021d5427c80430df61b44350866903d21d4c39b848f0c0a182c301860d0f160fec3ff88030ab617440b68749026e1694311820104a211f404d80950f020f441e9830b059a0d3c29185090a3a14142a4800f024205d40a8846b049e0ecc07c83ba82db010c3aa82ed0df61d4c247860d0ba2180c305859f0be6181440187b90e6e0fec3c581e9000205b41b684c3123a25a436886a10cd20e041e486d10cd21d3c2988351057e0b141ef8601081a11140de85230a4e16442f382d7085e21ea0dec34b061611b20b6c755123a1bec1fd878b0da21a8433481e902da0b043a78307012a06f41c0c53106a20f141e18505023e148a183c1ff04c2132a160c6d30da21a84334866b03d2114413087cb03fa07fc17e812b012a25bc1ef853105820b141a8893b0e5505b637d86d10d4219a40f4841308621d3c0b6809b012a06f429883c50786140428285470a460d2c1dd80f9022106f60de83c50a6105b63a783c90da219a4100835506a60e041d682050a4611b423a85950a621644197816d07860b5c16c82e685db010c3a98737091e18342e880970b761caa0dec3810a4614c40d0c3c30a09025e1b7874080c3219c3a7404380c2010c37783830eca187c2e8863b07321bc2021c061012e12bc423826705da0e7c1ce81a107061d9430a87b309b21a3435e81e90c2a160c12c81bd00ca14942b185430085068625781a085db12bc26d862704071f940d2c66d0ec904b640a8764812f025c1cc866d0e5a1af434687650c3615cc30a85830c3a17940f4826704060e64257878503fe069434f812d012a0bb217fc765031720540ff4097812e062c30f85d1060e18543d9861b0ae6069417f8689070616ec34243078d720e0c3f042ff84ce07a42b981ff05fe0e2404e80df0e3e0d341db42ff895e135c0f482670ae6080c144828b0f460e1c32b418b85120a2c13384af0eca23e425e83870706194435c8689085624ac284844d0a92135c31685d10aed025e144828b04ce12bc0f480970316186c30a861f0ae6160c29987b30ba2080c3c281ff034a135c096809b0d721a24441844d060e24ac2b0837d05fd062e25781e9012e0a241338765097a0e1c1c183730ca21ae43448417085624ac293844d0ac6135c31486270ae6152c3c2896d0315080e00880130405207603f84728fc3020403e83b68d270204349418b84ba04b40c546a3924a10841dc463b8b761bb2030c061000213e439a873f07320dbc31d862d0ba216ec394463b86de0e64366869d0c751a0e01886a28c7712bc0f484db09ae220c14582890d06113431d875c8f3b02c41b180ce8edf02c41b188928d4716a417382c705b11a5e086852c830f13e438d406180c21a5c37b8267095e07a40c3873307061d9430a85830f66096426c84db037a207234bc0610d2e1bc41b9889c8d2f01844b384af030e0686423872c830f12bc4b2413387be1804207406182661f2439986c90d3219843a886f70c5a174431385650c5215cc2db84af03d21a7c030873d06de06842b3836906d60bac06b80d5030e1f843a587450862103c30083df058a0d42320c34d0b51162e3a583bd0e8914ee173894d0b51108608885250a910f1e018833185ce2534174416f804e1082099c4af03d2018426d84d705160a2409986a90cf21bc437b86ef06de220c22683070b0a216429d4133895e136c144828b09ae05bc09986510d721a24399872d09261e2c302860d1006174422681fb060e14843498371076504ce25784db0d0604cc39e838507020f1a0b7c4af09b6135c0b786510d721a24399872d089a21041838605100606942c58375066105be25784db02de0dbc1c283810caa1a3435e873d09221fec4b5416f895e136c144828b09ae07a40b7873d0d321b24441844d060e18ee2c2853b920e17342e585b7090615941a88369057e0c0417b416f892214ec30685d1124901861cc839f073a195434686bd0de21cb439e80610f1612441fd816f0c1a0a2418385d10a4a08142a4824e88a310c426543c7813612bc26d82890516135c0f484930f16181430687b9100617443ce8201124a04dc096863b0a4e11441e3457782221a4c1dc425b84be096c0c981bd040a1d7229ec2dd05cd01861ce839f0c760a24030416f89221814401879d02dd04ce25784db05120a2c26b81e90136) (ReplayFast.packedGroup 6 0x9b4003802d005e177e22b83ea8a271f0424744e18416083c120814a84db001c13e85f500da00b4015806f04da17ec3c3823f09f21324075829f056509b6003802d0056210410387a10bfd081e003802d005e180c3d982df025b11141f5411d84be04740ab404f826a04bc3b3401990660d5200bc09b003100360968784800f003400b8007046218fa003c00d002e001c1138646809b115c275401b885a09b44694007800e006c005401d9006184a00dc01d0cb6005c0068007013608cc11785fb0b6204dc24a860510061f7a00cc2d30f86136200bc64f0ca6001c00b85fb001a013c31185c1003a196c24a86050f72001c00c85fd103a171c04d83b080331f943dc801d0cb60064003801b0706013448582070136171a027c017001a013c10f80b106c9013e00e865b0c9e194c16980070bf6003414a866b090a13842fe881d009e0d92270c0070b5e0de44534151873216ea00bc64f000e002c00e865b000e199c2e382d3002e16c40a885df0f8a0d441b785ae82a3007432d82d309b214a404e8095084e054226cc1370a2612043c0425185920efc1e9404f800e171c027800e82ff13e424e4017801a005c00d83f102fd013e00680b102be0882026c251009e013425b827e84a30984003881d0bfa0e0c430407581ee03e426d405187d60d7c278401d80a2198c00e801b12a10146006800700a201d42fe861704a101d6028800d00ea094614a866a80eb125430187b304a2197c028828109c2111c3bb4051803a006c1ef84130c9e014422288aa80a3007400d83df009e001c028863309b206342fe84410c2e104433584f100ea0bea26cc01b09b20064318866b090a047c106800d044e047a319c00d02ca0fac1ae82248c2f18cc00e801b07be104c2708617108118ce00d801d0c9e001c1ef801904c2083c2e386330bd2094435146338826013c02883f70882125430585f310f6003422284470cd60a54318c4f509d513be25484bc89c3001c25584a30bd209442fe44d9803a006c4514493858e1d9a1d8c2d306a90a3e1bc84a7097d06561bc835282db111c45b40ff81360ec207dc18b09790226244828f043203fc26d407784da05b2006c64b00ee065407d84930cd6001c2fd84e1095e0a1c24486390c66003424886050c06152c3d98763102a13643c9808889c3001c0054493800e17f440e80070bf619ac244801d0036124c08f88a30cb5124e257828703de122431c8633001a124c30286030f661d8c29a84d90f26086407f88f7014e1d74424856681f7001c0ca85fd00ee19ac325881d0b8e13bc318800b073212bc14381ef091218e4319800d06de217c0ec85b30f661d8c299853109c208641b4811b11ee02a405380fa8c63001c0ca85fd09f22412277c0070b5d0bd61c584ba832b01dc33584af0c960a1c2448007032a171c42385ae83730fc4250419580ee19ac32584af050e07bc24486390c660064003800d0036216410785fb04c2124430286030fca152c3d98763097e04840ca8259109a1e4c10b83870a3e06e4295407789de18c403b42ab857a0bd203bc0070c7617f403b864b111617ec2438893055622042e3489380ee13aa445c4f709d518ee03b84ef09ea18ea277c0770c9613a400384ef0b8e13d427b85fd0bf6121c440c00712ce002a277c0190036083410782ab054213ba155c01900360834155820e80ef192c0038077110217ec2438299075213b427a85fd091e18143f28457000e197c31a889a806f00dc0604881853213dc46548658136120a42cc0190036206203bc46300ed20c624785310c0501de2308076903b006400d8874903308fc1064815895e0a2c47947e1889a20620d9c1b308e51f0630187bd8f660b7a3d1c4af09b51e7645884ba8f170a3447b87768f07043c1dd46a384ce17f22b8c09b0ae207fa34bc50f0c51188614b84ea82a304dc31c8633001a054431087808caf0efc1e084fc876304dc1d882008a2704dc1698512893f092c24f463b89d618c61d483a7052e01da311c019002e25ca310c3bf07821d9a2f3c363049212822eec2d3026e1f0216ac2d5059a1d9a2d2c5310c2915fe09c85dc886b10d4219805884f7131c262827b04fa1e0a2bbc4c7098a0f6c07888308ac311b43d6848e8a8705141ed453b8ffe17ba293c48103f914760a284350866082410680ed00b110b6136842d097907ae1e081eb0acd130e116821c8907099c1bc846b83fe1ef41a9443d874e1184278442f89ee20b20dfc219037e086a0bfc15f046e05fa1fdc00900550ede040807b12e10eb61be837f12550e0630a853306d10d3e09b88a0861700840128691026e05c2183c08110390a26257828905db113c26c42c1887610f215fc1c1026e1b02128c431003600741ef415185aa1094294411f801e1c340a8811e849f06f4090851f070e10a425d4121871209ac25f411f8002003c08f870d095e1ab432286eb0dfe0d34014812109b618a4313862b0c5a16743f285f30ba206f4128846d0852108c382824f0dae09a612483630af5094625784db0c4e1f940de862d0ba218a42bf86ff069a1ab433e8645089e113412886d704921b5c356867d07660ee41c4810b08421e7407a888084a30d342dd894107720e2434b4121801e1c343758001023e1bfc1a684af0d5a191414082870dfa08cc09084d70c52189c315862d0b3a)) (q (ReplayFast.packedGroup 6 0xfdc211834d025e003c24387f70c0a182c301860d0ffe1ee43f2859f0ec614fc2e880c30152086c23f864b0d75030e173832d01860c8a0a6c6cf08460d3424a860b0be6167c236844507c60b74171408380f218dc04188c5032e0e24281412f8d6e0d340a7812f07d60b740a686cb092a182c2cf82e390d20b8a191c66f00f20b0a054c66f00f202a405d83b906460b0e2f5845482d7003c369888f00d2019c03584f5009a183c264827b0a8905360a685f10d6e0d340a7812f07d60b741f283f10d5600c4173859b0ffe0b0c0b5800f0da6104c21187eb0d9d05ae0a783e507e21aac35b834d08ea05ac49486ba85870d3401882e70b361ffc36383bd082a11d40b583d0829b1adc1a6814f025e0fac16e83e50b3a1fec1738495006221f4365412f801e1b4c35b844508ae1b1c1a683bd082a11b42f885db10c61aea08ec137001e1b4c30988c90d9e098427a84c881b3023c130820a81070ef420a850c801f1d5c365806b00d2019c0978545090a133c00787570d96121424886030f660b0c04186a70c0a200c035806900ce04bc2a281fb102a07a425781690ec6152c3378079029a1acc143853505be08643e8839911ee1d7429785410aa2036408e414d8eae1b2c24284910c061ecc161881500d601a4033812f0a8a07a404186a70c0a200c3ff83c90cde01e40248637045e21dc095814d0d6e08041288115051202443af42c3895e04661ce8978810712bc035806900ce04bc2a281e90d7602dc248860d0ba2180c3b187b30c0a200c3ab86cb090a19bc03c863705861acc4268083048a1aac09b8201013a02542b388490a6e151c0558111037e201c3ae40838eae1b2c035806900ce04bc2a281e90922180c3b186051006121404380850106046409581370d5605f40a7821704360a0405282af11d6032a161c12f010a020c02382310162028c065411983ce021c042808302320804130808f055e2264065412f8d761d5c36584850f9204bc36783830eae1b2c24284a30cde01e403480670c6e01ac24886050c1a1f942e8812105861d6e1cc892289231d5c435412f911e09d426587570d96121435d808504ea021c3b382af0922180c3d986050f72089c359823b0d561d6c353866f00f218dc3b88135025e0b7c40a8289089a25823b8c4130eae1b2c24286bb092218143ff89290d6d1d9e3ad8275111e011c30782a50142082a3adc6bb04ea08f4105808f0eae1b2c242848d0c0a1ee41d886b68eaf1d5c35d45558aaa086a3abc7570d9e108c1c188c30c3616dc44386b68eaf13e43f686ab00d601a403387890a8a133c04380850eae0ae40f482610d6e047c23c87b68eaf08cc12486b30d4e079c07f86b686ff109c28f437d86fe0df429046a3871a12fa335c38b059e0d42333c36909760bac209840a8cc70fb424e465f889e0a34442465b8286083a329c6290c4e16dc3f2835109760b1441e464f90260652325c2d310ba0ec425e84bb07aa0efc1e0838b033621ba323c8b109790c8e191832f08d918fe1f787568c770b4c3d740c381520434061441b88360f4231cc4230f3918ce211875a8c63105c45f46238706226a310c34d05a611b429d83ce87a70f4c24082008363105420040ed841a082407681b08c33083410483db07ba03b418c81b1836201622f5c50b0bd506d60da82ec81fb12ec25f842904d6147a045c565095a0da41b584db065203f404581c30a5e1d74282884903e6159a30bc0b904fa13222f0c4f5101e162421c85a787520a64276458989ea15de23186208a3b04841c381bd0a05144e25885e088731acc00485fe886b123c3b8886687f70a1c16f8217088a20e2150c6a70012170213dc2610502021c04182a1052a1acc0f488c9090e085c0958137029e05f4355401b8272006a003c00704f50b0600383fa853f001c21a4279800e1472136c0070aed081e00389528357001c13c406f800e01ba036c00700d900ae003802a80e3001c038402d800e00b2017c007005d040600388ce81a7001c3e54059800e016205cc0070871007e003802d005602e41108007003e13d42fa84f90bf61214036806f0bfe0a7c069810102a606ac2f484470a2507d60038618835717d42fd8485081a1114289415383460632080c27501720822069c0b904ea082400380b9003e13d42fa84f90bf609d403785ab04da06bc10581010b7e051416081e501ce0aba05cc01f09ea17d427c85fb044e17fc1038494803f001c13a806f003e02e411d81e50356131a05cc01f04ea183c003836d005a00ac0378209035207940bc8145001616fc110849d0baa17fc2fd82d3090e229a00fc2750992001c13a80b90b56007c06984c705820c6c21f81af041102e600382750b56007c06985e9047e089c2fd85ff098e0b042df84b303de0ef42438830803f07d41408275003e169c2c485af064a0ae411f823b047a089c2fd85b10b8217fc243860f098e0db4136800b0bd2123425888570c0a180c30680930ec617440f787d10432251c0aa8153015202e428283b507760c8c297432584ea0c920fac27505620ad411e81f5064b03ac26441f5800e01b408941bb81d6044a08cc48703ce2342080c5e9088e12ac2428413003e169c2c483bd0f92220c3bb81011082158430283250ffe178c1e883cf08021dec08c82bd03761d7428081f50acd09b600385ab0872) (q (ReplayFast.packedGroup 6 0x1621d6c411034e05321d1c29b08b90e8621983ed0fc60f94241812708210df609f82088517104c43d4215890a12d430286030fca1ecc144837d051611341d0821485170a2c0de84b5075a14ac07e437d8c061ecc14486050fca06f425a84db0f260e8c295875d06fa03f2076c46309d5000600080ec8aeb000430c40078002001a14fc001053d09e6000827884db000413641ab800206aa004c001001115be000884a81a700040694039800200e22b0c0010ee9016600080588173000405c441b877a106a0bec001007205f22a3c00112ed150600083a9074e25da29ac001028a150c1ee831901d9147604f823d0415143e000897a871f000411083e7071e0f92286c41711361306470846c8943128425ec755094e1d02250c4a3095a1cfa0c6c40f0816073c0c644918002185c262448386660bea23fc3f107c9117e0a0868688bb118c278445586f2230a21fc3bd1061108631382de883f07bc37e43fb85a622b2160c00105810f3e1d3845d09d10f3622f84ea8727000400485fc871f041c3ba41d383a601e60008078871300041d48009087200b41c3c02b04490c8e33684ba859307bc164424f8952093a15bc169056d010e0fb804285c7107c2bf42d1871e01541c942c989120fea15bc4cf023d09fe2528630809f004c027427b83d2120a021c4cf0085095e2578676848b07a4432421b80fa108210ac48509ad06c61de81b0824312a409041bd895206f20e8c4b1128d06de1de886282d712bc29a4153895e236a0a6c1cb12ad04960928152823b000400481f481f700040e84079801200b2000c0010d6d01ae0a483de80d304ac0064067844e0a5410e404b850e1f42024c143020100ee04783568003000402582da801f0e641b983b28003003c361800107b200ec365834d08260f7424a860b0be611b422283e5024616aa01dc6bb001e1b0c00083d900f20f74095806900ce01ac07d8545009200ec35987ef0da611941f2817709421b1c22381e706c61a9c04d82010f7a15ba024c0490096003c36183d900f211041ee806900d624fc09183e707ca11942798359093503ee024804b001e1b0c00083d900f21e242204079801e1b0c209843100f1021e058822b0441000600786c300020fb436540018a1e000203cc0870d9d000608e86290826000436784170d8e10ac214834d0c520004367800f0d8601a402483df00f21b4c22b80fb081901e6034806700d61d6c31484a3023212142e6866f00f218dc46a83b909ae148403a82568233121408c4001911e003c36184b70f3e1b4c242814d08a209d41f78000829b223c3cf86d300d2019c03586c70eb6220a08ec5f10b0e0d34447806900ce01ac043846d0d9e111408e86c7088e1b4c06184f5092a151427584c90c0a0a0414a81e9096609843598259090e0ffc2b3411d801e1b0c0348049086210341ef80fb824a0632043c6bb023a1b2c043823f0706053430d85b701f50476458814c81f7003c36185ab06a6050c4384087810e1b2c035806900ce151435d83830952099c260861b0b6e15cc0f4826703fe02543c2812b0d3e0e0c00786c30cde01e431b8351058a0f741f986b70d5619ac163896e810f01ac03480670a8a12a4458885a810b12a413380fa80a3090c412401d829e1f3a007c00f0da6007427b801d00a21a9c124801d00a220a43534047824a052a00ec00f0da6007427a80510d4e01a4033806b0d9e04742a28047048a1894355404780d601a4033811d0a8a1b3c21186cb001e1b4c04380850092011c13f84a904ce05ac157411d8d9e108c365811d091a18143f2814d8952053208ec0510d4e003c36984870d6602c440b401d8d960144353800f0da6021c042811d0d9e108c00e823d05720adc254826102d70a5425e86b30c36121c3fc414d89760e0c35d401d80d601a403385450d9e0144353814d048a08c435586b3003a1f320a6c087010a0124023827f057104be3dc8350823b0f2444786cb0092012c262843f092a181430188030ec605aa061c4f50c1d014602886b68153079c10d408385a60e0c319405180a21b2c097814d0d5600c406180a90846020c36740c3829a1aac00786d309ee021c042806900ce01ac02682b70d8e08fc2a281370c220d3a054c0510d960534355800f0da6225c35984f7025e223c04380850502020c36784a901520474357823f100a0ae413084bd0c36176c2ac859d1046030a0a6c00f0fde1b4a061c083079201240258443001e1b4c02886cb09ee0d34097888f00d200c408e817105ce1abc16e880507d60f344ab840c815312a40f7834d0cde01e431b85750ade15cc3b485f30ec6186c43c846d0fa2085425d8121036e11e405383870a3a0f441e782c9009d020e00786d300a21b2c097888f00d2019c03587890fde15143558031026e1f5408e4051869a04bc00786d300a213d424a86050c16180c40185f30ec602a4236844509d60a0414a8082815301ac0348067001e1b4c44784f50c1e15142098415099a1b1c13d804c81071acc24387d080a30f24245814d07ea003c36980510d660a54427405180a21b1c1e4848b029a0fd40b486cf08460d3424387f7086a1584302860b05a2112c3f285f3010611d2028c3c9091605341fa86cf08460d3400786d300a21acc24387f70c1617cc2b08475036e02a2028c45702be0a5402887d28153) (ReplayFast.packedGroup 6 0xf9c0e983e286770f9419d83e68bab079c42a45c78cba1a54362852c8b83196434886c10a5916c600585b10baa16fc2ff85c10b8e03fe0f380fe8ecf1cd4373870b0e8e1be400b87288eb702cc160424b849620920acc0b102b100ae015802d0441062e0c584be8a6b0fcc12085348eaf043c1da46d3912a16ea1e6c29707991b3e413816a8d9700242ea4385813a0e141a9463b813a0d4a28ec751024a1d12229c07708a503f60de80fc844b0a6c112448384e614720e6c0770c75061622b804d101e13a41d480fb07d604740e68411030a0c54241408b8022022a07ec4a901f917d603b85f4850701dc41840c981920a0a063c077018d006603b8018844b118c11246c780ee1eba15bc1f7056d1b0e03b88a6844701c4111463b895a1f62042c1e9010910d603b84348bf301dc31d432580ee259a181c48906050aa615483248603089c42142ab86020aaa2d2c1e9070612a42d28764824b10c41ec812507b50ab61568182839f14542fc41258622073c092840e8d7f1cbc38086250ddd17962f287488d770b4c39544c1898212ea35bc2d304160824047812b10351ace14b82990a8d1abe38886fd10be1b621c9c29705320e4a355c0090b7d1a9e33d874c81d312bc48f40e781ce03a410546a3810201f41dd468780660ba20d1c26f0d45011e0d180468cef19bc10f464b871a0e2c28f463788261daa111c06d00de089c111460f869a1c7a2fac89f0bd117ae38081370ddd123e24786f883430684297416582ca0872111c0790582088a2a7c7a90b5107d6015802d0fd106661148208827711cc0cc846c81cb153c09d4019803203944534161823a05840fa41cf8816073c20745e585be1c52286c62702d5129603b883a856b0ad4158823d0375107e0f4841e89470a1c3884493850e1c6a247c1370e15123620b8716890f226c383448581de03c4107443d88ba02ba201c2270415100627c882c819f0df406743a3882e25221bec07703aa1d4a1b2c9630e190c4618882da85e71d4c0218708850b01dc08f42838e921cdc3a7872b0eaa0ef4041406180c21d2213dc077091903ce32180f30e8d084601887b083ab01dc244871881e710543a640c9819203ca0c2c1d5039a1032079c0f30ea9033e2478752819b0a7414d80088033006424640a3819a033c07380a282b7089c10440f3894612ac3a640d184820df2064c4a3094a1d3a063c3bd0f5d02d614182850eb902be0a2823b0421021e00485f480ef021c24384850e3a0e8c05780770e2102be1d383a9087101de242871d074601dc170843905321c3c242871d015e1c6c278844508ae1c5c1c1834d0a1902be24285e10e3901de242871d0bc21c6c03b836100561c4c05a80af0bd613a41f584f1054a0aa40ad81230546082437e802904f6023c06840b5890a1c742f0871b00ee1c4c1bc83610056045423c84770d021ac432486d9016a03cc14c84f1088a115c38b84171136186c30e85b70bca0d4c20184010126026417882ef05e6140427e875d030a147a03bc4850e3a178438d847908ee01dc38a80830e1d01de242871d0bc21c6c245843d06ca121438e83a308ee1a043588649019202bc06385eb0e1e0f8c1f5838307de059c08a860f0dfa125430287b90fca0d44335896911f201dc249443d890a1c742f0871b0746122c38985ff06f20d943878617069a00a421e8439053213c422284570a1a1c5a21ec4850e3a17fc38985e10e361184407843d07d60a9415182a90246082406586fd011e09ea30bc3ef028305043be44e78b761c3a1d1c487010e121438e85e10e361c3c1d1849489c7037c10d43a3810e121c242871d08c60e8c38983730c1a17442dd839509e10e8e2428487010e0a5c38e438987de0f921c3c3a907450d7e23c86be810f021c2438637074e185c27384e3071208960b28225070e0d7c0b04617912218dc1d383a9072a11142318617092a182c30685f30ba217542dd834d06da18d42368915072518de42284e5020313c408088d9005a0892272c29b053a139430b8071023918860588231044504a620a8620820302cc2f54087890a17d40b18087044a175c24285f502c6021c110810104621ba2080c48b016e121404385f502c608941f5810106ca0d82043c4850e5612142fa816306ba021c386873701621ba404d83eb014a04a43a4863f01821bea080c1010be9184e05982930449175e17082930522192a138c03111f5063e1c7884e82530b4c05880b30c661ba43a7809b0f8606da080c33d0212075400440878c6e021c170866e810f12140808637044e0a4c148866f0bae021c2fa8163028608841f58129041218cc138818e8baf175c0384087810e05f60b48612810f04042428637044e0a4c3378291010e1bec0af87c707d618cc038813f02fa04a40f1818e8cdf0a4c07d822705220b04110464b801200ba31bc485020217d40b186308c67116c22c82c08c63089c10e4101820202cc40b454f8a9e148a30cc22911b9185e0b1800908c223fa080c101102d0e8e1d38078820317ac08083eb05c20d7c1d182c08203058c01540a182020284029814a8c27122c1fa40c1806212543fe80c08abf00c42af84948c23125430281e58fca23920d4c1a903c9183e0a1820c8bd7118423182c08b57081c1104087840e021a2c3c7b9126515fe37d870d114a1d2222ec27304e2))))) (q (q (q (ReplayFast.packedGroup 6 0xfc420984e1031e023c057872d0e6a1cdc38884bb07321b3a057c4a10f9a02bc1a985b30b6e1ecc30d805511861c6c06bc39902d502be120873880e3006409f823b041209e40d7844280ab12ec3aa4019803204fc2098273053e0fc43ee82a30c32098427b87cd00720ab40958055015e090406a807107321cda06ac3990e5502be3a483990e7101c616983510b721da4494405580aa1d0439b872b005e1d2202ac7cd00aa01c4277861b0c3e16dc2e8816b0e2a1c3c1d988870c1d01c639487470e7e00bc39a40558c52189c2db87e509de096c39a40198032014e1f8824a803301c409f8053053e104c22e82fd04c207dc0b480af002200643968735094e0f3a00cc05504f6181430587ff0fca152c2f984ef0d9a1a7439487470e7e1f5442e8929096a006424083bf078203940c8819704b20974237847501aa035c0e183450ebd01563a884a900a902be1308439079a02bc3238732887311f425487470e6a1f5427f43cf8e66191c39a43cd815e015413d883f0c0a1ee40ca88cd0e7102be3a887350faa20fa04fc45908b6002202ac7450d362304393405380aa014c139809f015e110a19dc179057106661f2833b08c904fe13a80718476082409f806c80df09d40cc806f027e01c21d5c36f0e250d861f882c189f21f72156c23b07e20ab43ee406f8cde1862036c06d00e201bc00442a1892a1d4a14ec8f107d509de27b87a484db1a5c0b5422b845624f2111c6030f6607320a6c14d0821041e3e2845f02be18fc2b08107044107d61f9818e83c3008c01280a90d0107661f8804283a70d341b984c082c30c5c1364133853a0022043c2d30db501e6116820a80d7137c23b84dc805f0dbc31785ba801713dc1e683cf0b4e002a015c42311c9007e474872e8013074c355800900f217f40998087005e1b2c0b084450056002c2a3801f09ea0d344548413098a131c0698277062e01aa03cc133010e002401780790bbe002c2a386350be9074e004800b07920784015850f001200bc03c8133010e177c2f4800b0a8e09ec30287ff069e007c2a241338016151c015850f00ee00240998281056e0a1c2a282230bfd04ce005854704f6180c3d9849c823b10c409940b987de0f9a015c00b0a8e00ac043827b0c061ecc08e843901720b7a08ec00b0a8e00ac043800903ea0a0424e40b9888a0472050c0b9099500b61b781d88057002c2a3827b00f2248c004802f0c0a177c01580a10bfa007c01640a18016151c1b985f4805b248c004802f00f2177c2f484b10016151c03b891f0a8900ae004802f00f2177c1f385e907de0ef42df400b801200bc005836300560a8401681d307e202842d842a180161264016c009005900ae00482330055002e004892300160b041b784f7105a201445d879909360a842a282470872079c0ec850f026e130a160c009005e0b041d5836089870fb4355449d801207342d7425b8faa0d420dec41904b5013e1b7882b037a013c32c86c10e461d2437086f3069a12b41cc80310b7617342e585cf0b6e16742b285f30b520b9c1b482cf058e0c9c16c85950b0a0bdc4a484190a4202641a9404f86de20ac02782d3093a0d4437487b9073224ca027c36f10561b6c395864d0d0a1bb425683990ff60ed41d98757021a0d2c1a3823f009e1c3c16682810bae130c31486270b6e1f941a9808f0ff1130e26d84dd08f2111422784670bb21a4c3048135011e1442166c23f0986022e0b180a0809f0e6434286b50c9a1434244810d07320dbc3dc835106a60b3404980bd009e022c314855902ea05c40ee81db12b5022e256808a8ff70e6425686850d6a0dbc2e685cb0b9216dc3f287b306a20d4c166808f047e1fe438784890117022c26b47f98602082c3948261051d12761b782d3069a0d442dc87b90b3e172c2d481510df50846169834d042206da120c24107e21c8424e817f0fef1cb439f87cd0942230224ec3f10482127439084f30eb51fae1f8818e8eb71cb439f87cd0952230222fc15f07de0cec3e2802d11b2117c3ad4485862e12141c8417787da0ebc091817702911fa63aa83990e7d1a2e34587548fbf16742d447d9832a0d543eac72905a61d1a196c32d02751f4e1cc8712884b12ac256873a86ff10941bf40a38162028a3e7c2850ea51d5e1ba87568f9b19b439f836f0e6917ee1e2856683c317f42fd85bf0b5e18d40f0431b86360e420f0c4a70c7106060ae81e103011f2e13a84f9098d086614f83df028e050c0c6831300b103d607b80f504311f2624a86050ffe018603086bb8e6e1aec3a4467387de150a20dc41710e6106c33945e9801217a217ac42905e9192e4178216837b0fc443641678e6a18e439740fd837a192c07e4127824e059a21fc077087d1f160af83888f870b4c41f452d859e14b23e0c72705a61d123dec2dd07f5074e1f681d28beb00242fa441b859a013c20d44078d5a0afc354440582860f7a184c405080d0c16184830507651ede3a683bd0e8d1ec6295824e8f5f1ea4174440588fa10123d0c415115108de0ae838882931df449f814900ae0b6a0c7c15f046e063a050c0a10c1104a61de81288f3f020c38a433d86720cf41f14789888e1c923c3c9210e910cce19b83330bb11e160e980fb0ac20f92016c02d005e0f9a3bac4f90fd91dc639b872b0e1a1bec37480170e911dae223873083a7) (ReplayFast.packedGroup 6 0x1b842e587e501ab12ec209888c806b0d8c336800504b20b1425b84a1069a00d435d80d50b9a186c1dd84bf0976042c119826108260f7c1ec8497038d035639b83630b6e0d0c386822d009301240364035869a0e6400785cd0b9616dc2ce87e50aca12fc25d889b0056067c2148261002a0dac1b480dd057a035435c803481ab0d341a18195011e01e435686eb008a00c42d682e7064e0bda002c4b705a2128406a872b0e3e1b6c17a80050b9a172c2db87e50686065425f86ff011e110a002c21312720ecc1a3834b067e1ad43268685058a0c142db8343032a1bfc047809300f20834130845d02560a3c30a87b30a660da4175831d08260014223888308f2144a002c2bd060a176c16b82f707a216b41e08004860b170c30d889b00560b5a17ac4b70942096434280d50c9a1ad4395871f06a216cc3dc85b70f6614cc2e5861b11aa0da41d984bf09760bd41908467033e24ac0354259860a1b7430786ef04b2052a182c3510b721ee42cf85cb0702054432086fa84e719b41b183810d461bc43a086550d1a1c841a685bb073a09cc2d4859b0b3a1f942f88349029909ce39084b7032e0b1425b84a10cda0fb41ec8413097619b430d85b70c3e17440a58363070211541a98351011e0b14139807885af0e641b4800f0b760c1415e832105ae1dfc17b445590be1c3438186ff053f0d34007427387da0f64139829e8887098403c41b18956111c0d8444184ea071c1044439888a11a448c83ea86830e5c1b8834107650fa61ca88e280b3001c02c42458dd61bc437782450da90f5639086ff0e3e091436d43a78e761cc437182450e0d0e3e148893c831f0e9c0c7437f80ee1fca07dc0fb07d107c60f885fa85230a4414980088447088c13d41398a3e0dfc09c83d4843b0e3c10e41a384f61f9c0d1443780ee1e2a213c12b10e104d62138135125101d61cf8075076910260f6809504010c2618c844083430c24204844b08920682212c4f309d5015e22b8056881f115c20543cd8df2157c39440c18dce1be40608728875b026c41f43a186ee0b3c36143818dd21b6c2dd82b387321b7a0e3c2b9038e0aca1acc38310bd069e0a7838880af069c02b41c7838e06a219bc4f3093508e611c80b10b550426084878483130dbc1698188854f2144153861883770ae415881050375084639b874f0dd21cac3a482110df5076e33f83810e9906f6212874f09621d020a0c47909121c3c3cf871a81a71d5439588c10e91028e069806d0472028c0ac802881470d8c11c80a2822b1fb40ed877081a70ab4069873700da05043a086e9068616dc30d872b012e06f408a874f113604a43aa874909f2076e1f687a50efa04ac1a241d983b614b42d441bd888a0ab4069873700da05043a086e9068616dc30d85b90ed2025c39581150e9e226c0db87550e9213e43ca83590fc5045615680d30e6e01b40a087410dd20d0c3dc85cb012e1cac1a683b30b6e186c08a87650fd1045615684f9066e1fb43b840d380da0ab40a0811501a611143b581bd06da1f3427c81aa837b1cb4256831b129e17342e585db0aca0da4175840b075a104c1d083e508fe1cbc0ec835f0ddd034e39684ad0636183c38f80d3129e17243d984d709ba122414087110466058c10e40d386da1f3427c81ab0992131439880d3082610ec39787ed081e0ef4236853b07a1045603682ad0282045436f8721037a0db43e684f903561324262873b01a6111c21d83cc837b1c840de81b90de106f61a6885f0f72172c1dd810f07660e741cf85b90b3e17cc35e868d0caa16a416781bd0b321a0a0dec0450a16113c09d411580da0ab40a081b907320dbc2568115086e10e433a86a50c7a1b542dd834d0b9a172c2e785b70aca17cc1c2835112d20da416382cf000a13f42d681bd0a3d10e61cc836f0b0e0d0a21bc36f073210dc36d811f08f6163a21bc3cf0b7a1ee42bc85cb0b761efc36d86ed10a6047a0dcc24700da1de41ac81b882830454356867d0c8a1b5c38187010dfe1c341a684ad06de0e642dd802f0b9a172c2e787050b6e15942f9835106a60da416382cf0132024c00284fd0b5a147c0de86eb07e605020dec1bd0276113417b440f8bd604dc3788399005d0d1639b87410dd20d1438e43cf90be0d4404386e0879b04a439c401f803e11b21d4c895051d0e06258873e83a7129c0e940cd819a0b842ec42ad89ee0ab21a2c1e70059025e04b8736866f0fb4092431b87321cb218bc4a30e6d03fe38987390e421bc438186df01fe1cb218ac13700590bf6275810909d10bee25984b50e7505860b084c4855b15dc40780ed0532002210fc21f0fe2040c07242799082202c4004087810e1b7210cc431043209920c8c4c90636131a08ec27d0321016608e80588433121426540f18732220a003c43109221e3c00380f10431097641586dc835b13e43b0405988621e3c26280f100b206b44aa411d886e13143b98317023909663ef85cc84830f040ab423b881a0cdc20741c388b223fa0d7c40d08220c5417d40d98b9a172c2db87e50fb2036414741978fee1ce20c8c8d7098d03b640784ed01da063e1d48008829b0e7c3d8414b8e6e1cb4307800e81cf193c22a40e581ce044a068c37307022392057c6e9088e1b8a038c1af0295015e22b814d0bbd006600c83f10fba13dc09f80710866015c25087cd01a2)) (q (ReplayFast.packedGroup 6 0x17cc2ad8307003a05ca069c6b5007e010402d805d00be00f406985c102d205ec0be840682f71ad401f804100b6017402f803d01a6170403f807b02f6053c0b9817d8aba16840ef417b8d6a01ec040817d0aba15642d085f105ce0b740bd417d82fa1b2401f804100b6017402f803d01a617040e0812b10321ad40c481df876e0b4c35c41c78f5603120c4c08f0b361ee41d886b882fb05f4069c0d307da1b2403f807b04f6182c2f9855b02e6053c0bdc12d060d05de1f586330441034e35a83ed05ba1b2403d80810f220b9a057c1b503bd025e024809680ab080c410404980921dd402487370eaa128434580d307e6015438680af0032150a02ac1f5096e1a2c254873707e6092c374809b0e820d140ca812b0b6e0f6c30d841300a905262a78494823b0d3447d4109809a22f419e810881f701243e740f9868e0e5c1d940e18cb601b204bc755012e108c15086050fca1a2c2548054812f1d4c39584950c16167c1a684fb023a1d540a482c505d218342e886050e9210ac21484130da219a404b84b90c0e0eec07c80e10a12152408880310df603ec1f783da81f71f940a280fa812f1d4c24a86050fca025a0a4c755085610a4209868b0ea61cac24a860d0ba2182c2cf855b0c0a1f941a687490eaa1b4433486070776042c07c84bd097e098407085090a92044439b86d10cd21a841ec83df0256052437d80310d1e0b9c19581d8829305ec19d411d8eaa1d4c3088740822709ec3d68474820b0f040f98530812f128434584bf0ea901a637882b70e05016608e819080a309d4220820901ca01cc0d440498e6e012402c80970d161d541f680510efa01a4386409780b21a2c25080d280b31004024c72b0df61ba439b804909f202bc04b8059069a1d2435d88870f7616a2024c049020a1c740f387370dd2026c34587550942044a024c70d094208fc34587370092034a082c7550466041435d8115800a15ea089c2670315041634587550e5609643a040fb8eca1c32057c72b0226041438680af0c36176c3a781150df60d3c3a483ed01f5045608981ad015e186c2ed874f0e9206dc39b41138e9e1d5420b80af0c3a17cc0078112820b02bc30e85f30e9e003c0828749082a044e43d872a820b02bc30e85f30e9e003c395810507da0b02082c75501ff105c43d40af815e1cda064c4f9047e09d415882b9020a0aa408940af8e9e02bc06480fb880213e43ee81150e1903461a882c5111903263118754815f1d3c1f687410e920ef420a81890e55020e1ee8123127d003e0648249010608cc0688247047e003c222821101fe02bc3b3824507aa0e9c2258449010e1b8431286d68193020c0bf80d1001e1f6c06440d18106179c222808301a20f941e4800f01f61f6c3a786a10cd21b4439587550d161ba439b844b08920d3444d861b0c3a187c2db85f30ba216ec1dd80f9021e14ac29285c5074a0d0c13f866b058a147c106857e81f708fc0bb40d187ca05fc1608176815f0cdc27988c7084a0bf4407835b01f5021611f87da801f1dac223800f01a21d3426782fb06c61e2412486a70af623043c3400f8372020c222844701a21d3426780af0ed6003c1b2809b010a190c1d788af02460522007c44701a21d3449b800f088e1b142278695089a03443a682fb010600e43ee823f038e1bd415387170b921ecc426852b0b961f9432e824e838f133c057844701a21d343c489370062071c2cf85cf001f003c39d420d83ba10ac43c41c7888e24dc3c48083088a239c17340d18132111c267808309f205fc16087a50fda09241b287170dea02bc0f3876b062a00b420e89208133111c39d408381a21dac10f8099038e083437180d1099e0fb43c3872507e21bd42408083002e0d940f78717045a09d435b421f81a2133c1f6878709a6111c39d802f0e490266068876b099e0fb43c383f105f6071c10686950cba1b1439d86f50e4a1b8c169821f0ffe1ee42b3813506aa0efc1e080930a0a0d4404c83770a45087e06883f10dea1c940e386e30062133c1f6878705a6155c2cd82e905ca0b7421c420d888e03420e3c0d1088e020c05b84f912610346041844501a2231c079c589031d037610f844105260392068c74f07da1e1c1de84150e561d040c4873681070fb407980830e9a1d0c068872481ab0dcc46183990da5034617d867b0976186c2db88870e61020e1f680f301061cfc3a387b70e52062439a408387da0fc417d80d10dda1bcc1de80830ddd034606a84f707da03cc17d80dd077a0ff439c87230d821a440688449089623941a6839b0c36142c2ce8599078e240a06ec0d507da037434287210d6a1c8c015861b0bb616dc1a786ff038e1b6c38f81950126026420d41c789ee20aa06ec0d507da03cc17d80dd0892112c0e3834d06e6083434883230e5e186c30f85b70ba20ecc1dd87d90736138a106c37309ee06243ac813704ba1c020e3c73901061cb206ec3ed0892112c043875b0e71021e018834d06e6226c30d861f0b3a174417385a902de16ec35182bb010e0b6206ac44707da0322043c39b0f1900d613385d4800b19b40028087113600d439d85cd04e5021e00287210e82187430f85f30ba209cc1d1873a806b001439086f1069a0d8c36f80310b3a0ba416284b7032e128433680d4800b12dc250866d06c6001412c82c5006a1ba415980870b76) (ReplayFast.packedGroup 6 0xd343e6873504b61f542dc859f0b521fbc37c404d8e5213dc12487cd0e6a198c3a3825b0b721da42cf81b707f61d3416e88bd009a015c1c9402d805a0214385402d8dce07dc01a83ed04ee1cd420f877d025600b2042c3ed0109036e04a809d02dd014e26388d7032100d6029800b0069015e19a8056806b003c39d80350e72036c396405d889a0582029c72d002f0174029801701fe13e411f827508821244075819081ff00d439c873b001e036e0948720818b1ef416440178092014c00b821a80bb1cfc25487cd006a1ce44608720802f005c01a81970e41005e00b8401045a03740bf40178e061c8402986f1006a1ce400b82390dbd014e3ba87cd0e5a017402986de80bb017438180c506c21cfa062c721006a1ce425b87ef0fed017601a873901361c8448587750e7e0fc42db861b006a1ce421188c300ba0122041c28d05d900d604184f90e7e13dc0248035047e00640628489022a1c4a00cc23f09f20fcc0a2824b0072060c0f188a50a86006418440c5810613dc02480ff073e0e743968721069a13e43e6873f0caa1bc40148109029a056c0b0861b0c3a185430f85850b6e17cc2c185d1077607d4106810b018a09ac08780db0dbe054c3b7871283eb17cc1a6842905960b3c187894905f104261a485ed051103fe0418035047e1c8427c87cd0e7e13dc02485bb0b9617243f287b310c205ac130871310fe051408a403587da1c0c01a83ed010613e439f87cd0e061d9430d857303d2099c39684f7009201a442a84891222209436f4035810613e439f87cd0eca186c2b9872d049607d436f80350e25020e390808307da0214381821f0e7e042410185ef0e76003c07f421f83ee020c01ec7610079020e02480830ec20fb43ee811e810712244978712807b0fb42c4821f010600f421d82da843f0fb41f3818f0add086e389848900d1082e27a8589101e150435984ec82f322d402686b3066a0ce402b40ef81de09f410540dd845a00fc27c80c902f2037210cc3c70b2e057210ac459082104ce14d8132842308940c741a1801e111c3a5416f82de031200ec01d122504e600e81388043007401081a083b3007401081d8829b008400e814c841f007401082c28413008400e82d481fb007407e4205803a140a05ac01d004202d20f9c0210cad078600e80210429077e00e824e839f007410241c7804221220e0c021003a114a0c9c01d004225620c4c01d004224aa0c2c021043505f6010801d123505ee010850682e700842804171804214120b7c02109f90586010801d0eb90576010801d0a5d056e00e80210a550196010801d00c9011600e804482b3007429140d3803a1482062c01d0a3d02e60a1821880b309d427a805881431c4418d816a811b0074010854b00ee07bc16f816b050e0c0c21b8089065e246c032808d0ac6159c0a9825f0326252a013c27509060282012c36f1069008601080b90d31008e2e583b28043034c3f680230cea034c34280c50d22008401386790d120b4c00b82e50cfa166c3ff81b70d2a0614027868c8047034c34280c50d220094010802304720d8c41586810cfa079c24f8679061604dc2ab85550ffe11e43c0868881a713e427b86a10d0a1a7406286910846035434640c5818a08cc1f680250042034c34e81ad0cf21df4095816f0f2e05c2069c68d0d02034c33e81590d4212240f085810ba20a7c34241598d1a002c34a800f0d0a04b620b81d281a708fc062c68d07da1a241b788250cea0094010816f0b36168c3dc851506860d4433e82c5114a0f7433c812b02e102e624a87a902dd020611a815880ff0dac12684da80fb12a425a873e80f700ac391405b8716243200ec01d0d52016c0dc86c880bb091c3ed405b84f6180c3b1807d088a01ec03b805d0d62016c0a7804b0da101ee02d801d0d5205740a7805d0d6201dc3fa805b070e13c202dc6b500f6020413d860b0b3e14f402d86c1003a02e4354405b8d6a016c35c407d84f61eb4183405f845e041a02ec01d0d5208bc46e82950da20a441408077003a1aa403f808102be210430586030be61ecc183847502da1114209829d0d89016e03d808105a61ebc13d40418452041a01fc27502b500f62798160803b00f409580d3003a1b2400781c1039e0c1a01ec07d0d5a0314364803f00be010402e803d00b6034c2e3807f00f602040bd86b504f6182c2f9855b0b3e05cc0a782e7076e0b7416283df082604b4238417b80be017402d8041007a00fc2e082bf10220d3a062c0d300fa1ab401f805f0082017401e805b0b8e05ec2f885db0b3a0d3c36083ed02fa0f7203ec0c50d92206406286c901a601f40bdc00f060d01f60bd86a5011e01ec03e81c682f7034c06286c9007e017c020805d007a016c2e3807f0102090c35a86b9001e11cc2f885db036e1b041f68574818b0314366803f00be010402e803d00b6034c2e3807f0102105c08940c582f6023c03d807d04f6183429f80c50d4a09d411e820882f7034c0bd88750d9905ee01f805f0082017401e805b0b8e09ec30287e5041e098447740d381a61b340c486c904f618342e8817a831301fc040817b0b9a173c2ce85f308ea104c21186c1111a05f616283b682f719b435140d382f61b04069812482f7034c00e86c902fe1e9c16082490d721af435886ad0d4a079c18a401d81a601fc03d827b0c16))) (q (q (ReplayFast.packedGroup 6 0x33a059c00505e5028600286f6813300143304067800a1d2a02cc0050e31014e002875080a30014393404f800a1cca024c0050e1100be00286e4805b00143a2401f800a0fd200cc0b3106d003e1b9870a801700143a8874d0e8e1cd43ea8434800b002c200800b0032003c002872f08460234217804904720c8c41380a0801f09a4005c01f047e003c002801909f2032400581ad00a1002e00f800f000a0064016800b00b100b600f800f000a006400384f9009d003e016848b005e01cc003800b001e1cc40968066805f183c00f802f00320b0406480dd03ae028431585f308ea104c3e5402f899e00b430786dd0ca2007c003814b01aa17342e58423085610a42ce87e50e5e04840ac85350b2209c4377401f805a02e4024809909f21dd40038401023e122401782330cc60d341cc80c30e021bbc39786dd0bd600c402985cd0be20ecc1b681ab001e007a029c47b0bb615642b9835f02ea07f420981d704c2014a061c39906de16ec2e685b7110e0f3c38240998372026205cc7ef007a026600c87cd000a1c0404c841d0019019e01e801880a706ec266403d81e6019a016c02d0dfe07a438f8005003200f4024800709f21dd4376811f091224e4331882d0e460c5436d402d807a1c7c0028019000e13e401682c0807b1c7c002801909f2002c01e823f0cc6016201ec00b0e3e001421780b903de0064003836f09f21bfc068846b04c200f402940b98e3e001400c802f052a13e407640998032001435f408d896a001a042c36f02a101d6101857c80e701243a9406988fa217416985f9110e06741d68137039e146c1a68686808701dc3c981ef011a000c0be4035879620fa003c0350e7e001c3818203022900d603980f30e8200d439e800700ee01a403980f30e82010c01a873d00ea0264004815280eb01cc07980350e7a1d04021814080e7019c3a08043006a1cf40a980350e7a001c033874100ee047c11781070e421ce401a873d00121cec04c834d0f41010e01a873d000e0e54033874100ee1cb4021873b037a01cc03a8739010a1c4c22f811e810b1cb401a873d000e1c0c13d86030ec61ecc30288030f720e741cf865503ce10dc0b08085078a0f0c1c281c102e60254204819b03fd0216003870303ce00d439e80770acd01d601a873d000e1c0c13d860500ee0ef40744073837a00d439e827b0c061ecc3a0828101321dda033c4f50b1205ba021c395006a1cf4003870300ee01cc3a080670e260024021407389ea22d2033c0070e0600d439e827b0c061d8c3d9860b0b3e01dc3a0804305be012c1648445029e0b741c4872107f61ce2004c15f03860a444274007800e1cfc033871300ea001c3e680730e7600d439e806704f618342e886030ec61c4c39085bb072a238c14c810f052e053c0e1800880eb1d04250814c80cf001c0a284a10e8200d439e873f1082180c3d981190c0a1f9403b86550e5a1f3403a80cc800f001c01f8067024601b2003c0730e761c4c003874104ea00d439e80770caa125430286030f661d8c05c87390186009c36f891d051207bc40a83030232159c053808481870db401a873d00e61cec13a80b90e721cb446686c2817302e4036400780e61cec01a873d018613d4396836d000e09ec39c8605119a04ba039c0fd024e01cc0bb8741031e13d40b7c4ed05322034004407382ee03f409380730e820a5c0b74177806a1cf41fb817682df13d40b781c909d505de39f81db082e1f343ce416f84ea030c27a82b481fb03f4103871281cb089c11587d7055e02cc07240fd8e26019e11380670e8200d439e863105220a04309807701fa180c3d9816d0e760b840bb414d83de0a1c01a873d00ee1954136879b04f60e7430187b30ec610dc0a6415384da1c4a0a2c2110ba600d439e88210e7e1f9414a88e30e5a188c39d4141923a1292093c0350e7a21043da8062822b181407e410f806a1cf403b87f48207089c14882af01ca040c33b40cd85120332085c8b110c104260bd854881ff081423940fd806a09ec39e40e786e6181a017c0e70e22001438d84f90e260eac2f0870f0e3a0d343e983b3005e173438a85b707da1f7435740e7849220a43888005030d036624a8750819b056c07e40a383ce06fa03fc0650ad901e6177837706d101d630685d10c061ecc03a4005855a001202bc0cd00d9005e1c183a90b75001603f80a3045a012425b83830fd608e400b8035000a015c40480ff01b20ecc1668281054601ac03c8467011e039a00bc0490732005a068c6ff01361b6a051c0a300ff005c08484b709420e0c03f83ed0ca501fe084807f0706042c20980d0821701241cc838311ca187c2e8816b00920e64273407f80920e6425b84a1070616cc3dc85b70a66172c30d84bf00fe12242734109806a01241cc84b709420e0c0a080ff09b6042430f85d10b760a1c38741098056012425b84a10732136c143871481ff0e0c313862d0fca17442dd807a80af0fb41198277022900b61f6804e80331ca4016801900ae1d1a075c7350f9a221a02bc7350f9a18bc02b4085838e058200cc72907da021412586e7005a1cd400b80570b9a1fb400c85b706861c2a042c3ed0bce1ca437c834d0dce00c404285f30b3e19c417482dd058a1f8c44684450515021601687290b9e015e3e687e90b7501360e58126805b1ca4026802d0dce) (ReplayFast.packedGroup 6 0xd0c2c38050808f00e40018049008e11e4001804f014200b4028812d0bb9011e00180b28087000c01c80c9016500e60048003009202fc001805903ce03240278073013200b402880d1095e00dc2be859b0c4e031201bc7ff0f72159c48783850271009e02e8050800700f40018006804b09ec305859f0ab60d340188149022a0b14089863702e9000e0018027007209d439b8025011e038200cc227003200da013c0030e6e010c37d827b0c0a00e435d872b0f920d340a486e9004e0db40974043827e00e600180fb0086017c01c4043800e011c05b800300861d3c386871d0962079c33480770e6e00941b7827b012a1814301860d03a207c43b185d102e603e407a4047800e000c37480030e1a125430287b906861cda021c00301f602fc01cc003092a18143ff8061000600e400480fa8073000c3a487370e1a02e4305859f0c0a200c3dc87ff0e3a079c334869f0e5601a4141890f02f1000e00180390242011a01cc00700ee047c0218039016e12b41cc84a5089e11343c482790c0e0dfc07b80e3030900e6003804700720c04001803f028e050c047822700c622cc012876a80c709d42188451031a03bc1898390807301dc08f8003008e00e403b8043023d00e601c822f07de0604093404784f6180c3d980cd000e000c023827508a20db413d83990c0e035c3874047850a024c021c0bf000500ce0e281a8800700cc0018043044e01b400f8122808700cc0378002803300641c74037844e0064148810302ca06a200cc04704760544038401580da005400c809e8007000c019801180ee0202001c0330426004437087050e5e09ec306853f0c061ecc30288030f72026c32c8077095e0adc144881503f607a408c816102b605742b888890a9a146429c8263027a17040e7800306ae02b416780368023010c13d86030f66181403b82fb02320a2440a81610b0a03c403b827b0c061ecc40a8119051205842c2860510061ee43ff801101861a7c03180c70dc503c603b870701e2057a061c7310ed622cc0af406383d21a7c04d857104c6064a021c03300ee002408f403380661c5414384af00c602dc13d837f0c0a180c1cf87b30ec6010c2f2403380c602dc03b827b0c0a182c30187ff0b3e1ecc257811901861924388870f05122054169834d02c2056c1748519006604d40e7812e818709ec30187b3095e1d8c30280b7109a030a06bc6030f66035a061c28700860b7a03cc34d00f1018e031809384f6180c3d980cc80c7018c38a8495050e180c3d981cd000d018e061871104f6180c3d98063023201dc40a828902ba1b64324860502f61ecc2b287b900ee1e8c003836f004a04140a58351012625740b840c3818609ec30187b305be11140b340cd819a05ee1cc8006818704fc003827b0c061ecc06183170399030e13d86050f7205ec1a180c30db505ee06186fe827304e41aa417985a61f0c09cc139012a07ca0b6c077088e12ac0b6877b04a610fa051c173014503d605180ab873603d41da40a38a6e058405580a282ef07e441f416f91ee083a01ac0db006a08020b3c01f02c70f8c1f282e1009a06ba092c40f06220492063c7ff05c61ee41de807703d6159c0f680f306aa07e406340818102047a00ac06d02c617641f2835d0f8e007a009c431081a102c300831104c9004600a801100260f4c3224129809e04a4028415f8bc61ffc43382ab036103c6078870682b30dec31d4125880a01b205fc3ef0249029e10b85670c9609040b4801e8123024405380be829b05541dc80d3029905561ba878282a7061400e88f7027505461998214829b0e6c0b0414b84aa0daa0a2c02500a50506101842080bb12b41cc836f0b7617342e585c90b6e15943d9835106d2220c26b805d059e0b1c19488f48267014c0d2804880bb020c426805d09ad0406041884d09ae11340c2402386e60794011407f88c608da03cc39f073a134426a8473027606d403f80ae80c712d4389403b807601cc03e80e900a500ee080802d00ce104c0278079009204cc036840502860b1403e8053007e0164031862910ea16dc01d41378b760142099c41306da0e0c0298275099501e60278079025b0dbc0034079800e019c20c804f073204b403c85650b96245c028412d8732013c03384ab0132068402885bb0b9a172c2e485b70aca1ecc1c2836900d60bc40c4412782be0662090c03f020f050c036408b850218641158227011618c2080c3c90201015e099846100ad040603384150059039e08080e7101e04ca080c4e501cf084408040b5820e1b9a03ec41700cd00ae1bc87e50aca199a007c04904f600f438586050fca048400380e7073618342e8803d001e012407c870b0c0a1f94472842900fa12fc0cf848700561c143018763024e1bf403b864501a602d40b087d1029e055437584570711039e003803d00921c2c07386fe8057001c302803d0fca00ac38541278dfe012414a8007092a181401e87e50e16003c07383e9090d048e0b1821c822b07740ec40fd80fa03f203cc4b100f1043e25b807d0c71041e1e680528183030402940fd82ce013a066c0cd04ad036e00880da81e70054104404b8912012a076c36f110d0206040806c81b30e0c4604005800a0362074c00504150376002817881ab00142c540d1800a1f02067c0050a39033600281d4819300141be40b9800a)) (q (ReplayFast.packedGroup 6 0x5c2e682610b6e1db400240118086003e0048003005a013c044805080170eec06f839b03090026001803e800b100c002400180020012001c011001600240098019000e00e4019800f008e07bc24a860d0ba2180c3b1860b0be6016c03b834d00060dbc03180ab077603e406f80250309004e0028009002219cc4528319058a00e441f808f0879003e002804100ae003a008c009006609ec30287b90136006a005c009006e002c0358007044600da005c00b0012001c0028041006e003c34b82810399003e00282270fae18c411580a5029e0204213809c8017002401b80770036210430286030f661d8c144800b008e01ac0f782df00c21f8422280650aa6029a005c009006e2104005801280130014004807704f61814301860d0fca1d8c2e8801d000e0dcc30888610826039c0cf867304d60034214848d03de02ac00785b50ad603e439286f5004a1cc2007c56b0cba24dc01a400d824a0012004c007001a09ec30287e5000e002400f800b003a115c1f2800f11c9002e00282270029002613d860d0ba2180c3b1860b0be618143f287b9000e01dc004801d08ae01ec1b988e5002201bc08581ef001600ac1d0819f01f20e6c076834d00c6170200ec27b000e024c2da81e08023043c38a400f809a237a006c6430c21002e1c6826b10c10016002803f001611ec024804f004e001c1b98099013e080c133800d001e186c2e58021012a16dc0288373069a16ec33583bb06a20e6c00e8111058e04c4084400b8016001c002804f007e0dcc0248099013e07a410182670b4a0034007861b0afa172c010811b012a16dc073805100b203e40558351058e028a005c0050092002c00880c900be00fc10182670b96013c1c18021001e00bc047823101620144014834d11fa032a010c38310c2186c2db835880230014059800500160124039803f00be01640a0803f088a0e240a780750095003e0f4826705fd001602a80070022002c1e4800f007a011c0f3805b00ee017401d80050c0a182c301860d0f7217cc2cf87630a7e17441a1808d00660d340aa8063004200640348031008a0d0410c4045823a16342c9815b065a0112010c07703ce001c3dc83430066018c0468803099e016c0b4807f031e014c1cb815d0aa2165c1988021017602f4054881f022e055a010c39700ee079c03185e3077602441b3837100e2053409d816f07fe0fe404b802080a701dc0f3803300c6001c0aa894300a62002031c8f70365014e0b4803300b6018c18f806d11c6014c224813b01fd018e1e4815d02c21644069811d027602ec22281a701510176003800f007a004402381e700b601dc05b8033092a0d34302860b0c0618343dc85f30ec6174401c836f0742056407c83bb0156054a02ac093001e00f4008804703ce002c03b80550076001430586030be6167c3d9876300c6020c02e815d02b6165c2b48033069a0f1c1988019011611141c4814f0152085c05d807904f101560498011001e011c03b80b700661254301860d0f66174400383990c0e20041ba80ac8023003c01e80110076125430287b9000e0d0c01c401181ce0042007c00f00ee047c049800b00be015432286fd04f6181430187e50f660174031865f02b6077a045c13b011611ca046c39b021a20040194083811a020a056c08d0201029e04680a68007000c0a2409f800604ca04ec003016900ae046802a800b000c002409b800603aa04bc08d03e1024e0018096811702340574089811a0362010c08d0041020600180c080e30234141406f800603f2036c003072501ae001849280d3000c3384063811a0462030c08d01110176046884c80b7000c332405380061d32023c0030e3500fe0018052807b000c385403b80061b9a01cc0030e6900de00187548067000c394401b80061d1a00cc0030df1003e02a800e8027000c3a386030f6618142f1816d0e99002e001808d001600b4029804f01b20142005c01300161c1400180388017002c00c801a80170234001807700360014302866500161c6c0f387d5006d002e005801b8006023438583830c71004e001801a801709ec3028203011a000c03b827b0c0a07ac40187b90ffe002c39487d50012004a00dc70100aa1cd200cc27b0c0a1ee440187e500360064240803280730c943a34035803a0eea00cc08d04f6181403b81eb003100ce1e083bf00b600d2013c08d04de0e3404e818a8033023413d86050fca10b40d1828303da03cc0bb86c68027000c37c848f09b214a43c0888704a2149c186819f01b5000e0018013007a032401f81070006004c01e80c9007200fc0458275004e00640018077005a004c01e80c9007e04ac03984790076068428b806a804f000c03b803d02f601ca009c00300ee013c01e8073002600ec0338051129217dc2e88085000d000e003803d000601cc0278033004e0162019c003007a01cc019803b00ce001c1cc88830c5617cc4a480508067011c019803f028e050c1138062808f000c0748046806700f4001802d007201cc0238275007e04ac02e81a10076019c06a8517116e0a0407280330c6101760238039007e09d400c4047800602cc01cc13f007a00e4021c61700d900e600180730026068403381290059004e00184b70072011c1e4804300ba004c067845907c20a44310405d8006013c039802f000e000c024839906de) (q (ReplayFast.packedGroup 2 0x652006c66d00110006000800300cd00160008009000601f2000c003001e0014028834d01ba004422b800701ce058c006841308660f5c009839511c60a94000401380460022006c00f001a00160048003000a0164039800706e60e640b5862d0ba204da002c00300e6000c0048051000e0dcc1cc804f010a) (ReplayFast.packedGroup 1 0xa0024003800300a2074c00084490896000c006800f0086028400180010012001c027889b0c3e174430d85b700a20d342dd80870016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476952 : (runProg 6 (evenMask 217) (s2476952,get4 s2476952 0) p2476952).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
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
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h29 h32 h44 h48 h52 h56 h58 h64 h96 h100 h105 h107 h112 h115 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u93 := (R u29 Z1428 29)
  have u41 := (R u105 Z2064 105)
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u106 := (R u121 (R u107 (R u105 Z2093 105) 107) 121)
  have u109 := (R u121 (R u107 (R u105 Z2102 105) 107) 121)
  have u97 := (R u121 (R u107 (R u105 Z2104 105) 107) 121)
  have u73 := (R u121 (R u107 (R u105 Z2106 105) 107) 121)
  have good : Claims4 f s2476952 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z1293 u28 28) u58 58),Z2721,Z3854⟩,⟨(R u7 (R u6 Z319 6) 7),Z1534,(R u57 Z2927 57),Z3949⟩,⟨(R u7 Z706 7),(R u6 Z1912 6),Z3319,(R Z4052 u106 106)⟩,⟨Z1002,(R u48 Z2340 48),Z3578,Z1002⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z1372 u89 89) u123 123),Z2761,Z3879⟩,⟨(R (R Z469 u73 73) u106 106),(R u96 Z1614 96),(R (R Z3102 u122 122) u123 123),Z3977⟩,⟨Z814,(R u7 Z1962 7),Z3373,(R (R Z4104 u100 100) u109 109)⟩,⟨Z1079,Z2396,Z3658,Z1079⟩⟩,⟨⟨(R u6 Z257 6),Z1416,(R Z2803 u120 120),Z3905⟩,⟨(R (R Z551 u28 28) u44 44),(R u1 Z1656 1),(R Z3183 u58 58),Z4001⟩,⟨Z875,(R u48 Z2013 48),Z3443,(R Z4139 u109 109)⟩,⟨(R u7 Z1129 7),(R u57 Z2497 57),Z3735,(R u7 Z1129 7)⟩⟩,⟨⟨(R u7 Z293 7),Z1481,(R u115 Z2849 115),Z3933⟩,⟨(R u6 Z647 6),(R u115 (R u107 Z1789 107) 115),Z3237,Z4025⟩,⟨(R u115 Z937 115),(R (R u107 Z2221 107) u123 123),Z3519,(R u115 Z937 115)⟩,⟨(R u96 Z1194 96),(R u115 Z2627 115),Z3801,(R u96 Z1194 96)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1317 u89 89) u122 122),Z2725,Z3861⟩,⟨(R u1 Z370 1),(R u29 Z1549 29),(R u57 Z3012 57),(R Z3957 u106 106)⟩,⟨(R u71 Z732 71),(R u6 Z1923 6),Z3327,Z4060⟩,⟨(R u29 Z1022 29),(R u48 Z2345 48),Z3613,(R u29 Z1022 29)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1403,(R u56 Z2767 56),Z3883⟩,⟨Z480,(R u96 Z1623 96),(R u57 (R u29 Z3112 29) 57),Z3981⟩,⟨(R (R Z840 u89 89) u113 113),(R u7 Z1974 7),Z3380,(R Z4111 u100 100)⟩,⟨(R u70 Z1095 70),(R u107 Z2427 107),Z3665,(R u70 Z1095 70)⟩⟩,⟨⟨(R u70 Z272 70),(R u96 Z1420 96),(R u56 Z2809 56),Z3909⟩,⟨Z563,Z1696,(R (R Z3207 u122 122) u125 125),Z4009⟩,⟨Z892,(R u48 Z2022 48),Z3472,Z4152⟩,⟨(R u71 Z1146 71),Z2541,Z3758,(R u71 Z1146 71)⟩⟩,⟨⟨(R u71 Z302 71),(R u29 Z1490 29),(R u56 Z2869 56),Z3937⟩,⟨(R u70 Z673 70),(R (R Z1825 u44 44) u52 52),(R (R Z3258 u123 123) u125 125),Z4031⟩,⟨Z951,(R Z2297 u41 41),Z3545,Z951⟩,⟨(R u57 (R u29 Z1223 29) 57),(R (R u115 Z2645 115) u123 123),Z3823,(R u57 (R u29 Z1223 29) 57)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z1321 u122 122),(R (R Z2752 u113 113) u125 125),Z3866⟩,⟨Z424,(R u96 Z1565 96),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),Z3965⟩,⟨(R Z760 u32 32),(R u70 Z1938 70),Z3335,(R Z4066 u106 106)⟩,⟨(R u6 Z1063 6),(R (R (R Z2377 u106 106) u109 109) u112 112),Z3635,(R u6 Z1063 6)⟩⟩,⟨⟨Z161,(R u96 Z1407 96),Z2784,Z3896⟩,⟨(R u107 Z510 107),(R u96 Z1635 96),(R u57 Z3122 57),Z3985⟩,⟨Z850,Z1979,Z3386,(R Z4118 u106 106)⟩,⟨(R u70 Z1103 70),(R u48 Z2450 48),Z3684,(R u70 Z1103 70)⟩⟩,⟨⟨(R u70 Z276 70),(R u29 Z1437 29),Z2820,(R Z3917 u106 106)⟩,⟨Z579,Z1705,Z3227,Z4013⟩,⟨Z899,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3501,Z4165⟩,⟨(R u71 Z1153 71),(R (R Z2563 u52 52) u58 58),Z3762,(R u71 Z1153 71)⟩⟩,⟨⟨(R u71 Z310 71),(R u96 Z1518 96),(R u56 (R Z2882 u52 52) 56),Z3941⟩,⟨(R u70 Z679 70),Z1866,(R (R Z3263 u123 123) u125 125),(R Z4039 u109 109)⟩,⟨(R (R Z975 u28 28) u52 52),(R u48 Z2331 48),Z3564,(R (R Z975 u28 28) u52 52)⟩,⟨(R u57 Z1231 57),(R u115 Z2682 115),Z3828,(R u57 Z1231 57)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z1345 u28 28),(R u56 Z2757 56),Z3875⟩,⟨Z434,(R u96 Z1570 96),Z3098,Z3973⟩,⟨(R u1 Z798 1),(R u70 Z1950 70),Z3351,Z4074⟩,⟨(R u6 Z1073 6),(R u48 Z2385 48),Z3651,(R u6 Z1073 6)⟩⟩,⟨⟨(R Z189 u100 100),Z1411,Z2788,Z3901⟩,⟨Z528,(R u96 Z1639 96),Z3178,(R Z3993 u106 106)⟩,⟨Z863,(R u71 Z2002 71),Z3425,(R Z4133 u109 109)⟩,⟨(R u7 Z1122 7),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3712,(R u7 Z1122 7)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u29 Z1450 29),(R u115 Z2844 115),Z3925⟩,⟨(R Z602 u5 5),Z1718,(R Z3233 u64 64),Z4017⟩,⟨Z926,(R u107 (R u105 Z2198 105) 107),Z3510,Z926⟩,⟨Z1164,(R (R Z2588 u113 113) u122 122),Z3776,Z1164⟩⟩,⟨⟨Z315,(R u96 Z1523 96),(R u57 Z2920 57),Z3945⟩,⟨(R u7 Z695 7),(R Z1878 u5 5),(R u96 Z3303 96),Z4046⟩,⟨Z990,Z2335,Z3570,Z990⟩,⟨Z1277,Z2701,Z3832,Z1277⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z1294 u58 58),Z2722,Z3858⟩,⟨(R u71 (R u70 Z342 70) 71),(R u29 Z1545 29),(R (R u57 (R Z2929 u41 41) 57) u58 58),Z3950⟩,⟨(R u71 Z717 71),(R u6 Z1915 6),Z3320,(R Z4054 u109 109)⟩,⟨Z1003,(R u48 Z2341 48),Z3589,Z1003⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1373 u123 123),(R u56 Z2764 56),Z3880⟩,⟨(R (R Z472 u73 73) u106 106),(R u96 Z1617 96),(R u57 Z3106 57),Z3978⟩,⟨(R u65 Z821 65),(R u7 Z1967 7),Z3375,(R Z4106 u100 100)⟩,⟨(R u70 Z1089 70),Z2398,Z3660,(R u70 Z1089 70)⟩⟩,⟨⟨(R u6 Z261 6),Z1417,(R Z2805 u120 120),Z3906⟩,⟨(R (R Z552 u28 28) u44 44),(R u1 Z1659 1),Z3198,Z4002⟩,⟨Z880,(R u48 Z2016 48),Z3446,Z4148⟩,⟨(R u7 Z1130 7),(R u57 Z2505 57),Z3737,(R u7 Z1130 7)⟩⟩,⟨⟨(R u7 Z294 7),(R u29 Z1486 29),(R u115 Z2850 115),Z3934⟩,⟨(R u6 Z648 6),(R (R Z1820 u44 44) u52 52),Z3245,Z4027⟩,⟨(R u115 Z939 115),(R u107 Z2259 107),Z3524,(R u115 Z939 115)⟩,⟨(R u96 Z1200 96),(R (R u115 (R Z2641 u113 113) 115) u123 123),Z3803,(R u96 Z1200 96)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R Z1318 u89 89) u122 122),(R (R Z2747 u113 113) u125 125),Z3862⟩,⟨(R u1 Z373 1),(R u29 Z1550 29),Z3052,(R Z3958 u106 106)⟩,⟨Z739,(R u6 Z1924 6),Z3328,Z4061⟩,⟨(R Z1027 u5 5),Z2346,Z3620,(R Z1027 u5 5)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1404,(R u56 Z2768 56),Z3884⟩,⟨(R Z496 u43 43),(R u96 Z1626 96),(R u57 Z3116 57),Z3982⟩,⟨Z845,(R u7 Z1976 7),Z3382,(R Z4112 u100 100)⟩,⟨(R u70 Z1099 70),(R (R Z2432 u109 109) u112 112),Z3666,(R u70 Z1099 70)⟩⟩,⟨⟨(R u70 Z273 70),Z1421,(R u56 Z2810 56),Z3910⟩,⟨Z574,Z1698,(R (R Z3209 u122 122) u125 125),Z4010⟩,⟨Z894,(R u56 (R u48 Z2025 48) 56),Z3477,Z4159⟩,⟨(R u71 Z1148 71),Z2551,Z3759,(R u71 Z1148 71)⟩⟩,⟨⟨(R u71 Z303 71),(R u29 Z1491 29),(R u56 Z2875 56),Z3938⟩,⟨(R u70 Z674 70),Z1852,(R (R Z3259 u123 123) u125 125),Z4032⟩,⟨Z952,(R Z2299 u41 41),Z3546,Z952⟩,⟨(R u57 Z1225 57),(R (R u115 (R Z2646 u113 113) 115) u123 123),Z3825,(R u57 Z1225 57)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1322,Z2753,Z3868⟩,⟨Z425,(R u96 Z1566 96),(R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58),Z3966⟩,⟨(R Z787 u112 112),(R u70 Z1940 70),Z3337,(R Z4068 u109 109)⟩,⟨(R u6 Z1065 6),(R (R (R Z2378 u106 106) u109 109) u112 112),Z3641,(R u6 Z1065 6)⟩⟩,⟨⟨Z162,(R u96 Z1408 96),Z2785,Z3897⟩,⟨(R u107 Z519 107),(R u96 Z1636 96),(R u57 (R u29 Z3123 29) 57),Z3986⟩,⟨Z856,(R u71 Z1997 71),Z3388,(R Z4120 u106 106)⟩,⟨(R u7 Z1116 7),(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3707,(R u7 Z1116 7)⟩⟩,⟨⟨(R u70 Z277 70),(R u29 Z1439 29),Z2821,(R Z3918 u106 106)⟩,⟨(R u29 Z590 29),Z1707,Z3228,Z4014⟩,⟨Z900,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3505,Z4166⟩,⟨(R u71 Z1155 71),(R (R Z2565 u52 52) u58 58),Z3763,(R u71 Z1155 71)⟩⟩,⟨⟨(R u71 Z311 71),(R u96 Z1519 96),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3942⟩,⟨Z686,Z1869,Z3291,Z4041⟩,⟨(R (R Z976 u28 28) u52 52),(R u48 Z2332 48),Z3566,(R (R Z976 u28 28) u52 52)⟩,⟨(R u57 (R u29 Z1234 29) 57),Z2688,Z3829,(R u57 (R u29 Z1234 29) 57)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z1346 u28 28),Z2758,Z3876⟩,⟨Z437,Z1578,(R (R Z3099 u122 122) u123 123),Z3974⟩,⟨(R u1 Z802 1),(R u70 Z1951 70),Z3352,Z4075⟩,⟨(R u6 Z1074 6),(R u48 Z2386 48),Z3653,(R u6 Z1074 6)⟩⟩,⟨⟨(R Z190 u100 100),(R u96 Z1412 96),Z2796,Z3902⟩,⟨Z532,(R u1 Z1644 1),(R (R Z3179 u58 58) u64 64),(R Z3994 u106 106)⟩,⟨Z866,(R u71 Z2003 71),Z3433,(R Z4135 u109 109)⟩,⟨(R u7 Z1124 7),(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3713,(R u7 Z1124 7)⟩⟩,⟨⟨(R u7 Z285 7),(R u29 Z1451 29),(R u115 Z2845 115),Z3926⟩,⟨(R u6 Z635 6),(R (R (R Z1741 u97 97) u100 100) u106 106),(R Z3234 u64 64),(R Z4020 u100 100)⟩,⟨(R u115 Z928 115),(R u107 Z2201 107),Z3512,(R u115 Z928 115)⟩,⟨(R u56 Z1170 56),(R (R Z2589 u113 113) u122 122),Z3778,(R u56 Z1170 56)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1525,(R u57 Z2922 57),Z3946⟩,⟨(R u7 Z697 7),(R (R (R Z1900 u69 69) u97 97) u109 109),(R (R Z3311 u112 112) u120 120),Z4047⟩,⟨Z992,Z2336,Z3572,Z992⟩,⟨Z1286,Z2706,Z3833,Z1286⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z1295 u28 28) u58 58),Z2723,Z3859⟩,⟨(R u71 (R u70 Z343 70) 71),(R u29 Z1546 29),(R u57 Z3000 57),(R Z3955 u100 100)⟩,⟨(R u71 Z720 71),(R u6 Z1918 6),Z3321,Z4056⟩,⟨Z1008,(R u48 Z2342 48),Z3591,Z1008⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1374 u89 89) u123 123),(R u56 Z2765 56),Z3881⟩,⟨Z474,(R u96 Z1620 96),(R u57 Z3110 57),Z3979⟩,⟨(R u65 Z824 65),(R u7 Z1968 7),Z3376,(R Z4108 u100 100)⟩,⟨(R u70 Z1091 70),(R Z2408 u43 43),Z3661,(R u70 Z1091 70)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u96 Z1418 96),Z2806,Z3907⟩,⟨(R (R Z553 u28 28) u44 44),Z1693,(R (R Z3205 u122 122) u125 125),Z4005⟩,⟨Z886,(R u56 Z2017 56),Z3469,Z4150⟩,⟨(R u71 Z1142 71),(R u57 Z2506 57),Z3754,(R u71 Z1142 71)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u29 Z1487 29),(R Z2856 u120 120),Z3935⟩,⟨(R u6 Z651 6),(R (R Z1823 u44 44) u52 52),Z3246,Z4029⟩,⟨(R u115 Z942 115),(R (R (R Z2275 u100 100) u106 106) u112 112),Z3531,(R u115 Z942 115)⟩,⟨(R Z1212 u120 120),(R (R u115 (R Z2642 u113 113) 115) u123 123),Z3806,(R Z1212 u120 120)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1319 u89 89) u122 122),(R (R Z2748 u113 113) u125 125),Z3863⟩,⟨(R u1 Z379 1),Z1552,(R (R (R (R Z3073 u44 44) u52 52) u58 58) u64 64),(R Z3961 u109 109)⟩,⟨(R u48 Z746 48),(R u6 Z1925 6),Z3331,Z4062⟩,⟨(R (R Z1051 u69 69) u93 93),Z2348,Z3632,(R (R Z1051 u69 69) u93 93)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1405,Z2771,Z3885⟩,⟨(R Z500 u43 43),(R u96 Z1628 96),(R u57 Z3117 57),Z3983⟩,⟨Z847,(R u7 Z1977 7),Z3384,(R (R Z4114 u106 106) u109 109)⟩,⟨(R u70 Z1100 70),(R u48 Z2437 48),Z3670,(R u70 Z1100 70)⟩⟩,⟨⟨(R u70 Z274 70),(R u29 Z1431 29),(R u56 Z2814 56),(R Z3915 u100 100)⟩,⟨Z577,Z1701,(R Z3210 u122 122),Z4011⟩,⟨Z896,(R u56 (R u48 Z2028 48) 56),Z3489,Z4160⟩,⟨(R u71 Z1150 71),Z2560,Z3760,(R u71 Z1150 71)⟩⟩,⟨⟨(R u71 Z308 71),Z1499,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3939⟩,⟨(R u70 Z676 70),Z1858,(R (R Z3260 u123 123) u125 125),(R Z4036 u100 100)⟩,⟨Z963,Z2329,Z3550,Z963⟩,⟨(R u57 Z1226 57),(R u115 Z2675 115),Z3826,(R u57 Z1226 57)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z1343 u28 28),(R u56 Z2754 56),Z3873⟩,⟨Z431,(R u96 Z1567 96),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3969⟩,⟨Z792,(R u70 Z1941 70),Z3339,Z4070⟩,⟨(R u6 Z1067 6),Z2382,Z3644,(R u6 Z1067 6)⟩⟩,⟨⟨Z163,Z1409,Z2786,Z3898⟩,⟨(R Z521 u73 73),(R u96 Z1637 96),(R u57 (R u29 Z3124 29) 57),(R Z3991 u100 100)⟩,⟨Z858,(R u71 Z1999 71),Z3390,(R Z4121 u106 106)⟩,⟨(R u7 Z1118 7),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3708,(R u7 Z1118 7)⟩⟩,⟨⟨(R u70 Z278 70),(R u29 Z1440 29),(R Z2832 u51 51),(R Z3921 u109 109)⟩,⟨(R u29 Z596 29),Z1710,Z3231,Z4015⟩,⟨Z903,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3508,Z4167⟩,⟨(R u71 Z1156 71),(R (R Z2567 u52 52) u58 58),Z3773,(R u71 Z1156 71)⟩⟩,⟨⟨(R u71 Z313 71),(R u96 Z1520 96),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3943⟩,⟨(R u7 Z691 7),(R Z1874 u5 5),(R u96 Z3294 96),Z4043⟩,⟨(R (R Z977 u28 28) u52 52),(R u48 Z2333 48),Z3568,(R (R Z977 u28 28) u52 52)⟩,⟨(R u57 (R u29 Z1235 29) 57),(R (R Z2699 u100 100) u120 120),Z3830,(R u57 (R u29 Z1235 29) 57)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z1370 u89 89) u123 123),Z2759,Z3877⟩,⟨Z440,Z1579,(R (R Z3100 u122 122) u123 123),Z3975⟩,⟨(R u1 Z804 1),Z1952,Z3353,Z4076⟩,⟨(R u6 Z1076 6),(R u48 Z2390 48),Z3654,(R u6 Z1076 6)⟩⟩,⟨⟨(R u6 Z255 6),(R u96 Z1413 96),Z2797,Z3903⟩,⟨Z538,(R u1 Z1647 1),(R (R Z3180 u58 58) u64 64),(R Z3997 u109 109)⟩,⟨Z868,(R u71 Z2004 71),Z3434,(R Z4137 u109 109)⟩,⟨(R u7 Z1126 7),(R u57 Z2493 57),Z3715,(R u7 Z1126 7)⟩⟩,⟨⟨(R u7 Z286 7),(R u29 Z1453 29),Z2846,Z3929⟩,⟨(R u6 Z641 6),Z1746,(R Z3235 u64 64),(R Z4021 u106 106)⟩,⟨(R u115 Z931 115),(R u107 (R u105 Z2211 105) 107),Z3514,(R u115 Z931 115)⟩,⟨(R u56 Z1176 56),(R (R Z2591 u113 113) u122 122),Z3780,(R u56 Z1176 56)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1526,(R u57 Z2923 57),Z3947⟩,⟨(R u7 Z700 7),Z1905,Z3317,Z4048⟩,⟨Z998,Z2337,Z3574,Z998⟩,⟨(R (R Z1291 u28 28) u58 58),Z2712,Z3835,(R (R Z1291 u28 28) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1316 u89 89),Z2724,Z3860⟩,⟨(R u71 (R u70 Z344 70) 71),(R u29 Z1547 29),(R u57 Z3003 57),(R Z3956 u100 100)⟩,⟨(R u71 Z729 71),(R u6 Z1921 6),Z3323,Z4058⟩,⟨(R u29 Z1013 29),(R u48 Z2343 48),Z3593,(R u29 Z1013 29)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u96 Z1402 96),(R u56 Z2766 56),Z3882⟩,⟨Z477,(R u96 Z1622 96),(R u57 Z3111 57),Z3980⟩,⟨(R u65 Z830 65),(R u7 Z1971 7),Z3378,(R Z4110 u100 100)⟩,⟨(R u70 Z1093 70),(R u107 Z2425 107),Z3663,(R u70 Z1093 70)⟩⟩,⟨⟨(R u70 Z271 70),(R u96 Z1419 96),(R u56 Z2808 56),Z3908⟩,⟨Z557,Z1695,(R (R Z3206 u122 122) u125 125),Z4006⟩,⟨Z889,(R u56 (R u48 Z2019 48) 56),Z3470,Z4151⟩,⟨(R u71 Z1144 71),(R Z2511 u51 51),Z3756,(R u71 Z1144 71)⟩⟩,⟨⟨(R u71 Z301 71),(R u29 Z1488 29),(R u56 Z2862 56),Z3936⟩,⟨(R u70 Z670 70),(R (R Z1824 u44 44) u52 52),Z3247,Z4030⟩,⟨Z945,Z2278,Z3534,Z945⟩,⟨(R u57 Z1220 57),(R (R u115 (R Z2644 u113 113) 115) u123 123),Z3816,(R u57 Z1220 57)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z1320 u89 89) u122 122),(R (R Z2751 u113 113) u125 125),Z3864⟩,⟨Z421,Z1553,(R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64),(R Z3962 u109 109)⟩,⟨(R u48 Z752 48),Z1926,Z3333,(R Z4065 u100 100)⟩,⟨(R (R Z1054 u69 69) u93 93),(R (R (R Z2376 u106 106) u109 109) u112 112),Z3633,(R (R Z1054 u69 69) u93 93)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u96 Z1406 96),Z2778,Z3886⟩,⟨(R u107 Z507 107),(R u96 Z1634 96),(R u57 (R u29 Z3118 29) 57),Z3984⟩,⟨Z849,(R u7 Z1978 7),Z3385,(R Z4116 u106 106)⟩,⟨(R u70 Z1102 70),(R u48 Z2439 48),Z3675,(R u70 Z1102 70)⟩⟩,⟨⟨(R u70 Z275 70),(R u29 Z1434 29),(R u56 Z2815 56),(R Z3916 u100 100)⟩,⟨Z578,Z1704,Z3211,Z4012⟩,⟨Z898,Z2135,Z3491,Z4161⟩,⟨(R u71 Z1152 71),(R (R Z2562 u52 52) u58 58),Z3761,(R u71 Z1152 71)⟩⟩,⟨⟨(R u71 Z309 71),Z1500,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3940⟩,⟨(R u70 Z677 70),Z1860,(R Z3262 u123 123),(R Z4037 u106 106)⟩,⟨(R (R Z973 u28 28) u52 52),(R u48 Z2330 48),Z3563,(R (R Z973 u28 28) u52 52)⟩,⟨(R u57 (R u29 Z1229 29) 57),(R u115 Z2677 115),Z3827,(R u57 (R u29 Z1229 29) 57)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z1344 u28 28),(R u56 Z2755 56),Z3874⟩,⟨Z433,(R u96 Z1569 96),Z3095,Z3970⟩,⟨(R u1 Z795 1),(R u70 Z1949 70),Z3341,Z4072⟩,⟨(R u6 Z1069 6),(R u48 Z2384 48),Z3645,(R u6 Z1069 6)⟩⟩,⟨⟨Z164,Z1410,Z2787,Z3900⟩,⟨Z527,(R u96 Z1638 96),Z3158,(R Z3992 u100 100)⟩,⟨Z860,(R u71 Z2000 71),Z3424,(R Z4122 u106 106)⟩,⟨(R u7 Z1120 7),(R (R u48 Z2459 48) u64 64),Z3710,(R u7 Z1120 7)⟩⟩,⟨⟨(R u70 Z279 70),(R u29 Z1445 29),(R u115 Z2843 115),(R Z3922 u109 109)⟩,⟨(R u29 Z599 29),Z1716,(R Z3232 u64 64),Z4016⟩,⟨(R Z921 u51 51),(R (R Z2143 u44 44) u58 58),Z3509,(R Z921 u51 51)⟩,⟨Z1163,Z2580,Z3775,Z1163⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u96 Z1522 96),(R u57 Z2919 57),Z3944⟩,⟨(R u7 Z694 7),(R Z1875 u5 5),(R u96 Z3297 96),Z4045⟩,⟨Z979,Z2334,Z3569,Z979⟩,⟨Z1269,Z2700,Z3831,Z1269⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1371 u89 89) u123 123),Z2760,Z3878⟩,⟨Z459,(R Z1586 u93 93),(R (R Z3101 u122 122) u123 123),Z3976⟩,⟨(R u1 Z811 1),Z1958,Z3372,(R (R Z4102 u100 100) u106 106)⟩,⟨(R u6 Z1077 6),(R u48 Z2392 48),Z3656,(R u6 Z1077 6)⟩⟩,⟨⟨(R u6 Z256 6),(R u96 Z1414 96),(R Z2802 u120 120),Z3904⟩,⟨(R (R Z550 u28 28) u44 44),(R u1 Z1650 1),(R (R Z3181 u58 58) u64 64),(R Z3998 u109 109)⟩,⟨Z873,Z2011,Z3437,(R Z4138 u109 109)⟩,⟨(R u7 Z1127 7),(R u57 Z2496 57),Z3733,(R u7 Z1127 7)⟩⟩,⟨⟨(R u7 Z287 7),(R u29 Z1454 29),Z2847,Z3930⟩,⟨(R u6 Z644 6),(R (R Z1772 u43 43) u51 51),(R Z3236 u64 64),(R Z4023 u109 109)⟩,⟨(R u115 Z933 115),(R u107 Z2214 107),Z3515,(R u115 Z933 115)⟩,⟨(R Z1184 u32 32),(R (R Z2592 u113 113) u122 122),Z3782,(R Z1184 u32 32)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z1532 u93 93),(R u57 Z2925 57),Z3948⟩,⟨(R u7 Z704 7),(R u6 Z1909 6),Z3318,(R Z4051 u100 100)⟩,⟨Z1001,Z2339,Z3575,Z1001⟩,⟨(R (R Z1292 u28 28) u58 58),Z2713,Z3837,(R (R Z1292 u28 28) u58 58)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476952 ok2476952)

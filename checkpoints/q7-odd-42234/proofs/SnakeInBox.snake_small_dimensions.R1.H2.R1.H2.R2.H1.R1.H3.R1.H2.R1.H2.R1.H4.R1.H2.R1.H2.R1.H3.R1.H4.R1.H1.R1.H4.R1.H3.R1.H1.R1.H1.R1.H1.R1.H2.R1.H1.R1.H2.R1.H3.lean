import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2398580 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 3227941) (lf 286727) (lf 286727)) (node (lf 127005338443943) (lf 116560312827956) (lf 127005338443943) (lf 127005338443943)) (lf 5839052867) (lf 13208364209916567142438)) (node (node (lf 139273) (lf 3408215) (lf 139273) (lf 139273)) (lf 7449485359) (lf 100949364644900102929465414) (lf 62129722712165)) (node (node (lf 1253401) (lf 3359103) (lf 1253401) (lf 1253401)) (lf 104465954168982) (lf 48934106603545) (lf 62129856716849)) (node (node (lf 14966579355) (lf 15436144742) (lf 14966579355) (lf 14966579355)) (lf 69823350956063) (lf 6376054863) (lf 140203706269886))) (node (node (node (lf 172037) (lf 3211569) (lf 172037) (lf 172037)) (node (lf 89464347826477860678582308) (lf 131953610063926) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 5436399685) (lf 66528037642343)) (node (node (lf 3422773267) (lf 3375461) (lf 3422773267) (lf 3422773267)) (lf 8781505959783715651750) (lf 7583965261) (lf 132507057823917)) (node (node (lf 7969822186296669536392) (lf 11274616837) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524816023605) (lf 136903762043093) (lf 9445818464106941382832)) (node (node (lf 1335331) (lf 12215001142) (lf 1335331) (lf 1335331)) (lf 12819292319) (lf 140202699579551) (lf 3350935))) (node (node (node (lf 1122313) (lf 3277119) (lf 1122313) (lf 1122313)) (node (lf 1342097980676988962) (lf 128657088397396) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 58829979623499) (lf 132506789404901)) (node (node (lf 83418980840616371454885892) (lf 3162479) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 132504104607917) (lf 12544200349672429731908) (lf 61030076833839)) (node (node (lf 14698143899) (lf 15435874309) (lf 14698143899) (lf 14698143899)) (lf 136901614297257) (lf 122610379350171) (lf 206716306915384)) (node (node (lf 55528894275619) (lf 16107315312) (lf 55528894275619) (lf 55528894275619)) (lf 17248559295) (lf 7181475939) (lf 3162383))) (node (node (node (lf 253969) (lf 3490121) (lf 253969) (lf 253969)) (node (lf 7315267629) (lf 139652607492186) (lf 7315267629) (lf 7315267629)) (lf 5436448837) (lf 61030076801099)) (node (node (lf 47832446984211) (lf 3375481) (lf 47832446984211) (lf 47832446984211)) (lf 1515701) (lf 103366625961301253300994070) (lf 140203907735759)) (node (node (lf 14832345237) (lf 11275395112) (lf 14832345237) (lf 14832345237)) (lf 1400987) (lf 6241869853) (lf 25502253148)) (node (node (lf 25841275035683) (lf 136349643374616) (lf 25841275035683) (lf 25841275035683)) (lf 13624729795) (lf 13134550210374361710628) (lf 3293463)))) (node (node (node (node (lf 1204357) (lf 3227943) (lf 1204357) (lf 1204357)) (node (lf 127005875298467) (lf 126455917625396) (lf 127005875298467) (lf 127005875298467)) (lf 6912925767) (lf 128108608413863)) (node (node (lf 1187977) (lf 3539287) (lf 1187977) (lf 1187977)) (lf 7449468967) (lf 16040730831) (lf 7315742797)) (node (node (lf 48929945346069) (lf 3473791) (lf 48929945346069) (lf 48929945346069)) (lf 1515577) (lf 8120901719) (lf 111225344864161882050265136)) (node (node (lf 8191210140627843104918) (lf 16107233392) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11732696719620923834398) (lf 8523603999) (lf 141303956250817))) (node (node (node (lf 1220741) (lf 3391797) (lf 1220741) (lf 1220741)) (node (lf 89464347826477860678565896) (lf 117660629778496) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 5973352519) (lf 66527500754985)) (node (node (lf 10403111059) (lf 3506533) (lf 10403111059) (lf 10403111059)) (lf 35737416605737) (lf 6107603027) (lf 1957999)) (node (node (lf 50029859676187) (lf 12214255621) (lf 50029859676187) (lf 50029859676187)) (lf 35737953443865) (lf 136354006221012) (lf 679987)) (node (node (lf 6644080675) (lf 14228267092) (lf 6644080675) (lf 6644080675)) (lf 140200551833775) (lf 6376104025) (lf 3514795))) (node (node (node (lf 756683911430455428) (lf 3408193) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 129204227498147) (lf 119861129461846) (lf 129204227498147) (lf 129204227498147)) (lf 12175328513094859710530) (lf 132506789404841)) (node (node (lf 117110136316053) (lf 3375473) (lf 117110136316053) (lf 117110136316053)) (lf 3691421747) (lf 12544200349672429617172) (lf 69826438291503)) (node (node (lf 1946378261) (lf 16107044869) (lf 1946378261) (lf 1946378261)) (lf 136902151184565) (lf 122060556427418) (lf 17249018073)) (node (node (lf 55528894341157) (lf 17046839422) (lf 55528894341157) (lf 55528894341157)) (lf 17248559265) (lf 6913024067) (lf 3293455))) (node (node (node (lf 9961593105864873607174) (lf 3260747) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1417387) (lf 136354743648356) (lf 1417387) (lf 1417387)) (lf 7315497029) (lf 13355938164705535279146)) (node (node (lf 100615582834835) (lf 3473785) (lf 100615582834835) (lf 100615582834835)) (lf 34638441930775) (lf 12617996332616565440534) (lf 131407411994799)) (node (node (lf 4228128799) (lf 12214919222) (lf 4228128799) (lf 4228128799)) (lf 1581229) (lf 761933) (lf 210015244632158)) (node (node (lf 56628003282983) (lf 105564391079976) (lf 56628003282983) (lf 56628003282983)) (lf 6778560579) (lf 15638241477) (lf 3490073)))) (node (node (node (node (lf 1335431) (lf 3424553) (lf 1335431) (lf 1335431)) (node (lf 8486322024707362447494) (lf 139650057355316) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 118211393151171) (lf 127558852591782)) (node (node (lf 1204243) (lf 3490139) (lf 1204243) (lf 1204243)) (lf 12819243183) (lf 14966972615) (lf 62129722662957)) (node (node (lf 84628054252200188107210760) (lf 1105925) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 66524279136309) (lf 5973385241) (lf 132507192107241)) (node (node (lf 35736342732825) (lf 17046757502) (lf 35736342732825) (lf 35736342732825)) (lf 12953575583) (lf 69825364418639) (lf 3162371))) (node (node (node (lf 73735) (lf 3522869) (lf 73735) (lf 73735)) (node (lf 128105521160359) (lf 128655746220096) (lf 128105521160359) (lf 128105521160359)) (lf 7047094341) (lf 62129454227497)) (node (node (lf 46730922074131) (lf 3424615) (lf 46730922074131) (lf 46730922074131)) (lf 91882494582086001678942224) (lf 5839151171) (lf 62129856929839)) (node (node (lf 1270064574955216914) (lf 14227767301) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 106115288719541) (lf 52233044189259) (lf 2039989)) (node (node (lf 87650737709102135901454371) (lf 14630920282) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 35738356228129) (lf 6241853473) (lf 3211529))) (node (node (node (lf 630829) (lf 3547567) (lf 630829) (lf 630829)) (node (lf 15772016811) (lf 131955757547606) (lf 15772016811) (lf 15772016811)) (lf 129207314800843) (lf 1117024664621465828)) (node (node (lf 7822230220957885309060) (lf 3482023) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 3691405331) (lf 14832803989) (lf 110621361574202983892762670)) (node (node (lf 6241361941) (lf 17046683653) (lf 6241361941) (lf 6241361941)) (lf 136902151184553) (lf 1810525) (lf 16711884985)) (node (node (lf 125905424130211) (lf 105563317338136) (lf 125905424130211) (lf 125905424130211)) (lf 4765294659) (lf 1876069) (lf 3178773))) (node (node (node (lf 1302663) (lf 3227987) (lf 1302663) (lf 1302663)) (node (lf 15906250925) (lf 136354877866086) (lf 15906250925) (lf 15906250925)) (lf 5436465223) (lf 130307900137643)) (node (node (lf 118209782161559) (lf 3219847) (lf 118209782161559) (lf 118209782161559)) (lf 11437260579666835947542) (lf 122060287959238) (lf 140203773452463)) (node (node (lf 4228112407) (lf 14228185172) (lf 4228112407) (lf 4228112407)) (lf 12953493677) (lf 121510733455517) (lf 141304358887647)) (node (node (lf 56628540203047) (lf 125355600674856) (lf 56628540203047) (lf 56628540203047)) (lf 6778626117) (lf 1892455) (lf 3244315)))) (node (node (node (node (lf 1597603) (lf 3195179) (lf 1597603) (lf 1597603)) (node (lf 57727112241189) (lf 119858981978166) (lf 57727112241189) (lf 57727112241189)) (lf 963883583311200390) (lf 62129454243941)) (node (node (lf 5570207763) (lf 3440993) (lf 5570207763) (lf 5570207763)) (lf 16040452267) (lf 1712209) (lf 7315693613)) (node (node (lf 119309428007061) (lf 1089553) (lf 119309428007061) (lf 119309428007061)) (lf 66524279136297) (lf 991321) (lf 9445818464107210014928)) (node (node (lf 87045020344130017658339344) (lf 11275477032) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 140200686117047) (lf 122610245099679) (lf 3227907))) (node (node (node (lf 1122439) (lf 3506487) (lf 1122439) (lf 1122439)) (node (lf 8560118005452542083208) (lf 117661971955796) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 12101532535097922191368) (lf 8121098345)) (node (node (lf 46732801155093) (lf 3359083) (lf 46732801155093) (lf 46732801155093)) (lf 132503030849709) (lf 102157552558725185994768402) (lf 69826572574799)) (node (node (lf 10537361555) (lf 14630469637) (lf 10537361555) (lf 10537361555)) (lf 106115288719529) (lf 12765570287955624935450) (lf 136354744402100)) (node (node (lf 93469629776035) (lf 15436226662) (lf 93469629776035) (lf 93469629776035)) (lf 1441187619047669792) (lf 1585318752055590944) (lf 3244301))) (node (node (node (lf 1286277) (lf 3375433) (lf 1286277) (lf 1286277)) (node (lf 3288703019) (lf 126458467762266) (lf 3288703019) (lf 3288703019)) (lf 128657491869899) (lf 1925227)) (node (node (lf 30238650343447) (lf 3424627) (lf 30238650343447) (lf 30238650343447)) (lf 1387139475112869908) (lf 52232775720983) (lf 132507192090799)) (node (node (lf 14832345243) (lf 1187975) (lf 14832345243) (lf 14832345243)) (lf 9150449853405433594008) (lf 6241869853) (lf 1153058409375531192)) (node (node (lf 6641602578041397330052) (lf 125354526933016) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 6644392003) (lf 59930430971941) (lf 3162391))) (node (node (node (lf 1695903) (lf 3424597) (lf 1695903) (lf 1695903)) (node (lf 1433647) (lf 139653681234026) (lf 1433647) (lf 1433647)) (lf 7449731147) (lf 1071986469458493610)) (node (node (lf 118209782210711) (lf 3441021) (lf 118209782210711) (lf 118209782210711)) (lf 105015777091751) (lf 1777753) (lf 9372026984762365821102)) (node (node (lf 12819112095) (lf 14630838362) (lf 12819112095) (lf 12819112095)) (lf 35738356211759) (lf 6376087639) (lf 140754603065566)) (node (node (lf 88859811120685952352403462) (lf 136350717116456) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 125357547602052) (lf 13208364209916567371846) (lf 3244321))))) (node (node (node (node (node (lf 286739) (lf 3309861) (lf 286739) (lf 286739)) (node (lf 127005875314855) (lf 117659824472116) (lf 127005875314855) (lf 127005875314855)) (lf 6912794691) (lf 13208364209366475784230)) (node (node (lf 270353) (lf 3424599) (lf 270353) (lf 270353)) (lf 3154468903) (lf 14027448523) (lf 7584194667)) (node (node (lf 18143619768341) (lf 3383707) (lf 18143619768341) (lf 18143619768341)) (lf 101167352037526) (lf 729175) (lf 62129454063665)) (node (node (lf 12819095703) (lf 15704342535) (lf 12819095703) (lf 12819095703)) (lf 69823216672815) (lf 8523604055) (lf 141304358969585))) (node (node (node (lf 303109) (lf 3244337) (lf 303109) (lf 303109)) (node (lf 89464347790445215167578120) (lf 136351656640566) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 5973270597) (lf 7584161895)) (node (node (lf 82814444134824463330082835) (lf 3391845) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1450033) (lf 925777) (lf 131957302051044)) (node (node (lf 7969822190145161576584) (lf 11275378728) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 31339638497305) (lf 119311441764505) (lf 9445818463007429755056)) (node (node (lf 2617548835) (lf 12885426193) (lf 2617548835) (lf 2617548835)) (lf 17114325175) (lf 1004422578034032798) (lf 3416479))) (node (node (node (lf 2751668233) (lf 3309887) (lf 2751668233) (lf 2751668233)) (node (lf 1342130966160048171) (lf 131955623329876) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 58829979639883) (lf 136904835916005)) (node (node (lf 86321931657363) (lf 3285391) (lf 86321931657363) (lf 86321931657363)) (lf 132504104607913) (lf 12544200349672429731860) (lf 69826438324303)) (node (node (lf 14698111123) (lf 15436128358) (lf 14698111123) (lf 14698111123)) (lf 136901614297241) (lf 122610245001371) (lf 1693419987324829752)) (node (node (lf 29140078370853) (lf 16643981329) (lf 29140078370853) (lf 29140078370853)) (lf 141300197744817) (lf 6778806339) (lf 3211535))) (node (node (node (lf 385041) (lf 3162443) (lf 385041) (lf 385041)) (node (lf 7315234853) (lf 126459138850916) (lf 7315234853) (lf 7315234853)) (lf 6241787981) (lf 61030076801067)) (node (node (lf 47832447049751) (lf 3408249) (lf 47832447049751) (lf 47832447049751)) (lf 1482917) (lf 12617996333166656897046) (lf 140203907735727)) (node (node (lf 1810589) (lf 12080021511) (lf 1810589) (lf 1810589)) (lf 12819194011) (lf 6241820749) (lf 25502253148)) (node (node (lf 30239321546787) (lf 139648178307096) (lf 30239321546787) (lf 30239321546787)) (lf 111063963566275) (lf 13134568224772871192612) (lf 3375385)))) (node (node (node (node (lf 1335429) (lf 3309863) (lf 1335429) (lf 1335429)) (node (lf 127005875364007) (lf 128654940913716) (lf 127005875364007) (lf 127005875364007)) (lf 56630687883331) (lf 131407143297191)) (node (node (lf 1319057) (lf 3359067) (lf 1319057) (lf 1319057)) (lf 7449600047) (lf 13893198023) (lf 7315742765)) (node (node (lf 18143619768329) (lf 3506559) (lf 18143619768329) (lf 18143619768329)) (lf 35737953558581) (lf 66526426882073) (lf 13577312605488510795824)) (node (node (lf 1318945) (lf 16643981319) (lf 1318945) (lf 1318945)) (lf 11732696719070564040734) (lf 69825364451415) (lf 141304291852480))) (node (node (node (lf 1351813) (lf 3424565) (lf 1351813) (lf 1351813)) (node (lf 101716168335525) (lf 119859653066816) (lf 101716168335525) (lf 101716168335525)) (lf 7047094343) (lf 7047274537)) (node (node (lf 84672462880915) (lf 3539301) (lf 84672462880915) (lf 84672462880915)) (lf 62126769446957) (lf 5704933443) (lf 62129856929895)) (node (node (lf 50029725442067) (lf 12214902838) (lf 50029725442067) (lf 50029725442067)) (lf 66524816023593) (lf 136354006220952) (lf 203416228479026)) (node (node (lf 2886000675) (lf 14362001425) (lf 2886000675) (lf 2886000675)) (lf 140200551833759) (lf 6376103969) (lf 3547567))) (node (node (node (lf 237585) (lf 3440961) (lf 237585) (lf 237585)) (node (lf 15772000427) (lf 125358687682646) (lf 15772000427) (lf 15772000427)) (lf 12175328519692063703115) (lf 136904835915945)) (node (node (lf 117110136348821) (lf 3408241) (lf 117110136348821) (lf 117110136348821)) (lf 3557187619) (lf 14832836821) (lf 110621361578709332567834670)) (node (node (lf 6241361947) (lf 16107217008) (lf 6241361947) (lf 6241361947)) (lf 136901614280873) (lf 999920078253801626) (lf 17249018041)) (node (node (lf 88253503491431971867082756) (lf 92369177608216) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 141300197630113) (lf 6913024035) (lf 3326223))) (node (node (node (lf 1302673) (lf 3293515) (lf 1302673) (lf 1302673)) (node (lf 15906218155) (lf 139653278580836) (lf 15906218155) (lf 15906218155)) (lf 7315628109) (lf 13355929156955920744490)) (node (node (lf 118207768879251) (lf 3506553) (lf 118207768879251) (lf 118207768879251)) (lf 34638307680279) (lf 122610110881991) (lf 140203773485263)) (node (node (lf 6375612447) (lf 12885426183) (lf 6375612447) (lf 6375612447)) (lf 1581213) (lf 761885) (lf 210015244632126)) (node (node (lf 56628540153895) (lf 116559507521576) (lf 56628540153895) (lf 56628540153895)) (lf 46734412128323) (lf 15638241445) (lf 3522841)))) (node (node (node (node (lf 1597575) (lf 3457321) (lf 1597575) (lf 1597575)) (node (lf 8486322024707295297670) (lf 105565330604086) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 127007486173379) (lf 1071984270166769830)) (node (node (lf 1543675923) (lf 3318163) (lf 1543675923) (lf 1543675923)) (lf 16040468655) (lf 16040714439) (lf 7584194637)) (node (node (lf 84628054252200188107194376) (lf 1089543) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 35737953558569) (lf 8120901717) (lf 141303419363561)) (node (node (lf 2214830105) (lf 10200743953) (lf 2214830105) (lf 2214830105)) (lf 17114341567) (lf 69825364418591) (lf 3187075))) (node (node (node (lf 188423) (lf 3359031) (lf 188423) (lf 188423)) (node (lf 6789194545579406164104) (lf 131954281152576) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5436383241) (lf 8121032805)) (node (node (lf 46732801122323) (lf 3457383) (lf 46732801122323) (lf 46732801122323)) (lf 91882494649641645491191824) (lf 5839151123) (lf 69826572574823)) (node (node (lf 87421711769747) (lf 14228168788) (lf 87421711769747) (lf 87421711769747)) (lf 101717107974313) (lf 52232909905995) (lf 1876181)) (node (node (lf 11208532131) (lf 15301640209) (lf 11208532131) (lf 11208532131)) (lf 35738356162593) (lf 6241787937) (lf 3227913))) (node (node (node (lf 9887797121271134814212) (lf 3391811) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 15771984035) (lf 136353804124246) (lf 15771984035) (lf 15771984035)) (lf 129207314768067) (lf 1117020816129425576)) (node (node (lf 1237015) (lf 3506545) (lf 1237015) (lf 1237015)) (lf 1482805) (lf 14295802005) (lf 132507192090855)) (node (node (lf 10478164982626875818004) (lf 17046741118) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 136902151184537) (lf 6241869909) (lf 141303956185305)) (node (node (lf 125905692565667) (lf 116558433779736) (lf 125905692565667) (lf 125905692565667)) (lf 5033730115) (lf 59930162520133) (lf 3195157))) (node (node (node (lf 1433735) (lf 3342675) (lf 1433735) (lf 1433735)) (node (lf 1417381) (lf 139653412798566) (lf 1417381) (lf 1417381)) (lf 6376005711) (lf 131407411765419)) (node (node (lf 100615985488019) (lf 3375485) (lf 100615985488019) (lf 100615985488019)) (lf 11437233557518980268054) (lf 122060287959190) (lf 9372026984762366017742)) (node (node (lf 6375596055) (lf 14362001415) (lf 6375596055) (lf 6375596055)) (lf 12953493661) (lf 14832844956) (lf 141304358887615)) (node (node (lf 88858040197222780681601030) (lf 126455112319016) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 6778691653) (lf 57731273482279) (lf 3277083)))) (node (node (node (node (lf 873787397950718084) (lf 3244331) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 26940786663433) (lf 125356540198966) (lf 26940786663433) (lf 26940786663433)) (lf 1035941177349128326) (lf 66527500755045)) (node (node (lf 1812127763) (lf 3473761) (lf 1812127763) (lf 1812127763)) (lf 12819226791) (lf 663631) (lf 110016382146554406048989228)) (node (node (lf 6789122479188201341064) (lf 1187973) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524279136281) (lf 729113) (lf 9445818464107210014896)) (node (node (lf 106113677910169) (lf 12080021521) (lf 106113677910169) (lf 106113677910169)) (lf 140200686117039) (lf 140202699612367) (lf 3260675))) (node (node (node (lf 1237127) (lf 3522871) (lf 1237127) (lf 1237127)) (node (lf 8560118009301034123400) (lf 119860995244116) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 12101532535098593296392) (lf 66528037642281)) (node (node (lf 46732801187861) (lf 3391851) (lf 46732801187861) (lf 46732801187861)) (lf 132503030849705) (lf 1744981) (lf 69826572574767)) (node (node (lf 14698127515) (lf 14630821978) (lf 14698127515) (lf 14698127515)) (lf 106115288719513) (lf 12765561280206010400794) (lf 2039929)) (node (node (lf 1351717) (lf 15704342545) (lf 1351717) (lf 1351717)) (lf 1441187619047604256) (lf 1585318751787155488) (lf 3260685))) (node (node (node (lf 1417349) (lf 3408201) (lf 1417349) (lf 1417349)) (node (lf 3020251173) (lf 128657491050586) (lf 3020251173) (lf 3020251173)) (lf 5167996997) (lf 61030211084387)) (node (node (lf 47830836387863) (lf 3473779) (lf 47830836387863) (lf 47830836387863)) (lf 11363446580124630417428) (lf 52232641470487) (lf 140203907735783)) (node (node (lf 10805813397) (lf 10200743943) (lf 10805813397) (lf 10805813397)) (lf 9150449853405299277976) (lf 6241869909) (lf 25502253148)) (node (node (lf 8412526040113556504708) (lf 126454038577176) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 97322144410151951708749891) (lf 59930162274341) (lf 3211543))) (node (node (node (lf 1695919) (lf 3473749) (lf 1695919) (lf 1695919)) (node (lf 3288719403) (lf 136355548954736) (lf 3288719403) (lf 3288719403)) (lf 6375989319) (lf 129758144315562)) (node (node (lf 6715326495144419672198) (lf 3473789) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 101717107859607) (lf 5973401685) (lf 9372026984762097385646)) (node (node (lf 14966595743) (lf 15301640199) (lf 14966595743) (lf 14966595743)) (lf 35738356211743) (lf 6376087631) (lf 140754603065534)) (node (node (lf 100616656707747) (lf 139649252048936) (lf 100616656707747) (lf 100616656707747)) (lf 1026937276495052932) (lf 13208364209916567371814) (lf 3277089))))) (node (node (node (node (node (lf 548899) (lf 3162407) (lf 548899) (lf 548899)) (node (lf 100617059360931) (lf 119858847760436) (lf 100617059360931) (lf 100617059360931)) (lf 5839118407) (lf 131407277777095)) (node (node (lf 401425) (lf 3473751) (lf 401425) (lf 401425)) (lf 4228243499) (lf 14027448519) (lf 7315742821)) (node (node (lf 13745439023113) (lf 3408255) (lf 13745439023113) (lf 13745439023113)) (lf 855785096552431766) (lf 8120901719) (lf 13577312605488510992464)) (node (node (lf 14966579351) (lf 15704580202) (lf 14966579351) (lf 14966579351)) (lf 69823216672799) (lf 6376054815) (lf 141304358969537))) (node (node (node (lf 565253) (lf 3309873) (lf 565253) (lf 565253)) (node (lf 89464347826474012186542088) (lf 139650191573046) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 7047012421) (lf 62129454243881)) (node (node (lf 10134659219) (lf 3424613) (lf 10134659219) (lf 10134659219)) (lf 62125695688745) (lf 14027440272) (lf 130307833233580)) (node (node (lf 7969822190145161560200) (lf 12080021509) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524279119913) (lf 136903762043033) (lf 811091)) (node (node (lf 2885984291) (lf 12886089792) (lf 2885984291) (lf 2885984291)) (lf 17114325167) (lf 1144036915530023070) (lf 3449251))) (node (node (node (lf 79790579942186610048679940) (lf 3350935) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11745468587) (lf 136353669906516) (lf 11745468587) (lf 11745468587)) (lf 58829979607107) (lf 128108608659625)) (node (node (lf 117108257235091) (lf 3309935) (lf 117108257235091) (lf 117108257235091)) (lf 7084346957107568115856) (lf 12544182333624451366932) (lf 69826438324271)) (node (node (lf 981871590655615122) (lf 15704342533) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115288703145) (lf 122060556427466) (lf 1693419987324829752)) (node (node (lf 55528357437477) (lf 16644186232) (lf 55528357437477) (lf 55528357437477)) (lf 17248559289) (lf 6778806307) (lf 3244303))) (node (node (node (lf 647185) (lf 3195211) (lf 647185) (lf 647185)) (node (lf 11879686315) (lf 128658162139236) (lf 11879686315) (lf 11879686315)) (lf 7315529805) (lf 13355938164705535475786)) (node (node (lf 84022336846697872777953286) (lf 3424633) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1499191) (lf 12617969311018801217558) (lf 140203773485287)) (node (node (lf 1302559) (lf 12080701492) (lf 1302559) (lf 1302559)) (lf 12752076954) (lf 761941) (lf 2089087)) (node (node (lf 56627600613411) (lf 98967321215016) (lf 56627600613411) (lf 56627600613411)) (lf 1613893) (lf 13134568226422339960868) (lf 3408153)))) (node (node (node (node (lf 1597573) (lf 3375401) (lf 1597573) (lf 1597573)) (node (lf 6715398561535624495238) (lf 131953475846196) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 56630687948871) (lf 130857454854342)) (node (node (lf 1450129) (lf 3391835) (lf 1450129) (lf 1450129)) (lf 11879702699) (lf 14966972619) (lf 7584194661)) (node (node (lf 84628054252200188107210772) (lf 3539327) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 31339772813353) (lf 729173) (lf 13577312605488242360368)) (node (node (lf 2214846489) (lf 16644104312) (lf 2214846489) (lf 2214846489)) (lf 12953575607) (lf 69825364451407) (lf 141304291786944))) (node (node (node (lf 1613957) (lf 3473717) (lf 1613957) (lf 1613957)) (node (lf 101716705222823) (lf 125357211287616) (lf 101716705222823) (lf 101716705222823)) (lf 5436399625) (lf 66528037642341)) (node (node (lf 1220629) (lf 3359079) (lf 1220629) (lf 1220629)) (lf 62126769446953) (lf 5704933395) (lf 69826572574827)) (node (node (lf 1270031589472165906) (lf 12885426181) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 66524816023577) (lf 136354006204568) (lf 2040037)) (node (node (lf 3422871587) (lf 14362484822) (lf 3422871587) (lf 3422871587)) (lf 9371810785588483047582) (lf 6376071201) (lf 3383707))) (node (node (node (lf 368657) (lf 3473729) (lf 368657) (lf 368657)) (node (lf 11745452195) (lf 126458199326806) (lf 11745452195) (lf 11745452195)) (lf 120410416439491) (lf 132506789388457)) (node (node (lf 6641530511650192507012) (lf 3441009) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3557187603) (lf 14564368581) (lf 110620845065368920025317422)) (node (node (lf 2214830101) (lf 16643981317) (lf 2214830101) (lf 2214830101)) (lf 136901614280857) (lf 120960977551514) (lf 16712016089)) (node (node (lf 88255274378863047984037892) (lf 98966247473176) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 9445602264933327044768) (lf 7181459523) (lf 3358995))) (node (node (node (lf 1433745) (lf 3342667) (lf 1433745) (lf 1433745)) (node (lf 11879686309) (lf 128658296356966) (lf 11879686309) (lf 11879686309)) (lf 1695823) (lf 13355938164155175485482)) (node (node (lf 100615985504407) (lf 3539321) (lf 100615985504407) (lf 100615985504407)) (lf 34638307581975) (lf 122610110881943) (lf 140203773485231)) (node (node (lf 4228112411) (lf 12886007872) (lf 4228112411) (lf 4228112411)) (lf 1482925) (lf 6241820749) (lf 210015244501054)) (node (node (lf 56628003266595) (lf 117659019165736) (lf 56628003266595) (lf 56628003266595)) (lf 55531042021443) (lf 15906676933) (lf 3162395)))) (node (node (node (node (lf 1335443) (lf 3522857) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 116560447045686) (lf 1384489) (lf 1384489)) (lf 127008023044291) (lf 130857387475110)) (node (node (lf 1812111379) (lf 3375457) (lf 1812111379) (lf 1812111379)) (lf 11745452199) (lf 16040845519) (lf 7584194605)) (node (node (lf 119307817394327) (lf 1106053) (lf 119307817394327) (lf 119307817394327)) (lf 35737953558553) (lf 5973385241) (lf 141303419347177)) (node (node (lf 4362346525) (lf 10201735192) (lf 4362346525) (lf 4362346525)) (lf 106115691372719) (lf 122610245099727) (lf 3195139))) (node (node (node (lf 319495) (lf 3408183) (lf 319495) (lf 319495)) (node (lf 8560118009301034123428) (lf 136352327729216) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5973254153) (lf 66527500738601)) (node (node (lf 29139004497941) (lf 3506535) (lf 29139004497941) (lf 29139004497941)) (lf 91882494649641645356941328) (lf 6107586627) (lf 62129856897103)) (node (node (lf 10671595675) (lf 14362001413) (lf 10671595675) (lf 10671595675)) (lf 101717107974297) (lf 12765570287955625001034) (lf 1876149)) (node (node (lf 11476967587) (lf 15302008932) (lf 11476967587) (lf 11476967587)) (lf 35737953509409) (lf 1585318752055656528) (lf 3178765))) (node (node (node (lf 1286289) (lf 3162439) (lf 1286289) (lf 1286289)) (node (lf 1053937981860438178) (lf 139652339056726) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 119860593516738) (lf 1117024664621465768)) (node (node (lf 30238247673875) (lf 3359091) (lf 30238247673875) (lf 30238247673875)) (lf 29140480991253) (lf 990910679573102740) (lf 140203907735787)) (node (node (lf 10537361557) (lf 1187847) (lf 10537361557) (lf 10537361557)) (lf 136901614182553) (lf 6241869901) (lf 141303956185273)) (node (node (lf 125905692598437) (lf 117657945423896) (lf 125905692598437) (lf 125905692598437)) (lf 5570601027) (lf 59930162520101) (lf 3227925))) (node (node (node (lf 1695879) (lf 3375445) (lf 1695879) (lf 1695879)) (node (lf 15906218149) (lf 131957099724906) (lf 15906218149) (lf 15906218149)) (lf 7449747535) (lf 130857723322570)) (node (node (lf 118208171532435) (lf 3391869) (lf 118208171532435) (lf 118208171532435)) (lf 11437260579666835849238) (lf 118761685827734) (lf 9372026984762366017710)) (node (node (lf 6375858207) (lf 14362402902) (lf 6375858207) (lf 6375858207)) (lf 105565197271196) (lf 14832795804) (lf 141304358756543)) (node (node (lf 88859811084653856798556166) (lf 128654135607336) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 55531042086981) (lf 61029942616135) (lf 3391773)))) (node (node (node (node (lf 1089541) (lf 3309867) (lf 1089541) (lf 1089541)) (node (lf 26940786647049) (lf 126456051843126) (lf 26940786647049) (lf 26940786647049)) (lf 1035945575865442438) (lf 7047274597)) (node (node (lf 3422740499) (lf 3490145) (lf 3422740499) (lf 3422740499)) (lf 16040452263) (lf 7583965263) (lf 132507057873125)) (node (node (lf 7969714099905612644488) (lf 10200743941) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35737953542185) (lf 8120901657) (lf 8892402629997261095088)) (node (node (lf 725166411895472272) (lf 12080783412) (lf 725166411895472272) (lf 725166411895472272)) (lf 140200686117023) (lf 140202699612319) (lf 3293443))) (node (node (node (lf 1368199) (lf 3162431) (lf 1368199) (lf 1368199)) (node (lf 8560118009301034107016) (lf 125358553464916) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 12101532535098593280008) (lf 7584161833)) (node (node (lf 83417800140907063963435012) (lf 3457387) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 132504104607919) (lf 51132995624981) (lf 69826438324327)) (node (node (lf 10671579283) (lf 15301640197) (lf 10671579283) (lf 10671579283)) (lf 136902151184567) (lf 12765570287405265141786) (lf 206716307046488)) (node (node (lf 29139809902627) (lf 15704662122) (lf 29139809902627) (lf 29139809902627)) (lf 11806208975238511067168) (lf 1585317652275527712) (lf 3293453))) (node (node (node (lf 1417373) (lf 3424585) (lf 1417373) (lf 1417373)) (node (lf 7315234859) (lf 131956025983066) (lf 7315234859) (lf 7315234859)) (lf 6241755211) (lf 61030211084363)) (node (node (lf 47832447000599) (lf 3506547) (lf 47832447000599) (lf 47832447000599)) (lf 1387137825643986964) (lf 47834326425623) (lf 132507192058063)) (node (node (lf 1319069) (lf 10201653272) (lf 1319069) (lf 1319069)) (lf 1564843) (lf 51133398294557) (lf 3113068)) (node (node (lf 8412526040113757855876) (lf 128653061865496) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 13356277955) (lf 13134568226422340206660) (lf 3227927))) (node (node (node (lf 927837191354318982) (lf 3490133) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3288719399) (lf 139654083887216) (lf 3288719399) (lf 3288719399)) (lf 7449731143) (lf 130857655943338)) (node (node (lf 7895918115861830975622) (lf 3506557) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 105015642742935) (lf 5973401685) (lf 1974385)) (node (node (lf 10671579287) (lf 15301927012) (lf 10671579287) (lf 10671579287)) (lf 69823350956087) (lf 8523604059) (lf 140754602934462)) (node (node (lf 127004935774371) (lf 100067638165556) (lf 127004935774371) (lf 127004935774371)) (lf 125358554259588) (lf 108202919607636519910162470) (lf 3359011))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3211559) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127005338427555) (lf 125356405981236) (lf 127005338427555) (lf 127005338427555)) (lf 6912860231) (lf 131407277777063)) (node (node (lf 663569) (lf 3490135) (lf 663569) (lf 663569)) (lf 4228243495) (lf 14966989007) (lf 59930565189677)) (node (node (lf 31337759301653) (lf 3441023) (lf 31337759301653) (lf 31337759301653)) (lf 104465886920854) (lf 5973401625) (lf 13577312605488510992432)) (node (node (lf 14966841503) (lf 16107044871) (lf 14966841503) (lf 14966841503)) (lf 11732417495893667069982) (lf 8523604047) (lf 141304358904001))) (node (node (node (lf 1122437) (lf 3375413) (lf 1122437) (lf 1122437)) (node (lf 89464347826477860678582280) (lf 116561118134336) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 4765294601) (lf 8121032807)) (node (node (lf 10403094675) (lf 3457381) (lf 10403094675) (lf 10403094675)) (lf 62126769446959) (lf 5839167571) (lf 131957302001836)) (node (node (lf 1269787) (lf 12080685108) (lf 1269787) (lf 1269787)) (lf 66524279119897) (lf 136903762026649) (lf 811059)) (node (node (lf 3422855203) (lf 14227767313) (lf 3422855203) (lf 3422855203)) (lf 17114325151) (lf 1144036915261587614) (lf 3482023))) (node (node (node (lf 684626317392527492) (lf 3375425) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11611234467) (lf 139652204838996) (lf 11611234467) (lf 11611234467)) (lf 12175256455500821782594) (lf 136905372803303)) (node (node (lf 117108525670547) (lf 3342703) (lf 117108525670547) (lf 117108525670547)) (lf 8855301943827497320592) (lf 12544200348022960848916) (lf 69826438291535)) (node (node (lf 1286173) (lf 15704563818) (lf 1286173) (lf 1286173)) (lf 106115288703129) (lf 999920078253801626) (lf 17249018089)) (node (node (lf 55528894308389) (lf 17046683665) (lf 55528894308389) (lf 55528894308389)) (lf 17248559281) (lf 7181492323) (lf 3260687))) (node (node (node (lf 647199) (lf 3244363) (lf 647199) (lf 647199)) (node (lf 11611234469) (lf 131956697071716) (lf 11611234469) (lf 11611234469)) (lf 6241755205) (lf 13355938164705535475754)) (node (node (lf 84023517438318590189256710) (lf 3449251) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 34638441930791) (lf 12617996333166656798742) (lf 131407411994831)) (node (node (lf 2214846487) (lf 12214255623) (lf 2214846487) (lf 2214846487)) (lf 1581237) (lf 6241820701) (lf 69826438225983)) (node (node (lf 30239724216359) (lf 100066832859176) (lf 30239724216359) (lf 30239724216359)) (lf 5704818755) (lf 15906709733) (lf 3424537)))) (node (node (node (node (lf 1204359) (lf 3408169) (lf 1204359) (lf 1204359)) (node (lf 8486285992611741450374) (lf 136351522422836) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 98531217821735768159698950) (lf 130857454854310)) (node (node (lf 1712273) (lf 3440987) (lf 1712273) (lf 1712273)) (lf 11879702695) (lf 16040714443) (lf 62129722662989)) (node (node (lf 84628054252196339615170568) (lf 57349) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 31339772813337) (lf 8120901717) (lf 13577312604388730732592)) (node (node (lf 4362346527) (lf 17046683655) (lf 4362346527) (lf 4362346527)) (lf 12953575599) (lf 69825364451359) (lf 141303889133760))) (node (node (node (lf 1105927) (lf 3506485) (lf 1105927) (lf 1105927)) (node (lf 128104984289447) (lf 126456722931776) (lf 128104984289447) (lf 128104984289447)) (lf 7047159879) (lf 7584161893)) (node (node (lf 29138736029715) (lf 3408231) (lf 29138736029715) (lf 29138736029715)) (lf 91880723694654925561987088) (lf 6107619411) (lf 62129856929871)) (node (node (lf 1270064574955225115) (lf 12885991488) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 66524279021593) (lf 1794139) (lf 2040021)) (node (node (lf 6644097059) (lf 14630469649) (lf 6644097059) (lf 6644097059)) (lf 1581121) (lf 6376005665) (lf 3178761))) (node (node (node (lf 630801) (lf 3522881) (lf 630801) (lf 630801)) (node (lf 129204361715875) (lf 128657222615126) (lf 129204361715875) (lf 129204361715875)) (lf 129206509461699) (lf 136905372803241)) (node (node (lf 7822230220957683957892) (lf 3457393) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3691405347) (lf 14832804037) (lf 110621361578709332567638062)) (node (node (lf 6241394717) (lf 16644087928) (lf 6241394717) (lf 6241394717)) (lf 106115288604825) (lf 122060489179290) (lf 16712016057)) (node (node (lf 95119098552483) (lf 100065759117336) (lf 95119098552483) (lf 95119098552483)) (lf 1597507) (lf 7181459491) (lf 3522835))) (node (node (node (lf 1695889) (lf 3440975) (lf 1695889) (lf 1695889)) (node (lf 1450157) (lf 131956831289446) (lf 1450157) (lf 1450157)) (lf 5436465227) (lf 131407546245323)) (node (node (lf 118208171548823) (lf 3187075) (lf 118208171548823) (lf 118208171548823)) (lf 11437260579666835947558) (lf 122609976533143) (lf 140203773452495)) (node (node (lf 6375596059) (lf 14227767303) (lf 6375596059) (lf 6375596059)) (lf 1482909) (lf 6241820701) (lf 1720444884026638398)) (node (node (lf 56628540137507) (lf 119858042454056) (lf 56628540137507) (lf 56628540137507)) (lf 5704884293) (lf 1062977070777794724) (lf 3195163)))) (node (node (node (node (lf 1597587) (lf 3162411) (lf 1597587) (lf 1597587)) (node (lf 26940786663461) (lf 117659958689846) (lf 26940786663461) (lf 26940786663461)) (lf 127008023109831) (lf 1908841)) (node (node (lf 3422724115) (lf 3408225) (lf 3422724115) (lf 3422724115)) (lf 12819226795) (lf 8781650092566125297862) (lf 7315693645)) (node (node (lf 119307280490633) (lf 1187845) (lf 119307280490633) (lf 119307280490633)) (lf 66524816023607) (lf 66526426865689) (lf 141303419314353)) (node (node (lf 4362346521) (lf 11274616849) (lf 4362346521) (lf 4362346521)) (lf 106115691372703) (lf 140202699612375) (lf 3219847))) (node (node (node (lf 581639) (lf 3424567) (lf 581639) (lf 581639)) (node (lf 8560081976655523119240) (lf 139650862661696) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 12101532535098593296452) (lf 7047258153)) (node (node (lf 46731190542357) (lf 3539303) (lf 46731190542357) (lf 46731190542357)) (lf 97318524526761) (lf 6107586579) (lf 62129856897071)) (node (node (lf 120407194837147) (lf 14362386518) (lf 120407194837147) (lf 120407194837147)) (lf 136901614297269) (lf 12765570287955625000986) (lf 1745077)) (node (node (lf 11476983971) (lf 15435874321) (lf 11476983971) (lf 11476983971)) (lf 1441187619047669808) (lf 1585318752055656480) (lf 3195149))) (node (node (node (lf 1417361) (lf 3227975) (lf 1417361) (lf 1417361)) (node (lf 1417261) (lf 125358956118106) (lf 1417261) (lf 1417261)) (lf 128656686538946) (lf 1117024664621449384)) (node (node (lf 47830433718291) (lf 3391859) (lf 47830433718291) (lf 47830433718291)) (lf 1387139475112869924) (lf 1761367) (lf 132507192090831)) (node (node (lf 1286299) (lf 1105937) (lf 1286299) (lf 1286299)) (lf 9150449853405433594024) (lf 761947) (lf 141303956054201)) (node (node (lf 125906229469349) (lf 119856968712216) (lf 125906229469349) (lf 125906229469349)) (lf 5570617411) (lf 55531981545509) (lf 3277077))) (node (node (node (lf 1433759) (lf 3391829) (lf 1433759) (lf 1433759)) (node (lf 1941677) (lf 136355146301546) (lf 1941677) (lf 1941677)) (lf 6375989323) (lf 130857723322538)) (node (node (lf 118209782145171) (lf 3416479) (lf 118209782145171) (lf 118209782145171)) (lf 11437260579116744491030) (lf 122060220711062) (lf 8855513644349823500462)) (node (node (lf 10805829783) (lf 14630469639) (lf 10805829783) (lf 10805829783)) (lf 1564735) (lf 1826911) (lf 140203773386943)) (node (node (lf 88859811120685952419553286) (lf 131952670539816) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 116561454579844) (lf 61029808365607) (lf 3211553)))) (node (node (node (node (lf 73733) (lf 3178801) (lf 73733) (lf 73733)) (node (lf 89462576903014139050622984) (lf 128655075131446) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 8486466157489704943750) (lf 57731273498665)) (node (node (lf 5570224147) (lf 3514795) (lf 5570224147) (lf 5570224147)) (lf 16040583343) (lf 663629) (lf 132507057873069)) (node (node (lf 7969822190145161576596) (lf 10201636888) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 35737953542169) (lf 8120901657) (lf 9445818464107209818288)) (node (node (lf 864779649745649808) (lf 12214255633) (lf 864779649745649808) (lf 864779649745649808)) (lf 12819292335) (lf 140202699579599) (lf 3326211))) (node (node (node (lf 1630343) (lf 3244351) (lf 1630343) (lf 1630343)) (node (lf 1400875) (lf 126458065109076) (lf 1400875) (lf 1400875)) (lf 1663051) (lf 8121032745)) (node (node (lf 83418980732527781374738436) (lf 3342701) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 132503030833321) (lf 46734814781461) (lf 61030076833871)) (node (node (lf 120407194820755) (lf 15301910628) (lf 120407194820755) (lf 120407194820755)) (lf 101717107875993) (lf 122610379350219) (lf 206716307046456)) (node (node (lf 55528088969251) (lf 16107044881) (lf 55528088969251) (lf 55528088969251)) (lf 1441187618644951072) (lf 6913040483) (lf 3326221))) (node (node (node (lf 94568470151300) (lf 3457353) (lf 94568470151300) (lf 94568470151300)) (node (lf 3288703013) (lf 136354072559706) (lf 3288703013) (lf 3288703013)) (lf 7315497035) (lf 59930565173323)) (node (node (lf 47830836371475) (lf 3252619) (lf 47830836371475) (lf 47830836371475)) (lf 1387139475112755220) (lf 12617996333166656897094) (lf 132507192058031)) (node (node (lf 1286293) (lf 11274616839) (lf 1286293) (lf 1286293)) (lf 1564827) (lf 6241869901) (lf 3113052)) (node (node (lf 1368103) (lf 131951596797976) (lf 1368103) (lf 1368103)) (lf 13624713411) (lf 13134568226422340206628) (lf 3277079))) (node (node (node (lf 1187857) (lf 3359063) (lf 1187857) (lf 1187857)) (node (lf 4228259887) (lf 139654620758136) (lf 4228259887) (lf 4228259887)) (lf 7449862223) (lf 1941613)) (node (node (lf 7896026205551422750854) (lf 3539325) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 104465954168998) (lf 66526426882133) (lf 62129856946225)) (node (node (lf 12819095707) (lf 15435874311) (lf 12819095707) (lf 12819095707)) (lf 69823350956079) (lf 6376087583) (lf 1153061708313116862)) (node (node (lf 100617059377319) (lf 105565196386356) (lf 100617059377319) (lf 100617059377319)) (lf 1630279) (lf 13208337187768711561254) (lf 3178789))))))
set_option maxRecDepth 524288 in
private def p2398580 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30263428c08989b238c625c7a311ea1d82621cc4313412a8e5518878988f311c4754c498c2e02344da8c1d0c5a2702623cb45098531163d288e50e8130263b08c0911e9310e1cc83cc988302e416c4c3f87e630f62ee8c3b9546229261cc6830eb623d43d188e3186f18e439e4c3587e630ce2ee8b41098130c603486cd0f92224c462486391de218a1fdc3df07f530be19c8c2d840608ea615c6df040e183a614c33905fd309e3bc877d073a2baa5ffc41717fd309620a8c250c1a13dc36f86dd01f201f2612c019082a183430886df0419306660c863d0c5e27c2611c6df0e41308652586191499307e36d89b8983b015c04786a50e45306660c8a6698370c8c0218112983318dc4fb4c178c3a18dc4f948b988220f8a299c76111e61eb445c88d50cca14cc3954c1587361b8c3bf4c138a4613d2608c57717d1303e1908740981b2b9c39e4c0b91c62a52604c7a3180f238c39e4c0583f60c0a601c90718032e4c39e485f91a2217a5ffc6dd0c192ff61ff861497f72cf44714bf98aa21d7a5fbc37d0ed52fd645287a511f22ab25f9c75b17e32cc44794bef8daa2ba25f6c8f90eb52fae2c18be986fa1db2589cb1309bd220e473888297bb2b4426f4bdb920621fa5d1cb0711412dee4a08b2312792d9e0348387169b1f1c4618840963b077c3004b1b8b8e18843e5c4090bf11e9e28d87a7129a1f2c193802300421d0458e88e2914f008c01082c916991f2e58d87a7129a0cb428d87ca90fb11cc5d147e9804a007c31c8bdc8f97008400f874111d61ea43f48bda8f4301a43d087ca8f4f146c069887d0e5a1cc45bd893d124a21ec18783230f4e24a449088a716ce250430e8b2297572eac264487790ee23dc44b487d8a3621f25b0c02500422d8243ec02300421cc443e8b7a97cf0b24492487d924a21f43d4882f05bd2f961ee841a97c723e43af4be18aee13da5efc2c905b52f76251843c97b7065c0894bd982860d9240ac7ab10292f5e34e871c97ab1b1c3b4481191ce20425e9cbc90ebd2f462c3876e96372c6c4924b23804a008c5914bcf87322d625e6c8eb0e812f2e19e8bbe97932a844154bc7954221e25e2c409178716fc2ff4bc1894616ea5dfc38d06012ef6101860e9777160c3b64bb99146203a5dbc59f176b1bbc3bc4bb384062d1a5d8c769175f2cc444a4bad853601f25d5c8790b7a2ea63d28898974f21f43af87a911f92e962c385bb174711d43b44ba186d60da402f482991ee20a25cfc85b114723dc451480d956a20325cec8eb1737227c3f44b3595361acc59a4b1196221daa5ccc6b30ed52e5e35e8602972b20cc481884697271e9447247ed91de1fb25c8c3b9171f2394473884a971b24043d6884707712e2e3b6847f0ed52e262cb8548970f212c1dc47ef91e21fba5c2c4df08fa1da25c1c6b90ed12dfe012802116fd2e0647488b30bf52dfe25384c490271e9c4094b7d8b2a11442a74b7b804a00843978b6112612de619c830496ef1b6c3bd4b758e822dce3af8b7191c62dbe47b88f496db238c5b5c55716d31e8c47a875e96cf0d045b2c20306052c3e0128021161d2d8e2bb876c96c315942644b5f8f4622ba5aec57d0ed92d6e2bb84f296b30cc41804b17962e089258fcb1f10252d5e2cc84f696ab24043d688e10e812d4e1a0830290631eac4184b5186a22d3e161823a969b0b6c41487a31697238c3a04b4991c623dc41482da968f0ccc1814b458f5221f25a1c4c51683229c468887a967f21f444f882e967b23dc43b4b3b95b220b259cc34503ae08d259bc6b30e8a2cd63b58b3391c22cc64818900965f2c1c4704b2d95ce1d0a595c8e511ce2332594c59709ed2c9e2ab875e964b101c2fc4b238b7e1782590c85f163f2344474480991be202258ec7a310520b7a58bcb1710251e5e03487c30f2e1fbc0964b1b86ce24b2430c7a910c12c6642f8b178f4e23a43a24b15881a137c23f85f89627220c588c8e7120d215e3e288df10ad2c3e25484c495cb2b944144b0d895224c2585c33706052c264138b07920622b2582c16300bd2c0e1f985e0960316fc2ef4aff84f6090257ec6a100bd2bae2498aea95f71bc4249807c95f3094c33e4af78b821a043334af583fa192c3084af38b821a143324af18b821a143ae866515df23cc576c90311712bae14f807c95d31e0c3bc4ae791462b9647b88e295c7038c0708ae0916723444594ae183de07c4553caa7000d2b7e1ae878095bb0e9c2d0878095b7050c2a4449787fe125a56cc7a7114d2b5e06e82f095ab07ac1774ad195a221fa569c4f909e22a02568c7ad10e92aee00381c915752b3e33b827700bd2b3614d81b895971f0c564c053158f1e5c3db4ac58d5617ea561c791000d2b06229867a957f02ec55ec0071577014c3c888ef0f692ae61778ab791c22ad6481883295671eb420488ad0bf12ac62288aaf8b361512556c68d0eb92aae22683e295530d8c2a44aa780d21e5447887c2954b1f0c0344aa38eb62a863d288f8953f0f7c33a4a9d81e213d254dc6210e7d2a661018610952f18b439f4a95862e1d02549c6210e792a46504862114192a3e1908a12951b0cac4f34a8b947e18845214a89950e284c19089fc950f0c4418b89fe950b2a145348a710c3229ea542ca8514c618845334a858c3618b45374a819502143c541c50514712a0652284fb14a5) (q (ReplayFast.packedGroup 6 0x33b63548cec9b4b33e43b44da3823a26526d0c08f011a19fc342871d0da626f26cfc1fd0c1d36765b8873e99d71eb467589a09b370f0417f4d998a3e1d126cbc8d1119d337e66f85fa9b2b128c21b4d938e7a2fee5fd84c09b230f942604d8f91c61d0a6c6c6811b112c4e359840916261da26c5c0dd062a332c1be8ce505e136262e085de85db0bb43004d8785e22b8c17747c58f8a01a26bec6171af9361620484e49b072dcc39e4d81829204b26bfcd3b0e8135f63908627183d35ee1d1877c9af30e4c3be4d778c9a26626bac6170e792396472874498bb0cbc62e8998913b227c44e4d7396e635c631c873e9adf1a343b14d6d8d061d6a6b5c017028632aa3d1c75b11ea1e8c4658c9895df2bbc3334d698d1a17726b3c1c7133135965e982d69aa7137c697cd2f10fd15ce2b98ab39a662712469c785011a022c1cc833d079915ce2b989c10aee154468245739aa615cc4d6855115661e0c3c389c5134a141446989a11ac70c5c5ba4d5d80ae01541ba48d38aee354c5598783138a1e1c4d2855117522654469808b0112357426584d10249357602b8055066a0dd2559cd530ae626b446985511a96023c0468d5d0d521b6c6aa89b915661c8c33f875b11ea1e8c4718d618a12189c39e4d5d811e02343908b731ab92ace30b8d5d156623826afcbdb1129357630b8d5b8a121cf26acc9bd0daa1c7a6abc1b704a9355636d86d51372171c4de4d538ae601bc03585a69aa32a5c3468c4c9a9f1d7c0e38d4d91fe20c416b457391a615cc6a5c72f138924064808d49920623226a3c6fb0ce935166988be88ae7234c2b989a10f5a350e2a88d3996e633ce28c87408f5b022c044830906220c6c4ce89950a46032409245738ae6272446985770aa234cc4e28d39061234444d28d4319e61d7c172895500fe23cc47a87ad0f46240444b87690eda16d42db828b10fa05a45b34d43811a022c1e683771a621db269ccd3b1a7227042b98d33138a27242bb8551011e02343a0873f0c2e33cc39187210cfe1aa46a0c75b1a7f2fc43b44cf389f234cc4e285730f1633cc69ec51d132934ee2a88b729a7334cc4e288d30aa2132c3998737136a2674316868d19d634de626873e9a6b2dcc39f4d338e5e234a698c9011a5f1eb466b4d2d8a36065c695c5b71a531d7c693cb6f112d3496045808901e2348e1a181229a43192c4cc4d1f8d5634762e385f89a0b146431c8d051a31346e16482d89a33128c28c85b4997b0ffc65e4d1785920b5a3d4c7a9113934563838d138d521dea688c08b01120c2418b832d134226540788523024515ce02a85970ae5304e0788c12975314745d44d0f838e2c02686c1c70bc1342e287873c9a13191c3904d078cfe177242bc85700d13416472873c9a07143c5494cd38a22334a680c0b905b533fe0f585fa99fb143467dc4a30b692d7e0f5872b0bf62d7c46b483791ce20da67cc90719ef239c4584cf584a619ea679c08b011233c6078833b024533be28b80b9188e1d0a675c08b01120c241938cea99db1ab433a89bc99d72654674c0f10245339e28b832d0e81234e02a85748f53325c3d488d299cb221c44f883899c70e4c3bd4ce1910223dc46b4cdf83d6266266ec4a708120fcc26f8ad10981336e045808906120cb466cc12313292ea619681970e8216dc472cba911c9335e479875e97bb2f746584cd5838e0b7a669c1970b6d334631f8998999f2f6c4704ccd8c7e1d0a665c0dd09c5332643a80dd0f5a21fc2714cb999720b62663c2ad0e0d33161f984c099871aa438e4cc1894e130265fc5790b6932f635485f8997702340448341185932e65ed8826996f1ab43b44cb586ee1db2659c6a90ef130363198c0d160532c625384c2995f30342ef4c5d811a0224184831b18b932b610486149957115c2a7484f811a022430b8635047a26623d5c7ab109d32a622b854c994f1af42fc4ca58b061da2651c4a70aca2a8c2614ca1855a325a64fcaa118a532761b3899c95432a844524c9b832e0ca41df4c9989461c1264bc4a30e1d32560468089068208f2649c61b0e79324620485fe991f023404482030465323635e85fa991718d439e4c89842e0eda643c3f10bb932162588792990712ac2568abc8fc720cc48187e28163255448b807f016202dc55e4c8186ce269263fc2ef162220da63ec191016a043263dc377060d31e600388070f2b23c43ca4c77832a2b2e565806898eb032416c899c98e70ffc2724c7184be0efa637c2c905e1117e336866708be111a621c08d01160c841888c43134931b605a82d898d722b43d68c6991c21cf2633c3a30ef5319606984f68f6b1ed40294c63869e2662630c1c716050b8e4de82e313521ccc4da868518a21ccc4da872f138a13e462fc6330e790b8e2b282e309f22dcc39a899d0e5a271404680890e7a185c31f8627133226e43a083090622317611d820313411e961018c2885c715944de808f011a015c4da86a50b821a1417189c50e9a1d2439189c10eb623e43d288a50c5e315a62dc4a7189302e426142e3937a26d434280570d4a159425d808f011a022439d87390eb623d43d188e318b6185c62486350c3618b44cc89b913821c7436d878b068a0b8c11e4c5b89f21cf262cc63318af0fcc2ee4c55864e1d02629c6850eb931464718ac38f4623d43ae47938f262b0a627c40909bd) (ReplayFast.packedGroup 6 0x6a03ac075003500ee01d801a80a721140294007908a001a034c89300d11e76449879c90d7224c43547e191261f823ddc8c30f751e7e461879e8f37230c3cd4869918621a23e3c8df0f8d1e6646f87989003237c40047dd91be1f723eac8df0fa91ece46f87b290cb23c4432481991e220623e9c8f10fa520f6477883c902f23bc40b480591de20123ecc8ef0fb11f3e47387ce90df23dc46b43db91ee0f6a0a9c8f702a5214e47b888c8f9b240c3e641b1920606c23dfc9030f7d2146481888a8147214405147eb90a21faa3fec89f11211fd644f88868e57237439547cf91b21caa3e6c8d50e551f2646d872a897321cc25c47c790e212e2240c86f09010f6e42983da83631ff40d841538fea054a051c7cf01451efe3e680a280d31f2403447bb8f8e01a2029c7bf00a51ee63dc80528f3f1eec02940078f3e001a3cec79d000d1e6e3cd80068f331e640034833863620ca6fec5091bf934f63468d3c974716fc5d14c358c3a30d2612c01318492b8e0198ae295c300d45704df5807e37d26dbc6231b6d33be1938cee9b73004c6dc4c27807e309a3c8c0230f2137ae2df8dea98fb0c7c63e4c1d811a307258dc6ab16352e5e2e38b969be718647014de9807e37ca692c33b1bd1343e30f8d0e982b1e1c60a4c438612310a453c311114d1fa628c87e8981f14146074afb807e2bea073c03301cd0ace04282b28563021415842b5810a0ad20ccc083033102fe01080be8183008406042af810a0aba0e5c0230395073601181cc81cb00cc07241f5806a07d20f9c03503e507de01a81f683f300d40fc440f806e103a022c01f008902f601080bc9977099c7134c738a4a34925ebc64117ad2f9601f8be495ff192c65d441f807e107a20cc03f0831107601f841c883700fc20d404980720122252c08f0949033601480cc819f00a406742c5811a0b12023c039008d096612c8afe833b022c0ce4aeb807e2baa07dc03b01f503f601d80fc842300f4108420d807a083207fc03b01fd0fde01683f681a300a406842c7811a0b1a0eec02b03b9067e045819e842700f4109420f807a083a1fcc02d07f10ff601683fc83b700ac0ed41d98056076243fc0291c510fee01683fa9067142c06e874111c2240c419887f05ea0bc40ef872918e6184a3c8c5bf0b92172c00381cd0f2223bc3ff4e5f8e4e0b3c0e585de9cbb065c18f83b89cb7058c2ba4e59882e1852480c9010ed5122638d84890e4538ce2288e3291a319f433a824b0d4d22f646888bc9caf31443a04e5585ae20ae473882a9ca7162c51d48bb91c61f0e47b88ba8f6f37e436180690f8623c43db875d0d161a240294e51848a0a82727c69f00bd1f063e080689a3b102468e4e4d84c60b5a725c28b05120bba724c3850b121db2723c5811699391647a88e28f7b014c44987bc9c87162c720c4af09bd38fe39285dc9c7b1a0c3ae4e3b8aae28ea467c8cf11a2226a71cc2c901ba0c3c1798ce509cd38de5b788809c6b2fc46b647958f2a001a719c5510a892f861ff8be10ed12b1e1578053158e2082718c27f04fa0bba717c0ad05b138b63408a409c570ffc2734e29814e05540674e27836a076a712c3ff0c19388e48087069c43155c3ad4e1f98a21cf270ec31105e5386e561890491eb23dc47a8aac9c3307bc2e585fa969b01a45a683889c2f1af43b44dab8afa36aa70ac1bb05ad384e2cb87809c2305040c44e0f973a0442705ce0b0bf1352638288ad9a9222b2706c4af1475382e39284e49c131c1c703c75d1c0b2dbc4654ba1935224cc5d04acf86ca055c567485591de2152701c5bf0d6617ea700c20305fd22c647388b10bf5331e3188cc69bff08241834dfd8c4e102439e8ccf09cd37ee47c8df98ad61d7a6fbc3850b261db2588cb11116137d620c848509261c726f9c3a115d537c657282d69b370f146cd4def89461aac31186830e0937b627d8cc09bd7186c39f8b2f0bfd37a61cb80ed060130d62df8c34986712a42868c3291af235c3954bad807a2eb26f3c6e31bcb0e943bd4de38a1a12a46624de1875616843be4b3b838e2cec6874ddf931a01f26eec18309ed376e2df85c114d937665dc82248f8323bc3e04b3b96760b5a6ebc3df08ad2e8e2fc8ba30bb933863958ce109bd375636d89c09ba71e043bc83930f1d374669989c5136a15cc2a885051b9e360a460c8ef1181373e31989c48fbf01a407287c711861f7a6e6c4c1168217826e5c3a3060d2b5e1648ad69b931a143ad4dc783be17fa6e2c2ad0e1d370e30c85dc97af023c04686d317ad36f63468dbc90f3239c43c4dbf894e13f46dec3f3154613026bfc7051896232a69ec62f0eb62a842ef48a591ce22923f3c8e70fcd34366de890899a30ab41de4ab385921d7c1858dbe8ae715cc559485d8b7e187c68647ad91ce21722b9c9ad011a022402a87ad0ae634f469d873d0c2e15d46888627134a26e46178cd09a7b1eb46bf85738ae613e427980f11a79350e047808d0cfe1c7c39186d30c82370c4de47ad93421eb46a14dc38d0a26d23d6c0550f5a15d26e0c6271a6936fe47c883705e120ee428883a9b7b22cc2fc4dbb932a03c44d04db9802e105407d84f69b6f16fc3468c569b6b0fcc2644d679ace0b6a6d9c1c705b536c62048daf89be17e46d6c8b3110936ae39e8da996661da266fc6170c9e337a6d3c50319f5))) (q (ReplayFast.packedGroup 6 0x3e2e13f82269f1320ac16c4f878d261c127c2cb6f10693e0e5e482d89a1b1b1c2038d0d17a93e0625884de9eff2dbc5ad4f7d9d8e26aa73cc0871cf13dee74c8f6b0b753de625384de9a4703c42928d229edb3db42a24f778faa02fa7baca770b8229a27b9c4910b493dc628184a31b4e053c2dd4f6f83be2ff27b6c1810a993dae0cc87bb0ff53da62dd84630b6d3d6e31f80431eb53d9e105861482ab183452640a782aa029c0664ed1808610ec768843c9d3700dc0188e9a9ecb02fc16d4f6388d62b227b0c3ff08753d7e0de82da9ebb126c202843a9eb721f423e843a9eb3129438c4f57832e0ee27aac99d001e004c008889e9ea73c141f98697037e320c2604f51820616da71dc5651c753d3e19d8eb89e9b28fc3598a429e9705c40b481109e9316fc30f85e09e8f00444454f458022235a7a1c51d18a93d0645389289e7f23f479ec89d0b6d3af62b48ebc9e77139c26f809f01c93ce6550875c9e6f024c25984e28f4f2b243d38aa49e6b1af453847a78b0e3bfc43e85691d1e16ea00fc021003e1e9c0874f338e5e25ba798c0f102413cbe5228f2d8e6629a2795c1bd1579026e259809b09c53ca60b485b69e4f14947624f25895a02cc2614b858b222e12791c6990d2e2af277fc5871dfd3c5e3e08f1715493c862e08a0a9e3f282c3568a0c9e3b065c4e64f1b83d627f278cc3f308713c5e3da83eb0f293c562e285c30f29306e2c18ef0905f12ac2568794905b20bc5cd8b45105a217c56c80b90a22010c1f98f05183616cc21e4f138f822a943e287990f6a3b741f54b5b906a2414178876d01a62d6a788c3530a4a1d6469280f109e613d418083030b2a18241ca8011041d3c3e2538a549e1b3c2c10484f70b2a3bb2785c209082e3bb2784c7c50fba039405983f309893c1e040808504513c161f9863709821c945814f0385020a241104f018f822a943da8edd07ea1322623c4ad0166311a1f5c4ab07d61302748c2f11c963a440734eff90fa16d277ec50f0e8131ce4d0899518e626b277dc3f30bc93be63598a2e9def299c3568a649deb1c1c38282a51cf13bce25585cd0f9d092612486769de3129c2714eef894e1f3a776c013001e00f2775c043044d3ba640c8aa49dcf127c772c04308793b8e0e385e49dc302fc3ea87c483b309cc0ec4c47988e1d0276fc6d30c193b762b38563159112fe39284bf0bc13b6e25584ad0f253b662b18ebc9daf33f44ef4ed58946146c2da4c498a223122769c4b70f313b461e8840e9d9f128c35687049d9b26dc4bf8aca9d97124469285a49d93010c0cb81108847108c21085b49d8f148c762c0f109e53b0e0f481e5154d3b066d4873e9d7f155475ec49f0b693aee19287409d7303c418041f98452089c0d181f89d6f0ab464d4eb583d63232759c8630f693ac6010802305b53a5627d84a7120e242c43c88831d293abe43b84c09d5b357c6d34eab8f562432754c5c70d7a21bc48287689d4f190c3064ea5890a1292751c0bf1d431e6c3eb4e9f8c2e177a74ec7d50f713a6e251843a9d33021c04185ba9d2f292c2bc8a56936326c4009800f0022221a74ac89d09be16d4749c42109813a463ee87c49d1f06643cf87fa90cf11243cc88669d1b28142bc8a029d1728ec2bc8a389d132a943e980bc9d0f12bc2714e859d0a0cac19089e49d0b27a419289fe9d073a0c18c832513f93a0e4f2831113cd3a06740857d0b062922740ca550af2298273fc55714bd39f62cf85a1002539ee1298ace9cf3128424e8aca9cef235c46d888d11b2230c54a8e7596e2314a739ca1f0d0a286a738c55714c139be14c829d037139b610386149cd7094c72786769cd3393c33a4e67807e00ec27a4e65832e16e2646c5c71919398e2ab8a5a9cc303ec27a4e279c4e397e53c868514d538a635586649c4f29e465d8a6a9c07376c66ec6850bb932ee2e085dc930b261453a868514cd328e03b85a6972b01d403885a696771c4c38a8674966f061407e49758a32146c4f0496992ea25a24c8c18501fd2636318863b14d101260448048931326244f38315139526261948313139d2616341868d14c9260622a867c92fb03dc180497984ca19da4bac5050a3a27524b8c50511bd25b62ab888692d3294c28389e092cb280c2828a0e84cf00fc01e8614836b06d413349618c761cfa4aec9cd068627f24acca1b068627624abc1c705ad24ee22983e284d719d4135867c84cf099c0ec491b972a0eda48ac1c5160124461648e5e9207187c59d48f789f6328a478c621166d23be27e8cdc8037252c00d48df926e237a46ec93311b9236e49788da91b324ac46c48d7929e235a46ac95311a9230e4a388c2913f249c44f4893923e224a448c9431121223649f888c9117248c44548879276221a03ec91b00f921ce48d887290e324644384039804e00e2017c913005d211600e884491cf00ac65d4049804e0122023c027008d01160408031008901f648a807c8027004c03e4011802201f2007c00f00f9006e4c4801a91bf25d400d48dd92e2006a46dc96d003523664b4801a91af263400d48d59322006a461c9850035227e4b2801a9127257400d48919302006a446c97d0035222e4b0801a910f25e400d487392b2006a438c957003501ce039801a80e301c400d403f807e006a01ec03d003500e601c801a805f00bc00d48459222) (q (ReplayFast.packedGroup 6 0x35b20cdc92b0e120d140cd454b8282152c5a6c67306c9066e26b800d001600241e388d70622066c41d88ed001a002c00489710e81066e26b800d001600241e388d706220e74723891f03361df42ce897100120034005896d16e9066e0cd84d706220e743b2800d001600243b889710e82238c470885317b62d3427180d30312049c0a0888712da14da5a6c19b06220b240b283af001a002c00485790b02221c5a680d31c212d3648c89131fe62d341784e47801a002c00483c711ae0c4416481650eca0ebc48c89130a1603747f982f10e8223845ed8e4719950f1e1ce800d001600243c2877d0aee16742d0818502f624dc1e388930e621cbc44f893312da2b423e4c6310f910f1e014802706a6046a1a2c92b0d521c240b283c7073a01dc03c800d001600243be87850f0e235c00d8e791122084c1a29077127d39e600686e5128e115c8468b818a3230e21e3c00d001600242ce85a120090d1630c87290e4a244c006800b003a00243c288d70d1a2e044918345113e0c4454b8d51202e238c47488e10ad62dbc6cb8ab520061c1c7188e78868b009c0158345078e08ca83bc059001a002c0048733126612a483b88870aea421e0a085488e1324ac02c800d00160024849807b0dc61bb437884570e1242543998933095241dc44385750a8942163e688e08e1324ac84986e307361bc4149829d001a1bb403d8457128e002400588910b8e421484786a9127e0034004800b1122006c49590870e12253a842c93f001a0024005801b0d52421483b88dd0e5e426446b5077801a002c00484a9094e41da84cc73b001a002c004801b112224fc30c802700562e044918651046d2e060f5831917022582842c027001a002c004802b0efa1e1446b908d1aa20c2418c9084a1270034005800900fa1b8424a848f0dde1bac8498890a12b00340058009212a224284bc7050e7a10a42fc5095928e171c006800b0012006c84787cf119a37ba849c947001a002c004801b211a35b4848c8fb2107365c6f75005910e12bc49b47098d0218642e380270056420c3e7886f200a248c46688af06a217e411982a308421c22847c2c921154236006800b001215442a2896ca1170d9c49350898a4603ea843c6810c32171c013802b0f9e1f3484188cd11c2248c3838a9b05460c2411950858466248a841c6ab0b8e2d7a5e8c6b917a14206476907f8f560eda83ec3b9029e0534658507b832a0ee283cc2ab076d41de46f8597110d41d62bc8da6a0e71bc403e50718706392c3b5506f84a219da836c2a3076d41ae1be82ee8ba72dbc2e9875aa0d319fc72b45d3967a21bc2e984c0a0cf0c845ba505d804e00ac82e506580b200a40139048a0c7144c46b50619e62237a82fc0d30316046a82ec2c30479415637186e100f93ec60e38919122600747d890551605416e2e185c50f2520b60e3882d05b5416602d8027005608e411e828f058d2cfe1f98b0305b61c9459f485d801a002c00486470c9e224442e888aa0af1acc7044f318052009c79850558b86171455e50538d1a414616c882b2041413e33f875ca09b102468f4cb9894e140405c8cb91995412e0e38631055a402c42583b6a09304940908177033d411e1f981c71b9941160cb90439f4616f2820c393207f1e143be503d8d1a006a81dc68d127d40e63e688f2a06f224c568c4fb094e332c5688c48a06b062c6955033891a1532818c029004e066c076811aa05f05ec0cf4d8983923622816c1eb0b920bcc0708798a0570174352502989ca409e6d685fea04b102c2068aa6a03b0d94139901ca04704ec2a6502191f21d7280fc69d0e3140760ab8374a03709a41b250198592240a80bc70516561cfa80ac28303560902809c2ad0c761c32808c31d038e402a807ccc7201b228c46547c98b821f246c6500b914a20ac804c5df200f1c9c16b50058f921772582cb050a912aee0e08abaa0071a643ae50018b8a0b2c4374ffd8d1a16fc30c86b31ffa17e456188ae9fff00dc7ff4ffd9ffa1a347034fff95923fda7fec6b30c3216fc346870508423ce42ee4ffb8b3e1bbc3c04ff982fa03ea7fbc47b1feb05d45524ff385e20a1c1794ff1896210042724fef84060d0411c4fed815e0b3416c4feb863e20ac45282df05ae02d405787270596177c2f086970d320fa455e4fe994f229cc562c5c715893f9e31a873e9fcb0044009803a9fc71b4c3074fe18c7e1cfa7efc087010210f2159c2b303f13f762c58a4a9fb712a429b4fd98a2e02e462a8ae595ca0b627ebc4ff1de13f5631689f09fa706a40e64fd18172043a444c7eb11113f3e2e487ce9f9b1cbc7e5c72d14792c7e58f82269f932d143954fc78b821f3a620c31f18813f163188d8c9f873c543e64d8d838e363259fcb3f09893f063b48cb70d6629b23e4cad90f913efe018803512f6071c1124fbd810e02143864fbb8d761daa7dccf07038e26ca7dbc037006613927dac6ad0ed53ece2e3886e9f630fd43478ee29f5f142479d4fad864a0c7451a4fab8a0610247d4c5f90e4a137a768c51b1da13e9e44c8dfb1d7a1ed27d2c6950eb93d4643c8883113a32c47a88ef09f47349c3ad4fa18d161d7258ec3ff16393e7e2e581e50bf53e761ef83f89f37349c2dc4f998f661ee27cbc197017d3e5625084690e093e4e2e687989f2310047c04f8f8126039a7c6c5bf14e5) (ReplayFast.packedGroup 6 0xbe61bb800d0016002439688d7005a006c39a889f188e339c497832105f2222c156908112c10be602d8fd9000a009c015905905f208da7ecc291058d311e1bb800d001600240028c47071a236a623c617001a002c004872d11ae00b400d873312661cd444f83210e7e238c4768b3d10521eac1db83b9055a0aac0c589230c8a224486f88df220e224c7ec8fed03220b2c39487331266002c004800d0e6a227c05c872d11ae144c48c8913003a33bc62384c4a20f0014014802701e2441a86fc00d0016002439688d70e6624cc289802d00361cd444f8321076e0ab449183b903160aac0028029004e129c83e840920ee034c86f891f220f0cfc08d50df8e6624cc253800d0016002439688d70a261cd444f83211232244c00e80b91fb2316c06b84c50596311e2b690de805b00b449b800d0016002439688d70e6624cc27f8c472207436c3a05101874643be3c087130ef9339e1c68004805b00b4623c00d0016002439688d70e6a227c190832511b643bc491402d801a002c004802d11b643bc445872d11ae44043a088e310522dbc59e873312661cd444f80051bf215946238ce7123e42a619d90f099cf1ccc4998009001600342b28735113e02e462484c90e5212ac1f790a905b500b60068009001600b444887331266436c67351018e6624cc006800b00121cb48314ce7801a002c004872d11ae1ccc49980050e7e1d04673862909f2247c491833f1e6100b63998933001a002c004872d11ae1cd444f802d005619042f7867f220624bc1909100a20b13fc3a05103801600240068735113e1cb446b90ef11160c94320800900160034015802d0bde19fc39989330e5a235c880c5131cad43fe14d820ea1fb0ab470450fb8f0a416287cc75d21ef2dbc424484190820e2a87acc510e7d43ce1d18004a1db1e1c87650f181e22efa877c0050672193482e50ed87321dea875c39912a543a6006800b001225c2873c80703e5439614390e4a19706b486550e584fa0eda871c2d1095a21ba870c0931579437e1f38abca1bb0fcc62c8725098936d686d8a948e132dbc860454b8dd61bb42a5807c800b0024005800d1b6a249c00287310e6e235c499870921b715945b950d98aca24ca86bc73711b924ae2808cca800b36d44938005125e24ac18b8731129d435620489368e1336d449387370e11434e2ad875ea1a312a42ad84c2a19f0ab4866c4a30e19432e0d182d6a1930b5c12f83b6a18f1df43c086db0f1d431636a878ea187016401480270a46047481784f2a18315943af50bf8c92183a85ec25106c93e667cc8044a1771ee485cc801039942de23d85f8a0e71bbc83950b596d22122859c2950ced42c6128867ca15f09441d28364a15b0df4164830b120e243441588370f560b5c64482eea1570b24185837b01c60bc2854c91912260074795c1c31e552e465c88740a14f164420284dea14b170c3cc50a3805a00a426a50a196e22a5284fc05b00b20dd284ec0b90aca2f4e5e982d89b6b001402d805905a60dd2664c5151b6920b6254850118b6162c664419b817220b2002c00b00120034002894f0336426e39788dca12b071c69e419b8a1a066a3f1c10f0fc60bca0cdc19b127e0014396894e8337002c004800d000a253c1b3889f12560b240cd88ab15b220c447d909511160c344ab5095801a002c00483512132006c3468f238aca1d6a0cdc00b00120034002894f06ce227c495819b123e0d4c1f98f231246426400d868d0c5e177439290538aca36f2791c3f305922464489801d061a071c31b8b03167e3b8c2e285c3017602cc791419b9256002c004800d000a253c1b3889f0592066c4a9830f017242544a1905311162cfe0e38637167d414e05c830f05920034005800906a2192c82e9053003542567fe894b212a248c1a890998c9e417284ac5bf038e187c5814005800a422a849c141211f2fe42a450058d861f026f8c311059237c439f47ed870a0bc40b9876c825f1a5c77180a388ce1d6a002c92b06221cec0cd8953075e2464489802d00520034005801d001240142a885650ad215ac2ab851911ba1d0439988e311d2238447588ed09aa24fc5b7885f16622ad444e8633200639243da87ed025e001448f87a70a460e0c5dd8936800b24642b5801d0ad22dbc0058009001a159446e8733127e400c02987b90f6a2b244148551005a00a426a8557020214ac26b80a3211e000c00284b8a11f0b2448c8913003a346c04c879907aa0f5c21b84390936041484740a38592244c00e886f2002170c3c980d5015e028a847cff3154942361c280d905e141de3a09037999e1392802c92b062200340058009079223748028733127d40161888e118c6634d21e4c51316e90f062b6875a83370e4c004800b001a0f042bb819b12561dec3c2878711ae006c7088597126e26444b8800d001600241e488dd0e6e1ccc44f893f06221a3472b4efd87a6111a1e4c029004e003400580090aca0f241e28367023640dc44f4e118012002c006896d001a002c0048367113e0c443af8d5111f224fc5c987330e133bf449943c183360f021e3c5851e510f063c083c10ef1066e845892b001a002c0048709078e235c1ce80790622066c46f85a10efa1e1c00d86390e7e238c5b78e11169a39e64b6875e969b05045a6854e9c8f106c27b4e11801a0d164a38457211a)))) (q (q (ReplayFast.packedGroup 6 0x24fc014802b0e5e24cc1f9800900160034398889f004e222c0e38637033a1594213822f1b99109e016893f0c6e002c004800d0e62227c39484a70336237c7f7891e845f00b449f83f30c6e067439287270ba61304407885b10f62b64832402b8012002c0068029005a24fc398889f004e222c0e3801b0e5e24cc2b28dbd0e4a34f2013c02d127e0014013800d00160024015854b213208f4448801b05461874117872f12661a347fe8db712a6228c1cc88cb1a290f2e014819d005a24fc0028027001a002c004802b0c661d1447488b30796248c11c81ff040641740ef8891003637cc6f585bf1916254c20485fb0602237c35480f900fa167c3c043cb8052422c81d819d005a24fc319874511d2217c40988e31052228c01481c720ca4024016893f038e19fc21383caa1e71af43b5442780120034005802d127e0fcc46e8633000a43cc4488ce705fe077c6f58427044943ce002800d0da63b7c30781df0442089415180431bea247c798c5231e614196016893f038e003400580091dc617847a4867f0b82250c46186d31dbe183c1ff81df086e088424c82a30e39417e1f485c30bc14156489801d059a0b2c3c9503b801a002c004801b033a00b449f86330e8a238c5b7875d005a40ea4a5c58b09c5251e0cb810c87971a144a34029801a002c004802911ae00b449f83cb126606743198114925f0dfc7ff4115a1b61d12014c005005a24fc1e589330052009c82f8953125e247c7f79065022a24dc08d83f301da15946f6887911f235bc4a5878320aa319a497d05f12a6002c004800d0e62227c00283cb126624bc0ce80b9032e43cc18080d3021a1f9459e90d58aca435287dc18f1595417e0058009001a1cc444f83cb126606742b2875f11f223f443c8883113a417c46f8fef1126435684e87291891417e01480270b06316c60d85b720be247a82cc3811595371e2c5876c87971cdc84f4345895e15e42714115800a016408a819f02f20c020cec00d001600240ce88dd0e5e235c39b889f068a0c844974345801a002c004819d11ba1cbc46b83090e6e227c193891f064a248c016893f004e00ac82c88910c3616fc6498dc711d222cc1a2823303be17fc1e5852321a90f2e016893f001a002c004819d11ba1cbc46b90591122186c64988e911660c2439b889f064a248c2df802700560c9c48f8dc7068a08cc0ef85ff000a3cc486a43458052009c16183cb068a049282cc309001a002c004819d11ba1cbc46b8737113e0c94491800519ce38026e3c00d001600240ce88dd0e5e235c1848737113e0c9c48f8325124600b449f80270056186c2df8c9311d223ac459889d20b2148c1a28937058610246e38232a0b30024006800b033a237439788d706121cdc44f8327123e00140148027024a3cc4851818b126e15442db85770b06254c7ecc3990ef90d16006800b0012235c016893f0b7e186c2f880270056148c32889370812371c11c422f805a24fc3c28ffd12a5067686088f911062e4c1a2894f033a3f64184800d0016002482c89230a9608bc4484fd999ce3f627f7cfef000906760058009001a0c2486088f917260d144a78731113e001467b8883005a24fc4498323063e248c46d854b21320674448801b12a637cc874c1df20530e3417f4fef8a4a3cc27ecc00b001200341848731113e001402c8029004e24bc18e892321d2016c013802b046608e43278fd8845f00b449f861d0b7e001418082ff01a603c40ef8937094e1024814419d800a0c241cc82ff06021e140058009001a1cc444f805911260c8c4918fef045e0f340bb819ca1d7159466050e985fa046c0bc819ea07f3ff400d4fef8612001418080d3207e24dc7f7878321f540fe002830905fe07fc180800b00120034398889f01e203e4449807d063e167c81f88daa0b30c24002830101a6002c004800d0e62227c18e832311b6247c07889371836254c3c28fef9de235d62bb877c9917009c015823903be00b449f8005001a002c004801b20b237cc875454b800a009c015864b1fdd0d16184802d127e0014013802b1926250c1a28923040635d411c4345805a322c49f42f9894e1392016c005001a002c00487350e5a1ccc44f88d7126600b400d82f9068a152c1848325064e0c04491891f01a603c4101893721d2224425386210e7a23845ed8d848a97003400580090e5a235c39989330a1e152a883c54521bf125433a454b80160034004872d11ae1d044718b6f0a961d7a86cc3af06e94206375859b0f01152e39990d8868b0be4006800b00121cb446b87331266001418382ff01a60c241a289530a9624dc27f910520e723845ed8c1a8a970024005800d05f200141838733126603c444985650a95311e0b4816b0ed9152e006800b00121cb446b82f9000a0bfc18487331266145c5ba434585f2001417f8309060e003400580090e5a235c016801b0e6624cc39a889f068a224454d88e3167a2dbc62380f1112602e428b90d1110e165c5fc82f90f0200342a2848f0a96115a623c00d0016002439688d705f2001417f8309068a224418380d30e6624cc49b84a709fe102483b434585f2001417f8309060e034c006800b00121cb446b802d00361ccc4998c47126e129c27f910520ee238c47083ff16de2f6c30a8ef10dca1bbc2bb8344988f0be4002830701f241cc30a84ef0f01) (q (ReplayFast.packedGroup 6 0x12cc25886a90d661af4363876d0bfe27044de81710d3a3b0c6bb871c80fb14244da80a70aa201f2053c583136a141464988e117b623a445988e31052228c5c9806f00d6186c2df808b011201b405389952186437405680c91eaa43fc06981230612007486c50ff8a0a324c4708bdb0812139a86ec9550116022403f806d00d6245c037811d09aa034c39b83e509c63d542ee85e1096612c46fd86990d2e070455e50d988122f6c598895500fe245c26f84e70bfe3ea425984b105121b1c5dd8799078f05c43e240a7820226d464988e117b61d9426b806d00d601bc2d390c3078e102426f8737095e029c2a489b0a1af05c46fe50c39352423e2538c4e878f26d464988e11662238c451861b0b7e13541f285dd194a19fc34286a9211e26f203ec95500fe245c64988e311c223ac5c98b6f166222746fd875b194a01f45dd86990d2e1b241e38acaa1672ab44e050a385a6357284fc4091bd5426e24983e2a1331a04332508f953e0fe2845c30321fe0c021b7c36d06de017a832c28b0b06306c253817109be11f46184acd8cde09d45668acea0c70e9437687809f7709fc7dd4fa9960e2f6c7d44c5b8a02316a830c68118ad3b4e2cc813f0a911e5e0b1805e8a7b12d4769414b8a7a14d40b6814b0f2d41763f9812ca0ab229441590070bc140ee32490338402183a818c697190d40661ce877ca0130e6c3bd4ff593420044007801311b116b62d6875f0b5316ac2d48b908b5b23e447f8b930f561d042d683b89fe31dac5c58c4705022a927f7c51321b9009601280230bc922fe87182cf0f311a6e02988bf0d353f962ea90069f6340cc2a44f8189f602ec786887719613d962a984fb168a1fd43fe8cc10a6e14d473d812d10d3112443487f2912726540088013001e224a798c2c906160bba2b1c4a10ac6247a786c1950ace16da785c6ab14153bb61558aca9cf70f447c04b058dca1832002c005160939ae0028fe49cd300147854e67800a3bb2727c0051e1937ce0028e6a9a2b001473d4073800a01ca5cac0051729339e0028e6880e30014038403b800a00ea03ac00500e900f6002803c99170014733403f800a00fa133c00504cd2bf60028afc959f00145674b43800a393a02fc00500bd2cfe18690189577162c3b449718d5218524a9c68d1601253e31d862d1116075c446493f800a24fa4a5c4731fe90966034881d04b124fe35486b304ce2242493c59307021dba48fc5830b690fb61fa83ed157506fe2df885d037e247c493491589ca11ec27141bf960224540df49279d862a9411082611591247e0f48f030bf521760e281bf837e2af21e5c339071a380202cc005007a00ec1648dcb11b100760e082cb05b5003605c8932801703e418040098c9e1d62002c01d001a002c004805920c6016400e83cb09f20014006800b0012145427e9061123d0f2e02c801d000a00340058009068614544494059803a0034005800900b2237219bc8f9045f2e4c0cec6330e7d0166002800d0016002439788d712e2147448f83cb01e20cec86140278dd241ba00ec005004e007448f83350676427a016c6e50ef50076016893f033a00340058009004e001400e8927066e235c199888b0c6a21743a2401d803a016447c822e80b3009c0ce802d127e0014006800b00122e4c02c88db067a0ce446b888b0c6a1d1200ec0590039250e0be80fc926f18c4808405b8c5a1d1202cc05b00b20b4c86c49198c922ef200ec009001a002c016893f000a009c0ce8919003a236c19e833911ae222c31a81c70e8a238c451882905be0b5c05a87270bbe178423487b520be4152499c63707e62d0c01549238812244e257857909bd22ae2cc84f29153034c18342a985520714110485d91c62dbc3af800d001600242b290d690630b841ba45d38ac21d7a213c0f9060d08be0169003127d01f62c88bd4805301f41074027805224cc0138617001a002c004822f11ae067408a407d853a42ca014c19d004e185c006800b001208bc46b874511c62dbc014800500fa0e342e9800506020bfc07c84ed001a002c004875f0aa225b421385488ba72fe485143cb9e62001203ec029000a01f40698ce7060101f601483cb000a40c4006800b001208bc46b89370e6e227c0ce80270c2e1d14475889d11c22f6c471882916de2e4c2e9895307320bfc1a28887000a0e64006800b0012235c0168831000a15dc2cd8dfd00fa082c4a145d39fe2040425d819d005a24fc48c8913003a400c2c18df909c63e9c75e879f0e5212cc3c987d703823d92213c00900160034016893f06c2314c3af875d1186154433f854508a201f414e8676879700340058009045e235c49b819d004e185c3a288e117b6238c5b7802d005200141e5842701a603f459b82fd02fa20c44a985d3211e221a418c77d0f021e1c30386508ba712bc4a5442780522efc002422f804e00a40ce800d00160024117909a8797001400482ff06060e5c07e422f805a24fc0058009001a1cc444f861707e608bc4458427079622a45a2854b8aca13021e5c02d127e0fcc30b800d0016002442e802b1dc6006c05d80b30d223ec2117c02d127e002c004800d0a964264448801b094636dc016893f07e6002c004800d0e62227c45488ab168a218441884370812237c7f788930172131439482d88057071c59f87271605009e1e5894f005a) (ReplayFast.packedGroup 6 0x35c7844a998c8a2a626ddcbbd1331336e18b8cdb065a36ea88dc31719b60cb46dd89ac876b0ed464b51198d0232ba88bc18d0b6d445613083b698d70c1c118830095cf1cf457385e0963714246358b1aa22723a439e51118d0a177a884c74121ff238c830cb6f21a53f0e34689c09ebf146439e4e1d8aca31326d9c6bd1b6334c43b44c3d8d1a30f26d1c8b3121232926bbc4a71b61359e34681069ab31a346874cdfa1ee0ee266cc5651ad93346317906098c7050c2a6485d9bde1594465840196de35b21a3ccd513310ba625183f30e0a40342ee41e19622337a083c565187d037e047808d0cfe1a146ac40db811a02240ef81eb13320d44327823a819b0b241c689a0814f03fc08e409d91c62dbc03ed0c113510076284807d137235dc06980a70c2e00743228999068e1d1447587f5013a160c7c8409d814e185c6bb80d300fa26e400e864513320d1c3a288e91026041c32089c101160224036806b00de0274056811d132a033442e8f55017243fa066c07d1372029c00e86411382185c6bb80d30c8a26641a3874511c202742c180cd0112022c056811d132a010c06d809311d2204c4aa807f0f8a0784174409d814e185c6bb80d300fa26e400e864513320d1c3a288e10b06029c30b8d7701a601f44dc801d0c8a26641a3874511d2204c4718829020e19044e0895500da01ac48b806f01be21747aa84010f32027416c485d901226840698955122e13744ca80d700861e640f081f9055a26941c68b5881bf01f44dc80a7003a19044e080cd1662185c6bb80d30c8a26641a3874511d2204c4718829020e26844aa807f01be0ba4200899d09ba265406d80430f8a078615281e1044d13760458089066a048a200c2cb1ebd037e06989550116022403f80d701be26543e281230d760cec3b7837f13490ba66bb80d300fa26e4053801d0c8a26641a38955122e1e543ed82e8868f022c0448cd885d301f44dc80a7003a19044e080cd1662041c32289990c2e35dc4aa807f0e8a23a447688130f560ba406d80430f8a1aec152876f050e089a174c9a101a6022c044899501ca048c0b88167067633444d2410780fa26e4053801d0c82270432289990c2e35dc06989550116022403f891701ba038c0708319132a1d14091811d11c62384056882916622ad45ed81070b063e4406682e9154d041e18c810685d30e0c35d876e820f01b4035806f059e078c83589a5068e3d7c7aa40cd96622e0a00ec0a70c2e35dc069808b011201b4035806f136a160c6ad88e311c220a4598876d08021ca400e82e901ba2fa44ca89a5024604741a3834f015a359c7aa401d9aee100426e84b109661ca4392807d1372029c30b89b51ab623845988dd10b06238c4518b3d11d2204c42f8bdb019a26a43b68769051605c4414806d00d601bc0838f55003a11d435c843713820f9432484d5133202b46d9401d92aa01fc48b8aa50f8a1e543ee81c11f5e178419383e5003a02b426a440180fa26e40538617136a356c4708b310b06238c6bb8bdb0eda1da414586a902e220a44aa807f00da01ac48b806f214e137c55287c507fe100423189a1020e18547aa8203200226643cc8325038e024c16682da88c7255448b80e105d63f0a083c07d1372029c30b89b51ab62384598858311c635dc59e88e91026217c5ed80cd020b1cdc4d440cd81a6022c04484a707e6429c26084c51b4602b40a8899d023a265408380dd01b604144d0843d08c6255403f89170eda1da41bb828b060e2d6455281df0406269456482a91331029e03e89b91aee034c053874111c22cc45ed88e910be204c4718829167a135c045808900da01ac02a806f1c3a26d46e886330b0621744d487690d5218341ff841909be005c1ee872909aa1cdc05680cd1eaa048c16d90a3038e318a839c54d06c219ea42ec0d312aa022c044807f122e129c1f984df098213141ff8401015a054479b811d132a037408289a1087a118c30881df0406266442e82249c3b01f44dc8d7701a6029c3a088e116622f6c2c187690d52160c39989a9094e389426f4da38116022425384c5015a02e46d140a7811602240534d7780fa26e426b808d011602240358e1d1aee26a4839873d220a18fc1848c5d1332265411d81250246080c8845073a0e6443e2c18da8a0e735dc4d48e1d00fa26e426b808b011201ac35490730e7a441431f830918ba26644ca8bbd221b04940919109814a03fa6bbce1d00fa26e42c1910909ce0ffc6bb8da90d521832885c733136935de03e89b909ae0234045808900d6356c3a0863f061231746bb89990476265400b820301fe048a884c08f011a220444187f516de241c4758d5b0c7227043b486a921bb413c38e4e1d9c3a437487fc7331351437630b84a70b06138c3fa88eb1ab5387630b807d1372160c6ad8da911c21aa455a8bdb09ce138c7eb83ff0e4a1ca44d490dd133201b4035806f0e6e18547aa81df040638744d050dd936a356c6e888e31052228c036806b00de437426a8737015a3d546d9c3251b6543764da83e50bc243660e390c38e6e267266cc309065e33626bbc08d01160224036806b00de0c2462e89950246049405280ff019221cc1048f5504760c944cc40a78612048c62e899480fb189c2c18d6111d22384459850900fa2f6c5988955011e023403f89170812313c2738fa90e4a))) (q (ReplayFast.packedGroup 6 0x22c626289ad0b06271441889b90c3622c40f082e500aa1b1c36488e117b62cc466d8d3387022eea66dc95500fe1f143ee84091e75325613083be981b11ac23285bc898b271441889b9098a265419680550d66270435483af0eca41a4047808d09bb1e2c38f44c5906226e44e281e101e2131466d8346898b078407889c5106226e430d88b111d6227447188a300aa1b2436385bf00fe245c29189a9181a316426282630ece448c7868ed915910d1e30d88b111c620a4045808900da01ac037811d02461374056833f068e3d52418c9c503c2015435488311162238c5b783af0eca1e2c3ae8aad1a862702262c3f31162238459888e3167a228c4aa807f122e32547f784c9098a159c392876d17162c0c2c482631e0132561f988b111c22cc447188a303c22554045808900fe01b4035891700de02b408d8335067e3d544cc81c701662b9c82f85c50eda2e2c3cc85890f8930b62c4890187021db2418c6170c6a36ea02ac1e100aa0b8e30b85d100ae0b8c31989c5106226e430f899906823254464cb8703b520c631989c515fe18dc4cc42e38c2e023404482e3138a18d430d899913720ccc61642e38c3a18dc4dc8aff1331015648089c5116223845988ca51202271445888e116621da40f088c912022714458837711d222cc4d68573075e01b4035806f0aee15f44d885490a8a050c17182ff00ae015441842e383be33b44dc820910e6114c20a82e309e133b62df85fa92030784172872f135201b4035806f0e6224047aa88f911e621e45988ca518e6306e18f90d4919323244e2876b120a2c465b789018e5e01f2464c76b120e2e4c458c73f0e7a13e4282911a8d231a344e086471b410f5e27d8c1a876b1a443da423786fa16fc30f81eb162217ea117c1c71be107864d0822f13320c4c1be83af0eca023c046806d00d601bc1eb83b50d1a1a144e089bd046e1c7438f86170f161d4c69986470eaa26e42df81eb03c21b1c36488b1120e21545f58be9136226b42bb8545081e13c2458c37d12aa022c044807f122e20dc67b906b05ea17fc16782d101a6100c0918799132a03643e241e18c8e07844dc43b587ae08bc4cc89a106fa0ebc1da89bd0b6627044588e1b0ed522c63b2808f011a1aa435e871d0e3e26e4323878a8b671ab445843b580d601b403789a117a226c41eb822f13320c4c1be85d1076a27043188dd111621aa4676867708a621642d98be90aee15222d9c2ad120a24244868b6f1b2e1eac3ad8dc50b660ef2458c901198d0ed64d0822f13320ed44ce83d706fa0ebc3b2808f011a08dc38f87310f150f5e4d0822f13320c4c33f83d7138a31440ce43d7934208bc4cc867f07ae0ed618981c7059235343ae42378d521b4c3b589b9120e16fc30f81eb116108be4d0808f011a0ed44e0822f0d5223244e2864f0e3a19fc11b83d697a3155c5f98854846f0df411b9020970f0234044823d036608ea478c08d0112015c398874b047a08ec0d981da9193268418b819d11c22cc41be85ad17d12166129911c90ab15f45f4440f87c2106a117c9a1081e271418b8855045e241a42acbf71341103e4d0837d0ed60ed44e0864f13420df42078906846f08dc3d7c72f1351103e39789a9046e0f5e398899c846f20dc415808d01120c2c1648f3103be08dc11d81bb06aa34044ca43b593420df41da89c5062e2a5c47687ab1eae271418b8a9711c22cc4474885f0c5a0df41eb89a9081e1daa2b1c52309e5103e4ca837d17a208544aa807f0d762fac4d685231c922fa428c84a30f8215dc3d784f1008a3d821ebc9c509760f5c4d6852900390f5e10a84d70a1e2a5c4708b3117a223a442f88e3167a228c31684a307e610f421b80450f5e1ec442a83d711e2103a1ebc3f30a1e01fc48b85c307ae417c62c84c104c63b721dac72f076a158c4ca83550a4a1cc40524563876a1cbc4d489a106fa01b4035806f032e0c542b185770afa26c45c38511020234cc03587ad094618bc1f9843707fe13dc07d80a90a91158e18a819706fa2e345f443b58e5e26a44d089ad0b06129c27d83b5132a332c441890717d50ed639789a9135a13ec2538583042a26841be807f122e0404251862f07e644cc43a8895119221642b184c10b7610f41da80450d223b743d851338b062cc45ed876f189e137c35489b907fe192c3064563894613ec2c1895500fe21d444a88c9108e216483e85bb0ac610f421b818f008a10143d791330f82452e35d870ca293053c1dc4c75815a31d28a3c6391c3d382e2048e0aa28b255403f8b669afb023c0468d7ca2871db48a0c17109c544fe1848e5683af0234044806d00d601bc39e87410c2e189c319863f061226e44da8999185e08f44d081d706223d5289ec67f1897312c4404d93894e364a89dc56f0ebd0fbe2b683ef098144e62ad8d30a26f42b45f440a58116022402a8125024602940675135862e0bd2899c95500fe245c776c2a71dd944c634a82ab0e0d44be33f86749a13023c04686db1a1144b643c912b91f2434a894c1b706c9449e35d83830ed5449634a8e56970b2f6c5988b84a247255403f837f07022a92890c37f0d921daa88fc75f178e434288ec14310e502c639285c30b8a02c4262447388e611fc3824f0988a61512231c6bb1549035e2538bdb09c62cc44aa807f122e1da43b686bb0d7205c45528f1508c6) (q (ReplayFast.packedGroup 6 0x10c69089c4821b00744e480db1342035c35486db0dca27044de84a30b821a0438288cd114a2e4c668805b1a9626a206dc01d1392036c4e288d315fe26944cc8637021a1aa436d86e5138226f425182ad0b821c3446688a519a21eba086c0db138a2bfc4cc80430c6e00744e488d3134a146c0ef86150c1e0ffc32389c1094610ec3d688cd0d1a371206dc01d1392036c319851b1b1e0434037806d00d610cc4d281df003a27241cc82ff06623d540e380db0c66228c41483c5200e2ddc7e185de88670434021801d1392036c319851b03be065c6cc88eb173604440698dca871731e40f9410d9332077c00e89c9021a26940fbc39918510436037806d00d626644058f55003a272406d863305ca146c0ef85f112aa245c0cb8d9911c623ac47688a3173622743d583a3060e034c086811118fa02bc7ab828703ee201c4048f15107e10cc0ba838a886718cc03f89170b763da421987b903921782405c01d1392077c19987bf87460bfa06dc309065e0cb44cc89a50732380202dc51d00b5035e187831b133a1cc44e240558c5a170488c401d803a036c6e7401d909e238c414806f00da01ac4068f5501b6271400e8995064e01544cc81c701ae01bc036806b101a3d5402a8999038e213c4718b6f1146255403f89171bf2400c09790010f721efc166905f0f311efe48b807f01b62714037806d00d620347aa801d132a0c9c42788e316de400c6fc88a300aa266409787b92002071c414895505b621bc05790a481af1ca416b405580de01b4035880d1eaa036c4e2801d132a0c9c28e884f11c22cc402a858717aa1da44dc86b9138219246d08e5680ab036c4e2806f00da01ac4068f55003a265428e8327109e238c5b790031bf20854475889d1736238455a8b3111d222cc4148055134a255403f891705d61a5c3de8ac91016035c4d08339071a38044dc8fe5097e2a940c685890b761db47a58433085a2b9c2ff81c103e512fe36483c78ed60a1c67640d7864e255403f80d685d70c9c28e8e5681af0b2484690711549033635c870c803b01544d2806f00da01ac4068f5511e2007406b89ad019a26a4080884f11d622744708ab51662238c41488a301b627144aa807f122e0bac4d083111c920f1c1a78999038e0b6c05d80b3097e21bc78a87db0fee039c0cc8ff3174a2a921e3c0db138a01bc036806b101a3d541888055134a23c400e80d7135a033442788e1156a238c414808d011602246f881bb038e266411981df05e6034c717811a85d7035c4d6805521522692066c0cd05923d3c4d040d79352213c4708bdb1662036c4e280550b06129c7eb8bbb0ed22e1406b82eb02e20a2c8a240d7894e160c42788e117b62cc44718b3d00de01b4035880d1eaa255403f8bbb0ed221bc2df85c101ae419200ec8f1109e23845ed88e9116601bc036806b101a3d5406d89c50ba202340448057003a148c4d685831f220f1c464830906220c944d089990f7e255c0d085c503b6323c11989b903be32423dfcbdb09663cdc04d8c4f0f7e26e4584c0d316c9255e00e8523135a160c478884f11c22f6c7c88955122e1e4c42788e316de2e4c03f891720063e9a464c06f00da01ac4068f55109e2384478801d0a4626b42c18bdb1f220f1c4648b0912ae26821e3c58317b62cc44aa807f122e1ca416682cb17761da45c284e30f320a2c1e34957909e238c414806f00da01ac4068f5518e62c444ab899898e701bc036806b1c2a3d52588c0db138a02340448c8f046626e40ef909e9613232442788e1156a238c414806f00da01ac4068f5501b62714046808b01120b246f881bb038e266411981df05e6034c63a811a9193036c4e2806f00da01ac4068f5500aa26941a7833b133208bc4d0401d909e238c414806f00da01ac4068f5501b6271402a89a50116022400e89ad19e233ac4d082c911920d3c117899891e3036c28c89c49193022c0448c750249213e037806d00d620347aa80db138a3d0c4ca884f0e7a342c39f88b189f214144d48ceb1359213e40680db138a01544d285d100ae185c31a8999069e232442740db81b61eba406c05519010786179880d0449036e02a89a501b626e434885650eb623e44528879011a022428683f309821c942f185dd0376185c31b899906a208f206dc1e100aa2694036806b00de3ff42b289c10f1222c41848349067a0d441a98f55134226644ca82c9038e036c30f8d01161233b2458c08d01160f341a3c37705c734c43b541e18b7e01544d2808f011a1aa435989c10f121c7c390867f0c2e041a02ac5d1011e02340f080550d520d1c1718aff13721acc4e0864f11e21c82262cf2313510b8e1a389990e5e26a41a38055098a26e42b286b3138216fc0f082e30d52023c0468c3f0cfe1c7c3a3871c898b07841728347116231cc1718055098a1aa402183f316223b9421c84a307fe2704688c6470c192c461a38b1110b508a631b80430652065c15684a30b76226444d88110f5a365c1148ee50bb6325a458c1e100aa0d1c26286a9116226e468889c10e5e26a46a6c4a720a53446047808d0c8e1c74306867f07fe1ebc66dc583094e159462584de91630d1c2c1872f135220c62b288ee898b140c172851b18e50d1e0f089c5106226e426284f90a1e141428e89a9135a265468880f1068d13164e284c5135a007445881010a55) (ReplayFast.packedGroup 6 0xcd4181480d8d5235542fd44c5803a26d4262880b8e5a2712262c61700fb1464600807c88c719fc052407d91f200744da873300f9041e48380d91132255403f89171bf616ec3b48ac9188e118a06cc5871705029600e89b5014a26a42b2872d0e6a03645f6801d136a1cb44e2850f1889041647c8f5111f9036e31e8ece81b301bc036806b1eaa02944d489c50a1e0c844d280d911f22e4c0eb40d9814a1312044c01d136a02340448645185d03562c38bd4816f0df479840b18946405a052d10b003b02c439780b10e62007202bc5bf020d007600e89c9016202dc4d485650f0627044058785134a036c02b899500da01ac0378f55014a1d8c1aa88f9126e266205bc01d139202c408280d5137216fc06c864f182e036c05b872f01610416058872f138202c4405806f00da01ac0828f5501b6015c4ca89a9014a1594184835513321d8c0e38631201623e2405c0b100ae265427c85270a4a26a46a689ac820b1cc405840db81b602c400e89c90f063f0a058c1050d1a3144058480786220bcc16c8093017d02c6037806d00d602c47aa81051b9e271439e8a971a1622c2058c0b1020a1bf43d7c3670f1d04166e789c5100e1ebc6038b6f100e1d7c2b28104900f02c44e0801d13921e1c6ae469184a619da058c9c50d22185c31680b08d231a444e247af8a1e0412348c0db0867146470f43f1a0224082045cb3d1146022a1a4c1fb05fd0bae572873e8553005406741c5999e0d1206fc37b077102c606c89c080af015c06d8f390161036e00e89c90d1a037c4e040d78d1a2cfa02bc0b115b223ec4748057137200744e480d7138a1e0c85940d78a3a324a058c0d7003a272406d8057137216fc05889c1038a1e1c85190c2838b00744e480df1d3e036206dc0db01ae02c44e08057137200744e4807f00da01ac48b806f0e5e1cdc4e28f550a3a186c39e8327038e072447188ed16de1eac6fc81c50d2e037c5648787104226940f3c19703c70ee41df827f0561071619389c100fe245c08689a5032e1d8c2b483b9077e2b2413f88210561043636a878719c5036e06b806d00d601bc4de86850e5e1cdc4e282eb1ea9035e4d480b11382015c4dc85bf003a272406b878301be036430b8c5681b300744e485d1011e023439086d51839035e4d485650a2202c44e080571372040400e89c900de271464988e3167a2dbc6e489bd0daa035c33f80df0cea1e1c4d28ba90aee0fcc207852d198213c44d640d78a22015c4dc8e1d192502c606b872f0e6e02c44e240d780ae26e430c868d0b7e02de08389a88163015c4dc851d0c321cf4471882916de16fc34685dd12a601b4035806f1eaa400c0e080b70ec615a41f480b0816f01bc036806b1eaa015c4dc851d0c321cf44718b6f064e37e43468d0f200623a46cb868d0c3216fc03f89172062128c64b8ac9202e208435b82ae8163255403f8917063e3fb46fc8abc811738fc260405b85920bca02bc05b0ba2374400e89c900ae036405889c1016e271404589a501ae266432586a701b626f42e08d670f5d036e03786e50cea183c30683e103fa1064439845502862e2206bc32900860ab41138813109a326a045c0b7138a02c44e080d900b600744e488d31342035c06d899900860e4c06d8999003a27243c2808d011601b4035806f005a0f344de83491eaa071c6ec8d8c81b71744046808900ae192c1a88b87047a1cc40ed40b78162270439d84a301b2146c00e89c90d1a036c4d2878f032e0cb46cc88e911d6365c44e87050b761aa405b40db8ba21cec05880db0cae00744e481c5021a26820e2c3990f49043605889c10d1a146c06b8e5681b702c44e0868d0ba2015c35384a301b2146c6e8801d139201bc62e8d9911c623a45b78d9710be1c1438786a9050218341ff843b086e010c1f880db075e04344de86770cea0f8422a84190b2e21642a4410d80fe245c02a8dc904be15ac56340db8a36036405889c118ba366425188e9003a27243468d970e0a1aa4475889d0e7626943c781970b7602de2bb87788163036400e89c901aa27140588787134a0cb46cc88e316de02dc4cc86491b421d7205bc0d9016200744e480d5138a1e1c4d2832d1b3223ac5cd88e91026238c5b78b3d1146065c28d805b00860aa40898225038e2674082851b12aa01fc48b80b70aca3d4c3ad40b1803a272406a89c50db6036428d805b011e0234390871f0c9219fc4cc832f00862cb43a188e311d22cf4409885f044a071486c89a918b20fcc77380b081b300744e486330c5e27144e080d58f06342202dc01d1392077c02d86170c5e3754307405b81b6268406b851b03be043430a860f07fe016c3248647133227140f181e700861d0c47488eb10be2e6c21d843909360fa406a8433022103564aa807f122e036406a8aa68867146c3a188e1156a00744aa807f122e065c0c68aa500d21e5442180d505a20e24178405b93821a3428d89c10946077c086861507fe036c4d080d70866271402d88e910be10dc1f989a907d2238c41488a30ba2183c32b82150be2255448b9017051217140fa88070f2a3fb486145c58b8a068c2ef4433938210cc46684a303be043430a83ff0c1e146c3258999008610ec42d88a30d22077c307864b1332128c38782171df61eba219c4a303be043430a83ff0c1e036c4d080d70a361eb45c9843b00b6))))) (q (q (q (ReplayFast.packedGroup 6 0x345e1d28f549a131af411b4c31966221443b687690a6a0a2c23c8c3099e310fc4684ceb840e06e266ec9850eb933463ad8dc90d1a282c3698a0c999733dc3e54cbf894e0cf41a9835113fa27344f281eb0a02332c6d685fa9973170466e4ca784ee076a64ec7310f062ba43be8c8f8dc61b841d38f54968b1cc45018b450e621cbc500872d140e32062b283f31bd931e627d8cbe98af129c622d0390eb52a7e27884f315ae2a7c2078c44988701742ba4ad7803a1df45728778953f1cbc71d84f107fe1cb43af88f915ae310c57f8493153d2b5e278845589160f8422a4a9f89e61cb44c28c5718ba03bc33f80d30e5e21e454f868d15ae290a639c62f07e614346ca4c5d803a003c7354c578dda1e0414b867c953f00743978e3b09e6034c3c2872d0e62281c5168c571d8a03bc0758a1b15660ddc3c08a9f0dda39aa621c01d0e621e14622872f1c761d8c47c887911e613cc069872d1886298c7e68a07145a295c62b84a91d8a03bc0758a1b05922acc3e683770b8e2a7c53290631cd5310e3988785188a1cbc71d874b0e8e0ffc6214ad799ee21e43978e3b0f0a1cc462e8c730b7e18642fc8d1f0d521e0433a837715ae282c5188ab3143d31de6398a3e98eb16fc6e14c73941228bc60d89da98bb28345198c1b13bd31665068f0b1411315e3968731140e28b44ec8c1b1f9931163978c3e9887310c53780571485310e3468c43147e1d8c28684a30c5e0fcc47c87ad086d310e34685bf0c32310c5008a270ec623e447d88a519ee40446cb86f50bfe27ac64b81bb03be0a8c11a4c438c3216fc1f98c3c957f12ac0e08abe87f70fec61fc54f0a8a30be0ac8574983f05740cf4c1d83fe0bfa4a3c0b9063e251a603c01d04a22b3a600c24b17db057c1ba4bd783820b5a5d6c34106ca06dc1074b89830a27225c3c3a916352cb62cf86eb0ef12c6e376877a96230a7c37b4b0590ba299257fc67f0cea2612572c18315d52b5e00e83ab075204540088013001e322c735875106052a7e2cf877d0f021d2424984f093930a74083c01d020d271600e85a11cfa00440078ff5007a00ec18349c19c761d6a4dec8511fb6049c1b249b98e4a3a4a4d6c61d1359015e30e805683370c8c0cd49578592255a4dac6591c05254e1878ad68deb18644a946878d0e3622379c6f300f61bd245fc727117d26b62df8c3e85d318bc17449a9863a412a4d2c68d1c1126863178d66805718dc015419b8c6e066a1f6c02307d9267601b9024933300d476149958c4e2c6a4abc30f197125560418f6a9297250476649438b82426249bc31f2139245e2868ed891e3140c7ae48d38b8e329a464c623209922c62e08cd090e71b7c81d480d89fe32c2405c0871295200e01b8ff68f631b9430a440f8916103a3d3c0a91ff1131600e8011001e004c448446395d2191c248860c85b70074008800f0026236a152c0a91285087600e800f00260044133421b93f2080c53841d7818a02aa08ac01d1759041e0088e66814b143c08a409d86420f22047c33107320bfa046c5651bd901ae45484e4803b00744da806b101501f61858d1680d70274231806b011e023439d807d0c2e02943c58722814b0274231808f011a185c3138c1f0e39027600e89b51016270431c807c8113063c63b406b803a26d4396806b193901fe2be85570b6901ae4e28519003a26d44aa808f011a01fc48b80a50cfe022403589c10f0e35f4621871f0e46350c3a286a91aaa1b5432689b911c623a44de899916de20a4459868b0d123e7c2fc880d1bf2100c20481eb0f6a1e4c4d689a107323d3c7f6899480d7029433f809d003a26d434189bd00d61aa4037ca9f098901ae31c84a30a3202741f280a50d0626f40eb88e910be10dc21e88b31b2e238c4148b930d2a1a4c1d7807f122e01ac682856b0aca3e9c3de879f15921c3440188250fae1ec408382af064a3b9410e806d85ae0b7c16680be80d7029434189bd0c721a5434984a30a320ebc0eb88e311d223845b788291b2e217c4598ab50e1a37e431c84a30a3202741f2843708f60ffc21e895500fe01b4035891700de1ef43da8ac9100620943d881070f823fdc157857f0b0a05cc1928ee5043626c44d682f5132a26840788b28820f0ffc31c801d136a0a9413e8999008a0c9c08389b90c8a2c12083c01d12aa245c20185fb0e4e172c0e68793015f02bc16d4089938a029428c895500fe245c4e481d711c623a44708b9316de365c5988df90112270425186930d2a18e406c81070f6a16243e085739f76452a044c9c5139214640eb88e316de37e44708b31011215cc052867f013a00744da808f011a17a438e45738a32027400e89b500da01ac03786a9194a1da46d585730aee26c42a283df098b1ccc1fb4089814a19fc00e89b512aa023c046807f122e185c31f86270e3a26644dc86a917ae02243b58769137a26841c185870b121a2c3448aca813b00744da8955011e023403f806d00d6245c03784c50e5a1ccc39a89c513523d5405285190cfe17bc0dd809d0c7218fc31389c1133226e4391871d17ae1aa436d89bd13921e2c3458689075e075c04488e311c223ac4d08b6f10522cc444e82c9062239246fc876b1a020e0c3d3409d803a26d439689c50a321cf4399809c90b7146461b485988321842427c4a30c461aac6a4904c909b160c65b483f81e2) (q (ReplayFast.packedGroup 6 0x1cc409f8a0b011609ec5068bef14221cbc500872d140e28244738a031aab1594675c58311dd30f63848a0097e3159469849bd81161cc409f8a0b0e5e28042ad8d6708a2281209bc1370009239e00e8731141209ec506808b0e5e28043968a0707e618745f8867f0a1a30f43a687490ea2149402388e7081e13dc4de8cc78e3232fe24184a4937b1cc43968a07027e282c13d8a0d137a1b5c3398f55169b05f40c1836491cf1cc409f8a0b011609ec506872d140e16fc33a867b0d5226f436b88e71eaa2d342fc8ced07fe077c27b823901f23c6c4f24b4d8e621cb4503813f141626f413d8a0d0dae3d54354872f140215940458bef142222bc4598b3d121213043b584a906ee2d345024c3d8e5e1cc4500850d0aca28243968a070c3a0fcc09f8a0b011609ec50685bf09e613c41ff840f0cea1aa44de86d70bf23d54457817d167a153c26084a914092fc63988a090e5a281c3978057140109ee398872f14021cb4503868d04f6015c504427b84f600743968731140e18bc3978a0107e62fc4501868d011604fc505875b187a23e439288a51b7a3bec27c8515037613cc27889cd01d603bc20b84151cd6322c1278cea97e31cc4045813f14161cbc50085e30e621cbc500872d140e2d1625384fd1b79178e2a8855b1ace28146aa854888c70e9c3be408b8e6204fc505872f14021cb4503857704f6022c3548495137a3d540c3817b08c6178c506868d1a822844372859d0b4228245028a03168a1dc430c8e21079a23ec1518d970e0d2d162df835113ca18c465f45e38e62022c09f8a0b0d5209ec2bb86d51b622842231c731011604fc505827b0aee27fc23189fd0bc6283436a8d451421178e39889ff0e5a281c09f8a0b011626f423189fd092a3d540b286a904f615dc3978a010d1a2d1450885e30dca16742d08a09140a1d8c50185bf0c3223cc47e84fb1b5e30f43e6889d1e1a10341fa82d11ec92d163ad8bf117d126f637486ed0db2282450887619ffa2832231c73113fe022c24a86a904f61cb45038463141a1a343b088fb1b2e331c4f2834112ba27247aa829f05fd25760c2818706011d865068d6f140d118e172808b092a1aa413d85770e6204fc505872f14021b6436a8f55142206140c383010ed225744858511032e3cf2045c731027e282c3968a070ec219fc34686750cee118c506848d137a3d540c28b45011627f4180874f067a0d0438d8c9d84ca0b12045c01d0e6204fc50587610cfe19dc0458a1104f615dc125875f11e62cc45f489ff06d6017a5a2c731027e282c3b0867f0cea12344de8f55030a1cb4503868d141a118c0458a1104f615dc3a58789060227fc6a289fc937b1cc409f8a0b0ec219fc83747618e62022c508857704f61d6c4798b310eda0ddc3b08a03027e282c3978a01137a12a450285950b3208fa576c1ff185126f6398827b0eb623e443c872f14021434398827b0e5e28043968cc5140d1d86398808b142209ec2bb899b0e5e28044b184a70eb613ec47c88f311fa21e44418b31170a227465883d7194a2eec2db8f3702e2040c145814d1d11178e25384a91406165c5024463830e1cc409f8a0b0cea19dc24682971ea9022e398808b0f061dec2318a09030e09ec2bb813f14161cbc500872d140e14344778a030b2e167c5028f55052e12a433b867f1869118e3238d8881171cc413d85770e5e28043968a07141a1a341f9850d0c5e33f40458896847f301c7aa413f8e6209ec3968a070d0a118c3b087310bc604fc24a8d7d141a1b8c7aa859d140a1ddc354872d140e1a142e088fb11e622f44de823f0ccd118e3988b45140604fc2f18d7d141a1e0c3bd818715da1cc409f85e30e5e280413d85771afa28343968a0708c623bc5044b458e6204fc2f18d7d141a1e0c2cf85a115db379c7aa45e38e6235f45068c9d027f2d143988a110e5a281c34285c10e5e28041f9813f14121af430e85dd11422b6457688fb15e610fc6b3875a827f1cc46be8a0d0c8e1cb4503872f14020fcc6c68b450d0a170432c85650eb6143447c88fb114a21e445e85dd0bc637b426484c10c6e06ec50180ad095227945ff8a051eaa04fc6ca817d0a9e10fc57984570d520f846ae4d95803a13cc27b87510a4a1054023803f03fa08e209fc0f5027e02aa6c6c7311afa28343968a070d0a17043978a010aca1d6c47c88a507e6015c2ee8a090c6e21cc4f24c2f985e153a5a2c731142235f45068d8d1b2a1af450486470c1e18346c48b4500ee30ac14a84910e62169c2d2841517b2227a5a2c7311b2a1af45048d8d1afa2834323860d092209ec3968a070d0a1cbc5008f550eb623e447e8879168a16646f18a049b2b09ec2bb87310e5a34fc5034d8f8416183a6c6c27b0aee1cc43968a070d5234fa4dec72f0e62280413d8577137934fe69f8dc884f71cc43978565140109662b28dc911f622f457b8d9711f2229434285c10bbe1c1438381a5093a09ec12c4d89830e183c3068491022935f6398872d140e170439789a11401359e398872f140215442ad8545140935763988a0b1aba282430687470c8e1de450686ad1421357650585f10d7a31645748a109aab00740a1813b028211442298f5500be227c1278acd0cee09cc7374d4b8b261db40b884e89a9324146a1cb6f18a5348614b904f0ced2b3600e84530276050c02f8acd00e5) (ReplayFast.packedGroup 6 0x3c7a5b1c67f0996281406388e11662024450883770ed61db43548577167628343418a0b0cee0a5c5b18f549677024450880c711c22cc41bb876d0aee132c5028b3b16c705fc11a85489677022c0488a1106ee031c4708b310ed61aa41e187391eaa045414b8677141643cc50489bd8c82183a473c5130c660fcc21b44cb818e0f0c87f8a008787031c4708b3111c62dbc0488a1106ee1ccc503876b0d52314c50583c31a423d521e1c0911422031c4708b3106ee1db42bb818302fe160c2be8a03140a13cc265854882df05bc2f3860f141106be0d78548846b34ec06341af818e2384598809114220ddc5b1416f8122284406388e116620ddc8798a0b0d3a2e6450640c7817a031a08bc6bd1415031e0458a0f0e7a031c0d7829f02de280c0458a0f0122284439e86170e820ddc08b8f5517fe1b5c5048a0b192643cc50389050e6630f208bc3090c2e022c5078187030605fc27984f70786273431386330c7e282450389e5082a182c18189fd150e0b0c11d8235022e07445d743c3865a0c6c4ff839713f906be0458a0f0e7a26f400e816f1406022c507873d0c2e1d04307860d11ce0a6c20b8415186e18cc4fe8e831eaa2834503831b03fa060c0bf89cd113e02ac0618afd094a06ba0b7c08b141e1cf40b783c316752ebe055889e967728240458a0f012228441bb86a90b061dbc4828b6f053e43045008733140e18b46688a0d0aa2155c36e8a051eaa25960c3817f0a910f0e0b786a90116283c0488a1106ee324c503873314022fc43b5416f878619fc0458a0f0e7a05bc30b8965141218341ff80911422022c5078cdb14021ccc3198a0692cb19fc0488a1106ee022c5078c93140e1ccc34e8a01141615945f990f28787022c507809114221cf43a0816f0c2e0ddc0d784990b060f0c5048c93140e1ccc50085650b6a2ebc5dd43c38116283c307860d053612147aa83c3072e2ef474243c38116283c4fe8391150d06be0458a0f0e821cf430b87190e3a0f0c5438e8513fa2ef44de416f8116283c063c639141902460458a0f01221ddc3ba8b3b0b3e121c4b2816f018e1cf430b8d890e322a42063c393012215dc59d859f1406166c50284af0116283c4b288ed0f5605bc0638a0b090e1dd43bb837713fe0e8c4fe8d17150e06bc5038681141a41b438f41af91c22f6c26f88eb113a2ad44718b3d133624944b18733140215947868ded09861a2c34483d10f6a06bc3dc416f8cfe05bc68bc39301222cec2cd8a050b3e022c5078965150e345a063c16f01222cec24687770cea167c2cd8a050116283c4b280c70cfe022c5078d178e82238c647cb6f1c412cee04881871a2d20ce40287fe81230e8c048480d83d607bc0e540c787262a1a048c39313fa031c3bc808b01221e3a063c3930116283c0488a0d150e35c414f8a0d11c62dbc1d38f550dd638f45054091991e0e9c1d280911ea902f60458519141d02463bc878713fe0ddc0458a0f124a258c0638617074627f45438b3b0c4e1464319863f14122a5450389e517fe183c20988e311c223b439981fd1406077c59e8ab50f56280444f883305de159483e8091059e37b440680bd07ce3a8259dc08b141e185c30689bd8c4e2822473c6170116283c5de863f13c9031e0458a0f018e281c3998a010a1e09ee2b28d82835f22fc17782f110de024c0d78792818f022c2e88739018e05be1d189fc818f1de43c383770116283c543873f11c623845b78853156a031c6298a0b02de0bbc0ef87b10c1e122c59d416f8e5205ba063c08b141e1de43c38a870e7e238455a88e316de0ddc13d872905e2034c0638c531415031e00e823f0cfe19dc33a83630496094c227805f113e031c055427b941216fc0458a0f0ef21e1c543873f11c6214c5b78d43141621bc0b7c01d13362494168823f0cfe1a5c34c86770cea092c21f845100be28140a385570a761e7c29a816f20b908fe710875b1c66281209fc6e10ef104de0ef8cec81171cc413d8a0d11ce191c09f8a0b0da6183c76f808b17de284411f81370e92160c5018bff082a13cc4de867f0cee0a540db8f5501eb03d403849bd8e5a1cc4503872f140209ec506813f1416239c369823f01162fbc50881370b06280c1f9874909e6034c6ae85650f1227fc323860f03be1d6c47c88a510f220dc26087250e52177431b89e5177a27f41be82f6826f1cc413d8a0d11ce191c09f8a0b0da6183c3978a010e5a281c6be87190e4219fc14781371eaa2ffc4de8dbf140504de00e873104f6283409f8a0b11ce1b4c3238d7d0e322d0c34f823f01162fbc508857d026d35f6398827b141a04fc50588e70c8e359e7528ede8bc7060c055423f8e6209ec50688e70c8e04fc50586d30bc6280c5ff8d670e923d6400e873104f6283409f8a0b0116178c5018d5d0e5e28042b2823f0e5a281c1f9867f0d3e2d0c3ad88f910f213042548137826e28126b3c01d047e1cc42f18a0304f6283409f8a0b11ce1b4c3238edf082a022c27980f503063454645423f91ce1cc413d8a0d0c8e178c5018bff027e282c369860f022a08fa6aec73104f6283409f8a0b11ce1b4c3238edf082a2ffc307808b0e5e280427c851509e6273407580ef1916081c7aa45e38e621cbc50084fd0e6204fc505808b0e5e28042f18731027e282c13d8a0d11ce191c76f83ff0e5e28042538d5291cf))) (q (ReplayFast.packedGroup 6 0x48c0ad80cea2cf171c2fd51659486129c52851639482171c51f51618aca28f28afca651496298c20488d2a2bb29dc65c8a689e6b3cd453b515b94ca1af45314b9194fe28dc7428b9089bb0b1426e515992fe29c451f8a09149a361e7668d86a2af160c52551558b0629328a9c9fb14d629cc50880d71449454653e858314a1453e53e8a6f1d2629d26edcddb14ca171c531514d948e452e27d8a54a28b29540468a46a267160c529512398061db288ecfc513d5141e88e84fb0a0e274a88eca390a22275288dc2c905dd44665078a0d141628042b28b80a2230b2455c510b930a2b0a87fc30906220c0c7fa50e195c20bba81fd03f111943660e3831d0449435630d8ced165e1cfa861c18d0b6e05cc08850bf83d21b042fd4f5980223d62859c68d195d4296161864904752afe5818f2509922afc2604fb19f62375c2a650a3998213042548a489b3b3674556509f895e15e428284dea13b1b943c04f6b83fa3daa84ccb6f1c79423630686150c8a0832842c4f109e6105c0778c5c9f3306540cb8f98a0e31914307506d8b42167c08350698c1a419656e8f3e9deb238c4748b6f1b2e37e47d28ef4a01f3f14340900ea0bb06047f8c36504d2095279ece030b3e3cf43ba8771138a3d5e10583071fde13bc7364f3d98ce380c2cf86f10eee2712701cf3d1c0635ea79ec0151eae3cf41d483ab1e7d3cf67ab87810c1606ba701ce030f023fc46ff8ff709ed380e1d483ab0ee63cf479f821d00ea380c829c2fd0c2941362a98c48a09703c419d8304a07707fc3df5037832e2ab40f1502583fe0c1a80bc1ff0609380e00984111c0540160768304a0031b6c85f4ff988a619d27fbc415007d3fc607c8f0c9fdf109c18381af1e1a3d9401d44278756109a7f6c39f00213f0e20b8de9073e0e8410e4f9f939218427b5c6450c213da607c8397060d3d9620a86149ec70ce45b24f5d85221c7a7acc00f002623527abc0f709ed3d4e1cb811506620e5462e83029ea31ba43738c5c84e31c8438c827105893d3e40087b89e8f168407c860b09ed3d1636d8adc9e870ccc7004f3f882a105c007803e9e7b082400886ef1cb13c6e009800f0022237a78ac20b1c3a13da163c8330dc61b84719426d847608e413682c6973b0cbc0218745173a043a3f5c7eb11fd2c5e1978043162d3c4610583a905fd3c3637786f118b9380e70184f69e170124294812090670e8c3c0428383460a0c12d883297632ec42dc4f018d8a4012773c33b177d3b6627f84a7206e373a767cde70ef61b8462e4ecd8a0a15943af85650b0623e447988fd17262cc444e910517760ec42db43738a2e31521b8c37306e23572761c5491d3f04ec6ae4217a1ca0edc16b90c9042e20ce0fa8833039917de1be85f70b923a7a757c84b11f2241c1db83b90eba1d7c1308ff1029e3d8a18dc31b13a20c5c4e7431b865a0c6c5094ea18aa60fcc7578c789d3f0c2c164876b120e2414486882b106e2dbc3d582ef05e21d7c3ae90c905b2432c0a8846b21c13a4e35e8da51919093e12780109d131bc43bd4e7d841207ec32a4e6f964e2922735c36b1cd30da46ae4e6784ee1a9a59bc3a30f7e1e04183833f166d393e2e08c530d0a2bba71fc6d70db2003a3cbc79713e218a453147978c3618d44f9401d803a1e5a002c01d000938ce00e8e6a9c5f00747884e1d803a39a270ac01d1c9d37ce00e8df29a2b007468a4ce7803a339a008c01d0021003e00e800e802700740094e03803a39f257ec01d15f937a600e8de8959f00745674b43803a2d0a612c01d1849309e00e8c2695f7007457d4047803a011a575c01d15d5377e0458a0f0e6a29a26ecc4a7210a441255cc62903d62ae439f4dd5803a041c0078013002200fc3094dd18b7e186c2ee4ce9867e33a202fc01d0ae2017a6e7c4ff0e7936162848d849b87170488841db84e6076a6dfc33f1d7136ee18f8fec9b5f00740098f449b5b00742cd859d1bbd366600e8d990b42167c0074da18d0a26b26ccc01d0b42167c0088e7d11ad30de2898c369b2b29f41be8a329b1b1c9c179436f803a0dba6c3cd0b11d622744708b3111c62dbc2c184a70a0a15946528df90b6e33bc77f876d188e0a2c4aa4d7d8aca37226b8c18f0b0a3cfa6aec01d00bd34ee00e80131e8d2b9600e83030c222b943074d218ef627241834d17880e126c21d4cd1853a083261ec503189d2ebe3b78cf919d92e6618b8d8696c71f4c3ed4b3b916624243598ca4899707ac31585fe80130d443c48008847f00642278254846b192c30741af81ee0c1a0b7c1d11cdd031e3788780812305bc06388e11662238c5b7809114220ddc3b68577035e19fc3ad8551047e282c8798a09046a105c2458a030a8a371c5024235812228441bb80c711c22cc43b5823f141643cc50481af0d52238c5b7860d0bce08d211fc0c711c62dbc0488a11035e19fc4708b3106ee1db42bb823f02dd06be0488a11018e238459883770eda1dac354816f035e282c33a8451099506be0488a11018e238459883770eda06bc265c57d140906be06388e316de06bc11acc53140d06be0488a1106ee031c4708b310ed61ab450690f314121db42bb86a902de1904306848b046a15120b7c3c3018e238459888e316de024450883770116132c5028b630e721dac3ad86a90aa206bc0bf8f55022a0a5c0b786771676) (q (ReplayFast.packedGroup 6 0x8ce1b7924507be15347b691070bd204ec2bb801922fe0f9430b865323c6076c7e09265002612942d382bb0e3e1aa44e48ec1061208cc02383e51cd63ae48ae5265a4aa0afc6ae5255890e125438f515da4aa3f04543873f22ba3b0447092370d7a2cc4928ca3117d2287a665d2510ed229dc5388a53120e171c66551079eda441c81f8012a4c728345288a43246a288456889dea4c31e0c6f3525f97b617fc3928c3ca4bb1e0c36a877aa4b733d42a19232a0e741cc2a192330aee0d9412582511aba057c92e925b2355497646b889f1122006c46a924f0d663b0292dc185015549662ce8143215e46aa92bc97f145e0c841c087c11296207c0ca81e2a4ab29ac64f8a78a4733a1439f5221894e3aa28efccdd11f223cc4528b311c4e453e8ed87689fd31b8c3c391de92af255c5294fc194ee327c5344e7d8c2e09a40ef8e7d06d2488454392390e7e453c47488e111662cc47e08fe8a44348845115239950e1cfc47188e911c22e4c5b788b3166248e48ed876b246e459c929ca1f06fa28c291cc9c712a2263c5398a792472459a928ce851d81488653b922114f5493e01d803d06120c4418288d8a49b05041b2524b864a3b0289bc57723563d547ac8ff51a7644dc16d5249994a237a117ca7714ca282c4fa822f143d491e5298a0f13f23cbc4f082c9038e0c3402180dd03c149162f483f89c4732dc3568e22a487124424a8614a48345e41038010a47f0b245108fc513cd2bbe3418aef1c7948f65738df1143548ee039807500e2467a7c9cf930f8948e691c8e3d14f948e635687671d5e28ca6cacd95144148de517837d143948d62b28a429cd304ec734523384a60d9275aca1b145a0df475a5231945a1a14518522f8aca290264fcc9f1369477653b8a3113ea0cac8ee522d802208148bc4d939502292c8b08d92a45712fc5654d09947e27ac5138a411a122852914ce3d14dd45e68bc8010a44f1424526522599ea01d4911c675207e1bea910ce3d11f233dc5c98ac514e246cc5174995932a288a905d20b01f9328e03d8ca29f1b01cc03a80711f19487e10582fea43b1acc3004bf7a15a2fda6a3d03f220e351a90dc5030a1a28e290cc565147d485e0768c5ca42b27b46e789eaa427293c8758a40a423041c62e8304a41f02a401d520d94fe29e4539873d0b8e23a44598c90a4170614905426984d206e2899d13314fd482e0be85469e1f3c3c523510788a2441a86fc45121bd48265088321146d3be677c8a32a40f100c5704359808e0d6411942618e1a09843825205881218024caca21143a287c4ca8a16a407102447488b3099548061ab811aa3ff102426551fd947e30f451c51fb999e3bc28fcc565147147c67a781caa2f745ec4f84267843a39b4133495792ae27828f3d1f1147940fe33a82990cf53e36007903e9ad329ac7c68d68a07f1314008903f1eb1073e0e781b8a317479c0ff82ff060e0cfc8c551f78de2080430a51f594363ff451051f39ffa28ca8f8ca431ffa28fa127c24f0ced47be0f791ed8f263e9a8f5c30105fe00ec1028c5ca3d3082c18351e7801e38cc0838306a3cb27842888a44950f2a1c54789fca3c729fc7138ad90a32444a8f0ca1b143e39cc65d51df857a1c7a8eec0a5148145fe2f4917ea3b7476c35986ad14d9476e53786bd14e945fe8bf84cf07f947661d2859b002535a65358d6914f9475e1b4805e9573289450882c9157147562cb91d515d61de28eac59709e1474e8b9824b23a319dc33d84510df5473e5b99170a39b0d8c2a751cb830631728e4c53f0cea125437d51c7949e293442e8a50a37f29048df8a46a38b28346b68a0aa38723e44798b9316621cf43b58a7ea38323e44798b9316621cf48a691810a2646fe8798a3ea2d345a450651bd9d0a262451a4f5d853e3d728ddc2030c29364e51e8d9314d145fe2f4917ea3730dbc7aa517fa2fe3e742a683630cf546de51089f7146642b45065153a2a629f28dac35f0a9146ce18b873ea363003c8d8518394d229fc8c18a70a36323542bb88d70eda46be4838b931ebd46b667c90f29baf2b6c6eb8544a357003c2468c62a353432c10b519394fe464c39f51a78ebe15945208e3d1485469653c8a4714fa217453951a389ee13c429287a6a34329148ce8a76a33f1be410e4f1f9e3e28428ceca712337217453d519994fe29dc5298a7121e6102467c88d2803f007c48e519794f21a0c53e5195946243cc5174ee58f161c7c3284dd79bae0f7c03a40db94ca27c406d8a66973f2e7c7724117822e28228c9ca25062228425d1c409174546463428e56a31f1654009800f19154636208803ea31702a407e5189801e006a547ca8f14460c2c51a4a8f950e2a3a8b6c83717261cfc6378a22a2bb45b4713876d120e2e4c39f915ca30f29ac5238a7914fa17044d0518594d6291c5398e5f00ad460e7fe8a7aa303144c520517f86be3ec270dce1b0ed92fd65358a7d17ea389a59fca6b142228944fd8a731cbe2cfa8bec4eb083145ee1568a2ca2f309340dc5177874a0e9c008517586361cfa75ac9f114c6299450d90f319f23ad28b9c29f052e19da8b8ce830e7d2ae64fd8a7f14220c944fd8a7314fe2ae4512516f8a1e291a8b6c8a115b22cc4474876d0e7e29fa8b5c5190a06294a648ca55192229ca456c8c9115a37ba8b4ca091406232450540cf8242) (ReplayFast.packedGroup 6 0xdbc00291db0c2e08c40ea83770ed6241c4828b9316de1f0c7af8a7114f629dc2e386831ada38dc33242318aee453c4848d9704621ccc5b0423194e229ec6f78a7683ab08c40ea8a7114ee171c0028a7b0d06270c8ed861704ae0da471e8e0915de28d447c88f3054e33dc59885fb1a3e453c3b584dd202907560ea82319d3e2ae20eac25d000a08cc30b81d51cfa406c0a181410e660d841b4826f0de608c401e81df23b644dc0ff9211089a15141f185510822424c3af46f3a3b61bcc30b82a1226e31ac17f8e3300760cfc22688b901f944de543873f11c623845b78b310ed6365471e9252a12723e48e08cf717264914913873c9c6f154421f85449583050c56d901b00be396a26ec8191005097632a80058c2e193412e8bf7232600147ac8a7314fe13742bb859922d6295439e88e117b630f43998f0e89bb1cd45fb91931eb2050426e8ab98a92406c00e44dd86ee0e8455c400584ba464c5fb800509ba29c491c859914a615dc3998a450cf71594253875f1c6e30f226ec00504ba193430b87350aee464c5fb867b0496094c1078ac1030e06141838e8323262fdc76086a91aba0dac25284dc95832fdc8c9867b04a6092c0098c5d21261aa48d886751aba0ddc29f830706d644da33dcac10cee19ec35485432126061c1b250938aee00440078f552496222a002c25d0c2e424c002416183060582002d19514a61ccc52284fd17ee464c91c81410a9215440028bf7232648e40a0824b203619dc1bb86a923861d7a91cc00f1b5d485600e8ec282c30584055509384ba464c5fb8617232a1464849520d8a123c6a849c73d11c62dbc399909311c22f6c26280110026003c78d88dd094e160c627519987061f028cac73317ee464c66581410a9e103c27884f701de14b28c9d1731e5145660a091159cb61522871c40f09ed3ca636c8c069997004c62e8e4697ef114436b867484bb09743998617148e29fc8b7827a96c315dc5b049178e7a485439f8513064a280212ec6170c9a09742bb87350e662d844a6898b138629c452289f914ee283c2b286bd1d2614343b481e5120e2414485887919ee2dbc44e8f2524163c8c6fc891708061a2c55e4b618a321cf447188e111d62dbc598889d0ed21db474c828b162a1af44bf8941147e1edc2b28f28962b4304520425d8e6609720d8c1bd059607940d8425d9cd609723cec44d00e919b6226801284bb185c326825d0e6a2a043368a4704f629fa336cb1522b219b453b91330d7a332a336d1591d0a48e44708b31099e32943b386bd199d133e8fc84ce84bb193430b8e5b0a8a10fc207873509ee13c427c852d01e2097452390db2325097612e8a7113f229dc51a8a0f14460ade35e8bf684bb3a1491c911511c623a44709237167a1f0c4598b31056e1d9c0ba92530b8e234c646866d0cca00dc203840323c20a1c0d5825d04822d8440e806921c61e7288ace85247223845c98b312329438e871899e97231a2c72b4b15a3324704742923911c623a447088ed17262cf44598b3117b61eac8ca91bf138e25444c78a7314f245344fd920d14aa3c3c51b8b912276171c58a81e90eba0fbc627816b0f8244543da5247970a252a922cc8d149e333c3b39204a32b465492290f3136e25fc4a08eaea48b26ec4c189451d5d48f61398374a2230c64888520b94e2234c53b40db91f223ec4528d970f8e036a900c0130282153a8fbd15724cd375e0249200846708cc6eb51e193d607ac50a51df94a63a14267cd3514a508ce2678232a3bb16fc3e551bb803630e661c88c2a2ff1a1451642b7856e4942875c9eb148228f4513900f14013fa614c8fdf852a1852771c59b0b3a3a240094dd79cb608ca6c9d01111f115062a0901b00bd32ee1a1920a97eb376c5fa45e98b2a1664009423384661cbc2f483fc99732dbc8d34c9f8aca28525fac8a519ee17748af4807930a241c48288a516de1f1c4038a668f8f1f1c65d8a0a900f38f453247c799763b8c4fa44cd93ea293c5058a4113ba129c27e800c8467491411980191e12375a1efca01038e27aa1eeca0b148228c44a389dc856f1cfc4708b311d821db435e9236846749141ef8f6d07ba08cc2cd80130bd20adc32891f70cad0ade92283df0a9a04ec88382330b2e3db42cd8013094a17a41ee917f07ca185c2978fe90dc640bc15b864922d618540ef820b099a364c8ee84d3148a294c6298bc721d5134e73a873c899b192402483e50c2e12ec1b7822f06ae134c2668125237a491c39e88e311c2228c55a8cb91496286c4ec8a0701ba016a15bc5e9056e0dbc39c42b78bd2376c7f486e3079e0f9430b84bb22d6194c6ae82b704ae0914150836f03be07fc7e08c9f247a2a1c39e802311c623a447088a310be2ad48f08fdf05920bac02d8093059220a45b78e570ebe21bc23581510f721f543e380dd100d08ce92283df220e08cc8ef85e90cae0f942bb898507ba185c735875d17ea23cc598876924d61aa48dd526b8eda494465b8d94a3bf08cc92283df220e15dc1f286170bd2477a119d181046549a6511837d1469499e5168be91435499636688c11f4d4606735878a9b9f07fc1504ccf9482293c8ae8ccf1b9d45765208a6d149e46048474c9f940e327c5054233846649141ef8f6d0a9a04ec8ae80130dbe35741379255894a1c7a923d2471445457692a826f1ab9)))) (q (q (ReplayFast.packedGroup 6 0x1c245d08a271bf6400c82c40c5800a185c0628a6906b2158c52285e3141e29dc3438a710d7a270c4c58d43115e24149058c8d0ed611ec143817500d220744014687a1fe1a1a401d0151c9d178e2bb836c8ac729c453b8a6909b71a1402b4359818a00145348a710b7e437c2f18803141e270c4c5894d0aee185c84c869f057e4734511836904e60b2451a8247151e3abc8b688370f9e034c26d8f3114a6077c2b18358900715dc2f1836d86da42622f1c0c5148a00145348a711386262c4a6861706de283c1e3c3f30b7e161c2c4850d226e159402b83c70d3223e44528879157d0f1e2df900322761ed43e086c90bc622bc48283c68bc70fcc4518b3d157d0b9e26484c10176320a0d5d1490a9d031600290df042a185c29780c51bb6178c4d9897b14c6456c5328f5f11c623a447087c311662cc464688d321e60a1c23d8803080605d43e2881910ca202422f8519035607cc1738b912029178e2f180c5197a185c2bb909911c6350c12b88e1166223a445988e316de26ec4c1894514da028c25f8f8a8bc7001430b85e3018a2d8465ec6171ebd2d8647187091cea2902219cbf723c1093e46d82db0db2093a124c45307c632f467340c58c2e10cc2bb80050c2e484406285190e7a238c5b7875f0aa22b6c2a48545049222322f1ca3d0a2604de39e88e316de2d82062c5772422437c30b8137018a146439e88e316de1d7c2a88adb0a9215144488249828211448f040c58aee42641b6824b018a09240e78e6b21a903162bb909906da0afc12b9211244a050c560854f06d209cc228878b094a1c7c7ae8e3f0bc60e84062821306b14896017884510e214642c385890e7a238c47488e116de028c4598b311bf248aa09bc61721be15dc28c873d11c62dbc47488b3026e488e72d8ec2a42b159446e45e39582178c007521188a62fdc8c99200a40704ec2a7413798863c2456d8137218228fa09bc24b240609240e786a9026d480e86088dca1ab1aa40ef81fb150e43528f0d19300212a0e6858a830e79477e5388a771c171af470551cda39a2b047fc86d70db248e48e9c141203608427fccd151ff2235a8e6c3a1073e48e422886d7239a19e28e8c14315822df41b2859904a2003a8e1c8f91d5e38de1bf8e36a3831b1c20685f8a37b077c17f51ab871e0e4491c519587420e7c91c514999ea050c46b51378d2e0fd45508f22a1ff2a8480150df800a194a84dc15105bd426602f8ec2a12f020c04283bc9a77003c69d509388e217e2839c26f05893fb674c850f134d3c0e781876b04fe0a1c1104f8b8b0e16245528df915913cbe23585dc9e170dc44d14efd810a020c1df4dd191da1eac4718b6f22921d7a051cb6f11461a5c0518dd09d6700dc01a85fe9d3f11a43ad4e7d8ad21a5c3ad4d078c2e0f9468382329c6f44ec82c43f587ea1a5c2ee4e3388ee3bf2705cd490ed137667598efc9b5f39d439f4d1f810602141df89a298c7311c1dc4b61a2c21d7a554c1c71b8526464f88cff1435255e3e18b6f1b9238dc579491798a6298a2f5c5130a3e274a074c0e9007512e62e485f8800f001c25c4205805217ac10291d082b305642a742ed8a1210241768e0a899f05cc26745eb836e00a22f3c325065e27320f4c1e91f15133e0b58110800b179c00244338cfe10ca12ec76d0ed236543599236848f49a453f421180be15220eac45718c506e632680050ba2185c0ea87330bd61cd41238377074a0e8c1c983a704222fcc12e8b610b362aa40dc42478466185c877859b0b3a091c26780111bce09343c3836502760dd2267c59b0b2e167426787871bce46ac0098d1e899f165c8b5859b0aee0dd409d815f02ba0d942a6825508ae0a5400b89570f7e0c1c18480d31322133c79785651a5e3bc2267c99122d6245c4708bdb1de2139c2678a3e932347e48ef49578aee26446eb8957199f46f448b8ccf11c62cf463b88e117b645ac8f084cf16e63de48fc42478b2e166c20e859d0aee406c0a1887f0a860f8c68f824703720da491681df06ae264478591bd199e255e5078a2312ae3cba667c917199e238c4748b3d116631dc2e385ff099f10242674d1f91be227c461803b1122235c46e8073007a43fc02c85c71bb12fce8d58ada96c31e740098ff5098a36bc69d8c5d05b6230c01f85c7165246cc90188de91730ddc1d283a704b91e763ce8aae84bb3fd42628daf1a7644447aa41d58e66396a0e9c59b027d05861d08fec800b08cc30b800503aa074c5b0825d09ba23540b090df117245cc0c38f5896c32d8486f8bf311730dbc45c4bf3a2e6061c91c41d399ea094c37984510cee074c6ae86fb027645cc9194b6189ba058446b425d86de0754002861704ba437c911845311720ddc8b98187002246c245cd0df2446114c29f907284bb097400286170e7e075411984dd02c217ac91284510de6227c0388073007600f487f425d846600140ea825d02c222e40e9921482c3050c5608adb0a9e474c8b984511aba058400748b98466137403a80730df619dc125921489bb114c1f186750926488a12ec6f311c22cc426e825c8de733d412981b908a219dc14e86fa89bb238c5b78bf915b5097612e845100ea426c33a425da446114c01f803b1122006c27b86b3249107560ea800514fe29e45398a7d0d56171c8cb90990c2e22bc46588e3212d08c65f9876a83ab) (q (ReplayFast.packedGroup 6 0x165c46d81d321de25963718ccb0b2e239e0c1817f21c6153a44fc61722d61cf2127c24f000a1b5438a88db0cfe185c8b58e1e88670e9468a8072849f39ac00288e706de1b5430b8b010aee166c2ce8597086645ac39e88e311d223844758b9316de20a44598bdb113a3a644b292591506093c44f8891005e223442288df081230f41908059200616fc7c885ff09660b5c0d191ec92cb259402f4b018daa2afe4b290989507114c88348e7800a1b5430b8abf11b62a0c4708bdb0ef61b541d283a7086614644734abf8daa185c7af88e31602345472d867704a243bc2cd859d24b2004c55f4b01874a0e9c3ba84332422396c5f98abfa42a2da24b2c24b0ced239e1d388db0ef2074c2bb91d9001e3c6c262908f11b9236e2cb877891af0e9c8bb8013001e237246ac0eb0075205e00b845684fb22cc6cb86b719da09f438343ed81660fb2401cb8d21e51f665178321141109ae13590988ca325f41a48f8c818b0c446374005818a001432844978d26112e2b4875a87b73ff452142499ffa2942062c3db000a03145358a730b7e29fc30b90df0a321cf447188a31a0e125c53f8a6b14e616fc28c873d11c62dbc8608a4711c22f6c47488b3172615dc4c78951138e0d9c508824914aa324461e8dfd1f2212cc0ef80d320063e9c3c981ef144a0ce41c68304849329ac2df8a7f0a321cf447188a3206223a445987c316de2e4c2bb8951138e14bc2ca85991eb209e41c782491cbe29e48f19003195e0fa47d381c1102e218c225424984921b648e88d1511a9178e04c80be892f185c062800514d60f6c2bb90df14fe146439e88e314e616fc3c588e117b623a4459882916de2e4c4c78951138e125c50892092006178c52a8c91187a3e4486584b323d9178e6298a790b2a16647ac82bb0db2413c92a44978c2e29fc28c873d11c61cdc3848a4687b739ac062800514d60f6c47c8c5314f2178c84c869f24222fe424b45e3948e2fe42f1867f1e45178e6298a791e12125e56d88d5210e10ca225c2410cce19ac35f844687b7031453f861717261cf439f92090e6e45ba1acc83505dd0a1e2538a1483af021c04185bc818b001406281d7050e477c53442878c2e001437e90df018a075c143835922b636948af435986b229b491384d286b3376c10a8d0d06b214242048dfd0e7a034c01988e311d2238447688a316de028c42f88b316622f6c3d58b2320060fd425f88d317861db47c88ae303be0ddc0b88a1f060a2de40348aa5061228c44128ac90ebe053c0f143599c16293a143c1d7018a437c002861706b2456c14343598c2e0d64536851909a50d6630b91af0ed21db45ea86a90d7a1b241bb89bb1306251428c873d11c623a44758b9316de22cc44e90031f4e1f040b28385188e0e0450f85bb14620ce44be849918520d240ef81ff007a2f0c083866d0bd2125a143d1af0ed1075e2258617018a29c40028a690b7e34344e1898b129a0a1c0eb8907120a22944418cf716de341c818824917f20d64529916b1f5630f47c886c9096637e480187b90f6a1e643e081a102ca235c5f98ca315b50d6630b8287089629c40028a690b7e075c4838cf7114a341c124835923a2235c401856286b3112c0eb890516de2fe41ac86d70db2259491c435986ee437c00282870896075c4828b6f0c2e29c453485bf120e33dc4528d0704922fe43ec88d702862b6c7698b7d236212948d582bb209e3b920ebc44b050e031400287690eda1aa41bb856302862b048e8901b1946017c5f983db030a1cdc0eb852b06b1158e68a8ff911ae1a7c5a1845300be408a225c0050896031430b85190e7a2384598876d06ee298c3b486c90d52238c5b7897b136624f45fc8bd517b620a45c9836f140e158c5258e6b187a28b42f18729064239343ae45639a2a47442b1888c8897185c8d7844a900748cc388814108651f661298af91be619dc228805d0cfe42645808599037604548bc424988a6092409d85710a99112e1b78287018a001486f82150dfa185c3b4876d0516146439e88e311d2238447588ed17262dbc4598bdb113a1eac74c8bf907b6112c7358803128228245269237145e400c75e8dfb1f4e0b94190838115921f6492b882108fa40dc7d748038ed21db45b78e9911460a2c2df8b231d662f5480185e39f4e1f041c081711bfa28a2225c7690d521db41bb8b6f17f234548e8844b1122158e2298f09216217a2225c76d06ee47443b486a916de2fe474c88a31a2a0a2c30b85bf16463acc5ea900306b239ac1bb8fa70f820e141c08a1311b631ac2768f0887eb021c04089ab081210ea1edc2331f3a408c5a1435989aa2b3c7358c00850f196406280050c2e14bc143894d1316270c5388a69148a16fc686836f141e0d6444089050ed21db43548377148a143402b908f0cfe294c8e88ff886b30fcc2df88a316de2c0c1fa9003227607043da87b910c63b6c225886f059a1e6420183da850f196406280050dfa185c14389b71282298c51f85130e7a238c47488e111462cf45b7885f1662400c89d87690eda0a2c1ac87b511821b3423e847511cd0d66818872507dd0a1e30b8287147a144c68588e311c22dbc5988bdb0ed21db435483771a2a423c52591d1111a114c8278674850f16fc30b8f5f11c623a447088eb1726228c5b780a311662cc444e8b23097e3acc5ea876d1fda) (ReplayFast.packedGroup 6 0x382e2df83f31a0d36be31589f09b4b292c5018a2913da403c5274d77942227ec0cd89e2975728445238a3713c60fcc25180b9032e2eaa683cfc9098133b651f92191689246e48d8f30800f07040034ceb801e223262bcc57234a48d47fe9160999f15242a2840f2345315e4c2875b18ae23ec533908314c932f653386b314d532be8ed86ab14f1320e6418a40992300448c44c83915a28e262bd1a500ae0f6a614c3f3148d1b3e00786ce9803299c5329161149638d44264bf5836600f25d1cf5323d52d0690d8ddb168229ac5258b7922ae35da5a0c3f316822e8c527922f19d52e8e34286bd17ea2e8c47c91f90eb52d068a28b411c4d2e466ed87cb115e22cc45189090ed646fc1f98e26822f045c5084b79a2b629aa571ca410d7a291a55fc4ff14852ac61868a0e87db130c05d83ec950f0e6c1ce92389507159462b49a59dde294a464c2a70d6e269245cca31062e287a389ca1513fa31244e7471188ce3cba2b1c07900ee1bda294c6931579134e91a91f92432232491741b98b8e38a20d5c1790306048a044c00f002240f44464005800a02240d58a7109a615dc2cb8dad0e66294c8b58563148a423c2b2913d0371134e00280890356193488084d30a521c4436a869d117114a604481ab000a074c269c0050e2a1c4c29484d31173418c90886772472094c35045298e2a2fdc26941ab8112193402480050c2e06ac2bb859b0b3a165c28c87330a521cf44708bdb1172134c0dc8afd102e0dbc735815d02be333c1ab812491731a742b191e100263c6c00784c511ba11fe2538c3c835702240d580052202193430b847f1506134c388c1b90e2235ac3bf836f11712a0e30b80050112193488081ab08fe074c269c715037111fe36a869d20c6484433b8bf704a6134c350920d1e36003c2628ff50e7a21c4017888b108a237420481eb063223a447084a71db222cc55a8bdb189e05cc26586010e4e172c8168e4b08fe1f12350c3a7158201c2269cadd199506ae00284d3035606e2269c6a115fa04ec10841ab8daa1a7455f4089800a06ac0448dad09a61e1c6f344d3811200140d58dad0ac609e42cb857706de28d45348a770d0a29c430b8a0f0eba3f0447c88a5110633dc80884d313f1158e8c987151bcd093e6d686e3074a158c2a0925883570014127800521de022400283a5074e48e40d581d282b3114444f8159156109ae228826a8357001404483a5074e48e45388a690e2a06ac5228bf709b629da48bc36f141d06ae38a800501120e941d392390dc20ddc8808a2314d229c40d58a77122e294c54182c90e6e283a541c3a5074e48e438a81ab14ee11b41bb9101236a1a142df85511b92311447c88ff096220ac41b87ab06de2a0a48bc46d144629c40028617122e15446e488f911fe229441588370f5626d41f4836f141e0b24541ca351446270c4a68a0f151e2acc79883b905b2024c0b38ae0922f2b6c2a2840f172106ae22892110355227e5a18bf689a7294c4e1898b129a185c10a916b081234741f48c4f1786139c35f84b30b8a0e2e571838a849f0e4c8774089800a02243c38a83049e376c30b889f09a6298c525850907261cf44708bdb11d222cc4d9893d0f0e347420486a90d7e17fc3bf90ed0aee245c50d44d3913e001404487871506185c26949179bfa3e44571489f800a02243c3824f14ca185c5418a4f0a0a1cf447488b314da47743548ce287eb0fd44db481787463b3c690408986de0222367c0110026223209bc6a91065022600281371506093c6ed861722d602242bb859b0b3a1b3c8b5873d11d622742bb8e9911c22f6c47488b311c620a45b78b93122e3acc269893d145a292c5038f910812313c190875d0bfe12cc34590cb23d9134e8b584d28d9f1cf45368a4f1bfa034c5bc83a31a41022630b8005026e2a0c8b5873d049e022447488b311c62dbc00281371506093c6ed8617122e39d45258cb30f95022639e88ed0f56238455a88e91166238c5b788a314ca29b45058a31149e477419086a920061dfc419837716f21604044413786de00143678597049e185c40b8a810e7a238c44f873d11c62dbc6298136913f48bc5b44817800a1b3c3ba85970b3a166c2bb8713049e227c475889d11c22f6c47488b311c62dbc6ed80050c2e194c8b58e99102e2de448b8a87127a292c50d87cb08123e446fe86bf15c617fa543c617150e36ba5fccae10bfd2de6475889d1d3223845ed88e91166238c5b78b931bb629945368983128a287c527840920063e4462785ff096647ba40bd18b18d6406c1b28c5d00be0a542a68817166d1b3e1b780050e2620cc1278617150e1cfc47186cf16d248bc6d791608d9f001430b871310662a1c39f88e1156a23a445988e316de2de456d824f1bb615242a28141081e2e443678daf127a26cc4bd8a63145a292c5038a1b0f9642ac3af875d1bf21b0435f87c10ad21a2c3da46cf8ca608546ed86fd0eca185c5328a6d141626ec4a28a310a320c8439e88e311d223b44518b6f10be22cc3d5903120062dcc527856b23ba10243da8ac90bfe2304410828903c61b3c7cc8d169723438c278883321112de63898551000a20cc1b78617150e34d2044cddb14ca29b450589bb130625145188a1f077240c479881f101112d865318a3d211e292a580c6a90dc61314008800f00263c6c8ee888c9507))) (q (ReplayFast.packedGroup 6 0x222631190cc8d4f041c62e8dcb1fe917de07084e48973102c25c456782760d9226dc2c9061617dc26d43ed8b3a118a16ac2c90f9d092639682488327159c0c985b6854f13ec4a388891de10966153870684930b541248a09140628044ff8a07141a3ff4508825908661a9c47b8f5484b3282450686190aca13ec4b1899b1416471462c8d7104b1092616a83ed049123de1d38cea87db0b541f688f70d4e2f1247bca6714ca38f447d8d9711ed2f165e28ceb0d9e10ce2198143215d33ae0a092330d412f161d29177074e004c67548f79a92298a1f6c2d507da23dc5269219168a29ba47bc8f70d1a2f1481046a180ee167466286a099db0e941d382da978b22946db48f794a2159447b88f91afa1d8c53a867f0d4e2f1467680890dda41ba676c0770b3a05045609233003633162299200978b0e941d3808887db28fc5138a3d07da290a219c6ed04a210cc229867c8d4f166c84084510dd62abc2a78c430d4e0d8c33c48d7874a235a1f6c6190d1a16fc51c896f134e24c455688c911f2229467b90110dea27ac0e08cc5142a0d043df81df178909261f691e70aca09245319157197a36c2124c249149a33b453742499aaa09221f6ca73148e263c4e38f0f229a29ac53e85650d1a18643b188f9114a21e46b483ed0de935265338def14c9336e62186a6998b33dc41b82c921561f3c25884b3133a1e642fc86b50f89247e2b2891e9903406c5f680aa975b0c045d68306962b0b241be830b09b63924178876b1716027c748491f8ebe23e447bc8791901227e3b6876906ee1aa468a44db85920df41858e4c85ab45b458a84db0aee23dc16a91f914722934525875f11e62cc470b8a4f17ee19fc02b42d5811645b426d8b1511ee12342bb82d5113e04ec418ce5b0a990b566ed883105aa28fa418cdb310622b8c5208d49194923de2bb8a73148e29544188a6a89b72c545a088f71472293452584db149d23de8b68b15168246146ed808b22fa331416aca63243229b427d875f0d0a23e447e8a8319b623dc452889d05aa177c215891e998b36cc8be84a717221d7c47c921b10f233125c8c551245e151435e843f15e12d062289203113d2c568b68b150b4e328c0c08185030e396c1b2901b0a9a0dd40af80ab22dd2c568b6808b22b22c545c89179073e462455c918b168247e45268a291496293c4f6875f0d0a187c6c94b41a2fa2d04531921913e613ec3af81c711f2229443c8f04968336cc30e8b409b67455c8b08db314c9463e3e68cd6a2fb28fc51e8ae3148232944ab8904a2f343840838c5d1e360c1c5f8858319692e468ac8a73148e29547ac8f0f14d615941cf91890b7e2ae453c8e5f0ebe23dc8c58c4511f20b544fd88a51c692c568ac916d011645e48be918917222c548fc8a4d149636845274b91947228fc5138a3d142a2b8c1be861d17212c562538b150592287450f8bf1205946268c9869f24452c566ed87cd10de23cc482875d23ee1a1458a517da1c20b6c78d8ff517e22faa8bcd16d14e6291c7ac8a6b230a2cfe8bc8056920728dc512830b059229ac53989fb167e240c8bcc67f232545be8b78457003209528b7c45304a601c28b6c08b24c21e0c0e9916d0aee167400784c521c2004c0088f1b111a4854477516d8f0649843be8bef22ee0e9c6ed800f21c2004c78d8059111a230c90a84a70d0a31128afc24914950f6e1ed8a46a20347cc5164a878f0e457c0e98dad150e44028afc7870efa074c5434213847a08e41478212a2930ea48835017867e405a2fbc5f720d545163278f2e988328b462089d8a27b12943904b1b87362c6a870c00f00264382883c78322031b8c3bd50ff897a0b62870c01111b93a8e185807d05b2070475150df8d56290286ac69d22e542fe05d8567098542ce05d84c28f6f1b143db42ed8c4e0bb2750c4fb1d4116ce34085b28453146c114508f8b32463a7abc3a91ead2e7628f8b9c962f18fc58b4acd830e2b32844c61d23b932be37e8caea10f0bc407180e121c106fe30f81be81b7306406d4f5b8a3e3d6a841c76524d517de01a85f69d43129c750505d8c6a0fc248dc30b123524460128910919318644644ba386622e8a13ec61904f93d5e3788f56973b18fc5ce4b178a3e2c5a566c07720b919c63388acc938b167c4e250638c3612fa7c0c5671f010226009808882b3166c0ac400d8a2a003282cc5131999413e2e390be8c5b18b485949478a22251a63cc55318f138561058e1488671bb42194caf8be232ba0d8c5cb036141360c391d89ddf12a482649238a06248a70ec20b1c3938ce1d78eee88b7116c7194a8f85a62a3a81ec49122f908fe03d823e87871cdc1e1401d84ee00720f6cac90f6a2a940f687928b0b16140c785b683db1adc0f685faa0731adc87285faa06f1ad4552476f86fe1b243b7502d8b06385a811c2b10775403e34e8bf69ff329bc7cc8a6c9fdb3e645184bab975629f27e4ca67141a277c0cd89f69aef35dc5354f998d020ba2244c723091212927c4c197100525963bc877d03a625927aec9c904753d4e20d8b28990b12cc6424f2f86aa1d62777cee5062a2732006c32300193b96185830f13a1001e1ea80069da740e455648e791ce332a73ac9a10e4a36f21edc3db147939363e78eae9c973e247574e3f9b4228c271ac61f1b852f1e5e38c1a9c532744713c0b91991) (q (ReplayFast.packedGroup 6 0x3076247848b0c19306e30784930c21305e20c803d0c21301627e8dcc97ef1aa41714bc7868213725d5c5c70ccd2e460098011001e006c71e88c2925728a450989d1094e24aa5bed22914d9159e2b3923c96a7305c5a94b5b9496298c50d91ff13e113362668a6496a736bc5314b059ce6494c1be917e953f40ac7114965955a29ba143c287142d24768af8a4c9207276c4ef8ffd13b1239e8808a2e91b728948fa8a1c87bb0b241858bd2849309240a08ac1246601c2124c07700f2331202bc24900ae165c1ee878312c90f762cb8a9f10061d2446d877d074a0e8c57583dd11cd200e03c8add074e33ac2b147e5891e30fa1eec48f07b91d865048a110ec2281a328d0e11a76224c7aa819b0d9d17a64a2898313762b2a18ac93d12f626cc565430f807e00ec27b42b7861e340202bce6b00ad076e07883431ae23ae208fc4530bd21b64858405780ae047c124808b0e621cb415b8651230a1f9418a852503b51f966848fcc8ca31f942bb85950b3224744818f58856f1cb402b811f0492364c15b8651144e2df451746518e621cb404586fb11f221e463b86510e62022c49889a712de3f344e98c1707be3faa328c56510062c1215bc2490fca16542cc82b70ca217a4008800f0ea235a215bc39f1e51076e02b81db0e5a2d020edc1db06fa0adc50489e5022e282c0f5862b0ed633e464642b78aca200c4ed89cb056e27725a0ca1313a227a451689ff167f0b240cd4b158aca200a571c7290019279e3428a0a925f03e462e41db8aca27f440189ce80af047c0ed8a470e5a29ac53980570cfe461412487e523262fdc2cc8f5883b70dbc0ed46fb8ebe1d74917868522c10f768d1854e83b70f74396811f049224bc0ed852501160c545138a3d14822854629837d05920c2c7bf43159bb60c5451783c714390c566ed831516fa0f1e164837d06162d6c5b7882910de43fc3af4315943639cc02b41db83b628fc5178a1d13b61bec50441db878e289c52089d3142a0c540ed43c7928e047c10a86fd078e0922497c2490fca15dc2ca8599123b279c4978a2f243224724f3ca27142a43841be91930cfe386a497c565123a28b459f82da923b1d7c4798b3117d21db47fa83771e511f968c48b40878f135c2b28d310fca24b44b589a3142628b44ff8e490c3a26b471483c70d3221e43b68bd523323e9a3f2c4ed0b7e1f9430e89ad226e1a64401899b12c624946a389fc90072f1c3af47e5939a24744c9895b139e1d7c7c28b1489db286c4ec86fb140d0f76396811f04920d0426e89e7011613b45a083dd147e28bc53189db14da2f1c6be43dd84922d4c069811f068213742768b410116279c39683dd1262269c5138a3d14822b8c4e98947032e1a144ab831f0c3a2e4482187e5115e200c3438d3f093e31f449788d287bb09245a980d3023e0d0426e873109da2d044f3872d128e0f725a9c4ed06822d4c27b90e3060207ec2a783a1022a050c8c644ed86821374276865096832d048ac8cca89db0d0426e84ec87bb0f745beca2d0aca38fa1eec565160a1d7c47c88790fce306c1ee8da1140d2c164ee8da113b1279e1a083fd1b65251e286851b13a51f8e2b28a268df70b2449b4315944e274c18a8a148de7289c1028a00823f047c39683db1bb6461c5828c5723b63fe2276c5950b3213b40838b528ce343ac52146518b2a1664008908e89bb0e7c60e4253a35a234a11dca331fda28b2102c30b18dd077605c87e283b70df47c441cf943e284c510894713cd05863d3854e823f0dbc39683db023e1cb41248bab09ba073c7c6875103b616542cc8011047619fc66d865102c247aa0edc249040a1bcc0ed81dd1886333a102ccdb0a9215140a084510ce2332a0edc253040a33d433b82ff08a20a7c37d41cf84921cb45d5811f0aca47440a18b7d0ea239348a981db0aee073a5d5c72d023e09245d58d55180a19fc66d865117ea16542cc922d04ea07725fac4f1081e1512328d1530ca2333a5d5c72d09b919462bb8dca847745cc92d42139cb62b6a0edc2491cb6333a0e7cd3104b9047e39685650492047c02384dd03b6073c27c87510e9a084c11d867f19b6333c2bb8dcb175629aa11dc253002a1bcc67a867717ea114437d82930475084e32881fb073e09b20e7c0150492301466d81cf199e16542cc841b1cc1073e12983410ca207ec0b081cf0b2a3b0a0edcf8d1aaa47440a18b7d0ea21d3472681db0425393607b839f0742041c18144dd88a6137466d854d0276388e13b83749aab3e348e8814316fa106c27884f50b3231747339172823f1cb4124852506aa047c6aa83fd180a19fc66d8ccf0aee372c539805714d5372e79188f316620972602c25319ea19dc228840f0df60a7c92d84f087fb03c4602411f88a6137466d8f090a9a3db443f8c1f023e13bc1fe893a9aab35547c64db38a4a3c9c75c839f211d09ce13981dc9b273c9c07883431d7216540b0908a9ae304541814d69807600f41814d5581d6050c27a8b7d0835092673582489a930c540734d4786fa1dac5c58e4917d21b247c58aa500d223fc56488250f5606548114c9b917e1ee2641d0f719352c165338b0514c516ce5138a3d1486291c52085b313d52f762538bdc98b310cc008917719d50f6e1ed8a3e89bb114c6a384dd207e47241fd4bc5947e320c5214947855a388a124c36f0491) (ReplayFast.packedGroup 6 0x438416d86cf1a76006c01f84a30f62230c34088b1201a371208ec0250b66166c02b8207023a20c600b800f0eaf10cc3e34207802245dc3788206823b1cb401285b30b2e486c07f859b0aee015c56086f1074a10cc039860d0ef60ffc1f0860f0e62077c10080491062047457a808b1472285471c89d2823b04ec43f811d205e1d5a57acc19130a022c3ae88f910562d046204ac1802600f22d9c02500ae201c10985b3047600443a38bb4957313b4516423b80ae190c1098057004a201c11d8013043a4384367801b0d521b9446189a98b823e6211dc057047601d2403c3a5018d16ce396873112a6004402b80250dde183420b80ff183607f43c08377100e30742d98bb48eaf1d5c08d411d827621fc0cf811c8b6730644c2804901161d243a58545019e15442d984cd0eb623e445288370ce22d0488e4953804a015c01e841307f6031c00944138dde104c30648d1803a1c723e3ce5b03a90ba641b820484e701dc7f840a798560042012ce6b014e015c012864704d209cc00c8c2b002205040c392331cb632a2139c057014e009432382690e6209cc3698edf1802357409d8ac105d1159e50b828709bd0ba61fd88d11ba909ce02b80a7004a09cc03b895284e7191c13483fb04e600f400783ad17b109ce3238269002e2bd2134c491092a1832012c025014e15dc02b873104d21cb4174874f04e605040c3895d24661f1a139c057014e009439882690e5a0ba4325827324810ba617480770282061c91986f9040d0ba61fd8011248209342b3426980ae1cc401280a71352185c325864304d22e541748141157201c42298f6d19b619d4119860512750ba6007801305d109a602b89a90c86029c3518233159a015c32580490e62009405385a7233e09a42758ff709de050c055874f183e057c09180d084d3015c01280a71fd209a45ec807307c6150c1b24b959cce009a174c2db043a34ec00d86a9011243f2134c2e904d12bd62d38ff7187d26a601280a700ae26a457a85a7187e0fec8e88ff695eb26a402b8731014e0504560cab9007a114c72d8f6c957306140c38c8093530094053805718fa26a403b8ca3075a0fec5ec8ff69353015c01280a7233e254e0a081871fe1234637482510cfa2f64229803e8f8f1f1c66e429385260a3c30747c791f223cc4528b312106291c53e8a79116229aa1d6c2950532183a012c057014e1254248860d0c963a9c2ca924308da01ec03c87310f8e201c10483ad00491f1e02b80a709221254753860d091a23442ca807b00f21a8c11980db172a396c5f946719496286c4a989d88b6731bc50640258a5e06dc1b2813b183226143ae88f3166223e4452837504ae16cc6ca89a9004a2aac55c8c290f8d00963ae88fb117a365c47c88a50ce22bd47048fbd0ade15b48bd80251bb21f1a4d4c75d11e62cc44d48ac1155516ce60c85b2935330644d44c6f948645944c4ca6713be00344fb48f59312290a2d9c8f50b652d064528b40988328f46628c409803092c34f867691eb23d45558b4187e61f1a57ac8f51b2a1c1c8bd8af324a629e2560cd951572291c787914b1b792ae63b3908295573bdc53549a98ce223d46ca8da51c122d148bd48f59352284447a8a0693532aac47a8a7d146e26a44fd48f58ed6241447a91b6955728b45358a1b155627c24d4c68d13512aae856876a90b3084c03a480788a21b9c57c45d7993e1d7a053c0a706be44521fdcc3f022a2bac30742e9853e1be2134c29b0c29029e02b80a70c8e0ba45ff8269185600440a08ab885d3029c56080570c8e0ba403d86dd18361834209807503fa06dc1b2813b1cd6191c8398df50e62388a174c0570c8e09a400c8c2b002205041b281b710b109a656080570c8e396c134403d807a00fc30842698a8a15240a08c3f07c200fa11dc3fb01b7104c55540a79cd6015c0538e5b01b5073e0098011061d036e56d85450a92036c20b8ccb091e468c656830e81b72b6c2a487310276050406d923d24823fdc278874d18f9036e2a4813b02822b6c784830f247a4902053ce5b168201e455c813b033e1cc443f8ac10e5a015c6378ccb0a8a036c4c28075091630743948af519761d341748049014d036e3968057168231bc8c38c01130a332c56d8075039e122c2a3813b1aba48f437d826911e607f41048b3101b6420c11d876707e616ca0e7d1871802261402b8af5197630640e7823b1e3e0b243ae88f901b622943e785c10bae3bec520423b930a30640e78c010ce208ec1f9837d100e1daa665c07b00f219b42a241cf942e160c0e74cc5940e0b2450d4cbb841232b46ff82ff091e32ea637cadb0dce3c2468a80749683396c3989159157204ec0cf8ac101161cb402b8b410a8a26148c3919f18021d7447c923d114a490491d83e118fa31bc3a6874f0092487c88682e9247e133263ec6110c1a0a7437c4c6f8c9608043084b4195821cb402b82491e122d02133cf9f04cd2d0690d841904ce1ba400890e11e361b3c6a6801a93131ab452042078c1e081c0db924d1ba90ba617484cd1682290c3568a46899b28c44c484cc968335dc3568fc885d319c45a08989099a486c6bb8fc91b4a0ba42538beb18de3f1c4834c6f949629ac8ab8a1b1b16276262bc3411c0108ee5168a310b8208ea174ca15143e286c2e082e8987f18444e4860c982f192c20c8af5182d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15dc02a872f000a057c91c827904ea1ccc529916b0e6e09aa13ac6e30f0e0af489e426b946a29c4534861d199e102453b85c71386262c4a68a0f0eba3f0447c88f307d222944418cf720223ea46e18c3d09ce17fc35f81a309660e2a0afc0fb0e5e165c8b5859d0b3615dc02a815f0f0e0e4c6f3877b098a3c6c35484090c4e3ea4634415f82be3ec43998737027603ec02a872f000a16742cd826b05ca205c3538771048b12941228d5c84d703ec02a872f000a165c8b5859d0b362a243a088e311d22dbc4598267094a35741fc8c1f057243720afc73302bd084657e923d0bdd057e397873701f60154002859b0b3a057c17288170d4e1dc4252821100ba091615c824482bf165c397873701f60154002916b0b361674544874111d222cc133815f09aa14ac252821100ba091481782b9057e31746eb42118b363574352813b0e3a1c642a6877508ae0d941468c1e82bf01542cb859b0b3a1cbc07d916b0e6e2a243a088e91166099c00284a502be35741088245057e0d5a133c6e316021b3c30d84c4842312946ae821100920afc12286e300222b92122ce230e3908468b58a890e82238c5b78211143e314c50d4211894a35741088797057e3d741224211894a45ac544874111d222cc4718ddb160209145ad8d430421091615f823d04ea1c72108ca6d149e47fc4fa41d58752405a07dc73301f503fe461801b11be22b444840db94ee29ec34180da81f71cbc02a8a850b2e45ac4c28e1f01b7294c53b8a7b109e29c202ac05501b61b942cb880704d62b7410e40db8e66036c02a86db0e5e165c40388bb15ba087420b84f709e2148c6dc87a701f6152410880150aa209dc1b786170c92473c57940db80aa07542cb872f100e03fc12286ef1ad619c437780db15f6099a122c59704671cbc6e941d58e5e01542cb81d51ba61bbc30284f70ce23172114c31b0e81081e3178a6883ab1bc4063877907361e3a02ac0550dca10cc058826b213a0e9c10e40b18b36167410e40558e5e02c430b80550c8219240ea88bb21de46d42a8836f15e645ac6c140db81b6004a0eac0b100aa190430b872f0b361674114916b03aa154402f853f040e08cc6d6800f0d9e30244614233874a1502103c6db209a307c5bb824505721c5415082330c120f8a0eac59d0b3608a402a86db040e08740ea8072840f015405886db209a307c5bb87170e2a081c2a183e11fbe0d92103c23307c61534304813b1ca2357202ac73301621a8c397805522d631f410385511ba61aa437787a31ad632ac0a082292375081e397916b00aa201c05886170a8a152456d843f0282374c35486ef0452081c4614c7d80aa201c39780db002619c611783ec80ab1ccc02a44d1990a3e9a02ac0b10e5e195c10a916b0b3a166c11485770c2e13446d68c1f0d4e1b3c0078f1b0036230c4388845005e128c02a8d050b821a0439e88e311d2238447587371146365c55a889d1eaa1c4438787051ee216ec02c8311039238c435790fb158d134639783a51d1208be735878e81ff201c1fc8f9d190102c63978c7d100e22ec05886db0ef21e043c383a71baa104c117873301fd08be60e854481ff37548b583770aa215c402f819f04ee005407f860f09a21cdc04881fd1bae2a3c579874111c623845b78ab50ce218cc6e4822e95e729dc53489f9199e17046e48637194623e213bc0750286153c241848b0c26083415f82770e3902c663e88bb0e6602c245dc80705ca20cc1d186ef23a61a9a103c6cf24722bcc45d873c81631cbc8b58c7d19ea0d9c63e872f22d633d41c98dd30dde35ac3548985100e475c2a48141040e004c91c86cf1eaa18cc00d924f01611e8e4c28a7b14d218bc3d14cf58e5e374c3778d6b0d52201c3c783ed040e3fd400992390d9e0b6c54a88c31977255c4714c7d8b3616743998cbb0db631f46ea87870eea1cdc675c3ad05260d9409d8e2319b7129438e4ccf94ee1a1453448d180be0ae425288d0999708048384cbb8b3a166c3978e6b19760b94353878f185532ee397916b0b361674103878f18fa1bc460f800f1ced32a66828a76994722945c985df22e2071c5074c818826480263ecde51ba931be0cb89d895d31b6c5744c418b824252615c3a91d1130a61d48780983f166c2ce801297b31d8c164830b1f052e5645286f48d431a842198f551683166c375826a95cb003c00980388d4301e43504ac1946628c43418a33146228bc4278a288d471a8c119495387320cf418042138c8e084a495c6e9206520c620c8c3e8eaf080c1a0875595ca38022d9c92b144d08ee374867c823b009408e81d38282167488a411d804a015c08e86470f0649840e982138db6375208ec02500ae16cc08e82e50eaa08ec00b82130b361d5c3534755874637fc1048f0d0f7e183c3aa877a847700942d9811d07460b9402b88310476166c3538f110eaa3a22418c5b3023a0b94012805712a6166c35386f11b1d16ce01280570f0a0e4c8208e891dc600b42bb85970b363c6c8708011001e006c4618565099b35b447e889d1b4d047601280570b66165c2cd822910620472114c019002210643788e6c823b00942d9859701fe015c08e864b0092190c30b859b0aee2b041d284331d121d4c3aa8731019e498c2668b41144e27ac51e822913a52d0671e88f9114a20ac4588af59882281a560c013020e) (q (ReplayFast.packedGroup 6 0x17fc61e8f910d7e077c07d8264857f0a8439a859b0b3a091415086410dc60fec67542a186de0a8215eca451482464451e42b9802e001c3e342a1800e1ce2122c007023a091213ad00d192d09ae41b888305de3dbc7bc424586de0912133d1f91ad903ee2598729062e03ec8434265860e285212bc4a3148509162ce859b0b2e15dc00383a5048a1bc44e48a8122322f1406d8ac104ae0c8418391c70e82034c8fd4257950244645e280db158226541648a95238e238c47084a716de2f6c5be8fb322b9093e313863914dd09161d282338f1e1dea108c7970e7d07b674287408373266c7dc899682ff1a1453641618576373a07fc63513ed038e5478a89141d03761d490248153158c0bf8780813f2d2439f405f94e2171c3558aee80ab119c23085b4800f0154003872f08662d0402cc8f72471015602c80550e5e0014003805f0daa42645a0869f094a09aa02cc05900be0db202cc05f21320da400380dd00aa1cbc04f862701521aa43758c5911ee1a8462e80130d4e003c16d8059005e3d4c8b5873d11d2238442f88b3156a2f6c1fa8f1b114e3eac25c82ed0b022e62054c72f00be1e3c3bc409f800e015404f86eb11ee131204fc23300bf1cbc02f80ff000d017e003805f0e5e165c8b580550b3a166c04f86d5000a1e1c8768275227a3fd42628f1b0586189c204873d1a7623a40f588b317861ccc367409f80be1cbc2cb916b00aa16742cd8577013e189c39e88e911c2217c4598bdb01520fd406e8c1f001e004462e8f1b1f56211400d8bcf081237f46278f910d6a3fd439284b301c62fe206ec433000d02a6397859722d6027c02f8007075e16742cd85970aee10cc1c98c1f001e004478d8f550d4e00bc9278627003610246fe874301ba128c07188e111d63ea444e86b50d6e3dc47bd409f80aa16742cd80070866131202fc72f000e02a412780070b3602a436a80550e5e001402f859722d605841f2859d0b36165c2bb843318b22fcc60f84c51e3621c4422809f0d4d0586003859b00aa1cbc2cb916b083a16742bb893b0e6e058202fc57100be14fc5a184a50cf2099438e41618866316400784c51e360b6c7aa805910e2211401786270812303c19088e311d223845c9882911662f6c16b8c4f0e4a395c2ff826303461342054c72f000e02a407fc4331b5902a639b872f0b2e45ac02a80070b3a166c2cb85770866316460f800f098a3c6c16d8f5510e22114017801b0c4e10246fe8321181e016417584a31a0a23a447088eb012605442b488b317b63ea444e84df1f221ad42dd8725031e02a204fc6270e7a23845ed88e91166217c2048dfd1f22313c21b8fa9013e038c392847517f103ee1bd8ae0815344940f6400781f6015439780a914ee29c40038a8714f6128c35586230d0637bc46587c3037210fc2a285511afd001e07f84d70e5e02a402a8a7114ee03ec25d852f02c208442a8805f04ce1ccc5348ccf0c3a0dbc5118a3514e2171c4c5894d141e1d7c47c8a8f114a20ac16483dd05ae31144da8099000d084602a85450a922b6c5fa840f0282148c12b84f681ff1cbc054805501b603fc3978a8681ff02a4397805501b6294c53880fb01fe154402f826714460dbc51a8a770b8e270c4a68a0f0ebe0b241ee88f90f9e026441b8cf7096242ac79684090c3a42245e186bf15c103fe054872f146a015406d800514a629dc53885c71386262c07d85450a922b6c21f81410e661cdc5348ccf141e091430e875d24721a1c47c88fb08da1b843ce883719ee22f441981a10f9619ac51186c1048242ac77440a986de03fc8eb80a881ff02a407f805f0aa203ec02a816104ce146410842678746099a0b0c72f0f1e374c401877d07462c4457591d5091e13dc291816084ef126466140ff8152017c1b480fe84d709bc38e40ff8e5e45ac054805f0aa203fc13b83a304d509de07d826704d70dbc108426785ca20cc80d86e30dc20504353421195122dd207fc72f00aa12ec3c780ff06ee0e941d383a306de2b048b58a8904d626543a0803511c623a447088ed16de20a44598ab50f5645a484b8b7d07720b241028b9103e20b6472e814d031e024c2368ee081ff03ec3be40a981f601542a28549081e03fc1088bf509ee148c054817d04af0b1c3d3421181fe03ec2a2825704221e1c6bc42578e663e72108c0fb0a9204ec02a872f01fe001439b821101fe03ec2a282570a9205043368adb00aa099c1af827684cf1aa4370826700221b3c4578957118509de07d878081ff095c02a80fb0a8a103c2a480ff17ea13dc291817d18ba1e9c247883281ff03ec2a48e6900aa1cbc3c7825701f615142a48adb028219b407f8011091e0d7c3bf426b932a1d0447488e111662ad4798916884af03ec12b8e690a91095e12b80550e5e001407d85490e6e0916371807b0276091212bc72f0f1e03ec0afc3a50ef903ee2cd815f01f61cbc02a859d000a095c135923884af03ec02a872f000a166c0af84a500be15c42cb916b0b3a15dc12b8787058209d489e8723183e131478d800f00221aa457e888d0c4e10247d488e11925095e07d80550e5e00140af805f04ae15442cb916b04d616742cd85970aee307c2628f1b001e004416d86270812230c422802f10e21cf447088eb17263ea444e8fa70d7e1b042c287c084d7166c37188d082bf03ec2ce859b0b2e) (ReplayFast.packedGroup 6 0xe9c8bb8013061d08be3c090c50ef9079e0f5822682b3079c12280b1000e0564117805882b3079c12280b1043a0562117c451185e2aba10ec2e50746420412486a682b3079c058821d0dd605646e9421d843a0e9c003824515023fd400388d7072636d4676421d8162079c3c0877d0daa08ba0f3ce6b03cd03863dc87b50f320db40708ff283cf0914058800703ce0874511883307461df43c786e122b248e210ec007043a079c5228a7114ee171c2b289170ebe0b244d288f8843b08740038a8103ce294c522856514ee1cd45348d7d11f221e41488cc0843b001c54081e7148a15945078a350ebe23e443c8f2514a6129c85f882b0162099444b8585109220d44e1898b129a087436d88330f02288c547837705923cc413590c9219643942c08f1284cb001c3848a4483cf079c1728007048a02c441983a30efa1e3c37081d30d4d079e0038a8103ce47e450b8d631451079e0038a8104ca099c13d81e70aca0af41b78a88857b2dcc88241e7800e02c45138a15062e0af4160837706be289c16985ad03cd0d7e1b78a0085831b843c042bd800e09140e990e084f7290c5288a33144215941604267800e2a041338a3923f2285c5148a4f152a238c8338b6f140635f439a8a4a84cf02c410e86db0f02001c540826704f60af44de873503be2a2488288e311c22ad45b783770122446c2eb42bd857a18cc51642bd800e36d464f906706de27f213dc0071502087413d826781621b6c3c08377000e289c50a8317152a238455a82670db6001c4de81df1e621cd45004267800e0af2132c0071502099413386fd0c422a2c5178a1d214211c2133c00715021cf44718b6f06be099c527435f800e2a0439e88ed0f5623ac44e88e117b62ad447488b31b2e238c5b78b3d04ca1bf43c7835f08e20e2c5bf8461137648bc5188a1f1172484c1cd858507da0ddc83e907908661adc3e285e907d622fc5cc443389723e5464d8b9887db02c43be42658dfa08763c780b10ef21aa45da8007048a0fb410e8264873710341cd43f9840641c217cc03700660be44b9436d8f821e4c0708914843b003c10e86a906d90e6e2c08f78871700dc0198ed912e50996007826481ff0e2c53d80ff14cd0e2e4c68fd513f10db6008923905b643840098831003630dc251864511d234ec6cb901285db081c53d863314cd081e31c820685230fcc5344265a1c2004c00886cf118626a400d4245800e04740588007048a09941cd8a87018e1e0437691a084cb02c41d2877d0f021b8c3c7424584ca02c400383a5048a1b8c60a8c291c2628a45408a1723f2358a122c291074a10cc132807700f602c400382ed1c261df44e4878f1b360e94003826508660a441768e130d5202c440382451486159453a8a210a1e0db439a8a0d06220f221b6ca8514ce32ec39e424581620e94003826508660a44176877d0f1e384c35486211742143c68188e311d2238459e8b6f1b2e22cc55a8fbd06da0e2c9178735143e47143108e19000e48bc4c1894506220b2479282450b9244ec3ad8fa50a5109164a280070bf217ec1ff8b2901a60914178847b02ea481a1c5c00717420fe4681436d9a0623a46cb8621130a3262176ca81149e29445498b7104cd0a461d280b1000e201c2198265149a48645368e130dc62e0453742658162001c176826514e210cc1d2836d0521099605883a506da0e2c21984d705da001c540847504ca1884314856513ee119c5198b6906ce238c506874106220c2481d8a2088cf001c17684330716119c23a84d715020994310856520ce1cd4506426594de09945364475800e0e2c26b8a8104f511c65378cd914d9119e26b8a81130a2a1439e88e316de119c917876288cf1cf44718b6f08c235f453344618e7a0fe64718b6f19b10e2e05883a50866135c176800715020d7c1b6c6e30f010d7e51f8a43152632e4471431b862e2a32176c8070163001c08e80b081f7190c61f40b18b3a166c07d8011183e003c2cb8f1b000e15dc6d680b1242a1a9c262800721c213ec008800f020e0c6c16d8d050036001447786cf05da1cf43a08629062234ec7aa82c316710d5e36a901e8637131427d8a9505db23845ed847e858f3d545a38d3a816303ec6d680070b36167487085971e3613ec0088c1f001e00fc08387b1242a0b1c00d86db01610b1e007801118710b0627d8d6281f710cc07d42bf80661f7a15cc64b1255040e2b284a711c623844758b93167a2f6c44e8dfb19623de47eb8fb70b6a16dc2388102852329dc8cd8a4481f739ac07d4265986e238c4748b6f1166134c6b6424594ea48bc65440fb8b36001c12286e301f6015c88387830c8e0a4489e410382ce040c4aa41e79262269c4b78a4122c6289c51f8a010642303c72b88e311c223b45c9868b0d1220a45ed87ab1bf61e7c3de87b50fae20940f387cd09be0b34165840b0f25079e39484b3190a0b5c16c81bd03ce02fa07dc36f01f507b6313863314c503ee15f85970aee001c1d280fb03da294c33d8a7083db001c2cb8a810b36099415c81ec84cb280c51482c106422d2a0f6c007048a15dc2cb82bf074a03ec54086e3058e07b4882826515110b1e00385770b2e0afc1d290db01f50b068fc8b6884cb07fc59b40fb9502291449889a7147229048b18a27147e28043138dfd0812303c06988e911c222cc55a8bdb1f52))) (q (ReplayFast.packedGroup 6 0x21c4422802f237208de1908eae843b0ddc1be830711b106460c881e2834f006c91c82bd047103ee77f808992aa16da01fc5571a6900e63b5907f1219006e0d38f1b0022003c009803900360af401f84c50c4602247ac85830d662cec29f87ca8113004400780130072006c01f84c50946069c78d82bd000a26c42bc8923110622644b685b4807f00440078013034e00fc60b888a807f0044009800f046e237401f80891eb100fe39b8f550d4e0b240d38f1b00260044007803f01f6223401c801b020e00143d889b1043a12bc3e440898022004c007803f01f6069c78d8039003624fc6528011001e004c01c801b111a18bc25189091b2e022438242378022003c0098039003600fc07d888d0946069c78d84bb1d42169a0d3c1a70e9a0044009800f0c0a237401c801b057a16b402b89b10952154c6de85d6837f418444b41a78026003c0088c8a80731cbc2388ff5057a004c008800f108a00bc46e872d111a0fcc32886170c8e193c26280571a7616fc4d884a90072156c61a8dcd0982382c3428697034e21d4168821d160e21445f784cb0aee101c20188670a6900e60088013001e2374328864700ae26c4396888d098a11c47fa864f1a7600e47ac84a905b60c4c2df83f3057a004c008800f10e22114017855b046e30d42608e0b0d8e1a5c43a887b10f20b445988b0715b2204c47c8be9099644ec2c78403037d19460088013001e2374396888d07e611c47fa82bd023a26c425485ad098a16fc3988f550592156c68345ad8022004c007803f020e18422d3c11d110d033e164918e807311c47fa82bd0022004c0078039000a084c4d884c50e623d54164872f11ba12a42ad8e0b0bad00e608380130022003c01c85a3019e46e22d1c64f16a1033e7ac872f004a26c40678f1b0b16175c78d80110026003c46e84a908e23fd416482bd007e0fcc2a98d0711de1704262821d0c8e3b7a067c0110026003c39788dd004a26c42548d3b05a600e462e872d111a003444983530a4a033a238cc5d179616b42d3889305b6065c0078011002611c43028f1b18ba041c5858f55063e168c7ac46058a42322a2d1c30706ee2e345dd44718022004c00788dd0b460d0462e810716163d542d3889301720b6c18f847100ae0044009800f11ba26c42548d3b18ba041c5858f55057a24cc2ebc72d0d9d11c669d8f5511260044009800f11ba02e415e803f08e2223449987290ca116b63c188168b4f0d0c2d1c0130022003c6b442c786fa0c2c1648e4a857b13e40098011001e322c2818f1a84731d0411c82bd05b508e639e86170612004c008800f0072041c11c84c5152618a41638b4f111508e630b830900260044007803918ba041c2d1888b214a08e400d894f1eaa0c445b288d88b47004c008800f1d760c647aa8ba311b10af60098011001e1d0454a832b06420af446c459d8aca291a2cdc4a504e103ae07780eb014e00ea2cbc4a5052516062778185187d158e1f986370a22128c5cf88b0835f28ec71d8e7482df3344308403d95321054101864518360fe40d7803d1bfe05bc497454b8d6636a4549444388861afc3324543935e00144e345418b0615e4512800514310c6e18d85190e8914fe3928b128a57368c3e54529a0164082269c9cf13fa285428080b921a2047450c44d18aae292223dcf0f000a0f8623d83e11471123e52b868514b511fe50c837d145511ee1f08e0c88eb156c51342938526308a238c2910dba03ea233c11d1d01118680d8bec85d32fa41be82e9120d115e5f489fc86b329ac523835908ae29fa1dac68f0769115e2898b9318bd0d6643c8a4706b2115c2a584a9023a298222bc50d148d10ce0e386310d1a402a213c64b0ead106660e8456882306141f643f7977a2a641cb8aea87db168c00285a687d729ec5388ac514ed0f8625484a71491057648e8a54815f0c9c16680ae8197032c1a6852702ba04921e0c37d0ebe3abc47f882b106e1eac16b8c8920d50e4e41b8eae86db1cbc02b435f82d2059c1784359948e0fcc535430f8d3e25e438d42c78026324215ecc5d020e0b1a150c6ed185109967d98358848b1a2434587b8843b004c00780111185074e34983c083a31bc43bc41cf8592245a0acc8f91c79001e88588e2800b001c08e800481630f8420c4005800e0744522824501620014419821d14ee073c37086ef233901667a38426800b074412280b10542001415e8058800b0a842e881d1000e29142b28a2302b209140588265150e28d40e986e11c260ddc6ef8a8f0ebe23fc3d583b70546001459480d315650016187848b090a00142a7871d02762bf2132c1d10162001c6e982650dde4682132c0b11ba6091413286f6861f105c20a92390583050465541d1800e073c05881d10fca20ca15ec6eb201e374a0e8c007039e056405881d107261f9470941d182b202c415081d109e213e459480d3039e0af4709877d0dc21e3a15ec00706ee1cd40488a890e82238c4708b6f156a03142eb42918c8218320e8c1cf02b2091405880070926122c20b8411090a384c6e985450a9e0e4c0028c4307ee04ec1488afd0bde1c740e882c4852302c4003885884f728bc86789f284d71bcc50a41cf82b2091405881cf11ee074a133c1fd2001073e00781ce83a7056412280b1000e35ac0e981ce84cb056405882451ad6099473590c684cb) (q (ReplayFast.packedGroup 6 0x279c5034bfb93ba1a144ec4bf98f0e1b6c6714b3396662d722f2c5e502fa00522f2d20f02fa005a1dac7b5076a07242f2409981323e5a5eacbd50d8e42da5fac31105921fb2592c6c7164924061be82368b1f163c4804bf382e21db25f6c0b913512f8e2868e74970718f46e245918b222e0a082c5790ab6041410e4bcba20a238c5b7856d1d3e2d02565c0a320c62b2a5e2c6bb06fe1daa5e0ce45152d2b16397834303b614940788eb900ae2b1427a4bb5832e2e925d1cc4703312e7e2c48c470b6d2e662c491168cd719a433586b10d5e3e4a01dc03b026602aa5c8c41b182510a6210842909812e3653189a1147d0f4e01083d287270c2c1c948918b7e2242054c181015114461728f3c8637085418d44438b8e110a1cdc519178109ce27d839a832704f413941458a22064a09cc6e50ce901c609c8070826704cc038413d827a01c207bc0f700e1030e06180708287050c0384017802e051200ac015028903f600a80fc970f0eac08a4b8188ea28aa5bfc3a30cd92df654d873f0c5227da150c07b00ee0fb415044d389a6285a5b9c4a320892dc67358a2a96972d2c76b4aaf955e27f2231ca2b0952289a00dc4c508c6006a58dc78516362da459685a100352da63c28b1b0ef21df4375839d00352d6e1568b519c0a325a5a7c58b142e0df45144b4b8afa275a5a4c5191cad2d1e25384ff17092d0627f84a717f6441259bc4d70af22cdc8a84b3f9ed64232081c50511c2040c598840696772cdc53e4b3996d6220259bc00514b92ca669789228eff155c3bf4b13817e0b72588c4a90f9e44aa585c3530f0a0e6417f877d0ef6349424a89c89603208c0f1484f8626213a55ed2350ebd0e4e1c98f3087a714dc29a814907a62af2579c565174e0232044c58310ea2cf443c8b31170a225c6fd8df7080e0222575c2c9061a353a427c2c91a9d0096012800514ba155c3af88f910f21cb4397883114850096396872f14fa290c012884e92fb395475741db868614947628a9d03b625f457541db8a4a2a7420b8ec5030e076a577c3fb183609a417e8f1495d73fdc2778dfe95cb061c1fd4adb8aa60fcc31b8c32958b3b141d08f72958344b47774ab38d42184a244cca70911253e4a789cf13fa0c7c5094aaf93fe0df450845418a82285a546c72f02392a2e72f875c9157149407788aa950f28dc65089fa8ac7291c53c8a7d13c629ac2b189fa943f105430641d18efa2ed40e88681874e003a13ac63d055a1a0413a8fc4909f38ec42749b58a1a36f21e0c2c9063a0f024d8c31d155a10cc47c49a99c76447a4d2cba71bc5235e4a38c490982235c4ec49958d2a415a09fc59f027d26365138c4913a125e671d8be292db1a0c20149578dd61bb4007486b941a21ac50348b18aa63bbc41888b113b124fe49f8a4090ef21dc3ce494f9c663b944ff493f93ba296c7778a0a927710248138c4e926735ec1a183a3060224be0c28ece925715f451d491d94ae12a451e49179432295c4f78a0513ae2cfc51d400d801a280a055c0ab00e103ce7908a06807703cc01d49159fba295a484c29d051e1c6a47bc78519c521ae4588a0088b711dc120881d10d601a42c7845a91df20fc0788d251c29237e4fa868513e1237645c877a91b339ac74248d787e6274a0b7c16f0c191ea63d4879c91a32cb45c38de1001d233e5018e8d0b06230e0028a10917f0b1438e431b8c7e0c6a45dc63d219d22e624a83ec915b0ddc3bd48a78922224e0c2800e8eab080c32487548db30cfc80246d79a4e41d2060c1110226024c06041798dae1b64007417782f205dc18348918c321ad48498704911b1b9c72c488b8ef21dec6f38187001d221e19c8bbe90e30e7c85e4869a1a62982433c725095229744d08a5690b306fc67e484f909e143442281bf19fa44b4418484f8eca15f43798a5d035f14340d7484594ba06bc52b48319bc6299a2c2c3771c0111be2c285b5025a11bc4344803976e1f7c3f2c3a7074a003a3efcbb70efa3a242d0800e8f9328ec51c83e1243641d46af8c4e8f8f233c2da47a7941a27343ce89fe8f4728dc53e879d8946069a3bfc57d1a810ade16482b68ec73c2456d80708eaf21fc2304257948e28ec12b807e8e2f277c2858a508e1313d42c084f08bd717ac8f246f9801e083492146f784d230fa337c4550cdd1bce535857d14ad1ba612b85b48dbf1b9c374800e87230e4400746cf8c1e306c37c4075830e3772039c6ad14f501c6038807500e6003a337c66f0c191b06360867f0d3a29ac62884cb14fd1b06369864923021afe38c8cbf0ce91a9e10186491fc51a961a985250eb11a8e29280f109ea3b2c27946a18dbe1b74007469f800a2922006c9d513da28e40068a4a8cf7192410646719b6229fa336c3351d7119462ab8d388c0b23e45c98cf285a3142483b414b859e0b443cc84450295175e3af8b71099516b62548c448b4f28dc0028a2a8a7f0fe401e820315322bac0c18302899718cc7af44c58b42167c0074471806600d402d8966880f1da4145876c8807128c2ab8d7e85b70eac00742bda1be290a11cc4af0a6d08763468e20834f065c28d85bc805f38b451e40138c6a2aa2008c6890eb5003e00d9239057a08e44718b6f005e3d6400280130022003c73c402f9cd60b6c0098011001e3174083821d034e2e4c00d92391cd60b6c0088013001e) (ReplayFast.packedGroup 6 0x2bbc30a8f670c8e38548368ccf091e0e5c72f410b930a084c0858d11199d042e0c69231130a084c17e86a311be0b9428c810b0c7e1cfc72f88eb17360aa427b8f6713890bf632482030c25042e28c818d2462084c46f86a31fc223844758b9316622e6c44e82a909ee3d9c2bb81ad1bf61da42038ebd0eda123c1c0855702163012154c0d301e23b245fd418d842632b44c282a901a603e407880f717f6287c48c86151ece185c32388df0d46077c17d82fd001e333c021846d0a3e1d0c47488e111d6204c5988b9b044e043c08882a3031605341e687871cbe34d40c6846b0b560eae2038c048553084c4c2867f09ee0aa41bb8c230732121c2ca8e5f091e3d8c46f86a3072e333c32387890e310e5e5998fe08553084c27b84f509f215dc7b381ad091e0e5c00785a11cbe05945ac89e71ec634947b4830111be1a8c5fd81df067a333c7f0863f162e23a447088eb17263b040e3885f166222746fd8f5b14ca101c1544397842613dc27a8f67035a123c2ab8b5913ce13e42bb846d0b3e397c7b18301060e237c351833d0676077c6678bfb1fc2010c58b88e111d62e4c0e38b31173622746fd8a65080e430c154cebf16c1084e4c286db1cbe0aa466786a1042621ec07c86a90a320f0491883ab13ce2ecc46f86a30c7e3f846d5839687830aa46678519130a1a84109887b01f21b6c72f86a91ec63da446f860b0c7e2d5c6d5848e87570aa46678519130a1b6c72f86a1042621ec07c86a920ce0c842ab8741072f123c4708b571662182c63d876a85532614350821310f603e40ed836f17f6279c1d08301060e0cf4305923109ea2c542908ad88427261410986db1cbe1aa465289050e5e2b6408e85268427261436d8e5f09ae1a843548ccf0a12084c319910f0e7909962828b55194908d625785571aa5084e10987410d46080c11a80ed0db22ecc1cb89e7064248c211ac6a3061226145fd8047065a4294918421391c22cc48ab8768835b16642ca800e82ff05fc53140e18c8e1e0c61586db15d22ddc38c83ab090e084a044ce73035a040453286890d1626cc49e897b0e5e0dbc56c89e7198a08d427c852522c221ec2ed80e115b2129c8b089850c8e25ec08e848f20c2220444b8f790b6a0ffc214860d01121b6c72f40e1894e0c2c3af8f8111f220dc4418ef30f9e42ac2e780e0846b26141b789e71ce6191c4d9893d12f61d643c187891cbe458451683c105522c144f881df05c61aa411a41ad8e7626140d686031ce609940049145145a1cbc3c18ad900ae397c37bc48f22722152301c1ad0e5e2b6402b848f0ab61bdc72f8b791b6215dc762891484cb237c5318e7303d60992154ca2d1ce626cc49e897b160a0e4a132cccf14c6299413282a906a60d541a1834d16a6331475a8fb31cbe0014397891c855309946678a6314ca1cbc02b891d1f66180c52582a90e623312154c72f035a261407886f30092422c691812102b61cc415446f3a28a1e0c5624265999e1bec48288af199e06b45318a65130a1cbc02b8265228a1e0c72f86f31c2d09965318ccf14ca2d4c1328c8d0dee397a37dc8af106a298c6ed8101130a0d4c1aa834312b20d345168b531322279c3548b791e621e0c4564603835a298c6ed8a65130a102430188af172e17fc72f861716a61e0c79746038c0619763978ad88c0712ec02b8527a0c2123a0d6ca631bb62994344868b136625ec27c85250a4e458443d8ad900ae176c2538409091e2c3c3958bdd1102221404b8b3d10a622cc046853507a619740d686028def26143c1893284cb333c3978057123a298c6ed88df0d4629944c28e7303d61bdc72f878304ca13e42928e9710f62d4c49d42658e621d6466286171f66099445783771a26264237bca631ce6333c3978057123a376c46f915b16a633fc4578731198a21ba2edc5831d2e001472f4437882a105c07c80a701ed10b619f8244856713d427880ef0ded03ae20a841701d509160788b6482171b0c77f8a6511322e4c26540e58a12160c3a088e111d62e4c598889d1d3237ec75e80e51dfe0912072c5830a121d044718b6f0df611ac475889d1d322384598876917b623a442f88290ad60914033887d0d862e145d28405128a299425984e70d3218cc3dc879f11e210dc3ee87fb0216176c5d180e50e6e01f44f342458a121d044708b310ed2101c3b688eb113a2f6c47488131726261437e8c05188e34cc1c281710b7639cc2738dfd085a10ac6048a65127a28b4531868b048a2b241e5880910420acc46f4c098d0a1a644a29264980b2d8453286990bd12d86345868506292c2e2c9914290f7293c3428a4a8d47307c351472ba4360f84683872b07e61fd458746a391be305c60489850cfe279c18683251ce6333c3c486a30c8e349435087191b1e1834242800e8d47302460b898511be279c1928ccf0f120c34739872f15b21a8c6ed8b5300ae123c1f0855b1616292c27e887a96171a140e383f3180a293a56cca410d0a28f243dcddb161621d443d8bdb15b23184587ce9716c12c2e86884c11e4a2c3c1f780bb07e60f9c532897b1366292c74b868b0f721e642e78a6303ca24ea351ce2f16161a8a611c395072e003a60fc371182f237c60f8c171459307e46f86851462305e18e80cb86de279a064c0c90a4e032c8244c0991be2fec194923111be2fec191836713cf)))) (q (q (ReplayFast.packedGroup 6 0xd340908025130a0eac4358aa30802148643388d68803251c4e98b73144d0eae71d8c3a874b0d3409080250d46278c397859d1ada349c3d1434d869a0d5435183a514221cb41d543a5857a1d2c4014121857a1a8c53c800514b60e941a68120874b00943518a79000a28c473185da84eb1d7c71e8e6282431aa4060860d0d522b742008429000a105c0078807074a13ac27780c10d520094307872f0e5a1d2c1008757130a3064024812104ea2772200c557004a040437d85210f4e100444b4521804a155c37d86ab0d5235b447c88fd11fe21e444e87ab1dde1bdc5178a270a423b542bb878109e2105c67646f7863e1bda37dca0b14621d7c18f88fd11fe22743d586f78d52065c1dc83bf06ee1c043c085770b711bce28d85b68d47009435184bb0d5a48bc5f1872d1ded1a8e39788f48cbb154c41840c1951a0af432180c114ea29943978e631482219c4da40c18d52030447b865d0d5a0092060c2bd0c8626143258617018229d453289f514b628c45ad821c81830af432189850c96185c01280c104eb09d44f885c113421cbc4f542758d461abc2ab8a5704ea2812357c55714551a8e3518a2d188227fa351c2ad0d032d446b640c1857a190c32586170d5e1ac402480c113de27c44f485570b82268410e89eb11fa032444e879d139503064c282d300921a0471d85570ad615a42b280c9135e24e45158a5713ae128c5c18329032e010c28d88cd11961f9c5b790031d3a0302340c0490be21a045168a2b134625ac2e08adb043a128c51388f911fa03243d6889d13a241d476a8ed10afe215a340c2ad0d021ea44ec89d7043a128c7028b828d030ab402480c916a22702064c34d01910af639680251bb61a043558a6513421cbc15e46819bb61cbc5c6465d94f229f46578a730c862aac2e0864b13f61a0c30b8a8d1ce2372469e88fb038e365c78f8371150d184e47c88fd10f2227412b8867098518262908603823a38ea2edc9dd1a521e722d5c7050e1e097c1408ac68b4f15e42c185a68a4f001451b44cf8d721634760443796de38ec3af44298ef21dec1d284c4879b006c50643c1a12238f21d5ca3714d629f44d889fa872f1adc81b42c1853e472a144c64b1779067e37081938d021df20c6c3bf05461c7a070c0e1199e14640c68e5f00fe038466781ed1cd648c439e88e1166230b40448e6b24620384667818d1cbe2384598912100fe07b46ed88e911662c944718b6f072e37e4602418d800a123c03f80e1199e07b428c817f8aae360a0bdc5ff051217e2085c38118c50386085848f01c21cc40bd84a90cb905ee73989e7059201fc6ed87cf11f22c9a0a6ccdf0ebd006e3c19261027e006a070c14d0216123c070887b09f214842928ad917f62fb439889e6829b038443d8e6b130a05343798ec5068603c40248123824604840bd815b033d053639889e70216123c5fd872f15822b62085c07f06d9038604484090a062a3424780cb9672244a044c17f00ff01fc0858a8d199d01fe247819301c239cc4c2807f0db6397c354810b199e0df43b5890516de434c32e407f8216333c397810b199e261403f878924620384739814d1cbe2b6408e86f680ff0384739814d1cbe26140858ccf0c8e19fc38d87190546126403f873113ce1cbc56c811d091e183c0ef80890eb20d4c9188b05123502260858ccf01c21d4429280891d4221ea03fce5f01962fec0858ccf0a3606340858ccf00fe226443c8eef0cb9064e7359230829b26140858ccf0c8e19fc3c187190f060744243888a821739ac91880e11ce60c5c1cb8519152a23845988ab50216053472f8b0517d639245f48dd10ed62e2c43d8577180a09e4144800f226a105c632414d81c239cc73592310a322a544718b6f0299042e0708e731cd614640c9887b07562fec077807924622a544708b31130a3d1472f810b17d2123c2bb8b57082a0b021d5c0e11ce639ac28c819310f605949188a9511da1eac475889d11c22cc418b8397130a065c7a28e5f160a2e946e883bd0ed60a046024193a4622a544708b3111c62dbc5f58e5f029b0014593848e821715f42ab88e111d62e4c598889d1bf63bfc1cb8e49075503962b58d3481c3042c43d80e11cbe0534351819301ca333a1cbc6970d122992154c55b17b9084e2818234838b1d2c1804193930a191c109860d021621ec0708e5f07fe160c2818235031b2a34247414d842624644c240e18746261433f80e1029a15dc002848f021621ec1098985199e142487692310aae2ea48338bfb13ce0cd47a1830111be1a8c06981c51999053610988328217084c0c6810b1cbe20cc1728f571389042e0858415031a053407c8dff03250536154818d0216105c1ff89851c3a003c18382ff04f2034c21b80f10612185c323864917f6333c46f851f00863f845ce88e911c223ac42f8b31173610ec0888f4b08ca21f40a642a9831a042c20b83ff130a0aa470e800f060e0bfc13c80d3086e03c418486170c8e19245fd8ccf11be147c0218fe1173a23a447088eb10be2cc45cd843b17161db40888465099e05360a68c048553042c0c680f9060e1824101830100ee105c109898505520cf43a5859a8553042c20a818d01f20c1c10188df06020c2420b8ccf1fc22384598876d0aee0b042be848e831b3f0c085c9850426042c82984f700ea0ddc17e86a311be) (q (ReplayFast.packedGroup 6 0x79e037806100c60134032804b009e004c4a58113138618a410a89bf0d663ef44668b9316f906d67be89a6811f23ac44e81d680df044c4e1806100c60134032804b009e004c4a5862900de1e8c39f406f836a26fc4e38113138623845ed806f1336023c18c832b065e267c4d18993179e1e1c0788fd901a626ac2bb8fd70e6e269a047c06f133623b43d588e91026271c0308063009a0194025804f0026252c08989c30c520214040822703be07ac4cf808f1a3d01be47687ab11d2204c0da89bf138e0184031804d00ca012c02780131296044c4e18629010a0204192806f044e267c0ef83a3060e3bf44d18787125e35e20dac9c700c2018c02680650096013c009894b0226270c3148085010e079c4cd8325036a088c54d81df03d626ec474899f0746365c386870f060e1aa433f86770cea20cc128848d1125079e785811313860184031804d00ca012c027801312960cac2d58a9a82270184031804d00ca012c02780130e5a022c3978315134e015c4d784a90ab60184031804d00ca012c0278013129616fc30f850d208d01be0308063009a0194025804f0026252c0428081061a079a009c04d00ca013c031804b00c201bc2f4836f1336044c4e18325002626cc39989a70b4623a4409885f0c7e0134032804f00c6012c030806f0bd2088c4df8641010a020411381df0c220ffc04080870a2610ea2d1c32520b1004e19281c70c6a004c5dc8f0684470214043863b0d0616ca089c06f06de266c0268065009e018c02580610bd2020404182230b46268c3a886310e16191c3c486a50e5e264c4d389470172159408987eb0eb51c2e037804d00ca013c031804b00c217a40428087137e030438588cb16de0d4c54689ae8c6326ac037804d00ca013c031804b00c217a411186308ea30c34191899f1326076c4d586318f4e13ec2b28fa303ad182608e89ae8b470c7487c8efc844701940318061009e012c3968b60843f13e44e38e9903ae160c30489aa80df0dbc042806500c60184027804b010e013403789bf043e0c5434686310e1e266c03789bf009a013c030806300ca012c10f8315038e18c434685a3010a0204466881120223ee411189a306120c340ef899f1836308c17f421f843e1cb44e1421f80de26fc4cd85a3043d16ce2d98960843f0c9431d8961036a23a40ef8d970c1e1aa47de41b5810a0204192863b163e2582037c1b51336168c032806300c2013c025804d00de087c18a406f8da61a7403785ee843f168c7f181df043e204c474880f16de1d444e18a8d135e434c3d3c72f134d1d461928fe6843f071c04280810c6e088a0dac215036a06ec4cd85a3010a02040418e6b13460c741df884b102220ac10f807d03be267c30786111bd240722d1c7510b46270c3d1c32b064a268c1b8899a8b470134027806100c6019402585a3062a185c04280870f451d46026804f00c2018c032804b0b460c5430b8085010e1d444e187a38c8e26fc3468e070e1d1d462d18617042a1e8c47488130ea11e8e026804f00c2018c032804b0b463f9c18a475186de06e22d5cb8f1df9168e2d18641137e190c4e18617010a02041b7899b064a16ac3a188e91b2e204c11381df12e23ef22d5c5191385168e32186170b461cd44cd45a387fe270c19285a30a261ccc4d345a38102021c58c843a89133eec157435181d202aa094c25f0b560abc40f88630f821124094857f0a7108f61a887890586193c2d18731047a06cc244474b81ee02aa395ca3d0ab6295a382c5bf14951bee4c5894d154d1bde36a86768bab098c7a785d48dd709a457246d78ef6254c37584108bab17547e944d589aa1d7a351c00512ed0a9619f82a48d0318ec53e466b8c4e1cfa331c027001d17de25d811c8bb72dbc89d45b396561c3a2b1ce6b0ac513562a884d48b0336442f74563946e29fc53e86390ac629ac2c087351421160653f83210e660294523456394fe146453e868d228d11fe90f921706010d36514834d0b6510063b4876b169e11fa1d5ce5314710e9610e8b9511f10d663978a4706b223e41d243598e5a0d620cdcae303350e9608e8868869b162c51542bd80f601dc1f6880683073de44408b3d1981030609082bd004a1a8c06086a903060d3400283a50e5e1cb4045847b243638ec4c284cd07561d6c47e889d03ae41d449c897714b6100450c44cd947236f452544018d061aa413a82c911f223ec3e78837110622f42e786610cc642ac306866b07fe17da1d5ca3114561abc2d3850320ea226444b888316de137c6e483ff1d4e28b21d2c2bd0242060c39784270d4611ec1a68005004a38ec1d28a311452169c26643a59c76486c1d28a411b7a1cb453243a59c760e944f589ed13de1b5c66c43a5855a18f4341868086a71a0c710434d8e5e1a8c396918683071cbc15e86a301821aa4396918702b31e14091c77b1b121de2090c72f0242048c1a9872d06a21a8c35488f70ac5048e06082bd0e5e048439686a9143e1a8c8c387850eb2183481e8c2682431cb439780250d46048453c835902b1048609080c1069a0af404587310d52183420b860f0e5e009400281830b4213142c08e1d040201240918e3b130a0eac5518917127e22c420041838c1a105c279878103060fea1a6c2bd0d520304306872f143e1a8c81e87490ef2461a090c72d0e620e94002872f1c76) (ReplayFast.packedGroup 6 0x60405580c308aa339a091c72f0e5a0d6490d81231452289c51683f30b0615940c141238e5e022c0918835110202dc2a0856682471cbc5b786030ebd01861ff872f01161cb41ac802500c2020c47c88f3114a21e441b88831662019435d86b9001206e405b896b125a28a45138a2d094e13f46fb8122837300244b38929142e0a1c50a8a1b09fa352c091c3ef07e618bc5a287c10ade0ed2041c72f0e5a020a088c72f0e5a0d6435486d3004a0184043c065120a2dbc041c11d00df1d7c556872a80cb047420040618a4a1e343ac40579d5a137a025c64b0dca015c012872f05720564144860f03fa012c396808b24361d9423d80051c7613343b2847b000a38ec372860f03be18341ff80610aee150474b909d05921a341bb83a7001e3074209867d06c6019405680ab01a6139467282f680cb2f642d3406180c2137a031cdbd14350186440888316de226437490d31ade295a02bc7830245013e1b78a04809b15e4109404b8dca41a2009c4c52109002603789c30e5e002403789c3134e015c4d785530a1a06fc0eb400980de270c397806f1386269c304800913560444009899700de270c3258083010e156c2c584fb18f22ec444c86a911063894721400982221d9403789c30e5e269c2b28009043e149444c899310f201bc4e1806500c60184027804b009a1cb40458e270629002603789c30026265c0dc89a30e5e269c2b2806500c60184027804b009a1cb4004831517c626fa0dcc1110026265c03789c30106109c398899f13360df4185814d0aca1e9a0dac78302271b6c09141118a86155c08889a70106021c2868d290b790446037872f1385023e755876a80e301c46ae408585fe0a94183406f8a3239ac4d1806f0b561d02040c491184501be28c808113460c5c4cf8013132e01bc4df8085138e023c4db82032001023e04089a3062e267c04289c70642266c1968993011e2dfc4d5408f810a150c04180870af216ec44c88831245021604089a30642266c18b899f00ca018c030804f0106012c043804d010a26ac2c185bb112a2cc4088808f129504460098997196a3d0a047c0811346020c04380851356160c2dd889917260c844cd8c930e6a26ca042c08113460c844cd8317133e0cb44c98013132e01940318061009e012c026883f0406252c313806100c60134032804b009e004c4cb808113460c5c4cf832d13260c844cd883f0406252c18483fd03be19b41bb8083010e444c4598c8d13761cf447088eb166222745ae85bb03ae26bc2bb85510ec501be04089a30642266c18b899f065a264c009899700ca018c030804f00960134042806f022226aa037c08f0102268c18b899f0106021c2c185bb113618e4037408f810a02044d18317133e0c844cd8013132e01940318061009e020c0258087009a150c08989ab0af216ec44c8883068a034c5d9808e8227021404089a30642266c18b899f065a264c009899700ca018c030804f00960134088c83f0406023e549894a810b02044d18317133e0cb44c98083010e23ac44e85bb03ae15dc04285430aa615e40da40858102268c041808711d622742dd88e9062e267c19689930026265c03785830c4226ac21689b6810302144df837113360c444cf86390a32020439e854311d201be6cb885f00de3ef2042c37113360c444cf832713260c2404289c7011e160c2d9408f86e2266c188899f010a271c28c8083010e16ec188899f064e264c1d783090026265c032806300c2013c025804d113222544418b9316621db43b483cb21e20e1c4a589ab108614143f0873d0bea3cea042c083010e1d943c38fd90a8615dc2ab8f9b0ebd02062ab808f0e7901be3548013132e020404386b3136e080c7b086148027044c4e187a300c2018c02680650096013c009894b0226270c314873f11da1eac68f806f00c2018c02680650096013c009894b0226270c314873f135623a411189930a16217c1fa406f80de0184031804d00ca012c02780131296044435e89bb0d5202140408113138618a40f3873f11d2204c11381eb133e077c10a85a3066206e434e838d1a2a2b3c33a8f69060e03dc128844f001d168e0308063009a0194025804f0026252c04280810226270c314873f11d2204c11381eb21d2267a111c06100c60134032804b009e004c4a580850102044c4e186290e7e23a4409822703d6267c47687ab0106168c1de89a30676088c2d9d0f11355088e08989c300c2018c02680650096013c009894b0c521cfc474885f0445168e0308063009a0194025804f0026252c04280810226270c314806f0e7e23a44098227022207ac4cf81df11da1eac1bb87671dfa168c4d189ab06760c140698dfc82230184031804d00ca012c02780131296044c4e186290e7e23a442f81110447135c28483f4822301bc0308063009a0194025804f0026252c08989c30c521cfc4708b310ed60ddc042808111d2204c11381eb133e077c47687ab1356088c4d385a31326145c08845a3a096347a088c06100c60134032804b009e004c4a580850102044c4e186290e7e23a4409822703d6267c0ef88eb1736020c088422380c2018c02680650096013c009894b010a020408989c30c5201bc39f88e91026089c0f5899f13563b042bb88e116621dac1bb81df11d62e6c0418ec71326088c088c8a90221088e089851f1385))) (q (ReplayFast.packedGroup 6 0x25dc254802b131604ce82c851311c62cf426083f303710486087895f018625cc015898b010225fc19281210a2211c2090c10f12be00ac4c5832512de20ec4769058821f04840618973010225fc015898b021e261c36d863312f6332c148826720c904864b7800512ee154c015898b0a1e0dbc4b180c312e612a4040897f19de256c216896706221d0c55b8470821f00ac4c58639026503d6002855b12ed030e26b896f0056262c27f82f90fea23ac441889911022cf400289770aa637b439e843118f102263198f18810f00cc01b84e7068a160c043402b8e5e25bc396897b07e600ac4b984fd094e00cc01b808d10ea2f6c27083d70af2021e351898e80571cc4044896b010e256c061895f06521cb44bd8637006a00c44b1802b21b1030e044808712b602044bf8035006200cc398842712c61cbc4b3894f12de0b2428a81dc811302044bf8087008e1cb44bd80c3047a01844c38089151a0484317840312ed030e4af872d12f618dc043895b0e62258c1918fbf0057203c451872f12de145405c802a810f02044bf80870e5a25ec01a80310066076c292873112ce258c16480c312be0c3431b81c703c1030e3258f2e810f021c4c387830f120dbc4c7896b12c6030c546897681871cb44bd808112fe00d401880330aae15f43af82e911f2259c408842712be18dc86c40878e5a25ec01b808711f21eb46398f32810f1cb44bd868d1e463cca040c08102b603d2040c10f010216fc396897a8103043c04080c312e600d40188eb3115e22dc451881502b625ec0c181d712be021c7df90d9064625ac352895a83af060c759815b12f622dc41d88b510c222bc451810f010200c401b81d70e5e25bc1f9843909f21d646db864f130d075e184834108e1060e045810e82b71cb4087ce6b021d048e238812282230c44091410f821e256c4c58111131e030c4b9896b02b60c5c190896716fe258a0adc98b0306030c4b98111131e020401a80371bd625ec67988e910be22cc0ad896703ae257c3148eb30b8e23444c141d7810200c401b864d0c4e1464759843b0b8e12641ab898282b7189c0ad410f821e262a0dfc031006614740cb8e0f0e81060e4c386210265056e01a8033030504ce28c885b16423a6a088c11112ce056c01a811112ce00cc0df82f500b60df409941bf907623b4335415b86220c5c099c15b12c5044628c8111018625cc0df81fd06ee079c0eb8eb912be0c2409941e7837e030c4b9811103fa0ddc03d81e71b7e257a0fec6270a3200d401b873d04a623a4470898310be22cc5988e9b17862d744c3897b201e25da0f3c5190222030c4b985f1042a04cc1078325107e258a0dfc1e7037e257a0f3c6270a32020401a8031006e1cf4474885f116610ec74d8b971786180424c8987130625ec354869d0c9a1c620ebc33f07f906fe28c8111018625cc099830906563ae4611896a826718a40408035006200dc3a188e91026217c459822702662e5c5e186010546261c4c1897b0d521a7438f8499087504464ad810f8222258c28f8327006a00c401980371bd631544bd88eb1736043c05c873312dd0446088832d02b70dc44b54111806a00dc6f581b881df0cbc18c8110810303bc040812386e2258a077c123131600d401b80ef12de056c2df861b0bfe22cc4748d0a83731cd44bd418391d223844598ab51b1a3aca077c1230102258c061897301de048c4c58037006a37ac0adc97b010204d639a896281df25ac4c5832d062e256c4b3866d1d8e1dd43c540818246262c0618973026a22cc47480ef0e7e1cf41848321064e0c4427c896b12b6259c75c8ec501022a7209ac123131604d45b781830c36056a0c1c13516de00dc01a8bc302b725ec39990c112dd04d6091898b11c63d7c077c12301dd04ce01a80370c424872091c72d12f6048c4c781331ffa261a099c0b70246263c396897b0b7e030c4b9878912d61cbc3a4896f162a0f1c4ad8ac512cd048e396897b006a00dc002878312ee261c30c821d11f233dc5e1411192b619b44b340f58c3a25ea061c0c312ee12bc01980370af22ce427440ef8c4e262a068ce6b12d5030e061898b006a00cc01b86271ab623a447088b317b617fc3928d84818717c41b640b786de258a043c087130e25ec6ac895e810f25ec2df86170c9e257c0e38b031e65020e12581351ab900a61838301067e00a2037d13d090a1c82032ce3b0a410186735864b00c23b7c30686e700ca1c2429280d080cb192c030860d0d52109c025872f1dbe00941ac8065120a2dbc041406180961cbc213873101161cb41ac864b07fe0184061806f1fc6077c54683e1010e02dc4e88a29144e28ac5c0882c816f0b244a780b7106a2dbc414886f0eba3f9457a4087942e273c50a8a19017214042c582a880df0d6401280870d52183c0ef8a8d00de23e443c883711060d3405b84d2810f021c01240c380c2105420b80c301a3012c397808b0e5a0d6408e89471c761d7c47e8613113a095c05c8b4a81870ae400784270e5e192c7f181fd023a03d43698731129e1cbc0458e3b018613cc3a480d10266339c5a18cc681a344f415180ab01a2056c25281890e320ddc33f875d11f223fc43c87ab076e118c4c640c38e5e1cc46c481810eae02aa030c3ff084e012c15c864b06aa044430781df03fa01840918a1f1e7e149445580ef09e6) (q (ReplayFast.packedGroup 6 0x21148a285250add0b9e2d38a5d0f1228ac3c1835905ce29641b78a050ebe23e443c85a313ae1cb452b850d07e6428c260852503b61c941e342e78e5a295c49c85bf0a1a26b430e86990d2e0b9c3988a0485cf0fcc3af88f9114a21e458181c105cd0f1e1e38a188b4f1cb45f18a568b47013c3968a5701722e9c664456f95e62922152c1110549070e0e1810e833f49840cf87788a870e8c3bd84952292205c0c2818117590e6658d83990dad14fe03d807707d914f60dc880903e514868b39205149d147e42988808a2f3a94138451583d62b54835837724ba0d62285c863021d141603d86e1117d140659b8a5089fb128c3e38c9882bf0fb40af800e8753065c37942fb85f602aa16dc3a905b513a65ff86a11b1e003a272cd190a322392039c0c100e5134e269800e89c303843ae44db91c62dbc23844d387423fc2242c7971a6d11c6070875a80e701cc53b446398a629a20eac0f103aa366222dc6b704b110e63458689021d10c652991330af2001452f44019d0627e45588a22806b226401a43fd989e29620f3c3d903ce1fca1fbcad501e90fd650184af14090f5e3828a4c86530c2c17c8837065104a60eb810e8013060c08740018002002409443d380121bea1dac0090ba90e5e004869a87270024747438b800200244804387800200241cb4373800200245b3437180120004565436d800200241e94363800200241c94357801200044be43558002002422d414b801200040a5434f8012000479542378012000411b42c780020024163434d801247c215fc009057d0cc60008c848657000475143298002002426d431b800200247764319800200248e143118002002471b430d801200047c542e78012000417342f98012000475742f58002416a174c00100123bd2168c00100123c0215cc001001230c2159c0011b0d0aa6000853c854b00044054289800200247f5428780123e9a133c0091339095e0048ffe847b0004417422780023b6a111c0091db9087e0008954840300040048f1683fb00040048e9083cf00043cd41e180021e520eec0010f31075e0008792837f00040048aa48373000400487c48307002400087c082b7000400487a0826b000400487ba80d300040048068826700243cf412380121ef2029c00900a5048600487b882230024564410f80121ed207dc009133103d6000879081df002400087b681d7002457040d18b4e28a2061ccf9211102de29a80898ffa23f43af40878c6618fc4f8407f96de01fc3ad408193f229a453b8ccf14e230ec71a40318f0e04fc0184037957e294201ac001080e37ec07d4033806627b44b08a508067441439f89eb0c76290a018cc15001d000600080d0805718e464c4001806200ac4c5808712ce0c5c000847101110006015898b0002021c41d88ed063500064af803712b600ac4c5808712ce0c5c01a8033000225dc002898f06fa44d441d88ed0a3e1d02000c0090056262c0438967062e257c01b895b075e0004487836f12c611c4164883510762dbc41488ed0ebe1d7403e8c6d22ea157c13185d9217500de05b802b1316021c4b38317010225fc23888371076241c47680c3130e192401b898f0e8213e407782b301d6304427940ef810e259c015898b062e11c441d88ed181e25ca01bc0c3130e00ac4c5808712ce0c5c23888390fea02044bf8037000a25dc077820101ea13e4009909f12e503d6015898b010e259c18b8471107623b454a40ef810240044bf40c38056262c0438967062e11c441d88ed0c7246ca043c0310056262c04383210111021e0618973010e263c0028977095e00ac4c58033006e0b42061c087131e00ac4c580c3010225fc01885231d8e3d5c00940878056262c018808712be0cac39980310056262c4bd8fe70c6a23a44098fbf01131cdc4b14087810225fc04383f90d5202244ad842d12e61cd44b1802b1316443c6074089805602244c5408792f602044bf80871766258c077895b067e2d92077c02b13160c840df40878056262c31980870187256c044c32d037d021e015898b01e225cc2848d5b11c22f6c04340318056262c4b7808912b6145c061896b065a1d0447488eb10be2e6c07789630e6a00c44bd40c3818603d44af896f010225fc09088e1156a2f6c088810f067214fa090c96f0056262c044895b06e604d2061c96f0056262c044895b0a2e25ec62f896f11d2217c0184089824203d44af80c3131e25bc015898b010225fc01a803311c22ad45ed810f011210b44b5896706fa44d2044c96f11d2217c040897f01ea257c4708bdb021e00c44bd8ab5069e14fc08840318056262c2898031006e0222088c9670222048a090c96f0056262c0908c37130d048607a895f12de00ac4c585130e821cf4319897b024225ac1908134824302044bf802b131604844b3831102690486324820312320fdc36c86a0822300ac088898a81eb00ac4c5863f01e9043e015898b12e613fc17c40f592de00ac4c5838b0186263c015898b010225fc07a8319065e0c94195896712b6258c4b588ef0cda25dc1bb851918062d7207ac02b13161cfc86d896e81df00ac4c580310066145c7e840c392de00ac4c5800512ee12a4087895f0242258c07a80c312ce0c6409940c3818625cc087895f0242258c0ad802b131603bc195839912d5056e090896312de03d4087895f000a) (ReplayFast.packedGroup 6 0x12603080050aca0124292801300f601dc378829b052e0fec13a8f651302071401240498e5a018400280c90952159409b80490f061dcc3a380250c1a0ffc02b404980c2012432581d0809312ec90d8137024a01842b2804903a21d3c3a681ab206a44320e8c6eb03a1015e25d921b00ae13320e2c643018211c470286170c86116a092c0610746071421381c507de076c25d921b00c213543c182db078e04dc1a18005019212a42b2804908fe12442468ea70c1a2bfc3a989c111f223f443c889d098616dc056818b0249135603081c507de0b6c3bd83c783b60d0c3b88777078d0b6e0e283ef0686018426a86ef05b611fa26ac83300c1116e0708c9887df071403083ef08b6119e7ab84c488b701840e28e0307df018400280c921a6071403083ef04ea00921f7c56511fa227425d8507026e33ea1d2c56510b107161d28061038a04dc00280c90aca434c47e889d19fa00921e8c4fb1ef226e463c43c78efa257446e43bb8aca28cc5f18a2c838b0eec3968061000a032425485650976022c0e2874911a2235c0708aa2838b022c03080050aca12ec0e283c709e22b5c3c18ba700c90f1e030808b000a032425d84c52292434c47c887900c90716279859f0b420b6c0e28d20877701841a1852501e23b1475c83030b3e2e1a1d2c06103371e0c2a18d7a80c30d6403085f707320322030c4bb03360d642be84a900c20b942b2829399ae2cc4428876d05261da21ccc57d0952159425d875f11e636c45988851080e163c29a853708f206fc3f7814b0a1a26a2192c57d166221443b6840701aa14dc0b683728527101c29a853702da11e41b940618e5a01820a5c0951b0101861ac85650bee0324254857d00c2052c4948a1b143a08342df89ad0c3a21d443c8dfb1a1a1a5c34c8b3110a204443b684070a6e05b40df414b8aca34c42b28ba70aca0d642be87690296196472484070952378c531850d07de035426081bf07ce219422480b68297378c8ad406186b217dc064857d09520c942b285f106ce0e6437e83a511f223cc43c8b3110a214d421f806101c20834724877f0eda101c15c84790cc206e43e78be7029508366f18a1a80c31e2432380610da63b7c7f18ea505262be410643a58f12191c3ad84710cfe01843698fe30e32242465f820d036e19e21ccd0c106b215f42b288f911fa21e444e8cfd0cb90c9625d8325033704740cd432597e20d642b2857d134a499a082c105140d0c4e47b8785067a35ec8148bbf092a2e2217bca0d139a2804503855310ee378a16ac58f080e06fa08ac18702290a0e04a853684eb1e0c323811280bf29dc02f8a7a84e301dc1d38ff0826f1cbc23381370aee410212dc1370aee2da41384137864a04da0afc135108104de0af8a8d1d021e0c280813704b61aa426880d1078e22ec702875e84b7057c5468e810f0614040688137078e13442bb878106ee0ab485a825b076d097e40c81be84b70c4c41985408397055c2f24137951a15bc12d84d5042a2a34064815f1d021e0c06885bf03960094467868d0c322ab447c88fb11e623244528cf71b2e31d437a8b2308e607042bf81b9037e0aa412f82d509aa15dc2a0853d026e17f212fc3d103c20b343e641cb951a03242bc82d304b6135454680c902be3a043c1857714a21a3430c81cb0a8220cc354840283972a34064857b0afe057c740878314a21a3412d84d501a218642e8815d11f6365c22d81b910021f7447f87ab11f233dc41b88a5074a16fc10a857704ea1aa43c083770396097c38785af0775072e0e58911101a000c17b8d4905dd09d62fd91311019096e1b7815f151a3a04213854100960e643c180c10be208540688025119e1a0c13a88f911f620ac41b88bd061601f468d82c91d62168c4a186650cd20a0c2e685cf04b60bcc0e6809303ae1ffa2d1c39902be2a3474087830182032429885330b8215be3968e968a2b0c6c1df42e7816602ec094415f951a0b9c2bb815f1d0113561928a4c878f0c944f642e785ce2a342bb8e81196607440648501064a1cb4610840287330c9452742e78a021a3417383258b0615e41ac800501910b9e3968a4a84e32a34740415f8efa1de41d386e102bd01be161864900de183204fc325013d05765258a5102ba087434f41af8fba06e204fc635038e027a0cfc2df200e02b42f083e509a9035e64a8e568193168c1e380c916d21e140cf8a5d05ce27bc3968a5706ce281447b86e514b20e6406b8a188193067c52e872d14ae03240d78a3a81930b9c4f7872d14ae28ac0cf8a5d136228141388049019109c617389ef0e5a295c0cf8a5d055a1a344eb8c830eb9067e2b782e713de1cb452b836f140a067c5158271091e0fc2138c2e713de0dbc502819f14560c743968a57038e0f1c3c186d517de1dec6f3888b0746121c50c8271059201f4323882714b22ad428a419f878e067c0868a5a833f0dbc50282e713de1cb452b83c70f0615bc2e08aa911422c1c0cf8bf911ee150c52c86a919fe28622d5c15710e1169e1b38a2a8b47013c396848f14b60b9c4f78a570ade3ce4554456f85ce27bc396863714ad0f1e1e3819b833612ec71d8a1905ce27bc3968a5715d6022a0cdc2e713de1cb452b856f158a275c0cd808a8adf2924396891f14ad0b9e3978e3b05ce0f1e3978a3a85cf1cb452b85a313ae0b9c1f9850d0976))))) (q (q (q (ReplayFast.packedGroup 6 0xd3c3d28bf902fa38ec17a89d706763b9c11f87bf041203a4399865708250bd60be85690ad638ec1a78bf914ba0ea450283a30f4a27bc064839d14be146449c82f50e66295a17ac74111c620a45b79003038e043c05782f50c5905f60648a5f069e2fe452e817d0a320e743a088eb113a15dc68c434f81920e7452f851916ea05f42bb84671492032452f851906de28141e383a3073a1d044708bdb11c620a45b789390ad615a41ae80d3030a138c7868729096612c43bd875d0e660b5c1a7878f091e1a9c4f7435d82fa15dc2338a490192297c28c836f140a0f1c1d1839d0e8223845ed88e310522dbc4518307040627bc3998a57038e335479b835c878f032452f839d0e8210dc47143bb8192297c1b4874082fb03246bd88330db605f43df82e9878a1e3a0bec0c914be20cc36d8a5d040627bc31d88070dde003c28c83a3213a08247f8817d06020c243a2816514b61aa449c868305d10e464708b3111d222cc359859108121f2c30085cb0a790d8e0e5836484970d8c16491a8847f0cec23f4083850a0e42038c2510496020c007823f00e10e4633386690b9a117423b850b088d0e3e1c7839087530ebc2d3439d873a0ea439a8a568753032452f86330192297c1d48a3b0a1e38ec6c143a98e6e0e7650280c914be0c845b8436b86f606fa167c5c5059e0bba0fac5c503e903d625c80f50bf617e40d1826703c242ac87343698192146452f426d87461b8445c8411030209b21aed0030192297c49c900705ae314c3af8e570c5a0b241658a5b08d6297450c810f03ae417c1a5c0c914be18d430d89ef0d4e29621a1c4ff0ada0c845a0874108d23132197c74111c22e145e58008862f173c0f042f7948a419c513412d8da61c7201acb93025a00d2178c6271a390b6e130811085b30a5c51184cb0e66286a160c5590aaa145214dc5bf178605ec29e42978e5e003450a41058ebe2f246b282df0e520b2c29b85351b62052423c810484db2b348948306846b2c3415441f183e20de4177408d91da1eac4708ab5011907ce54d88ed0f5623a445988e3105218846f882d7200e0b2c81c81f30bf5083637f8387038b07141db41d1a26217ec09081a3217107160b483be83570cbc77540c5862e0b24471882905b223b43d588e1156a43240628e5d0242024c7bb4193862e0df40c985a917d1064e483890d17261eac3a085b1077104fe0c9813f14e1064e10a87970326298c235831d1fce238c41488a3038e250434c82d7200e0b7c16582cd0bc2054409083e903b904fe2b2813e83270fc453141918dda13120acc00d027f1cbc51f413780d22092096c8eb113a23845988b9e824b0b543e9875f11fa227447c882b020a000c16582d9075202fa082c75f11e621443b68381080e0b540dc87ef055214dc06fc14b17a60b3409640cf801a1cbc08e89d31c7624ac69640118ad20042058c37d06c501d647c882b1b760c7c4528d0f0b7e23fc3d5861d0bba0a2481883e9039207040eb881f0322043a031cc1d01610186155899480af024c17840498cee327438f402d867a0e3418082ff06d617949198871041d009619e838d06020bfc1b4836b0bca0d9414a8d56801b0dbc006401386ba19e2006c72d00c200140648125001a004c26b80250092018c3c280750aca015c030800501920494006801309ae009402480630f0a00b403ac4a90aca298c49e8a1b198a28b43af830b07ba24dc47c88f311fe02cc41b87cf10a21eac2e485cb03c207743f880750a6e052c046c35f01bd01d63ed857b0afe06fc0738ff280c701240128013024a018400280c900c600b4533885d14ca2c6c5968ab9074a14942bb8d750ef20b04279402d895215942df807511f2087451082c9005901d625488790f9e0b24106406590a23f6a031c049001a1594531805797c629ba024c0610036004a023cde7027e13140c94025802601845038025079900b62868e0a804b15945f140138e5a04940068061000a03242548565002613ec09b8061000a03242b2875f046a23e447e8879113a108c0464013942e280c1eb80ce801b00341b7872d005a04dc009812500c2001406484bb036a498c02b808a801b0dbc3968025002612ec0168507026e04940308005019212a42b2864724c60034031804715a20412023c56517c62762012c72d06de018402580e1005a004c0928005019212a42b284bb0116270447c88790e2624fc77782c913aa00944ec402d802604940308005019212a4016864b00961cb4070804702b209d41b78064808f01240098061005a011c025872d01c2192c0928005019212a436d86f115f6182c03a826d0696019203ac785073a1f7a024c061005a012c39680e10026049400280c90952012436d86ef0de2003c03a873100ca1e143ef40658976251c2b28aa3077613041f984ec809300b4325801309760184025872d01c20014064856502b209d455183bb00ca0dbc17b402d80c200b43c28802805b0184092801304ea001406484a90aca1cc4396808b077626245f184ec804b170454140138092049403080050192159425d872d0116004c09b921b018e009402b86170e8e00b468980e109f9031e3c18b7680af12ec90d84a90aca015c266806307fe0b2430686e501c211c454188f911fa21e4441889d07a1004e0248061000a0324292801304ea031c01285770749) (q (ReplayFast.packedGroup 6 0x34c0028345009d02860018005009e253453b8a531cfe10c42578e871102220c4298c8f0a6e14d4345865f10de37ec05080e88293000c8b5413d800600141d1807f0f7e0c24069804f0aee061426280fd06760cd40958a531cfe1d7c47c888322d63a1a095c005009e14643a088e117b63a1c5148a0309a2419a00ac01506c904962f7873503b101c633b80710ce9047679f908c812b000c119402f82b6231a012c251073e058200dc005009d00366378a2c80071cbc006872f023a013c01285d1000600bc04a400d8036003451c410581c2323a060c25f0481025604a8158805f03846478881124500960068fcc80371cbc0068ba1144e1cb408e804f0036000c521802f018228f404a8a3f023a013c30e840280371cb40018025052e006c1ac80e117a103ae3158e92812b1cbc04a40cf96de138204ac00d0006290408e804f012a033c13a80c112da290a067ce6b019d02567358a270006290408e804f004a0a5c7e68685012a2f441ac4095812a185c0da4095948618bc7e640038e5e00345d0800280970944013866f0475000e398872f001a041404a801b1486135c5138931023a013c71d8025052e2804164875f06160f7447c88fb11e623f447f8d65106e33dc6cb8851113a1eac0258a3f03e20494095837701d615dc2bd8781037206fc35488010fde052c001813d046a188c70c413d8f9e14ec0d483d903b9000e41b830b0592000c25b80930f9e016c2df85f303d644c40e640eb81d612dc14140eb861603ac0a48e65032e128424e813c8293066c05f40eb832a05242dc83bf0a6e127438087030e4a12d407585fa83371f443e98183070e12742dc83b3111104ae5138a01061609ac83d80571cba02fc5b180e6824b0d7c1bd814c8097012c1ef8fca812b00343978a27126204740278e3b004a0a5c1f0825b14720dbc50082c90ebe0c2c1ee88f911e6359441b87cf10a242ac0d485370a6a02540f3814a820b003439780cf944e047471d8025052e0d644958d44804b1cbc01240c783963fc2045c16306e901fe0db8362805b140c28d89d4804b0474006802d144e0c4c1ac872d0116033c4f58fcd0e620f7c012833d177e0e3490f902903be0824095800d009e076c07c80f713a6438419180430c6e089471d880f16de01fc7108f51089e44ba016c0250e62033c0068fcd07be27ac498811d011626c452180c7005a274c31b828912f100b61ac800d0be2076c1f083ab1262013c71d875f024a23cc598858f0571009639880cf001a3f341ef89eb023a013c0458a3f0c3e009451389b11c76290c3af83f111f223cc34b869910562144016831d1aca066c82a8cd5158a1ca416682cb1d020db2016c00d004a289c08e804f011638ec3af88f310a22cc406789eb1f9a26c4521873107be24c44e983230442006c1ac892b02090096067811d005a0092110c00d1f9a033c4f5811d01161cec4d88a430442066c0944221801a28fc1d58931009e38ec283822082570eac1f0804f05ca38ec14940c78746031c0cd41258ebe0c744798db11662214436181250a6e14d408282d5025611140de81e0841b01e403b84d2819f0d041068755019d08863af8db11a5623cc3638195166204941d8876c819f04740068ba1041a066c1ac892b1c76289c3af80cf11f22b1444183e123f90836006872d147a290c346811d1c761d6c47c8cf7041a109c1ed420d801a047471d872d147a0e8c62b8a3f0b7e18641a083a318ae28fc3df81df178e04742fd86a9106615dc26287c883e7063c1c083b883a3008401182de827b0c6c18583be82530d6453f40e9888a110409440c98d620962027c0c914be39ac515836f140a013c1b49066809f032452f8e6b14560dbc5028321027a296c0748a571782297402787650f1624e42b58569032628641dd834b11c623845c98b6f16620be43ae9003185a0dfc33f810f061a060c76086c70d52296435381c3804e19d465f8048827b0dbc1ae8a0482330c8483387411cae15ac2b488e117261a2c59882f9022230b41bf82f481d30dbc1a78a04813b0dfc61685b71dfe0ecc0c181c30441025e0788ec509ee10547e18eb9060e37fc08c82fb027a3872046cc0d0895015e04b8056809f013c7358a2b0192297c1908a611272027425d835d0a321d048338e5711c623a4476856b0ad22dbc6cb88b30f56023431380e91f4a2f04251812102222024106901303e60ed40e840e98192297c7358a2b064214643a088e117b623a445988e31052395c33f90670ad215ac52d8a5d0daa0ea483780e88753296c52e86d50192297c7358a2b064214643a090670ad215ac04e84bb127220cc50c80c506ee08ba074c0c914be189c2f885191cd628ac19089390aee131452483fd1f2210243928729096617fc16b90cb04c604a2046c0c914be39ac51583210a321d0447188290cfe2e4c52d8a611272296407486e50272009c50c843f059201f4062808d04c60ddc1bc8123022208bc3bd81bf118a15dc262878f0936292437e84050d9612021cec2cd03b90d7632c8e6b1456032452f8321069e123c1b48e56869f1ccc04ec0c914be39ac5158a3b1c76027217ac2f50b0e06fa17ac8e311c22dbc59880ef0ed109c62508f8680631e1c01884c50dc64022018c787203200c211fc4171565020e1458082802b055c00a417d830209c2074c0c90746) (ReplayFast.packedGroup 6 0x33c04085bf14e22b7402387150097012c5ff800e819f000c0a38005009e12bc52980a9019d02de0018a23096a12dc2548729129a0ebc05b40cf8006288c25a84b709521ca44a683af06de02de50780e3109e01f419581c1039202860cb82a91601020600180050cfe39fc5a186d5188a028404080a9906616ac26240a1800619fc002804f1c4223e444186d514a610c40508c670e2a02a461e8a708153000c2188a53000a013c30683ff04250286001867f000a39fc6228081839e288a03fc00300fe043451a407f800a043435780290bae28b2014c6d50d3a19d421f8005009e1d94040807f0a321a4408680a10e661cd423d8e3b01521e042bb848d082214d422a888f05222e4c0148a890e8102a600180051c76146402783a301222a2488482f681431b5434e807f010219d428c843f000a013c3b287330e6a11ec71d80a10aee02da050c003000a38ec02788330f0208a404888e320c20bda03fc6d500fe2b7c050807e810301fc05480a100061b540548031146a02044f081970d3a001473f8675197e033c38e8641081e1ccc29684f0819f000c36a8031146a01fc14684c50f021cd41bb8a0f063e0532054c0030daa1a7433a843f000a02260638e7f0111020636a869d0cea0204001843f000a013c5298431095e02a45388c3d0a3e031e0018005009e294c25784311cfe14d2054c2910c82018a040c07f0102028612884c481031b5434e86750f0243541d38691001e113c24588d509ed01fe34e86f680cb000c0028b6f1cfe1d7a00bc0050746005c03280e9018d01d62ab8d3680cb001400b83a306c60a64419853f0006001400b83a306c60a543df8309049a02a400a8075130a013c7f7878f03ee01942ab848480eb000c00b801507460014027808100ea0d9c39b8e3b00fe1b8c1b18833052a15dc29f87bf01e2036c6678a3513c22914647889719a501fe1d18005018e01fc17087be80eb000c00b80150746001403a80c7019e1b8400780ed01f225a405040cf800600141d18017002a01d4063807f0f7e0c24070808101a620cc8768577030a131427080fd025623e419f8a6914e227e450788a51a1d01d600180e101021bf41d1800501521b8c1b1878710660a54270853f0f7e23e40788309172633cc4a68a6914e2283c51a807513c102061d180050db620cc0c284670a7e0fb4063807f2485005e00a83a306020c2400b805d8a321d0402cc0cf11c5005e00183a3060e005c1018015199e082c6ff8ff1024e016402e8d7b00cb000c53d801501fe001402787af00c901760018015002e0e8c183820b1bfe3fc40938ccf00b229ec10180ff000a013c56684c500ca22e41b3809480b3000c002804f0db639fc4198e210aee13144798a5310a208e200bc00307460c041848307002a0014027801703f60b8402e8a691cfe27e450781c70101005e0018017002a0e8c1808309060e077c1078059150a01dc47c8cdc80ef000c67b8b930e7e0faa00bc003002a0e8c1808307000a01ec03b80a901ba0a7414a883306ca0f14170815706b61ce400b8b910a7d036e184833309b60842054c07700f60e8c0028c671a420a641b1407980063f0202cc3a3002a0c041998887060e07ec54f822d18d601e456684c504da01641f64079910e0e8c180833f060e080c184801505ca20cc35486e1001e0594070875d11f22e4c6798003000a013c3b28a7714d2333c5388a351cfe27843ae8e4f032e23ec0a688bd050a110c0af4065800629dc53489f9141e0d4c5508aa880bb084408288e280b3121c38e4015874601741838015036e0a541b08ff0802b019402e801500b20e8c18083070c0e319c1e2809480b3000c02e8065074600546358654802b000c03283a306ca01741808309060e077c00a80dd04060cfc44380a9012a003c3548495092613dc4b4800301b61d0447188e916de22cc02c8a7514de0bc452840599c7a18e42908a6c802b01941d1836500ba0c1c02c801500f202a44e483ed106501e600183a300ba0c1c00a8065060237fc105800f02fa0ba46bd40158746001403c807b002a083c3778269106501661d18365060e001402c8015027a01ec7fd820e80b302a402c8adc827b000c1d1830105d23482032c3a306ca055c02e8307000a2bf409e814b00ca056426280191bfe005403c8e4680cb00c402e813d02ae2bf409383a306020c1c002807b00ee0a74147820b002e20cc2bb8cdb0c2e106c27a84f906de000c002804f06b6304c71d875f1b0623cc0328a4482970e8c183814b02b20a7429f88328297000c1d18365024e0c1c00280191bfe06cc00a80790302107c87785ef07ca1ccc569814a82b3083c36d82910c8220cc2488acd1ba904f6001815715fa049c1d18301060e03741018c6b067e08ac2f783e5027a25a4399814b800a013c3b28e3b08f61d7c47c88f310f221442608e8b0a6d04f6262883309ee1b845f2405d874600141b18003027a0e8c002805d00f60a6414a828d1066319c3df8d9b029614fc07b873509de03c41ad84590c9a0f8c2f68cda8297000c00283a3027a017414c8c67052a366c3c7405d9fe2095402e85e4827b0e8c00280e9827a0934074413d969a0052074c003000a0e8c03f87bf027a20cc6bd80e901f2003c37082e881d30524050c005074601fc3df83090342034c050874111c623845b78bdb1cde))) (q (ReplayFast.packedGroup 6 0xd4248841d09ba36fc08381d8806b011402081e706421464313873d11c22cc419380e300aa482401a8e170aa21abc518889f0ec5015603f8016808b079c19085190c4e0c9c4e880e30aee034476387e31b0501060f383210a32189c39e88eb113a23a442f88e3064e2744742821501c628cc251816701e201042bb8ec709ee289c1ff843b008a1ecc3fc87e30b7a05ac2ed81988083038c0f38321064e2744519816701e2128c28c86270e7a23ac44e88e910be17c47428309073634640c5855100aa0ffc207843b008233a408d852309d621fc23a814f8a8e013a02ac1e7064228cc28c86270e7a23ac44e839b1d0a0854193892d11d2365c42f8d19029e01540b4816713a2038c0d681d880ab128c0cc87f70ff21ecc0228d17087a087c02a86b705b5059e28c86270e7a23ac44e88e117b623a44598a2901a237f47d58f7107361adc35a8167043d079e0f38a0303ee07c20f3c0e31d0a27fc19689cd012236fa083c1870922041a0d6ce8501c607fc18480f116ca1f6427b906d035a079c9048b33009d07c628c89ff1d0a038c18484d7119e07c40fd8a09040e2384265885b140e283435083f8840f135c74280e306122cc45ed82071612138a103ce8501c60c241fa8005241216143b641fb89ae079c6fe88e101a62cc45ed8305187a0ddc1fa8bbb118507de26b88cf1d0a038c0ef82030fb2189c2048d5b11d22384459925e83e3038c190832d139a03b418483050742038a0edc54f009d06be3138d61081223845ed8fa91f5e1b1c36481ae822f038c08b81db009e155c0718017241215f46d841e78c4e3d7a08bc017022d076e50589ff065a27343ec80e3000a482408b81db14060bc45978d6083b703c431385190e7a23a447088b316622f8446941d981e20cfc18141d581ba222403441cf8c4217ea001c0031e69072e00182f681c7000c07141b7800610020dac003086106ce001846280bf000c02f41a9800607520cdc00307a5061600185628303000c7ba417f80061b020bec0030ce1058600182ec82bf000c1034159800608ba0abc003199d055600191948297000c123414780062a3a09ec003230504e6001821a8257000c7d64127800625d208fc00306b5043600189f8820b000c4a640ff800628d207ec00314ed03a60018a2281bb000c53d40db80061e2a067c0030e7102de001878e8153000c529409d800614b204dc003148902260018a0e80fb000c4f04069800629c2028c00314d1012e0018a84803b000c0258a4500a2004c2f584f902520ebc00e8399009d00760018a450aca004c094875f11e62cc40348ec5003a091c5fb40698aee06b408f889f0eda09440a1837706c90146001804b148a1594009812900a215dc2be804f00d21aa40bc8347049101a600983af00960144094857d009e15dc00ec36f00d21a44600801d1d8501a63b18c43011501460018a450aca004c09486590dfa01f45f48c2d0ed21db42038a2306ee022403481bf103a2314366809b00a2090c0018565129a1d7c69588f911e623f40cb8879113a278402a8dbf0cda13044fc8a0f036208f204dc00317d2288c3b6837700ca25343af8d2b11f223f40cb83b1102222744f080f11b7e19b418389f9141e18ac0ef809c811334a477f407d80062fc4522404b8006291400981291502294c2188028808f30b420381828053129c2b2875f1a5623e44798197031e21e44418b31170a130c2718f3717d2101c15f40138006001402780290096004c023807d14a639fc594407d86de0014027802900fe012c0238519010223845ed855700f902063a08c930642281a03ec36f000a013c014807f0096004c023851920ce248c5014065832a34aa023c00314e2155c28c800314e207b46c1401386de000c03f83af0026011c03288e301c633ca032c00516d6013a009c00300260854025807f0052001402786fd14d239fc1b780651092011c031c003075e1d7c47c882b141e29c42df894d1446038c164807d0f9e07040e480b705520654580404780261b5441980250989004e02386d520de1b542628781008e018c3f28013008e01fc1d786d509061c74137850480c7012c01480030ca5012e02386d5000a1a44013806315ba131479f804b106619ec3d840638006011c09c843f000a022428c80470daa04e4002804f00c6185c0bf406380c61832023cb430cfe01fc01486d5000a020404d8add008e02a438a804b0a32036a04dc0810a3219fc03f80290136033c06dcc51152a286c6498a1c819f020428c867f00521b54002804f10660e8c63382a10aee1c54067875d11f2220c5c9874106120c040698e871496324c0aa40cf8746229c06e409b8102146433f807f0daa001402782bd013618341ff80cf0fca37543c081850aee036c06ed13f0601036e28c83af01b6312c7208a17191e302a06dc0030a3238ec26884af09be1cdc3fa80e31799033e36a8005057a026c30683ff010219fc03f804f092220cc2ab85190eb623e44418b93152a150416c856681371b54324871518ce1de4445877b030e123457c86f88103000c5a181470cfe01fc01486d5000a013c32c86fd14d2388473f88f911e623f447f882b1106214444e87ab019e02042e180db14a610c4063853722d6026c75e846e81b7000c0148a690dfa1b5403f8b43000a39fc027867f1c4223e441588ff0f56) (q (ReplayFast.packedGroup 6 0x6de73e8aa1206106a61548fcf03b906966fc856b1f3505163738144834330046ae41578ed209dc2da402b90b62cac0154155836a386a0a2c1f10ce904de2c485870ece1c341308fbb026e0842098ce6b01c504963128621021902ae23080aa8227190427440eb8706060a053ce6b01fd02760d48ec6806312bc01880a8807300e4094815701fa04c404e80690b8e0144399801b1622026a04ec0390252006c098815700a219fc39a87331bbe026c04e80750aae12a432086db02261e1c08b875f1aca23e40dd88790b0100e60ab8051007208b204ec50d013500e603a809d02ae014432080fd026208d401c810d028a2ffc04d812509520554075838f014e05040fb816f8832076a053c00f014e0eb4100415582de30940fb84e8824b0144320867f0136143434586890aca2e9c2b284c109860f9409281a107ce05ea0a2c09b015206d490d84a7028a21d444a85651bda3a542da87690842196c670414596621f3432d8768807300e403a40f784061b3a01cce6b013a055c02887350112191411a810501fe03dc01c891901d2183c07dc1df016100e615180ff00a21cd4044809b0eca1aa435086dd01f6052c071803881f703fc1018155007a1b6418380a9036a01f406982a681ef19fc0ab8051013a19143b280f701f6036c39140fb8dba129207bc6450eca036c38d409d846a04c40ab80fd013a03dc345868901361d9400180fd00d207ac028856505c60ddc0a58dbf00fa251c39a823881ef04c411a809d01f603f404d806903d60d9c04483af00060514074838d06720c0426e834901f203dc0ec8ff1001e07fc0adc13b0aea08220a2c5c7020a051448290f301aa39241c1815b030606fc4368439227602ec47c88fb10563bcc3e788bd05ba08f40d2845e828b1594344868b020a2cf45b78fb3227610e40888227028a43cc06a8e49070606fa0a2c1ef020a241c4858cf7113a38645cb842f0856109426485b50b7a02e42c4839281f703f403480fb0135027611a809b01fa04c40ab810d013a03aa07dc4a90afa3aa2075cddf0d161a242b2875f0256359447c8bd3037a3bcc0bd409d875e043407e8069046a026c098815700a206dc17281eb215201f411d809d1c2e242c44e814501d604140f282270871027604d84ab095a0b941d781050b12161c07d809d06e643cc4838cf70c56323204ec09b095a04142c384ab0b1203ec2bb81eb215201f41c6862b0086027464684f1116e0ffc40a873504a6022411581e88477171c75487cf10de16242c38907115e43cc1b9862b209d07ae05481b5244106de08680fd00d2171c0018235013604c407481eb04760e141c1823f16be3a4c64684a9095a12ac2538587115e22dc0df81b9033620a43e1883b10ca1f7422f81a506ce02240db805b056e039a11fc0690c56043211dc10d00d203a40f5800318fe0d9c0db40c1850a030211cc0ff032e0414044831f1a5605345e985890b0e0dfc05a8008846b055c119c73300a104c60ab80510262088e399809a82631434098420182860d92098c223025239ac07f872902ae03f408280750d161a242b28ddf05960b343af88f911e623f443c8b31113a42fc61681311dfe0dfc100422d8e6a0222111c15306de02220a9c2c9002e03a2098c2d301fe0414879876b185a2e2c3b6822d046601a4362818f0afa043c3f78223028e02ec0988153109108ce3b586c5185a2e2c0df422f812e03c48f481d8828f03fc082876b17161aa4362818f028d08b661682d10ed507660fb81d9001d08ae18483231d7201f2114c08901d2038c68d40c381fa01a400180c32059055e2e88156831f06540c78008828f0ee408bc089028e04ac48c810c817b18e431f89f680eb03f434180dc808b39ac0448005008a2db400d404599e6022200ac0891cd6079c00a8a07008a004c506868d0112314454b40458112282400a8a070c36006c02280e100e9011673581170111005602280131cd627fc044801b002a27f42ab80bd1ac501160228e6b01120014112c03f0035088638384650e19086e00984e084271924101823e8003000438741ab8af206aa108c4890569083e1658bd680cb15ac03241038b06040a038c69100e105a66658168841714bc2d2404f8a9a013a104c545009d081e2a4804e8287050c02741ff889a013a0fdc571009d04ee09d804e8283050402741f78b32013a0f8c451009d07662ca804e835b114c027416f803210540b74001804600020d5c55307a106661be832883171c9c1fb407b80f6165a0bfc63f035505ee01082e682d718e4272416987f22cfa08dc023069904561ca8aec820f1b6c4de40d19e82041203fc01302fd01563f48104808b2a44044403591b20432002ce8501c60c240f38321064e27440028a2f040600d4519851910b623845988bdb048a034402287bf146d01161228a29040621345188b6501a603b47a88bfd09cd00d60718e8503ce0c840028a2f04060c9c4e889190d420e8436c400583ce0c8401a800500aa28a2002c04503ce0c8428c86270e7a23845ed88e91166248c7d58005009e1b1c293405583ce0c8419389d11d0a038c6df81d906ee06b2002c04503ce1464313873d11c22f6c59888e911660c9c07182e5081237f44918c3d009e1c94259800502f648245f982be808336fc08a81d8806b079c19085f1064e274474280e30612) (ReplayFast.packedGroup 6 0x186c01f4043800e014c025873f11c62dbc4b2800700a6012c39f88e311462dec4708b3111d222cc0c285bf17aa010c4738c2d16de400c6fc83708087014c0038761030a012c39f88e1166223a445988e311462dec55a8b6f200637e47fe825517ea236c021815d0a32097a021c04b0e7e23845988589229e1db4475889d173642a4481824717323d2c2a88557008604541244053800e39ac0298a0914e601640f68a2f12821cfc0578d3511c623844758b93027e15ac0c98b6f1662227411b89f3143a400c616837706fe14646df894b176a276a029ce6b000e033c25d861b0e7e238c4518b6f16f6014c5088a371bf202bc3af8a8b0aa2155c12c804f040e06b40f8807f03b2003c2088187246602aa03fc87104a228941b283770189014e30d873f11c22cc447488b311c62dbc02989ff200630b4072825480a7186c39f88e1166223a445988e316de400c03f825500a61464616825f1451014e03f84bb00a501fe30d80e480a7186c39f88e316de16fc45190030146014c4368123103a04843ea88e1156a2cc447488b304aa2fd408784bf17aa214c4148589185a3b043b68e171462284c354837702da090c44f808700fe027c4f48259004a406c0458248810f284c4378087041209641e784610e9502be34b85691a6d027e25a8557089214e203fc729013e01fc2f140878aae0c9203fc1c703623d2405783d503ad0176124825910e101664a091550a3229343a088e311c22e4c5b78829166237ec73e9003080e043c1078bdb16622c2c923402b80b21cfa003c02b02c2001c302821a80570894003c05d000e2f04535400780ba021c003807f02be1cfc47188e911c22dbc6cb8b311f4a37e406c84a30ae604bc3ae40078dfa26140038aab0055001e37e8007152d04be33f8693062a05940ab40f9840603e444686df001e0e7c603408780ba155c2be816a80ff017437e81611b3901c6349855f1a6d017601d805d14fa29ac26588e311462dbc4148df900e201fc545407194d6400c319895113f6071c097905f045901760438e6b00e201744a48a3302c21cfc69a8519172615440c98e5705f2288433f80e106ee080c0a28027060e092420881dc82af0514331405d810e39ac32480db00ba1b4c35f867f1691050e324820301f21a841098195001d04b6598837d17d21dac5c5817309b207f207cc14101f207dc1d081770311021e735812d010e299a09dc37d049504b673580710076033c0968c19129227dc519873f038e417447188e911c234d433f80e10d321a5c4518b6f1052204c5988bdb0aa2426c013819f200e0b5c7818121049213e45738209061a39ec528412d9cd6021e06d80870cfe038436981c2823719dc187871b051a0b12038c03b025a01c451685570a32419a038c071025a299c3248a6b058615f428c811b0e8104b6038812d14fa01fc19b8a8a825b067403888e311c22e4c5b78b3117b604b409d864901b61d74270867f0da61afa09dd0030ba62524519875d05f2163c66e867f0d2e0ddc1bf8d95004e044470081bf04060cfc236858d060e003c3b480f908fa294438b8e42825b00ec4718b6f2006174c475889d11c22ad45988071025a25241e585570afa39f4510840702222fd40df85191dfd04b6161864911c62dbc3ae867f01c2359c096411b91d622744708b3111c62dbc71085570cfe055a017cbdb166212bc2c58abb170a2c2c203802e81e72f6c5988509095e09b40f58dc6810f021c87a4071810e00fa01dca07178203cc10a803b1422281c0a18e6b155e18cc4ff8a0d13fa281c492873f11c623846e888a316de2cc455a900317d21dac5c585770d52068469b82cf0aa2081c09d80710e22046c2ef4143940e155c70840f3940e27947f388e316de2ab450389e51fce238459888e316de00ec4fe8a11124a28340a18e6b13fe2abc8018be90ed62e2c6e8857703421d72038c0f3168601c20d0c6a9019e17c407086850d2e043c46086cd04f206840fd81dc8287281c4f28635007d00ee5038bc1140e18cc39f88e316de39ac506803f0eba033c33f80e1004e05140a186d30786003c9198461034206ec01d426d966209b41688aba84db2f6c5988509095e371c55d8b0b214e0a2c0174029a43600a2135c18102a61f32134c1c9201509862ad8d72805304a40da8029015101be08686db0f0e01ba053c07d063e029a12fc59321ae448a107c20f0661096e69a815105d5096609d8b43028509562df8bd506e1094e49886a7174228541c58a26849b1d044708bdb16622c2c1974137894604da124c1d903bb07741038141001d091e28e89de806b179c01a42458a26290a08ac11513ed090650084a7140508b611682d683d315ec0f4423f80760fb211dc587047508f64ff88cf08ad08ee0c783b884731ae402340d181a2249211ac14b0ed508b61048120845712a42ae90b28093192402442279b2a28844fb911114dd00be01786cc842319141fc803d053e03da060ccb71f6a1ab4239817501810826165839c83df01f40cb8105024e07bc0cb82c10f39065615d913c8133065404c4201808a0c24098831d02721efa0ffc68f190d05e678e89fe8287050c0a081788183030457b41ef893615ec2dd41eb82ea450205fc057017d07a62bf81be83cb0de41b541dd83e208220dec55b0b59050e09d81bb1be6050a0ddc1ad0ce9)))) (q (q (ReplayFast.packedGroup 6 0x4320800f00b2018e50089ff1d9a280a02cc519000201643a088e316de2e4c860825280330504106801902dd003e43981d9001d016628c874111c22f6c59888e316de1d7c2b2922f23f224c4132858317761aa4077829102e238aa007cbff001e050472d8206806300b4018812900d2026c2b28e6b01fe00743af80fd0072000c47d85c70efe36c445e85770cca10fc02c405da0ce28da029c25900a501660ad81da806300b40188a470b3a0f22018c6fd000200b473585d10a32440c018405390e2396c12440318e8223b43d588e11662238c4148b6f140224c451f8a2703961d746fc80d502324484616856903060e5c3e880d704c6065c036400d91c623845b78b311bf20032008ca0b24a608dc518400d9f420044006810e805b1ccc000c03102c2001c028802d003600c406e821d11fa227447d8d9711f223cc34685570112041406784bb000203fc80581c100a603f40a9826b0192414425b84b503ae07843e881e90132128c2dc4053816e037400d821d11fa22742ab804b036a369c054404b965a10a43f2819102b100060038051011200c406e868d005a006c10e88f904d223ec6cb88a511e604141d7800101fa09ac7e28dc3096e12d40e081d7103e326464b86b1055d00060038051011200b401880dd000201a400d821d11e62144372804b19e2031a025c0690cb20ebc02880dd0d1a006c10e88f904d21d9428880e9059210cc10e88fb1b2e1a3464b8c99050223e441b88a5055e207c402883d118207d436882ef00ce0e22000c00100870f0407e40018036155c346821d11f2229447d8d9711e621441d785bf04fa1bd463a8d0f19ee224432c84a303fe0fa40004031800e00b400d85570112014408280cf09761bf400980390302054c2388c4511f223fc25b84b50f5600c4021805301fe41446b281c70392070415481d70095014e31b806e8087229400d8557002600e40448153188a12d425b80fd0dfa041425d82690bbe2aa4021404b90461f4402540318036155c00980390112054c62284af0152229437e810500d2343c086803101fe018c6b2809d03920704050807c806300c400d404383820aa40eb88230fa2010c07f9051009702640f14043802600e4044801b0aae054c0188c44805b001c0288e6b005a04f40b080ff0252022406e8aad11fe1eac0f988fd113a23cc59889b1021a3ff402181b517d21db43b480e906ee1aa403981391c02021430a8307067e21c480d88a703de022c0ee404382521a3429481c1155a23e413488f316622f1447f87ab03e623f444e88fb117a365c45289b1021a3ff408280c101fa326435c81b9101207d405880e9085a07bc07c402d805a39ac06d800700a2010c02c800700a204a4735802d008603fc02581b517d21da407486a900a6185c5de404b81fe04a461680db0112135c025875d11f223fc41588370f5601742be85870c6e04340a180e9029608a411a82c900ae39740fe405d80ba014e31b810c809f0964230901b1aba058c0ee804f035a07c411f40438c3a01a2016ce6b01b6001c07f8129011201440828053036a02a40218069005a01664828b6f03661d7407e867f009100b603480a9036a036c07f8129194a2eec35483770296012c1f8875d021a04e447c8e0105fa0c1c441833f07fe034c01684e6809719fc0248038808716fc0258907120a243467b8b6f0f56470402181f3037e0dfc36490e5175d012e2df86fd01aa30b45f484070096011c0dc83f10eba14a440f88f911fe07240e082b119ee1eac14d83bf0816099c0c78209096615a462240539cd6036c00381290112014c02c890500f101660288b6f0366016407e4079800e39ac06d805301fe04a4044805100b200e407e818107e21d74343810d11fe1eac02e857d028606dc0a5814680bb2fa43b480e90d52246202cc0ff020a012433f83f1021a19243538fe301f603a2024c6d3004e19d435f8cbf0091014e003812901120144067806900a600e407e800300f21d74294868715e2393c47c88f3038233dc59884bf06aa385a029c0ff0112041425d8053120e2414486882b106e2dbc3d590031cfa37e43af81330aa2155c3eb824904b221c4074814b0452397405f40538dfa03fc09480d5185a014c1f8875d0a52043447c88ff039233dc3d584bf0306207c15881e3076e065c1bb814b1b7e01f2029c0ff0252041434c8697009615dc2be8259040e15440fd875f1aba23e447f901b19ee1eac1bb84bf0475012e34b86990cfe30b406a876f0ed2011c0c781bf0d52043c02181a511fe12643d5818c8087400c73e8df90221003672480ef0ed21dac2c380ea800f0034003804b044a010c0038a63001a299c0258a6b197a2cd454d88e116621da40ba88e316de3e944748d9701aa37e4138831500573eec444400d800e010c531800d002603843ae88f9172619aa006c043000e298c00685571b8100360218e6b145a29ac37e800714c6281c49e802b0a32455c52580810232419c72b806504ca238c47680530ad2064c33f839704c61aa441487ab1436325416f86910376096400680ad06a100ae5168a630c4e29ac69a802b0aa2064c02e8a1a80a729ac53188e1166203544718b6f1bf21f0c49e8b7914ca11c407087690ed600447d0858901060c52021c0070086006c02985571aa229bc00980e103da34da029c0430036) (q (ReplayFast.packedGroup 6 0x40e42fc840d033500ae73580030129009600b800c803f003400d8013003a02a425780690006037473580ff020a00541d1873300a216fc34689b1155a232456188f9106a22bc3e7900b04d2025416686a901e90076009806900060374735800d016e2344021400f948600dc0074013801a010473580050036004c00e8261147d0076009800d1cd6001400d8621007d004e00680411cd6001400d80031486156c1278d3480232f144938591037d00360018e6b030a0034082808901fe0374034813d0d660044074814b03320b1c17184bd044500460018185001a037403486b3027a39ac07f80890e66026c0088b150aca01f43af82e311f60ddc6cb8dbf03aa0ab4086400d8026000c0c28e6b000a003400f82270056238c4708b6f10522cc47d2802104ba37e42c48039224e2f145094013800606147358005001a007c10a824f003a1cfc08088e311d223845c9812716de365c59880d104ba004c2c484a30ae6012200fce6b000628245578b3514190076735800d00060614002824f0e7e2384598825d11c620a45b78b930042162428c801300a60072009ce6b0006365417c8a32801b004c00181850082003410a8e6b000a000c4a3874111c6238459888eb1736007c44e8b6f167a31dc314802513fe28345008179011a0354030831116690096735811f128e00143a088eb1736007c4708b3111d222cc4718b6f05ca01743ae8fa50d662cd42a5869306ee0bfc0ef81cf0c021c9c12d8257178a0092006c003030a39ac00289470e82238c59e8c77128e39ac002874111d62e6c00f88e316de017459a854b02ea1d044718b6f11c22cc40068053978a0122020ce6b000a011a009c2e5008239ac00280030a321d044708b3111d2217c4718b6f172604040c2805900263e940018e6b194a160c02a8ef904720a1a020c0411cd600140018185008e03c473580050006093c39f88e316de01740018e6b049e1cfc4708b3111d222cc6cb88e316de014c13d876b1d820ddc2bb8307163a13da029c00300a5011e39980068083040417282150082011a02ec00315790166001805914a1011e00181850026000c1278e6b000a14643a088e11662238c5b78b931f4a01642c8805d128228bc8aa8047050d017673580050a321d044708b3104be059c5e2839080b339ac00285190e82238c5b78fa511c22cc449a8a291bf22f1461680388027000c1278a6f0a02004c52840419cd600140018185049e1cfc47188e116de2cc40208dbf06ee1dac029d0c11e9901067638c1309220102027d12504990136013824880933e946fc803981b206fc24b81108047133c0388008804300840118bdf125100d67d281d322760442015c961153627ca006c00d1669009601a8003024a2df43598b3511d223847608d97166216242c3802b06e500363a088e1166223a46cb8621001900763a088e316de37e4475889d11c22cc47d280d9003a28748938e49043e02344a5401d8e82238459888e91b2e2cd4006c1370a95000e00185f1001a04c4735800501fe045c044831d063e1b4c36d86a1021a04e403e803902521b64216837702a9000e00681310092000a009c5090039000e009805d0006004c0128e6b005f03fc3998010804b04040018013036a02a40348129011204140068131019e014425d85bf0292187420481b7018614ac3548e6b025603fc086804d00ca00940178907120a20ac4418cf716de400c6278bc30266043c39484b30662068c3eb8b12805f0034098876d113e0ddc027401d84be06ba001c01300ba01640098129011200340988003215203fc01787330039000e094830900a6026c2b290a901fe007401c800304620ddc75c4059802602240068131019e016402ec089014e003202cc3091d8e304c24880530416061c75c40539d8e0c240ec90a9025613740864013801a39ac002400d801a006c000805300b21b6c14883ff002602a40a480ca802700340098053007201140a98e6b00360174080800100b2003426b810703be014c73580ff002600e407e804502a6041400d875d20a223e441b851101d200b479882f3013605c40498f8f037a3bcc18b87da80bb01f407f81050eba41442ab819711fa23fc05a8d65029a22743d583bf18e2049c13f81a70b6e127c1524059801a004c02980fd00d2171c022815300360004588822280a70034328801a8093004c00b4031977a2a6419f8de91c01002e1d0800a805f01a408280fd0072000c2e3875d11f623cc45e8b311756110c332858f1c2e43cc14284450a6206e4104853280531d048338e5711c2158401780f30871006652a8a4709fe003e2ad9066801b003409480190afa155c0448105000200c432085f10ba239ac07f80db0ebe05f447c88ff0d5220ac3d5813b001e03a200cc00d0252022408280310be200042e8802d0136159473580ff0ebe23e447f882b0f5604ec0748019002300a404d400f87f2363c28b8290801b1944735802d0a320164018802d0a321d040078e6b01b60004320800d00c6238c5b7875d0cfe00440248565245e24c408c8a268093419c0e5810314510046369811a801b2384598851901b619045ff801900f6166c00686a9155e1daa006c0d111c62dbc5c9875d0cfe0124008800d0232284a00cc64100a6044c0fb8018801f39ac0168519001e01662ce805d1421003e0168e6b0062) (ReplayFast.packedGroup 5 0x238c5b7875d1c7a19fc010801b0ab6290437280270d222b7408e40218cfe15440068003148e465c2ad804c8033010473580050006290c00c8a7d00360914884401d8c72007400d8e6b000a00fa00ec01d003f006431c80190016004c73580050e7e238c47088ed16de20a459887ab0042007a00ec003030900663b2800b002639ac00280070ba200342f880031292365451082f905920b1c058882b106e2e4c8658217040a015c3a08847021204b2005c013001a002c00e80410046006400bc3a3002e1b940154023801600a431c80228053007400580131cd6001400685f10006252452885090051008e0098e6b000a1cfc69a88e311c223b42b08b6f10522cc43d58fa503a2042c5e28022803b39ac0028007001a000c00e80bd004b0fe454c8de9007900767358005007e002e001801b003a010c005868113f5002e735800500060104005804300662e4c470801d0026009431d803713da248427f8343168e449418c4043803a185c020800b003600340098e6b000a001c00183f904062a640188de9060e141c042906706ca15441d680f7114e19cc0a74037803a002c02080250c7639ac0028007001a28e44f583f90d520992012c0130006290c7668a50803b0104005801b0006061400d8e6b000a1cfc4718b6f0026007441481d111da1eac4708b31003f042c029401d800629f452182b314a1002e0058e6b000a001c001801d0179002e020800d1cd6001400380030e7e238c5b7875d0cfe007400a811f0016055c8d3401d8036003400180f90421005604b822f073e0762009c0031cd628cc31c8e6b000a011c0528a26801b000c735800d0036005400e80e30026041407f80dd00d203a4164801f019e026c2e890d30ab62c4447c88fb11fe0f746b285c90b9620dc4418d970f5602cc05c81d703c21ffc3ed8025006e17cc177805b06f6079413980e6806f172c02181cd031600dc87e4043a0f244c401bc6b503c90096349869502f5007e009806900060374311800d002a007400980e9059201a400180dd0036007c05484af046616fc769401f801a005400e801301d20b24034800301ba39ac07f810501c6006c00f807501fa017c3ae85c70d5623e43e78e0919ee01dc25b82ab1c3240540d4881a803f39ac00180b70095007600680151cd6004c07f8025003a0c2418f807d1cd6000c1d18301012a03b44ab401d802601a400180dd0c460094009801d015201a400180dd1cd603fc00680150036007c04d90d30ab623e447d88ff10f233dc6cb87ab18b601f41d1802b0d52255c25c913102ca03b401b830116222f4c19f85cb02f604341568220806f12e439382cb059a))) (q (ReplayFast.packedGroup 4 0x3fc044800d0be2002c08682ad001e203c42488cb120a07145e287330136004c25490d30ab623e443c801903720054404822b017607e421a84c68033000c00280dd10fa033200ad0d311e621442ad84a9026a1fcc00a857d0a6d005600280df0111004e735800d001e2124002810d0006037407f80151d6e01f2007c00516de1ccc3af856501350016735800503ce00140018a0d0c720014006804500761ccc002800f1406000c5068045142239ac4ff873f11c22cc45e288e316de24945008241227613fc027400f9cd600144ff8003141a003c4f282ad008a284439f88e116622f1447687ab11c62dbc4928013155e374483c83bd188e00e2009c0050e7e238c5b780471402434c0018e6b0e7e001400789e5001a23a44ff8a0d055a204c0488015139a047c8de817e801f00140228a111cd61cfc4708b3111c62dbc006803b001e280c11e80031cd600145068045142216444ff8925001a0fe4354876b1f4a1ccc50081d30621003e0068005000639ac022803b0c8a283450889ff0e7e23845988bc511da1eac4718b6f124a002c557876b1ba241e43548ccb02d2367c79f81650071002e012800c800f0fe41018a991bd20ffc03540058006004c0208005003e00740078b3a800b006431c801f00320034020800b1cd60014003873f1a6a) (q (ReplayFast.packedGroup 3 0x26c0008129003603740068bb70fca35d41d24009800a00040948017001900060008765001239ac002802e800f003400280a90006037473580ff020a19145de86a900621ccc04d8507094e001c440888316de241c01a801080131d94735800501fe0224082800d0be2002400580e902960b2405882f906ae077c4158219021a003c2e8907102761aa4047400b800a000c00480dd001e002c31e810c801f000c0b040098eca000c00280dd1cd603fc0448105001a17c400780e90296000416482c705f217444158837027621244238b6f16621d743af8fa5178a2e2c3f6869302a20022007c00105ca000c00280dd1cd6) (ReplayFast.packedGroup 2 0xdbc0018e6b001a17c4002808901fe03740008309026204ac18f810d00fa10b41008e0102520ddc00380510d1a0552000c005000204a400d802d0136434c47e889d11f2220c43c8089001203a4164800b015206ac588400b800a39ac00180b7005a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2398580 : (runProg 6 (evenMask 217) (s2398580,get4 s2398580 0) p2398580).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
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
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1807 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h36 h48 h58 h59 h61 h62 h64 h93 h94 h100 h102 h112 h122 h123 h126
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u29 := (R u93 Z1428 93)
  have u30 := (R u94 Z1481 94)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2398580 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z3491,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z931,Z4052,Z931,Z931⟩,(R u36 Z1748 36),(R Z2619 u59 59)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3718,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1120 7),Z1979,Z2754⟩,⟨⟨Z527,Z3880,Z527,Z527⟩,(R (R Z1371 u89 89) u123 123),Z2227,Z2869⟩,⟨⟨(R u71 Z727 71),Z3968,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1544,(R u48 Z2387 48),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3546,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z973,Z4073,Z973,Z973⟩,(R u36 Z1800 36),Z2652⟩,⟨⟨(R u1 Z385 1),Z3775,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1158,(R u48 Z2025 48),Z2792⟩,⟨⟨Z577,Z3905,Z577,Z577⟩,Z1388,Z2252,Z2910⟩,⟨⟨Z792,Z3986,Z792,Z792⟩,(R u93 Z1572 93),Z2427,Z3328⟩⟩,⟨⟨⟨Z141,Z3610,Z141,Z141⟩,⟨(R (R Z1025 u5 5) u29 29),Z4118,(R (R Z1025 u5 5) u29 29),(R (R Z1025 u5 5) u29 29)⟩,Z1860,Z2674⟩,⟨⟨Z446,Z3818,Z446,Z446⟩,Z1204,(R Z2138 u58 58),Z2819⟩,⟨⟨(R u93 Z622 93),Z3927,(R u93 Z622 93),(R u93 Z622 93)⟩,Z1410,Z2306,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨Z854,Z4008,Z854,Z854⟩,(R u94 Z1617 94),(R u57 Z2493 57),Z3382⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3658,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1073 6),Z4139,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u6 Z1918 6),Z2712⟩,⟨⟨Z490,Z3858,Z490,Z490⟩,(R u122 (R u94 Z1308 94) 122),Z2192,Z2840⟩,⟨⟨(R u70 Z677 70),Z3946,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u94 (R u93 Z1462 93) 94),(R u62 Z2339 62),(R u62 (R (R (R Z3183 u30 30) u58 58) u61 61) 62)⟩,⟨⟨Z899,Z4029,Z899,Z899⟩,(R u65 Z1679 65),(R Z2565 u58 58),Z3428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3501,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z939,Z4057,Z939,Z939⟩,(R u36 Z1754 36),Z2630⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3724,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1129 7),(R u71 Z1994 71),(R u62 Z2761 62)⟩,⟨⟨Z531,Z3884,Z531,Z531⟩,Z1375,(R u36 Z2231 36),Z2882⟩,⟨⟨Z735,Z3972,Z735,Z735⟩,(R Z1558 u29 29),(R u48 Z2392 48),Z3308⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3564,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z977,Z4092,Z977,Z977⟩,(R u36 Z1804 36),Z2656⟩,⟨⟨(R u65 Z405 65),Z3782,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1174,(R u57 Z2070 57),Z2806⟩,⟨⟨Z584,Z3909,Z584,Z584⟩,Z1392,(R (R Z2270 u100 100) u112 112),(R u57 Z2928 57)⟩,⟨⟨(R u1 Z802 1),Z3994,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1578,(R u48 Z2436 48),Z3337⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3615,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1037,Z4123,Z1037,Z1037⟩,(R Z1875 u5 5),Z2680⟩,⟨⟨Z463,Z3826,Z463,Z463⟩,(R u57 Z1220 57),(R Z2143 u58 58),Z2824⟩,⟨⟨(R u6 Z638 6),Z3931,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1414,(R (R Z2325 u105 105) u125 125),(R u122 Z3090 122)⟩,⟨⟨Z863,Z4014,Z863,Z863⟩,(R u94 Z1629 94),(R u57 Z2502 57),Z3388⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3666,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u94 (R u70 Z1091 70) 94),Z4150,(R u94 (R u70 Z1091 70) 94),(R u94 (R u70 Z1091 70) 94)⟩,(R u6 Z1924 6),(R Z2724 u61 61)⟩,⟨⟨Z503,Z3862,Z503,Z503⟩,Z1328,(R Z2196 u59 59),Z2845⟩,⟨⟨(R u7 Z694 7),Z3950,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u94 (R u93 Z1509 93) 94),(R u62 (R u48 Z2343 48) 62),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z905,Z4035,Z905,Z905⟩,(R u36 Z1696 36),(R u122 Z2581 122),Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3510,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z949,Z4062,Z949,Z949⟩,Z1783,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z368,Z3739,Z368,Z368⟩,(R u71 Z1144 71),(R u71 Z2002 71),Z2766⟩,⟨⟨Z552,Z3896,Z552,Z552⟩,Z1379,(R u48 Z2236 48),Z2886⟩,⟨⟨Z751,Z3978,Z751,Z751⟩,(R u93 Z1563 93),Z2399,Z3317⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3570,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z986,Z4097,Z986,Z986⟩,(R u36 Z1811 36),Z2660⟩,⟨⟨Z425,Z3787,Z425,Z425⟩,Z1186,(R u57 Z2078 57),Z2810⟩,⟨⟨(R (R Z606 u5 5) u29 29),Z3917,(R (R Z606 u5 5) u29 29),(R (R Z606 u5 5) u29 29)⟩,Z1402,Z2278,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z814,Z3998,Z814,Z814⟩,Z1593,(R u48 Z2448 48),Z3352⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3620,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u93 Z1045 93),Z4128,(R u93 Z1045 93),(R u93 Z1045 93)⟩,Z1892,(R Z2694 u100 100)⟩,⟨⟨Z473,Z3830,Z473,Z473⟩,(R u57 Z1232 57),(R u122 Z2162 122),Z2832⟩,⟨⟨(R u6 Z651 6),Z3937,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1419,Z2329,(R u122 Z3094 122)⟩,⟨⟨Z875,Z4019,Z875,Z875⟩,(R u1 Z1644 1),Z2541,Z3412⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3701,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1099 70),Z4155,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u7 Z1965 7),Z2736⟩,⟨⟨Z510,Z3868,Z510,Z510⟩,(R Z1345 u59 59),(R (R Z2217 u105 105) u123 123),Z2850⟩,⟨⟨(R u7 Z703 7),Z3958,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u94 Z1518 94),Z2362,Z3245⟩,⟨⟨Z916,Z4041,Z916,Z916⟩,(R u36 Z1705 36),Z2594,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3519,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z955,Z4068,Z955,Z955⟩,(R Z1794 u100 100),Z2648⟩,⟨⟨(R u1 Z377 1),Z3760,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1152 71),Z2011,(R u62 Z2771 62)⟩,⟨⟨Z569,Z3901,Z569,Z569⟩,Z1384,(R u48 (R u36 Z2240 36) 48),Z2906⟩,⟨⟨Z760,Z3982,Z760,Z760⟩,Z1567,Z2421,Z3321⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3578,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1001,Z4113,Z1001,Z1001⟩,(R u36 Z1823 36),(R u36 Z2664 36)⟩,⟨⟨Z437,Z3801,Z437,Z437⟩,Z1193,Z2086,Z2814⟩,⟨⟨(R u93 Z612 93),Z3921,(R u93 Z612 93),(R u93 Z612 93)⟩,Z1406,(R Z2300 u61 61),(R (R u122 Z2998 122) u126 126)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4004,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R (R Z1610 u30 30) u64 64),(R (R u48 Z2459 48) u64 64),Z3375⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3652,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u6 Z1060 6),Z4134,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R (R Z1902 u69 69) u102 102),Z2700⟩,⟨⟨Z480,Z3837,Z480,Z480⟩,(R (R Z1292 u30 30) u58 58),Z2177,Z2836⟩,⟨⟨(R u70 Z668 70),Z3942,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1424,(R u48 Z2333 48),(R Z3103 u123 123)⟩,⟨⟨Z892,Z4025,Z892,Z892⟩,(R u1 Z1659 1),Z2554,Z3422⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3710,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1110,Z4161,Z1110,Z1110⟩,(R u7 Z1974 7),(R Z2750 u125 125)⟩,⟨⟨Z519,Z3876,Z519,Z519⟩,Z1353,Z2223,Z2856⟩,⟨⟨(R u71 Z720 71),Z3962,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1539,(R u48 Z2383 48),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z924,Z4045,Z924,Z924⟩,(R (R Z1742 u100 100) u102 102),(R Z2615 u59 59),Z3471⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3495,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z933,Z4053,Z933,Z933⟩,(R u36 Z1749 36),(R Z2620 u59 59)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3719,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1122 7),(R u71 Z1988 71),(R u62 Z2755 62)⟩,⟨⟨Z528,Z3881,Z528,Z528⟩,(R (R Z1372 u89 89) u123 123),(R u48 (R u36 Z2228 36) 48),Z2878⟩,⟨⟨(R u71 Z729 71),Z3969,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1552,(R u48 Z2388 48),Z3295⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3547,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z974,Z4074,Z974,Z974⟩,(R u36 Z1801 36),(R u36 Z2653 36)⟩,⟨⟨Z391,Z3776,Z391,Z391⟩,Z1163,(R u48 (R u36 Z2028 36) 48),(R (R Z2800 u102 102) u126 126)⟩,⟨⟨Z578,Z3906,Z578,Z578⟩,Z1389,Z2253,Z2911⟩,⟨⟨(R u1 Z795 1),Z3989,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u93 Z1573 93),(R Z2430 u112 112),Z3331⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3611,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R (R Z1028 u5 5) u29 29),Z4119,(R (R Z1028 u5 5) u29 29),(R (R Z1028 u5 5) u29 29)⟩,Z1866,Z2675⟩,⟨⟨Z448,Z3823,Z448,Z448⟩,Z1207,(R Z2140 u58 58),Z2820⟩,⟨⟨(R u93 Z625 93),Z3928,(R u93 Z625 93),(R u93 Z625 93)⟩,Z1411,Z2317,(R (R Z3076 u58 58) u59 59)⟩,⟨⟨Z856,Z4009,Z856,Z856⟩,Z1622,(R u57 Z2496 57),Z3384⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3661,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1076 6),Z4147,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u6 Z1920 6),Z2713⟩,⟨⟨Z493,Z3859,Z493,Z493⟩,(R u122 (R u94 Z1313 94) 122),(R Z2193 u59 59),Z2841⟩,⟨⟨(R u94 (R u70 Z679 70) 94),Z3947,(R u94 (R u70 Z679 70) 94),(R u94 (R u70 Z679 70) 94)⟩,(R u93 Z1468 93),(R u48 Z2340 48),(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64)⟩,⟨⟨Z900,Z4031,Z900,Z900⟩,(R (R Z1687 u105 105) u113 113),(R Z2566 u58 58),Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3505,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z942,Z4058,Z942,Z942⟩,Z1760,Z2639⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3733,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1130 7),(R u71 Z1997 71),(R u62 Z2762 62)⟩,⟨⟨Z532,Z3885,Z532,Z532⟩,Z1376,Z2233,(R Z2883 u64 64)⟩,⟨⟨Z739,Z3973,Z739,Z739⟩,(R Z1560 u29 29),Z2394,(R (R Z3313 u112 112) u126 126)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3566,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z979,Z4093,Z979,Z979⟩,(R u36 Z1805 36),(R u36 Z2657 36)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3783,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1178,(R u57 Z2072 57),Z2807⟩,⟨⟨Z587,Z3910,Z587,Z587⟩,Z1393,(R (R Z2274 u100 100) u112 112),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u1 Z804 1),Z3995,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1579,(R u48 Z2439 48),Z3339⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3616,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u93 Z1039 93),Z4125,(R u93 Z1039 93),(R u93 Z1039 93)⟩,(R Z1876 u5 5),Z2682⟩,⟨⟨Z466,Z3827,Z466,Z466⟩,(R u57 Z1225 57),(R u122 Z2155 122),Z2828⟩,⟨⟨(R u6 Z642 6),Z3932,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1416,(R Z2326 u125 125),(R u122 Z3091 122)⟩,⟨⟨Z866,Z4015,Z866,Z866⟩,Z1633,(R u57 Z2503 57),Z3390⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3668,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1093 70),Z4152,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u6 Z1925 6),(R Z2725 u61 61)⟩,⟨⟨Z504,Z3863,Z504,Z504⟩,Z1334,Z2201,Z2846⟩,⟨⟨(R u7 Z695 7),Z3953,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u94 (R u93 Z1510 93) 94),(R u62 (R u48 Z2345 48) 62),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z907,Z4037,Z907,Z907⟩,Z1698,(R u122 Z2582 122),Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3512,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z950,Z4064,Z950,Z950⟩,Z1784,(R Z2645 u123 123)⟩,⟨⟨(R u1 Z370 1),Z3756,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1146 71),(R u71 Z2003 71),(R u62 Z2767 62)⟩,⟨⟨Z553,Z3897,Z553,Z553⟩,Z1380,(R u36 Z2237 36),Z2890⟩,⟨⟨(R u48 Z752 48),Z3979,(R u48 Z752 48),(R u48 Z752 48)⟩,(R u93 Z1564 93),Z2401,Z3318⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3572,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z998,Z4098,Z998,Z998⟩,(R u36 Z1812 36),(R u36 Z2661 36)⟩,⟨⟨Z431,Z3789,Z431,Z431⟩,Z1187,(R u57 Z2080 57),Z2811⟩,⟨⟨Z607,Z3918,Z607,Z607⟩,Z1403,Z2287,(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨(R u65 Z821 65),Z4001,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1595,(R u48 Z2450 48),Z3353⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3623,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u93 Z1048 93),Z4129,(R u93 Z1048 93),(R u93 Z1048 93)⟩,Z1895,(R Z2697 u100 100)⟩,⟨⟨Z474,Z3831,Z474,Z474⟩,Z1269,(R u122 Z2163 122),Z2833⟩,⟨⟨(R Z656 u30 30),Z3938,(R Z656 u30 30),(R Z656 u30 30)⟩,Z1420,(R u48 Z2330 48),Z3095⟩,⟨⟨Z878,Z4021,Z878,Z878⟩,(R u1 Z1647 1),Z2547,Z3413⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3706,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u94 (R u70 Z1100 70) 94),Z4157,(R u94 (R u70 Z1100 70) 94),(R u94 (R u70 Z1100 70) 94)⟩,(R u7 Z1967 7),Z2742⟩,⟨⟨Z512,Z3873,Z512,Z512⟩,(R Z1346 u59 59),(R (R Z2219 u105 105) u123 123),Z2853⟩,⟨⟨(R u7 Z704 7),Z3959,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u94 Z1519 94),(R (R (R Z2379 u102 102) u112 112) u126 126),Z3246⟩,⟨⟨Z919,Z4042,Z919,Z919⟩,(R u36 Z1707 36),Z2598,Z3446⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3521,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z957,Z4070,Z957,Z957⟩,(R Z1795 u100 100),Z2649⟩,⟨⟨(R u1 Z379 1),Z3761,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1153 71),(R u48 (R u36 Z2016 36) 48),Z2776⟩,⟨⟨Z574,Z3902,Z574,Z574⟩,Z1385,(R u48 (R u36 Z2241 36) 48),Z2907⟩,⟨⟨Z771,Z3983,Z771,Z771⟩,Z1569,Z2422,Z3323⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3579,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1002,Z4114,Z1002,Z1002⟩,(R u36 Z1824 36),Z2665⟩,⟨⟨Z440,Z3803,Z440,Z440⟩,Z1196,Z2117,Z2815⟩,⟨⟨(R u93 Z616 93),Z3922,(R u93 Z616 93),(R u93 Z616 93)⟩,Z1407,(R Z2301 u61 61),Z3052⟩,⟨⟨Z845,Z4005,Z845,Z845⟩,(R (R Z1611 u30 30) u64 64),(R (R u48 Z2460 48) u64 64),Z3376⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3653,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u6 Z1063 6),Z4135,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u6 Z1912 6),Z2701⟩,⟨⟨Z481,Z3839,Z481,Z481⟩,(R Z1293 u58 58),Z2183,Z2837⟩,⟨⟨(R u70 Z670 70),Z3943,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1427,(R u62 Z2335 62),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z896,Z4026,Z896,Z896⟩,Z1661,Z2560,Z3424⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3712,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1113 7),Z4162,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u7 Z1976 7),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z521,Z3877,Z521,Z521⟩,Z1356,(R u48 Z2224 48),Z2857⟩,⟨⟨(R u71 Z721 71),Z3965,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1540,(R u48 Z2384 48),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z926,Z4047,Z926,Z926⟩,(R Z1744 u102 102),(R Z2616 u59 59),Z3472⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3498,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z935,Z4054,Z935,Z935⟩,(R u36 Z1751 36),Z2626⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3721,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1124 7),(R u71 Z1991 71),(R u62 Z2758 62)⟩,⟨⟨Z529,Z3882,Z529,Z529⟩,(R Z1373 u123 123),(R u48 Z2229 48),(R Z2880 u64 64)⟩,⟨⟨(R u71 Z730 71),Z3970,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1553,(R u48 Z2389 48),Z3297⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3550,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z975,Z4076,Z975,Z975⟩,(R u36 Z1802 36),Z2654⟩,⟨⟨(R u65 Z396 65),Z3778,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1170,(R (R (R Z2059 u100 100) u102 102) u112 112),(R (R Z2804 u102 102) u126 126)⟩,⟨⟨Z579,Z3907,Z579,Z579⟩,Z1390,Z2259,(R u57 Z2926 57)⟩,⟨⟨(R u1 Z798 1),Z3990,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u93 Z1575 93),(R Z2432 u112 112),Z3333⟩⟩,⟨⟨⟨Z162,Z3613,Z162,Z162⟩,⟨(R u93 Z1032 93),Z4120,(R u93 Z1032 93),(R u93 Z1032 93)⟩,Z1869,Z2677⟩,⟨⟨Z451,Z3824,Z451,Z451⟩,Z1210,(R Z2141 u58 58),Z2821⟩,⟨⟨(R Z628 u69 69),Z3929,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1412,(R (R Z2323 u105 105) u125 125),(R (R Z3078 u58 58) u64 64)⟩,⟨⟨Z858,Z4010,Z858,Z858⟩,(R u94 Z1626 94),(R u57 Z2497 57),Z3385⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3663,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1086 70),Z4148,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u6 Z1921 6),(R Z2721 u61 61)⟩,⟨⟨Z495,Z3860,Z495,Z495⟩,Z1322,(R Z2194 u59 59),Z2843⟩,⟨⟨Z686,Z3948,Z686,Z686⟩,(R (R u93 (R Z1480 u89 89) 93) u125 125),(R u62 (R u48 Z2341 48) 62),Z3211⟩,⟨⟨Z902,Z4032,Z902,Z902⟩,Z1693,(R Z2567 u58 58),Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3508,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z945,Z4059,Z945,Z945⟩,Z1763,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3735,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1139 71),(R u71 Z1999 71),(R u62 Z2764 62)⟩,⟨⟨Z550,Z3886,Z550,Z550⟩,Z1377,(R u48 (R u36 Z2234 36) 48),(R Z2884 u64 64)⟩,⟨⟨(R u48 Z746 48),Z3974,(R u48 Z746 48),(R u48 Z746 48)⟩,(R u93 Z1561 93),Z2396,(R (R Z3314 u112 112) u126 126)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3568,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z982,Z4095,Z982,Z982⟩,(R u36 Z1806 36),Z2658⟩,⟨⟨Z421,Z3784,Z421,Z421⟩,Z1181,(R u57 Z2074 57),Z2808⟩,⟨⟨(R (R Z601 u5 5) u29 29),Z3913,(R (R Z601 u5 5) u29 29),(R (R Z601 u5 5) u29 29)⟩,Z1394,(R (R Z2275 u100 100) u112 112),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨(R u1 Z806 1),Z3996,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1585,(R u48 Z2442 48),Z3341⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3617,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u93 Z1041 93),Z4126,(R u93 Z1041 93),(R u93 Z1041 93)⟩,Z1889,Z2686⟩,⟨⟨Z468,Z3828,Z468,Z468⟩,(R u57 Z1226 57),(R u122 Z2157 122),Z2829⟩,⟨⟨(R u6 Z644 6),Z3933,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1417,(R (R Z2327 u105 105) u125 125),(R u122 Z3092 122)⟩,⟨⟨Z868,Z4016,Z868,Z868⟩,Z1638,(R u57 Z2505 57),Z3401⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3670,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1095 70),Z4153,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1958,(R Z2726 u61 61)⟩,⟨⟨Z506,Z3864,Z506,Z506⟩,Z1339,Z2203,Z2847⟩,⟨⟨(R u7 Z700 7),Z3954,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u94 (R u93 Z1512 93) 94),(R u62 Z2346 62),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z911,Z4038,Z911,Z911⟩,Z1701,(R u122 Z2584 122),Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3515,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z951,Z4066,Z951,Z951⟩,Z1786,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u1 Z373 1),Z3758,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1148 71),(R u71 Z2004 71),(R u62 Z2768 62)⟩,⟨⟨Z560,Z3898,Z560,Z560⟩,Z1381,(R u36 Z2238 36),Z2896⟩,⟨⟨(R u48 Z755 48),Z3980,(R u48 Z755 48),(R u48 Z755 48)⟩,Z1565,Z2419,Z3319⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3574,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z999,Z4099,Z999,Z999⟩,(R u36 Z1814 36),Z2662⟩,⟨⟨Z433,Z3791,Z433,Z433⟩,Z1189,(R u57 Z2081 57),Z2812⟩,⟨⟨(R u93 Z609 93),Z3919,(R u93 Z609 93),(R u93 Z609 93)⟩,Z1404,(R Z2297 u61 61),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨(R u65 Z824 65),Z4002,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1604,(R (R u48 Z2456 48) u64 64),Z3372⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3642,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1053 u69 69),Z4131,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R (R Z1900 u69 69) u102 102),(R Z2698 u100 100)⟩,⟨⟨Z477,Z3833,Z477,Z477⟩,Z1277,(R Z2165 u105 105),Z2834⟩,⟨⟨(R u70 Z664 70),Z3940,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1421,(R u48 Z2331 48),Z3096⟩,⟨⟨Z884,Z4022,Z884,Z884⟩,(R u1 Z1649 1),Z2548,Z3415⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3707,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1102 70),Z4158,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u7 Z1968 7),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z513,Z3874,Z513,Z513⟩,(R Z1347 u59 59),(R (R Z2220 u105 105) u123 123),Z2854⟩,⟨⟨(R u7 Z706 7),Z3960,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R u94 Z1533 94) u126 126),(R (R (R Z2381 u102 102) u112 112) u126 126),Z3247⟩,⟨⟨Z921,Z4043,Z921,Z921⟩,Z1710,Z2600,Z3452⟩⟩⟩,⟨⟨⟨⟨Z35,Z3524,Z35,Z35⟩,⟨Z963,Z4071,Z963,Z963⟩,(R Z1797 u100 100),(R u36 Z2650 36)⟩,⟨⟨(R u1 Z382 1),Z3762,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u71 Z1155 71),(R u48 Z2019 48),Z2780⟩,⟨⟨Z575,Z3903,Z575,Z575⟩,Z1386,(R u48 Z2242 48),Z2908⟩,⟨⟨(R Z787 u112 112),Z3984,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1570,Z2424,Z3325⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3606,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1003,Z4116,Z1003,Z1003⟩,(R u36 Z1825 36),(R u36 Z2666 36)⟩,⟨⟨Z442,Z3806,Z442,Z442⟩,Z1198,Z2124,Z2817⟩,⟨⟨(R u93 Z618 93),Z3925,(R u93 Z618 93),(R u93 Z618 93)⟩,Z1408,(R Z2302 u61 61),(R (R (R Z3073 u58 58) u59 59) u64 64)⟩,⟨⟨Z847,Z4006,Z847,Z847⟩,(R Z1612 u64 64),(R (R u48 Z2461 48) u64 64),Z3378⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3654,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1067 6),Z4136,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u6 Z1914 6),Z2703⟩,⟨⟨Z484,Z3840,Z484,Z484⟩,(R (R Z1294 u30 30) u58 58),Z2185,Z2838⟩,⟨⟨(R u94 (R u70 Z673 70) 94),Z3944,(R u94 (R u70 Z673 70) 94),(R u94 (R u70 Z673 70) 94)⟩,(R u94 (R u93 Z1456 93) 94),Z2336,(R (R u62 (R (R (R Z3180 u30 30) u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z897,Z4027,Z897,Z897⟩,(R u65 Z1670 65),(R Z2562 u58 58),Z3425⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3713,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1116 7),Z4164,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u7 Z1977 7),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z522,Z3878,Z522,Z522⟩,Z1365,(R u36 Z2225 36),Z2859⟩,⟨⟨(R u71 Z723 71),Z3966,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1541,(R u48 Z2385 48),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z928,Z4048,Z928,Z928⟩,(R (R Z1745 u100 100) u102 102),Z2617,Z3477⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3500,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z937,Z4056,Z937,Z937⟩,(R u36 Z1752 36),Z2627⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3722,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1127 7),(R u71 Z1993 71),Z2760⟩,⟨⟨Z530,Z3883,Z530,Z530⟩,(R (R Z1374 u89 89) u123 123),(R u48 Z2230 48),(R Z2881 u64 64)⟩,⟨⟨(R u71 Z732 71),Z3971,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1555 u29 29),(R u48 Z2390 48),Z3299⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3563,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z976,Z4091,Z976,Z976⟩,(R u36 Z1803 36),(R u36 Z2655 36)⟩,⟨⟨(R u65 Z399 65),Z3780,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1172,(R u57 Z2067 57),(R (R Z2805 u102 102) u126 126)⟩,⟨⟨Z580,Z3908,Z580,Z580⟩,Z1391,Z2265,(R u57 Z2927 57)⟩,⟨⟨(R u1 Z800 1),Z3993,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u93 Z1576 93),(R Z2433 u112 112),Z3335⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3614,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u93 Z1035 93),Z4122,(R u93 Z1035 93),(R u93 Z1035 93)⟩,(R Z1874 u5 5),Z2678⟩,⟨⟨Z454,Z3825,Z454,Z454⟩,Z1213,(R Z2142 u58 58),Z2823⟩,⟨⟨Z633,Z3930,Z633,Z633⟩,Z1413,(R Z2324 u105 105),(R u122 Z3089 122)⟩,⟨⟨Z860,Z4013,Z860,Z860⟩,(R u94 Z1628 94),(R u57 Z2499 57),Z3386⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3665,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1089 70),Z4149,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u6 Z1923 6),(R Z2722 u61 61)⟩,⟨⟨Z496,Z3861,Z496,Z496⟩,Z1327,(R Z2195 u59 59),Z2844⟩,⟨⟨(R u7 Z691 7),Z3949,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u94 (R u93 Z1508 93) 94),(R u48 Z2342 48),Z3231⟩,⟨⟨Z903,Z4033,Z903,Z903⟩,(R u36 Z1695 36),(R u122 Z2578 122),Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3509,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z947,Z4060,Z947,Z947⟩,Z1772,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3737,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1142 71),(R u71 Z2000 71),Z2765⟩,⟨⟨Z551,Z3895,Z551,Z551⟩,Z1378,(R u48 Z2235 48),(R Z2885 u64 64)⟩,⟨⟨(R u48 Z749 48),Z3977,(R u48 Z749 48),(R u48 Z749 48)⟩,(R u93 Z1562 93),Z2398,(R (R Z3316 u112 112) u126 126)⟩⟩,⟨⟨⟨Z88,Z3569,Z88,Z88⟩,⟨Z984,Z4096,Z984,Z984⟩,(R u36 Z1807 36),(R u36 Z2659 36)⟩,⟨⟨Z424,Z3786,Z424,Z424⟩,Z1184,(R u57 Z2076 57),Z2809⟩,⟨⟨(R (R Z604 u5 5) u29 29),Z3914,(R (R Z604 u5 5) u29 29),(R (R Z604 u5 5) u29 29)⟩,Z1395,Z2276,(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨(R u1 Z808 1),Z3997,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1587,(R u48 Z2444 48),Z3351⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3619,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1043,Z4127,Z1043,Z1043⟩,Z1890,Z2691⟩,⟨⟨Z472,Z3829,Z472,Z472⟩,(R u57 Z1231 57),(R u122 Z2160 122),Z2830⟩,⟨⟨(R u6 Z648 6),Z3934,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1418,(R (R Z2328 u105 105) u125 125),(R u122 Z3093 122)⟩,⟨⟨Z872,Z4017,Z872,Z872⟩,Z1640,(R u57 Z2506 57),Z3410⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3683,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u94 (R u70 Z1097 70) 94),Z4154,(R u94 (R u70 Z1097 70) 94),(R u94 (R u70 Z1097 70) 94)⟩,(R u7 Z1962 7),Z2729⟩,⟨⟨Z507,Z3866,Z507,Z507⟩,(R Z1344 u59 59),Z2214,Z2849⟩,⟨⟨(R u7 Z701 7),Z3957,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u94 (R u93 Z1513 93) 94),(R u62 Z2348 62),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z913,Z4039,Z913,Z913⟩,(R u36 Z1704 36),(R Z2590 u113 113),Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3517,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z952,Z4067,Z952,Z952⟩,Z1789,Z2647⟩,⟨⟨(R u1 Z376 1),Z3759,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1150 71),Z2005,(R u62 Z2770 62)⟩,⟨⟨Z568,Z3900,Z568,Z568⟩,Z1382,Z2239,Z2903⟩,⟨⟨(R u48 Z758 48),Z3981,(R u48 Z758 48),(R u48 Z758 48)⟩,Z1566,Z2420,Z3320⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3575,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1000,Z4101,Z1000,Z1000⟩,(R u36 Z1820 36),(R u36 Z2663 36)⟩,⟨⟨Z434,Z3792,Z434,Z434⟩,Z1190,(R u57 Z2083 57),Z2813⟩,⟨⟨Z610,Z3920,Z610,Z610⟩,Z1405,(R Z2299 u61 61),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨(R u65 Z830 65),Z4003,(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R Z1609 u30 30) u64 64),(R (R u48 Z2458 48) u64 64),Z3373⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3645,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1057,Z4133,Z1057,Z1057⟩,(R (R Z1901 u69 69) u102 102),(R Z2699 u100 100)⟩,⟨⟨Z478,Z3835,Z478,Z478⟩,(R (R Z1291 u30 30) u58 58),Z2170,Z2835⟩,⟨⟨(R u94 (R u70 Z667 70) 94),Z3941,(R u94 (R u70 Z667 70) 94),(R u94 (R u70 Z667 70) 94)⟩,Z1423,(R u62 (R u48 Z2332 48) 62),Z3097⟩,⟨⟨Z886,Z4023,Z886,Z886⟩,(R u1 Z1655 1),Z2551,Z3417⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3708,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u94 (R u70 Z1103 70) 94),Z4159,(R u94 (R u70 Z1103 70) 94),(R u94 (R u70 Z1103 70) 94)⟩,(R u7 Z1973 7),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z516,Z3875,Z516,Z516⟩,(R Z1348 u59 59),(R (R Z2222 u105 105) u123 123),Z2855⟩,⟨⟨(R u71 Z717 71),Z3961,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1534,Z2382,Z3257⟩,⟨⟨Z923,Z4044,Z923,Z923⟩,(R (R Z1741 u100 100) u102 102),Z2607,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3545,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z972,Z4072,Z972,Z972⟩,Z1798,Z2651⟩,⟨⟨(R u1 Z383 1),Z3763,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1156 71),(R u48 (R u36 Z2022 36) 48),Z2783⟩,⟨⟨Z576,Z3904,Z576,Z576⟩,Z1387,(R u36 Z2243 36),Z2909⟩,⟨⟨(R Z789 u112 112),Z3985,(R Z789 u112 112),(R Z789 u112 112)⟩,(R u93 Z1571 93),Z2425,Z3327⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3609,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1004,Z4117,Z1004,Z1004⟩,Z1852,(R u36 Z2667 36)⟩,⟨⟨Z443,Z3817,Z443,Z443⟩,Z1202,Z2126,Z2818⟩,⟨⟨Z619,Z3926,Z619,Z619⟩,Z1409,Z2304,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z849,Z4007,Z849,Z849⟩,(R (R Z1613 u30 30) u64 64),(R u57 Z2490 57),Z3380⟩⟩,⟨⟨⟨(R (R u70 (R Z280 u69 69) 70) u102 102),Z3656,(R (R u70 (R Z280 u69 69) 70) u102 102),(R (R u70 (R Z280 u69 69) 70) u102 102)⟩,⟨(R u6 Z1069 6),Z4137,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u6 Z1915 6),Z2706⟩,⟨⟨Z487,Z3854,Z487,Z487⟩,(R (R Z1295 u30 30) u58 58),(R Z2191 u59 59),Z2839⟩,⟨⟨(R u94 (R u70 Z676 70) 94),Z3945,(R u94 (R u70 Z676 70) 94),(R u94 (R u70 Z676 70) 94)⟩,(R u94 (R u93 Z1457 93) 94),(R u62 Z2337 62),(R (R u62 (R (R (R Z3181 u30 30) u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z898,Z4028,Z898,Z898⟩,(R u65 Z1673 65),(R Z2563 u58 58),Z3427⟩⟩,⟨⟨⟨Z315,Z3716,Z315,Z315⟩,⟨(R u7 Z1118 7),Z4166,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u7 Z1978 7),Z2753⟩,⟨⟨Z526,Z3879,Z526,Z526⟩,(R (R Z1370 u89 89) u123 123),Z2226,Z2863⟩,⟨⟨(R u71 Z726 71),Z3967,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1543,(R u48 Z2386 48),(R Z3262 u123 123)⟩,⟨⟨Z929,Z4050,Z929,Z929⟩,Z1746,(R Z2618 u59 59),Z3488⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2398580 ok2398580)

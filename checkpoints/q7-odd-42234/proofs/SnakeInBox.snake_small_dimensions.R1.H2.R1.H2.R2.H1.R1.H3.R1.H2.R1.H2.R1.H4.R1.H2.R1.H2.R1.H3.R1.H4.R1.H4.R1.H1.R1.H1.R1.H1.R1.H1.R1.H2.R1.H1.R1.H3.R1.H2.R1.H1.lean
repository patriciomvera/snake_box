import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2438909 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 7449960551) (lf 286739) (lf 286739)) (node (lf 97318121824393) (lf 3457381) (lf 97318121824393) (lf 97318121824393)) (lf 4362592287) (lf 66526426882133)) (node (node (lf 117110136316053) (lf 16577781975) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449485359) (lf 1376296) (lf 7449485359) (lf 7449485359)) (lf 55531042021443) (lf 1135028616360984732)) (node (node (lf 1286173) (lf 3187075) (lf 1286173) (lf 1286173)) (node (lf 33538661834789) (lf 1867876) (lf 33538661834789) (lf 33538661834789)) (lf 120410282221763) (lf 61029942616103)) (node (node (lf 11208532131) (lf 3391797) (lf 11208532131) (lf 11208532131)) (lf 11584834534455804051498) (lf 6107619411) (lf 13355938164155175485482))) (node (node (node (lf 1417373) (lf 1080995317913600174) (lf 1417373) (lf 1417373)) (node (lf 8560118009301034123400) (lf 3309935) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 35738356260913) (lf 52233044189259)) (node (node (lf 87421443301523) (lf 1153058410315186392) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040583343) (lf 131953475846196) (lf 16040583343) (lf 16040583343)) (lf 56630687883331) (lf 6913040483)) (node (node (lf 12684894365) (lf 3178765) (lf 12684894365) (lf 12684894365)) (node (lf 828761849185206420) (lf 136355146301546) (lf 828761849185206420) (lf 828761849185206420)) (lf 5436448837) (lf 131407143297191)) (node (node (lf 55528894308389) (lf 3277117) (lf 55528894308389) (lf 55528894308389)) (lf 9224227824150620029082) (lf 48933972369429) (lf 9224444022773874507946))) (node (node (node (lf 1812127763) (lf 141303419363537) (lf 1812127763) (lf 1812127763)) (node (lf 129205167055019) (lf 3449251) (lf 129205167055019) (lf 129205167055019)) (lf 141300197728433) (lf 122610245066955)) (node (node (lf 101715631349911) (lf 208915598639164) (lf 101715631349911) (lf 101715631349911)) (node (lf 132503030849709) (lf 119859653066816) (lf 132503030849709) (lf 132503030849709)) (lf 14027382981) (lf 15504007331)) (node (node (lf 10805829783) (lf 3227927) (lf 10805829783) (lf 10805829783)) (lf 4362543145) (lf 8707854109071898132676) (lf 62129454227497)) (node (node (lf 1026919682362613922) (lf 3342663) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 68723839311925) (lf 121510330671253) (lf 68726792429613))) (node (node (node (lf 46730922074131) (lf 811059) (lf 46730922074131) (lf 46730922074131)) (node (lf 7315234853) (lf 105563317338136) (lf 7315234853) (lf 7315234853)) (lf 5570617411) (lf 68725718556749)) (node (node (lf 10404224882845128286226) (lf 7449862207) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3557187619) (lf 138552693194836) (lf 3557187619) (lf 3557187619)) (lf 15638143185) (lf 13134568226422339960868)) (node (node (lf 106113677910169) (lf 3211559) (lf 106113677910169) (lf 106113677910169)) (lf 106115288703145) (lf 14966972615) (lf 16712016101)) (node (node (lf 127005338427555) (lf 3539287) (lf 127005338427555) (lf 127005338427555)) (lf 106115557138605) (lf 12617996332616565440534) (lf 139104396091565)))) (node (node (node (node (lf 1335443) (lf 7449927759) (lf 1335443) (lf 1335443)) (node (lf 101716705222821) (lf 3408231) (lf 101716705222821) (lf 101716705222821)) (lf 516155) (lf 14564384981)) (node (node (lf 954862087250813074) (lf 206716307046456) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 4228243495) (lf 131952670539816) (lf 4228243495) (lf 4228243495)) (lf 13758931139) (lf 6376087631)) (node (node (lf 6241361947) (lf 3260675) (lf 6241361947) (lf 6241361947)) (node (lf 11363464596172608782356) (lf 2031736) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 129206509461699) (lf 61029808136231)) (node (node (lf 11476983971) (lf 3359031) (lf 11476983971) (lf 11476983971)) (lf 105016045559987) (lf 6107586579) (lf 131407546245291))) (node (node (node (lf 385055) (lf 62129856946281) (lf 385055) (lf 385055)) (node (lf 58827831894059) (lf 3457393) (lf 58827831894059) (lf 58827831894059)) (lf 11806208974138999439392) (lf 52232909905947)) (node (node (lf 86871620378770) (lf 1153058409375531192) (lf 86871620378770) (lf 86871620378770)) (node (lf 62125695688745) (lf 116560715481146) (lf 62125695688745) (lf 62125695688745)) (lf 1468229559387799623) (lf 7181492323)) (node (node (lf 14832607389) (lf 3293453) (lf 14832607389) (lf 14832607389)) (node (lf 4228276263) (lf 138555109113976) (lf 4228276263) (lf 4228276263)) (lf 7315497029) (lf 8781695141208057757862)) (node (node (lf 95119098552483) (lf 3440961) (lf 95119098552483) (lf 95119098552483)) (lf 1548349) (lf 51133264076821) (lf 62129722712109))) (node (node (node (lf 10134659219) (lf 141303419347153) (lf 10134659219) (lf 10134659219)) (node (lf 1053944579064430763) (lf 3187075) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 7121298999747529801888) (lf 9224371956933029675210)) (node (node (lf 88520954912905) (lf 141304224768221) (lf 88520954912905) (lf 88520954912905)) (node (lf 106114751766697) (lf 128655746220096) (lf 106114751766697) (lf 106114751766697)) (lf 14564335815) (lf 1876069)) (node (node (lf 12819095707) (lf 3195163) (lf 12819095707) (lf 12819095707)) (lf 8120639529) (lf 6375989323) (lf 136904835916005)) (node (node (lf 2751782947) (lf 3342667) (lf 2751782947) (lf 2751782947)) (lf 68723570810909) (lf 990909030104334484) (lf 139104396091627))) (node (node (node (lf 46732801155093) (lf 2023651) (lf 46732801155093) (lf 46732801155093)) (node (lf 12684992683) (lf 125354526933016) (lf 12684992683) (lf 12684992683)) (lf 13624713411) (lf 12839492372788570325020)) (node (node (lf 120407194837147) (lf 7382745150) (lf 120407194837147) (lf 120407194837147)) (node (lf 417811) (lf 126458199326806) (lf 417811) (lf 417811)) (lf 1044953874094915720) (lf 130307497681061)) (node (node (lf 105563922088088) (lf 3457321) (lf 105563922088088) (lf 105563922088088)) (lf 136901614280873) (lf 1712209) (lf 136905372803241)) (node (node (lf 126455515504802) (lf 3178845) (lf 126455515504802) (lf 126455515504802)) (lf 139101174472861) (lf 135804250415255) (lf 9298240007368016167084)))) (node (node (node (node (lf 1122313) (lf 132507192090831) (lf 1122313) (lf 1122313)) (node (lf 128105521160357) (lf 3359083) (lf 128105521160357) (lf 128105521160357)) (lf 516127) (lf 14564384921)) (node (node (lf 1677910035) (lf 141303956300009) (lf 1677910035) (lf 1677910035)) (node (lf 11879702695) (lf 105565196386356) (lf 11879702695) (lf 11879702695)) (lf 125907840311491) (lf 12913148743045081579550)) (node (node (lf 4093878293) (lf 3449251) (lf 4093878293) (lf 4093878293)) (node (lf 103915996995749) (lf 131956697071716) (lf 103915996995749) (lf 103915996995749)) (lf 1053955576194228418) (lf 13208364209916567142438)) (node (node (lf 15235113123) (lf 3506487) (lf 15235113123) (lf 15235113123)) (lf 103916399648923) (lf 14295916691) (lf 131407411962027))) (node (node (node (lf 1695903) (lf 13577312605488242360368) (lf 1695903) (lf 1695903)) (node (lf 96218878664867) (lf 3424627) (lf 96218878664867) (lf 96218878664867)) (lf 106115691389089) (lf 12765570287405265141786)) (node (node (lf 1253401) (lf 16846250203) (lf 1253401) (lf 1253401)) (node (lf 62126769446957) (lf 125356808634426) (lf 62126769446957) (lf 62126769446957)) (lf 14430101703) (lf 7181459491)) (node (node (lf 6375612447) (lf 3244303) (lf 6375612447) (lf 6375612447)) (lf 1396149973103820822) (lf 14832738507) (lf 1908841)) (node (node (lf 125905692565667) (lf 3490115) (lf 125905692565667) (lf 125905692565667)) (lf 68723839311931) (lf 12544200349672429731860) (lf 68726792478797))) (node (node (node (lf 10403111059) (lf 141303419117745) (lf 10403111059) (lf 10403111059)) (node (lf 3288703019) (lf 3416479) (lf 3288703019) (lf 3288703019)) (lf 9445602264933327044768) (lf 9224362949183415074970)) (node (node (lf 119309428007061) (lf 141304224653501) (lf 119309428007061) (lf 119309428007061)) (node (lf 864788446912544936) (lf 117661971955796) (lf 864788446912544936) (lf 864788446912544936)) (lf 14564253833) (lf 59930162520101)) (node (node (lf 14966841503) (lf 3211553) (lf 14966841503) (lf 14966841503)) (lf 66524816023605) (lf 7449862223) (lf 16175145191)) (node (node (lf 6912548903) (lf 3375445) (lf 6912548903) (lf 6912548903)) (lf 106115557187757) (lf 48934106488855) (lf 130307900350669))) (node (node (node (lf 86321931657363) (lf 2056403) (lf 86321931657363) (lf 86321931657363)) (node (lf 15906250925) (lf 136349643374616) (lf 15906250925) (lf 15906250925)) (lf 14161600707) (lf 139103053766861)) (node (node (lf 102815008776339) (lf 141304224751809) (lf 102815008776339) (lf 102815008776339)) (node (lf 12148170915) (lf 138552827412566) (lf 12148170915) (lf 12148170915)) (lf 58829979623499) (lf 128108474179749)) (node (node (lf 2885984291) (lf 3244331) (lf 2885984291) (lf 2885984291)) (lf 136902151184537) (lf 16174948559) (lf 1925227)) (node (node (lf 89464347826474012186542088) (lf 3277151) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 9298023808194401697964) (lf 135804116066455) (lf 9298240007367613317292)))) (node (node (node (node (lf 368669) (lf 131407411994831) (lf 368669) (lf 368669)) (node (lf 6789194545579406164104) (lf 3195245) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 105565935583390) (lf 136903762026649)) (node (node (lf 5838675991) (lf 136905775325369) (lf 5838675991) (lf 5838675991)) (node (lf 12819226795) (lf 1474612) (lf 12819226795) (lf 12819226795)) (lf 15369674949) (lf 122610177982622)) (node (node (lf 10537361557) (lf 3383707) (lf 10537361557) (lf 10537361557)) (node (lf 101716973625493) (lf 131956831289446) (lf 101716973625493) (lf 101716973625493)) (lf 1679437) (lf 135805324288167)) (node (node (lf 55528088969251) (lf 3440955) (lf 55528088969251) (lf 55528088969251)) (lf 105015911211163) (lf 14698569923) (lf 9224444023324234498218))) (node (node (node (lf 1543675923) (lf 132507192107217) (lf 1543675923) (lf 1543675923)) (node (lf 129204227498147) (lf 3252619) (lf 129204227498147) (lf 129204227498147)) (lf 106115557171377) (lf 122610379350171)) (node (node (lf 84122774184073) (lf 2072701) (lf 84122774184073) (lf 84122774184073)) (node (lf 11216124835161333678124) (lf 136351925076026) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 127007486173379) (lf 15369789635)) (node (node (lf 4228112407) (lf 3178773) (lf 4228112407) (lf 4228112407)) (lf 4362543157) (lf 15906513101) (lf 66528037642343)) (node (node (lf 125906229469349) (lf 3342661) (lf 125906229469349) (lf 125906229469349)) (lf 68723570860077) (lf 121510330785941) (lf 62129722662957))) (node (node (node (lf 14161240211) (lf 9445818464107209818288) (lf 14161240211) (lf 14161240211)) (node (lf 3288703013) (lf 3383707) (lf 3288703013) (lf 3288703013)) (lf 5033730115) (lf 68725718605909)) (node (node (lf 7969822186296669536392) (lf 1153060609606910140) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1080969475564863656) (lf 126458065109076) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 14027366537) (lf 13134568226422340206660)) (node (node (lf 35736342732825) (lf 3195173) (lf 35736342732825) (lf 35736342732825)) (lf 35737953443865) (lf 16040730831) (lf 15638257833)) (node (node (lf 10847144907794660253730) (lf 3359063) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 103916399665309) (lf 52232641372183) (lf 139104396091621))) (node (node (node (lf 117108525670547) (lf 1728691) (lf 117108525670547) (lf 117108525670547)) (node (lf 8707709976289488486564) (lf 105564391079976) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8338874188302428700867) (lf 1135028616763703500)) (node (node (lf 837756402579759250) (lf 141304157634752) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 837768498751226002) (lf 128657491050586) (lf 837768498751226002) (lf 837768498751226002)) (lf 12175328513094859710530) (lf 1044961022799544484)) (node (node (lf 3422871587) (lf 3260721) (lf 3422871587) (lf 3422871587)) (lf 1116994424494424216) (lf 5839167571) (lf 13355938164705535475786)) (node (node (lf 101716168335525) (lf 3260771) (lf 101716168335525) (lf 101716168335525)) (lf 9298023808193998979228) (lf 9076770979996205891734) (lf 7584211047))))) (node (node (node (node (node (lf 548883) (lf 61030076833839) (lf 548883) (lf 548883)) (node (lf 128104984289447) (lf 3506533) (lf 128104984289447) (lf 128104984289447)) (lf 532543) (lf 48934106603545)) (node (node (lf 117110136348821) (lf 136356019618006) (lf 117110136348821) (lf 117110136348821)) (node (lf 3154468903) (lf 125355600674856) (lf 3154468903) (lf 3154468903)) (lf 55531042086981) (lf 1826911)) (node (node (lf 2214830107) (lf 3195139) (lf 2214830107) (lf 2214830107)) (node (lf 33538661834773) (lf 1884262) (lf 33538661834773) (lf 33538661834773)) (lf 129206375243971) (lf 61029808365639)) (node (node (lf 11476967587) (lf 3424565) (lf 11476967587) (lf 11476967587)) (lf 11584834534455804051482) (lf 5839151171) (lf 131407546245347))) (node (node (node (lf 1679517) (lf 1080995317645164718) (lf 1679517) (lf 1679517)) (node (lf 8560118009301034107016) (lf 3375473) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 11806208975238779568176) (lf 52233044189211)) (node (node (lf 118207768879251) (lf 1153058410315186360) (lf 118207768879251) (lf 118207768879251)) (node (lf 8781505959783715651750) (lf 136351522422836) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 56630687948871) (lf 7181475939)) (node (node (lf 14832378013) (lf 3195149) (lf 14832378013) (lf 14832378013)) (node (lf 846776247694688404) (lf 138554169589866) (lf 846776247694688404) (lf 846776247694688404)) (lf 6241787981) (lf 135805189808295)) (node (node (lf 55528894341157) (lf 3350935) (lf 55528894341157) (lf 55528894341157)) (lf 9224227824150619963546) (lf 51132995625029) (lf 1941613))) (node (node (node (lf 3422740499) (lf 141303419363505) (lf 3422740499) (lf 3422740499)) (node (lf 129205167022243) (lf 3473785) (lf 129205167022243) (lf 129205167022243)) (lf 141300197728417) (lf 122610245066907)) (node (node (lf 119307817394327) (lf 1711436585126035516) (lf 119307817394327) (lf 119307817394327)) (node (lf 106114751783081) (lf 1572928) (lf 106114751783081) (lf 106114751783081)) (lf 14564253893) (lf 15772442819)) (node (node (lf 12819112095) (lf 3408153) (lf 12819112095) (lf 12819112095)) (lf 4362543129) (lf 5436465223) (lf 66527500738601)) (node (node (lf 1026919682631049378) (lf 3162443) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 68723839311917) (lf 990910679573217476) (lf 110016382146554406048989228))) (node (node (node (lf 46732801122323) (lf 679987) (lf 46732801122323) (lf 46732801122323)) (node (lf 7315365933) (lf 116558433779736) (lf 7315365933) (lf 7315365933)) (lf 6644392003) (lf 68725718556701)) (node (node (lf 10404368998033204142098) (lf 901214) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3557187603) (lf 119861129461846) (lf 3557187603) (lf 3557187603)) (lf 1044953874766020804) (lf 130307766132963)) (node (node (lf 106113677893785) (lf 3227943) (lf 106113677893785) (lf 106113677893785)) (lf 106115288703129) (lf 16040714439) (lf 136904835899561)) (node (node (lf 95668787273890) (lf 3359067) (lf 95668787273890) (lf 95668787273890)) (lf 106115557138589) (lf 122610110881991) (lf 139104127590605)))) (node (node (node (node (lf 1597587) (lf 7449927727) (lf 1597587) (lf 1597587)) (node (lf 97318121808009) (lf 3424615) (lf 97318121808009) (lf 97318121808009)) (lf 4228341807) (lf 136903762043093)) (node (node (lf 954862087519248530) (lf 206716306915384) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 7449468967) (lf 136350717116456) (lf 7449468967) (lf 7449468967)) (lf 14295802051) (lf 6376087583)) (node (node (lf 2214830101) (lf 3326211) (lf 2214830101) (lf 2214830101)) (node (lf 11363446580124630417428) (lf 2064508) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 129207314800843) (lf 13208364209916567371846)) (node (node (lf 12013854883) (lf 3408183) (lf 12013854883) (lf 12013854883)) (lf 105016045559979) (lf 14430150867) (lf 130307900334251))) (node (node (node (lf 647199) (lf 62129856913457) (lf 647199) (lf 647199)) (node (lf 58827831861283) (lf 3482023) (lf 58827831861283) (lf 58827831861283)) (lf 106115691421881) (lf 12765570287955625001034)) (node (node (lf 117657945956498) (lf 16980599019) (lf 117657945956498) (lf 117657945956498)) (node (lf 62126769446959) (lf 117660227125306) (lf 62126769446959) (lf 62126769446959)) (lf 13893165251) (lf 6913024067)) (node (node (lf 8117414157133615939732) (lf 3326221) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4228276247) (lf 7315628109) (lf 9076843046387410583718)) (node (node (lf 99517145063587) (lf 3522881) (lf 99517145063587) (lf 99517145063587)) (lf 35738222026805) (lf 48933972254741) (lf 68726792478821))) (node (node (node (lf 10403094675) (lf 141303419347121) (lf 10403094675) (lf 10403094675)) (node (lf 1053944578930204834) (lf 3219847) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 9445602264933595545776) (lf 8191345281055680184474)) (node (node (lf 101715631349909) (lf 139105067180253) (lf 101715631349909) (lf 101715631349909)) (node (lf 132503030833321) (lf 131954281152576) (lf 132503030833321) (lf 132503030833321)) (lf 15638077639) (lf 59930430972003)) (node (node (lf 14966579355) (lf 3244315) (lf 14966579355) (lf 14966579355)) (lf 8120639513) (lf 7449731147) (lf 15638257893)) (node (node (lf 56627600613411) (lf 3178833) (lf 56627600613411) (lf 56627600613411)) (lf 95507501207548606221221916) (lf 990910679573102740) (lf 132507057873101))) (node (node (node (lf 46732801187861) (lf 2023635) (lf 46732801187861) (lf 46732801187861)) (node (lf 15906218155) (lf 126454038577176) (lf 15906218155) (lf 15906218155)) (lf 14161584323) (lf 121510733455565)) (node (node (lf 102814874558611) (lf 7382745150) (lf 102814874558611) (lf 102814874558611)) (node (lf 3959840803) (lf 128657222615126) (lf 3959840803) (lf 3959840803)) (lf 1044953874766020744) (lf 125909316706469)) (node (node (lf 105563922071704) (lf 3522857) (lf 105563922071704) (lf 105563922071704)) (lf 136901614280857) (lf 184723389923404) (lf 16175145129)) (node (node (lf 1384489) (lf 3195229) (lf 1384489) (lf 1384489)) (lf 139100905971885) (lf 135804653068487) (lf 8855504637150434525356)))) (node (node (node (node (lf 17716936713) (lf 132507192090799) (lf 17716936713) (lf 17716936713)) (node (lf 128104447385737) (lf 3391851) (lf 128104447385737) (lf 128104447385737)) (lf 106115691405487) (lf 136903762043033)) (node (node (lf 47830433718291) (lf 141303956299993) (lf 47830433718291) (lf 47830433718291)) (node (lf 12819243183) (lf 116560312827956) (lf 12819243183) (lf 12819243183)) (lf 125908377182403) (lf 122610245099727)) (node (node (lf 6241361941) (lf 3482023) (lf 6241361941) (lf 6241361941)) (node (lf 99517816152213) (lf 136354743648356) (lf 99517816152213) (lf 99517816152213)) (lf 1053962173398221003) (lf 13208364209366475784230)) (node (node (lf 8338730055520019054755) (lf 3522871) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 103916399583387) (lf 14698602707) (lf 131407411765419))) (node (node (node (lf 1695919) (lf 13577312604388730732592) (lf 1695919) (lf 1695919)) (node (lf 102816082665643) (lf 3473779) (lf 102816082665643) (lf 102816082665643)) (lf 141300197744825) (lf 122610379350227)) (node (node (lf 84628054144109948558278664) (lf 16846250171) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 62126769446953) (lf 126456320278586) (lf 62126769446953) (lf 62126769446953)) (lf 15503843527) (lf 106993846205060452603936802)) (node (node (lf 2080595991) (lf 3260687) (lf 2080595991) (lf 2080595991)) (lf 1396146674166186006) (lf 15906480331) (lf 62129454243941)) (node (node (lf 125906229436579) (lf 3178821) (lf 125906229436579) (lf 125906229436579)) (lf 33539064504365) (lf 12544182333624451366932) (lf 68726792478765))) (node (node (node (lf 12013723795) (lf 9445818464107210014928) (lf 12013723795) (lf 12013723795)) (node (lf 3020251173) (lf 3441021) (lf 3020251173) (lf 3020251173)) (lf 9445602263833815416992) (lf 9224371956382669815962)) (node (node (lf 6789122479188201341064) (lf 141304224522429) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1080961229026328744) (lf 119860995244116) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 15637995657) (lf 55531981545509)) (node (node (lf 8191210140627843104918) (lf 3277089) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 31339638497305) (lf 14027448523) (lf 132506789404841)) (node (node (lf 56628003266595) (lf 3391829) (lf 56628003266595) (lf 56628003266595)) (lf 106115557187741) (lf 52232641470535) (lf 130307900350637))) (node (node (node (lf 99516071190675) (lf 2056371) (lf 99516071190675) (lf 99516071190675)) (node (lf 12684992677) (lf 138548666662936) (lf 12684992677) (lf 12684992677)) (lf 15235342531) (lf 139103053766813)) (node (node (lf 120407194820755) (lf 141304224686273) (lf 120407194820755) (lf 120407194820755)) (node (lf 12148170899) (lf 1785946) (lf 12148170899) (lf 12148170899)) (lf 58829979639883) (lf 130307497435301)) (node (node (lf 3422855203) (lf 3309867) (lf 3422855203) (lf 3422855203)) (lf 136901614182553) (lf 16174948557) (lf 61030211084331)) (node (node (lf 89464347826477860678582280) (lf 3318163) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 9298023808194401697948) (lf 9076798002144061571270) (lf 1957999)))) (node (node (node (node (lf 630813) (lf 131407411994799) (lf 630813) (lf 630813)) (node (lf 8560118009301034123428) (lf 3309933) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 105565935485086) (lf 16711884953)) (node (node (lf 5838659603) (lf 141303956185305) (lf 5838659603) (lf 5838659603)) (node (lf 16040452267) (lf 125356405981236) (lf 16040452267) (lf 16040452267)) (lf 125908377247941) (lf 122610177917086)) (node (node (lf 12684861595) (lf 3178761) (lf 12684861595) (lf 12684861595)) (node (lf 103915996881045) (lf 136354877866086) (lf 103915996881045) (lf 103915996881045)) (lf 5167996997) (lf 131407143526599)) (node (node (lf 55528894275619) (lf 3522875) (lf 55528894275619) (lf 55528894275619)) (lf 102816351084699) (lf 14698569875) (lf 8781713157805590528170))) (node (node (node (lf 1812111379) (lf 132507192107185) (lf 1812111379) (lf 1812111379)) (node (lf 129205167038635) (lf 3375481) (lf 129205167038635) (lf 129205167038635)) (lf 106115557171361) (lf 121510733439179)) (node (node (lf 101715094462613) (lf 68726792364093) (lf 101715094462613) (lf 101715094462613)) (node (lf 11216124835161333661736) (lf 138550948364346) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 127008023044291) (lf 15369789603)) (node (node (lf 6375596055) (lf 3227925) (lf 6375596055) (lf 6375596055)) (lf 3825639465) (lf 14832738501) (lf 62129454243881)) (node (node (lf 125906229502117) (lf 3162439) (lf 125906229502117) (lf 125906229502117)) (lf 68723570860061) (lf 121510599237829) (lf 68727060930637))) (node (node (node (lf 7748434236364146507923) (lf 9445818464106941382832) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094042157) (lf 92369177608216) (lf 4094042157) (lf 4094042157)) (lf 5570601027) (lf 51133398294557)) (node (node (lf 7969822190145161576584) (lf 1153060609606779068) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1466419) (lf 128657088397396) (lf 1466419) (lf 1466419)) (lf 15638143173) (lf 13134568226422340206628)) (node (node (lf 1297054836638056472) (lf 3227941) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 66524816023593) (lf 13893198023) (lf 136905372803301)) (node (node (lf 96218610196643) (lf 3408215) (lf 96218610196643) (lf 96218610196643)) (lf 139100906021045) (lf 12617996333166656897094) (lf 132507057823949))) (node (node (node (lf 117110136283283) (lf 1126035161941164210) (lf 117110136283283) (lf 117110136283283)) (node (lf 1433647) (lf 116559507521576) (lf 1433647) (lf 1433647)) (lf 1613893) (lf 995415378645057692)) (node (node (lf 981871590655615122) (lf 141304157569216) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1482805) (lf 131956025983066) (lf 1482805) (lf 1482805)) (lf 113813212455107) (lf 1062975421309026468)) (node (node (lf 6644097059) (lf 3309873) (lf 6644097059) (lf 6644097059)) (lf 1116998273120665752) (lf 6107603027) (lf 13355938164705535475754)) (node (node (lf 92919941079177) (lf 3375461) (lf 92919941079177) (lf 92919941079177)) (lf 1564735) (lf 9076798002144061472918) (lf 62129856897071))))) (node (node (node (node (node (lf 548899) (lf 7449960527) (lf 548899) (lf 548899)) (node (lf 101716168335497) (lf 3539301) (lf 101716168335497) (lf 101716168335497)) (lf 4362592303) (lf 66526426882073)) (node (node (lf 810733705035423890) (lf 2039929) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 4228243499) (lf 126455112319016) (lf 4228243499) (lf 4228243499)) (lf 1459212463857246274) (lf 6376087639)) (node (node (lf 1946378261) (lf 3219847) (lf 1946378261) (lf 1946378261)) (node (lf 29140480991253) (lf 1917034) (lf 29140480991253) (lf 29140480991253)) (lf 129207314784459) (lf 61029808365607)) (node (node (lf 12013838499) (lf 3506485) (lf 12013838499) (lf 12013838499)) (lf 11584825526706189451290) (lf 5839151123) (lf 138004750246123))) (node (node (node (lf 1679533) (lf 1076488969238724782) (lf 1679533) (lf 1679533)) (node (lf 1400875) (lf 3408241) (lf 1400875) (lf 1400875)) (lf 11806208975238779568160) (lf 51133398278219)) (node (node (lf 118208171548823) (lf 1153058410315055288) (lf 118208171548823) (lf 118208171548823)) (node (lf 1450033) (lf 138550545711156) (lf 1450033) (lf 1450033)) (lf 1468220762757849154) (lf 6778806339)) (node (node (lf 12684861589) (lf 3244301) (lf 12684861589) (lf 12684861589)) (node (lf 846777897163456660) (lf 136355548954736) (lf 846777897163456660) (lf 846777897163456660)) (lf 7315529805) (lf 9076870068535266394310)) (node (node (lf 10773132750418941878306) (lf 3375425) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 9224218816401005428890) (lf 51132995624981) (lf 62129722712165))) (node (node (node (lf 5570224147) (lf 141303419347177) (lf 5570224147) (lf 5570224147)) (node (lf 837765199746654370) (lf 3506553) (lf 837765199746654370) (lf 837765199746654370)) (lf 141300197695649) (lf 122610245001371)) (node (node (lf 101715094462601) (lf 1711436585126035516) (lf 101715094462601) (lf 101715094462601)) (node (lf 132503030849705) (lf 125357211287616) (lf 132503030849705) (lf 132503030849705)) (lf 15637995717) (lf 15772442787)) (node (node (lf 14966595743) (lf 3490073) (lf 14966595743) (lf 14966595743)) (lf 8120705081) (lf 6376005711) (lf 66528037642281)) (node (node (lf 1026919682631073957) (lf 3195211) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 68723839311901) (lf 990910679573217428) (lf 110016824881924623630434348))) (node (node (node (lf 29139004497941) (lf 203416228479026) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686315) (lf 117657945423896) (lf 11879686315) (lf 11879686315)) (lf 97322144410151951708749891) (lf 12839352759550854397980)) (node (node (lf 87421711769747) (lf 901182) (lf 87421711769747) (lf 87421711769747)) (node (lf 483379) (lf 1753174) (lf 483379) (lf 483379)) (lf 972891882010476680) (lf 128108474425541)) (node (node (lf 88521290514584) (lf 3309863) (lf 88521290514584) (lf 88521290514584)) (lf 136902151184565) (lf 16040845519) (lf 15638241449)) (node (node (lf 126455112851618) (lf 3391835) (lf 126455112851618) (lf 126455112851618)) (lf 139101174472885) (lf 135804653084887) (lf 139104127590573)))) (node (node (node (node (lf 1597603) (lf 110620845065368920025317422) (lf 1597603) (lf 1597603)) (node (lf 128104984289445) (lf 3457383) (lf 128104984289445) (lf 128104984289445)) (lf 4228341791) (lf 119311441764505)) (node (node (lf 954862087519273109) (lf 1693419987324829752) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 7449600047) (lf 138549740404776) (lf 7449600047) (lf 7449600047)) (lf 15369543875) (lf 6376054863)) (node (node (lf 4093911069) (lf 3350935) (lf 4093911069) (lf 4093911069)) (node (lf 11363464594523139899412) (lf 126459138850916) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 129207314768067) (lf 13208364209916567371814)) (node (node (lf 15235080355) (lf 3424567) (lf 15235080355) (lf 15235080355)) (lf 105016045559963) (lf 14698586323) (lf 130307900137643))) (node (node (node (lf 148439304618014) (lf 13577312605488510992464) (lf 148439304618014) (lf 148439304618014)) (node (lf 10994520702001000833058) (lf 3359091) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 141300197744829) (lf 12765570287955625000986)) (node (node (lf 117658348617879) (lf 16980599003) (lf 117658348617879) (lf 117658348617879)) (node (lf 35737416605737) (lf 119859250413626) (lf 35737416605737) (lf 35737416605737)) (lf 14430036163) (lf 6913024035)) (node (node (lf 2214846487) (lf 3162383) (lf 2214846487) (lf 2214846487)) (lf 3422871575) (lf 14027432139) (lf 9076870068535266164902)) (node (node (lf 125905424130211) (lf 3547567) (lf 125905424130211) (lf 125905424130211)) (lf 35738222026797) (lf 51132995510293) (lf 59930565189709))) (node (node (node (lf 12013707411) (lf 132507057660081) (lf 12013707411) (lf 12013707411)) (node (lf 1053944579064422562) (lf 3375485) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 9445602264933595545760) (lf 9224371956933029675162)) (node (node (lf 119307817394325) (lf 139105067049149) (lf 119307817394325) (lf 119307817394325)) (node (lf 132504104607917) (lf 136352327729216) (lf 132504104607917) (lf 132504104607917)) (lf 14027382921) (lf 57731139264549)) (node (node (lf 12819095703) (lf 3277083) (lf 12819095703) (lf 12819095703)) (lf 35737953542185) (lf 6375989319) (lf 128108608659625)) (node (node (lf 3154452519) (lf 3211601) (lf 3154452519) (lf 3154452519)) (lf 95509714830349899919622172) (lf 1761367) (lf 132507057873069))) (node (node (node (lf 10182836931263069331474) (lf 2023603) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 11879686309) (lf 128653061865496) (lf 11879686309) (lf 11879686309)) (lf 15235326147) (lf 139103053766869)) (node (node (lf 120407060603027) (lf 7382745150) (lf 120407060603027) (lf 120407060603027)) (node (lf 3959840787) (lf 131955757547606) (lf 3959840787) (lf 3959840787)) (lf 1044953874766004360) (lf 130307766132933)) (node (node (lf 1335331) (lf 3162411) (lf 1335331) (lf 1335331)) (lf 106115288604825) (lf 14027448525) (lf 16712016041)) (node (node (lf 26940786663461) (lf 3277149) (lf 26940786663461) (lf 26940786663461)) (lf 139100905971869) (lf 122609976533143) (lf 9298240007368015970476)))) (node (node (node (node (lf 11342651529) (lf 132507192058063) (lf 11342651529) (lf 11342651529)) (node (lf 101716705222793) (lf 3457387) (lf 101716705222793) (lf 101716705222793)) (lf 106115691405471) (lf 16711885013)) (node (node (lf 2080579607) (lf 141303956299961) (lf 2080579607) (lf 2080579607)) (node (lf 16040468655) (lf 117659824472116) (lf 16040468655) (lf 16040468655)) (lf 14295867589) (lf 122610245099679)) (node (node (lf 6241624093) (lf 3514795) (lf 6241624093) (lf 6241624093)) (node (lf 103916265447589) (lf 138553766936676) (lf 103916265447589) (lf 103916265447589)) (lf 1053962173263995074) (lf 135805726957799)) (node (node (lf 1351717) (lf 3359035) (lf 1351717) (lf 1351717)) (lf 105015911276715) (lf 14430134467) (lf 129207851638955))) (node (node (node (lf 13825851550) (lf 132507192107241) (lf 13825851550) (lf 13825851550)) (node (lf 129204361732267) (lf 3506547) (lf 129204361732267) (lf 129204361732267)) (lf 141300197744817) (lf 122610379350219)) (node (node (lf 84628054252200188107210772) (lf 16846119099) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11215908654132681343016) (lf 128655343566906) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 15503909063) (lf 15504023779)) (node (node (lf 4228112411) (lf 3293455) (lf 4228112411) (lf 4228112411)) (lf 1396149973103722518) (lf 14027432133) (lf 66527500755045)) (node (node (lf 99517413531813) (lf 3195205) (lf 99517413531813) (lf 99517413531813)) (lf 33539064504349) (lf 12544200348022960848916) (lf 68727060930661))) (node (node (node (lf 14161207443) (lf 9445818464107210014896) (lf 14161207443) (lf 14161207443)) (node (lf 4094009387) (lf 3473789) (lf 4094009387) (lf 4094009387)) (lf 1597507) (lf 1810525)) (node (node (lf 7969714099905612644488) (lf 139104127525053) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1080969475564880044) (lf 1736788) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 14564335813) (lf 59930430971973)) (node (node (lf 1318945) (lf 3457315) (lf 1318945) (lf 1318945)) (lf 66524279119913) (lf 14027448519) (lf 16712016103)) (node (node (lf 6912532515) (lf 3424597) (lf 6912532515) (lf 6912532515)) (lf 139101174472891) (lf 52232641470487) (lf 139104127639757))) (node (node (node (lf 117108257235091) (lf 1859795) (lf 117108257235091) (lf 117108257235091)) (node (lf 15906218149) (lf 98967321215016) (lf 15906218149) (lf 15906218149)) (lf 14161633475) (lf 139103053717709)) (node (node (lf 120409073901723) (lf 141303956250817) (lf 120409073901723) (lf 120409073901723)) (node (lf 12550824099) (lf 125358956118106) (lf 12550824099) (lf 12550824099)) (lf 58829979607107) (lf 1062977070778040516)) (node (node (lf 6644080675) (lf 3178801) (lf 6644080675) (lf 6644080675)) (lf 864792845361676440) (lf 131955422773452) (lf 59930565173291)) (node (node (lf 89464347826477860678565896) (lf 3342687) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 9298023808194401632412) (lf 8191327264458147414166) (lf 62129856929895)))) (node (node (node (node (lf 630829) (lf 1080995317913796814) (lf 630829) (lf 630829)) (node (lf 8560081976655523119240) (lf 3342701) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 105015844126878) (lf 1117012018962530456)) (node (node (lf 5838725143) (lf 141303956185273) (lf 5838725143) (lf 5838725143)) (node (lf 12819226791) (lf 126455917625396) (lf 12819226791) (lf 12819226791)) (lf 1026937276964839618) (lf 122609909481630)) (node (node (lf 14832345243) (lf 3211529) (lf 14832345243) (lf 14832345243)) (node (lf 846777897163571364) (lf 138553901154406) (lf 846777897163571364) (lf 846777897163571364)) (lf 6241755211) (lf 135805726941383)) (node (node (lf 29140078370853) (lf 3178813) (lf 29140078370853) (lf 29140078370853)) (lf 7010609527555859234970) (lf 8043744303020015894674) (lf 9224444023324234301610))) (node (node (node (lf 3422724115) (lf 141303419363561) (lf 3422724115) (lf 3422724115)) (node (lf 102816082649251) (lf 3408249) (lf 102816082649251) (lf 102816082649251)) (lf 141300197728441) (lf 121510733439131)) (node (node (lf 119307280507029) (lf 208915598770268) (lf 119307280507029) (lf 119307280507029)) (node (lf 97318524526761) (lf 116561118134336) (lf 97318524526761) (lf 97318524526761)) (lf 127008023109831) (lf 15772475619)) (node (node (lf 6375858207) (lf 3277077) (lf 6375858207) (lf 6375858207)) (lf 3825639449) (lf 15906480325) (lf 66527500754985)) (node (node (lf 810742502202319010) (lf 3211591) (lf 810742502202319010) (lf 810742502202319010)) (lf 35738221977645) (lf 121510599237781) (lf 68727060930605))) (node (node (node (lf 1220629) (lf 9445818463007429755056) (lf 1220629) (lf 1220629)) (node (lf 7315267629) (lf 98966247473176) (lf 7315267629) (lf 7315267629)) (lf 6644342851) (lf 68725718605901)) (node (node (lf 7969822190145161560200) (lf 1139548160517701820) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 434227) (lf 131955623329876) (lf 434227) (lf 434227)) (lf 14564237449) (lf 13134550210374361710628)) (node (node (lf 1297071879269629980) (lf 3309861) (lf 1297071879269629980) (lf 1297071879269629980)) (lf 66524816023577) (lf 14966972619) (lf 16175145189)) (node (node (lf 127004935774371) (lf 3424599) (lf 127004935774371) (lf 127004935774371)) (lf 139100906021037) (lf 12617996333166656897046) (lf 132507057823917))) (node (node (node (lf 99516339658901) (lf 16712130791) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288719399) (lf 117659019165736) (lf 3288719399) (lf 3288719399)) (lf 46734412128323) (lf 1135028616763703452)) (node (node (lf 981886983952629915) (lf 141303889133760) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 33538930286643) (lf 136354072559706) (lf 33538930286643) (lf 33538930286643)) (lf 120410416455883) (lf 1062977070777794724)) (node (node (lf 6644129827) (lf 3326257) (lf 6644129827) (lf 6644129827)) (lf 1531963) (lf 5704933443) (lf 13355938164705535279146)) (node (node (lf 128104447402149) (lf 3391845) (lf 128104447402149) (lf 128104447402149)) (lf 4362592315) (lf 9076798001593970114710) (lf 7584211023))))) (node (node (node (node (node (lf 141841429446674) (lf 7449960495) (lf 141841429446674) (lf 141841429446674)) (node (lf 128105521160359) (lf 3359079) (lf 128105521160359) (lf 128105521160359)) (lf 4362592287) (lf 66526426865689)) (node (node (lf 954848893111279762) (lf 206716307046488) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 7449468971) (lf 128654135607336) (lf 7449468971) (lf 7449468971)) (lf 1459221259950268482) (lf 52232909938719)) (node (node (lf 4093878299) (lf 3227907) (lf 4093878299) (lf 4093878299)) (node (lf 11363464596172608782372) (lf 1966192) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 120410416439491) (lf 56631493189671)) (node (node (lf 15235063971) (lf 3522869) (lf 15235063971) (lf 15235063971)) (lf 11584834533905444192282) (lf 6107586627) (lf 131407546245323))) (node (node (node (lf 13691617436) (lf 1974385) (lf 13691617436) (lf 13691617436)) (node (lf 58827831877675) (lf 3441009) (lf 58827831877675) (lf 58827831877675)) (lf 11806208975238511067168) (lf 51133398278171)) (node (node (lf 118208171532435) (lf 1121531562716496056) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737416622121) (lf 105565599039546) (lf 35737416622121) (lf 35737416622121)) (lf 1468229558850871362) (lf 6778806307)) (node (node (lf 14832345237) (lf 3260685) (lf 14832345237) (lf 14832345237)) (node (lf 4228325415) (lf 138554572243056) (lf 4228325415) (lf 4228325415)) (lf 6241755205) (lf 9076870068535266394278)) (node (node (lf 10773348923201055662114) (lf 3408193) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 9224227823600260169882) (lf 46734814781461) (lf 68727060930667))) (node (node (node (lf 5570256915) (lf 132507057856689) (lf 5570256915) (lf 5570256915)) (node (lf 1053937981860438178) (lf 3539321) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 141300197630113) (lf 120410684874907)) (node (node (lf 119309428007063) (lf 141304224768237) (lf 119309428007063) (lf 119309428007063)) (node (lf 132504104607919) (lf 126456722931776) (lf 132504104607919) (lf 132504104607919)) (lf 13356277897) (lf 8634112179769926238370)) (node (node (lf 10671579287) (lf 3162395) (lf 10671579287) (lf 10671579287)) (lf 3825541145) (lf 7449747535) (lf 132506789404901)) (node (node (lf 1368103) (lf 3244363) (lf 1368103) (lf 1368103)) (lf 68723570810925) (lf 972894631594852500) (lf 132507057873125))) (node (node (node (lf 46731190542357) (lf 2056439) (lf 46731190542357) (lf 46731190542357)) (node (lf 11611234469) (lf 1245208) (lf 11611234469) (lf 11611234469)) (lf 13356277955) (lf 12839492372788972978204)) (node (node (lf 102815008792731) (lf 770110) (lf 102815008792731) (lf 102815008792731)) (node (lf 417827) (lf 125358687682646) (lf 417827) (lf 417827)) (lf 1044949476048404616) (lf 128108474425509)) (node (node (lf 105563922088092) (lf 3408169) (lf 105563922088092) (lf 105563922088092)) (lf 101716973658265) (lf 8781650092566125297862) (lf 16712081641)) (node (node (lf 126455515512999) (lf 3440987) (lf 126455515512999) (lf 126455515512999)) (lf 139101174472877) (lf 122610110881943) (lf 9298240007368016167116)))) (node (node (node (node (lf 13020446866) (lf 132507192090855) (lf 13020446866) (lf 13020446866)) (node (lf 101716168319113) (lf 3539303) (lf 101716168319113) (lf 101716168319113)) (lf 516143) (lf 16711885015)) (node (node (lf 1237015) (lf 1693419987324829752) (lf 1237015) (lf 1237015)) (node (lf 11879702699) (lf 102266661453876) (lf 11879702699) (lf 11879702699)) (lf 117111747289283) (lf 6376054815)) (node (node (lf 6241394717) (lf 3416479) (lf 6241394717) (lf 6241394717)) (node (lf 11363464596172608667668) (lf 128658162139236) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 981897982156300482) (lf 13208337187768711561254)) (node (node (lf 12013887651) (lf 3473719) (lf 12013887651) (lf 12013887651)) (lf 103916399648939) (lf 14295916739) (lf 131407411962059))) (node (node (node (lf 1433759) (lf 13577312605488510992432) (lf 1433759) (lf 1433759)) (node (lf 10994736874783114616866) (lf 3391859) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115691389105) (lf 12765561280206010400794)) (node (node (lf 117658348609682) (lf 16980598971) (lf 117658348609682) (lf 117658348609682)) (node (lf 62125695672361) (lf 1523770) (lf 62125695672361) (lf 62125695672361)) (lf 15503777987) (lf 7181459523)) (node (node (lf 4228128799) (lf 3211535) (lf 4228128799) (lf 4228128799)) (lf 1396149973103820838) (lf 13758980293) (lf 9076870067985174806694)) (node (node (lf 99517413499043) (lf 3391811) (lf 99517413499043) (lf 99517413499043)) (lf 35738222026781) (lf 12544200349672429731908) (lf 59930565189677))) (node (node (node (lf 14161191059) (lf 141303419314353) (lf 14161191059) (lf 14161191059)) (node (lf 1417261) (lf 3391869) (lf 1417261) (lf 1417261)) (lf 9445602264933595480224) (lf 9224371956933029609626)) (node (node (lf 101715094446217) (lf 141304224653533) (lf 101715094446217) (lf 101715094446217)) (node (lf 132504104607913) (lf 138551351017536) (lf 132504104607913) (lf 132504104607913)) (lf 15638143175) (lf 59930162520133)) (node (node (lf 14966579351) (lf 3178785) (lf 14966579351) (lf 14966579351)) (lf 35737953542169) (lf 7449731143) (lf 136905372803303)) (node (node (lf 56628003282983) (lf 3342673) (lf 56628003282983) (lf 56628003282983)) (lf 106115557187765) (lf 52232775720983) (lf 139104127639781))) (node (node (node (lf 10182981046451145187346) (lf 2056419) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 12685025453) (lf 131951596797976) (lf 12685025453) (lf 12685025453)) (lf 13624729795) (lf 121510733455517)) (node (node (lf 120409073885339) (lf 141304224751857) (lf 120409073885339) (lf 120409073885339)) (node (lf 12550840499) (lf 136353804124246) (lf 12550840499) (lf 12550840499)) (lf 1663051) (lf 130307766132901)) (node (node (lf 2617548835) (lf 3195179) (lf 2617548835) (lf 2617548835)) (lf 136902151184553) (lf 132505178595533) (lf 9150666052579048063144)) (node (node (lf 89464347826477860678582308) (lf 3342685) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 7084401006900703232156) (lf 135804653068439) (lf 9298226494919463764140)))) (node (node (node (node (lf 11275534473) (lf 132507192058031) (lf 11275534473) (lf 11275534473)) (node (lf 128105521225897) (lf 3178861) (lf 128105521225897) (lf 128105521225897)) (lf 105565935583406) (lf 14564368537)) (node (node (lf 47830836387863) (lf 136905775456441) (lf 47830836387863) (lf 47830836387863)) (node (lf 11745452199) (lf 119858847760436) (lf 11745452199) (lf 11745452199)) (lf 15369609413) (lf 122610177982670)) (node (node (lf 10805813403) (lf 3547567) (lf 10805813403) (lf 10805813403)) (node (lf 103916265447573) (lf 128658296356966) (lf 103916265447573) (lf 103916265447573)) (lf 1053962173398212802) (lf 131407277777063)) (node (node (lf 29139809902627) (lf 3391803) (lf 29139809902627) (lf 29139809902627)) (lf 105015911276699) (lf 14430134419) (lf 9224444023324234498250))) (node (node (node (lf 1204243) (lf 141303419363565) (lf 1204243) (lf 1204243)) (node (lf 102815948431523) (lf 3539315) (lf 102815948431523) (lf 102815948431523)) (lf 141300197744801) (lf 138003676373211)) (node (node (lf 88520954929301) (lf 1135045110511911098) (lf 88520954929301) (lf 88520954929301)) (node (lf 11216124826914795126824) (lf 131953878499386) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 118211393151171) (lf 15772459235)) (node (node (lf 6375596059) (lf 3326223) (lf 6375596059) (lf 6375596059)) (lf 1515577) (lf 14832771277) (lf 57731273498665)) (node (node (lf 125905692598437) (lf 3227973) (lf 125905692598437) (lf 125905692598437)) (lf 68723570860085) (lf 12544200349672429617172) (lf 62129722662989))) (node (node (node (lf 12013756563) (lf 8892402629997261095088) (lf 12013756563) (lf 12013756563)) (node (lf 7315234859) (lf 3539325) (lf 7315234859) (lf 7315234859)) (lf 4765294659) (lf 51133398294605)) (node (node (lf 7969822190145161576596) (lf 1153060609606910172) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1080969475564880040) (lf 125358553464916) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 15638077637) (lf 57731139018789)) (node (node (lf 35736342749209) (lf 3178789) (lf 35736342749209) (lf 35736342749209)) (lf 66524279119897) (lf 14966989007) (lf 136904835915945)) (node (node (lf 6912598055) (lf 3490133) (lf 6912598055) (lf 6912598055)) (lf 103916399665325) (lf 47834326425623) (lf 139104127639725))) (node (node (node (lf 99516339626131) (lf 1859763) (lf 99516339626131) (lf 99516339626131)) (node (lf 15906349229) (lf 102265856147496) (lf 15906349229) (lf 15906349229)) (lf 15235375299) (lf 139103053717661)) (node (node (lf 120409073868947) (lf 141304157634800) (lf 120409073868947) (lf 120409073868947)) (node (lf 12550824083) (lf 126458467762266) (lf 12550824083) (lf 12550824083)) (lf 12175256455500821782594) (lf 1062977070778040484)) (node (node (lf 2886000675) (lf 3211569) (lf 2886000675) (lf 2886000675)) (lf 1116998273120764072) (lf 1728595) (lf 61030076801067)) (node (node (lf 97318121824421) (lf 3514795) (lf 97318121824421) (lf 97318121824421)) (lf 9298010295745849426076) (lf 9076798002144061571222) (lf 7584211051)))) (node (node (node (node (lf 147339658756124) (lf 1080995317913796782) (lf 147339658756124) (lf 147339658756124)) (node (lf 8560118005452542083208) (lf 3285391) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1581121) (lf 1794139)) (node (node (lf 10256777031044749778962) (lf 141303956054201) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 16040452263) (lf 128654940913716) (lf 16040452263) (lf 16040452263)) (lf 1630279) (lf 1859683)) (node (node (lf 10805813397) (lf 3260681) (lf 10805813397) (lf 10805813397)) (node (lf 846777897163571348) (lf 131957099724906) (lf 846777897163571348) (lf 846777897163571348)) (lf 7315497035) (lf 135805726941351)) (node (node (lf 55528357437477) (lf 3195197) (lf 55528357437477) (lf 55528357437477)) (lf 9224227824150620029098) (lf 1744981) (lf 9224435015574619766954))) (node (node (node (lf 5570207763) (lf 132507192074417) (lf 5570207763) (lf 5570207763)) (node (lf 129204361715875) (lf 3424633) (lf 129204361715875) (lf 129204361715875)) (lf 106115557105825) (lf 121510733373595)) (node (node (lf 88520954929289) (lf 208915598770236) (lf 88520954929289) (lf 88520954929289)) (node (lf 106114751783085) (lf 117660629778496) (lf 106114751783085) (lf 106114751783085)) (lf 1035945575865442498) (lf 15504007363)) (node (node (lf 10805829787) (lf 3211543) (lf 10805829787) (lf 10805829787)) (lf 8120639541) (lf 15906611405) (lf 66528037642341)) (node (node (lf 1026915284316102818) (lf 3227975) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 35738221977629) (lf 119311307415701) (lf 68726792429645))) (node (node (node (lf 29138736029715) (lf 811091) (lf 29138736029715) (lf 29138736029715)) (node (lf 4094009381) (lf 102264782405656) (lf 4094009381) (lf 4094009381)) (lf 5033746499) (lf 68725718605853)) (node (node (lf 1269787) (lf 1153060608667254972) (lf 1269787) (lf 1269787)) (node (lf 3959857203) (lf 136353669906516) (lf 3959857203) (lf 3959857203)) (lf 15637979273) (lf 13134568224772871192612)) (node (node (lf 106113677910173) (lf 3162407) (lf 106113677910173) (lf 106113677910173)) (lf 66524279021593) (lf 16040714443) (lf 132506789388457)) (node (node (lf 127005338443943) (lf 3490135) (lf 127005338443943) (lf 127005338443943)) (lf 139100906021021) (lf 12617969311018801217558) (lf 139104396091597))) (node (node (node (lf 117108525703317) (lf 16712130775) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228259887) (lf 119858042454056) (lf 4228259887) (lf 4228259887)) (lf 55530505150531) (lf 1135028616763637916)) (node (node (lf 981886983818403986) (lf 3162371) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 31339638579237) (lf 138553095848026) (lf 31339638579237) (lf 31339638579237)) (lf 129206509478091) (lf 1892455)) (node (node (lf 87650737709102135901454371) (lf 3375413) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 94902964506261946789871642) (lf 5704933395) (lf 13355929156955920744490)) (node (node (lf 101716705222823) (lf 3424613) (lf 101716705222823) (lf 101716705222823)) (lf 4362592315) (lf 1777753) (lf 7584210991))))))
set_option maxRecDepth 524288 in
private def p2438909 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x222a487c8bd121e293a697c3c1118134b603483089a571b6462bcb5713fd2886458859318ad2036016880d126a27cc51048e987fe23a24e1ca4913850fce234852f09390fc61f9802107e134a62c6864c989323cc6938c0f0fbe3122693c8db11b2349633b8c9c9a47014c0544c0f87d2303a690c5390a6a1bd268fc81703c21c9a68ecbaf0a1d338e25e8ce29a3703a43254d199102003425d87251a2f1cac40b81e29a2b183c5724d138a761272688c81710b5342e68387e30fca342a687c6b50df1343668387e10fbe342e5c680271a130fa446d4d0791ae23641f38b8c9a0b05040a6844e971b19cc5c64d038abe154c42d4d0187ca0c7a67fc4b30e4933f643a85c699f71c9467cc68319752f0640b8bc099ef2fa442d4cf59486222265dc7f311c5261e4c38cbb111131ee091853f18f533ce167844a99e3123437c4cef974e221a487c90f147a221a676c345111133ae0d58ce983b6087a673c181063933962598ce3902a1c92670c01501b5337e0e3872e99bb301c51e4cdb84e6009a66cc40311c9335e34f81c70e4d33561b588a499a71af43924cd1923227642ed4ccf8c36229a666c683198d277652089dc9997186c4544cc994b22762663c40311cd3316139832099872f544fd4cc190d232fe0dc875f0ded267e525899e997b06e43af86b70f8e1bda2a3c5450a8d30961b08c249977245c5234cb985de0f3c18e4cb786c20b3c224493793ea2436016890d126d32d61db8382996721dc3cc4cb190c616ca657c8b110f532b616e830a995703dc1d34ca98fb6009a653c3e511b525ae48b896a994b1db44534ca393f61b72650c4990de9327e3ef885c993b1f7c63d4c9b96aa260a64ccb5513a9325e3fc86a10e153256350870e99271a843fc87330e1932464d38428991f27f44b34c8d90162392645c4b50e4932263fc88e2990f0a7401a4c858e9e2282641c981134d151e2a388e2990320244714c7f933a0f3263ec36511492606528898093fb29444fe4c7b8fc2009a4a2c9f7128931e643f8bca98ef1d9c450471390021c4a4d2c4950b8526264c48a59134931d64888a3e928f29244a34c73947e29044d44c7182a2106a637c8e70aa22392497c02d01c624bc4a4ca4b129131b6286865098d71a14634c3fb11cd319e3fe88e298cb0f6c1d04c6386361bea630c68511cd317e3ff88e498bb290c506870c98b7126c0134c598af216ca4b4c3b11181244e489896898af1a4c285865298ab123c2e14c538fca009a628c4ad0bf1313e3ab8c4d86de228a625c68311c5312633a88d6988f2304622ca3d188729445274c418c16229a61fcbcb0c1615842fc4c3d86ca228a61dc60f114130e65b7897e986f0dbc61ac76d180930ce456864c9863243c5044c2f8eda300a616c6830bed30ae60f872498531a542fe4c278d06239a612c2cf08a5308e3f9872698431c9c60fc7f311c930761d58380983714343294c198eda228a609c917130d274e60989d2982f1a0c4764c159302304e4878c11947a222a607c3e7004d303651e8a5113020c2a48ac91513ad302e47888a4981327dc4c24c0794a2274a602c87f0c1e229a601c369114d300635488010e152ffe3fc88e497fb2f5451d4bfb947e29045134bf987fe108a5fbca3912c52fd61c08995923226525f9c5db0a9e238a5f8c4b517b52fbe3a488a097db1f3c45588d897d718544504be98fe623b25f3c36511ea228a5f2c4b50e552f8e49889bf947226fa5f0c6a910c92f7e24f870a97bb19543154bdb8b1618242fc4ba5974a26025ecc881096a1d54307872b10ea17e25ebc2df076e0c1a5eaca59140d2f4e29d802697a31a8436d4bcf825219fc298853f0f3d2f361f08026975f14c45d74bcb8b16182c2fb4bc98df21bdc29e87dd004d2ede2b18bb6978f090c3d04bc58d461e943bd4bc383ba1d5c3954bc1902a00d25dfc80f0f412ef643e887a97771a8c3d5877897732934508ca5914212ede1508034976b1a8c3c04bb38fea2c0a5d8c5330ca12ebe29988d6975b21e41c8864c975708cc1d14ba98d7621ea5d3c9fd174b294451e4ba3813a026c0eb4ba194ce01a454c498f931e28365158a0c83af07540eb8b5b96b6001a5cfc05d0b612e7602e830a973704a41d04b99874205443264b9781ee19325cac415074128064898a00972702641984b9183a20cba5c7c90f13020c225bac00703462dd25c6c671004d2e2e1ef8b6a97130bd45c3c2f7001d2e163cc87a104ee2e0e2998026970324bc491c01f120b24144914b7f8fea1c3247fc8ff000d2df6361850d0f3d2dee3618b798d8a003a5bbc00716eb007c47f8a4912412dce1978b7194762dbe52c898896db1cfc36d4b6b8fae1f540134b6985de0f3c1d04b67881223925b2c7b516c70f0445f4b61896a17ca5afc4ab16bb141c23c4b5b805a240c525892e96b324bc0164b57917a2d564888a5296a728b452c8a3a96a311b42348796969f16542cb800e969b07743954b4b8e7222225a4c73f11112d1e597888a968b06ac1904b438102171a5a0c34511152cfe39c8886967b06e437c4b35966a2cca59dcad90e722b7259acb3506920d140dc8a78967317fc5978b378932170a59ac337063a2cce19f834515212cc65988b1316361ccc5924b3196622c3439c8b1096631cd439f8b18965f2c2456a8b2d8c022b92595c119004d) (ReplayFast.packedGroup 6 0x1bd2775ca4f14793ba608e83a09dcf052c1d04ee58b022b4263dc8d918f6236a771c7cb0f9a009a770cb6b11b13b7e11d839e925b24b40164edd89fe1e5a76dc26b048d3b661e488c09daf0a34145832e80cb01941e483089dab044c1844ed3806a3b465c48ec9074124a600f89f312513b3e34285810bb53b3663a88889d9721e41d04ec981e2003a763c7a30df53b163d388be9d87215429c885a9d8305142284ebf90fe184c45249039206001a75ec6f5092e1a0275dc2b5120b007c4828976996732cc1cf49b7947226da75cc241073d258e51c896303b13ade4318d8a936b292c4da4eb587aa2362665c76d19953ace0c181c29d6300540694eaf831606241cf4ead99761c9a755c0150c36036a754c00905ee0144706839d1166091a527ca51149e22fa753c141015d3a96133839e9d4705140b24b4d910221d45a68b4e9d430754356870c9d3f21c443385f69d3b20044714e9b84860e7a74cc565006917d643585f49d2f21fc6524e9390ee3a4a74ac87f114d3a4e5c48e91891a1bd2747c1b919713a360c081c29c1b0bdc7064e8b895a17ca744c59310f53a0624f8e809d0f04fc08b81649d0b125c0134e779cee1c2a741c47b1d0315a42724e7f905e065415282189cfb1da44514a238f6a39d2503ca23140d39ee28484789cf316045694e7790be177a73ac82f117e310c5124e73892e1bd2654c3a7073e046c5c247e98fba32a23f3c7e7004a1fa26dbc0591b6d26ee52489ba9ce31b6c37086a5090939be45887989b131d046c44e6d85ca10241c14e6b804600843f54e698b1a19b446d8d291ccf192413b811b175e009a732c6b5179712cc3954419829a05445e54417883200bc20b4e638822398634788e697f32a045838aaf05662fe272fc29b048d39765d283069cb719dc33a80268423084410784ec9cb3150c2ed4e57804600941f74e558e6a22245fe870e9ca70c8418e8125010d394655a83b11591393e1a08e4d85ca0ff41974e4b8ed2360a724ca2f10c9391e0d686f69c8b1d6c37e4e438b16182c2e24e41829a17f271fc00b001a382a71ec64d0c9e11d42884d978d421a8c58b4d579aae365c6c5492d949224b271dc4690a21330e3858cc30db138e60928c9c9c6f21946cb85da9c6b0b7c1834e338f5622f2718c7a3117938be159883293ab29044ea4e2d905a37e45124e2b8fee33624ffca4113fd38a62018e1e98fb23d463e4e278f2a194a70fc2dd1a5e0ce470f4e25914a229c3b388fa9c471ed464b8dc9117938163048e049c431aa44008d709c3f294c4c683309c3b01ec18f4993935a264a70dc6b70de935de00580511aed38661fd844e9c2f1e541d34e1588120cc2709c05701f13846440800b097602a42fe4e0f86da11226fcca511bf1383602883a09c170be443d4c8590fa321248cc87d123138263aa88a69c0f07743934e058b16380e4408b609c030bbc6ffc6b71bfb22cc43d4dfb8e921c9a6fcca4f117928a65158a289bef1a146bc4df5910e37ce66e85ae9be31d2c37a4def85e621ea6f6c75d194137ae2c585f298131ad40dc874d0df1275e4eb8c09061137a651e888c9bcf1e946f04de59b360cc26f1c009001a16726f0c6a30db5377e3a686f497470cc45d1832e926324c40164ddd8e8e1bd26edc40911cd37663d388bc9baf002c07b8d7697732ee43bd4dd590f214345be839b0ca5374e2c08d8a9ba31e8c37b4dcf876e23026e6c1d10665372e5a487b5147d37265ea8a4c9b8f295c6098306944729645114dc590461e5a6e1c2ef0741370651f88889b7f1fd4354870a9b7b0b741834db980ba36e26ddc07b06450dde1bb808106f536e623d85c69b6f366443d4db583422f426d9ccbb10b11e463c883a69b6331a41d04daf91de36b63b3887f187536ae65d87969b5332ec3d04da78f461b625f1c4a517c600b26d2c4b50eaa183c2754da380d20c2a618c1d110ca1c346188a2e931b29044c64a0b9482282a48cc755114116ae4328a2d123225fc4fd830b0b561b724e9c9d30b6134c630380691a6222326d0c3ff11cd367e303835d1115367635081d50e19366e4ef89f713213666004800b0d8d365e4ed8a51145d3656239846d09cd364e301806913b236026c8c1a1061d363e39884ec9b1b332451d4d8b813217724ecc9d1013224644ec85dc9b130acc4174d878af216ba6c2c59b01f1360e1b488a29b0315e42d84cef99de1b6a490c01f09ee270c4904d7f974e1b6a6bec73516a721945a9888c9af70ffc4724d798fee238a6bbc5110ca535d660a830e9ae71b1c43d49ab884a245e48b89aa9ae307443864d6f96aa35626b6c403065d35ae172833096ab2d544ff4d698e6a221a6b3c32f03da108a6b2c58311fd358e34186489ac302641fe83309abf1e8c46e4d5d8d461eb424186d89ab71d3c47788a29ab31eac45f4d5785ca21926aac8ad11ad354e457839e9aa31a8c3d2873f0db1240e525890297032e040164d4f893e177a699cd330efd353604c83329a970b741984d498f021dec28f84f69a8f200466c4c5980d231626a2c8010e19350e1d584249a830d4416f83ab060d34fe3ac87249a7b248400f4d3b87f623925abc3c106a2244648888c0947f2d5c51f4d398af201a42d84d378bfe221a69ac357111534ce143822c92030b8c47fc90111fd34c652289150b6124465298911147e)) (q (ReplayFast.packedGroup 6 0x1f644298855200e4052804d00b0dfe402280acd1d1591402e6d0900aa0271ad447187f31915403e7028bf1191615940a7869aa017402c47187f3201e1ad464550118df21bd413a81bca01f238c3f98ac71fbe1f644298855200f3124166886f1cb63484803500d8566108a805c74b20131d747ef5007981e237a1d9c3b3033a0c1a801d0031f65347645587cf1a3a401672d88d6a007182c800c87f1fff1d844504ffd95860eac5fc4d1d8fca1adc45588d904e609a437d87990f3e124c2af8d1c9ff70ea446f4fdf91ce238c1ff8fdf1af2200458c4ff986aa222a668ccd114753fde56d8d7915b93fd635b88ab0f9e1e5c46b88d9175e3faa7f9cb051d3a2c0a7f8c4091f493fbe2d9830b08f606546874fed8d6e22ac3e788d711b21bd429d8feb825219ea7f4cda115853f9e2048b909fcb0acc1a684229fc70dc44544fe19276252a7efcfdf0ff22c7c7e68aca9fbf2b1c7e68b169fbb1ad43a4887d0e493f6e35a86f49fb31ad46504fd7881a102c5c04f9786aa3e5a7eacfcd16413f4e3a788a29fa335e45444fcf808218c27e6c8ab1f7e19dc33a8b6b181e23627e5c3fb1f853f261d58fc7856626227e2c2df13c53f0e7d488e69f830dc44524fb19f6203827dfc8ab11ae236c7dec3e916d53eee4a089309f732ebc23c853d0a76235a7dbc4830b5d271e48389c69f6b1a844f14fb39f52376a7d8c94916b13ebe2c085dc9f5b3eb41ad835114e93eb653c835515213eae1a4833f14e9292e1d58a4a9f532bcc7d3c68515c93e96172832e9f4708d43ce4fa18aae15842754f9f801e11cc2fc4f9d8762108a7cdca790e822b2a7ccc24319513e5e4448f9596023e4e3a18a809f23135426d88569f1f020c1f1831e9f1b0d2c1a48a5a9f1711a43284f898fd2009c7c3c49b0df53e1614d829f03253e0e0f0872e9f03376c55c4f7f84863b8c3cc4f7d9dc61e5a7bdc48b0b913de6019855d1eef1e8451a82449eeb1d443924f738ac2157423c4f71829e02b27b7cddb15693db62b084be9a8b1aa46a24f639bb63d8a7b5c7f50ef13da60a580f89ecf365c7b2c7ab0db13d8e6638aa69ec31a8c36c4f459e8a2c7c3d58b109ebf15944118f5d805e1a727adc6c50d330bc443d46978d3200c434b4f59907a21143cb4f578b1e1b0c43d4f55892a13927a9cf4316113d460a780ae9e9f1afc3924bb397662c127a6c7410e8a2c4a7a5c2f110f6061c18e4f49863e0c9417881be9e8f0d041a18a5a9e8b1e9c3da8b0e9e872b943028a669e773cec5574f419e7e19fc2e14f3f8b8e049c2e14f3d85e6164443d4c658cd6319279dc8bf076e2a62793c2d304e2392613287989c2311a42478d18978700241798bc29baf326c45f45d78bae0cca68cc797146a1fc2519c183146534363a28888992f06845eb4c658c6a19bc51a8026978701ec52cc321063e09cc0df4a518c2a3822525c2df069a06841834a4987fa0d042114a418a1a11e251cc615146f1d844534a358f2e09ac3d04a3384ce06f24c4c2e507fa0d040e8832f1312108a518c19f17a128b635f8d18945716547084a1f916a375a50cc8ad1a1927e63998c9693ef22bc63249f390fa2f0a4d1c28f1e4d007e4d1801e800f268c003497d934625f2016c9f300591ace50f86b2924f287c493490b943e242a484ca1f121125e650f8978923f287c48f49079472241a4adca3912b5250651c8940927728e449d49eb949628624f2ca4b13d5271652589c492df292c4b74959949625624b6ca4912d9257e524895e92ab29044aa49e394a23922232ca5108c9277e52889e4932f29444cb493594b224d24d6ca5913c5266e4d6899a925727dc49549b193ee277a0bfca2b02fd219651b8864935f28d443249559462219249aca2d10c924ce51988648d6727e43594465935e1192495c9b108c905fe4aa817e805b24d40164927926600b200fc92b003d2496492801e9217249c00f40079216001a484c909000d241e48380069e731ce4398873d151206e424c86f910ea1ae435d800f00f6172443b832302521bf413b853f004d2f1e36288b3178d388e3998e22995322cc6544cc38d42330a5a3cb47161136de02b8db69aef166c6bb4d3186ae34c26ebc59b1bad34364798d0c9673221459c4cb3916632ca72ac6a11ca93bb635b8eec9bab22c46ea47138d521c4a79bc8af11b5332e1b98cca9ccb1d2c7324c4d8ec63132755c3731d5531961778c649b6b1cdc6da4d1f8d82347a5dfc6bd177d2f0e3608bc2975b21cc5d64f358ec23012759c2671d65106643f84189e6723c47864f3186ca32e2747c3611d1d2fc64408bf096fb22c45be4e3b8a5e38ea797c763114d3cb619a8331038e218c6a7872c9e5706ac0da82469e5318146c54f2784ca0b52792c1290d023c8e01283f89e432b6c78fc7f711c93c7628586489e37142c3cf4f198ada139278bc4bd0e5d2f860da8026945f29445178be09e2b1f2446c4f1382c6114a788c5650aae216a787c8550ab22172786c8af1d693c2e28586bd10321e5a784c33d172528565158a149e0f3bac4454f0583f6139a781c40f11c93c0600a80dc99c722046714eff8d0a238a77ec8671899322e4408c8a9df7125c6874ef98f1a194277bc307130729044c14ef5910221ea779c1b70ded284e5288a129de3045c2264c4f90fa313a777c4970df93bb63e887970a5e) (ReplayFast.packedGroup 6 0xc2471a8b0100d2065453388e5207640cc37b8fff0f9e1f6443e906b97662c1a819c6b50d6e27d6581898590022c12081c34d07560ffc16f897f130a26044ca8915134e0e0c1c088e511ce10942118137050e154408182ad125a2d64486894f1a7a25244fa815b01c61a4403486030b0a360429385b293572a048478ac316120ffc1a683ab130e2c042cf837d11ca239c8198b2f168e26ac52387d9122e2fe2819ca81211e2b0c1ff88e70d0623943f983ab05be0d3458489871602424c18488ad06fa17342c9906b1cce23645c6826f1356168481989a920e62fe24d5c5510756222c83b8a47026226aa849cb090b3e304c52385a9168d423e204908f11c9424609d8330a11f286483f908d960e1fdc582508b8afa15fc48150898c1e17da843c6b70ded42165938bff1639420e0c48244a103262c19888e7185b023c616507fa0ca2dac6834fff8c363ffa83ec93513f61b6a83dc611096a17e283cc0df0c990a2e140828b03dd41de456861f20ed117622e89e2a0ef222c51e898120b6265c16f88d911ae0ea432a838307023fd483ac57f00c6274a23ec57d08fa16ba6b3ca3b148e2dbc48b8d669f770cc476b8fbb013d41ce3ae88549a0f22b468350718d7a39ba837c60f123141ae83587cf0fca1f645c68e670b262bb43fb8aeaa0d72b9c2c98e670ce63274835506d8ff22b1a835cb6b20d32c443fb8b0ea0cf1a8c5755065915a19cc6844ebf86e23afa831c61b1231418630784eca0bf1b1411c8e6ea0bb15e42ee505b85be0ed482cc06b0611415e0a2844ea0ab1dec28f8780a0431ad43e39020a0a70a9441950518d6e1f4c37d504f89321722826c6b520431d1c37b4fd583421a846da880b20413f467e888ad0cda236c1d4837d11ce0ffc8268fd5130e342c7e68a19161e35e4588498783421d0c4c38e349fab3f5450c8d7916494136456866d11b6235c13b87a30b1a2b341f78e670236049432885c50b9215742ff847b1c76222c3e787c9147a2b147cd89fd209306843704fd18cda1634733868311ce0ffc53c8fcd14323f445435047930631d4184888b00ba17fc2e25041964e40bc58e4ff5850e24ba733c8ad11b6235c733864c9fdb157471d4e69915a19b446d88d704ee16347348fdf024a009c5d7865100963da27efc58d0cda3f0630a85c482ff2a647ef8fb315aa2c2c5408af31f822c241aa903f160205fc6098a470b5340d4444417f95aa2a04579903f16020d542bd82df0b52376c344868b1fda0c2c184819507522fb45829035111228f45218c0702fe16d4581847b0e96343a7f6caf30d161a2456a8a81207e2c041aa857b05be018c81a8889147a278c8208b051fea3fb43f9874b11ca2c0c20590458d561ab45ad50418d161a248099040a06b2a04398873d0e8a2c0c81a8b06a0672a0463a895511121a7c398873d0e8a2c0c5838881206541063588903208a2d622d4ca81206e0d5416f837d0caa195c32d89230b52291c82489170d121a2c82090468b5319541aa888911161d142d48b0706121f647fd504986fa291c48b88e711c64104206840b160a20145ac503f86aa15ec16f81a10e86222451e89fd1302278c81b830b0d3e1a9435386a10d4601ac0318b03160a23fc4408d3d09061b843db8b07096a1d4481ec80f0e493f067ef8ad515e615ec5408b0b05be3ecc2e6837d10fe40fc6ed8fc116023f245338069207a41244bf8985130224d448a89a70b6219548208b050d522c0c3a48d15114141262bd82df06160c240ca83a917da2c1482485b113a224d434f86a916061d2437b87d9160e412e3fb8b66a0930b7c18483b50d161a2432b90489f9321fc30988a1114a1d243ad837116062c1c7e48ac2a0930b7c1858309033a0ea44918bed208f2d64582904588163ff640388e49f832a0481f887f05be0df47e0897f130a260449a8915134e1a843518b03160a410432a904514ce184c4528c8506e23ff2822c0690b62410e2ff8918a08322ac7df88db11ae2b0c1d487c917f13f060d0903f10fe0b7c1858a4b00d22b0c7e08a66a07f21fc19b8353114a184c533503d8bfe3ffa81dc7490eb640e658187f9160d40de1aa83b385be0eca2d3c30b10be169c36e503591021ad4819c4b519161f6440b872b0dee40c60c081e2a05f1fe45b3502d90fe183c7ff50298afa15fc47f4fc18c263f027efcfb30b163f7c5858a8115e62c0454c81a105be40a458483550e86222451e898114962b0c7e68b050d4640ae3048db8a0530b7c540837d0c1621fc4529019066e40a458288ab1f9a2b0c1ff8a4b075636844bf8981132a269c1c1838111ca2fe431482250fe61f2449a869f0f3140a639883370c160b7c54081a10b161a8c6dc898b1bb6102419890278d06023c63c50259f562222811c589120d408636e8b590a52248a80fc7c5003e287280ec40d11cd406e7028af6a033182c43f88a0a02b26cc2425003834236e64fe89810dba36e41854fdf9f66400c7ef868316162a045798b09153234741aa86890d162c1470290151605405e4008b66a02b1cf44448a3d02fe290a809c6af2017161c4f1417f941a0b7c35489e30b12161c803870d100624c4483822b032e05fa803c1cf03962d6a7efcfb31fbe401c58e88e30ff220045938b2320131adc3e38deca00f1d2c8094fdfa016402437f88e711c63f7c1ff87f31002))) (q (q (ReplayFast.packedGroup 6 0x102486946b38b3e0d5430f858d125e10343594ff98df628cc3cf4fe794661bda7cbc96d045d380e3a386b50fb21bda4f8cb210d462c4a2d4c5a916162a0458483551bb61a0c87490ed14ce2a04585861f1c06173430689f09c072c2c5408f9714ce0df416f868316160d547018ff89f2f19b42c6861f06aa17fc59c8fe71f2d43a63418b0906aa43a4876cfa9081238147fa8b02a1d71b1443d50e981622c242c688ad0cda193484885c50b9217fc23d8d35147a27f48748499160143a61aa89870e8641241d48d5ea1cf1ad42d650e58296016a86cd0910ca142ce0a5865092a7249c4a950918232012c0424e03947a260430b8e02a07f265c4d3503583a22c6a80dc4091feb1cf40e8888916e23e924f8c68306aa3f9c444873d0e8a10244f8901b1f5127c616f837d0b1a22b43368e031a5217144bf80df02322dbc4ca83830752237464e89f09fcf1a0c16f837d147a28ec4c08b6f1c063ea47028fe715ed380e2c688ad0cda170c2e28d290c92017408c804b01f211a4297830900620ea42888d6796d623721dac2df076927c65768fa51c0a074458c45a996162c246ed8ad502fe16a45798fa9150240fc580857b06aa0b7c81a8889147a28ec4f18b6f0d3e102447287f30b5a2c0c382832e8b5b1d2c64545a98d062a041aa8ad505be187c45685a921b242cc7fc89f1147a19544fe8981132e10244728c6f1a820ea41d58ac311e62c1c3a287f7160a3b5458081a10616018c2d285ad13c61b8435386a50a562dda6a0c2df06120e0c1c08063026e3fd22d4c61f0bfe2cb42c98b670b522b0c4798b070ff2380c58145a988122a041aa82df0756040c6a08a4b1ace16a458049f18c3e2a041aa8ad505be43648598ff920ea28f451d8b6f21ca2b0c4798b070812239463787ff2122265c603847d16b2249c4a489f101c61a441c3857902fa278a872cff9147a265c4c08c0706aa41d485990d905be0ffc1d58d4111ca31bc1c08383032e0a1c09b847c9dab1f3c46e43b5876a3b52871c52b124543864b7822ea0f7220483d50df832e0c2a86ec7cf0df5436e1128e6ea1b30d544458ba520b542ce1aa90b2a1af0ee445f8257070143563e08a309f93023c19b8e1585ca38520bfc17f15312fd639e81d116e72dcc444417f95020cec5408bf505be05fc1db8af308123f244bf8c13132a295c1c188e70c46373a7e4c40921a63f2456a8c9716022394473903b20323ea27e4caf305be0edc32c8dcf14a6260c1848c9711ce01a45808fc91f51434e57982df076e2c244c38b0121aa434c6e790d912fe265486b50d394a631d444488e511ce1cc439e87f32066434c7d450d9876e0b7c184805d1c6a06541be8f3b1b9e1e8c32a90d9111622242ff87310b8a21d437b50d9947a265c86bc3830c46239a86acb0905be2b5432c857b1b9e294c63a8955168e222434f88e50e621cf43f990d399162c0a868c4991a1d433e81986f6a19b162c2e350cb82460372856cad90ff22b72099c1330082038a823c6a10e6e1b725fad0ad0c3e05fc5408ad50b1a102419d892f85be0edc8238b0917ea294c5268983132a0c241c188e511ce31bc082803b1ba204dc4974bf585be0edc6e788bf0a562fd4863810902260e0c864c30913062662823cad505be0edc3599047149a26541c1813711cd411e16f83b71b9e22fc32a852b17ea411c863899902120e0a863c665218b242c4f646b395aa0b7c1db898716021acc529898318ea0c24445805d0bfe42ea359cad5076e261c58082df1b9e22fc32a904713321acc08983091826291c85b888a8d6714ac16f83b70cca27a44f789ed128e007c1d982570f6625fc6098385148e038c44480010006011c39e86b312692fd616f8bf4a1872d5445f50c190022c6a85fc775045d42f624c86fca17712642e350b98b1a171285bc5ff166d42d671a83b3032e2dda859cc15206d42b60bf8409150242ac85690b3069a0d4c5618a671d7e398457250b391ce0b7c1db81370d1e0e0c572899913060c2464b806916023f267e48a66a15b42ac54090ad067623946e8c2df076e1ffc403880b050e2c1c5828b0307021af43a789991336260c52b8e35192e22fc0ca8dd1160142b6540861f067642b2858c2df14a629344c18955132a0e0c1c0817d0eee08bc00c819d01c642be031830ca15b31bc850c2df076e249c496894d2142373c45f86610cc634f45fac3b304ae2fd44bf50a185be294c5268983132a42841c150ab95020b7c1db8b0906aa261c58090a9147a310c4cb88bf070223943d18773044a1fcc8198e6f160942a65848a810b3e22244458b470e621cf43a286070b262c0c5838a670d6a220483d8ce319160294853c817006942963bb822ea14701ac18650a185be416c184806301c5427e2bf80630b61427634685dc97e71a345f9509b8d1a320284cc35505be0edc51e8a3b188626044cb8dcf117e40dc71a905b061214ac0cb80630b4a34f44928907126a251c4b686af01c608bc1c2447d925a11f45ac417f82fe2a6284bc87d0e5d42563518a9ea1272a843fc8a9ca11f1fcc5b35077915a236c46c87e5171941ce3a88c8a9ad7023c6b5447d9a7a11f44814fd1896a17f24d5c6a70d4a240a0bfc17f06fa2c2c54089ab15aa16343368e691cce2c2434183551fa126ae54082df0c3e423c56183ff07560d344d581031496) (ReplayFast.packedGroup 6 0x30c63fa86a9186147ae14a82d2a3d30d5c89d51e78c023602086c427021a108a8f2c5210a46361a8f1d1e1084a043c0858d80a3c304540888d80a3bf0edc7834a3f947e222a8eec40f1dae23928edc2410f3147663418f628d9f310c36788bca3af203c83946cf980e278c36785aea3ab1d0c0d08d7f9afe22228e9c15102960e8a8e8c6831bb5473e81489570349473635286a711fd472e1b988a4a393348c2fc51c78ff239d26ebcdd7061147161598a48a387265c8e0c64d237f037c73651bd8d0a331a8ddc0dd01b205040b351b98f921e5a859c4e9216613b28dbc7550e4d46d6241848116ed46ce49a8a4ca36320647bb51af8aba19428d6c14502cd37860d18de0a3571f4c3e88026a353074435583330136241a8d3c081063d469601180210fdd468e3b384eca34311c42aa84bea33f12842518b5aa33b0fac1f6802697a7236446b83eb07da2f4a66dc8d911ae1bdc0948cdaa3370ff48c88330a33314f4013519781de19428caca53117d464e23384bea323278c4c5518f823a0e928c6c6031a71462e13583a4971f2e3c4c5518990ce21b41d083a704d20fe28c3c3a104d20e9a8c2c3b11f8d460e4168bfb11110a0e1418177045946066e183a505323b6a8bfc1b90ded45f61e0834d034245e28a4c69f10ea452436c517b8e821a8c3fb86d9223736244fe8a249bcf1a8c88d8de6a15f15ac85789cca2f327fc4c186db22ef21841834eb590e63ad28bad11b0db12dd60cd8b74a07b1af481e4e23878e330e3e088be940f1a9c17089e28e671ed435087330ff2281c3858cc31c462824505852713fa310c5138bd1117e20b48b8c11504be007c2a389cf0ad5281e3fc88e511c61ccc35087b50a9a281c5138a2513fe282c6218bd10db2324c45e845722ea26f425285d322e145d6293816f136a240c242857f22e30ca44aa4a078ff2238c2a688e5140e04f439986a10f6a20b449689cb22e21b645008a55117a45ce291856aa2e31534290856aa2df248c8b14a078ff21ccc3da828904fe324c503882ea2db2dbc49a8331065e1aac048809503ad45ae1b18cb8a2d3051c05451678d7e4596360800ea2c715348b0c13d16b1457e19882890665457602f82e30611456e2e285c70252316a8accf8f1799455e00a84e896ff1aa45bf4f7790e621dc7bb51558e8622228a9c4951da945463448c80930f0d544c3514f901e1c9a8a6cb0d1d3a2c3a8a5c73d1111452623d85c2a28f126c6ee51458d12238a6d9c43f1b65450e2bd862ca2830124042513f8aca209289ec2cd10b144ee30380691a6a44e65d28308a0bb180482e425382e2094c1175137894e177a89ac73f150505d60ba81a6a26718042bc85dd1b1a222a895c999225544c62b58830a25f09bc169512d8f6a20b2895c3810ee62392894c65d0cbe3f5a893ca4d135a18aa892c915135d34b61a78d2ca2470ffc5ff512184ee0fba49bc7411bcd1a4649b869097df21f45f7511f900223926f3c1a11bcd44764718d790ff22c5a88dca01126544662058c5e98a71f8c6294ee191563b8288bc91b0025445600981f183ea07c413e82b8a22715ac00f89cea2231a8c887c7a50db12bd65258af4a21b307c645410382062a62885c87d0e9e229a884c3bb1181441e1dc91058f7a22fa2d6c6b5183e16b2881c261117d43863d988bea19f07447d250c98d5a072c38650bfa05e2a72857c9b51246067c7384fd98e963f62851c47b214315ec2d74fe789323b562c586090b85374630685c4925f09fc0f945a98b1a19b42e243b38b1a19b459b41978d4a26dc242417f91563b52081c2df02fe16a4540819716160edc1d988f515860ffc1a6892f15aa239c63788e51ba242840818a53149a295c4c18995122e416c1c18425026e254e4a9815a82070ffc472834d076e373c45f86590f46040c5258bd7160206543ad90ce925f0d341ff83b705be167c6d090fd125e187c7d4860b215e373c529898314960c24580805d21750ece0bf85a9032e2c2c1db8a8105be23ec583840921922b544738c6f11ca1ffc8508a6706e23f9c5298a4d130626541c1813716b2428c30f857b1f52255430983b3160240ec74a4fe78fee2c143fc8b030d7a1fcc1db8dcf117e19643d187b515e62c04737903b1fcd42861db82df06a644044bf8c13132a295c1c18dcf026e1964850417d82fa42fa864c33b11ce43f42cf83b705be24bc30f8fa910fe182c85790f91b9d42be16f86550c46390c1c1805d21912fe64c183088767068485789aa850f186c51b419795020b7c1be88f111de2b0c58383ff07560d345fc89a9134e260c4cb83b31c6a0e0c1c088e718de23940cb8137050e2d643fb90e0a163310c4c550a385be29344ca8381050e0e0c5298983005a249c5ac8973129a42c42bf908b01c6065c851510186a634b287fcc9b061143f62c5858d1f5143ee5638e9d159143e66219080a15331e47218049215143de2c089e2a1eb184c74a50f386e2382643e8e08a1e3071c64950ef8af2176a876c6bd21d31d5464550d3941a27e2704c61b1c112d863078b609fcb0ffc1d58fe4a16715542ba4a5190fa2942855c615166d42a6305858d1c86170c848808508ce34a432580231162156c2885099a16619222d4c5a916111ace3e386f48b5316a41db8a8106aa261c58090d30c3e1acc56a90a9215610342059098a1a7)) (q (ReplayFast.packedGroup 6 0x4e36004808aa7170d9c30b80811e0110a6212842904fe0ada9c4c0090302394a9c3c00d09394e1616e833282df1a9c0b786daa2771cfc351913aa70726e4242538190162394144936e99870ee4661537fa1fa32ea9bec9fd0db13c2616e8f08a6f7002c04253798eaa1c929bbc25d04c610a29bac25b056d4dce20388e6a6e31a8c677536f8d421c329b6c7ab0d46356436d936b8752065418e5369830206fa9b3c35b22a94d963dc8d3ca5ef22d497b4e8d84463a3411053638f92235a9b0c10f08494d7e07b8d28a6bb197c32e89229c23124c708535b801203e29acd10517014d5e1d483371e0d37e66fc89daa6ab15e46fa5353878a4d4633188c0a69f22cc6e152a9868a0cd2155c2ab25514d363a488a2a6970fec60f53498b3221ea9a3c7ff1e054d161e187bd1e0d4d0e034830ea6831ef445f825b105d2fce6648bf2a67f166c07b88b50c994cf60d98322991b1014646490f8f6a1cfc4874c99993248ea98cd31914794cee1d888bea673021c19153378786108a99ac5450aa220b2999c40317254cc62868648a65f11ac43d532d915a2372995c94f02b544ee3d28cee99630d5c89d806919614ca623984bea64f09742115325910e4c8e5d386dca64303dc1d2531f8f561b6a98ec0d101194c6e32e88bc9a571ed4695531998864c5e32c88bca62b0ea418753138c36185404653118d3617da987c46d09394c3607b8650a617278c4c58b92a6133abc0f1530780aa014c43d50df85c2437a396c8690e594c1606d80dd009202ba981c0810b894c0636e886106154bfe275919309d94bf63e884910f2e158c23c52fb859e215295dc74d25754be61ed92f785de0e7a97ac7a50ef1175e43185d6a5e7388455a503f8016021a524c3fd05ca292481f8380a5e322cc121879ea5d30c8418e812525d14bbe177831d25db0f5c1ec8026a5d70bc435d8321063a1bdc37c81250a7a4ba613b8026a5cf1cfc4434c5f84fe317a972c75718054b8e45e88c10f760eec69e52e190ce21b41d083a7025209a401352df86d20dac00b52dd81de04aa96dc01709cd4b66150841d0062208296ac58b25a94b5e35d86faa5ab182c2e150238a7e04a401345878b0e408a969c2ef234d4b460519164a59f045c07d52cd8c92192c45a813f022e03e27d8c3dd11b118c6318862b026a04247d852cb915e236c46b83df19394b264558b6b07da236a963c8db11be21c443985c90de60c8a962c7532587077c39352c19c0a2fc40a780a8a57f23cc167885c85032394637813105022d6295ec2f30d7a21b4178800f05de3ddc299846908de1c9439781e318124aee3a987f0a573007c50e87c2a56f1b448bb52b596922e9c6a84cdf88122d9c19787f319bd4ace03d808301f546be2c691af1a514ac616e8339065d468627691a109d14abe0928084a55b29d454e8aa115223f1c54750cf95d2433c55552ab8642013c72952a985622e02953c129023a0e8a952d1f1110d4a8e30b80d4a54314bc287529f880623aa94ec11b01f14a6e093867b0b8216f4272529984ce091294bc26706454a5629b84e688630f942188123023e236c949c873063d4a4608f844ea51f2364457841ca51b048c0b2528b823a03ea72ec33f05ba397444451618a8a4582944cb2b06454a1e18f832306d206fa942c57509c94a0635e927f91021cba462c3c111892dd6241848116e9488e144922294631a849408a3125064a12518cbd1146249fa04bc0970d1e1772942d00716b207bc12e8922a507073c145870ca503067c93fc19916ed49f60cd82e1061549ee04c80b499bb33742d952798ed222a293bc8b30d7a206c8ed52758d0a3682939c7c124e30f0c45f488f8e86223a937c8fd11b149b61de81a3061d49ae34588e6a4d33ea44715267889a112442788f6a4bb160492e5265893e3952931c7f31cdd49868788218a4bf101c5c0525d8d0a177292dc8f11145496632492578aca1e5a098c12f0262239a92ac29305a9494e15983c11ce949467758888a49f0b8c4f1524d8eba1be2925c65511794926144924882f305e40b78306a49309f421150dd8d6e4372923c2e90afe278a8f7d1ef06453cb64c689dd1e5949161ed8322a48712042d752418c06362a91fc659118148f64778c84a47715ec32c85b0a4730ef4183825984b2108a866c60d219948de2f684e4a46b256c0d349638a9a1c2a0bdc17b12c548ce12087a0a4630a8420d522f9306263448b8307065e07b4916c3c1084548ae16e8339080202741985059877e4162639c88b18e61092914c8af11b9350e19c83fd1a85489e3ab88a6a44b239c6378690a447240c8b1522188062ffa69cc29b074d275e034860313ae34e290fc8a511421d8c1ba49d98af6180c69c868513b1487643488a0a43723d43b388a8a433078c393521783c61cba90ac8051259484e471854b0c61484647988d8a41f1044198920d8276239a905c7bf2092482629388bca40f00ec0705105878e4412902c411012a0cc26c6cd8d0bbd480e35b86fa8daf26bc43289e3122a304c51e85b306161b5c44652018b1a17224d0c3cd12162682679c8f319e547fe4c98a47111947f6300888aa3f7198445e442b864210ac19151f988b213da8fbc993066547d604e85dca3e7242c4d083ca9bcf1d046f351f1926a28ea8f7c3a91e0d31760e8834918ba34328f6c3cf073d) (ReplayFast.packedGroup 6 0xd1456254dd8c0e34d2a6dc33f1111536632c862ea493213c4228278979b0f8c5e651999c864b54092919892af255c32652398b1a34a44abc64901de141401341ed878249242118307247207b40ec8957034d438e201870511c909761e089a914a648b42128b631a5e0974140810f21c5535e43888750f4228d484154d58b32534e2cd800ea9a3186c66a4c838846320c18354cf91ea36b2a66c87f0c1637aa76fc8b307ba3b7aa65c34b068a2982a64c8d911ae19d48ce54c7915e21eaa62c7452305530e1f2886d10ce0c7446c8ca704ea14fc3f554c190fa1d5492d54bf835a1be2a5ec8f11f9952ee0d5831ca973236c46b87df233952d60d986faa25328f46219119296a44a4a5bc7fd228944a62069107225224b497154b5a23228f4621910711ce31bc345892d16b24d74971417787fa05da11fc23f006952ce1128192a9633ea46d054af90f206bc1f58322a8c71aa4a3154ada2f629f27c3d4ad07d60fb47c354ad90f221c419194a50b72314c46e54ab874a052407d54a98b162b92a53c6830ac2238c397880115d1529643c80830645528e1e983d1004d52863a58cfea93f2374a4ec3df29370f74013549991b6235c1ef8c5289e313c45c04f8790ea009c6298f86a92f100c55f5495957e524e7d48cc6a9230c741bb8322a91f2394637880ca64f098c993425984be0962a46c34105ce07246b6548b81f6009c0a483dd291308dc1cf5487866e0c847d554859022204c01a548396f622c4a2c879f0536204401a5481a9022a0c39e8b0ca9031cd43a18a84a8ff2c543a18a8ca8fb098c8f9528b874a0e7c0a4928aa3e315e48f891fca8f715f42bf81d6a8f31cd40d18bd104c60c1aa3bc751102a12cc394547598c22bfaa39c6a10e6a1b62a38c8ab0f921e72a37c66f0cd6009aa36c8790b1e1644190946b8356003aa34c3511695519e3008886a8cb0b7c1a89463a3e22d2a98fc6a3263d518613981c2a8bf1ae435d800ea8bb467446c945b84ea0c8aa2cc8b10f2d515e72d87eca8ab21d4a29c53d0a7e1722a28c1b922fe1be429e92e8a89f100c565544d8bda3dc2a25c1d116055126434886b282505de1a281771111511e2cb80a8a2b3469c190915904e6511609483f4a88709dc13a8324a88301f41b18f48a87f1d5427384e30c36005a5a0cb41287b0ff40bb543b96d61e62a1cc5f30bfa184405454378b32009c5c685010c9150d645783df07ba0e340138b8d0a0a193aa19d19d0fb239caa18c11d27a93b9e63f85f70b16165c0434c7f809202a24b5c1511dcd108619d81d10e6e1a840d086dd13f628145ea8b6f12d6304c9b7870f065e0ccc94181ef060e0c2c2a7813904b61084088892d18fd50be43688770e563d3ca16c29f03c550ae0058009093a00940e154298cd619426bfc73f1afd509e3cf879705360912a12c0ab02a5508e3cb879d0d8a508614c8244a83f19c4339941da33a3b82a0dd2c911ad5066093831ea82f23c483f54159ce6336aa09c499166e1bd437c8f3f0a7e504613a8026a44f21f4913527986de23d493c50e590ee21d40a790e4a81f156c237850ea81b00342848246a81721f43ab8726a8131d645f25407835a3e12a02c2f5001d4f560a393d4a8071d1c39354018e961c9a9ffc0ef07494ff625885f292bf1dac999495792be255a9fdc1d103aa06927cbc3c30562108a0bbca47122e28ec5b78a3d132e310c1d882e512d24cec8838fa507060e0429581090f4e34f492481771f2d4fe600a861ca40f18bc3158137240d2d4e3518b52a7ef029c00753f5829a016a10ac215002d4fce1b98f009bcb10241728de4a7e3028400753ef82062a3a9f6c73315414fae0ee821ea7d3102447653e790022a7a9f2c273073d4f8e621933a8a9726b447388e30c560a342a5880c9ecb1a8c7b253e185ca2a3a9efc5310a214f768d988bca7b72ac40d08a76a7b3008434053d7956e1ed455853d580a203e29e9cad50cb22bca9e8c4c7099a15029e7d3cb0ca6192408e93cd8a6e1a029e5c5530a5a15d29e4c3f30ca619249e3c11d0a761a029e2c0a50bed4f0e09283f8971f2e3c5c953c1897e4efe27484eb0a6a12729dec01504454cce00a8220a5fb0a7c01a4cdf85ca337a618c73b186145ee0f581029f3f1e948bd4f678d864bf26f0c3432665207e3b88f66903b1ebc6f0472d90d23e7a394c72d0e5119f640e8033103d19e633c80230cf932c63038cb098bb1cf462e53bb85f6040a97ec4fb25f947561aa91d49c2311b470852f58d464bd28a3c7db228d3de62b28f7898cb18dc6324f9f90ea3e7a86ac73721a94b1640b92c49f071b047c152f9915e4be2978c6c525e13c2e4588f0a82fb095c0be5083852e420a94cc183253145a60289168a77313a42aa84ec99ff33fc01a53b791fa236a79bc3d51e6d4ed63fc93b38e8a1aa462e4e89915a3a229d8c0090366394a6dec3391b794ebe17a887aa75b002404253ab8eb62f9a9d4c3b71bad4e9e034833d061147161d891c4a74b0cf46d153a387424e863418c68a73f0edc45f539d9c86012463c535f916a4d7a9cdc40325614e6612f825b03dd47de0c581e2941f1c4416e91f7141d4e5e3a4887d114d3f8e47a8fe2a72b060c0df539387b623720f9c91b002607ca5efcbdf09c94e4630b85c4a71f090c3cc519581020c8a8bec3c122fa465267aca0119e9)))) (q (q (q (ReplayFast.packedGroup 6 0x2c9aaafd4cb1111430697882f5116a0fecaaf864b0c9203d41cc887510d6164c01a8c870542104c0c98f83032a43043b687672b53568cad495f31f3e2a12af9c733223e2c7a7cfcb19162e3e7c56355f195b62af47158adca183365c39895a521822cbc99255b3ab661d2c3ae95ef87f657b681c88e4abd72ae455491e914bd57a615082990f31579e81295e5951645ec55c55b3801a12741f995e30046002407c95b2a1832b5c57390c10c025692af1c1510292192e32588710c9d5786aec85c4ab5b4eec55d8a77156256b455a55dfabae040caeecab115661ccc55b55db835e009aaecc11901f1575e0818abaa15342a4a6655d582062acc88f8ab4aba72c54ae98b26996b0b7c65a55d39aa22c8aae8cf45273e29dc8248ab099bb337444355cf81b2036c08f808aab9b1aa438655cb95ba15e457655c995b61aa456c53b596522c9c5918a8d276a2c72ae3d44b1501081e10395c58062570e019841cab8322b4adfcc0f11b956f608195bb955615e455455b997fe2c9aadbc4db098a17caadac3f32b670fecad98c270c9d56ce4388c270c9556c66cb86dd103e2a7cad7c1a1150d081e9d08206ab5710cc2178858aab70d8c8d34207840e556c45a858d0c92142c3a895aaab5b1eac8ea55ab87f6569aad4cb23223e2c72ad3cb05223e2c0aad2cb21223e2c6aad1d5a111c943066cb88e52b424c948608b20ab432c3c4008b0caab7081c3ae93a12ab5567e5908e9d1635556e00688b507e64d2caad559796362a1458681a12649562e16888f910b1081e17a88b50066081cac591af0b1a0e64ac795970d761bc4acec7632afd566e1b494baab330da418e5597916a0bd4103958b0b1a563c8d7838d2b2b2374ac85593962a2c745468aa508430b742105591960e2c2c58187331601563e3608bbcab17081c3b0958aab1b2c6474e8b1eab17081c006849d07e614d426287552742288aac4c80111d5365e6cb8b0f0d522c32ac3cb0f161a3884541557f83ce064aabecb23293f3a7458e4207840e0feca4f855d25e21d2c8a4549f840e0fec26284d70e96288c2859149960e2ecc4724a23a5e219f42b34207a93e163445a91af07320e34abf864509fa03bc01384db0a16237417a847b0e62561c3b78207035209e415282c90406288c0c991492ab22a928a4cb072afa3d1451e89fd22922c02ac3c7592ad6561c5938b2916462c545528a8d0f4a5602ac3cf452b062c24ac2cfab2acd560e58f8a8916222c9455095818d464752abfc8b5293e1634abc557d91122a6458083510e662b1aab5c6c1035e55aaa4fd3a1293d55ee46e88d707aa23f2ab6c7331605527e23d83f3001a1274012957b0b2615dc43a92f105ea22d4398949f0c9e556c1cc838d0cfa1d6438b8193032a0714597956d164e2ca4591913b162955b6597956d2afe55f456a557f9e8a1b84580557d94062454ab9557b916a55e69d08648aaef220c43d5575863a0c8c1b38086aae716cc02e9571863e55be19b9566aadb2c7c5888b250d464c92ab5c1930e331c6443d5569964e35e4591556796022c1495a8b08aacb2bbc5738aed1aa22baaab1cae515aa55863018a66a93f22d4aaf84fd293d557e45a864f071a2372aaec2dd17e9555e5b18ac2842f555c5514207916a06ac10391af092a0e6407792ef004e085c13c420783560bd445a83f32792193c43a8399063a081c0c9555b8c92163424e8535098a159aaaccb27159e2c8c58a83512569555e5508a9f15362ccc95a4a2395462c6c5908b13164a2ca456683c10fea288aaaac3df004d554e44085f8aaa3148c863516d81de04941d25045a2da24d42079044aa9f03bc45a85930c9a553634a8034aa97098c5c0554981ea00d2aa3c53f28b1551601385051ef9550e17788b50f321f2c77193ffa5da4ffaaa0c29d083554fe0a38051015d1e7658e865915ed1e6e3ce886f0f353dfe4598f7eaa7b1cd49b78bfd11114cc6458859926612e5e2cd8b96aa7706e41b083249007073c401870caa730b3c3a98220aa6f0fac3f088d8a48b0bbc92255358b1a46bc71d8650982b17242e1805d0bfe305418455338cda163483b88d70f9e314c08d8125235e194471d85c8aa631224273852d08f154be0138bcd29c14fae0d593eaaa5b14ec5e6552b90f654a6178952785e6003aa92c8770641548ea54860d260554860da8324aa3f0204866551d8d6a1d34393500d86b64032a79c4b529e5546e14e81e2aa330fcc27354a18d6a5282a8bc6b50e96504a88dc9370f4a446aa8aca810e8a2c1aa89c3b71d894ff630493fcaa23171c79f8084a96752cc1c0550f85860862a86c1911db5542e25d800eaa131b045e0872e9b7336e451e550789761cbaa82c29310b1540e40d88190069540642d885304e20b42a7fc95b124953f62869426a9f712f401a507992d20e0c32a9078a9f3049c04354f7804206faa7ac26d05a553ce3ac8728a9e306cc19054ef988a25a2974c1bb25d21beaa76c4b10be953ae0c58185043953a6328864902961a72a73c29105a5232e29f88cb11e2539c227844b02460dc4013826b1d0e0e8aa73c53f119609c4013811d254e0e8414782f505a61f2412354e586de112c22682c90246009aa71c8ab0f3a1e5c0c88244a42b201c90a4d8d8c0215e46c69466a9c301f418f45fb87b64e4c18f807d193917d62fa85faa9bf) (ReplayFast.packedGroup 6 0x1d443b588832b56204c20e81490ca61e3cb36966eab57105ca37905f2b56003c5e1966f82062abab36cf3d2cd73d6c0075669876e0ec4548566780b6003ab32c6a11a55598e1f98d1300161664b244ff595762c745948ff51519598655889691589597e26d85f2acb7443c45882072cb659760a886352c7e1072b2dc593221e22c426284db0be617d4434814d2b8757a420e5505979a0c7a887d3a1221d44f61509504a21f081c887946f0cda170429d865507f611ec398913d09161db43aa95c3082e0d945e68bc32caf595c19255c382062ad45588abb0f5657fa89ed13d040e443c2c6946f0b820fec24595c32bda2abc3ac8103082e10740a681492ca221cc215805b2caf06bc00755c3a21e135c103853b0b1a19b489e85c107f61d443b58d972b4a56b420b8a99179a10740189651104a21ccad5831ea6e3040c55a8ab115762ae4b1187ab26e144f6103910f0066135c71d84c50b1a19bc2dd95c328de19b432a847b09be44f4af0c7670eaa57baab7c1950db944f614c829d054200bc2c68417227a365cb2b87510eb2219c5578653160e040c07c956f178544f639883fb2caa1d4489e95ab2b4a568c2168437260a49247a995e0ab8759642fa8e3b029a570ab2cc5f30bea219c9ea8652acaf1a7c3978d96acab57cc58086d914022954b29c8bd16155926b248652aca300c40a48e3b0ca5593e5898b291a562c92887c20707e6344c00585992c92443c45693a10ca556ce4788ebe9c174674705535595ae4d545894a039406280448a8a43110e2b7c6c38aeea21f0fec613910ea42f0b948ba4f9f950a3e7c586510f88f6081c29d83f3098a135c689930f09b6137c32a8731221e485c3b387552c9e2c2a90bc5990016592432988670be61954398964d10ce00341fd87312b6657ccaff875911ca1fcc90b55b387f61cc43a8876b183e159c01a8143029a365c1fd95a52bfe105cad595a301b61eac7c68ab515b62bac17291f0a21f081c68985990a7613141f9800b2c92194c433847b261e195439882a1053a1cbc6cb95b30ece1db4b27910f13f62f54aea564fabe60fecaffcd972bfd56ce1038d130b32136c26283f30016592432988670be611ec32a87312b6659365708af11652592e2bc86011be956ce1f982071a26166400596490ca6219c29d930f0542131414e872f1b2e11ec32a83fb0e6256ccaf995ff917a294c4ff86d92b4556ce1f982071a26166400596490ca6219c29d930f0542131414e872f052621cc26b83fb10b223e4ad995feac9304740a480f8aaf34bb41914207a742081aa11ccc71599081ea1195791162081c9989647972e003ab22c7670eaa208aa11d3a12af222c4a1186e52bd2081c9989643001e22c42cd8f1d0069590e0a4800f0b361932b0ec58d2c3a1932a11c2072af2508cafc858d1162136c2e29607274234a2b01cb132c062ca2b20c34b14d1508e45883f32bc658fc01a94d50c923de42b2930f004a508ab1fc2a11f46508ab1ec8dd1d0b0f741ef8e84aaf3081cabc83fb184e58ee45a8b972c0a58e645a8b972c4a1922b14c0350aba4c3645a859b261907b60bc81ecaa272ae45908b29164a544c551560d979a36ee1798dbaa257447c55982df076e44ac9cf55d596462c747108a8cab6b17f42f9861322d155e6b14841d006638ec10394d507f655e4433960caaf3105cabc820707f6309cb14841d006638eca6a86f10dca0fecada864b10e6581c215874b0eca5752979cab325e629dab1bcab30ff22adab1ad3d50c95433e8678a7cac672c1c5818b0516fe2a02b18cbcd064558be7d68888a95b52b4555562d80ee016ab15d5bb15563ca452f5629806238ecaf1562785be0eac1c1561f9592447c56355b590f6193432480572c4955e6ada858d2c3e22d4103953501ee55e4b12c469001d587eada95f92c3e1072b11d3db151d4f9e9f38a9cac431fdc728561fa742587a69bcd370b8957e601895f8ac3f56d42c68033005e38ec325961dac0e586e26d85c4ac33290c52a888726762b32b0bcb2310022c72b0ac367063d584e0e08278ac231d5c43e9216ac0b16640074b7f83a22dfaadad5b5116a5812b07cb3306722b32448c89110f558366138648abf7535432455b5abf656d40a4841cabff1d44aff560ba53a2372b04c11b27a957eeafd9605840e5812b03c04b2bb15816a6a83f32af1266e4cd8864ac0315e461855fb853a0a84262886f10ce22b439795fb2b2155b6585956d160d443e58a8b23221e2c9a7a2cf45117d57ee3b384c52bf65802b01cb1b0e662c92b00c86f053a0a84433872f2bdd57ee43784c5053a0a84433872f07f657ecaffc76b2ba957ee9d0841710de131414e82a110ce1cbc43988712b671cc423d83fb2b4a56cc6cb82a1098a136c26b85f32b562cbc18e95a32bc3065499255b385260a845e6842d0a6a2162860c023004a0fd2103c207218257e401a95e1116a56ccafd55fd835e09e2afdd5e1040e430445a858d1c7655e2af0c207218257e4af08034abf305440a48d290c9622c471d55e1abc21b1445895e8abc3430401784db0012081c71d93a10b1a578432555f39e8a57cc58a55b38d8a57a2860c2072b6622d486086bb0de257dc01a80f502a2192c71d82430f321d2c3ae8822abef0bd414e95f5847a064a860d5b3040e11ec1f984c527424302af9cb230f4a)) (q (ReplayFast.packedGroup 6 0x5b164448a43147628345b78e1525e556b6b0c847b0e6221cc43395ad0a76136c68985c1098a1dac2f987511b2e5b2c5e696312ab606547a996cd264a2c02ad6c8670e625b1426d87510ed656dc6cb96cd2b5a2a6498190cf9ea63e344438a3d148628ec5068b6f25e60b942048ddb1c2a278c2ea90ceadbb2aec58e901716453d967b28ab0adb70b942048e6d16ce483c86b8c6f07763b5c5c056d996125b5e433886f110e3e3451e8a3b13fa2dbcb6c96d719be2aeab6cc86710de337c55856d790ce21bc66f8f659eca2ad2b65ca99020656b455c56c588f61cc4b60c7510ed656dc59796cd110e28f452189fd141a5754582881f16015aa632496bf07e55a16b548ab0ac3311ec39896192792136c3a8876b1b2e3fd4b4288832b4a56b4b6b8a992606020432a96c110ee5b12b42cff51b2e11ec39895b710da5afc32a85c12d095b0ead08b66ac3311ec39888732d96136c3a8876b1b2e5b347fa95ad15325b5cb0c86552d86344ab0cd3032c315b5eaaf8a43141a4bcc20495a6adab447c582561988f65862b69cabb07fe2b3ab68c8011af5569655c8acd07fe5692b67cab507fe2b22b66cab908125692b65c8672b6d5b260d08aa4ad8f19b468956c59e7a598ab61c5c12d813fd655d8b29151a2b3c1a483fd1fe95b066cb9685ad0a294c4ff8c751602207c36e8b21150e0654a439154ad7f1924b0e80311c755ade42782a2ac332cbc5828b010f56207c5008a432c32221c55c56a987fa2b12b42d661118238cc72855e186ca0c7a1c4c9f10711081eaf08206acb7365c5298a5513fe285436c8b0f16223dac58649f185de5aa2103c9f1091a081a937c299052609e2887c7a71595081e88789f11fee122c1034ff788da11a42cc88b50f3e57a45a883990ca63a660a88e98840f081c26d84d72d6e27c4236846708d2166488788b50caa11ec39896512cb62e347fb867d24de55965979110a4df49bc20980350d26159a937cb8d07ba22d493751119406444456b8adf15ba354456d4ff78e625a1459796bf0d063fdc888ca032aca4d54b258b2122222c92b5fc3dd0b3222d432983972d7e49bab42c5992d0a5af2b5fc413006a159c38a887aac9f2c4c59086a32c9d5af644085f2ad6f27c424596b6ad770cfc54d56b793e211b4234910f116a081cb2d8b8d2d6e5ae611d879ead6f596c8878207171a1dac3a889f10b3222d423d965114320f74398841b07f60a641498279032a5a84b57cb211636351c56656a19b2e568c36e8a011486587c9b38a80acb7443c4f88599116a4e849e455718ace00d24f8c9f10ed61d64af749f1acb6126488796af040e596ca3783d1082a104cb50866d0b82195423d87310ede27c4785803493e3595458395712b0a27c2ab8c2ef2ae15abeb2d84992d5d5ad620d965182a25942b58c8812d655abe103853b221e596c2e0946f2d425abc2c688b508f61dbcb58823b0d7a39bc38a96b3971221eab58c217160e583cab35067a0ce2b9ab57c8b505de4bb4b5756a5962e557454356a1acb61264103965b0cda51bc2e0910f116a14ec1fd847b0e621d44b508413082a0f4416696a505de5abeabc8267035e5ab61d296ab81ee003ab52c37d2b265a9411d8f1b2c255a96ad290252b4628f4b51c9fd2b615a86103853b0ea2135c262965b28de19b42e0858d09b6443c45a88f9227a5a84b5188830836053407a81512ca25a9c43d96a52d530bd40e056a790ee1b14b3356a5847622d443d8e6f107e0e22b51c41b029a05442fa56a1a8de22d417792ed2af2099c1d280f5083555e61779578acb7081c26d910f0e62344c37286f1098a1d2c3b2875d2cb55a7e45a95e9047639bc3cf850b10455a669298b28acb7344c45a965b2d32166c31d966d2d3b4bc4007569b8532105401a5699916a5a64af496932d36142c3cf83990ca55a6e45a95e9104639bc1ca8dff110617d40a68034ad330fecad29697a04a59d65218a0d2c65596e29d82ef2cf24bbc3408bd3086623f2b24cb8d07ba41da929cb2115162c6c5928acd15461e9c3fa925287130e541c48278a21f081c88786e52cea22c4af496490ec2596ab24c8b1001a59247bc969182a200d2b2dd6751162443c37295e9040e596c31d94590e961d74ae28822acb759d4458910f0dca57a4b2d9690ad2b592ca5656938c6a51642b28822ad2359d4458910f0dca57a4103849911621b9432a847b0e62136c262874b0eca10740a685f52ce65a3e4419686ad1b25a455e568b863a0c941798086ac931664b24568986922fd2b43c87b1eb6549ab24c8b100161434b244d0b91e2342ab42c15111021a4c643803505421cbab41c69300695a0634095292cf159eeb3d8adaacff2a846ec8a9e885710ac5e6808706c60c72b3ecadf15722c845778b1b154615e46c386a905be4492b3dd11f15b159e60938129064559de555809914bd54ee5e6953aaceb443c3a5875d2cd959ce59795e52ce3040c55495bb1be959b61fd9148acc70bc4007565d8326003aad5caa927762a4a532c6070c022992887d10f1162081cb2e95aaacb7054420e55abacb6443c458820709ae598c2e0848b2b5651bc2c683fb2cda00c4017814d029259c4007805b05e657b43ac966eace322c482f88230eb21c547ad966eacdb22c41fd841d2bd21af4af64f1b916208e401a86c51e3556ae2c688b10ece) (ReplayFast.packedGroup 6 0x5afca9a96e30b890dde1bb966e9f07157c71d43778582131426d876f08f61cc47c186370b8a4c0c03d92c106ed3e0e43382c1098a136c3b7847b0e6256dc7c186550b8246b4a37556784d20c8a8d6d1ad290f5adc5e151adac9e21cc00781af290e559c5834f8388f61cc498183779ea65b62160c47b0e62344c24e83f30046009416086490ca25b9484c86831ed2384c00481bf1f02521c8d642c1acde0b043f9849d1a26312c433802307e613143b7847b0e62192cadb8b2f16125b5cb74800900963e0a160d66f10ce131426d876f08f61cc4160968f001201ccb7d8376ad1f127401183f31a26137c26d847b0e62021cb4796e90d06053c0a280db16120cdc8d656e987e6137c26d847b0c964b349ea80db2d6f2c2419b96a7960a2c0495a8b06ad1f581c325960d8d064d5e6ed8aae858321bc433876f098a1cbc439849d00460fcc689847b0e623e0c004818105820c8419190c106c60ddc34a95b69f07219c4398025098a1dbcaf9847b0e6206fc52c8323075243041b183772b6e1a0cab488e7117e3d9652989ff1ec90dde59796d8858321bc433872f10e657cc00780f91f0600d40c0864b0d260c841918b2f16124d5c585424984920b04b63901b0ed60dda80dc8b110ea16349b183f31eb10dde12484c509b622c416096c726c6237441e8377092a4674b37483f88062a9a1bbd6c7116212741f98023004a1924328909928b2538c7b4805110d20dda160c2491162081c23d8731058221d42bb88790b1a164c2cd849d07e600943a8876b28b21e7c7ac9427107e20440c1823f0fe62cbcb79901b2c1a11440b08e52ac1b1fcc19b908f15722ac453b953d1565406e860832300ba2d9c55c8cdd15510b0612488b1040e11ec39882c12d6e14ec26d8d130b8251bc262876b059a1d44b798bcd2dd2406c41e844f1a0a051409f96a70bea5a3a80dd6f3179a433c82f800f05e6016c5e1960d2ab6029c19b819504ce3d4c737869f16062c249928ab1264a406c54156e98a762f34689946f059a092410396e9107a113c225836325195ba629d8bcd1a2651bc2e088b120be5ba428586350c7e5bb4737886910ee56dcaad80ad2ccd5ba67d1879b1eee4a64b1856b785820924458847b0e625adc84c850507e61dac26d87512dd220fc3c996f30b8a57f6041807b179a009cafe800eadd3092445896b721321d4426d85050ed60fcc23d87310b8a5ba4b79c10315722ac453b9623151e2acc1aa96f2addf0edc1c256b78492521412484c509b622c4b5b84952c3a1714b72850b2dea5bbc73788690d3a5bee2fc96f78092003ab77c8b10b8a5b9428596f52ddd2fd62048bf4adeb1b1411f8e6ead6f22c424e83f30046009432486510f2e1e6c7b4805110d21b1412283778bf200cc34e42c1849222c423d873106ee14ec68985c128de1dac26b8751058200bcb5b87f32dee18fc3c787932dea5a1cb7d886d001e016c52c80a106f55bee17881af2afd5bde45896f1001e03cc6258652ade31b1411c879ead6f0b0447c90cf10b20994136826f1cde21dcb538323011e040c7fa96b715710b0647c948510b20994160879b0a1600d21bbc76b06ed55de45890990a0a00bc8678d29029e016cabb958aa19f03a407996e686ef09243a884c509be136c45890cf2de21fcc84c83f30f1e17141bb8c4b1162193408c804b27aa04fc2fa80db11065a1c04256f1a19e09243a884d709b65bc424a96f70b895bc6017849d004a562a867c249290a433aa9ec1d12a79433e124875109b622c410396fb092a1714b72850b2de21b143ca90cf006a079401382c105455bee45883f323b21922b7ccab91af62b32b7bc47b0e625ba4b7ac10315722ac453b962315663eb4b79c889174e411ab78ce6f047e5bbeb7596ed846a00d2b75d035004d5ba6041807b2dcf55dc01356e58c925b8c32856b79d4e3eac8128a3d147627f44c08b6f2d6e2ac453b9623208e2acab5bc33107fa2b1453c8c9715215a86458864d1656012cabbd05f001d4f86b038322a19f008c24e85c5206b01e40074ea785ba4f82124c47b0e623a9c43a887110f216342c9859b1a26127426b83f30046009426d84df0ea21dac8678a19049247643254249965e03e4017800f0492079cabb8193032a5a8481a8a8aad43365cb5093252d0955de5848b2f110e290c5068b051a8a2c0a867c0250046433c3419371965e5b34ad68886a19f193c07c93d5006200bc09f8825165e562c9b890cf06c6036a753cea72d8e5aa426d96e5093a009445683f30ca2008c7b4800904961d446cc80570ed6081c0f29577029622b4349803511ae20f4b5b56e5915a54d42d496e38296581ab54c8ad2d51175e5ea8b6f0bae1c3ab70d6e1066e0c947d656e191ce2224b679685147a27f440f949ea35b239c4449159147a27f47b24ea79d4e1a0c23d87310ea21dacb6695ad11122c2c8d696dfad862ac28d6d1ad13f62f54473840925e546b640f8349150d36ce44483370d06037418f91ad088636cab62d6cd2b5a3e344445619910e337451e857913fa2b9c578881f15d556b651e89fd2dba3d94473515988122aea7b2c4091ec93a9eb0c95ad0ea21dac6cb84df09b61cc49e496bf0b825b348ac96cb219e0d8c06e8bc31d4e0362867d6cd1b2e433a8acc7310b82125426284db2b6e17d4436808f2d8a0cdc7c691591f55))) (q (q (ReplayFast.packedGroup 6 0x2a9aba5d6692e4a2a3a766ca531f5a3b32ba4cae12c962bc2ba3ca7d28ce29eab80c5e510f517be12485ef115a235cb8088dca01b3eb4ba18889148e245c806974714ed40369dd8a9114ea0ffc8065747954e100c8065701892e1d7460788fcada34eec6bd8a908bdf09243ae85eead9f026470a4bf5956a2fd454356099606579e55796d115854f864008b029673239cb6788012e6d17beb8085ef167209225fec7a7105d2ce6398874b0eca41ac59c8c4b27c2579c0818bfca7c3164c26284db0de256dc43688670c9a58249f04b398e965b3424c874b0eca41ac39896751672221c5218a0d2e8b2d9c9795743956e4eec5505741956a4eec54f573d80a2003ab80c2490eba5c025fecbfd25e530a62c98c28ae7721ac4339098ae6f2acc1ff8ac6ae0317bc124820709325c02b9ac14f2e695c063b29700ae6b051c3255701806238ec01786f10dca1cc43a5849703ce5ccc47b97372cea5c4484c88730c96346c079813f004e003c2278265032559d62c98b2f16124a5eb3a88868bdf09243ae85eea4b32b0c6bd8aae8bdf09243a585ee9de322c47784f1b80fe17122f7d73d1162092437886e5040e1d9424b973311ee5c0478d85ef1de3142c92c45ef840e092437286f12e7a1d94b9988f7092e5c0478d84c509b63bc4341869d0bde21b42fc8d2301465d0400745ef8d3a22c443d85ef2e6a00d4b89864500b65c8c013929700e2047c1bc9266ae4708d4b35c2bf04f12fd6172834917e93bc6124876509be136c45886e5040e1934b9d953f2c0e220c43d80571c263bc48b8966b06f13c6e45888790b36534cb9f80330a16495c78d87970f3e5c5432782d32e455c064588031005e5c044118f27089e057c0a280270c9a417ca69574199765bd2b1bc1032c6e238ab9dc4972e76164c26284db11621bc4372864d2b6e17d443680512e695cfe11f965ca4af22c42859256a0db41b456556dbadb62abab9ed73d2e6e0922b9ec2490e965ccab04c5930c9a58242fa573b8b2622c401897010d2a1932b9ccf5f0c915cde3b28497179a59bab9ad65d047e003ab2ece6f25fa5972b99d5ed2e632b0c1ff8aaeae5f0e0409a80e2ae5b2ba46c58a6aae572bac6c58a6cae532b545728a9918b2299a301d72915de2b7c3018a70ae532994568860514c55c9e1c28383050a08bab92c3c1154d3bc608d8ef0ae47045c227557390f23e14a6a5291824a4a4294bc0772c6145c60b180d48583112c227836d1d0d092612482c1115a5b1cab988750b1a166c46b88dd093a0fcc1d4802309b6137c94b8031005e45c43cb88fd10460f9421e84430eb2022c06e8ea702065c86af58a8eae3f26344cc571da9fe0692b54ccdd022637d28b8c2c1115a5b1cab9858d0b26092446b88dd0aee1cc459788fd07ca45c43ac8d971d4e4a945845297aae6163424e802500460fcc2cd887505825b1c45692970f2e1e7cb8a9426a52f0b0445695730b1a0fccb63859b093a008c07c92970c9d55ce16096c7115a0924ab98031213238ec28288dd181e574647e88d6a27344e44445573ad520b04b6388ad049255cc26d84c52ba21254b0ec8d72b8223f2ae8d6c7115a0fccb848648aae75aa416096c7115a3c2cab9961d09b61314ae8869cae37239c2048ab51af22adab8cc37b14b15aa616096c72d524a5e3418249252e55aa6a8cd5116094a5e16096c7115a09243ac917191ae237447e83e52cdd0b06124847b058222c494b88750b1a12741f9851922e21e5ab8bc361064145c63f985930b1a1cc45978b09110e28f452189fd188628a4b7e88e5160e45643da890f105a1b848b888beae2b22c407c823f0aca193ab47cad72d1e2b82b89c79705361e7ab7ecb6715614a5e12492970eb25bf4b88c6832e1f238cb86d70d0ff2376c55b570d9bb62acab85ccbb1cdd5c264588d13093a0fcc01180250ca242649ea8f690012509c43485f91ebe1a74b7fc79b00660912b7ec24905824a5c3ac960311624f2424a84db08f61cc4b5086550b8251bcb7f95292df95bfeb018b0b16022a64b7f8a3d29b55c1e5938b1d2e0b45645ff57038352064a951d2a301b20db40b35701805e208c86756a19162192428585c52c3a5a840178822adff27f462196871b9e1ed4a398ab2adfb06d419183212c620ea41b3955f147a5ba662196e791822c2ab43cab71b9e2a82ae9c0f3001d559e3da939ea52f0b04124847b0ede55ccb4385c128de1dbc35e88b10e62574cab3800f05e63cf438a8e6f04d24a5ab43c2c104921dbc26d9573092a11ec39895d30d7a22c42e2968700f6020c38a96e6ad6f2e9c68655d3abce575c0818a3d27ae2ac4b1189fd0dc1574635e8f0b11025af434a80352a0639bc3978235210555ce35e8f0b1162344c24e83f3004a1e7c84c823f284d0b06124847b0e620b042c685932ae61d646cb8377abe60ddaab9c5930b1a21e42bb87312be62cbc5848887147a27f46038c432ba622fc58095d107523d8458f8adb2ae62a7a160c2492d6e0b02b2acd972ca95b660da831cadaf1ccc56556bfac1e085ab5bc759290d5a3e56e873315b15636341956ba23a5632a43d5ed235b10245574377965e2c244438a3d13fa1b6458042c1849211ec39884db05820ddc8d686550b8251bca4381032bae2ac455a8ab70d4634aaa43c76f2ace521c007556785e255ac0d79566a35b) (ReplayFast.packedGroup 6 0x81c39887650eba166c0078b030f024bc4b3a47818b262cbc43c88b509de191c7cf83a71f320894584906b110e28f45828a130d521e027cfc879116a3e0c3238ea584860e9a3fac5ef116a081c17787f51f3e14ec2e0946f25da3a94abc55a3958a100cad14f9f89b63e7ab0cc2ef079e556aab4c49b2af13e7e10385ef1f3e1fd2a4fc2ef0d8206ac0ee95f49f3f16342e2807b01060bbc45a849525da009c709839e8feb17bc45a82070fea14ec68992ed1b8603dc7cf47f589b61fd2956c5932e0219226c4c32301a20c7266ac03503b657d23fac5ef040e335498688b5272611ec39892ad093a008ca4f87670eda1d5400792f12ad20ea41e78d972be62c0436c8a0113fa29545128f45151a2c745938b23159e1fd46c4556985de0e7c0c18dcca93f4ab424e8025004613142f7820719aa4c3445a939305de11eca4f87510eb223dc00792f12c3255a41e7839f047a0b4c225844f06c60592ab4c73105b22c041bb85932d7a1a4cab4437786ee1a8c58256198d8222d4018802f01ea5cec41083a703121cbaab4c2ef116a1b0401a81e1047a0a8c1d387150c8621eaa4fd2ad0bde22d49c984d7040e335498682ef08f61cc4ab4876b001e4bc4b0c85930c9242643418693006a08f41cf83a9229a2c14a4f8d6f9ade207ab0cc8b5272611ec986849d0a32003c97880250046586499c92f1116a4e4cb8496dd10ea192434e85650066562ab6ec8b527264bc4b8488f908f62c0417797150066562c2b296dd27915c5601a95f51f0a0a4442c5709806200bc412958aacaf2c045979325161155a695685ef116a4e4c1038cd5261a0bbc23d87310ede003c97895f31b2e19f41bb85930c92426434186932ad200d411e81db05460e7c15282c3075241acb2b8c26adff190c1d356199b2e4c3417788b5032a06fc0c1839f07520f3cb0c86dd1402290c52a96dd0c921a0c47196ff1002356458e56ff96422b249b38a86adbb15dc6cb96af2d865b1ca338601147a290c51d96a913fa28345f995d5103e1b6458b87c11cc64e045c056c795d22afc6a38aeaad872b64b50cabd1a8e2b6ab0ccd9716262c3456b8a83001e2b9c5628b0f2c3256840b6946706b6290c47191f1141a1a3c01e8803233e3002b2bce75289d58665898ad715ce1804b0c55f5abea00d299cc2ef079e45ac99c52ad8bde081c66a930d1f3d4306a2c8fc7ae26208a7cfc6f105de22d424b92ed2af20e7c6e18b2b1c2708dc0074cd585de22d429783f325da1bc41cf8dc32af203dc59582372c4917be23d82492e9e335445c88ad2d8e235c46e88ef11e20ea42f7876d0eaa4ab40818ab114ee108455945ef99aa22b4ba796c7049223741f6919d0a5e17bc1f583a911ae23c4477889d08f61db47cf88912dca384ca924f9f8eaa1db443a90c11f8e3e7aafed6852b453f1e5838aaf15023f1c5614cd584921d5466a55df82065d04ba18ab114ee2a3c55387f722353356124876719a93d760198f5cabbb192432890991ebe3da434e80092dfe36da90bc8730bdd42c643396e499ab5d3c124876d2bbe42c466a849504921db4ba78365179a2f0c90b85c12cae51ba90bd0b119aa12545e6824906ca136c2c685c5242e020cb43802710e60c74133826d2bf942c6124876d2e9e577c124974f2bba19543b6964508f61cc48585645963a2c9c9108acea1632c0c58390b10e662ac2aeed2172b5341ac92c521799aa125412484db0b1a1714041802700f6131445896a1242e21fc7ad96faa42f003c7af905ea1831d543b388b12e2637143cb94270f3e166cb2280312e29335666a82492e9e1d543b687672bbd3356124974f0eaa1db43b384df09b6127401184c507e6344c3988cd510d221bc43a86490ca25c246db8f6899ab11ec012802307e6430466a88b1235b41ac8c2cb67155d33561b285ef19aa0c7c18e96e5037e060c2bb879f161657746cb95f3242e5b0a66ac3a919aa57ccb6e906b117e294c505974499ab0d946e297130f3e21ac2c9859b2532335472950c1804a008c8609185116246b28c2d185037e060c3cf91ada35a56a2ba9c6832e355d3e3b082489b9337246ec50bfa77642fc5505695953a29d47e38a90ad0f1634b7295351c76599601896069b8b22c4b898ef11b8958d6b1a85f699ab0d9466a8443260a5cd406d51858bde3734191859b2dc9292e5868a85158e292c54e50b1a30a2a245658e4f216225a28c2d665150646145624e13830e29626e6c323063a0dac04345ef90f2194484c8e1284931cc412486e50de217bc26d8dcd098a1d2c3b2875d2d2a5a1ab40d68116355a56b4a966eae8f217c62e56958ce62e3433688ad0a76195423d8bd307d623f4b4a95292e8e0c741b18087009217d434986950c6a00d4b89958cad2b2cbcba8974700ba5d4a6e6c2490e9609243ae8dcd2d0f2c6c59296818ff258de5b38ab89b9b17bc6e68248a9df2aec58e8b2722462b3a6e6c4db0a761954378847b0e62131424c876529de5a04aeb8dcd0d0658da6e6c5f5011e3a9c7d59025147a28ec6218b6f2d0e5a5453b8dcd15655a566e790bead0314ecb4054efae925a54ba894ef2e9e5d1c02e8b2f2ea7221c51e8c070b6e2b648178adcae8f54a4b1854efa9de5d1aba8caa92c962aaaba3c88906b65d1aba7cabd2c962afab4ad6952b55393e0e88e4eae9b2304b348a8f1a5e)) (q (ReplayFast.packedGroup 6 0x11b445a83932b3a59aabacd2ed073d5d5e2448026aeab27c41cf573f87a2591ab85c8e70bba35e4a27566b8d06596e5828d79160d591e119966aab3b085c234846d116a0e4c3a89760ab2f100c56654898d061c628c4c2332eae09e2778c345069229e25bcc5570aca216238cc8e711c65c0440085dd998e2b221c9c59921323bc4b898034842f085c2ee85ef116a0df43fa847b0e622de48c483a90e32192432696392ebe2eb42778e3b0726563c1ee82730ece00cca4495f30eda564cb2d8f44a9131b94ace54838dca21ea38cc5ef116a177410b918916f23fb432883912eaa563c34187192ad546265bc82170bba17bc45a8207231258e4baf82f52911462645a8fed21321a0c3b3975505ea3abc1cf823d032200d42b08565212e55aa5bcc5dd0bde22d4a418b79172e19243268957175a03d4139850b001e1b14b9f4b79a90617bc103970b16f20f7c1ee80270a5e5aa25bcd483040e17bcb8596a916f2081c2f7970b0bba22d43fa852f0c8a385c1f994a309b617145c38125231221eaa41c5ef116a081c74d94832c8d55de1cd879ea907081c2f788b51d365aa445a976896f31d8410b47198ece085e10b87190bba17bc1038b792e16520cabb95972ed955de10385ef042e2de4b859597042e177477887192906081c2f78b792e165daaa41c76b2906081c2f7821716f25c2cbac85dd09ae55dab85c8b525e219147525577aaee565eb548e1790ee22d43228e16aaef5d9429783f3293a5d943228683116a5c2c1d3823b04821e4c01383d3024a003cabb9628a907085c2f788b5040e520c74dc2f51d35520e5bc82170bde22d4103959710ee0e7c1d0896b0f2a03dca41559796f2085c2f782070d0622d4bb49596aedb5d94297954eaed722d486097698c8a2e1c1d057598eba085cbac85dd0dca3bc45bc87190bde22d410390c10c8a0e84752886d2be95d663ae9758aecf049402d570b871e5c2abb2c8b50ca25d6e1c9879eaeb31b945bc82170e3217742f78207092e553e77888b521821914aa78ea585ea3a92aa7cef1116a57d443683a704760904013954f024a5976007869d029e016a5bcc2170bba17bc45a82070c9219344ab850b04762de45c4839e96f308ec07a88b5172e2eb41398b792cb94946b178a3d13fa365c471914d27ce1b740d08a8510022a1a10bc2170d061c647f94217842e1c642f7975905ea5d6c2ee88b506fa1fd4103847b0e625d7c3b58237073e0ea41ee83d124a15afeb6486dca4a3568cac98d6f1f3d085e2f785dd040e1fd438c975b2eb2563417a88b508f61cc4baf8237073e0ea41ee83d12c06085cb5f9250aec72dbc9c2555996422ca46b78b12a4a357cc9289558aeb71d74bad57618d063fcabadc5ef0bba5d6438c87652eb55d7e45a86490c9a14bc0778026aebb100c564575b8dca1bc424b958d116a0bd4324864d1c7603bc019802703ce288abacc5dd0bde58e4baacfed2d534c3400747198bde22d410387191e1649dcb5482f504865d1601a80f5074d5c561ee88dcad531c643a585ef0d7a177445a820709b656bc34196a910da1c54acb8e6f0a5e0fcc322823b004e171409283a0ad5322d4afac00f2b9f0bdc43d55af916a591aacbccbb28b11c663a887189f3f2c845878a9f2eaa2a1a67accf50db91c662ee85ef116a081c7cf953501ee1c64007501b8ac2159439747198d820bd445a953501de12540138237073e09cc38c8a229f3f1d2c2ee85ef116a1fd423d8731093a0fcc0128759261a426432481c5001e3e7c618c2f518613e7e45a86932af60dda618c6c12bea078401a4a23846e064a2eec5ef0b1a166c61883f32d3a30c42c6849d0fea17743b6876709be136c01183f30eaa166c2c985ef116a11ec3988a231e66235c44e901b2e6a573c7cf501b8116059c06e8f9fa0d62c0c6cb95c72ac61c345048c072e51288e2c685dd18621d9c585859b0eaa003caf987f5093a00943b681c5098a0fcc26b85ef040e288c07a958d0c95288e6cb857714460ea445f8a5312aa316616e8a9898631d842ee4bb985ba30c2511c87910ea22d41d08eaf0c86288cafa47818f4e2ee476245dd8b36164c2c685770bde22d43fa820708f61cc43c0849d09ae0fcc2628023004a146426d84df2e8a5c5446b88dd07520f54bac901b0ed620f46cb81c5165e003c0b68b09110e28f451d89fd1992316407a864b0d06239cad196c32e025b1c99286d92d5233742ed85dd04c200e42508b7698b31634584859b0116059c2c9858d165e2a642c68593110e290c5068a3d180e28ec6cb887910d615dc43a88b52b2e56bc2b38643074e06247cf808f01aa568cb618e5d2d8e31640d08a5aab5f21e443a95f5038e568c72e8d452b5d5d662f788b52af65c52babc1fd05455c562c6878107e6166c2f7969d0f025d14b8a858d0fea1dac2c9857708f61cc46cb8b012cae5b24ad889fb126a2c1454c83011add5b26b648a8cae2b16343c09714ae8b17bc45a87512af65d12baac1a11cb95d163c0858d0ea25c561f9859b0bde11ecb4e9714ae770b746f357158e6216342c9837786ee2c02b6eca3d1486310c5098a292db95c26a2788e4ae03100c56347818e961e02b6ecec51bb21e9c08a882f0ef61df412d86af124159d6509877aa94f0f047624cd590f221d466a4f9f8d0633242ee94a715d51e062c686e50bde) (ReplayFast.packedGroup 6 0x137e10b8421040e137c2c6946f1d9a137c2c682490842085c29d8377040e51bc2e0929d0caa11ec32980f71406361c23691649b0f1cc4b5c95f32c9e1d64ac2958294071d4412444df86ee085c29d960086ef1d2c12442d7aea20af64448a3b16de337a126c881185109267b282bd1a0e108412482170a760ddc24e85990eda1d9c1f988ad0ca619cc5c6800d00164c3c23d873109be03e4018802f21820b5c12695df233a09e40ca95fd1b2e1b744fd8bd52c65137e2108249042e14ec1bb849d0b320af4adb87671eca341c1f988ad0ca619cc5c684df09b64c3c32a847b07ba5ae407a88d91b2e059ca9f889d1122036c16d95632be25b1c2bc91251b0d0af6124837707e6085c29d849d0b3210847b288ad0ca619cc00584db261e131432a847b0e620af4b2c80f9165e00c450190c12221280e124837707e6085c29d849d0b3210847b288ad0ca6002c33982bd01f200bc26284db2cb22e34987865514062df41348f5894071dac597849d001a11ec3988d97049a280c7098bd3233a49240ca86dd26a9384e59796712cf90af6124837707e6085c29d849d0b3210847b288ad0ca62e3426b930f098a081c1ee96b901ea384c3b7867d0ace00d415e91889c2709241bb83f3042e14ec24e859908423d94456865301ea2e341ee84d7098a081c3b588d9107a384cbaa4f6586ee3d943b39590ab6f21fcadb4f6584920ddc10b853b093a1664210865508f61cc4b258867116222d4adb96552c0657ccba488bd1eca57fab2ac249042e14ec1bb876b2c9622c46cb849d0b32108443395b7116a21cc23d87310d025b2cb2b81952cf1592e10b853b04920ddcb00c49d0b3210849e45355a6aa2b9aad8c87f0bf956b655a8ab31a8e2a9a1bbc3772ae31234ba7555994fa2ba457581d12b99443e45a88790c7a461a7b4d55915d50dde3b083768feb2b54540960116091b9697682ef1b990dde3ae88b50de21b9421082170a76081c3fa8b8d0ce60f7483b88fd1ed2131426b848d24ce19f4887848d116a287c1bb47f5916a108410b853b040e1fd401380ef02520e8443c82f505ee589432952538a1a003a3fac75d116a1b942108217040e131426b848d24ce19f43fa910f8ace18ec766c63f29051fd610382170dca1d7424692670fea1d940108249116a1bc4210853b0caa11ec3988a1f2ae259347668f6906ef00d407a8377001d3b369298ecd221d55c63b2848d116a1cc42c995b7001e21b49da823720d60e7c1d494a32b5a2302887c8c1117a59fcab883c1221d56b65298c752c5e565c47255a583a229eaab8ca9f1a5e2b22aaccb212c962b6a124c21704925564336959084931d8412455598ece092294ed57905de099cbac4249842e19b432a820708f61cc41248499091617bcb2a88b52539499e45a92672d71384e11995708493384c45a848b0491384e2458e13042e19b424c946f0b1a1084103847b0e6217bc3fa876b253a365ca4180f7001e0bd411b839f07525564b178b01147a27f4ad896bea907194c1bb918705ee589294ed46f04764a7443b86c52d56461a709c48b042e51bc29d82070bde528c5c483a1073e03dc70941c1a94608ec74d81c116714a7645a946f0f3e499e31f929c96730b34a5182788843108410b86350c6e1a0c29d8b3924ce1a4ca4187610eaa4c3c860956aab3f07445435593a9460e8a683c8f11a0d499e59c8421042e1a0c29d96e11eba520c24e930f0eaa3d7cb4995aca4a3113c44e844896731d9c210d6c11672081c10b86370c72499c5c6954d0c661084ba94bab85360a5c93f4b39842e520c59784212d82195423d87312dc24442319c3dd1755108610b9267171a5b0431986390c6e081c341847b0e6212343a8876b0842286459c442191720df41ee8dc314324944ad18b1b151610845515267ad821a0cb2d82170a76520c34081290246049c01096c10c66003431c86370d06081c23d87312dc21d443b581bf2b26499cad2559386fa370cac9959f204a238c51e96a32b415b862468632ad8b311c44356c18c66085c31b8cf916a13d667ac88d8a907122c319c217040e17bc29d863925c218dc31996c1093a2e24a4156c18c7218dca37929d86ee2e1c8c3437785ea08dc1d34217842e002c2cc846908da0ddc94e8767091a1d54ac8529d915a237446b8651213222441c8929caa9b1a4caa656478aca2082b05c2ef10f556b62368467001a5844ab5559d85de0f3c1b28f80a6e34dc47b08a9ea6e33d848248a869f030e7c147844a9ed3528cb2380269b6722c41c94377842e11a42cc847b0e6236cc998864910ce22b47b4848d091656dc1bb4f69842e11a42cc8db30c9222b4433800d266258e423d87310eba122cb604db3842e11a42cc800b2b3a36cc45686512132582a6d9d59d1ed236cc34188b12e3536ce7b488b12b3a1a0c10b875116721cc423d887310ce22c424687510ed65bcc245848909ae137c26d868308ce16641038bcd26e217e493396f30d065b147c095ad016e058c6d94d4d9a9a298a7b4c21708d2567423683932ea6081c10b959d08d211b41c9848d0b3219440058f69022e008484c929d2dca1a0c006847b0e62499c3a8876b037e5696b7095a4a4cf1a0c39892670ea21dacb7983632d892ce659c88e2aed3100c54857619526068453d549b91ba123ca4d5755aeaa4922acec21708d2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cc44448b672e1a238417283491f921fe4542504180fa0c925cbd33920822d9cb86855111c21fcc51d8b6f147a265c62182e521ae2e5c3d191ab0fa622f408092631f921fe43ff8a8515b20d24330920f17013f26544968916312e5e1728a3b16de28f44cb8c750d6e2e5c37d8e6f0f2e26640dd81b3044a14141d4838729aa003c01380df05e601dc02d8fc9063d405e355870a97c72acc55b8a77202e1fe462e888910c2290c51d8a0d16de2f8a99cd06b2ab24ce25a1c58d1685575699a854d144e282c6005559a0d62d9a99ccab3156e29dc9d98ab4a52f10ac3ae87310eca5d0c7538fab204a290c51d8a0d16de42fc5f1cab314ee1fe462e81d1268e483c47186ab06661c442ec854d17c538c632a8e309bdf166c6f752638b1a020cb26499993320e04472822524c544ae1db82df070124be0e7892e82b305645c05017869229da6d8c6ed04911b8e8128a3d148631d46218a0d25e61b8c54f8a9d17eb388453a46e397ea1b8c58b4bf5a02e2fd2371c409225510ae16b86ef08561f448d587d30dc603bc17792ed2cf20e9494b878d0d0636c2371c2d7085646ac3e987d10eba1b8c3b28b0901de1e8c39893392ab255c6a5192970d0636c43c6850d074a4c84a02555981de118c34189570c9621e43c3878d2bde32a299cc655204a4ab651e8c432ca536c632888791b614a5e4ab864b10f2288e3c683a488c7239c471944f0ff25c02215c4630eba0b5c37786ed0dc61cc43b2842b252e5aba215c2ef08561fb401185330a7e4c34956933888570f3c1778025004209ac8d4932108561054209858d03ce288cab8529785de55643f685330a7e4ab494b95838d065c2a94bc6490b262cbc94b555985de0f5c135966d073d4ab62c685c310f64ab444144638eba0b5c37686e30e62597c3b28462a76b1a0c88e51a987a209ac1cf44638cfa1e8cb3695830fda1464299853f08c656343244463a76a187c2bb88790b26118c58d8b2516422a2c5dc8aa288c741ac7d5902511c628f45218a3b2baa310c5098a0d16de22fcaac83a9022a1a341cf822508c62a84b6e8a9e88c70f1c2318b17150e2c7c4928ea118ba0b748d444638efa1dec2318920ab0700941e8827104d64c841cf959310f20bd407a9582ace3284c3bc565f8eba0b5c3b287a30e625a647d68889147a310c5859657aaae2a62aeaca3d1486310c50688bd2ba9593ea378d289d9b144498642d7840e0b5c76686b70df6553cb24964f172e499c5c6817f07be009cb2ac505261a5a72933c6b704e65a7c933817eac9f1adc3af883d146639bab24d64911ad480e1ee8b8c9d9b480c3ae82d72af62e341ee906b1a7621dc766945ea4071d9416b82070df61d7490181b1171a55ea901c6fb2a9e28cc33e81bd04e641dc99088fd001e28cc0de8273264216645af92032b6f1054aaec4130069552617a83a705465522990c2f72641553e9c981bb1719480e0de826d14660ddc07a95b6972f1664a2c4645a5da0e8216bc2d70d6e1d745cb92570c8a57a4b484645a4ae430428686450c8218d42828ea52a9e5daa5cbc2d70d6e1d745cb85990b365a74285864729aa090c7528e6f2bd2208a5cbc2070eba0b5c90186b728b22e5cb4e964f0a0a142c12181b11cde255c01388232bd24a9a5cbc2f701ee39d45cb86532d3e57a4282850b004e557401a564f840e003ca2cc50d08f251642b190c0ac974bc412181930a1639bc14f882285af1d7416b964b2b1a0bbc835887511ca0fec73a945eac971d74ac682d7040e1bec3ae906b1a76592ab26d46f0b91361e17780f71b0e2e5ab25c1b329aa06cc1778e750376592c326864901de009c280800eac970bbc73a8d870c7e0bbc43d8883001e5806256847885af1d9416b55ff8b32193432480ef0a02009aac2c65509de192216bc75d2cda0b5c43a887728be563473ac0f7172e461c1d0865328de04a429886808f0308941cf42d78eba59b410382d701ea1bec519837705ea0e9a16bd5650e62081c3ae9585037a0bd40b68a3320d60df41cf83a92bfe2c6c5458b2516522c8476287a70d52294c73a878114160abc154822d05ae55ac472896f22c557fe3989696ab0b28cc835867d04da09cc0d89584ab6f07941518034ab0b34ec1cf887905ee560e0f282a32ae300d45afcb5f001d559610386fa86ef28cc1bb81bcaa5f0d8ca97555d829a049c02d53e590f20e9a9ecd2a70d014d5640982411cdd3ae6af48eb8a61f4f940de51898a162044a2c4f69878e43827b2d18728dd3d6649689750571141e28380349d9b03dc1d04e13804a4f626c3c6530a624bb4501cdc3074a0a6412345ef8366003a26fcb1d151a2ca45678aa506b65572210c27307f10dde13983a285af2c6c6008b20840f09243aa8206849b0d9452c42178b3200d407a8652840f092410b84df0cda14ec50187590ea20ddc2f784670ce622b42cc842108d2194c9ea800b01f20934597813f08da2e3432a820708f61cc4888967316a22df45e9919d0e2a099447e8449066e0b5a501c3772ae10b5e16b8b0886ef085c26f866d171a22b412484210a761954103847b0e62443c1bb84c507e64c3cb5c84db0ea25af4ab244df8492108410b865509be21c443388b1116a17bc233874b2cbe122c23d87310ea257ccb268f69117a294c4ff8f611601137e210837709be17bc2cc848b2791) (ReplayFast.packedGroup 6 0x310c2ecc969155d137e51e8c4308061b8c0e58683116223943f990070bb21954a37823b1cde21dc14483a91182137a803c68311624bb417782890bb34d7c9b09238851322c4a37823b200e1e6a0e5cb03051217640e550078c7e0e922ecccc70bb128c61458edf2aa921668ce88dc83970b5c0e58b00851722c480341cb95022b541a4828b0d420a2437188b10e6222244718a3d14761fcc40489fd1992092447393151586072c42c8023004a14643e585050ae655142a088770caa18e458588e707f628f44fe8c4321aa23041d483a1155e0eec7eb485991ce0fec51e89fd0e62216457886930d2a00d45188aa52bae36d4a5182410f4632ca0e5c73105ae0a2444488e707f61a8451e89fd0492238c3f986e31162442401180250f9614142b995450a8221d443b86c50d86195432981bf0396003c73a915883971a844448a3b199228f4471880911ce4c5462181cb11820ea454c800f00960c8a884c73105120a2c56186a1111228ec66488e31012239c98a86e310b22c2a518c3fb1436456242cc8e707f628f44fe8c43241243540e58a9914362abc7eb866322110a2e14482d70dc61cc456a841f11f24d9c41388e305161fcc01287cb0a0a15ccac58859051e1e6a50dcbcd11620bbc5188b688517107c3508a3d13fa1dc4473828b21aa286a803c3a114630e7c07795488517107c5218a0d039e1a8451e87711902239c1458a1ba51228c4552428b9886482492f42898dc654f41448b0315021cc41a4888915aa1f24413828b0bb32864561428b8e621a8445c877114622a642ec8c6f0515176645883fb07fe2abc17793931dbe2e32145c731148628340e786a114762dbc30f85d88513286c581427f8516239413f828903dd286e54087310f8a54f41a48a1a94831b0c5204a1b961628f44fe90d50e62290c50681cf0d4228ec5b7861f15aa401c50d56738fe635c20e7c1cf10164dba944c8b107f65b4c17792ed073e3a6c1d0823b037e4a22b17c52b0db1552611d8026a6c308ec82f8b7d001d493e5238917147a310c1e293611181482662189fd0f7e4824a3941cb8d4228f44fe881f21aa290c5068c430342369c36e89231a7a249424089bd039640a49278906a00f1a8451e89fd103e290c50693811886301c470813d0e1615348038690aa7b0b5c580547991622e344ab539590163c0a9b6c5050a814cde1569336a6a314a445e4da787924d42124c73108f6369c124533984ce4e5298ad05d065647c292fd35324bd1b8e3718b048bb30d6c2ec5283916a55228b1c8e11ae1401e347860116b2248c7eac66323c2230250dcc6f0bb1072e00281cb094a1c3a40fc4830f7e1b622ecc1d10e1e0cd42ec813b0d211b8e3718b028f8b0d2444447818a9247e2371c6e30e6220043c087c511c6207c50c8d4714f1207e3418801151a207c4448337143628246a28327223d286e50b887910e64ce240fca3d148627f46218a0d263e207c7198d5918024e0488f825f0a4e04548b747c586921f1250bc9fd18864db23e2c8012a79174e2a685d308c212923c0c2d7150620046cb8731069222245218a0d2ce51b8e16b8d97104e1cc437188b90f022c3c58b8a9f150e47540d083550f4622241038a3d13fa260436e8fd50a522b6c2408a31159223cc3e2824f206e2e3455a890187aa237a3e2c3550f8a285c50d892900d6437c480830a946306841aa8889147a27f436e848123aa14a45218a0d12264a0c52389171302401c4048a31080e458a518c355125a285c3e2801928f20b8c5185163a64e1f1450b8a1b125a24a409883bf0849401e0d08355111228f44fe86dd0902290c506891325060d544448a43141a4324385870d147a238c472854d027a458c803908b249d1e063c08b029fab22b4336920111ba017498a47818dc628643c04f9f980215346a28889147a27f44c0881d1aba447c09e828922de2d64035927d21162fd616e89e28f030b5c398962f148628346a2911f1002238c6008a3d142627f46cb861f2b462fd43c08bb5880629e23c0c81d0512153420491d503422ed2371c2d70dc62c7458a8a8d2c2e2a941aa953c8dc70b5c39886e3150e2a7c1aa88891486283451e89fd161e365c8ea87c1162e3e7cb5283c91ae210444048fd48dc740943718a3d13fa1e045428a9d161a59f60d0931e8f0340945218a0d147a284c62188b51b2e20044718d3b0d0659cc6ac87ab26720ea43bd88790f0159ce6b88a82976b458c36e87ad12de271422b828309ee2ed299cca13188638ccac28bba85af0b5c45a88b126725b32b1bc4ad001d4ba601292e8a6730b5c3ae8765116a22c499c55ad86b60d7452d500d9566200455a4db180f64802215d6732c6d0b5e2158db10eba0b5cad686b70f9e1bec8068b1b164a1fe43b28ab92df259f4081500d8eca36c421595ad0f9e1adc37d875d05ae1cc4806966f2cfb0f94b1bc1bb171a05fa806d63707524034b39c2730f9e1adc0d9919d0a0a509ab36c1bb2cbf2e3446e564d9af62af2ad6c2d72b5a5b32b1bc8fd20ed56b63ae82d70eca4ce2aaccb67156d3b2e5b395ac85af10ac16b8c5307be19cc077875d0f9e41ac47191490d060fec7658c32a52f198c3308d3c972f194c08e91aa88572e5c58d875d164a1fe421596369f93185c5a14be38bfe2cbc5a18f52972f4a5c215875d1b621cc43b28be3172e)) (q (ReplayFast.packedGroup 6 0x71c9e5857504321564759879aa3935c8c16b81c10ede55b400a8213115a1cc42c981cb2392222491cc33f153147262c98a3d148627f450689f917be127c9e585750aae194cb5596589b6f185c2e14a1b8382286c8359239143635065618d471609286eab681c11a822c6c5928acd239223f450d8b8b1b6d286e3fc8a1a9b6f22b4a4e8d558ce2235a6a0c2132ada1cc430f8db723920ea4b918d5516d62e2c09293912e6e35029c8c58d272135560e088fd1b6e3554ab657378ff246126a0cac7153a2b64b9b8ab306a20b7c4449139147a01ac4c089971af6239c6378d40ae47070458353b78a0a52728e4cdb72ada22b40e093b68e171a84b91870a9d971fe43988a3d148627f45148a0d105a15a45ef4e818d06118a5efc7310d421fe41248bde8e171a843fc8bd113f627f45ea8a250e163a044164db7aada07045c68db707ba521a6dbc1c12ada23f43398ee08427084c5844a1b9af62ae2109d56d115a0b5c0e0876f0e623b2c1f283611436365c83591c92d1623743d18e6b04263d0cbac888719720c7451e9217142613bc3bc8b0484270d841098cb9063a0c94179921705e2021cb128ed484271e8c6cb8731032a084c6db97238bfe33ba8e4cd9707ca0d8445680152392237473597232eb245ac18e832505e6485c1788081001e4f2c1f9853308de1fac27282c91b3203340f4829d08915d663d18195036a33bc013853d17c55c8e735801506c2173430895231b6e45ac18e92172a524f2c1f9846f09c936de2c981b50356009c29c853d0a6613943288649095a17ac6db800ea3930d841f28b8d036a0b246cc831d05e207a414e82970896233c13c4a1baada3b2c1f282d703821dbc1b088ad0e625c8cb4588dd0f462dac3eb8a1b23922cbcbac8195063a21e4ba85759910e28f44fe975597a22c0a8e4d7232d160d842c9975123921a84581575187ca0c7419282f12ea147262c983e5115a5a2c46e87a306c206540d58cef0bfe5d44680886d2a523a2c256869523915d4645683e511ba1f545b587d71df201dc92996e49df303bc77c925ead170d841f2866d171a19cc0da968aae470d841f288ad002a5c8c46e8b6b00fa058c09580dd1d621844a9f5723a83e0f945c688cf036a0b246cc97232a7a07a2765d56d115a070447e941f1d96236c1ed9609ac122c12ba7c8dd2c2a01f45b54ecba83e41ac4568671171a467446c826b22923b2cba4c3fb25f1507e456941f283555b616b8b01038255b2b86cb0719122c0aa96d51f2a5a122ca94552daa3e4c0ca96955aae0b2b5c3038a68aa1f076ca8749ef803e27bc33356f9867e352ab7ac34b14dd5bce1218192adc31ccc58356dd823e048418f4e8b90da3a2ca9456dbae0a2c9ab66ca5f14c2448c53756cb95da1ccc57842c187aa104c16083a0ad8f23cc46f845302c63272981c61726055b063e59360ad7f06fc0c3818326bd5abe46d884511b9492611b81af24915a9617a83a4a0af054482b56a385ba1a840d0833b1c42169c5044d8585320e82327c6491b0a193ab4ec233073d5a66456866d1a4e4d8c46b8c9d1c72046ca9a9200ad2f1f841f388dead23528c209844e8b4f27f44c085a713c5573e00480869b330d840da821883831dac0e04d499b32573a141c2831a915a364568b8d0c6a18e4b3fc3dd04765ae443b83a4860b0c1466e442981be589a087c10f085159cea51828aa2c71f348b1561b8b1a170ab09c3d7036a0bbc18e55d9a73e2abaac5ce231a7955c636291892ae200d2a7ec8b1001a1b0ca7e557190265bd2aaacaaf1b9e2a62a9ec1a9047209e29ffc6c30a1a28d29fad68d15514d8628292f0851322c41444e7585ee39d49fa8034a6bf22c492f85050f3d4c56a0c8026a51303bc329525f85de4ffc0135239ae0223928b1c3d7059608ec0da8278a00f22c480351098b2622c407b82f71cea28841d390cf8d2a090401a4f998d8a0bd47cc5007a5e23a6c28294a29f930bdc73a4b9d94a609745aac40524bd128e40484a30e1507060e08b088dc74bc4b554389a1aa2d5493941c185ae07045804289a8de48e20e5c6c30a1a58020e0c6e303960e2445881c10cda1f2410388dd10b24804092802707ba59ba0e0c6e303960e24398828903821e8c3e68ee328de286c0818fc9150a2c7454e8ab322fa2e745634fc99436040ca3787a30d423f245ce8d369f932a3c8ea8a76973b22c40779570943751bc2c692630106586a0e0ca810e620b5c37181cb07120a241038a1b204a040c1c48d37147a260447188e70fe60fec54c8aaf03420d54a51828b03820b6c5ce9200943734dc47383fb14364d5a69bccc715851f166d08aae89bf0bbc976828a85131b8c0e5838905122c0a1c4c7cb0a0a15cc24a866b0a810a2637181cb0d061634458873105121f34a37964f16560e245008a431a6d0e26350824924010a2654087310f8a081c35082d70dc6072c3988a43141a137c14491632cde23943f98a43141a073c51e8a3b16de1a0c7e490cf0caa51bc1278b0b18de265c62192091182299c1af8aaf0776248c5ac81372db50a26b3994a30d0622c480381c124720b3411d905f2c250706a5188b128de0a240e082cd0711137e56182070dc6072c26f840306b631d447287f32212040caeb825d151d442634190cf0caa4422867c8b11a524cc46d89201219e5762884ca3d1616) (ReplayFast.packedGroup 6 0x5c84bb797732ef65dc4bbed76f115a341c478836520ca0f9465394c3171a5344b91c27528865c8c18e577ba0d65562bbcc9ff17a15dde78f8b04aeeb41ac6bd577382f25c84bb79417160e5dc69108ac2aedf22b44779537171a52e2b91c04d010d5c86b918ab308125c84af6576d853a07a2bb5c7f916215d6629f87f08d331aec34c572382f21d84b9153b185e24ec2b9bc26d04de0c8ab91cb0b2e425b86b708b00ae431d9c0bc4c9b99360c3ab66c181001d579eaf38b04ad43065498f566188122aa2b26c80115b558be3008adc9aab1f8c6aa55eb86762a8aa18c6492862194aaeec1b704f118ee5c6863b0fae5bc2ae8c7e503621beaae0c1bb0df555b62af8510aa8f2c645658e4f151153765758b9314d9536e2828796a76b149cb174d7780a235dc329932d8a621932931ce130c9949869988e13172d49261338b7c972f14349988b9729f91b9e43b86e706393dae3548f6aa46f142c51a52238a1634621facb8504d20fd20bbcb11156205dc56251f98286053406d51e9acc222f446093d70f6a0ec4565515d86c206ac192511d86c25412889c5052a8d436e16484488c9f008c29f864e9f93166c7e44ffb8d6e46227cfc5310ca53d961eb92489c4f3b8c8c44cb18762310c4cb933b07021e8c86d4bdf85ca278a5d1c2752af118e631c8f64865b1c3c196893494832abc5808b050f56273e99d8ac2938f0db422843938d8614341c949bb90ea03dc713932092fb0084931470b90da0c7a2ecc5991481174e051800e8a871764561432980fe4e4216bd6e5240105e616b81791601092619489e282f305e4584421396d619cc45681c19716236a0bccb030e620b5c0e0876f2ada084c12481790ba61e8c45681eb138e41ac54c8b070e1616342a18d690bfe17145ef961a8e173e7c83581eb0a8728f45218a3b0e1627f45148a0d16de006400d8bd128e620bc41689f91926066c13e85430ad6115c4e589cf137623fc496897d094a0b8c15a834508022e8a5efd0912a69271e398956d042605e43d18b6b02022a64b9194db0e171fe451e8a4313fa28a45068bd128e620b44fc81a30a42150c88945d38caa19b45c687d71b2e174a0bcc249042655b445682d703821cc430f820717be365c83591e902f22c6454e8a6b162e0d5c3d28889256a460c6bf88e3147a1c2c29085450336284c2bb92f513c647e422c82e3138d05e64568a99160e05e49009091276a34a20bcc17919623e7e6b48ecb9e86299a658d06b147a290c5098a29160a1e9497a882d09de15a42a095c082f323f47fd8f9f246e3e7c51e8a43180e260450689f919263b2c1ab817922ba5a846588481223a488c8a45237911251a41ab8a609f3f41ac7cf8adca3d307045ef82d71b2e0924109956d0e62195433685d3960641ac54c8ad51f3e174ca6e8a668ba728f45218981141a27e42e98a669f3f29bc58f835729ba290c4718a0d1f3d43c67a18a608ba70d5c0348d3124fa422c88e89bd0ba53d0e3038ad49d9729846b1cd4714d92f7e58182072ada22b416b81c117be3b2c6b18023004a14149b6856d218221a443a957b2bb9358e0e0956d17be57046b14ecb97be081c124956d115a07042c98ecb2b8214149b68dc50ca2132c270886922d217e2765c1c12ada2f7c6b1c8ad2ba12f7e12482132ada22b416b81c10ede1cc432a866d0ce22e346b18f43110e28f45ef8c0f160e1fe456a8ecb180e43c4572918d14cd3b2e11d8b7d1d952f7e3508f43110e28f4338866d115a23f45ef8b072d9a1fe4878923705b623641d495eb23d2593291bd23715a947269e585750ab21e5a6b1d56d171a19c410388ad05ae07043b785930396358c6078b071d965cda878cb67151d3b2e164953d001e39fe11d93209ac70704109956d0cda23f45ef8b070ff2092445688d91d4e0ea45b3972097bf19c4456949d11b1286e5c688cf0592112a124cb0904922c0a385ca3d14264bd46bc84ef1ac5092616b81c10ede286c1b680150e625c8c8e487a3049217fc26d8887148628a450690f10e15092616b81c10ede084c50d972317be472473f87a30d420db400a932d1d9635a4597961b092a09243f589fb059209d45ea9260a3932f7cb9182d703821dbc50d836d002a1cc410391c90bfe221c5218a29141a324c0e397590e1547260e082d70ede084cb918bdf1cfe081c00a8731265a586c8e457598f4a2c12996cbdf2e460b5c0e0876f2ada0054398866d23932cbc58288870f4a3b2a73fc0150c221cc45828a990f4a3b2ca6d4bdfae460b5c0e0876f2ada286c1b6801504261cc45ef85ff09c2185c26d8611110e290c5148a0d1926071c38587a31cfe303c338936c9cff1cc44438a43141a324c0e38a3d0d424724996470b8ff239fc385523795ca2a64af6857907f63f145188aaea3930db44568b8d0fae0b24a9e82191d662df456a800f15ca2a6499085791f8a2aba5efc2d7038255b450d88ad17be0f5460783e707d23ef43388505040e1504265856d218221a443a95dd0ca24f542fc4bdfae460b5c0e0876f2ada286c1b68015115a2f7c8e487a30faa2dac76581631ad2037406d807f02322cbc51085930aea194461983f3246d47265ef932d2ad92f7eb9182d703821dbcab68a1b06da005410987310cda19c45c686730fae0b24a9e820723922cbc4438a3d148627f45068c9317be))) (q (q (ReplayFast.packedGroup 6 0x162ca965237916248da73fc8b31cfd18ee455863a9b330b246cc4db38d8636cab5cc8b32d71072e2cc81caa4bf22d492f4633915e18cab4bc2df2ddd58a6b14933eab370bc4acd519984ee46629b1c8ab26c545b645a916ca7fb162c9fe54018d6a5002a91c5cd2a45515e29f9456a80f1aeca0354298b1a50a2a1bc8ad286d50ee455943aa8132204a0450df86aa437a218c43708613dfe3628f7e97f3107c5fc561b91e65a5aae8c6bb2ba1583e336961a9aab22b46aa47818a361e02990c8b52641342e4568d0a9d3722cc74d4ea591663a92ab9c2fb2c1d54ce43a9572a9e322b4a99540d85e253c29dec03328194e4e4579392a28f1ad48a352cf827e4b3a950c4692541408e13b9022a10f0db49de47fb8f9e421a0e9c7fb03a61c327fdc7c71ff55dee01d9726a4c322b435b87cf08561bda507c5330fd508562ad84ea8023521c0088e69042a23bc45693630f9223645c6826f155e10245074c3b91de22b483b87d911ae30ec5c6421580225dbc4778e69042a186c450886901f2332c681d7891605085600888ef115a39a45578409042a41dc3ec80f911ae21a45c688a1187709bc139885d09aa391210ad76f11de085461d8102842b23bc45688d71cce236c64e87df10d6166408d88a3093a192c71e8d030ab6154c10a84e6987719cc5c68c9d0596283e60f885481f322b46aa87d919b5004607c859310fe39a4bca833700220d941b7977b187622842fb85f311ea023c24f93ef2e86040c3fc8a7703a21cec5074c3b8c1e03e2008cc3b11f639a400880f910fe5e5461d889f2c12164c45892612f2d30ee07c887f1cd230eabcbc5930bee22c435b87c710f61bdc0298185001d5e5607c8f3500215e2e75e81b90446087c16181e8adc3393c54052eb8a661bd207cc0f9290d35962c28d649d7b06cc97540f99cd2004407c96e106ca2f9cbc588692e421fa475e57938a761bd2bc8cad915ba59845ff4b8f80d20cf45c756e1955e2c0cb70902f160d4fce30d93f2adc303e40088e692dc21adc3e386f52cde5e3e47a9279059e5dce26a885cadc32abc734801101f25b84b8fc61b1fc55b8608195e791ea3134167836f1dfa21a443597710c9219346818e871c76114c37a811b0fd12fe64a1834314b903e658580f916052666b8992990f3d0ff61b988a281f32abc734801117f20ff430d836b114e21a4435886d10ce514407c80df15862a041d88e6d2e3e393a07cc0f90c990ff60088ad52ee6299c5728ac30af20ec41fe80b31ac20b9434f86a9131a2c143e3899897f32abc08195e711f6332c5fc55e7802239a40818bf90c360dcc00a8ccb114e21a443588672bce1f1c9308ffb0dee12fc0db84eb10822144737908312bd2fe656a8a671d4e59a45618bf9153151161b58286a8331ae437a51c38256050c0b4510186e60a1a840c3b1117e294c4c68d6185ca0d0c6b04fc5931a09725fcc3ff17f1250e19c833d14c103e63298e130a625114a0c86808127186c535401196062c2cb7080f90022024c4a1859316062c2c56a8aaf15860ffc1d88fc515323a9c0818bf906e6299a7e2cac306d22a046a08e4f1162470c4c5494381260cdc0088b0316162c0456a8aaf15862b9435083ff0af2250c54c8ea712a3255412e494386d6250a049c09312a12fe61a7806913372fe412e495181f22abc5858b0316021a840088ac307622b5457285792bce22c44cd8e69199e25424cdc86b0c9a037c172899b1cd9254656a8ae50af22b0c557894394ce02ce17289e31316378204bc3392101024e7348c04802303e4bc58011066e0dbc5858b01155e2a6454095c7192e102461c8fa4802303e4bc588f5083e39a445485ff2f1e2c2c5808ad5155e2c0c54c8ae51d4e0edc35085791f8a255449a894313b6294c4e8897f2aaa198c330861b14ce5ca4034809722020c34540819503462dd416782231246024c008895102ba02cabc7ce6911ea21fc451578b91ea39a45f3836510d6219c454864d0c925e44bc7978aaf235e34385978f979a1414299857309fa214c42e829510495e360258119010d5e2e38580cd2c0e052422640f981f223d432a861f16062c2c5808ad5155e2b0c7b185430d420ec41ff8d7b0aa2294c526880b132a0b941c18955026e15e43484b9f86e6229a4ebc2db10c62e7c18f40f981f219546d68b0316162c0456a8aaf15ca150c350857905ca46ca07cc9d701f20d941b7977b2f132c0456a8a9915022c14bc2c7372d4503e673480f9059e5dc612697890d01093629f977081f339a4451887f0caa5e1473488a310ce21b443589d72e421a0429f85310a6e194c429885d052a2094018960701f2002412649d79cd2275c167836f2f0e5e26094812308a55e1e77186812ee314dc42e49d79b5a39a4bb88ea70caa5e1419b837116162b545578a9915ca299c1db89d6af0b3a9c454861b16162b545578a9915022b9453383b70676275abb8c8b11cd2384c5f3836510d221ac43f88a92792186c00b97211dc61a0471394fd0ae612fc273572187c6049c3854e6982f25c8445697710b1a39a4336889b0b8a34a42e18119040e2dacb435783915a19c45c6919d04ea2362bb8c1790ec25dc2bc0c8ad20ee35548ce577faef64884ba1577182f21db4bb8966eaef7040c5595125a24a16babb8c1792e425dbcbb88ab32ee71024af6577182f2) (ReplayFast.packedGroup 6 0x204c12095429d57143461d90c12ede221470582ef116a5afc0189099042e1954341896b07524bb429d85d9093e3aacab185db2dd2276ab5fc0350836389c01184dead3f22d49a4800ea183361c4428e0b18760bbc45a90c110d221d436186c51df223ec00780f718325344b49969f2d6a26ec6e18f5d12d6106ab5ac0f705de22d497683170a0a016c7b88652ad3f21d445a92ef0a0a3a043295693a67206fc13993209df30f6c77c8e7f001d3be65c693930faa3be2860c8851c1630ec6c390c12b22090c00482ef116a0f6c97c959b074a03bc5b58dcd2d3e5afa860c8851c1630ec17788b52d6a5f44860831d06460dacbc683a51b8608ec120841b2d2600c40079643104601dc8898026a18322d497683d70a0a5a4c007859b01ee2ec4329925721815f464428e0b05de22d4be881bf267209d4139969f073d5f464428e0b05de22d41b481b52d26003c2cd80f717624d7c98a92570d3a43044b597c98a0a4bb25d8c7f12eb22ec298ac0f70b360bbc45a895729e2194c1c5850526295a4e286859928b21fc4bac853d266242647b9869ca8b316642868dc528b25c4cb4993c8ad6b22d417783db283e5f2418e88952d6a531abe4c2ef2f9206fc13a969f1dbd5f260da8b8d27261f54a6a8ef8af8f008cbe346e58dee1be429e86e52f8f00843f6564b8d6e0bbc0d996f29b0f22147058c3b2a9e0bbc45a964b2ece1d6cbe497c72fa221d435c86bb28be03dc6c391870fba06ec70983d72c8649bcb144d8785de22d46c380f71ee2280c18b805aafa30bbc45a97cf2fa200340d98bc9004659e41ec80ef24be370c11e841b00621444af157d1af9e5f2cbe657cf804206ec5e457cda5da22d401380ef14055f1ebe48c3b2c965d9c3ad88851c1622d475e97cd004a5f2c43a86b92f8e125c2b981b925b63db46c3800eaf9b0bbc97692ef063e06ecbc68a02af971f6c73957c9aece22147058c3b2f861f6c3ad8e7310d25112be3d2ef2f8b1f6c24b8e44aecf5edc561564b910a382c61d954f05de22d435b964b0eb63fecbe087c726aa1bdc0d981bb092e137c97680271fee106c4b5800f0b3601dc73a564b9876221470582ef2c965d9c43586e32bde137abe1c36b2f491b8e35b88b50fa21414b8990c11b8a5a4c7b386e30ca55eae3b1836928a15e9617792ed25de0c7c0dd807d004d5d9e45a8dff2d6b4d24a69564b8d6e0bbc0d982432c961f4cb2fc7d124bd553e17788b52f020f6cb2a965f119e19c43398b8d2a9e3734977859b01ee4c8444e89f704665ad437e565f87b622d49c98c530fc61f94077925f13ee460411e841b02a200c471e5655916a1adc3e7954f2c931bec10386f6a02f22d435b87cf202e59244698b8d04765ae4b4f903b8c7e0e8a80bc8b50f9e05fc1c99655293930ee58197ab110a382c9338c3b0fe622d43fc903b100240cc5838b050f8e3fec37b93550f2e1e6401a826701ea5e94aa2859b05ee5e9c4b5814f2ecd30ee61d901720d5499e66c8ac2a02f1f3c35b88b50ec21fec37a848d092e499ca4e965e9237461c12344a18942405a0fac91b1a7a004c0ce81f4af831d6c3594f1185ba0ce47888950af7f0b744aa57bd98862312bddc373146d5eaebd58ac2af73488457457abaf565ede20195eca40722d446b920311b14fb654e8a9b27da2a92bdac61b173f1db45cf57b38a1a085abd8c50d0f415ebe7099758af57221470588b52f5623bc96586710ce6527464e88d8af5b0bdc4b591872786016abd5ca9916162b9456a8b01160615e4350895115855ea647388e307f61fcc7cc495185ba100c19c8950a6931b0c9a44ccf8ece333a944c8b50a164a2471357a7916a00bc07a864d0ca614c47928e130d020e940938e752f4a14440068246af4b1434121800ead975b2c57356d7adae2b12bd1c48d2a4d5e860dc8ebd2f3f088c10f829103d11ace35b86b2aefb342ca0b977caf3b4764008579b9d020042871cb7f14f130661b48c189b37362c6cd8d609e23438c6b64ec191ea0dbc1678f110d3a05447604e0bac1a382abcccc89160d48761b8861b24353aae30d80150eda3e8434e814f028a3aaa61dc8ef0eb630ec90e80f887fb23bc3b483fcaf2f14e42ba5795859206dc8434c9f8ae6327aba7c06b0b61382e0088b08919b233470552e3a20e4b8a77cc8b11df139d645a8e74a547005495142c1915e0b02a45c00929152e3e16e8b8e8bf722bc2fd48cb91963ccaa19c75d286551061f19440acff1f5cb3f55ff916a57faa78c8b51f912dfe39d8b7ea9b315eca6c4db38a1a36ca8ccd0232331506e455941a9a3b53c468e4e0ba93a382a77ccef9004d39d607b8e74a547185c951517d8e8645f2160c2c30581520e45a9482ae53558cb9456358b2658d2860c8b12181522ea4580feaaf722bcabd4b41868a2d02b2cc8ab2e9d286e8118a1aa93722bca4d4f8188263e02501c2ef140523562c996588bf70bbc2fd48cb91aa232aa2ec02528b951060109440af131cd49c0518185de4602b77c2fb22f5074e35681d2acff22acb3f46398c6e18e2215c8b108555676209959c96bf53545af41cf8e6e073a75cc8b31d712ce60128b38842f22d410b529d804a4a72b43c5c12d0d590e0a89642ab6b21fcada554591625512401c6a91005255e4598956a85f0034a1753a985be4ea2745c8791d150ca63378328aa5b)) (q (ReplayFast.packedGroup 6 0x164c59c95a3119a21fc2f984ad001e41947cd83db1e9541961b58f9ba02e2b1c5488a7915923e6cb5150178806452259ccb3900c9352e19c8d4a850f0a1c30780649ff706dc37e428780ca21fc45a8897050e1ae435d800f01ee23342c985f30bee35dc2ad8652850f01943078065112e3fec45a954f0b2621fca6382f505ee0a1c466c68320d64a7c87d428790fe164c00785f316f6119c23790110c9219c44669077113a0a1a7fdc0652a9e183c7fd50078ce62e346298ef29ff71d8c2c9887f298e0bdc17a88b51e5e2284007837301122dec34a8169015217e423386f518a6234446792dc96f7164c2f985f708de45a43294897916a019443f8593112e0bbc7ad8dff10f64d2477c800f221203dc7558a210d2a00d4918824126424bb41eb850517621e6a44bc8b516f622e444b86c30d8a003c74089bb1e4a4cfa705c2730389225e5bd8897116a019443f85931c164ebc45a887f0b2657d2705c8b9116a5164bd78e812661340e13b83f896f70194b22887f0b26084c6818213116a21dc5bd80f71c1628841d290cf13753db63078e978eda2282109c2132405382e469949d0a0a4c32681ca1b298d2ce61b986131d2d286e45a859305ea0bdc007850d14362dac4679196943736ccb468dd4912f405c47d806510fe3ffc43f860f243d1fd681d96b880cb019457246e385ee4044251c48d001d124687f88c080cb019444b8365110a382c17783cf063e22d437188f52b3a3cc424884a30fea0e9490e978c8feb3cac99c44a386ca0bbc1e7831f1e6222d490e87672f1a2f9c1d2886910d61fd499c40659606128c44b86e31432124456a8d970af22a645808b051616340c400927905ba17fc517893310ca24d44c589db142a304c4e8921d17765ca4533851b067a02646c593a7172601948af85df078e45ba251c4a316051fd650c88f5116a0b3c3b4836f1d825dc494489570c9a1f3407a93550069128e56a86e30922225c50c8827083e2214705857915322c0458586a105ba278c49a8967131628244fd87f51502571c0d087370676073c86a81ef065e128c2088f588feb286447a82cf0ed20dbc760977111464cfc998886b001e255c12181a90f9a2ce2371c491112e1b8cbbe95908dc71244ac886e30922225c4428e0b11e2341c1ea8f3720ca2e341388d0306de286c229841519960592371c491112e505cac84491912e221470588b51a16401c79883cf06ca06cc0dd86e30eb64eac47a88692b3a1fd450197cd01ee1f6c37a8491001d1fd60dd81b31ff65f043e38f6d001e4c5401a46e3912e342c4428e0b200e3a3c79881b303760d9417783cf063e1b8c45a8a0301ee2c2c5818b0717662c14540800f0f4e1cec3fa84551d3a0ba417389070d1e575478189308dc70f3c17788b50dc60a2c0138b2b082a104c09380352183142ca6a8650a00f225c86088851c16401c9ac8ad50eb615e45818a99160a2a04ae382dd145e0cec4c5938501325c7c5335359912e1d6c6858ec12e3e579a803c75b0d6e3fecbe087c726aa1bdc9ac8a332f961234a519321006a003c20a9006a6b31d6cbc750c196062b5444b8d0b21822a645838b0516161e9c354857905ba447c74e895527ba1044207868d14a619843319358a1832c0c4428e0b112e1b8ca5195ef05160bdc43c8e9b0d6e22d486046e3a6c21b8a860d799001e1a0c28690c10ca603bc8d546e3a9aa1b8aaa1c371050d4d863e89360a4bf192432980ef0d01430628688b51baa3d7c3cb4ff78372566244bc89715c93db62488ff709bd225e44b8f219a822c0a73fc2e9120d385e7908adc98775ddc5834897910a382c61d90c1112e361e17788b50d8a090cb749543102200d407a83a52d824bb244bcc3b110a382c177889710d25a7c7558f5d218222147058c3b05de5dbc44b8869116a361cb4f8e17290a3aac07b841b006a58a48c383a10aae408c168876710ad385e755868301ee21d417788b52fa625ac0a890e52ac60ea470b805d261a195473f4eab81ee21d445a89bb2f92194a6c3c89710ea21a461d90c1110a382c17788b522c65a7c07b8d871eba0904329850524bd361e4428e0b18760bbc6c390c12ede225c434969f01ee0da43b488a70bfe1b0c45a8eab290a106c01a962909be3f241d086551a26408c2b78f6d0752215c56a96932a4a0174b7356938416139a755c8851c1630ec17790c12ede225c434969f01ee0da43b488a70bfe458c43a88b500625f4c98a97d52b325e7c977805d0ae613741d487cb0a0a4db432986550d0639feb738cc71579225e61d90c12ede361c4428e0b05de22d4b748eab2d7e002c2cd80f723125a4c43d80312fa65f5403b97d7112a5ad444b8e7f1b860b44bc39642afaf0bbcb7491890062166c07b97d32faa0174ab192ef063a14141d497d726195afe75588851c1630ec86096e9116a0bbcbb78d872d3e003c435850d2d7e426470981bf2cf25514bb2c7f324cd3aae4428e0b18764304b7482ef2ede0da48b18eab0b3603dc8c480312fa64c54ab197d52b324bbc02e83a90f961414bb297d78caa2b54b73cd8113aa294cb73518981ee22d420d80352c520e848119188a62b03dc2cd82ef116a00c4be997d506364c844b59314afab03dc2cd805b1ee239d2be9c0730142016a755c8851c1630ec86096e905de5a7c007886b1d565f462bc8ad4add3) (ReplayFast.packedGroup 6 0x2b743fb8ada94633ffc10988b5002221f499f8a310eaa2d7c43c8599001e4ccc41095472a660e7c1ee92f903894cce45a872703c20624ba24fff80223ffc35f86c10d7a56bc8c4c671143e003a7ffc0110eae22d443e9189171a443c43d87f5171212bc7ff872b03be085a3fac671293a2e3433988b516d608ec3fa518980221d5c45a887d267e28c45af88790b32003c0ee8727104200bcaa38295293e0e7c99983a9171f2b0c56a8ae51532299c2018b8e975b229c268822096bf22d443d864918662d7c5c44a31916a2eb443c8a310faa141446e975b0c952eb645a887b28f22eb43eb88dc9fff2e34237863f0e4a18cc4104cd596d637525afc46f01ea1b9639592fd0e49084e00887490d6a21f410988fb29e2228c66a803100662f2c2598fff16be33fc4f9818110321b941ba4cd580221d2443e821311f6228ca7886b5116a3ffc66a837505de2ef42cc85ef09be4db424b91888bdf1d2435a85ef0dc94db626f84970fa234849b64cd5842623ec008887d29e21d2435a8c1919aa384c79294071a921bdc37a81ad0945501ea788e9b27bf003c742c4af091a176266ad4f100221d2435a88b510fa3a1497580f5006a33540ef92330c921cac803c46f001d3a16a78925f266200d4a03800e842700443a486b5116a21f4109803100662f2c81d84b3294215648038e85287e4cfc24b8b5f293a3aba803c6b5200e0774afd503b8abe156c3924e85916a19c4a4e9308842700443a486b510fa4f7c742965504253a163a486b510fa3a145c69289221e12345c494c69d0b22d497580ef18a658f437a4213916a084c3e787fb1d0a234c519903b0f3d4f7e35a88b5200e3a1497580f501de00d46298cd50dea48ccb1c4e858f9e05fc74286f4a5d7192c71e852f25d54cce3b68373266529ce9ef8a72995722d4655564d8d521deaa02c8b51b0a4c84a024cd5805e00cca6a81ad19a94d669ac9148abe3405c56755e7957e2984acec5792481501e17a94071f312d7e2518b5e99570bdc655438da5da0e3481185330c9556664368869048232a2aaec09914c14f9645a954727ca1932aa7c86b116a4b843265547a67e08f411995ff001d53465588ab3156e1ccc55d545f857e5a42a2cc6b7047646ac3cf4b83a5122e0c37a544dad962ba29d3c2dd274d4f7e5358a6f0e6629a29acd701289e100c9ac5361adae2b1a9acc73315894c760988424a5131be413a86f4a5070b7419c8490a4bf41dc07a94f11d4a003a83bc02f00625eca33ed78d0645019601897a68023019433e80110d06072ca67970e986f008c01087f08cfb019433e8683186e072ca67956a9aef10f46c2467d80ca183c61b88b5039621fc2c990fb0be617dc1b8921d014a12c42568d77006a19f40078413047a22d417a839f10fe164c452887b088206349414ebfac9a2b626d4c8b505ee03dc01a805b1b0a049498e4d498a7e1fb261bc065039630dc75f8d490d0622d443f859321d6003caa686c30a1a09046d44ebf8c1e22d443f85930be617dc25884ad21d6164c00796f72212104c73a4d498d2a1a4caae9108986f30dc45a81cb00ca21fc2c988f1282e342c4658ebf1a921054209860f2d0641da61bc065186e072a73ec36f11ea39f290fc1e90441462629f86f4a0c322d4018802f01ea003c10b82470a62564a465c8f111963cda0e5c1cb2f3926ee55796e115850a1e3b4889683970a1c3b380650c1e22d443f8593114e072c17792df06d621ec4dd9065096212b49448eab8b2622d4177887b21d6003c07b8eab0d2a513401a805b062e36124ddc36b05de183c45a887f0b261adc34c86b921f6003c349869501ee00d46c292ed062a5f120e5c28700ca183c43f8767114e26ec1ba81cb23125224307887f0ece229c90188b50b264f242fb85f3018a12c425690610ae6144492f5189a4061d9c30788b510fe164c8c486930d2a487c919800f0d72123480852338d764eba90fc8b50b260bdc07b80a3006a016c03887e91b0a3c94210930d1c7639126c2cd85074946262fb85f3014612b4a2f93af001d072e032860f10fe0a1c3b388a713760dd490188b50b26487c87581cb0d0648cc8c4800ea46722d4361850d2a9a204c91941cb8b264f242fb81cb0ba54d5642e8853052a0b42901c8ef24064b2c3398c9c937726ec032887f050e1da430788b5112e4a224ddc06510fe0a1c3b4860f180622d42c9889721d636b447789bb0d061a545bd918998d244225bdc00f015231424ddc8b516f6003c99f8f25116a164c2fb8b7b001e029c88482f71376462414c9320a62b22fc96ecb050f562c0294fc2c5044143ae17a90eaa513522487dc5930be617dc5bd84b121f5487e43f97c11bfe12345c450f5852e0a741cf50018fd21bd27cdc4eb09d214d42ba4e81aa8e2ada696c36b21e90a1e143979a907f0cc470a883e96732abc56a8ac314ce2a641d58d2c91d7376c41f88ea912f0dcc87a428780ca183c143408d824e0232143c28711f6225c45a806516725a3c8008e8110fe164c2f985f7096212b47cd90fba2d2433e32993df0c993e6ead1887f29a23e6a800c28711f6019443f8e9696730a1c47d900100c90a1e44b88b500ca21fc2c982871a92183c44b88b500ca21fc59c88cd20ef164c2fb8b7b22d202a43298c3300624f7a832c4e908da4efa59cc8972be2225c14388b500ca)))) (q (q (q (ReplayFast.packedGroup 6 0x6246104fff90fa3082791cf251c7a3abe0118f22971f339417a8065240600443a7821307f622d443e8d87101e090c7bf8b8f0e4e1e640778bb7038e1e8c1d2841507522c2c45f8a53131a39d656192b11531339600880650e9e22d443e94d519ca205481d87250ca612e4b554ce580ca480c109801110fa1d3c5db841501ea0fec45a8ce50ca60bdc007846f1855019645a801100ca00cc73a88750d7e1b0435e800f01ee4cfc32985311d5e384c7cfc681048e04a49904eaf80ca22d473a887500221b0435f800f01ee194c99f85310d7a00cc0188213293a4c8476d8f33083539d6032821307f600443aa8011006600c443e8c1f19fd2e3e2858819178d28c611b83a4943f12e423c4065916a004403288750d7a28c47ff80f708773e7c50f406580221d54109806505ea10ec1fd801110fa2edc20a8ce51876004443e8bb701ea105417a88b504860e945c795e320461e7a5c7c3a911f6004443e88a10b261414976861b171d339645a801115425e9a032c213002221f4032841519aa2eda032c06519ab1d5400840658876084c008887d176e3354a4f94d501ea22d40088aa100ca194c2378b8899ab03d483b800f0b3633525dbc6e5190e2edc3934cd5802222d4550864d0ca63c94298850d0d02003c09382f70c7b361473a443b8022443c21d463b8542208221dc011042610ec17a88b52b1e18ec1fd8c3a8c770bd445a94350c76090c46e83a501de2daa21dc87d0bde581443e85ef087622d4a6383971866194c339863d001e11bc9b682a1053a425a31eccd5001d17be2cd82f7298d10ee45a887d001e1664a638eaf072e19cc3298cd508de527a109c8b50022084c3a7920329e210ec2c9916719c65a0c31e85ee8877084c90194f100221d3c43e916719ca10ea803c81519fd10ee90194f100221d3c45a887d200e23d431e82f51a3e00d407a83a111460dc421d94248c7b480ca7880110e9e21f431e800f0b323abc7099061095e1b92803d20329e200443a788b510fa17bc17a8d1f266600d440780f5230e0e841d38183200e008c0948e3ca00f0fe4729836b1f9302ac0b581529ca7333c72945efa40653c4008874f116a21f431e800f0b323abc2f7846f042e194c40b80ef0e4e1a04148853f0a6e215a757c8b50c92193407a90070dc918f6a7888b52bf63b8c00780ef29aa306a2f7d2031c2600443a788b510fa1cac392800f102e4bf42cc824701ea2a8479283a2842722d4008821313e253c4518887d0bde18f47e493091d5e1d545e54eaf801a344c75781dd294614dc9b8c4b3287d4c26518801129aa003c9e4918989722d727e4c0331c2621f43a48bcb1f92352437b86f5030214ec12393d89f9320647cc8fdd0972003a518d167002118f62f7801114623f243aa82f5002222d443e933310420a6c1d3863d2b1d3f265188011042627c4a78800f0eaa21f4257949e95430bbc5de4a318bde004410989f114625ebcafd4a3193e222d4afd87d1235659cc07792a710f21e3432949f1919618ce4788c4e8bdf084c45a801110fa4cfc2108fff0bde28c4283800f0c661f9c4f886490aee1d542598bcb1f9227ccb668eaf08f63cc41d495f3160a462458093150d46294c4aa89ff05ba4dc4550874114e9462658a8b27151a5cec5524fc997963abca5185410ab2155439249f1806622d443e855f207613f42ad875729464c2484b4633916a141c99f801110fa1d245e596cd1d5e1be424b94a28bdf084c210933f116a004443e863310f216644f8800f0bde1f9c3aa949f26661c8441082952a660a6c9f2839f0c8e0f3ca5183d127a207141b782208bdf0044319859910fa4cfc4f8800f0426108443c88b50e9217bc999954310420a6c1cf83a9160e2c1456a8b0b1d8a294c4c18a99274e299a4f8c6330426108499f801124be4624b02463384264cfc45a80110c92193407a8633006a27c45c48f0bab1e003a4f8d547084222d443e95ff08de0f44a4f9479073e1d244f887e72e7d18ce109933f2662255c1e88e9b001d10864788f36842722d400882130842164cb1c863329e25ebc9e4916729063c2c7e4568385ea563aa41c0110842164c31994f122ce084c45a93c92c725ebcafd8fc99f920bd45de4fc99c26003ca8584790a621a049538bab048d18ce00884212c72164c31984bd0c1e5af2319c6710c661af450f91668c672e343388593116a21f43fa8e89143e0bd45c48fc92a16520c319949eac7322d42c9933f0c9a459c7e4c87d10f60bd4a8595b4884322d4008842110ee1afc360800f01ee3f2499f918717191086210801110fa00cc018875519fe20643f996391586100cb1ecf1f160d58e6bae88e48f4b1e945834507806600c42cc85070c9134e616e8a9a94634cfc40c93311f32003a210c011146253c48b38a3129e2084c45a801110fa1084bd787552bf6527c2578b89001e21ec999863d1a722082afdd25f285f49dc01a4421946253c447d88b5002221f4a1787551146527c2578b89001e21ec99988212a664f94aa380ef073e0c54210549f8e561c9414f8820a8f321f43ab81df0e5550bea78801124be4cc400791899f32206c01a4a31802228c4887c6bf0d821af48c48fff80221b0435f95ae94633ffc45a801110fa28c45c6910f10f62e243aa9407895e50ba319cb8d221e1fd423c863f0c664db6410961096bf) (ReplayFast.packedGroup 6 0x113c065844aad6b4a3422756a3a9022222b4fc98b27095a4e9618034a7cb4f9432951578c2e455ab46c75102f13eb67d6888aad0b1fa46f656398e862a22610cc211535516e811945aac5312fc2715605aae62ccc55154bf8eca52faafdcb1d153a477c55955f5867e0d2c52e55e781921392af1c74b0d6a4a229f2c55b08de433a670c36d19c136de2c68db727c94b5e0d992d6981b3034444554790b24674a2d553396461a8c58a54fb895e11e2610d6851841520e72b88dca8f310f42219304a86b084c144505183764142a12c6b725114f962c6864d212248025a0cb1916822aca9ecc66d0fae5c529e8c2cb036a088a0d8c6bb03621bda9d7cc53004e237413986f6a6f335a45d39472a6db0b2c111827510ad4cce1b3945096832b1c5a08b1ca24339ac8905309962a2a948ea8a8ca58703cc8675283a996222a376c2c9089207e413c42078dda081a92dc53311b9494e03d91b6a3131afc8c48034a4831ad424992332be9383e0b08e0ea4330f0489c520383be1ca28dbc2ef2af20f5c13383a4a32711bc7a7510f8d7e21ea830d061260944268c98f9aa1ff0f0494148c58782231416e833921fd420630c97baa0c3059c08f81230b89401e35b94129fff1d046954f9f8b1a5b942e24f2595ca2abc8408a66949f0ec4527898a9d9b18546174ec18c320dd274bc619239536a61b496129497292c5594d778c2a3a5a672c76117d532ae1798bbc9857206c9614b6190fa2d822f7d03b08de1b922f3caab155256ec9208a5e8bc7579c55e45d990361e8218bc36b1c110bde29b8574853722d4008806505ee1afc36086bd053603d40a88f088537004414d874f05ee1b0443a806510fa0c5c47a8e7d17ce228c45091670bb21a4c2f38da88bb31a747ae81e328ed0c5e14d920300221d3c17b86bd0d821afc43b887500ca22d443e916701ee1fd401988171eba36142f783170e52321c2ec43178bda178c02d8317114d17be7578f251d9910b635a887510fa12d430790650bf2229c0628016853700443aa85ef00220bdc35e86c10d7e21dc03288b510fa10b4349829b001e178ca7d80f7114235dc453442d8bde004417b86bd0d821afc43b8065116a21f434e8f5d001e15842b280f72c521ca448d81e306de313c92d842d1c2630aa2f7c0110eaa00440328cab0ac217ba655c01105ee1af436086bf10ee019445a829b0066003c07b87f58836246a14dc29b190e18ec394429b853600d4394800f0bb30a5c655429bac8e0a6c655800e85ef0194341801110fa0bdc3a786430fea05442ec887919ca53522ecc0650fea004417b874f0bb21a54760815101ea00bc43e8f9f101e3a9490c4f9f802222d42ec82f70fea00bc032869501ea05443a78ec11f3e21f49d78f09805e3c227cfc74f10fa00340f18c6d895e1caa5d8cd1f006917be25a869c85ef01943fa80f502a217bc75294d500ca1fd40a880f50bde3a94008887d176237fc17b93de976301943fa88b50bb2054407a85ef1d4a00444f8868318da003c17b9673230e14145d88daa98db22d42f7850d00ca1fd400885d902a227c480345ef80ca1fd40a8801118da00bc018882110fa0bd42f74c6d98da00423fac0110eaa019445a801110fa190c01a8bb71a9a1fd443c96fe8feb004445a9683002221f40328643176e00d46a68cab221117660328683002221f42ec874f0c861fd417a8d1f006a0544672ccbb26651fd6008887d00ca17643a78643240622d4a6a8aa10fea203c81e82132a8a03bc6728fff1ca712bc0074cfb88062b3a672cbb71ca600d23fac011116a1764a6a8aa1240601943fa802f01ea3ffc0078ce508de42647098f25048e474a672c01100ca176443e874f19f51fd643e874f0c862edc3fa800f006a353465547f590fa1d3c321800b2211190e2b085650e49176603288b5002221f467285d905ea563c321910f005e054475288210bdf1d5499945d9802221f42ec85ef2c0a004443e85d90bde3394032906101ea054400787f518db1d547cf47f5916a1fd463650618022019443e85ef19aa21f488445d999ca019445a801110fa176443c864320c2443c0178151074e3a940c48821236d443e43e8035047a0e9c3aa8bb6a0c353542ecc8b500225a0c008875519ca22d4008887d20c221ec17b800f095e12342ec949ea2131a74a8586e4a0c33394032801110fa3e7c830869d0dca2edc884950aa0c33e7c00888b51542019407a8fff001e1434803d0992f5e33e43cb4fff829e0544bd64f9f99ca0194008887d293e3e7c0178f5d1a9a2edc655950a9f3f004445a8ce500ca00d407a8151095e3c265c4891b92360e9a729c8b5103609043d08cab24a538f614a82910e4d353614b829b0e4d3396008887d00ca15942b093789857091c9904c2195ce3c245344b8f835e2caa21dcd4d15a1084e11d87cd0f31019645a801100ca480c10988750d821af48b380f7267e0e343298e13006613f47cf438d916a03dc21d933e84270044032874f10fa339468f82130062401a109cb8f002221f4032874f19ca347c17a821307f62edc20a80f5184230ac7298e3d25da0f5c1c6857305a23ffc791c72110ad38f617a8009116a0e940c18dcd004659e471e4e5380120da40d58e5298571d3c43e8c2a98433394109806524060bd4008887d0e9e2edc20a80f5171e0fec45a8f23074a)) (q (ReplayFast.packedGroup 6 0x17a600681ab1d7a33a401a80af09624efa188d6f709122f3401382c91ea1030e02a836d002a1d649f5960d018600d42598ceb09d613a404080732dee15642469065191602ba061c75906da00549f58055014205340b0800f1e0212bc03e84eb09d214d405ecbcd21b6009a02ac36d002a17fc30d80bd0c2e0c443ac93eb27e6030c018952107520f945e680552545030e00a836d06221d64b0680bd0bd2030c30886170c3600d425997f1179a5fd419281f70e5621dc88e57f5979a1d64b06803509664fcc057800b05e6340424e845309ce15c447b57f186221d6400a805527f158360ef82c304414a8e050800f22ce12bca9884e70b3215cc9515521817a0c443ac85e906da00549f580c3064a363401a80a1029a003c8b38449095e50c60fb872aa7f312cc7c8c56d09cd015605e831127e61d642f4836d002a4fac06186170c36122429e853b001e0bccbf9805500a2340418f83f30eb217fc1d483cf27f208840ef841d08a223dc5e08f90a7f30b3c16192a3006a192c328886f0c854fcea9d849718114a8e95193f3162a2c9c9738b28a7e74f4c5808b07121e2c22951ca3d18862c2c9e988c0862300541b680bd22224fcc188832507ca5642888c7652f150c461b680bd0c224fcc9fc81b9254656445e68d0105e602bc0a68e0f041a0c4488853f990ee549468081b92b214fce06180bd06da0054167876b12be421c0c081b91ea22f341f192a30ae6365400786c72fe63b8ca428856a54706ac0dc80bd2546003c9fc848927e656429fcc1ab2546003c30880bd06da00541f28d0110f202bc0a68e0f041a0c44a9853f3802a1dac2b9831109cd4a8e0dc80bd06da00541798d012b221dac2b98311035606e427384890a7a003c1798d012b220b3c42b8221053e07a2888c6112a7e06ac0da81b90c3602f406186170bfe0db400a8bcd004e36347a8812b059e1954598837f2546139c23d849d001602bc018814d1046113447b911113ee233ca7152a38c2215d401880af1eef0bcc88e4f51a43e3636019802f05860884643844899d70db400a8f0109d613a40b185350e3f2f34a90802686230db400a8311014612c425680a5001e33ac01a431186da00541888221210e06042f8c1e9006600bcbfa4311893e023c16782c306221104223915d27e617c443c887305e60bbc7a8800f08de12aca1888231f523ddcb8d4311811e17a41b680151b0617c417982f12f3e02bc188814d02c211322f8c2cf06da34049998b312c0651346c6968f2ab610fc9c545e986da005438585e90442110421f8ccb1e021844441836d0e1600542f48221087e3c0430880d327160b0c167886d064206ac1e7911d10d25144433886b0be200d405097f1001d17c6259837f0e521fcc2b2943124d117a61b6886d064206ac38583cf223a3404434886b002a07dc2f893f31e0217a40ef871f0e4654c400797f3083a00d4228856d11ee139c29e8f908be30db4436832103ee06ac385911d002a05842218ccb0be203643088883002a0db4436911d064206ac0fb81610e16110c2f880d90c220f8c951886928a2332c1e781df0e3e1c8c01a8ec327f215b4b0685668be3005406185f103be1c8c01a856d09d517c60f48033053e3b0c7cd85f12feb12fc00580ae8bd30db400a93f301a63c042f48882afe702840b08eb0afe312bca984e3386ae0b8c02f830a860327f498f819b103a310c3518e331ab24ed418083c913c624942c390c69be31ad46f857ef8ec21854a2457ed85a20a3c149839e852b5dcc37a829509aa214abb9d7730de95fae1f288f111b1356e43e8d5aafd30bbc18f92ef01065042693cd27106e2372917c3c1080634bc12e922f14ad5f9e1a784031f8a3782b43c6b723561bec0dd81b3284e14c401354fd915a5a1a924d24929f95f9635a8ef4afc702e42fa412f838e1ca2096c12f025a0cc2bf0cabf0c022af2bd3cac514c20b94bd357df92860cbabeec34314e139263e68e4910a95f6e0dd86f6a2ff1d348bf57d994be4e9c54757d7836e2f22beaca7906be2982154c2a91259396699a8e59105947ee3dd91faafa706ccb24495383661bda0e6c2b3039a254c2134cd793c6335c19757c98d6a54aa4e3c161138d5f163ab8d82af6759e46e657a7957e2b24bd38b92af5b2b945828ac314ce2c041728d612f4f1a8c8c85759867a12427f0cfe100d9433e07a90cea5c71ad43a38724a52f384cbac94fc937726ec5815107a20e4a5c971579d8312078abcdd0872f3306040f4573f95aa2c1c5978b03160a5cfc51e8b3eae8b0cfcba2578f81c60e12bc3c6c114b15df60dc86fcaee306cca6a575b84ce091ab9fcb030d525cfaba2c2dd23e11ea63d482af105d5cfe5728aaf0af22f7a703ce0729a95cee02e9244ac731b040ee8bcaa26b3d34592963916213d367a6913515155c7e005971ea0f30ec483c54038d6a500a9fcc3f327960dfc9fc84e2ae3f12b4a1c5715802a5e82a8ccb030e722c1a1d6cbc9036e009a1bfd3cb2a3109461d6842304a20dfab7fc6a31c6d5ba63a486b50dc95b9e35e8757185555963e795650ff55b86225845129462f3413b812107ed5b5e1e18b80930f0eac4c34f259e4a2c2ab65cff1155d36f61d48dbca4071d6490156c1960a2c0454c89371501448646d912111ad360656a8d8115c9175e8ba85d713f55afe00596928197) (ReplayFast.packedGroup 6 0x1541b68eb1064a10fc84344cb8142186c2ff836d002a132c24f91112b220b3c4af81c716122f847a8cb0119d31cd45814be1910e290c5068b01192a2c0a265cceb19d2132c01980a10c2e186c2ff836d002a44445f04ceb80aa0db403e81631d6133a61b68015222200bc05086170c3617fc5f0cbe119d214d61b680152f360882265c0a10c22185c30d85ff06da00542658073006a444438f82c30a6a2f863b581790be114d601a869d0442321c97e82970a6a15cc42b853d09cd14d62f8837f29e2580cb9f88b10c9e1e6a265c0a10c3614d42658179006a015400a836d01a60b0c6c6831b210d132e05086170c3617fc26587650ed617c2265c01506da132c05086170c3617fc26b978b0be1135e1b6801527a2135c0134535802a0db426580a10c2e186c2ff80cd22221c7c29a85f10ed6135a29ac6110d3a185c30d801502f2135c1bf800f29aa122494a92cc89af00542b984e70187122400740a180aa0db400a80d91eee3384040807302c202840618be1099633ac7a8921f09ae00440bc8534a43f2f8402a8ce102c200541b687592c1a00d226bc4d70a6b4bfc2748f9b0a6a4f440134f5180aa00541b680d900e6030c670816117c2132c67580a101023ddc00784af08e211bc7a8921f09af1db426b521f80aa338400a836d01b201cc7bb80a101862f840b084cb19d6003c25792ff2f3e5e2c0da80270ae656427a8c01102f24b349e692fe99d758dc2fa4be181860154a768f510186028400a836d00aa0364039808100ba33847bb8ceb002205e45978be1243e0b24013856d09fa13b423d853b092e4b34b018b312d1e15dc66e521f9ea2015400a836d01b20204008817900e63ddc11090870302003c0dc81b529aa12ac8329531004d3d467bb80150eb212cc275856d004e33ce0da82c9210d33ae019805519c205841b6801519d61db46659479088e566c90f4ceb8142015400a836d01b201cc04084d717c25e2c6754be186da005416785710442421c27581810956003a26bc7650ed633aa061c0a1002a030c7d0876508db1dac3ac9590818701546708161002a0db406c80730d3a132cb1b801506da01546708161099603640398f77018611b2265c1ab2a1e00d2236c01506da015406c80cb80e6003a061c69d001a165439695530bf221fc34d81792f3e54c45f040a180aa33840b0801506da036403980811eee0f942f4800f0186032c0508027036a0b2484387590eda4a8c0bc869a819712b4255869c818700541b6805501b201cc0408f770bd2003c1f28ce102c2030c25784ab006a0b0c18880cb12be0a746794311802250dc0bc81b52f3d032e02a801506da036403980811eee17a40078ce102c212ac01a84ad07ca032c21b84131f523b84b8d40cb80aa338400a836d01b201cc96780811eee17a40078161095600d4161847308e212b425783e513ee032c4788fa911060c44189887b11565c6a188c01506da015406c807301023ddc2f4800f095a33840b084ab006a0b0c1f28fa9259e27dc239846f2aea0864439829f052e1e84b8d40c3802a0db402a80d900e602047bb85e9001e0f942fa80a1004e06d46cc957522d621dc16490870eb239a43b581e9053e0a5ca1d90da8143122427484e50ed615b49e597970a6e3d4202ac36d002a015406183110eda05e4050952d014602947bb84cb07ca17a400784ad0b2a4c1474594391a020c7443480b7036a08340138449091211b426b84e4a60b015406183110eda05e4050952d1eee132c05185e9001e12b405280150d364a8e019855703d213946cc97569e3314fc33d446d8142029405180c306221db40bc80551eee03ec1b6801525463c64161829d043236640d58027001e122428184ad08da11e278cc035083a12c41e782ef11660e9411d8243004e003c2448f18a5470294051836d0b2a003c0d5950f22d610727bbc36d00fa2b8e0b18f0089af135c23c852d0aa6144a236c0a10b2a12b405280c306221db40bc8055002a21a4236971f09ca155c34d44cb86221d94061876b2b21028602a836d01424e2c040946d02c2171c98180af0a763dda050c0c306221db40bc876b0eca01541b6801501424c1405780b705e62cbc68085f081430c443b2953f0ed6030c02a836d002a00c401780a1029a05840a78f0100fa02f40128ae3098a132c99484bf08de4a8c29f800d2782085c4fb8678a78339a433c83e5089a23247d494272e354a8e0a680bd2a7e5cd42a0959113ee2dac86dcfa92e352b8e0a680bd0eda1dac3b28ae32dee122427285370a7214b4b9a8ceb07ca3d4646e886f10e211e2675cb2f0be12b8e3b2876b0bd25642487c57b0af22b8a2f8cb09160e2c2c58093d3121d17a60d582f107ca55d2188c0c300aa0db400a85e9006202940b0978b27160c4400693c0862301541b685e902c23c0403e80a501860054bc5803125fe0534bcf81b50636009c65b85370a720c444339594862317a402a836d02c23c04b7b8015018601f418884e908de00c405292ff2f3e06d401385372e6a053418d8539196e0c4cbc58c2f2b2255ec7d496592e3517a6061805506da00542f48ceb222217c401a84b1015e00241798d0103d20884674c2cf2b2117c602a8ceb01860db400a82c3210e08840d585f1014658da2f4c0c300aa0db400a808100e601f405b85e92dee0c4427484ad015d))) (q (q (ReplayFast.packedGroup 6 0x1f1c3cd4fb980ee21c4179887d063e046c02d944501592f963a786b510fa003c6718be51f7212d43724ffb87b20e727dcc6b505e65eac01781e297cb1d3c35a887d17c93e4617980e52c593cb643e92e30e9e2f9cbb24ba399e621f45d184af1e9d33ce43e88a706ca5d925d1c87d114e0d945618403183e21f4450923d1616229c1b28ac318062a0496f836b066e375c7c888750d82003c03d85c7174633ca6ebca6715ca0264561840310fa558c56a8f2d1352294c99b8cc718de398c7d4829b155e150c1d8866102b12e8e26084951f221af43608dd7001e1e8c3f7807b17463c927c8ccc721fa3ea47bb8cab2cc62ef27bbcb01161622c445a8b050f563c926ebcb01161621dc35e86c10e362c1400788570f5601ecb9b8f25037e55e2679cb01161640f49df84eb09d22c1424a88410f561c943948f2510de21dc36081e325da43d2675c769180531de9d497251bad2fa68c393c30741286e45a8d28912f3d8c3418c79011e2fa4ba686551c86017450d8c39112d2fa64648a52912f3a9c54c830907820edc55340538c1621fc3b688a7112e2fa402940a7935226347b19027107d014e0298499014d23264c68a1a814f1db467592d51cb6233c7fd40538c1621fc3b68c03112e33ac63b858b00a64b542e3960f2a2219d472d88c9212200240058049009a5bec63c887b281e1a0c363967f2e1d014e3b6889710fe182c6018ceb11e231dc245849500a62f6c63c84b1014e1a6c20c814b19e656a4791c8af1e4533ce43f8bdb096231e4053869b0296106424a848b115633cc791d49d17120e82679d71118f1029e341849511e2182c2c585a919e61a548488fed014e5c3a706cab7156227e45594a1b9d4e20fa053c8ad1436527414580859b0a106a029c60b10fe1db4601889700a616a433690a9029e31fa029c76d112e21fc3058c03091633ac4788c770b163834a6684c700a6008433b8e43273a4abcb7b8c7f005e0b54a758085115622bcad440858cee237443d86c51cd5014e24a8e0d299a503c43f93fd22d2122c4788027010a4e740538053006a3c8c46988c91b0a105a042d1690c16162c00780850b8a234c46488cf2de228c48d64f2390fe4ff42c58009273a029c02980351192233c8c3887b0d8e3e8c729c7f323093836478860b0b161a0c0a78c7f01521a6c2e2803311a6232420d8e0d2e1d385e54c8ac30806352a6ccc65525a928c617a8a309b135b640134cf38b5219b445690d899d721fc6bb4c778ed223bc80c4be9a5822fc47028049014e16a434d8fa10aca0814a794be18f6e4d924e3c7d91bd9266e0ca830e8e8306843a087b522f11bb647a8c768be34f4c58545e9a39a1abc3e144e1940e0b843e184d78d62278a265c3c1133510fe81194c8886b598470b437f88de0a9e81d851082b3108c21282a702b10c467d488ec818712bc24684e6817b009c6298e72814300541b6960d00aa0b3ca9c908703ba00d40b080a1017a008413a826704e606dc376845323f2053447986170c22034c045804f2856030c39084c926d9030e005868102a20fec273884101863dd481e886f2d263f0a061c3fb10ce590c7e140bd802a0154167836d2a72421c0ee80a102c2009c0e180bd2d9a12bc24684e70186271c229814d024a034a061c8491be102f61b680712fe5028601180250ae6070c24b87e91e46139a02ac36d002a015467580bd0eb258349f58311004e02841679539210e030c01a816101a601cc26b84af2d99030e2b993f9102a14f442b40a18142185c6758311004e015405e801506da1d64b0680c305e601ccbf9803527e63ac42b684b327f20dfc29e8435044210fc1e7908309961e6cba98566899710fc1e78015017a1d641b6960d018601ccbf9803517c206549f980a10c3617fc3f9881916122c14580913b2ab110fe1b680c300e60bcc18f4435887e0c7a061cceb0622009c05e836d002a1d649f580c31ca602f41b680150eb24fac00780a1002a02f43ac861718120dfc35f94fb0b3202842ff861b0c2e17c46758311004e02f41b680150eb24facb0680a11f2244447bb8073001e12bc24484e6862302f43ac8cf2817b33ac05086110c2e186c02a836d002a132c7c8831109b6138426784350e3e009c03980cd1b3217a4bb680bc886b0f941b684351a02457494982f3001e487c298925a886b05e41f2836d00e603342f4800f086a0b0c22482a10532104c7d4971b0d8650ea21ac0730bd2003c066817907ca0db40f48be90d2e362465c831d043203fc43b887910e6054c21a8fb89b1305e47d48031104600941068449082a5c6c5b5850329c52fa603985e9001e03341f2836d006a13ec90f8d89041a2fa4224521f90ee21e423c4be987f600d434b8fa917d2159a188c4cb1f2233ac05086110c2e186c1b6801506220b2416180271eee01cc2f4800f222212246ca84e708e2487c441887b115a22ac45790daa43f0c4cbcf4f7787ca01541b680151a023ac48ae82f302c23dda188c4cb1f2233ac05086110c2e0db400a8221210e06ac90f8d010a6a21dc17982ef001e0a7c14b8f5d28760c4486d521fa10e06ac1b680150442132c1f280a1019a36340f4511187ca135426493cb0a6e14e446e886f10e24a4c23c80ca9f230f9467580a10c2e0db4167876b14323274b6392bf0a6e19ea7bbc00f091200d42558f9097c3) (ReplayFast.packedGroup 6 0x9401087d704d636a4bf492f9074a52ac00b889d113e225407a91690b1a583c20d94c70066459c88488cd18f108de39688ef11e201cc17783db115e233ca2e928b25a6396c33b8da90cea099c11b8017063a0c8c87a800f113e22542dc950d298e00c42399284a5a75ecc0c18267001e4b4c0938dab063e1ae444e8895265e1bd2969c00f010e009c18f92870a762274a0c472d87b622bc46d92d30e5a5176336829aa5a70f6c45788d911b614fca7182ef001236ac77080272302012ca2e4dab8042049c943472d87b622bc46c88db0a7e538c177928b04d6396c01397b3024e060c943407385de0f6c457836b25a60c7418f829b00fa01cca558267004e1cb446c853f11b51cb617783db06d60c7c039831d25a60a6c03e94ab0306003c1338027115e23c43968fa92a1a00bc1238b6b0a061b0c6d5550d85de03ec6c2841b1b851cb6177836b063e01cc03e92d3053621fc309800f05de165443d872d0d86029407d8a02a9570bbc1ed88af295554064788ac297870bbc1ed88af063a0c7c5e19339010652aea5592f8a9e30bbc1ed88af06d2566cb6c831f2fd201ec04187d5230203ec0178149048e4be2a76cfa11f35538e17783db115e236446d8bed18a61f9408e96790366280aa6dc8ab2fd553261f588d8a8f31d0cb3e54398cc21ec445e54379b4e50b68fd89229e2b22ac78a49a186160c1c0888263134150ae1a481d11fe1153664088090a9a1c4288bc73d1c413fe63e786b71ff124be51d8b6f03a20d245218a0d0e7a1c344308333065e04e435587112192244c04c809b233e23fc88b892ea7f31d3435a872a9afb1a846be53f38c5e147c45e45db8b021a1431885db08be13e29e6c35104b94f0e45587d529b54f06132821c9d071d640bc4d2b9c5a3a0c695539d85ba5f9a9c5c6150dd94db6201833905ba132a9b2d7ef147132263428c88a60b1d2c39452fd804208eca1d4f1591e63c522c1c5830d5e278a830d06111494b561b48c02a59f23ec83751cb86e6472c830c8a70ed223ea428c5c70a76390a1d1c619002a2e7c665837310d64184018802f25fe21444af979904450e761d1887307394b361728abaa58302940518bb1001d4afe44085ed029e1b92957c6430dca053caa952a3a9ea112294ac369186943a625a8da521d21564a4f525b90fa1ad47ee923da85a1caa908c87710de4bb4abc8b2b074a36143c5950ca35b41ec83980a5178145e6436886906c25142888c3e50fb2484287ac53b064659e42e0867a8c8b219c4368644a0f3158c2754f77a9521712623cc47111128762c784930b9226e681186fa8bd30d84b0944e19886301c2bd923f117a16bc13181110a5234f4485801f127a26e450e8f7700da0c0c27085e913c53dde001803d0d9e121a270cc070b5e14a484f84e111fd356e001803b29b2450c666c54909f12f96010867e9747300c1b48d9b0c2a2f943a7887d17ce2b0c5d18ccd1c09300e6ad874f10fa2f9c601910b1eee2c2c2a18a53131a183c57283171e153dde7bb8a5122160a6c3078fa89eef1d3c43e8be71a6d3c2e5618a671ac22aba601c74f10fa43d4601860f062e1d3c43e8be717ca43d41b48d5b1e153c9645890789e1721f460185ff0caa2b0c5338ae5222233345338ae5013249745798f7708062c2c580865522f2262c4cb88e5198e1fcc7858f25155e1e8c45d87ab05ca0e04582822520e13c2e1778f0aa2f3026492e8af31ac2378475b8aaf05b63c2e99f829b1b5243f4aff8f0aa22302641a1840313c2264c6b0833518c223946638aaf038e2bcc3f98683267e459c39350f58caa366c87a910b06d61d3c5f28ba31c8601ec96050f58c2a366a75bceb71bc14366bd68aae9b37366c3a7887d17ce2b0c20188e50fe610b48394d9b9b360a6c3a7887d17ce42a65728dd7958646f45794d9b8e9e21f45f390a7062e558c6eb976f1f52299c5728ac31b362aba6ebc74f10fa2f9c5f290a7062e2b0c5408b0b155e5eb47a3880f1bad429ebe88ae4a04f0e941cf814924613ee61fd839f2e61345e55f85792f4d243e68b890f15a13cb63f992589d533e94b3b83349ce7100c5604be59e5a39cc35a874f17ca06cc37c887d09862282739cbe5036641343ed87d90e9e3af41b583370d6a2f24178887d17ce227c41b90e72cf239cc04185c52af239e687e8f629ce71ad4bd58a811bae2c2a5f2cbe510fa1d3c6884d17921e39e2688c48d095e302468b4cf3959e196455e4be590fa1d3c35a800f05e65eac6798d17114622845f297cf17ce5f2c01384c309661324be08d0f062a344401a950101ca1fcc7398f91029a3aa492c4e7390e2166c50190189a2338f46884d178d6a345a679c6b50e9e5f3c739874f0d6a21f400782f32f5633cc68bcd1725c533ce477874f0d6a21f40078fb91e7a0bcc43d859b0cf22f9402c804f17ce33cc18b816902560f6480ccfa91ec533ce35a800f05e65eac01781e310fa1ad43a78727106e1bd42618cf29f731ad43a7887d001e0bccbd597cf17ce21c47dc802f203203947c8814d03c61c9c3f9880f048e3fec92c50198d6a1d3cbe78e729f731ad43a7887d2f9e40648138fb91ce71fa47398026a04f1c9c5e590a6a03321f497188152dd13ee63a786b510fa003c03b802310e223bc5f282f32f561c847dc836b03c602b40198d4d00b603ac076850f116e)) (q (ReplayFast.packedGroup 6 0x23cc1f28361063a21ec0d5800f08d611c4392872b103207ec2ba84ec8e37092c47983e51f7a0d8438d8f2b21b71ad4a284f2b9812287e24695288e3739acb9187ea849714f4299824b0e3621dc43c8a1f2a511c6e12587d52c7214e429e80231f7a447430e88c707ca0d84680831d2f1a4604a3a820b09d9092e7de911d0faa14e4299853d004a008c30e88c7119e23cc1f2836109da138c25795291a020c74bc68087035607ec105804f1e56460443d865104961c6c7d48c6905453cae01a8f2b074a426486d511d90fa1d5c61e4fbd86c23ef46c4853d0a6614fca57911d07ca51ac18e4c3d91e230f288ecfbd1b1214f429f94af18120d8488e81dd03561b040c9821b0fce1e24a78886b0eb21c9aa78c5c30eb2087c268872884371d4c167821aa95f01ec2c885c8a23b3ef46c4853d0a664472a35c1ab223b003c35f858f29f536261b08f8f179a36227dec2f105e6003c24582f305e221dc0078879223a52bc3ac8fbd18121f9c167886d05e60bc443b800f10f20d845e684af29f61c942f7883728d552be3ac8fbd10da0bcc1788877001e21cc43c83611892122c60494f10fd609d4a5754f190f221dc88e54af8fd60b2410d81df095e53ec392903b104151d601895c502ca1122a35c45302865b82577cafd15722bbca29c6851bb54af651e8c43117a51d45784fbd9f7a0bc4436887900f61af4007848b095e53ec3c38724a23b14cca7d4fbd8d7a1d64a35911d10da30ac7de9453257944761b0831f223a408c29e85c8a8d721e42c8858f28d65c5a95ec361288654ec88e87f1101e4af27dec36128863ef472d8d0122ba21e41798f7b001d50660958149089150562968796a61b203c35e8023004a1f2c42b852d2619293e5278ff0a67f22c40748650a61b1e5c986879b10ce4cfa759ceb3043909160178245278b528c20a844ea67f420c8a7532f95be196457e531183a239528a7c6bd229d4c3635e88b31ef94b4e56b873f15b94ace13282d29ba718146e9525385ca2aaa908c86710e24f12845cb6f1bb6175470a4c2d985a38527fbc75d28253be63ec8cbe9b9b51bc9814dbb8a7636c6094867e931f38844c7942a97b3240c84584570b652f0e1b380150eca06e49998ebd2f425e8c68742d7a8de0b5a452c86d11492ea6471828d11cd2bd61b183e5089929fe3b28ca0919b181444548918d6e1f3c45594148e5b14ec66d459d95822bd453f44739cb616e4a57416982d204aa11bc365181501ce29e85c280a322bc1ed82ef0e5a23c44778237001211cc37f88910b3a01cc2c8807b00a20c7c94392df113a227c01285c724a603c488488938066106a039c8910b3a0fec39688cd046e23c403982ef07b622bc5e1978d009e01246c288931f86106c4b59088912721fc7e1489188e61bfc466823700121cb447788f100e60bbc1ed88af1fee2ea400b8db11b7636146e18bd90f9e1adc77c8dff1122224c6e64ef9809e0c7c44e889f1b9b106c37a8031221136ee4668ba90e5a01cc1ed82ef1fee005c11b80eb0096314c18f9393113a227c33d85370a7613b26d8c07307b60bbc7fb80171752233411b80090e5a21fc2cb94c71bfe2f64075804b18a60c7c9229393113a227c375867b0a6e13b25ecc2ef07b622bc1d28a0300422f62239c23705de11cc43f8597298e36c435a8b029b6311cc43f82ef046e165ca6388cd001201cc1ed88af00a22f0cbc68077074a2f6450186bd16052f66012826b0cf64e4a5e1c8cd046e002417783db115e4a1c01280210cf6551a028c59d046e165c43f88cd0e5a23c417783db115e36ec305805308324ce420d83a500660144988447395ca2f0c2398ba9846e1cb417783db0b2201ec6dd831f0376227c44ace5b0b8911ce45783db05de01cc4668473063e5e345d48dc288e722bc3968237119a2f0c0058895160611cc1fd97c900b227da5e1c8cd0b3a2ea61fd8472919b08dc005800905361634a2e933f261a36c477c8fec8b3b08dc00482ef07b622bc4fb804b253a4a1a239cc6115e508de39688ef11e201cc17783db115e08dc9c984730b3a5404466831f010e5e3473583a51b0a370c3c58243001e0a6c20d896b029a2ea4449887b0b2a524a5d4d49310fe16542fb48cd8e5a1674239829b046e4e4c47788f100e60bbc1ed88af06d24b7c44e889f112a23341918dcd2f1a008c0108e6b074a361490887890486078c43d8727001e165423591a0919b0bbc1ed88af04ea4ce40df92f9074a409ca55800d030e05240118e6b08361e84019850e8b3b1cb417783db0b3a0c7c44f88cc8b3b08dc9c987e50f9e0f6c177847305361cb447788f100e622bcbc683a51b0a370c50183fb001a4ec40c4889508362ea40a6859d17b24522466c07307b60bbc7fb8017046e4e4c39688af063e491444e889503661bcc374800f10f611c42744473846e4e4c39683db08e6314c3f180832fd2491444f86f30b9511ce239823727261cb447782ef07b6233430a8bc3004e1fac0418243250d2f0e39680730a7a14e4b0794f1002e2f0c44e84eca517020c5b548cd8e5a11cc11b939311de23c417783db115e4be41d28149119a0c7cbf492b30a7a4a1630a960e919b0bbc1d2814925be227444f8895204e106caa080332f2e233443a858b0e4e4bfa466c5c30b8a14f45954473846e4e4c39688ef11e201cc17783db115e) (q (ReplayFast.packedGroup 6 0xfb4a9047d791e20f947df94db1dc21f5c60c4de581320d1c6f28d8aadd33e645a750cb80fa432aa23d4ed1f3617cc2fa8031288d5b1e30787611b4a12d487385591f35410635a81b922fe314c46890409b071d8c6c154c186ca53027f5c8d71fd62362826c75b10fa1ad48268df1190a1354261977310a61cac106826d0e2e06f2b52c1f927f15a1e35d81bc852b0a5413682d09df33be43ec93ab11de1d6c45097cf2ee60a541684ddd8d6a377287ad0f511b92f4ea7188ab0f9e506c5f68bd302525a1a03bc077001d5a6e6f19232ad275e3418f568b8aca1a72b3fc8f1189959f6434886d2f5559de43f8b4f2c15598e43982ef05e65894a1354e186d65382b2cc44d08a60a4c1694c19824e0d94b908c191e91590e5d7853b1ff150163a48b82970f22d4a028d85031e2e1ab1bc561029e00d2803c615200d58b6950855f0f3158ae12186b70dea3cc495092f0ac27046c7524717801a0024b6687170ded57fe5a797e4a24f449c45e55af8d421a9c0ec542d9352294c7cb9353285956a66308aec912700c44494fd390fa3f4aacdca97152246f454a447f920611fc491519185de0e9226ec6790255134610e84d109ba487a7d2c2e523223e92798c87110ea3c5e3cc855f0f3d3aae40c8f16987f30fc459887f05de00cc1208d85073e0a848b48f3106460c7caca90eb10f63aac0df8ab90d86182c0128fa30536143aacac8750b2a164c844c7990f4214cc2874eab806622cc17790eb10f617e40df8ab90d863aac012850f1f453cc617788b31b0a21fc025978d0b163d5c875800e987f30fc459887f05de3cc499c824306462d3c43d86c3001e5bdc02583a12b2a00d40a89088ab2b00c420d4f31916654ea61fc8b310fe0bbc79883cf06ca4ce418f839f05860e9420980352f1a45a42c58c3ea6870f049a1557590f221c42198365087a0dc484883a0aab314ec2e3554186e2302aa87c29b1f51539614d867929ca543c477954121db2b0c583840311ca1fcc84687f921da2c0aaa3ce7311c9550614d94e5215154ee1d2839f0292106a17bc2f725fd543e6658f6d15aa543c14d867900a219544878d92aa73378cac755219cd623626c9ca9915ca364c533550f85363db47d4550d85ba100c5b7893511ca4ac434f87f30ff2071ca058b029edb21fc7b654e5853619e44788c4f1e6614fc1ea94e507f60dbc33d812308a60b3c5818b070ff223b41b78c351f5154063378010a9f30e848d4811d004d53c61ea84211e6623c446587d529c952bea5183a0a8eb004456c8af713b21954210879c9aa70f546a953a585ba4e92a35d3312b5d50c653d8ad715b21a8439b86da9933326498b5421adba059260dc5991835506645982432d49202e405840b11c94f06737940f0f35402e355900aa59316442c7800f10ea4aae24c94bea36306a49e09702a2f312bc8aec48b09c54476537860515d93e1636081e11f0a1c9a86dd553257e5af27e8c74b1d9617fc7c8951698b71bdc37a81bb18b53e462c8858f001e06cc8684f2b94de181c56e4ecb9d962c22720c6b50e9628aa55cc275037d28ae32186e4944f1d3486d471b90f24aaa078d50b097a00d41e7841501e2370a2cbd21f063911ae436831c841b0834a1842c3882a0e7a0fec72503fa1cba0fbd69b2841012602a804882bf21dc35f86c101963402024c3e506c2057c02482f31a020c7403b827503722dac64e8027298614fc6538f3710de1d64235859708960b0c0fb86038e4e2f2c4104597828657145db446b88a611340fb92d90e4d0126024815f07ca0d842359293194e14fcb45871f02463f2c226446b82be0f947de808729f2047c964846b184a1d34735404980921d64440815f07ca3ef41b0846b0a7e53e4192831f22ba1c7c43b950b02461cac0fb845288d70f941b092c9194e21bc439929328a2021c73596dd18490126440815f07ca0d8417985971a020c7403b804904ea2dac64e80270a7e329c437875908d600cc01782c3176e112a235c8810496190cb2380350e4e07dc82b424b91023f420afc759118e233c479911d07ca3ef41b0815f10d621b4440870b22f20c74bc682750356092c3288c330a66283c7ae855d1ee2009c28680351f22003a125c60316123ea41008a3b1992239c1fd89f7081258aa100cb0111164b9cb7a415f918e23cc1f28fbd06c2092c0af82011e9611ac43b82f32a52542ca4f80310c8628aa235c3e506c2231c7a588f31f7a340443d978d0d7e4604b7b97531fa108061b0887510f2165ca288d011cd6021a0afc8c7119e0f941b086bd16d6057c03b8201063a21ec0d58595001d08065b588cf02be047c03b805d0d7a30ac3e788f3223a0f947de83610f4621e417882ef0626003ca85975108d61c9439580310fe61e1c23c847b08e2112415282011f3617fc38d8a272dfa2394aac8409105e1cfc55c471b961231d44ea888725a616cc580857b0e7e2bea238c1511c81057e35e8c2b16d60f941b08325063e457417782f3001e542c235872b02be07dca0c424b919e0f941b0871b0d7a2dac615824b064a0c7c8ae82ef05e6003c235815f0256052407484491f5207dc756424b8e361af46158b6b119e0d8408c8077023e092c43c82f105de0c4c00780ab2ea21a5c7d4846b18d2054a235c6bd006a17bc8d8424b8e362dac03b86bd04963ef488e861d118e) (ReplayFast.packedGroup 6 0x22bca4c44f381ce25ac1d0814d0be913c60ee940888731ad425a8fdd13e62d3cb8b42f385e6542c91e43fd91665ac20fbc4f309e1024e3b3809281f30094010867b2c35024e04988ef10ce228430a88ef0126219c45188af01f20dac1fe966e81f323bc04988671142228c45588af115a03e4307890f03ee0d9486c41f78126219c47788a10c1e17fc45588af115a03e40fb88671142183c77e901883ef3ea44878ea703ee26bc4d885e715ca355c53341f7921e419c0fb86a3160107de55a8a871bca29b2049c8ef01264b2ca5c81f72cdd0be6018802f104907de17c8c9d11de024c46d8e3907d24b2c3e481f710fa5cc42178011182d10be4358fc083ef23bc6bb81f70aee0be464e88ef0126236c1f492cb0f9252e408d87df039636b480c41cb83961944326855d0a221afc71f41f785f23274477809311b60fa496597310f92228c19b83fd114252e475380f90c1e18540fb897f167107de7538b6f126a344c610412fafb22aa2049c1f705f21f8472d8b8d1b5e024ca7282cf2031024e07c82f90f921f845c68daf1cb607dc426883b193a049c08e90230fbe1e8c477812f01263d2496f836515ee2264168803325fd024e7d4890f0caa10e404988a1085e1cb2049c5151b2e243c4f18a0901262a6c54f8a75153a1cdc7104093960224cc50080932ec250c2049c9af122a24cc500918d0ace36d404945678c36296a28aca9515a229f45738ae92f0a2baa217cd970d2e3ea4487886d25c25fb46c283a5085e105412388a9006a00342ff85150ace127c71b8ae488730b6c75397ed07420fec21788a319965624582412f81f20be43e487e1171a36bc72d81f71076327432a88ef1fa6366c821812f05a20a4c14792a72cdd04be19b887d1f52243c217837111962b94753812f1b16276c4f08c0713c6264c21c918d2cc2335a21cd095153504be52f8a6914da102435196ff1f4a127c097418d8e521c940c681e283ef0be43f08e5b171a23bc0fb88a119ee539473e8438831f047495383a1031e091a67bc2f91c8a07dc57b87c901f223bc45088a30fc2396c64e8123171a408c3ef860f0c36243c7d483750e5a113cb4893c507f600d42b88cf69c8b07dc57b88ef1146228417c8c9d02461f845c6902320c60dd4227860f1c8a216c2648f750e521b04a8d4e4587f636ae3f983109a271a8ca6e4af791de228417c87e1171a2f9c02884398c1e40620fbc2f9193a049c3f08e5b01f2408c3ef886d03ee2bdc6d594e1063e10e40068017113212748d14af785f21f8472d8b8d01f21f2464e811d2046344a0fbc2f90fc2396c5c680f90f9232743ef88ef03ee2bda690d47514d52bde17c87e11cb62e3443f890f01f21f247d4887d1b2e21b464e8127023a408c477857115ee344c6d594e1063e003400b8899097e13a2689c87f121e3ea443e886d0e5a0e841fd8c16999721f416e8a9c982f21fc7d4887d13ea23b2396cd971d4e26bc4d8872d243a3d8a396d5630e592bdea728ccb2ac610e475389af13621cb62f3972d08125624b95443986d20c7a0fbc87f121e3ea443e8d9710da049c091811d2046195423d8d1309aa15c426c800b001a22a46d581f70872539480c41f7889e48740fb9563074a3a9c69091252e6910e66cb837501aa02bc0a692e11d4e5cc449a897f11da2c144008a4a85f323bc46b88d902520be443e887f087214ec0138c0f293a09bcb9888550fe61cb4b4c83108e5b14ec008867a88730be447788d711b21cb40128519049a19c433a853710a610e4bf580512e621fcc47788d710fe19c4188443991de214c3f9887f121e3ea41d4865501f22bdc7998439059e22a443e8c1727d22aca60bcc1727d22ac260bc5ff1d4e21fc35089af126a24544d8897f11da59848928481182e2a5453e8aab0676416c84f90b4982f17fc877849f243a4b6a57bc12926aa53941f7472d85f223bc46b88d90252009c607949d04de1cb23adcae90d0a2bda396c8ef10aa1fccb98887f062221f4477969903950be63ad88ef11ae236409488a311421cb4013919d181e5274137885d10aa3c3c3f9861b0c2a13247f581cb207a205c3958c1705f221eca6a89f306e90be60c582f8982f166cb5f9731182d336e4c68ea88eb723bc46b88d9025221a443a88a10e5a009c8ce8c0f04de217442a8f0f0c2a4c4c2648feb039640f45e0881722ce4394b5f472d91de228c0948025049a19d429b843926aa539472583ee81f323bc3ad87d919b603e4434886f1146235c46c812904de10e4013853b0a6e3914104935481f31f643ad88ef0dea0a5443380f911410a5639688d681f317fc66d875b0fb21bdc37a847b11de03e44488867115e3be44518209052a0dc421c8ea711be19542dd860f209a3ea44878d211b265cd65548ad12b92355a690ca6314da29ac354912499b71f643ad88ef10ba5cd46908cdb10ce5dcc45057358fb21d6c477885d10d221bc45088d711b20934094802709aa09cc7225725853e0a4442a4295aee60a5437b57178c1e1d5425a8b610aca436ab88c2ef07b622bc92283a500960464a554caf8b2632bab81c75d2f95598e42b844110a5559624986faa9f314fc81194f898772abc1ff8c3a9acf22ac6b350f591561f3c35b90dd2aca43d291ed23d0e4954861789662a9b75ae497e855f25413c663f98d7a9833236c78c88d887db))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x173e2e788e6987743cc47d4c3983422fe2619c2dd034241f2610c87d2699305e3aa907b0872028e051916697f309741e08ef697971d548864baf8b1a51bc2e185c52a6a12545954b7b810246ea5a2c6151c4923be02693e09193185493c46379d3a18dc60042159c76154c00a82148c6f1a0c24f94cc809b0a9c30a804c886b430c370438d90ee38748b34205867a299a079cbc10e5101363ab887d00ae489c450836f071a013447d8817102a23ba02dc58d086a194cb129510809b0e343ab887d1142015c913836f11f6210402682050e4213aa026c757054e0e3443e88a100ae489c1b788fb108245e42c68843178220543968b0b0fe60cdc0e5872b0c6e23ac5bd8873175e003c02680f3168a19542e0974d00b6294c04788c8975f163400495111f06125426391b128de346c0134b7b8b1a21ec21a800f2a22131ca7548eb916a433a31bc757054e0e3443e88a100ae489c1b788fb108245e45e087f30b1a1a0c0a8814b168a18dc47596831e112d162c685c32a6a22d492c438d854e489c1b7833700ae072c3ab887d11421cb42c6838d168a00d447784390e4e1c940e381dd03fe12bc00788a100ae2c2c47d804d0982215c3d191a51a063b6c9908f3b2e62336c529404d801e03cc2c685c30b8e3cfcb7b804d02d621ec45a8637082e054a5a2c4b30e520814275857111f523be4778034871b0a9c3ab887d1142489c1b7833703961cb42c680570066077c90194f3281621bc43b9167161623ec7ae82c5071a105c5a282a3098e3aca5a2c5c30b8e195402e909117d25d347538a53131a30845828a990f5631da477d1670d8221dc437922706de03cc21a868302a2246c7b1472d8c320dcc91342a780220a9c2f7c3731c1110e6b8b8c8a854f004443e81931cfa064c00884390b260a9c5b094f30d2a2f02153c29b054e5cc47538057038e2c2c5208a53131a5f7c54c443980ae0a9c14d843889fb1c9c0ff885a88732c045858a4114a62c143518ad515ca15e47538954886b166c005803125850bce5b183c117f2371a153c01125aa064e14d818ba11a461208dc87705e20bca02bc05701262dec14d8087960e5cc4bbb4057810e015c3388b8d01262dec008829b1a16341c4788c0f04e2313c0598365160e41bc75395bd02065d045588a771bce2a3a059c4530896050c946405780ae021e0498b7b002221f414d90f3062e5ed4b9897772e85015e5bd829b031622b40498011010e064cb98805706d230d42cd8cab0d3e5ddc0594057915a2dec0498011010e062c08d80570326002ca94859b19560024153889f14b25e34ac18c32854f2dec14d97310126004443e8755085a229c19b84351876345c55340b381662b2a0e5c87d25c9064e0c580870b3622b40c986490d06024cb85419383162dec14d8057010e002c45681932ada14442ad809316f6004414d95df0eae1ca40e3872c832714cca4140578316021c2cd8b7b002221f414d88ad0d6a32ac43d80570ca230cc0e58fed0046501208dc18b010e002c5bd801110fa046c3a486b52f02355445182a708720dd208dc8ad11ae236c13b80870b36399c0c5809316f6004443e829b2242283c3f597c5213214f429c906f023502ce55b8aed14de572c059418b810e166c5bd8011115a341c4788c4f11b6399c00b8c0f175e14f429c90991b4a313c08dd3710d39021e5bd8011115a0a6c04388f1189e329cb37408796f600448b3808710fa0a6c45681930e92046c6299217275e237437b887b2ee2395a08dcb7b0022064c3a49167010e21f414d84fd001a17bc3218bcb0c96071c0c596cd0232046c191872c8bdf2dec0438193002213f43a4887d22ce10e414d88ad0bde1924975887901d200d47c281b32cdd17be5bd829b23b113f63a4916710fa22b400794d521321924515864309761a7221cc09316f600443a4887d115a10e427e94d521321924321869c89fb1d2443e81ad2c7207744f994bf2816131c4108e3d0439064e0498b7b0022459c043829b115a13f40c98e6b11ba046c32586510b2616647ae800f2c8e23bcaef44fd812622b40c980231cd621620c9c08716f6004443e829b115a485c0c9800f0b32443a0c9c087115a2dec008829b242e563c2bb887d0d823a2486c408781262dec008887d053622b460b88dd1a0e30e42f780230a02395c043800f2a52064c1b48b448327024c5bd801110fa30e42f784fd0a02003c36088ad182e237414d8d071cae54a4744958f0c8e190401184171f9200d46a681e11e5a064a61ccb7b19a9305e0498b7b002221f445685330bde1d5c3a487eb1cd609dc46d889d2e4623c40498b7b0536577a2f7c5ef2326459415345ef8abe2084ab6802f22ce17ba5dcc12504e60c6c1f74b7b96f64a14a7e8fde96f719b42108ac30c2a024c80b88ad0cda16342e1953501ee5a0c245800e95ef0e946c282468fcb145472d87e51f610a7614e81e6953f0b7453ac34d245d1d061a68b6507821d045294a5d9cfa040a52dd361159d27865a7887910e221d48a488e504861fccaca8893195126be3de83c3238d250e52e93bb14bd0b665408b0517722c1a0c9c2a3032609b416c491581ce0e9a477c1dd28151e9658087a5160921362ca800d001621fc30784ad0be617e40a78b7a8e5b2a6416e85e7167230e4b6545e797f2250c548456790fe024cb3f90ec8a2b) (ReplayFast.packedGroup 6 0x1d8c9649006822f048408b941880731f1c01c95ec887b424c472403987f600e434c82d70f8e1d8426e84a3087a18f4aa1443d8d3200e41fd876109ba128c16b87c7087a183c2cd44a38fa21adc45994a31d36128c371887a887b13743b0879d07f600e434c82d70f9e1f1c21e887f094659848ac90bf128652b45478aad0cb22762251c86710da46ac3e886b729463a6c1d0901101d6128a21ec7610d6e28dc450843d02062abc74d86e31bfd13763b0879d07f600e434c82d70fa21f1c35b886b09ba183c79a8b4f0206228421e8e9b155d137643c88710ec2378c808848d001e0164a57859a888b1d8451b88a1088a10f426e479d80721d84bf786150932401caa1858b002e468239dd06d11c900e63e387cf0d320b5c3d18899144211ec583879d19f65da4b8087f91ce6100c55e8a79195e33cc98b873b081e0b740e8833b11c64f747168a530d5a1aac8b089d5131a240c2da803927091e763e38b0705ae2eac3e387cf0d3222643d182d70f3a28842468b8911661adc4f04a218f8e2c1c3e387cf0d3246ac3d182d711321e7435b876120221be40c28183166622cc51089e190fe278443d4b3391660fecb098fb894430b5c5d5479d8f3a5d0a44cd7ef14411e76a7797312b562264599879c99a3050c0954caf958215ec55e4c3b81ce3a92615d30701552e5e7a38a61068e29e24e7cf3d1eae003a34cc9cf0d6e1a643e892ed11660b5c3e38b972cee2cfa5f1c685292d2eae5ff8ac70eb6331a5cbc2ef11661adc12181b31d3657dca9d4b3f9f52118a4e7c69905de1f4497688b30fa61f1c1b2831f165657bc1d046998d32273c59f836514712cfe4e786990f9e1f1c510c8fb19c9273e34c87cf05ae1f1c3d18a210ec223ec6c189cf1145288616b87c706ca3cd42cd49cf86ca5cc4a778899139e5e4432c8afb205e2ab24e7c79d15b1226645e88e514a6295c836898d122e3a043fc8ab3238a2a1234cc2d70f8e18f643f859b9f525c3a149c4530526113216bc7d32356019403c859b0c7a0044a80858d12fa020c16b86f30b8a21b444c83208c7b166c03c88b10d6e21f43a48def0c7a0d9475e93de8c7b019403c859b10fa1adc4588def0e921f3c3e388fb11425cc4742800f0366343c2618c1f1fb917be4e78aae8b37166c3e38065290d0b5e45886b70b1a0b5c79e863c8b37166c03c80650fa61a6451085ef16112886597849917c517be0328aaf0bde0d2c1a4834500f22b0c53386ef80aa2a022f7c7c7111628f46218a3b16de01e48d582e508122d9c9078c6f1dae17bc5838ad5125a441a34cc59311621adc34c850d172e12ecaa68bab0bb11a6645886b7110232bc34c95268bdf12644be407980ca2abc08187d30bde1bbc3e887cf257601e40d690d080f31f4c03285ef05ae51bc2c691ab001e01e482745ef8f461f3c03285ef155e2a645858a6715aa01a419e93a88bdf288437787cf0f8e01942f795e5153b30ec83145ef94421bbc2f78b08947f30ac67f4a2195321f3c5858065155e1e8c4428a3f1d96288251fc7d10fa61f3c377888502064aec3e38a3f0bfe2cbc00a90e7096a20647cd4a3f8f46288619f91de8ddf1f3c3e380650fa646ac3e887a30dde288458388850f4628fc7658a9d153222147658b3f147a310caec8b0a953b29ac54e83572bf528fe58196db0e72221447b8b3317fe0fec51f836d2cdd2cce3fc9258947f1e8c0b196e1089a0a941d491c6944351bc5839707155e2a642c6939f14a631d458190b7167d1bbe3e38b070dde019400896808ddf01943e9946f2d021634855463d8d32003a076c0ed001d137e75e8077063d0b5e2c688b10a1a124c16b40f78af2180466891fc80cb019407b829a80cb1f1c03286830fa2137c59288e711c60fecacb87f92ce62c6c7428b8889bf019434188e70f8e46ac26f80650f9e23dc2cd80f701de22c43d183fb0c7a0ea41ce83a10f1a21e432886550dde2884120954c94432cbc51f46ef866e33dc599463d89be166c3d188bf14a631d454c87c700ca03dc31e833f2a32222231ec68311c61fcc873833f168d17962018abc81ef01948d580ef11621f4c07b459b8f9e2c2a07bc58d28de19448d7850d0f1a2e241d383a522da37fc0a8915b0bca1a72032c4df235603bc45887d30fa21f3c3d1964f00ca03dca0c83a9294604a4326859316162cbc5848b331e0d03de45891ab01de306c5c487d30f9e51ac07b800f2046049c2cd863c89bf46ac07788b10fa61f449768d1728321e3426f86531836534a26fc7d31a2e1e248d580ef0fa24bb4a0c88b105de36144b5803529aa288426f90c10ac237fc74797212cf240c41b286ef0e52220a68bc6b72cbe4d7a26fc6b724ae1f4444984de81ef51ac45a94d50a16194c08e80f7004e3d9c0074d138af218045f94d0b8c0215e46f991fc9337237437e83a9133533fe01a881919fd341e0938e5b0cda01ec13394aa9a0722bc1ea8f3719ee2362653c3e5194e2364093978304ea2dac29f94570cf5168e42f88bd0b461b6267bc53f089a112c0918271004d2d4e3a18b5285270a4ca7a4cdb85de37f266bc07f0cde17124b3c2dd0d420cec39b9002839f1cdc0e88967131628240f7920f039e15347ac4cd58fae530a665c18103c932ae7e292b0995300bca9d4c3986820b7461c4c77915e313c1ee8b8b2009313e46d86771dc1)) (q (ReplayFast.packedGroup 6 0x4ac635b88ab0ff61f3c4cc86f52542125c246803325322e7a946c011116253545de528591665aca21cc7550b1610e28d3d4072a5133161b580111666020466291a6a4af14dc272522f8b1e17142e1807f16d6526a871c08121c50ff635e83fca44f1f448d58bcd242f01dcaf051f580ea17128efc1490011464e17789cf04862e14a0c4b9f8f321e7c2af850e96ff009429f93548eb72dfc2cf875b173e2dfc3ad91930b3e43cc0088af2a3272c1c5bf859f0eb642348c991c7062e551c14d96d1155d471e00889d8a327440443e80112a8d2e7e30d8aff00220a6c43e8317173e575a5bfcc4f15a91d6e2cf857b160e2c145bf8b0b0cb237645268df72326471c43f875b152a1aa416e8934a38f2c1c30d8b9f2a8637228c9c61f0c361d8443e86b521e64e5c5cf80c52b3629f454f8abe96ff2c1458394452cfa2c2c2cf86591bb21d6c5298a0b16fe2a02321d19311e2468a062c87d096a43a4a4f80c50c86250a8d1d08d24cd464e0f5805715e615ec83182d985b22c0a627d7ef19ca313caa188fa989f33949b288fb06ca0dbc00b8e44819f1d8424c8c4f019e4332218c8f106ca0f942258453028610c40b245e1893e17828c4c00f063d45b61b88e38a2cf21dc36086bf001e5e1a8b2cc43247d45761b28a50a2b71afc360800ea2b32d9ca685145948628345b38e0c9fb71d247ed5125901e1e62890c0772ccd2e665cc8d850c9a19442ae8034973303d45cc510f8fee4bd2881c3c7220645da6f4c73d145e37a2886c3e505260c727fec4051ff943e679e90ef925a48548a250eda89e0972872d09117d1438e50e81bb22b6171c18f84932a5128761908a1d0649436603780012ef5391624c87610c2a13b427485551c89434645a829b10fa163443d4dfba0221be437a8181106e37ea50ec877143a54a21f5ce5b07d6434244bc6bb112d434633b8e5b18a606ec868832310ee5594a9450d19cb606ec33b8c530b821becae88896a19f22d41d34e41910241ec30880a51c825af2861c6c110f542de66490b58d0a374a855c10305362aba84ad76911c92bde37c86fd10de1aec35c87e90fba0f4c0758af68e831ccc3a08a84a0fb4dec9d68baa93b341ac6e48cd913b137268a4970108065d746e490e2a0bb0b7420190f916c5416e092839ca09b09ac1ce5043955e575c9dd96692d2940fe32f8924a033160498550178f6a4cea803cbbd14b21c6c02794f7207d401617895389b3319644b446379b32282431b4d9993fa310c36c88bd08f63662270c65909c12dee1b38b7aa00712b48ae4967880e4c720e7c2dd0342073c4f1857712cd3fee3d98e9d223e45bc6004ed98cbe3b62642c61919093fae2b880349fc722d407a8b68969b2f046438728904b21547878824854f0044547829b054e59ba26bc2e709ad086e0d5821a814722045a695530be602940518a2a9fbf12ec25e888125813f765e088569fa71a3c8fa4fc9859a009a7e2c2e506922d4a7d8c7510ae2214a640cc81028e0022640d73d028e03ea3adc87d002221fc835875b11c5258e640880912c53e964558c4882bb04c40ae4f878e9a05e27c2c887188a369a7c1c33f1edb0b749074f49a29e39248414f4788064f3279ec68b26e53c261e0923e9dfb15ac4194ef9955637dc55a4ef790fa183c25a9447002e0dbc9134ee19e6a5b1c1b78016885b10b45e54eb3a592504a754c87d27153a567ad800e9d1318649bd49198c2a2462742c36f14a1399e0c081bc98cf1a346334e61832a4e9272bc6b70ec23282722c4992f2e15d465086fd004a5a1a672d7ef19c938fe30c8fe2989f182c74a48978d72003a21fcc4f087e506a143c60b10fe0a1c6758e7d0bce225a71ec61b2a8138e630c88a69c6f218438383329b5f066c6d78a069c5b18045554e218cda5872617d529064518ae307887f185e005c3aa84b5288d00ae2bd862d0c56356c070802b09f138767c381b300f538263318dfd80ce274a6f9c05d2ccd37be8fe8a3d188619849a88d0a8f734d4ca1c8d3d16aa485447243bda4125e245c041a38f720ef40d1917716d937962038e609bc71ffc6eac40511c937361a88dc7969231145b244e1980e138491d4db585c6018c1854daf90be218c2d3447f93561b6c36c819b08fd36b624585c29b4b1afc36096f698b746ac62d4d9b90e221bc6abc60928253556438886f091a53ea68dc14f2a05345e07296669a2301ec43d41cd868207320acc35902b132ae19c8caa85e70bec17943a3a43a0e8a66ac09319a933de0068d1096733a9c59c498f8e7a263a679c34f2685335e2ca971e995f3b247844bab969e5bea5aec58d19ad2cce2c68dcc95830bbc7fd4a8fa5aa366a2ccc599231128862cc8b5c8b2337545c44089a82e015a03dc58f0111003e03d800e81d703ac00740e581ca003a038c071001d01d603a800e80b30164007404f809e003a044c591001d012e025800e806f00dc007400b80160222045c00b011503fe00580fe81f7002c07d40ab801602aa004c00901f502a600480a893c3002405540af801202ba4ecccf31581250e25886110be922668d58f308f3b2d2c444873d151114862bd86570a4237d2343c687013a41722cdc2d70f8e166c34c46e399b22b0477f8abe8d333ea4b86459b8f9e00e43e3859b0c7b0dbc79a459b91f63db226ecb891bfd10f6bb4843c8947) (ReplayFast.packedGroup 6 0x4e7c3d18981076e2c043a486b50dee45b40ca8a67067a38d21a6c98118860edc16f82fb069a004443e834f15aa167458086b5273e1e8cb248195061a550c5d0459d869e310cab38b0711ea310cab38b070d920d3400883b70b3a1af498a459d869a004462195670b3a1b2443e83b706fa4e7c98a87a3101e22c47a48e6e8da30cf4037459d8e9e2c1a1a7c29115850d3662188b90be2373a148c99718860b7c5b183ff1a5e1e8c8958cb5044a0d341a786c925ba23a4148859d15b2004435086d115a51676621859d1a5e19544c0858d076e0b7c30a8a4b0b89167616f8c431a5e2d8c3d1899707fe44ac112834d069e1b2496e8291196a107c5b2859c9497017419c83088b3b1b244c082df05f60df42ce921714952d961a6837d050e52c2148c3ff083e22e443e874f0d7a203c8a7903d19624f04012930d05220b440ff8a510be123a662183b70b3e48fc57980110c4722c435e9124869f310c5b182df132e0ffc86b8d2f0a5632d40848981067224a45eb912b12ba05c4b7781a6869b310c697899707fe32d40848b630a5644ac16f90d713020edc1a6803b1252249469e895d12e624ec4a38b0716ca188c71a834f00de36642d280e3005205f44f1462382e2069c697810905f60df40f59743294e094c01487ff01c6188c474434d86120c341a68171160e24a45b28c3ca42f1a84368c62713c511763a992fa82eb1b440ba445b88b611728e3c65f188d461690385b4a2cb22d4a378639230e45a463c50e989164dec2e350bf9eae003a803c3b1188d4016a37866f2fad3ffea6a88b52c763fb432845079c26141a5cac8b501ea2e527fdc75302f13ece30884e509da12d40bc4e739c0a2fc40a780a89c7b01ec304951f1daa171c79f8017001e009c25692569b9350342e94bfb910e2fec41947ed8dea4a243f64d618e9605e267fc8df258e33560418c5298c7387424c83eb0b92225c0418c5318c6237a21fc8ab087d315e35382eb126930f64ae81a6838322cc0e088d697c753540948125267e1434b334bbd80ea171a54bc00d0d8a2e7a524c8ad0cda23724eac7b11ff51f5e1398125004d1d6e0d681b7004e03b4b274641915a5354b558651276e2e6228dc8131cde08d4aa2405987da064c47d805920de564202cc51b1f520fb402c875508c5016628d8fa907da118c28d8fa907da3d8cb2d887d1f521af44598cdb200a32ec45986bd234e1c9439384af00b2078c6c2824107b22e1228dc3ed11f6064c008829b10fa1d5418b91a720de105c5f187f3211a1af4458928d0e4e2ef4615818903c2535c3cc8cff0a0a191c32087f102a600840b544458f7e315c40f43ed832611143aa801107da5642218c62d0f6a22f452989d511c6239c5d487fd026a2d644e284310a36120427c44319ffe16d401d89aa87db0d941f288f10fae335471e84310eb621cc1f68c188eb70f94886831d284200bca7a4445832611143ad887d2b211d6e0c984452b220d94602875b0326469c35e8365114e186c6028a490fe61c9c9c4928d200e2a567d488b326ad29264718be31f511d6e8468be325b511161b28c3d11e233520c9c3150eb60d9479a8193088a4b6a0c9c44503251d6e85580c5088a1d6c00b8a491ce64b6a524c44515aa2a64579857b05b1276654b8eff1529111618a89d921560c5422289d98d6e1d841b28ebd13b200e437b86f50376125c2469521179a485c01349d98ec20d9475e91a7272e496c25784c3244e37c2222c9d9062a43cc43e86b7018a1d8477b8103155e22cc524969b2356404492d848d0986137407588a1272e55d422249d98ec200e452488b30c8742fc5574315862a190c062876115320dd49dd8aaf053627644598a490b3623ec6104a498d6e4b9437b49d9818a292218ac315211a27645f1c29b23092bee5378acb1ac22bb24ecc315211a0314321801717c639cc4ec8dc92be2471c57d49d9abe2276456e4dc9abe219646e497089ce721fc3b086b521d12f8e18a908d1f6623945f18e729f670c54b854a4991f640b47d4970a862b1d840628643002e1adc524887d234e23ecb6388a111463c6433c8fb3155e22cc550969b24b612bc2618e8100b21bd437c91ab062a36141d0812b028633fa78cc6b705ae5f4c9464e818d6e0c6403b91ab0ded292606286b700721d8437b86f5037606cc7408497004e12344498a4911664bb40758dc29493190c06286b700721d8437a8e81092e004400b8aaf14925cc439d8f190f364f042a984eb0c1e52c2740c01125423f1c4598a491e5a1e6a524caaf00220894a7797310e760ec45248e8115ba2bec8b2898a94930ec45249123150929261598a489f8f3f1c3cb4643818a1d843ad86b70c860c5ca2280390022219c37b86f5092e1234be18b9f13324a6401992a08c87031454e8642a087131c06a4643818a1d6c35b8b070ec200e400890430dee1bd44598a33092e12345cf40c58ec2498495d92c1115e4b5497592f5260e031421e8a81160e190c98540c59e6a1d84062530b957a100c9108ad90d6a2f2a983c3751e694bd63b0926125764b0445792db25d71adc3fd87cf25cb28cc37a962d0f3d4b6e8469268a5ab4b0495d876111e2232c448902d25970fec8468310a587364c56a52c1a4c259ba062c6b501894aee85592618ec2014495d926100ad4aee3b080512562062a68bd3f71a2d))) (q (q (ReplayFast.packedGroup 6 0x2f3eb0c935695f31bbc02a8af907c22f3c30b90d6979f0d8c8bd912b04da32e257ccfa90dde01545e7890f21e645ec8958a3d079e0bbc16989df08260a3c1ce92f9073e037c2f88b07116618b46bc8af8979f185c04096191f6e2f3ca9784950b8e172c43a88710a7e14c4b89971aa2573ea41b1888521e62cbc51e8c07188644ac1f2917b05de45ac680805d00fa475c32a8d80a3af22bc46e8c5311ce4ce4ba4517b9f524d5a895c88511ee376c47383fb08960ea41e78aac979f0d8c30b80812c323edc86b83211a0254bc94c84950b8e172c43a8871179e5c6a893cc690891436630090d8a24b494c907413387020e1c0838132a1e743cc53e8d0d15d943ce8fe888914f61d1456e50db88264bdc1478448a1b34784a3e50d79f6e556a377c3490ddd40fe0d780ca935b22b4629966c886319642bd87b5224e22f452689ad1af210c281ecc6908990d4ea9488790c2e0d4a7fdc45304e259627dbd52910f20d4e040835299cf1b0444084b519ce1caa543c6b92e062a242468b6720961fe45438a850fa237c226fd52909bd3d2638b872a9e5f1ad48d397032f9e54ba77bc759096a18440514eef8eaa3b268798ef69cff100c2d64e5986c223a43af81b9179a1f6c7774e418932225c2e34e35a17a06dc72d4dcf90ea346e35d86b91779322e3a586b5110212d4645872b09c6343c0c08559169e436a678c2e71cfd26d622c89b5138a121c3d584f8955b2aa455d923f1559339639886f5166132d6121823b1d92039c2818026994724d46514c3d8ed64bea617c16127e233825ebc7b516012bf63308fb681e32d3c44080f10bf9281e5a78971896a39024b6c60909324b2479f495d87d6172424d8493233a30ba4add2c92a2d251e9648b368eeb0b3c3ba48e98eca06e418e887719e254a23bac36d12bd1b461ea886710da3cdca7c88d88c4f1d94a24459d81d6009a215c35522a9102e3e386b3076b1af440787991cde1e6c433852f281e40f21c2c7fb2562595421543578a621e7a1a9c48b0b8d0d3e35e84bb0e5e17cc68d85f8869b317c15a42a9905e3964154430d8d6e5f6a12bd5291b11094e35e91d6834f0d8465c417d8d6e0b5c6b08ca082eb51bca74413581de2e62071c50d1711017e43e86b524823f6c37c87a3032a0bca023c553254100fe23d85ca805305d44c08c43076e2304014833f076900a6621939f076e2304295803f04c2265c16f890b129a4eec0f5834d13c6017c014800102e20e041c2840d01c500a601f8c43273e09841db88c10a5624a44b9892512b6242c4a6899705be069c6ac9727008e038c014813504a505d61028b0880bf00fc621939f04c20edc460852b069e40fa01fc17518860edc460939f0a56260416f830d00be1b24089817d257200fc4cb89e308121dd4895417d85be310c4cb88e8807f017c4c082df076e0c3462188c102264e7c3d1817d1c6a08144cb85a5007e102c3d9825721ae0e1409a862701c6252c49d806f06ae0d4c5908adf15fa2a2c35b8ffb1941102e01f85a50aee044c32a852b00ba242c49e806f06ae413c56f405f93020b7c1db830d188623040898e3500be169401f86d118860edc460939f0a56265c16f8939127a251c485825721ae0e14206862701c5017e4c082df076e0c3462188c102264e7c2958e35040a278c205835700be2c4c8e6958a88170b7c621939f25ba1dc44c083b7061a38d410282fb08165aec589440b98860edc4608113273e14ac4cb82df1c46281c4858929129a24f44b990d92e4e19642ce417d82ea0edc4c08e35040a0cfc5924175840a265c4c08c43076e22e416f82fb06fa209c9cf88c11d8a44143d1852b0f6a05f42cf840b0cbe05d471a830d121624a449e897321b20d5c1a99513162625b454541758816265c62183b71d8a4414460939f0a56197c4948973187a189c4ae82df13c65bbc0ba440b85f645ec5eb840b18864e7c3da83b711824414762899712e132c635b964897af0df417d88b918860814413939f0f461ed40be9513162657944b6c6b714fd05f66218205196a2b7c883896d128e369c5eb83b711824e7c4cb898105be5bbc658817d061932d65eb8c43273e1ed488283b71d8a23044cb840b2dde25c665881092d2e30f40b8923512e132c6621939f0f6a0edc460852b220a3b144cb82df121624a41a6894d12ba25cc4f181a7187a011c0b8972e8b3b310c6d383b711824e7c4cb82df0b4a018c4f180e3026a1672205cc43076e23049cf852b220a3b144cb898105be38d418683570226242c494894d127a25cc86c817d8b4a018c4f1859d081610340be978e8b3b44ac65a859d02f92f5e62183b7040a23049cf852b220a3b144cb898105be187c91f865f265e242c4948925127a25ccb77834f1c6a0c341ab90d8869f310c1db88c10cbe4e7c295899705be0d3c5eb425384a644aa61ec3b705be0e0cb4b828504a52f5e1a689e296cb2b743da8ad695a7196456b4a4b8ebe4bea1a7c6270b0e05c4b4b434d84c253fc0ba429186de3cba102c34d052226041db834f1586292c5808ad31c6a0cec54087691c7e0812569c1a111922a02525c34f05222b0c47a8ce5069923a620490d6869f310c1a79567160d167601480e2869f310c9cf87a3076e0d34148834f15962b147628e5715910d3e1a788b9069a313c586976b16cd0d3e1a6887d1886) (ReplayFast.packedGroup 6 0x9c37883250e164a4c0d785f9017e4f542e98f8b09d11bc62c98611019202dc27485f910d2219cbe783f32dc9193e3088e8b0bea02dc18f423d82c2164c223823d0b07553401a85710de108f645a82ef079e0d8c2098d8525ee08cc120823d2f9a0c7cb55857301923654a984447916a0bbc1e784ad096200d42098d8525ee08f4b55415f82c209ec2c980f90c2254b43778363110a23dc0af845b1d16160c9e786f10962193c22380348de3164c30896bd0bea05e405f84ea8c9f0d8c377827b01f20584442815f08b6160c3088e8b02c6164c25a84ad02f25644a06831f0ba62f342fb849710d22e0c32786f48b071844745859310ce22d44588e9f064217cc66b85d3036612d4835915888b71a0c22d88b526ad116e13d954d0d0603e444288f706c64d5c1e782ef1f01111e1e78f8082bf221447b85932a5a184402a8363019202dc83d817902be1a0caa694ed093e12b4a9480cb1d7a52044448a431bb6283470683cf116a3e020afc59320f605e43088e9f0bea4f3c2568fb301963af49e440f984f61844377805506c622141f280f90b2622b450c815f02c6058422d80c9016e41ec0bc85831d16250c2fa831d006a127c65389ad199610dc223933929024bdc39745838c2253b425685eb1e96032a22dca19115a164c1f283250e1634044d68f4b2a523a2c99c8ab916fa59aa0afca1904f6184402a836308b63404745966b02be19cc5e7445b943222b413d859307ca184402a836300fa057c745831d135a116c46e8bcf0c9209d4507445b87ca0d8c3088e8b063a015403e89ad2672286422d8593171a233c13681af0892032c1fd84ad16fa5af48a4415f943222b41f283632cd655345e78b6b21b62e3431a82bf2c7e112207cc3e504f61844a96805506c6057c47980f923ae21cc949952f0fbe15cc46f853b0b062bd489e928f02a248422c1c61102c2032405b84e51d3e12c434d415f84f6057c439848682bf160c1f2827b0c2201541b188851a020c7406480b7166600cc258894320623e842ab856509ca1bc43b7815f24fd2cce2c183631a0202dc1f2831d02c2058c02a827b2a5a1844377869b006a3a7c2fa8c19093e12d42568437088e332c06581b30306520497c872f854622243f991448b07015413d83e50c221bbc1b185830e5e21c44398867115e22ac949831d0d622ccc017921129ea05442244b338c221a6c66b85f30196127c25a81b32902222483591448d6300ccae292a28b070d8c02a845b04f60f9430888cf179e160c43b887910da0bbca948e8b095a17e4052869b1ee6571429e848d089209c43f5458380aa0d8c22d88cf179e1e8c13d83e50dde2214680831d00fa09d4629952f13664da429e85390b062ccc25a86b124fd2cce0ca94811b2e2be64448a3d13fa1b6c580472f80aa09eca9683e506c6221446e84871a020c7403e867b004a14dc29d85310b061cbc4d98fc715022c0c5838b05211a4eca4d9c18701961ae40df472f87ca184402a836302be322c25a888126d24ce4397879f0d6347ac31d84488b07184401984b12062138c27280b9128615942c181bf0ede061c93f458383661b9c5a78f730195121e308887710f221b417782f12a523a2c25686830bf2029434d8f792e35116e1f2910d2cb23fec43994c887c3032c18f4383851e4aca195d62f15d90aa68aa8b0084f72be413d861716660f8486b427b95f21bbc02a8363110a2cbc154888b147a28ec603827b07062b94582832b0b062b545b791dd1cc633248f88d130af21ac4354890d12622704895890686572c145728cc9110a2cbc4318bf315aa2c2c17482e710c6398c4428b2f01620bec331845b081e0cac4968b590bbe24e40368bd888b70ba44318885165e015405882fb11ca58f4403921513ea5a3449c8f2f00da121c2d94383910a2cbc4458a3d18862b5468182e51b020ea41e788c1157509ee4428b2f111628f4621827b07522f341e7850507062b5446092cd1a050e0e4458a3d132e195455782e50812376c1c1868301be192a13dcad5110a2cbc83f8d8104f6017418f832505de0bc4a94924905ae2ae213dc88515ca2cbc4458a3b1a26398c51e8c070af216cc23d852708b60b6c1728aaf172a09ec2438d6100ca386a13dc27b081e2ea401a88e50d06142c3f98bc728d5121e4988cf109022c0222dc88b1476344c7318a3d0af233245b791dd23e2116c496890d16b226cc4e0848713561a84895c09b226d41fe4428b2f0caa2b546c0c88b147a301c4eb8d03911628ec5b78a3d1886301c90791dd15ca2c2c6898def118222f47ea954a85531bbc57c805507ca22b450c90f3147a28ec6038997055241fc5e78655119e2e346818ad516de28641f28885165e187c1b189d7241e4774557840916ce3854af68c6f0fe6057c4938e6f129a08940994d0385de45ac11d81af16fa5ab25e7c3e51ace05fca2042a9960a01543778af9143243cc51d8cc9148628a445683e5110a2cbc8538bcf0caa23743d1963d08222c1c3fb8ad515022b94a8a8d13055220b44e59172979f1bbc57c8055143243cc51e8c0706c622145e7805d1a020b6c4f186a30d522c045818d61234d2f3e4428b2f1b012be63778fa915f22f3c4138fa9016244ac4798d02a3af23cc88894411831340e1b18ddb11ce0fec6818aaea2572214597888b147a2c2c56a84e115e5)) (q (ReplayFast.packedGroup 6 0x9ec30885cd0dde015405883f310ce3a7c90885f31902127c25a84b1008a00d4209839c87e70bc40b6800d057e02fc011815f04f654b42e686ef00aa0d8c0588f4b07e6220400483a5083a011424f864e857f02fc011815f01f209eca9685cd0dde01541b180b110ea21ac4388879169e165418e831f0366060c15f844702c2193c004849f096a0e9402244478302060c0b68023110a0fcc00483a5083a12d4a84829391ee0a4a20ec8850c22173405885eb008a127c2fa80b9277e1dbc22387cb2b850fce30885cd0162029416185f5093e12d402242bf969e06040c1816d10f221c443588750b9a02c444282bf05460544161844d089223dc425884320e61e642f542a382da0a8a15fcb4f02da21e4438886b10ea17340588161054700241d2869b0aba159480d87a10bd502fe13d8363017e21e45a7831d035e54ba05fc15f04f618441b182a3098a0fcc15f81610d363e8405f80c90e1617e215fc3f3098a09ec0af861106c60afc06b85f900fa21b4433846b004e09b413381af0892160c0a880fb083a1a6a15fc3f3098a09ec0af82a301f254b433c861100aa0d8c052869b1f42155c2b280b909c60c942438027057e04ac75e848d2e79121e1b19293064a057c13d802104da510c1338c810892215c243841d874a57121f9c4c504f6057c151952d0c221bbc02a83631d16193cb5e85f50be6029418f831d2a5e219c03e80b9032a099c13a81bb04da3204274948108920e9423d83f311121074b1f8a3d1b2e27f436e96de898b09ec0af82a301f21844377805506c6221424f84b5095a12c426284d302c6009c28385f70e1640fc2354507816e174c0d7832489a722142e683630162160c75e804509a6029401a8413089a112416388f689a7035c2fb807d2bb611aa262c3630d3617b40b0815101ae1134224807d1f9223da15fd387037d0a8e15f8163004e05840af80f904f6184402a8363110a0a8c47b84c50d061a6c47384b107f6141c136844a898b1844745864f096a13143b786e725d10a8e0b0815f04f61734377805506c602c43a8875d059a0a8c22584d30d3600d43278413093e0112269c6110962193c283827516f10a8e16687510dde09ec3988889148628340af816102c6184402a83630162211421b883d0546193c341869b0aba141c133879b1bb64bcc17784d28a0f0c9423580b70bf1134e1cf839d10ce127664085f8854720f43ae87510b9a127c2588045006a3d9411981e505450afe07c827b0c220d8c442849d095a12c4269858301b60374052807d006a009c15f81af0892114c937884511ed1276398815f01f209ec30886ef00aa0d8c4428889148628ec5068b6f093a3a2cb5e85f50be6023c18f831d2a5e21a4433807d04ce09d40dd826d19021dbc2248453074a0fec41e83310f320b94979449d86c61a0c22dc23d18d2111e226884f089108f644288f72079057e13d8611110a164c0af823d179a111c24e81792d1a116cb5e449d84f6184407c815f047a2f3422387df06c612742c18507006a15443788e8a8aa30d8c0af823d179a09ec30880f9088e1f7c24e85830a0e00d486d952d0aa21bc6341845b058e449a2a8c7df179a164c1b185f3063e54bc433960724c5141e2c986112a5a1a4c74585f32a5e219c283449d84f6184407c815f047a2f3422387df2a5a1734377805506c602c4006816d05e23af4673849d09c615442f586c50e5e1bc23efc0a50d2a17d2397c8b10ae2156491146f18aea00d4ab882c71092114a2f5d481111228ec5b78a43141a28f402092f28aa3164c45a8b9521b6553401a8571279d111e13d86110b9a1bbc02a83630162221424f84b5095a05e4a9485831d7a01145ca8446847b057c07c888504f618442e686ef00aa0d8c0588025047a23dc22d9659079e154424f84b5095a01142c181791d79160e06585d301ad154601185930bea17cc46a93d510ce4cb211ec02504f6164c3088363110a5a342b9823d079e0bbc5ca90db088e5534271853b2ebd08f602a827b0b262214b46823d088718448d684b5145a4b44aa9423d8ae62214b46827b0c221734377805506c602c411e80d70886138c24f84ad1b920112221c02327aa09ec0528573110a5a342c986ef00aa0d8c23d84890a7a14bc29d84972a52174cab886512902365c94988890642598c51e81950fe627f436e96fc847b15cc442968d0b2618442e680b1047a011424f84eb09c602e4297853b216217e211ec02500461fa4b81849713661bf2022d481111228f451d8b6f008a0b945b38ddb081201049078551000300047dd404595662ac49888a768083265c1728b671bb6102470a91dd241e15447dd802d008a01044b989e31cda0e1c12a90a482bf03e4442827b0dde01541b1816302c2057cb46823d0b0612d425684b12a5200d416384430192032c75e94811112290c50685eb0ae63ecc29e957110ae423c97945eb979a009c0d7831c888709ec256952906c654140b0827b096200d416384ad2a522214b46823d02c6164c308805506c615cc2f584430d0617dc05f8fb30a5e14ecb1a4443863e110c65d8ec28bd712c401a82c7095a54a42c9886910ce1c2c2f5970314b2110c9ad824d0c99160eb46823d02c2164c30883630b060b1c378857309d6138c05f80c90a7a17e442e84430e151bc60b185930c2254b41b18bcd0d02) (ReplayFast.packedGroup 6 0x114e43988711a2d111e3d987b11a7910beb3a8a24883b047c03f83792cb10fd6584913915310fce7d595eb15150f8e45a858d17310e8e19685de85a721fc0448fa905a634da19acc6108062b0a169c2d310fe2b92169c3f307460b4c6448b07243a299a169c335067a02641f983e30746160416e82d310fa5fbcac88b0111921a84ae389e32d3d0fce43e8b0287c7022416985f1066a0e8c2c082fb10fe3ea41f1921d25850f8e43e8b03160e32241d1c08915e50cd60448af310fa2a6419a9039011221fc9344357989e064a19ac08910fe3ea41ab833511c50d5e1698b0a866b022443f8fa9066a0f3c9ab4335866a1fcc1b2921b0c2a17fc47a887d10ce21b443495e1063a01741ab83a319321e8c61e93390f310e8e1b2921b0c2a2b521abd2dd19323afa19ac3650ece23d443688692e065f3c5e680272dba31ac22642d3812621fc0448fa910fa0b4c23143259e162b92188c90912990b4e19288f10126022443f887d10ce21a418887f3211a52f47df833529ca0f5402894f125fa104c60c909305a6048c58384530ff20dc46908ae8866b21fc044917a864b23c41fd84090da22aba188c87f01120c42190c33904ba263478841659412310c9a98f3d170104d615294a30895022643e801110ce21b443588692fde18540b2842f026a0afc1909591011219542e185c50916020c00780271dc608e40d7851b2afd022643f8ae510fa022409a8ac310da3314533809910fa0044bf7808910da04d466288670c2a059421782bf2b220c845cb8b0b0806571c66c83350fe6262c1f98c430a850c86433887f10fa004430a8165085e04d415f808910da21a43b68369115223ec192950128de389c7718da92db206d41fa8269064221045be85c12c510c9643e80110c2a1db409a8369115202244338165085e0afc47d886b0b8617142458083001e009c7718d871ca6417a15fc66d10b24a2c2d4413590fa004430a842f02ca0afc0498134857f21f400897ef2b2221f443f801101120afc54c876d07462c2c561887f15ca4e7453342bf811221f400897ef06ae195433682bf064a591452d93ed0e822c1a192c87d00220d5ca3781650cda040c557823b10ce21a410983250fe6521431a8d3b24bd0d5e43e80110c2a10bc0b297ef07c6564409ad48710fa0044433813506ad0f8e435887d002218542e285c301120594433886d0126040c55783f3290a03d4afc8be8811321f40088615085e0594bf7886710da21ac044841d088e040c55794a308b617141f18b9921221d9c71f445b82ca21f40088615085e10742238103155e528c4368b950516104c01a83fb10d251bc60f9236888f022443e80112fde2324ac8442f90d619ac4d2441d811221f400897ef0c2a0d9490d959082cb21f40088615083a0594217844682cb21f420e8165243a3c820b2c41d0ece21f4008861510ce2ebc010802510da111c16688f524f2005c0818aaf29462e540b2945f006a15c483c885a888f21f4790442f86ca486a20ec87d00ae0044bf7959087e721f4008886710da21ac434943504263194aa280ef1732049421743e390fe21f4008886710d621a41f180250a0a50a44ab8dc529d23d7c2b0853d178e4804510804a87c721fc43e886710da21ac43496730826105401a92230a165ce209ac3df10ce21b4435945d02690f8602b86e286af4f64013432590ce21b4434879f0f423b8c9a5891529090afe54d8d39158a2a0c53a8b1485470f3c161427b901e39ba0c3c65503563bc40d981870302060c33c827b1112370451e87a325ba310c0af854284f70034398948104f64b7445e8a5318ea0afc1518e72857f3bc47d482a9176a239a151c58b08850a4e0c3818306ae2a5a13dd4770ea2203c8a78867211108f61a2900682bf22cc9788531152d03e6b748cda81931d6435e8a3e817f1afc36093f681730d8447440b7879e4d3a022c27b2a5a1bbc07c815f008a0ea405c8045179a0154377827b2a5a03e40af83cf07c602dc24b86790c221cc405f85730fd21accb8184e30a821ae42588516817f03e413d861100aa1bbca96815f008a2f341e780b7092e322ca8c40b98be2311c58540b78752173405880b72a2a222451e8c43155a0ea42f88889188e28f451d8aff15c22c545b7857b18ae010205bc611016e12d43a8844310ea41cc3f98bc1014a312c2fa40b78be252044448a3d188623045568aff15c22c7458a82e50af63ed2022c27b06c6011405b84ad019102de1b1804508d60c9415f80bf04f618442fc80b9016e0326a94831c816f1224272852d0b2d011615f80bf004a03e413d86110dde01541b18885008a06fc5038497016e12b435c84792e0614b42998ce509ca222451d8b6f01921c2c949831f0bf2582c16d808f155e0ccc58181d1150d03260648292816f54a41f04045832a0afc05f827b2a5a03e40af85cd0dde01541b180b1001a06cc0c18181030e0fcc151841d016e127c25880450d3610540a5839c816f52043418611110a02dc2fc8867088e08f43b7845b0ae6579a11ec4e909c603242b9823c888f222451e89fd08f614f4297879f1b2e1b748a640b7816e02e422d93be883b184425a88812aa6406c052869a85470bc405f802302be09ec30885cd0dde01541b180b10e164a4c1518161014a035a1f9c2f106c60c7c0c3818303660afc05f802302be)))) (q (q (q (ReplayFast.packedGroup 6 0x38d2239c47300f51cbe2c58dd08de300945f246ef85ae32c2373c6b718b51b4617890c28c9f003c2e246398d7a17b22fcc08121c6503403d45ed90321e822f5c8f106e917764678f1b16d516ee9f896668b2f49bcb4e459594ce2b9404c8e168b07172c2e38e5b2ba201ea067c0cf1c891546040836728da4c0a28dc6bf29f50b3664e88df1cb60b34059451781020d9c0dc8a1c82f3126c0bc4507893214fc29b82112179138e35a82d31bf5134e2e980d4899f408c2e444cb8106225cae08026891321d4a5a807a890f06e43b290bc88ef22ac5cf446b8eba42f2217c4990d6e29fc7fc4377829e348a1b8c6170b950c9e39c83270ff2575447143278e721fe41bb8d79064e28545098a55144a22f48b9882c864f1ce41b88bff027a2d643fc8f6b2c9a10bc5298a0b18ea35141938888885f22fc45e811504aa147449143778e720dc43fc89cb11c624b409e911e86e31aa43fc8f1f18be0a142178bfc84cb1fcc838908c839f1ae435d80ca833b4b2482741798fb61bf20a2c19d078e3972068c1ab034d02ee535860515d10226534860515cd019608a90c680b7163445a802f01ea01940c8800d039e016c177891b02a20534b288a1b2c9e194c9f286550cda19ac1eb8477236e464443d85bd04ce0b4c23585f5066e2c2c0a28b0880b7073c0c8800d01ea163445a805b0cda426450d8fff0a0259ac244949d0fc2237202dc1cf00b60644006806501ea00bc45a80d101761a0c0a8891b10ee02242ee87192e16238c47781e30e9e308a05dc8b5005e03d40e780d102f2022402d806503220034018858d1436194c9f286550cde38ec23b8d1101762c2c132861902d6054c1fd88e52b4e1fcc846874f1e9d099696e858d0b8e017456188c5153102ee05586190176229447d910b1e4105e62c6954d27ca5332068c1cf00b601940c8800d01ea00bc2c688b511f20344aa68a1b2c9e4f9432a866b2c0a0dc4436954f11020fec17c8179090e0e9476d826506ed121e0e780d100ca016c07a858d116a00bcaa693e5143619541b8888102f20be4335954f07f65814b2788f904de09dc1bbc855166257ccb018dc121090dc6017954d185237ac04780a50bfe0dc49418a3d1476310c5b78207154a33ecb7c437196522b3455195971c3d073e0c8858d116a41dc28686c3213251bc11d96b904ee474a068c05b00ca064400680f5005e163445a96051612034448d81512ca2286c9f286551616051696e82071b82294c3988c7511160aa47a9915715010346032805b161258140c880f50062163445a82db01a21a0c5858ac31436194c32a8e3b040e294c63a888b0bfe2a642e3840300ba132a068c8e30e325c2c3f980c790da21dc2578f7480b70644006806501ea22d420a8fe306ee034450d86550cda031c0b0805b0bfe18540a295f516110516585820714a631d44458b08818f10547f188b501ea034450d866b2b26593c1328377006216343298e3b07a20644006802f123621b443b8153089202ec02d8609185502ee06380bb0b8d03461bb84151fc6064400680f50b1a22d40a281cf21323ffc28085c90b861224a519593004209949bd80d10891073e45a8191001a0ddc0a2841501ea00bc48d886d10ee3f8c032858d0caa19b4a37866f0cd618d412783d12b2609ac13293c508920dc40e791f71c1e43a21b8c5bb113e11e447b94fb099e132417c8856839f0514224814f0d0600bc0e7837111ee1d446364371a4a223d430141cf866e16340e7837121d1073e6cb841f0b1a23dc41390e919c255f496e839316262c6c55181cf15150e4ea408dc086ef10540c880f50b1a22d42869099285251bc11d9592840f4b7445e4191832222d407a82072c9e08ec50d8b89230e1054654902306ee21a49a5879886ef03d41038a1b0cda22d45c4964f230e10541bb88f9032208ec654826f20461634329806510f61af43c7817910aa56421bbc0f5040e286c33688b52c9e2e248c38415032208ec65483d7029a19542c6808921d6599c02e8b0b158643fc54c420783222e242c688b502a2053c31c8377213106465c480f50062163445a88eb02a2433c6578191040e022443d42078b1a22d45c4803111d6054431c90990a22008c07a8caf2a6a25ac34185c90b8617fc10383a900ca03d47f189f701022c2c96e88bf14a631d49419422840f185c9d6406581ea00c42c688b5090e081c0328b89098a461c867886928de593c84c814f06ee14446578533030659221bbc8b501ea0e848c385051d4a2f8c0134065916a0ddc0328b7d072608eca37437789261ae40068487040e03d401788b512360bbc1bb84892c9d0dde45a92891f0e0dda244c00d005e163445a946f048e42642e491d30a02527409294a307f1121e07a802f0b1a22d40449233090e51bcb27909902a212242e484c50a0214340138247024a474a262d23309ba32ba244c58d116a124c26e9534890f022407a858d116a121c2498b8909ba59448c344878b1a22d4044923301ea121c8c3887705de4a243b1837786ee1bec13b904c890f16340a88761090d081e45a80f502a2593c2c68489040e121c0bc8151116a03d4b2784892bc6081e45a80f502a2593c0a6858d040e59442498065171206c4b33448981ea054450d88b52c9e16342e08d61090f00c494494250d7223aa22dc8b11b0e4bb411d96ab2321) (ReplayFast.packedGroup 6 0xb7419f85d6808f2b9454081471616009412785ff110a2cbc06d894716023d4c00a818715322cb40b38af30b02011c58292dd0d4606440d48215160e42cc39f847b22ea4ad417f82fd0869085635180151286028456183c11ab25efc52941a9928e4b745828025160200540d482cb128e2c045818735160a0c045048a3d11120cdc4af81c713ea4dba0d4cb030e6a1a8c58390b308f645d495a82fd1add064658286a315021cc43b58759160e2c0c5d983011412289451e8dbf2b9a2ff4a34849f04fa0ad4695935d12ed011e0a385ff110a2cbc06d894708da059c01288851ea6005459785ff0322503c8ab804709d506460a385ff110a2cbc06d89471ea6005410a807b032206a210ac5ff110a2cbc06d8dad0bfe22147a98015165e036c0a38215035201d410f41a9804200940d486c52de228d4771827121663e6c88487210439087e2ff8885165e036c2e24215928e00549dc848b23ea064601086c504725bc42f68ee32b21059e01280db110a3d4c00a8b2f0bfe1634741816703223e8478e41918bfe22145978f5301b600947418167028e16345858947030e2a64a74850d042a564416587cd217201d40d4953d2ae2421c0c883f0842b2214741858d002a17fc2e2805d00ea06a40ee821d05924db456141678b1a059ca7485111c7611bc8ab4167802a4ee47d082150c91051e2ff8885165e036c7a98015028e163474188ad2c1e16a4245807502ce0854a748fa10c91059e4568021004a2dac362823920be235c7108e2704f6210497f414795ca2bcc0a38ac302ce22bc10cd275155d059e44281871532051c56183510bfe2cbc06d894716023d4c10c81671609086601080251ace2dac1d48269293a2a5c753807b182a1714245807482cf061c54c835115ca2bcc2c086a302ce2c1c5a48bf51479059e01287e111ba3ea4a4e87c4828f2b9457980db0042586c1f38b071ace37dc58240db910a2cbc7a980db06da051c33690a8828f2b945618655030e2a6458584030b9e38a206dc655110a3d4c00a818715322b9459785ff047a036ca378e5b004e2bcc58584950a6e160427687310eca1dac3ac8b01160e2c0c3508dcb0f6a22f49ee8a5305fe5de206dc0db0bfe22145978f53030e2a64164814702ce2c0c10c8e8315ca2bcc6448b068433005417b80330a69059e58382c9004a00543ac895b2c1a421c10f90b31602099c0d48275038e11ec24585c105ba0cfc61780d9006a023c259833309d6262c2a9855913fa1e6c6a8414781b622147a980150bfe1dac0a389430141051e06d88851ea61dacbca8b01002a26b413a8267032a1dd40e382c90bfe2cbc0c38a9916061a8439a814716161bc40b3847b0b821b7406c89fb067e023cbb1416796062c0400a91572772127c25f8c95141227f45e88b7d25b9051e7d288f32e4a209206dc5ff110a2cbc7a9823d002a061c54c8ac306a246ec02e85b90b8211dc10c80db02ce050c0a3826d0ed626b48ab81b704ce06a41398b01073a2ef47538aaf095e0eac5818735227109b60188025160e42cc2ba87310eca1d64272888916022c0c24f90d3148508664428f53002a17fc597823d2376170423b802500ba061c54c8ae515860d4432a85e1135a2c1c85987310eca1d64741888916022c0c5798c810de228f452186a10b0228344f1821905b63a9c13789a304d9086611182190eb2071c6498b02935b1dac16582228bc3023c442818715320d445728f53165e06540db826704ea09cc58089ad1616292464085e106160b6c1368ea68bc32924579858112fe26046648a3d16922c1c3b591571f5217824d6c3510782326c6974477910a061c54c8ac306a2195459785ff1cb6009c58585370782363c623423d80fe048c7804187910a3d4c59785ff030e2a0400a836700aa26b42a8418783d622145978f53010217fc7db80451de2061c98193910b9621d4438807b0b1e11ec24c849516021d0c11e8b0b233a237419187a3032a0aa45d386e0847b2c043a181eb1de20aa451e89fd047a065499c86e10f462e7c96e423d94762dbc51e8997064655e41d496cb2e622abc0e382e52965061e4428f53008a2cbc04085ff1f6e08f45a185c710ea11cc03d8b0b030e2c040d989b90645061e32a81eb1de21d0c6e58c47160e0ea40c38322847b19544428f53008a2b0c0f58ef1165e02042ff8fb708f6126424a848b16021d0c11e8b0b233a16a472d832328b6099c0ca8cf50d3e1a8c23b8b04847b2c043a181eb0552372c6238dc1047a28f458383a90f464b7455789fd064622cc0ca93390dba411c34f8b0304f62e7a4d9c01506ce26b68658b7a92af36e44444943896615c4275491b8e8606846064147827e051c06d426d915e0e9210fc21f04da088248ac3c326ee3c1a484c8d91cd63062475c2d32715235647d891891931ff45ac48c58ece2f9a454c2d31aed229616983731c712176237885c90ff071c3f9940290fb28cc987485d896e3f1a427d21f1711212617791ec8747218c5ea8cc90745102e3a3840a868f0d1c5c84843a75a1722113d0731c0a2fc43a88815257d07de114822703ed20b630a887110de1d84a0947df8d06192c7d445618ac23b9a2aac49909d213b42aa93292342504a3c7c61906d617e23b7d1d30d35033e02980931c8a033c00b47418eca19dc3a047638eca3f9c4b6874198a6)) (q (ReplayFast.packedGroup 6 0x1e8c3da87b708f62c2c003960f08b22bcc1548a3d13be3ea45ee957a80df5adc5834013910a061c54c80471ea62cb459785ff00261154245858f00de058458085c700ba02ba003c86105c20b8c36e8007270502be0d0874306aa0aa40a38a3d10c20b8417189fd23aa1b7447f8529202901be4428b2f0026163c24585ff1e7e1e8c023818715321fa47718b012b022c12009c827008e22140c38a9915ca3d4c0588b2d165e17fc05781551a4a2c2c0c8806f0fd23b8c5808013160901be692853f20461e8c32a8355004201fc337811d15e616040378aaf076e230c529898312aa0c1c64b869f032a2c0424c924c80df07ac5c481a916021fbca0c806e835312643ae85c710ea21c437c8a33074906460c38c5882ab02bc32a8885030e2a6402383551ea62cbc2ff815505b62184753816116021d0c0d081910cee059c03d8bbd055211ec9914191808e22140c38a99160206843a1882706aa3d4c0588b0b188e370415483c9078e0f043df8a431252248c489897b123a44520b3c6751cb619b4457949d291628c20b0c4991b9e37b20aac0af104e011c442818715322b947a980b1165a2cbc2ff815502c22c140b38b0b00262c0424c8cfd1bd9004e351947913f6281449a8c130b0a004a0b3c3550cda2bcc2c081670b8e21d46f68b010d4624d451d915482cf11ec24c8b010e8606843518ca282c302bc0238885030e2a645728f53165e17fc0b08e5b0cda3e9406d8af3158601ec2c08bbd08f6126458087430342059c34f8ca282cf2bcca6d821882c302bc0238885030e2a647a98b2d165e17fc585816700f601bc58084991a363fda037c037104e0d540588161002706843a1835506160c1c08883c7078201bc49c893d239a25e448f890b00261efc0f88c8f0db5059e1aa86c51bda2c040d08161060e325c1d48aaf28323a6c978811d0c7e477a0b0c981147a45520aac885030e2a640238f53165e017403f807502aa051c58040db8cea396c33688ab04722a5a057c8851ea62cbc05780db00e9055635d968481b722147a98b2f00fe01740238187153217fc16e80db028e5a14580414786aa246a06dc35503d61a7c43a86bb0d822c04a4081a112ad02be44281871532011c1aa8b2f0bfe172c060847b093212545808743034202bc43086a10d462c0c5828751055228f451d89fd13022dbc37091770f460ea41da804703d62b945818b050ea2203c413818715320d540818e6323ba2abca478b8924ee090c45983fb03c61e5c145940f0e5102be0238885030e2a641aa8b2f0bfe172c24c8b0108f606843a186dd1402290c8aa40478bfe22145978f53150202bc24a8047004e01fc08b8ac316ba524a060c8750b8902be57285ff110a2cbc54080db128e2c040578b05008e3d4c00a81871532172c03f802701aa2c1c0608ac306a22d2451e8c43294e2c2cb078df715e503062ff8885165e2a0406d894716023d4c00a80470b9601fc01380d5160e1cfc0578b05030e2a6459680c116160c0451e833f169103563b5857309d903064428b2f1502036c2ff960f0b8621c44428b2f18924b6c057c5ff110a2cbc54080db1ea600540578b0b01820354b0785c323421dac34c40d595ca17fc4428b2f1502036c4a38b0101822c0c35080af161622ac023818715323d4c23d84950916009c03f83290b8a21d42bb807b022e2b0c1a8814701aa1dac5838b4928ca28f455789fd293a357ca3941478312059c3d18b9e822f0db457140d595ca22147a980af16162cbc0238495004e0ca457985ff1502036c4a38b01018222ac00a818715322b0c1a880d50f922374a4e9453155d035623d8b030d421cd45839109169200cc51e82d513fa55bc10e40c1910a2cbc0578b0b008e17fc54080db030e3d4c3ac86bd01821254013807f06521714435807b03ba1c9c3f9926881831af43ac88ab002a172c2e184ed00fe01ec0138d6716d6077429692f111ae26641f78441043902be0238ae50bfe22145978a8101b6251c5808f53002a061c54c80af0b96017403f802701aa045c0a38b030eb213b42b485730a7214b458392f10f6a1cfc55780c1005208845129052828f251c5808015110a1a840aa93b90ada13fc74185411eaa2bcc3d185630b022f1c0a341558d421bfc0068015110a12fc8ab8f550ed63a0c9e59797160e2bcc97887b50b02051e75391b31e75045e00685cb00ba251c5808015110a071c0ee81db16061cd416e833f018248645618117097e00d48ab816123f2080c22483a907e9045e00a856d24ca3d5206ac07b0b85030619b836d15860b7490c40af808e17fc4428b2f1502036c4a38b01030e2a647a98495004e01fc0a38191002a02bc06a917102aa045c5618aaf0052269c6a140af917202bc0aa81630182045c561974b06a2371c5838aaf12be00a41528c90815f3c04a9f80af06da04ac0a68c3b07e1064603f8190828f22147a98b2f008e1254013807f020211ec57285ff1502036c4a38b01030e2a640a3819180f617120a3c1c702da077458187350d420b7419f81670f821efc69e8d6510ca24cc4c98a0d0666174464a40478bfe22145978ae51502036c4a38f53002a061c54c8b2d028e2c2c023886f10e221cc2e285c308f6122c03a819111622a520c8c24f16022a044428b0525ba1a8c0b391b11d0606445794167838e0774581873528e6) (ReplayFast.packedGroup 6 0x3fa490e9563052348746c58a6685170cf4b678409240a4464912427d8b3e209c81c81930c7a0554471427b823e05aa139c9d112fe3fba137ceef259d09b616987f319a64232134d1cd0db909961b7823d85a6185465242219126422210fc2d30dda0a441ab42198a1e1e6a10bc2972f390856897844c84073bc487941f185e24cf20d4c7db2f2505560aa8fa905362abc03c81a9160e412c58241a982aa01e402f8fa900220a6c5d18aaf054e23d41698c4d0205055602f82d3271622e4627807904322c0203cc2d30d063ea445880790b1a085c16b86ef0d6e0554924899910f62abc28295290eb6040a03cc05f1f52004414d8aaf00f22a3c08182d31cf901e67d4829b155e004435e82d3035207c403c87490dee064cb73929904ca2d9a0f8cfa905362abc0d48a99160e004435e82d311722c04b3795670eae29344ca8b6704061fcc0f8872684073ea4008875705362abc1db86bd05a62d9c10187f31c0d06a6583868300be3ea414d8aaf117206a4a948f1916021ed410a83a9179a22fc2828a4d132a087c8df864a843f1a0c02f8fa9117206a4a948f19042a2f3400886bd05362abc84791128353004435e829b116206a460d933105ae1d249e386f4842f2c0410b8aaf1f5222c402f82d311721a0c2c6821f0d7a21ec47582212a521434998866b0812307c68c42219602017c10b821f1d0a59ba10fcaaf1f52017c1698683160639a43998b0717ce297210bcfa900be0b4c341829b0512163411d821716061ccc9c58b06842f22c435e92850a1a17b42ec821684332c1c3998b030f6a3ea402f8683160a01345408219155e22d414d858d043e2a6449b89fb1402284452a910f2b0a22f210fc36522ce2a8210ccb070e662c0c7d4804d1172040c02c915d00bd085602f88b90d0608545808b070e662c0c02f804d07d908560088a8f05360d9435e81a92a520c7494681ab07d906a694b9330830f25bc5ac405f80be3ea208bc06300d62dda02fc11715860b4c45c88fb00be2abc0c3876903522e8c54c820513164e6c5b381c70fe6453ca8e88ef160906a608b88b911f6061c3b4805f155e004445281a9153208144c585948353061c008819185a63b320c3c05f155e0b9456183ff022e22e447d8a8102062e8c0088b031c9e23944c58c43132e26142c683ff0d063c9202fc2d31586045c45c88fb0536061c2c688b503222c0c3a78ba315320b740d488a500be01320d4ca99022e22e447d874f15860b4c54081a92482138a0d4c40318722c020c8cac308060b4c08b88b911f60a6cb6a81878b1a016c45a86830512521487580250f9a4ffca35859108b65aac32a8a99230e34bc1fd8a53131a352c87f808f1be5045e16981171f52061c0c88aae830f0df47968ac3030e06a45828fa9022e0b4c10a8a811c962a6419c82050432262c0088e970b2908560c381a9160a2b0c1d88fa9022e0b4c1a082191606262472782a51316085442a421986fa22c435e914f1c92071c8418ff10c46262c10ac7a327c506a67d48187022e0b4c0d48a9911422e8c30a801083532b0c20181a9030e045c16982fb2156447c58188a3190a0dd20d4cac31f5206a455783ff030e0b4c3b881171152004415386b517de308447287f325c6132427e41a99f520b4c6bb829a830f06a40c38ac315ca2abc6bd90392676294c4c690631e15080e7d488b10d0647020f8d7af1c26420c13241a9822e0b4c7d4819197d60a6a0c3c11705a61e8c58387a70f6a2c1458086b71146228437b86f505a63ea472b8011062a130cb52415585a60a6c2c685911bfd045e08b876711721d547d49591189e0a6a08bc6831f521d5473440e393760dcc78540d9868a2b2a06bc3e51f9a52f47d282ef015e035cabd8e5b04763b7cb8884331a0e340206bc2ef1f9a1f3c5b587d51f1e020c6c48433248a4ce497c40af915616343368d6701de465c07183e280df3f342c5860d0bba52f4455806f2af60f5472d86750cda036c11d80af171201d42e9839f086e10cc06b40af8c1a162c24584ad0d8602bc86691c90ede5f8c272406f8c1a01bc55740af896e39ea037c37d00de040c1b68015015e2dac0aa80db022e1b0c03a85d301b105566b39153181d045e455867501b6472408b90cd01b2122c2e9411780ea12b494d40af80fe045a037c8ab0cda2d747cf8d670a0a303a023ce05110212d434a8a2a807f0f9402488dc802752f445586b70f9e1fec37a849b0926303c7108b9f02fe099c72d40078bfe22145978f5315ca004c58380071602126401f858307662bcc03f8c531fb23224581403f910a2cbc0038b0100262c1c02381eb2a2a061c54c83551ea617fc58582dd093200fc03f805d111228f44c0830b032a01bc59b88750aee1be437d874b23562c0ca318b0480df19542dc8dc11a363b1a01fc889147a310c2e585c70caa21d4438858d00f637046ec87a3160a0a4c37d400780262c1c02381eb2a2a22140c38a9906aa2cbc2ff81a100de001c0578b0b0f6a372c0a386e10caa017401f40af808e07ac0c3966f15ca22140c38a99008e0d5436482a9147a001c59785ff028e01742d48af321ee1a7c0098b0703d601bcb608ae5110a2cbc2ff85a915e63ea477f97a90fe601ec97e8894800f004c583804703d6061c3648885165e2a641aa806f0342545459685ff10c2218c75386db0dba))) (q (q (ReplayFast.packedGroup 6 0x1f648a383ed0c2e17fc6ab95e30f4621ec9628431083a12cc257837f185640d40728b8902ea067432a8123086a0fec57792bd2bea222a21ac69702a510b63a586b5194205f43f4837307ea12643ec914707da578c4338245258a10742168431095e40d40ce866f116d10c60be874b0932343c35a8ca125c64fe441c8f04885b219c43988b507de53ec81a80eb2cce05341ce441d978252821f7d03b0a250dce0929023033905f63a586b507ea504c30b86151aae12646878ca102fa451c3f483730366060c0c0818513c20de4a3b966f0802219c45a83ef17621a5c073839d0242054a200c3f10b92408c8c743f1a1221f5c1d243838d063ea445a946f1b6d0dce3a586b5194205f43e387e9228e1f641fa94130c2e18542ff8d570f46126480891a7010625f42e48655204604741c1886723022bbc1b98a532ca50e0e0be874b0d6a0fd46ab94130c2a185c24c9011234e32843f480830b92408c18f837b023a25f43e387d92bc6091467b887b2cce22dc0568415158109166a6824682fb1d2c35a83f51aae504c30a8ca102fa314c24c95e31cb6172404183f30f9e1f8c30b80170186343c0ca8245153223f428a8ea707e109160418379206a0614519811f0fae424472d841d118e0e9435885110fbe5c6a0bec74b0d6a0fd4a098617002e030c30a8d570932578c6878ca10802469c0d9842d18b61f4447b80830b92408c091811d063e599c218817d07060dec12280ac8863546ca73844f06f5030e1fa84990e961ad465080c329f6154cbcb442d8e96126468781b307ea578c35a8ca128ae5f1c2e48b8329f6003a200c74b0d6a0fd4a098617002e1264af18d0f1942399c8088a33001a06140be94572f8e210a0bec74b0d6a0fd4a098615093232840be84010e4e1ca443384b3211110063c2881910f65e5c38e84e687eb21ac96484992bc61d2c6878f911cce4dfca0043f180ba57941858007174a3eb21f7ce650d6a1d2c5db814928020a841fd87f30e5612bc25a84991a1e065465087a310f6504c3c2861710421f648a387e9106e20ec1bf83ef07e21f7c47643f1825202cc5618b0b15320b7417943ef9d7a003c267929287db1aec95543e780f6170c2e284952dd50f8e03d864e815f31dc33680af17121902063c2cf101e4c346c480c704ad0f1ea9489ce8673197419c421f802e0b4c3b08a39105a185424c821f0aaa13a41ba858b095a3904a9543b594a217ac48c40af8cda02bc4688db287671da4452437398ea222c9418d891f190d5e35e8cda82c3185c0b04347ab5a5f5219cc9e714a64fca096ca47122e28ec5b78401025a109219ac35b0e7a07444448b7125510ca60e79524863306f485e431585ba457a180c02d12f50bfe2e4805d13350bf61b68f1285ef28ec5b78a3d1fe2072402042f18892212c226428780720b4c143887510e221e456a8d1121fa376c55797a90e310a1e01c8ad515860a1c153c155198d0a1e45c82d30eda228447d9061066e2b0c17d828705520a9c6cd92dd20b90a9e45c82d30eda228447d8287109a2e2415383fb1126106416a8c2721f50b5e0db90bc85ab00d434d85f718fe45a42e285c71b763612154c84d17120b4c3b688a111f6128c45990eb054e5db44498419006a5214162824105521db416994612332087442b84cd09b22eac2e342a9ad5a36143b7973d0bed0a9e2c590e50b8a171c8b2853b0cfe04745cd429d9166516214bc40319550a4e79e915112590a4615889ae8117022c2e941e783424e9204bc2dd0806025a0f2c1e503ce0a7414f8f9884fb5e34a0c4273a3be0e92102ce9d14d9072e01d810501c105a603484e082cb05546ed405991d2302424b8bcc8073167c16988b900722c1c0b2876100b22a640c9910114ce2e8416e833d26da2b0c10f827d1dc217fc68a8155214e09cc664959c80b30594169876100722c1c2cf88b900b2360c0dc836911d223ec5e68efb04f9059601c88b92b2200e45838b010f6a167c0b293d302d2183c68a861b14ce05546fc959c82d30594579857b0b3e4f4c01c8b07160222e40b4815508622a040e58a9d1b2505a601c88b904dd059601c88b904de167c14d815526ad00e63b38205180a183ca678ac30b3e100c1488a99151e4b7c1b4801116062a04ae38af327a60a4c430803902ca2c0481988e482cb167c3648737191a33641c49065088a202424f8165192900e614982e5155e1d9c1028c0505222a641b4859f151e2c0c69694cf15860b4c01c8d41187e336466d83d90fe63dfc5a7403985260b9455788b90b3e1d9c102829115322a3c0088679180a0da4a678ac308065f3cb8192ed004e05a401c95a682d334b460286f50dee12340d9831901d659dc22981688527167c3b3820505222a64547801115e615ec9e98c0506d22a045818d2d14ce533c561840305a623941a389851316310c4f18543262e1a7c35082ef11661e8c43d8b012c5659da148c767040a533c56184030b3e0b4c17d936d19562e84bda842d2b8d08162cf820500224f4c1698291243a333cbda8ac306d62a0454f8a9885230814572859f00224f4c0aa87671bae429c1698be725850816572820515e60a44ab0921d06690a461488ac3040a524a148c59f040a2bcc853815515ca1d9c169921d17ce2e8491d89d119920a42102c59f214e0554572829b151e2abc54c820513b6) (ReplayFast.packedGroup 6 0x52491882111a221af46ff959084233b8c3cd88930a1e4a8429885c8838b22cc1698085072e057c68886bd1eae5aac579807b1bfe03ac02583fb297a07149c58c612899071672182a90cfd057e45982d321d6162c2c68fa92f5102be9188220810b22cc16980af0532021487586c5048650640af82d5152e4bc425195e91e620094297852d2b6e3abc049925510463f6c10881c50e4250fa108c2d313e607743ab8bad02ea185410842d5810a506412186c511660b4c8758b8b05aa56dc1e98899170a3b8c40c959085ab021405782430d8a00344598893269642220afc2432046057a042c0af11660b4c23b80851eae1b0c1ca82d5083248c43d0846f0a121a6ca6642d5815e3f2a042c3fb010a0b4c03d92850d7a024caf6408588ee224c169807b17120a6405783fb11662c2c04283f90c16106416a43f980f2239a042cb8900f601d42eb96670de205341fc808488ef11dca5e95b711660b4c7ab86c30a120e543d0879f0bda20442cd959088ef52f403d82d309ba4a1435e938b2b210e2e03d82a9015a1864aac85d68553182c428429991660b4c1778f5705320f3caf09419009e3a5214cc8b305a60fec14c887500f650641ec8c1f23250a6645982d305de3d5c8758cdb1c023a54b33814d053248c4154823b07164a1a154c8b323221e6ca2a92ec853322cc3ca919125da14c429785c8815f22cc169858d00b643ac154841b015e0a648c892ed0a0a50a2154c58d116656dc860850b0cd651bc32994a3047611dc1d28877246d02be45982d30b1a43ac02d83fb1126106c91885e11a52194428692850bae1af445982d30b1a43ac057805b0d3a182c15445e191660b4c2c690eb015e2c2ca3793ff250a2e1c35e90231f4618d447381550c1631e42e982a985520dd45a243f982520fe22eec6150181175e03d861923e907160ba8e0b038a00846b341758d8a05d22e8c119023a390a2e7cd9725ba2c045828b0315021cdc31b45b9a5da5fa22d4ca5313ba4974572459d915e3ba460c45959dba009a2c8c6c30f1603ac1d24585960e2b0c5808a99160a446c540427384e60e7a2c1c2d30d8e34422b6c8970ab115a672d83e68abf3ae4a9d4279859609e22acc5c912ba126c379885889471b149c742f7a33e0b8c251404185ee4d9a000cc6f05ca00040204553912e1bacab445518c1242ea2a4c85f0da633722a1c0812c29144663b88cf0a2114e646e8511996608ec72d44ff85c6241a27ec8810e4913ae25a8cde897b220435e83fb2b6e206425e8eab0e4a071c3988b7289d31c3438886ab0949138e624886f138d133e1e782ef06460c7c1b081be82cf0f9478a40b58cee059a04ac157012a02d2266c7b907864382264c60123ce49b42d98527090234f448382e320b10f9e03d8dad07cd0b5e3b282d6897f01ec6d683e2896f056c63941ed878232ac16e81ec894716144f1447785423a62236ce15240a02440eb445b85ba4772229ca43141a445a226c241047632d401a84ff277a1672222c77b0efa1abc28e85491241110629c9414886f0b3c1b0844a88634cd4348405986c20162216c07b18aa0f8a20ec6a112c60ef2200c05507ef185c4d98550865306e41948bc282df05bc173832e87eb0d9c3b2971487df04448f9437f8eca1adc75943738d5a241a198c6010cc20d44685888b0a525ef451e420f813a0cc409e913282fb222c51d8bf31bde2e02069c36d00e2034a0bac2f52de5054627884b5169e17f2072c0391615030e3a586b519420fd46ab817d07da03948d580c3206a06740a883fb02e90546061874b0d6a32840be80e523560dcc3e387d10f9e12641fa94130c2a355c68788f702a1030e3a586b5194203943e383f5093253ec3c380c282a310041f69035033a048c0ba837f2e624b8426e40e582fa0fb424c8c090e961ad41fa94130c2e355caf18ca101ca515c0ce909102a240d45c187df2cb507ee1ce83a110ce09120a8c1510e961ad41fa94130c2e12640be8c091942578c0729457033a42441f694fb26f6030c1b98e5f0abe18ec1ce415182a20fec0be849918120fb43a586b51942578c0729457033a0fd4a0986172122355c96c80c3206a2e0c3ef88e6818705f43a584991a1e12bc06181fb0e5105460a8817d0e961ad465084992bc60394a2b819d07da0fd4433820f00465f1c81a88ad07de53ea107c74b0d6a0fd4a098617093205f46048ca12bc60394a2b819d212218546ab8d0f170602f41fb820e86ff1134104844e841f219c45b87df11ee192c5578f5d1d4636843018ac303f211320a8c74b0d6a0fd4a098617093205f46048ca12bc60394a2b819d2122355c0a88b830fbe4d5a0a8c17d0e961ad465084992bc60394a2b819d07da0fd4a0986151a1e5f1c1b99035023e236c06188fd041e082c22440e582fa1d2c35a83f51aae32843f48373085a0394436815106fe3ea420083a126ad100608e811903390dfe0a8874b0d6a328407283f510da10b40be87e906e6126460483ed1aae343caf190051b6e06743418f5d206a047c12384af11ce3ee417882cf089e07e441b872882a31d2c35a8ca101ca21b421687e9228e05f41f6849918120fd4a0986171aae578c68783fb02ea067481a84af29f60dfc5a6851302a236da1bfd5c5277a10020bac66f1f850396216874b0d6a32840be87e907ea504c30a84991812)) (q (ReplayFast.packedGroup 6 0x40e435e94c7071e50ea027c04f198e002c7998ac2809f01e4a87400b810a01e414d88b305a62e2c5b5814900160704027887b0b3a2d3c14d8fca809f2dac00581c1023a2e2c0498879009e1e241ce82a1023e039c01885650ac602ba073c78900f20a6c45988230ede039a08fc079009e2dac00581c1023a2e2c3c4839d07f60a6c6d5404f96d6002c0e0807929ca02145c5814901260a6c027811f167e2e2445988cb072a56dc28487a0823f013c5c48085171601e400581c129ca2dac08e811f0292024c14d88b3212e11bc3d08241072a27c40e1404f971202145c5807900160704a728b6b023a047c0a482d32a0e013a08fc2172a360e72027cb89095a21e4049807905360b4c08f812b08e2013a095c8790d3602ba08fc093171202145c58b6b029222cc28487a1072a013ea789766801702145c58b6b029201e40f48b890016013c019815e801707a403c829b11e22e2c04988b30f12047c3b7800b2ece039e43c8b60801701e414d809300a223c40f48b89023e1e24467808517162dac0a48b3f103600d4073839d028604ac00584af05a61d54bda923c823f21e401885650ac6206408f41e991e22e2c45981e90f12409a0f4c08517162dac0a488b305a621ec5a788f1012601e414d804f0066224c0e180eb0741052645988770b21013e4678b6b1716021403c88b305a60524120803501ce057c5c492850742013c668415f91e2024c14d81c32ece12ec0af41c3967e12bc0afc2d302bd052603c829b11e22e2c042809311660b4c844876f0f4211d423794c702920e74ada90a882930a6c1698149005e11c459f815fac221c920a4cc87212e047e59f80af85a617ccad886131a45021603c829b116600343628243010a2e2c5b58e9b283204740738421015d021645984a31e665d9203cc11f0fe60524042858d00f252f437140858292047c3f988b305a643ac0af80852d5649a2042c8b305a602148758210810b02140af88b305a63d5c1cd81c3254e2dac03cc149023e1fcc585807911c5070e45982d31eae0bbc0af848b0b92170c08c8e8882bf22cc16990eb023e02140af8f5705de08643c48787073a09dc8118b8b0442123c24980272b261fc40e18125177e204c41b883b106a17140f488a309a23b02110c5c90b860494744421985a622cc8758085023e057c108c21904222df210cc1491f5232ec08f41c59ada0cccaae8abe8293047c04288b305a6162c8758149038a03ac0af41c58b16182c14c415f916608820a4c21911660b4c2c590eb023e02140af8027055207140a4822197121e44942414985a622cc0af80271eae123c2818148838b22cc0258f570d86140cabb415f843222cc169858b21d6182c042823b02be170c72181c510ee2e2423496b882bf0b4c042858b0c16086411083dd04760094459815f230e2e245be867e82bf0b4c042858b0c16086411083dd0476009445990eb0722057c33f4221847622cc1cf839d10ee2e24b5c8b7d08de127210cc8b305a6162c875811f0f061e1c688928509160526256884e823f02144598f9900f6052411d821910ee2e2408f860b044201cc013829989163cfa039c53f00e508863cb8b510a063cfc013411f829208641cd8b8910ee0b4c0428f990422090411d807b116608843cb8b510a06142401380351e7e1864615869702a6048c08f85c8851322cc29c4221829208641cd838f171221dc16980851f320844120807b11660b5401a829908ce08842888b6b0d2e17241cb811f1856054a110c21917120a64233814904820b5401a8221073621dc16980851f32084403d88b3051217242e18619185609ec21a428984322e2414c84670292090416a8035073621dc16980851f32084411d807b116614fc14480270c32048c6158434872f1864917429982921e3410c829917110b560a4878d04322e2425582998916487a110c14904320e3c5c4887705a602147cc8211047601ec4598615297a0b4c144848f1c222d44110802711ea171409188a1108e4942144c5c31e8214fc2988796844352f4169848f1c222d4401388f52522211c4504219810a3e640a4823b043218541f34219810a22cc10c83a107520b4c7cc807b1eae05241088af3047619540948e5b004e2c2c29d82212cce0aa42e3808f0bfe16a4460422182920b4c0428f990476396c58588b304320e8432a83a91a221af403d8dff1eae017474a807517d223ac9f68a7305ba5d6210cc14911660b4c0428f9900f63d5c11d80eb0096009c10c853b0c2a171a10cc8b305a602147cc8d111eae012c2ee4211848208ec459805b051251bc01a855d235e5aa41cd9348829302147cc88b305a605240af88772f622e220afc8b31eae5aac8674149810a3e6445982d30292057c0e2cf5700960e9a0afc15f029202147cc807b116621dc1778b890f4211a42e1861926f6424482d415f8292021445992a7038a057c5b5867e82bf3e644598cb30f324bb4a4e94a310ee1b0c0258be88293057c0a481c58a7e14c43cd4149810a22cc0af92a70291057e0428f9900f63f020a4c0851f3201ec45982d3004e0524942943b0426384433f85c88293021401388771dbe19fc2ee408591660b4c0428397073205247ab815f2d56012c68880eb038a48c42ee821116d619d4449821884230714459808507320b4c1cb8f5702be01ecb55804b01d6) (q (ReplayFast.packedGroup 6 0x17e00582d3146e302cac8404d961605540264057aa523a2c256837717b5014e18990be80a35af41bb9552809f1dec0fb8778809b00249ab400b809e01340298b0700122abc561800b15020144058805715ca3c2c4c689a9238a2c2c4c889b101325cc46ed8b672eee57b47d487f311561af4a0f93c3113e227415f826d214e558c6a7404d8016013202bcac300a62c1c00480572e62239484686bd1795015e9108b0280a70144561800b15020d640588009155e024c585803907622b5402983ff00ae2c0c10f95c705ca26240538b0111ca0ab42128a4f1012055c3df815880af002c027805101622e8c1ba405381262c2c004805f155d013e169804f00a62c1a027c04f00122abc56183ff00a2002c54080b105a6209c78f8b051af6239caf687f31f521af402b89a91fca2a643aa8a510e4e469c9c4928c80af013c0048ae500a202c44c68f0a80a7024c5858039168a2b52027cf3500122abc561804f010a0b4c049860f1c49013e5808009155e2b0c1ff805100162a041ac82d300a63a9c54c83ab0342320c1598b0701261d3c5858c41009d014e02880b1180618aa005c00b186a014405883690012002c02b8b0b00a62ce44bf899516de024c5838aaf15862a641d58ea71bb60a2ca8686291cd9015e005803915aa182c2c58009155e0da454c802915860b4c04b400b815e024c585803915aa08f405780931616015c5728009155e0da400580e2815f015c0049732810b0ffcaf6405780122abc02b8b0b00bf05547f4405780122abc56183ff01262c1cbbb809315ca00245578ac307fe1d5c02880b105a61af445580c9082e30ac6308d7b1b422bcc3f9826d0d061c9c25781dd2ba653540a9864d024605aa028c2d314ce5ed40268a67062e0024557805101262c1c581912315850146533805700a22c0c18b804c80af299c585803915aa186416991ca80a32c2c37f800900a2262c4dd405194ce00e456a86191586002455782d3188600a454c836b0f1e229c5808767202e2c1a026c0092cdd002e54c80291315002604280af00ae2c2c01c805f05a600249c58a7a801302140578057161600e402682d300124e2c56c400980a20cec0578057161600e404282dd009a002400581d1019a0a6c48795c913c6262c90e843a819b021447580af8012047c02bc08500be0024005809300ae4b2c465405f80be2b0c05794e515aa108407240c585a60dbc60540af80be0994561405180a2024c585803905a60214057938b152502be16988c4810b017c561405180164234004808500ae01444ec40859616002c004804d02aa55aa03ac1832eb501ce066942080bf02bc0048093054e2c2a02dc18704590026039800b0012017c0498b0b00b601342e7407380be024c042405f8012002c846805b00be01cc58580510b0901ce005800900be01349ac405f8c1e016c004804d0016017c02b8051115e56cc1ea88f10842232c79989091cb61064735858b04d601cc87482730b0501ce2c582d31712348c628405b8012016c0298073009a5642039c073009a016c005860b05a639f467593e7212901ce02d80531616182c02682d300e639f41d9828680e7016c029805f809a0024ac8405b95aa002c582804d160600e458594e50842351c561400980b6002401c805e8013002456a405f961623c4816405b80b60024026860f00be159c94a8b0b00720a1c549405f9e6a016c004837500a2021202dc2d32a86002416986132f760a6ca22805b161617c401c8a7b15262a7c55e405b81260312004c2d30012003435c849300b61e3c84087612021016e00484930d72162c169860b1e7e171c9bd882d2c1500262c582d3001220b491940098b160024b7b8550801300245c4860b0b1601340059667001e40d403a93650ec2033c416805b175e313c10f87dd05ad016e59b86f10cfe141c03983188013162c004804b0aa100262e8858b05a648cc45a8c810012052c63c404d8016017c09592dd16161e8c049908d009a016c799858480bf039c061805f01262c2c3a7805b009a039c1698b0115322a0416e81a10676057c8b68ac308062fe20afc05f01262c2c580805b1532013454081a105ba039c1798ea91585017e005815f00ae017c96d415f80be047e58581550016596a02fc26f01ce162c02d804d182e0ed202dc0e722ba01440738ba311a90136073819101ce3a14073872d0016047c02d84391ce6030c5f8884d10de21dc05f804d1b4a5cf41c587f51c8636c46c2405b81ce246408f80e700160b4c02f88b50b1a016c02688fb24821ad496290d10b322e2202fc12b1532039c396811f1616002c57992dd2cae057c0e38a5300be1d5c16982dd292a16044aa869f1d59057e0058b0b25ba595c02f8a53131a179c47381c505ba5da2095c0c301cd047e07380530016024c84683e081cf2b5401c8b0b115e024c14d800b023e039c47883d5018a2422073c11f15aa00e4585805101260a6c579857b0016039c5488ac9159629e416e8de7018a2b1208fcad500722c2c3198ac301cf2b5401c8b0b012602be005908d19b101e6837875511ea3b22005c07900160216585804f80722b52005c085009e2d3c0058f33012601e445982d3160e2b0c05788dd11b253949108b030d7a49dc94281e309760d3c44d923c815f002c7998ac3080623941ef8085009e2d3c04982d30fe6) (ReplayFast.packedGroup 6 0x2a62059c0c30c6a0134964848701660674848827110de0334835956b0d062c2c5818b0709560c9c77f8aea84e3030c31a804d090e02cc0ce90910eca126453f87ed0a661f7cab540b3819a18ec0618635090e033432a804d0932001c059888b05ae09c231dc0c30c6a121c02695f484e328f4621956b16160e0caaa40b38caa03340c187a31a92408c13892ad1116002419b80b2890f1d949648499090e2cf443b88970b92516c6a4404d8eca030c00a804c8c6f56dc1d04635a592182431383ed061a1d941b586b92dee56342fb46338d76254a315c3e1094612aa2ecca530bb1188e00686bf09762d3c23c461f874221e4255461d8e8e03ca30dc03b0b69186634184aa8c2b412c0c9461391ba2ee42e4460f863e0c8c0dc81f68c1711ec6f845fd85de22bc1ed939300ea06a408e8504837b1064bf28b890e960f5a0c2c8af0dee1bd451982950a76234c2828021023a06f40c283a48b372e241f08035176235342cd40d3891a02f40b180d28be31d3435a881703be0b14394885709821bd22f6c3e10a2a2364228949c8bd756dc43e45e78d76391a142c2251091016e142805a8bc31ae424986f48bbb1ad43a68ef28b2722bc28c859320a9175e3af85d68bb32d5488f45d7837232fc2a986fc8b0711c42c145d1863e0c742e7d78d00e916a62c5860909323b5496b8f3f07d638f4012850c8b3b1ad43a58881140e439c25a8f488b37128c1d3459988325f922c9c225293a0e7a2c8c22d11c9163e4378dec8b1b573c0f844ef89de13422c2c6830495160e228802680eb46446c280748acf00bc03a82c2858323cc75a82cf0582209202fc419110222bc9c982ef0da221ec23884510d7e009c251837700be369421d824a8acb23cc48043998ea20e6221dc44d087600d22b1c3f311b2235c2288c0e8abf052c07e455989a25b8c26e45559fda38ecb3284aa8aa3185c4d245458d825ac229ccf5d095514be32a88d313ad12963048f7683a712944de89c11206074c486452d8786248a1a0c6f50df61d9451941e9868a0d040f445258ea22d3c1cc4521910e28f4603854523ca14843484513905e1494418434d83be03ca15dc34d05750e8e43083a2876712ec1d940578c12015a094c0210251024e1898092868738741a143278f4e0c9a08dc86d0235143e45787e4869f22041a7429d80420a72286c61f0cfd142e30f88b68a0f187c34d45058c3e19ea07fc61f01fd03ee30f80fa8a03187c28944fd8c3e143a07ec61f01f913c630f869689bb194457944d18c922bca255c64d15e5128eb558af281db03b4579449d8c6a2bca23bc66b15e511d63378af288e319cc579446f8c7e2bca074c0e915e503be0778af281eb03d457944698c8e2bca233c66d15e5116e2808af288a319c4579444d8d2a2bca221c50b15e510ee3498af28873143457944358a0a2bca210d4d515e510662c98af287f3163457943f3915a2bca1f0c8b515e50f7e4588af287af1afc440800d097648f2015c65900550c862018320865b2f5419643b59166157a19fc33f08b50ece361885c875b1acc57b43ab8cb2356a1cec2a72c65015e1a98056818f1dac0634047808e403a1cdc37d2e1d0e6677b844286a3163c87441a386a2068a0c7c6071c1104a6094818e872f1d4467b4395968203920bbd30902bd038e0bb80e2810b2d3c04240939166024a1c8c75f07590d0e1f58558812b0d0c04a438f8a5226d2161c2c319510e2e29b8b7e86f71b0438b437986ce4102050c75901410dde01291b686eb1d444a1436f915646e2151c2ef05450dae2c58d5686d318248014365902a3ec21acc8772a410d3e35e8eaa867721c4aca43298eca5e5218cc3610e3d0c5e35e85d8842722cc10943139166128a186c58b0aa10bd61b3832885e7090c22640898112038a06cc0d9030d0b5633a9152816b0bd405a40bb81760392169c7d306190b1e36084f0857f3cac0c34155a5a60552159c6b522fd0ab6a8c80cc85535f840e242a7aa2a033214dd47f02bd0a6659d81548517194c579428782c2126430b92c91e7e1fa213bc85710a60b1c0b240858ba60212139c6bd09f909be674888880130024b02426d80120fca135c009226909960049718847b00247e8423780123b2a119c0091e9908b6004959684430024ab9421f80123fd210cc00929210856004957a842300247a941f780120dea0f4c009151507160048acc8387002447e41c1801218720c9c009164106460048378830f00245924183801223da0b2c00911f1057e0048b2882b30024597415780122d1a0aac00915bd04ae0048aa2823f002453840e78012220a072c0091635038e0048b12819f002459840cd80122c22062c00916522aec58a8987151902be0658eb0814f0024a6597dd1599025e23d937c81271e642268796810b01c4b3340798c0e16bc2d880672369017e1eb82332321013630b855480730b948cd401187d633fa005c21508a1002602f800b00122abc16980110072064c9d5810280730024557800b05a60dbcb3f8f3502ca2c2a008c05f00720044026800b00122abc31994c10205004601c8011001245ea01cc00b00122abc169860f007249e463e81028073002c03c860f00122abc1698039018a08dc0814039961600e4b47405f8016002402f8a5106de0d94b37405f80160b4c9c5861500be00241b2836f0c85)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x527218dc467115e004434184ab01de037c1ee949d092a0e0a13cc8812d7a17dc25d85450ba50996507821483f310d426e81898c9603d4a4241258b86122c24a8125212222bca4e8b890d26462c46e4181824a17147bb807b0d0a5ea2092d091030204941ee93ad0ad106066b39419004215a20b5d2832abe022439f911c827f424405a40ff9e2e13f206dc05b17890046008919d0cea0dc406d40fd96222adc58f8a6f15da0b94351901881b700441ed919d019a1a5c16a8211111628ec5b783248167220436840ab87f214242e2401181560d4c2a18011115602041a183232672185c21f81890166119c72d86770cea11cc0e181af0b8e05ac24586af0ba6599c2af80fd0bea04fc82140ab802202cc1f58e5b01b60994436952900ae02aa06dc011016610fc46780db001e11541f580cd0d2e070c055821d06362c04674888914762dbc07f40b3802222ac46e87c90ad9004605980810c2e0d4c2a1919500224ce40c084671cb611cc0d785c70916062435785d317e23c820c4c3fb25f25cc20c0c0b306a6465400885432672548c981887107f23ee435740b3816600440c08e5b08e6062430485c7091654a41324189830202cc23386eb0dc5060605981810b9a12920c0c0b3031208440c081f910de21c443388af0b8a172426196091eea1fcc118ceff15c907e605981890022037c69396af046217142e4848b098654a4191831f03ee06ac0fc872901ce35ca118c87900f61ab4a5241898022070c46d88df10e221cc73585c906461254a0841818166004406683f307f2236c46e80df0b8a17240e187a3108a20dc24584c32a520c8c0ca80b501de03b40d581810e52365ca408cef2bf902d626e8fed095502ce0c485c10ab202cc10e80b5115e582205ac5590312170405980b52c1208768ad8226816b34942e0846701060b5401386090b160bbc05a8d070b2e0864007876b095a0da42b88501006a11e44b588691bd502ce79086090b1612d4059915b0eb219ba0c4c08301be219c2ac8ed5091654a416a80270c1212fc0d7847b0022162c06686971ce60864b538c9d0ed60b2c13c81890462087426c84c710ae44fc2f940df91b61a6446e40238b021abc34283fb0c5a037c6e140118022008c0e145598422033494186ef08ce1b8c37784670d8216f4239867505de02d4683800f04321dac2ac8f208d831b1c3608abe8ddf28ec5b780830aaa0c9234ecac30d37351c5814559a2f219ec2b885008aab22bc34d93928a130fcc1fc85590aaa170a278c8630c5d05ae45582ef1dbe08ec1bb82c3112603ec27e869c81ff5cc45338aaf2d962c0c63782e508d902ae23384f11cb619dc21f81c30a1205ac1f5831b0156105c07f81528a131b0c45594851efa50ec28496ec80832b0c5808a8100822aba132c323035e0992375c3eb0cea396c05a86ea83af075c72a46ed93ea3362132c26506451bae177957904cb06d413246e3ae621aba369cafb156d1b1e342970a8d832bac7158aec8d6333541a146af98c22b922c7cb0126f22c0a011c7d90b1e008a356c31f035607da2b6c1c3087d0c6e3e480db087e234c72d82ef22c60864683826480471f641f58e1d10b20d0c2b688dd0046009418d8f888d3b5214a38469b91b61a6664e81c286e3020424a83708d2f029c20081e88d2b033431fc345158507a60f48ef10389177631f85dd0936396cadf456180621582349c7eb0cff009c72d85c5024a237233dc48b0a35157623383f311ba0fe46b387d501de047c2ae84392b6e3c8a33cc44309a100360068f7f178e008c27e46738ebe5df2338c6b50e9612d491e466f91024abc2f944f78efe1dec40284f68cdb54a4a5d800e8cd721dc36286c32311194e43c94bb00f519461ef84350f3d193e04980b68c9b0f841e783e924ee56dc01a80f51b85192e07781631efe128a0b1c3df08721b0c3cb408b8ed60ca4143802702c6022a324c37f0099191e21a8fc6874b08fc78b8642847f21dc36184a30749052e1f48435284e1374268814b047d190e11d96b92b6e11bcac94641888656da31fc6b51bbd06b69a388e322c223920bac1ad03ba05d21e8c2c907a208ecaee463da4ee1af41ef83130f2e110c21c84352b6e00d4a518ed08aeb1ffc46443e98d7a20642ba427187d21e5a050c0a1006209c231dc3df0f2e084c1f4c435004d0c5e16f8c3c85fb1b6437086a704be5c72178c88101463f7c2fb4275859e327447982fc844700543b58e8d04ea088a11fc035047e0c5a15ac7ff056903763f4816307a60bc2045c611002a0fa431d80dd006a022c0928d8c889756dc225463b814a0fa63088ce085fb0fa417e4635a47203322bac4430f2d155e35a8ce28a6f0f7c0bf84d1086a303a299c0ef0955139618082ba890f10d4268433d87d202f2045d38d01150b7e3ba876b059e0a7c29a8815014109c63b582cf006615c47ee8534823f03bc26e40b38c123b54a8f84b51c0a005c27285370aae15d2026c0cd023e02cc3a0819d04e212643b286f9032a4a2459e805d018618d402682111532222c51e898106160b7cab58383155d047e0618635009a1d9424c8271167a047a138c0b30e824b240618635009a21bc2b68271023f57d4095833d023d09c6059886f0e820fb40ce86b9206a314c46e83a90eca126437e8195259215b402e80c30c6a013410880cd1aea) (ReplayFast.packedGroup 6 0x270437f8ae515aa04dc6cf936714ce3bdc54041378af61a8c51e8a4513c633c424084f5095224aa086d47b0491017e51d8b6f0abe385201ccf21021a1064580800315aa2c145618683034600e40048137158633642e68805100e1a4409d805e826f367c9b3888b1112299c54085ff0e620bc202fca3b16de385a01cc5cd16022b5458282fb00be2abc6bd82e5068a1a8c402880711c21a4409b813b007238542bf898b131a264c4fe89971352291c736838704a24d9c1d78773045646d48e786de80bf10641f980b300be0f6c64e80ef230104365828ac30dda2b9458086a300062b54086825900123a9c8f84259821a5cc45578b0111ca2b94347868d000e000c56a8ac3100e4854016893112ca1a540ab8259147a291c603891723c509664f48ae50d46000c56a81a3104e22e40ab91f1148e0bb41758917120e0964240919d1a161464333410d95ca1a3c3468003214e001c58086a315aa2b0c0d188b9021a0c0c0048a9902ae47c451e8a4705b60b8460389811426245c16182e10d1e1a34403921511c224c44a782b686070fcca5c95370b050436580810d24cd0b0e47283fb080a164c4938931125a27b416184c9090201ac3338d0a821b2b94347868d0006429c00386a315aa2b0c403921511c200b4498894f12ca04340048a9902ae47c451e8a4705c2301c4c08917056f13248f18069060612da086c007021a26a463a8695111504361ed897515ca000c85380070d462b5456181a3104e22e412c8019020215542978743056e1a54086452f910e4a9451e8c0723c60cdc297425992ea253c37f8ae5214e001c3518ad5158609643a1869502ae47c40d28a3b05ce056c5b781d901324aa212cc9e90d46221c9528a3d13fa301c6ae8d3d0cce1ebc4eb82590db5121e4558451090d068e0668ac303465eda2afc08f0495070ea0d847108a250720d1d1a31156070c0d187cf17a62fb444888d715321d349dd8aaf2c8652720d1cac319b22c1c3f98b010e7e000c56191a31a6e100c676834514762dbc0d1855f038e0aaa2afd6cb01f239d20d1c73f19da28ec664834515aa001c8538ae51fa6068a2adcac3055a33b2235ca43145228f4509846b1609156684682308aa322bc1ed88d88a2b14542f6847118a515160018ad48a8708ec1da4521834215ec351888d16a628f417082e313fa301c40e86dd0a1246d2287c35b229514262bd865b2e9d13fe3d18c9d0db61b640808b7489fb2dbc26c925918de3cf4646883f065e24c40ea87090e0a1c042c3832c89b32dbc79e84d3a3ba523a214d731147a59ec92c857b17be40321eecb6f24b221fc197420f9d4e18d451e8a3b132e2dbc92c8c6f07ba2af41078abe87bb3a9c31a84d308520f72269caa9183a2a4a263c657022d130e19b863528a207a2256cadb0d462b5a253cae928a62aca252c57b1f89039607287f90b2111fe00a84d288e72b4493a8aa8884f149c4f742ab896a4a02139c4b504e5069621393750849068e2ba89590d1a1ffc49688e128ce291c48b8a43145228f460389fd0c02478c5f081a3125a272c5f082ab0906148437086d90d4e0692158d1bd15cd06965fd8e2f05620692235cdaf01b5117e3518b6c83471cfca338a3d13fa26040d18c070af21ffc3fe8daf1bca15d4498892d099201ac031847e88ab3bfc576443f96be336207cc8810d7a22ac17783db19b603e45a78243204d096619b825886770d1472640f999b603e45a7889304860cea155c56b055620ca214c345224a0276347809d226509c64558b6b04e10fc60779418841f083c1eeced710190dc64d592a48687196c6fe431b87e6166217fc6552451075e4578c5311a203bc30f416d83765cea06dcd791e3e1fdc99a813d01b50586ae7978d230103a6210862a80232b145878e2b1621000e0668ac30006004407487d902c212646f6846b10de21d430987412cdd05860b6800301d21f640088009115e075c24c8ded0eba0584235887510ee1aec18d8007111628f44c082ff0e822b94635887c863722bc18682d50ec628cc1f842c385c213fa0ebc16d000603a43ec80110012119c1fc92290752527424d85c90b8601742ff8d75032a11aa0b6c011153103a607480110006070c68e850f009a5dfa074c0c3000502ae2ad84fc80871cfc4458a43141a28f416e900b254a16240e981d68007000c73c80cd0022000c02180ab1ec600243418e051d4e2b0c5808aaf15325cc458187350d42222451e899713c618a4b1340ab8156000c8ec40ab8086119c76a848b0c12171400180ab07e60b54255960700962cac07486c50472394ca1d404380061b8c0088009000e222c51e8003132e010a03fc4390cf5010e23383f300223d8c3418a9915862abc25583ff0851000e008837d00fe43f416183f900f605b42c58577001252a4003888b147a28ec4ef8cc917e62ea447388e31fa63b3c7d78b591262000c48189bf0086129c38189e2858708b4473407f80fe04fe3418d3680ff04fc16a949d0c1201fc4578e051e4231dc0e187c90cfe08ec18d9485107a2104161836917110c6e11d82d525fa51c443486c327fa13f209fc07f01bf037c35740038006117c31840df8462238469b407f915e0044233834300fe0c6c3048ed5027e171203fc8af0c2e15442e2949d00fe037a18dc31b1a6d0d0e23388af18ee070c3e4922903f2)) (q (ReplayFast.packedGroup 6 0x1abc3f988e12e1e1d64024803f0f2e19dc33a93cb0632095c2de91788493000c16a80fb9b1221b402b403781d6010c01b818a808708c435788e126ad00de0018fcd01d618d458385cd0c120b5460780fb1cb619dc46782c906a254f401b82252e1e52dc3458aaf22322c0454c8b0316b226ac02142258eb21af402340fb80060b5460786091156359c46e8ed500421e8c23d85691ce6163a075c003115e0f54075836101ae17a40d380d105de194c6808e5b04ca01d42b3800f1f1e00fc07d906b18961342075c8af000603ac112846707f20854735824917122c1c0cf8b048493122c9bd85c8844b156431a888b148628a451e8a1300060f54457837d0c12162c16a8693049e00841a88b890292033c5828b07044a2a620a4cbf11c0a45a49d141258b1618242e681251eed03ae00183d5115e03ac23383f90aba14cc6b340eb830208c435787f307f640e400183d505123e642888d67029201ec457823f1aa60e84179867b01d508fe4368b89095e34fa0c0c6090b16060472d867706a22e241fe95ef1dbd089658087a52276066c06d413992622d6448389230cae427a031c003083e22e40318db50612097c1e640f795da1a1456e845518c203dc899828d0a9e04e440641e99af2443c34184ee839715ec772409b911628ec88c873f16de483c2048ddb16ce38549128575013617541b841a3813649720cfcd791e3e1a0c1fd84d12352283a07ec0fd1df2412cb8d868515d505b66d280c081fb5bd407e41538b022d4a07ecab7081203f2090cb0715aa2c0c2bd9462822f301c0b6909f0621027e481893f16b2027c18a40f9a0160dcc4f140bd822e0c2c3668548810b0bbc0fb85d080e345a4b7b8377140500e6a5c83db05de154464e9679023a01d2001c0cd1586021401c819f0d6e054c0d187c90ee2209c00180bd0bfe08dc0ac8a990b3a1d74b81840305ba1bd42468b032d122a042f3839100e211fc090812302fd02f631a888b147a28ec56a857b16de18d454c840305ba4e6c47289e30e0a1362042c0cd017a021456140bd834600e40cf837d0395021601c819f0d6e068c3e4800301f208dc0ac8aaf0eba50cc7499393076a0b4c37a80bd0486123408e808481f3000c0a981a30072067c65e81e9111628f46038a3b15aa15ec79e8b6f0f92100c3578c6f155e2a0407c9393289652345818655065e4aa439e8c8d0b5e2184174832d16b2115c481419f82a6068c01c80030492067c06684090c7e0df43b88827047e0564561825305ca089427e8a3a847f222c56a857b15862c04172823e8493033469b86350ee2209c3428ac315aa2c0454c8ae50af60b7411f8253044908fe2018a3d1476278c35084d8833f0334557819f1a6d08967a88cec833f068c01c87c92726195417d815300061a24342868b15862b545808ae50af60d1420180f916061cd43508889272a28f451d8a4716b224c44fe8c07248e278c5b7891712b22504678823909023d0ca3986dd013e4c9c9fd92a882a7068c01c87c902a608940e58aaf02061d7c3fd85e7084206dc35b86f5091a5c0c1c880ed23a2067a115c40b0be24a620e5c75d0709054e0a980cc833f22ac24384ab08e2009a0a9c0390346000c0a981590b9a094c56183450806067c55782e516022c0c39a8ced272a072c51d41538006054c112973115aa08ac5614225833e2b0a107c65513a5067e01c81a308061f2445588e511ce1fcc3418163062603a42388451004e18eca4e823b047d054e00181530012222c51e8997034600e43e488ab0ee2209c37f880f0d7a1e64112819f2e623d8c10782490d06106402f8aa684933a9c5578c1d1531067e01c88ab03461f2440786bd0f2e10d40b1818924ee0c4c31d8b89293a0e84638847101d1054e5618153034600e40cf800315aa5cc4115423990c6490c678423596de134a115cb01155e2c0c1a282e51ad21a849ca8a3b23e2072e5b7920f2449067e3e488ab03120f6c9c9919108e21144aa44153834600e43e488ab101e1af41f4836f02c61e6421a9529233a2164238849d08de09c431d823904ce08d420b8323006a032cb7b827b02a500e601c80cc82db15ec603819e8073068c01c87d90006072c0b681a3007208acb98960915862abc1a282e51116318451d8ae511020f72115cb0502da00e41158a3d1302301c0018ad50d3a15ec45781a300721f640018e030e8e1ad46ee81950bfa11ec2d78655158623746de8a988457068c3ec888b25060cdc00481e90bf65e9429d867282db068c01c87d9000605b40e5c23702b21674790416d960a072c354869f0a8a0fcc0d180390fb209243a38ddd08f60a540b6822b11164a0c004837903d108aeb98886110be068c3ec8a3d180e265c2d792590caa1ddc55788dd07520e020b6c85f03461f640b68009111628f4603898104562a62124c69b158d08ae42f87d91c0637740ca847b22ee16bc1d482fe82db0bbc1ed9393166a1954238845113a605b401341cb8d3a151401c81a30fb2377423d874700062b0c2018345111628f451d8b6f1a6e2394637880703962a64ba28f830d21072e15981cb214e046c18d41cb980e16bc4f1865505ca4e4c55740398072033209bc6a30f5e04da0cfc9df0b62072c8a1403980722b0a09bc19f0db500e66638f210072000c5828ac319b22c043428ac30d161a24403890d1262) (ReplayFast.packedGroup 6 0xdc45c839d047206f40c54069824a004c11b803f1f1a222c51e8c0715322b5428482371f1a222c51d8b6f148628a451e8981180e2c14533908d15022b5415382dd240a4d1c03487a9296e404c86f8138824b004c01f8103046e3e344458a3d130200dc00188ab0f9e0494097858308a22abc0fac6b70c86110c14e412f82fe03ac1d4812e824b00dc3e78013007e040c7c6823714ce2a6456a8aaf00d215ec1078214802700dc001801307ca0fac0bf80b901ff22bc0c540b987d6000c1f286b111b9004e05c8013007e41ac54c8a8105b25d1c58140b9818600da009c037000622ac3e786b70172004c24c83410f321fcc7af823107f2119c29b40b9806e1adc3e788ab1fce126418682d5085e119c33b834126f603fa009c03700061d2c009403f806e000c01f83e5017100fe45c8125007e07d411c41d7919e075a11cc0070c6a222c51e8981180e299c8468a9915ca5ca456a823100d24e9c9d291e723c2097c21341f5807e013401b41e78b060cf40bf41d38d6e1f3c53f4125807e173431a8b05211a2a6416e8125055a2c0c44488e30d522ffca318a43027a103c5068ea112c624c42c38690824b2a6416e8a67007e2c1431a803700061ad43a68125046e2b544458ba1147a301c4c08da3031635e478f81950d060fec37b8d0f08f616dc2d986550af6075c79b41258ec600da01fc635006e000c5338a99024a1cc41568013007e08dc4c08a3d1a69049616e8a67006e1f3c0018889147a290c51d8c07130228345b793471f0600fc12b8b0320720f4409282151d4252dc80586551cb624c411b8ad5213e241a01fc7cf1156000c3a685dd0ff6398456a4037960e2c0401b8003008a00fa0d1c00116cd00fe01f8037016218d47538b49147a28ec5b78aaf0346483c2048b670b9a00020d1c00726ae2b943428264807f2c1c01f8b00833322bc306827881b728f44fe96c0807f00dc0018045007e18d41be8b49147a27f45098a4314521cfc582908d0f4a2a6440e8bc508be05c406d403f960200dc0018199007e00dc5a48a3d13021cfc1be80b10006107c45c8a8103862a6416e81a103461ff42a391830f6e26820e1c0450005068e5a48a3b268e2dbc52189130e7e000c20f88b905ba3e0c0d08147125a3974088899d079a096c00e81f4807f000c01b803f0333011431a4181883210ec133403f800600dc0228b4914764d1c5b7803715320b747c1803f000e2b946338b59024a28ec6648a3d034626ac87b403f969228ec5b78a991f060b745218a0d147a1cfc00185cd00de2b5477b8b030d4227e44f1924712c611840e94037807e00dc0c5405f8832017a01bcb07160200dc7c68b49147600fc0c0405188321af4440887b2a52046c21c84bb0c46136c028418196de299c55782572d9e3fc45b38ae5038e1fcc155403f960e00fc58040d79e3e1fdc1fd8285178900fe01b8f8d1692290c5148a3d142627f401f837d04d6035c54041518b16456c77a40d7960a1e9422f81370332036a01fc0371f1a09ac00180d7007e08dc4438a3d180e05440e1868b0d121a145808b0715aa2b949a3857b126226fc0c083fb17fe2c0c25e8861047233c43108481095211920c0c00307aa3a6c0c04151806e00fc135823703cd00fe06b81510d0a00fc57240d781ae092412881c380060f5445782ef038603ac2388451004e08ec76f919108665a4a128c0d7046e00dc13581e7910e28f44c08b0115aa299c54c81e71501092606b97a911ce0fec1288181915e000c1778b691dbe5e3426740d781ae054623380ea81af000c06b803704d6409451d8cc9007e03c65338dd315c900fe00180d7030100de01b818b160e03c401b815104922abc5b3902f0fe600fc5814257955e40bc58142498d0a2abc572902f16ce092458140f182a200dc1378aaf16ce0e6c3f9803e806f000c0a8836107ca00dc45782ef1972012468081ab2f1a02dc6c283fb082a31fc09288e70d061a145838ae501e22ffc581415182a2062c0a88037046e18d4445837d15aa28f44fe8b01160e2c143d28a990e7e20742354151806e08dc31a82571d4e094413240c988320b1c35e888102a203248b493f708720a2a137c26f0085094611b8635111628f44c0825115a909beb8788e304931fcc1244257806e2b5412b812484cf19e425580f50069095e11b8635111628f44c082518af618d45808b0714ce2a645d0873f05ba368c2a486d684931d64139404980060f9445782ef1972173c680403f80060d841f288ab0d7a012401f816308e254a4b6c82708293106421c83b308f1017e6ed868300bd049609280eb80060f540758d6707e21082092c00307aa22ac238845116d6009c11d82c92a7a0e92075c00307aa22ac46e8d67023e10e4221878d171256dc6a940cf869e56da01bc0370bfe001c580824901d6062c00182d5181e162c45781250d2619dc127835117120df431a8149019e41ac1378a3d14862c1c58287a51606284c5148a0d1b3a036a075c037000e0924455822501d6119c092825081d70604a43403781d6062c01b846701d6095c31a8ea704cb2c1c580809b155d09667b8966680ff0fe403f425187f2173430482251eee5c3c8488618806f03ac01b824904a203f212bc00307ca0d8433588ab0492194c01f8d6701ce020c7ad8f7b078d094600183e506c219ac45582490462))) (q (q (ReplayFast.packedGroup 6 0x10e40744013a4e6379468987b88007000c04680131f4a00fa009c04f011a000c0098c63017223cc07f4013809e023400183e500720fcc033846707f2004c0c388dd03260124177819e807303340468003009e0f940268013189200e443788730192556c19b8b01160a2abc0318a670d460b942049019044e2b92046c0cd009a2a04046804f0692000c00988f307ca1f6446f86552222219c439886f00aa00e40b38067009a2b5455780630af6380c3a38ddd036606ec0d4847b2a5e16bc3388a6713a22b945b796ce811b000c0278055002600e40b38067009a2a045808ad5160a12945574055808a08da01cc00302ce23cc4578038809f03340018013009e138c02a406395022c140318aae80ab000c00988f3009e1f64046809f009a015411b8159160a2abc2ce8a8100c7263c58140558026013c04f800311e61f640468ea700ce18d40268a8115322b545828aaf0af637a458187470d6a377423d829510ce01544c589db1fe2071c39584b5093e3b3c57240558af6301c4c084d7202616cc2d79037098d013e009804d0006013c62488af00aa17fc9f7806327762ac2031c003002631244578ea710e23e9431a804d27762ad453b96230d461d0c4ab40558006004c0278c49115e019c7d2804d00aa013c31a8003002631244578ea70006004c7d2804d16022a0454c8b05111e1d0c031404f8026019c06780070006004c4798635009a2c045408ae515322b543a1888f0342148416e8a3d1476169c58289811b5e332435291770f921a1c1d4804f11be1a141be8655022d033e009800311e618d40268b0115022a6456a82dd01a62c0c0758b0511561f24b37880f0d7a49dc1ea8eb50626024c0f180cf074103ae2bd81a10e861a8c2d5852081a72b542bd8a9905ba2c040268a8103421d0c31a8003083e22e43508935186659bc4fd897f06fa1b7424189a08193000c1f288f32ab63e3c166409f800623cc02688ab17da4d8cb218c0e811b3c3400140638b161a8c0d0902b147901560038b0115022c145728a991d4e0d540a9404facde0136001803f009a1f643af85e711e622441678f0f1496158c02a8c9f01a6303c28088d911be03ac43888730e8214140468bc11aaa04746829666809b000c031803f115e312456a804f013e072c02680c880c7013c572803f00aa18d4066804f000e027c5808ea7009a16043428f6f0d46018a064cb01160a1a8c01f805515320b745808635019a013c00380030dae03245d0406393c63042026c063007e01345814063800600fc7d287c902ce033416788f3009e001c04f81cb024215943b58c9f1e1e14140918062824318d47538d7d1601027e033803e809f000c01f88f300aa013c3ec875f11220c5c04f80ea80ab000c47983e506c210dc612814318f621cc02a9420809f00fc02780d38006032647980d2809f0334001803f019231241f988af11e63f3404f86351d4e03ac3d18d25193a3b54080847b1b2e2c045818b0513ea299c557947313f628445b79205009d0326001803f11e60324069c275062d032601f809f019203ac3f08003059e1dac4798c9f181e034c1f9858311b503ae00182cf0ed623cc64f8c0f187a209446f82f905425ad2069c03f01921dac11b80cd15aa027c01f8f510c6a15ec6cb8003111a28f44fe89e31a723a9c1608a9905c613fa064c003059e1dac4798c9f181e3c5204fc03f0ea6000c16788f3058e12d464f8b4f181e01a45e0806f90b6480c7f540699a0a415c1254067800623cc1f985630fc232742c18d0880c7000c1ea95b7089d013600188f3101e1f2422e40498c2a2aba01fc013019900de35e80c90eb212d4440844d1455004e00981c3160e018c0248635007e0fcc01b8b05150259bc6868a43141a0e7478f804d0d6a0fec10a85830e963a4c0d8887d0ded018e024803f002600dc0018b050652160c0c58215009b14546bc8f1f0d060fec0eb4049806e00fc0268013009259ba026c7cf07e6000c075858308a207d2024c6b700060ca43b281e6807f2c1c31a804d007e01240818013016200dc582908d15322b5454082dd046215ec6869347296e238c09085cd147a28ec345898109ae404c5b7892d013e2674031810118a61672026c635006e1adc3e7803f0092040c54c8a81054e2abc16e93471a1a52dc10a8a43147606145068b6f241e24c44df874b1606571c81c892f09d1012631a8049007e004c582908d15320b741188ef70241012631a80370d6e1f3c01f801300062b541948765002a179c37a833d01a611ec246817f0ba619546858ae4807f012401f8013211a2a6415393bb046240944718aaf0b16290c3418a0d03320e7201fc049002600dc00188ab0f9e1adc03782310fe61e64519803e809300dc0e9804c807f126486e4013960e00dc01f8f8d002608dc4458a43141a01a4033804907e6000c1f28b05031635e478f94e305de1a0c1fd83a103ae5e3410a929d0b05012600183e50316156445794e300920bbc21983a12f1a07c4aff839c80cf000c03483e5006e05fc033858320a206ec50f90f480cf00dc001806907ca05fc32a87cf002608dc01f8f8d1116290c5068913147a301c5338a8115aa0a9c9a3857b296e37d44e9847b00c2019c86e81951be2512c581903903de2ffc75082af082211f2034c06907e604940098237007e3e344458a43141a) (ReplayFast.packedGroup 6 0x16e1f0805a8127006c54c803f0b3e03ac0498b00826706b4418412f8f7619746e0411f96de102461688e681271cfc4448a3d1886441476c8a43145227f4a5b8dcd0f6a372c32e8929124624944bd89cd136e15ac738912d1066068415a401b80362c1a02dc3e9285d006e001812f00b6006c54c803f01d605941fc80bf000e222c51e8029155e0f8409986bd101e08fc04987a31dc63c1c23a811f01de0ea4511409380fe203c35e83e107f20d9431d8093062611d425590352cb905a6561840304b904ce003888b147a310c96e9556825f000c02d801b15321bfc0978b1516222b140998b63027f294c52b8983122e04e620181ec8267000c58a816501fd04be001805b00362a6401f859f026609ac5938a89159622240d083c122fa28f462387c10f7e260409790c68267000c02d803f00362a642cf816501d603fc0a9813f1c0903fe3d192dd0d7a0f7c407875101d31e647248855051e0b42046c4750301016e580813300362a640758b07007e02fc003888b147a310c0148139117e0ea445e86551c4628ec5b78a1313fa00fc2cf8ae500ca3e0c28e852705ba2abc3a9803f07f202345338b9301320fec02d8333160a071c35e880f01fe3b8c74d807f0e4e1ca411f80ef206a03a4acc96372ccd02fe3a982271c0a12d45f880bf069a10ea02dc6a317761b7c3bf88050336016a099cb01160e00fc0b481331f2622240a3ca3d18860492099c003020600fc00d83f915320a6c54696c91576222451e89fd026605dc82488612a6611ec0a380ff00ba3b8c23a85c88267000c4448a3d13022aec20f87a301fe04ca0b4c10300362a6401f859f01d604e40a94167a4162a020a9cf93000e222c51e8c43117e22f471189fd02a6412454041538a4e019209cc7a325ba203c31e8aae82672c8c3d682dd1341042e1588ac481831824060401b803600fc085888911161cc40998b07000e17fc5618253008e3bdc1638e0517e203044378877017e1a0c8b482c51b421fd4557413382162224398888b003600fc0038b070bfe0b3c060c0030b16094c0238e0517e202fc6d280c10b8e2f04283853b0ae214348d28856821703ac54c803f147a31d4621810b0266049406f4133a1da2b2a085c0eb00362c1c51e8c43007e042c092c5cd04a6089c3048bf1040e369432a8f76821728ec66482310d5e238404680f0820b33242c086851dfe2fcc7e98ba9101900f61138bf10c1205b200dcb011532006c0758f930079031679e8152807b2a046e0865f111228f432e8c431c4634f44918a3b16de290c48989df130206848ea827f10be47347c18cad16b200ec344921280372a6409c801b25ba00f413587430d9629e41298a7d0b02254201ec6ff111231d47a3888914762dbc53c833f0265006e0018139153200fc2cf829b151a5b245678889018a28f4523837d13fa26044ef8917003600f40018acf19f64c9a00dc01b0a5214ac28f86dd2602217c35386a5240e18bc4a5803b120d00f64448f3d148e245c51e89df130227f40928167077e4adc6c883070dba00f4082810b10c60b8427884250c5a1164202868916b5059e79e901f1a7a054e90a8dd521f10496097812482732a6437f841f1f26222451d8b6f01d60cfc54081338f82222451e8c431db21efc494897b0572249449187ab14762dbc5218913034207bc72e8f83039222ec5ac85870d12152a097c113022a0c3a092d0c50cd100760338dcb0f6a2d2451e8c43117e28ec9a38b6f148628a44cb89fd0e7e0072033cdcb0f6a2d2451e8c43117e04549a38a4314521cfca5b865d025e248c0928f3d00cd04be6e5865d169228ec9a38b6f148628a451e89df13fa1ed439f825f04b64c7c6bf882f10be2184352920f00ce24c44e289ab17ee13e4ad7832f066623847e74125911228ec5b78a3d13fa248c8f9896105ca10247f891dd02de076200ec1150f6a048443086a30d4e483c033894912de267c4f28665003a08bc1e5840902663852091cdcb0f6a2d2451e8c43117e0454a5b91290cba048c8f98d3d1bc63cf449641239692290c5148a3d13fa1cfc15790af1065048608a86db276a097c863403f807e0332033cb590aea151c896403f807e019c08bc0032b21019e56a8b010c6a019a035c1691479019e075803f1532019c03580d38e7e2c1a05ec3e1006d019e11b81591dee019a050c88914764d1c51e8c43117e290c514809d1a26013c496825b13963bf201fc03f0199023606980a080d7222c51e8c071302310c711806b10c202f201fc63515aa2c0454c803f1606000c35087351616222451e8a431476310c5068b6f1c46369c4b18f6d077901ae046888a807f000c54c803f046e056477b8067161500fe54c888b147a301c621898118b203ac0358e23017a278c08b8253040e2c142d2803e817b217c35380bc822f47c457240ff901e18f2033c067150102f63528afd017903ae0018b0a81a70b3c1b6822280d70f24331806b0921033e1e48c47022644e2064c0ef1dc6062205cc5a126d9027e35089631f060ef2046ca3d1b5e221c51e8c431c4627f47c2881f1a7a40a495282e3236a0c1499240498092221a033c743034210ac51e89fd188626046d78e231b4e482c6da8d3d236a09a2027c88b147633247e9817c809b222c024c4e1147900fe16e8c431302491c4f1943924fa15f45bb403989a2)) (q (ReplayFast.packedGroup 6 0x3ac561806b00662b5409f8f0880d703ac54c8029003200cc0b480dc809b203c0744029803207d44138a9901d600a40358103155e058c582803315aa04a40ac815715ca013451e41298d6a04a444585ff046e439c25a9703235a16745e094a310e221e427987e882532b540758a3d1476310c5b793171db2111c19f8f8321dd0356223931b1a7901ae0758a9903ea209c0e88ad5011619642bd888b00d6274a014c0eb153207d400c87470d6a00cc0b48ad5111628f451d8c4300522dbc6648da7155e03540b1819d160a2b948538f691fa60cfc0be40d581d605a44458a3d00522abc56a8c431b4e28ec5b787470d6a035458281291ed22b94853833f009d04a644092c5087604a20e8c0c303e906764408ce307ae56dc2cd802f089a04a20b4c159046e10641cc4163881628cc810412987c2338c20c95b7006a03d414584ab025214c40c440d5901e1f1c31e822b2041022e0ac8237058e281a019c1f501860066066801900662c0c54c80eb1586035454040198066040c00c81f5104e2b545818a9901d62abc540873d111228f45218a3b1886244c5068b6f1b4e085435b87c7011605a4ae393951f0605142a68163125a34f46f78ae482d319642bd8d3109c1022e5818a810e7a03ac20f86072b8e4e547c181450a9a24b47ac81f28067033400c803316062a64075808b01bb222c05ccc7502d1022e56180eb15aa02e4190403380322b54019815916062a640758ae5214e222c51d8cc91fa628f46218da713024e54ba2910302f901366038659231a1382019c19d00322b540268b0513ea03ac54c8b0303ea3fcc47283fb0066222c51e8a43188628346d394391ed234f416e9395145e45bc81481d50e2500ce167875f046e0db429a82df01ba00cc0f385730115013656a80eb15322c0c0fa875f104e1adc3e381ef111628ec5b782dd272a3e0c0b186590af601348a890752089058e45985cd0832032491283fb02c6204c21d818103a206da0b1c0c91d4a22cc3cc87970c76058c120844307a63b4a0f7c8b3059e08dc29a82df23b507461458531294506de1f080c9051610e42218b890c6d06765818a9901d62abc0148a3d03de222206ac1d1052d0066066819d01aa167c0fa86c9104e06dc003888b147a290c5068b03153203ac5728ac3150232346f280190e7a1aa44008c0121920bda0dbc19d03ea40242c584990eba182418681b728923cfc8a094890bed08be23a8026833b07d406a819d000e222c5218a0d09321d74359821596062c1488b8a80833b035408181f5042a067210fc453111108562c584990eba18246cd830d036e0daca248f3f246641f443b84b10bd60eb20cecab314ee1cf44448a43141a445c8048ab481ab2a6406a8007111631d40ce8ac31e8e03aa06ac19d02ca07d43af84990c123f9c4b687e905ae42f401380d5041609320ceca99033a03aa0dbc58b0c1a373c79f9000833b07d410a821f000e222c51e898101ce1d7c24c86b307da0b3c11183e1033a21dc35c83ad094606dc374838311ce238c1fd87f30742215c2b994a2844727d4118419da59212643af8ca10df221ec3f4819505b611d4185805d0339087e1f692c9050e1d7c3048d9b06d63f9c4b6830d0c4e1ae43f4914117560b5c2fb8561004e56dc23b84c50a0d085616e8215000e222c51e8029155d08569648609042a0edc5574215a176251c02e86550921083e45982130b2907d604f80cc81834854781892c817f030405f41ef8052262c5b387011fe1000e001850a83db000c28641e7800609da0f1c00329a107660018c3683af000c53941d3800656e20e4c00319f5070e0018a5a837b000c1ca41b180065f1a0d6c0031c2506a60019616834b000c10f41a180065b4a0c1c00303050596001816482bf000c0af419f80062b3a0cdc00315c106660018b268327000c58e418b80062bc20c4c0030d01061600187f082ff000c58a417780061f9a0adc003157500666218d2f16c614ac01489df130228ec5238c751992245c9e6909b1bca32345ac892d138a27944f5894f0f8600649bb82610cca056c71986050bb505b644488e31b8228f4310967082430f841fc80c90242059e32084dc813f027c58041219166054c06494a32b260e8411d8b89004e10e423a84dc813f03ac090809f1531054e1f084770f9607e204fc7351112290c5068a3b147a1a844fe8c4301b62dbc16e80cf013d04c606483a11b0a56dc21d84430515048600d8b02821f1cd44448a43141a4e0451e92090d4227f462180db148e245c0878131080e493c48281a4821f1cd435089632702107401683c512f6043c62340db8f8222fc12f86da81271cd44448a43141a28f404983bb238d024e6218cc30e6a1a844b19209077a3f5c9354065852634f401fc3c5238d006e580803f1532006c04980eb01b601946e58b49147a290c51d89fd188628a466487b5117e0f24882873f1b9a07ac2cf8225000e1ed4090955115ca217c896883318ce3f4c3ff84e480cb167c5808003104e57cc0f58dcd0e7e372c5a48a3d148628ec4fe8c4314522dbc8828f45024201944308523225a20cc3ff87fd0576483c18040db9602036c54c801b01d608cc4448a3d188644144fe93bb01261ed40b388bf079224944db8889147a27f46218167007e0fe42cf807f1ce2054c1fe93da81b7006c11980db1111) (ReplayFast.packedGroup 6 0x12341ac81b300ee03b4b33808f1c29044e3ae84972e0615cc359869f09ce127c600959f0e1d02d600487e9179a009c0c481bb05a65f3c37e886f10ee19f405a41098212044a04ec00909323f9c04e830c82130424a43414980123f9c29f85a88213002400081091cb204e600b81268257571c7f84113813e0002084c00906c618342fc409f801212647f3830d0172027626586550339000607580011601010e5ff8889200e28f4523809b1886245c99d911f00574c9c29592b880032c0c015873511121a845218a0d147a27f462180db00022abc57281350086107204dc3ff249d010e5619731249d00ae000802b0326056c0bf818b0d421cd402140938c0a47fcb67404385ca222451e8a3b2116278a015c009000200ac5588ae700d6044a015c0010056010c253402b805600040218ab301f62ba456c809d05ca102444591f1013628ec3518234808700ac39a888914862834bc48a3d13fa1a8462180db180e000400c402b8002010c015406b919a2dc4b67402b801204241b08aaf160600045b383f901ce1cd4400809f16090066572815915aa429c015400196022c0c07580930032173439a8889147a28ec5b7800100d50066b988ab3154e1cd400c888907120cd451e8a43249e2834906841c82270114534406b88120b945b7806a81f7002456c8607008a29aa072c00b247e0fbc91d40938012039402a8b011606222c51d8b6f148628342e686a10e6a5e244b18aaf01f64d5c172920f0d210006054809322a25bf417284091fe20004805846c81cb03ac0728109955e5a8c51d8b6f160650ac54040e583d6039400c8f510762107cb988889200e28f4523924f1886245c99d8423084a4c9c2958923050103965578ac301ca2c0407dc0931605039600480fb017311dc8a9409f960200241ef859f013e0ea41dd866b10f60b6c5818889147a310c6618a3b16de290c506920f0839027e4448a3d1886330c4cb8c47117e14ac86381091cd900660f18ab31562209c087400b85f6002600580090256088400c8009030e002c0e2812b02be02e437f822d03ea0b749b6825d0d92260c4c68139134e310c5b18d2f220a378c637920f0f76044c5c0404f9bc6013a004ca9901ca05240cd800b0012006404f818b23fa291c48b8a3b16de28f44c08199033e0b74ba2922b20b2319c2018de12736073491580b90dfe319c6f1939b02f624c204fc0e50016067c20180b9001216b404f40e5843e05240c8800b001203940e48233134e100c472882b245908ce0e4821f029203940c88c4316c620a466c41c9843e05240e4421f8172064400580091cfe027a0f9cde3045503960c883c10016002400c8add15da0cac8fe833116ae3c1c51e8a3b148e31d433189811a26245c12e896701c907260058009111228f46218191039244141e08c4716c614ac51d8c7515aa2e746898ae4839300640058191078200246238889147a310c5b1852b1302291c48b8a3b18ea2b74576832b1a2609744b3866301cb2e7420280e48323002c56141498016002404f80c30171039648a8261125a33cc99540b98032002c05c80e5030d02e600c800b001205240c880b90ab5064600580190392087a0a4c00b003210f2081c3df0291033e341812c8017002c06640a9881a49aa045caed216a29ba015cfd5009d006e666802a801703ac31a8a990016001c00c888b14762dbc51e8c43019e006c5838ae5268e3e0c6338b5903e6030c56a400b8c6a08cc067801b0d6a022c08188810032060c3a590e7096a1fcc39588e511c60a7c1fd8683032219c410b91f700163a1c054824b10e20e9c55740a9828202a2119c08b003208cc15388888467033c00d8a3d1886030c4b884190b3a1e8c118d31715a9022e31a8a99019e006c118888b0186022a118c0cf003628ec5b782dd0d6a502487382c7038e1fcc5a7833311c6023c2c2422ba96e04bc5c0421191124e5449689cb12ea290c0978a29057644c20f9d105286d05166868b4b150904f64ea812c826b1a3c80e40cf819e03aa099c6090c91033e09a80192bea04cc54c8b03160e0ab454095c714ce2d2c16e8145147a290c51d80cf188628345b7833301221fe46b88ea10d56241c49287bb117a148ca6241339532006409a95f5026608444458a3d148628ec5068b6f199240e45818b07055a299c5728ea105ba02649a39205066639dc38382f6826700640f581352bea107c2e6903916062c1c15688e316962ffc16e813d147a290c20780cf188628a488281330f7604bc218413581d604d41368019153240e45818b07055a2a04ae388e30f3a2ffc16e8145125e04f4521840f019e2834388854d22de04bc348413581d62a6420f81f30032060c31a836d03d640e45818b07055a2ffc44482dd081e0fec51e8a43019e310c51491050266146409a85128267248c75d8132843f074c0c941f38032521a0f7c477093610d42208540803318d400c41278eba182418684991fce049c276857303d9077e56891bd157907563548a3d1886284c45e87790c423a720e8c52907864ae20cec7a31b81058e0328b590a52147c4a4918482af2aac8068efe827f077c94f412d9886284c45e87790caa13ba094c81323b5037653d8adb0e7a087a035cb67241e3b5c912403387fe04b4405922480532a9c559850f14ed006606681f500321bfc36480291532)))) (q (q (q (ReplayFast.packedGroup 6 0x39cc05c84bf1b12195409ac26b1b8104ce0af805500021bfc3b886bd026a052411b888b0266056407b811f94763324894811e82b3002402a8001110212d40ab874b0dee06cc338415794762dbc51e8c430002337c55493d7262d04ce0048055111628f4621800100b204ca0a4c15f00aa00040618149012709ac049411f94be42d45554093911228ec0008093155e2204304858b023d05260af800101860154112814181262c1c39f8b00826b002400086bd02be01541ef81350e9601646f886f705a6469c24b848d0366009c5e684212bfe03b403b9667015a05340a0802f29ea060c227413582be000409a80550d7a05240a5c26b000208dc4458a3b16de2abc049888109d50526000815f07be00dc0354145801210840d5871a826b00241ef80010d7a057c02a80c307f201fca94887b110204d46c4826b01272abc533809315c904d61fc83df0d7a009423b814a826700a41184125a2522b72084c0a901f103ee00486b52f9d03e64458a3d180e310c2d793f4816b38b45544013815239447838115111628f451d8a131886004c99d83b9157e2af409a857902fa2ea440382290889004e5538aa91556004c55840a9958619642394069911631141184055801200043a880552e6202a4003888b147a291c62189170bde2abc3d180b50d6a0accbe7970300d2009c5618b05020231bc1d8844712ce030205ac007111628f462185ef0f462abc52389172e6205940008a41101e21541528f9d158502a6054805500021d4425a8253016a038679690e6814b1ad43a88881096a155c3728611014a309c2fa40b58b9a00045208a5318ea222c2ff82371e86028c02040a9801201540548007111628ec5b78001018602d41fb8324816b2abcb988165000e222c51e8c4300021abc56180ff267502a6000805523b2381202ac009008a015403540698ea2203c20590210f8e1acc10b9299260a13040f34055801202a40008055111628f46218751110212d4129805f0d6a439c02c85572e061cac372923d179a0dec3d18837107608c420c806880bf222c51e8c4300024b74557823100bd02a60048001008a0274035caaf14ce01ac572409d8012030c440822704a6162c304821d007a049402b869f25ba171c29d8a5308f658c44ff81950dbe2c0204dcadd06561382031c889188a3d12019c13302920272015c0090932020430b90bb0b9601ec244902303e100a65eb8b068003018c01481930342074c004802900c600040d28cbd03524962014cb03001200a4019806300021b24015809b07620ffc5ff80f91e721cf414c8a890cb20bd415f891081372adc39c8bff025e0a44202806480572a9c5659129169500a658180632e6200cc0008029015202d41d8802b0136222407d8a4d247e59ea015c00901520ec441386c90ee232f4015850f14f60b9491f84fd149902d6004800100c600ccb988029015203840f58cbd156a1aa421481588153002455382e52d12447c53c8cbd159100a600480632e6200cc00080a90052402404d888911161cc407d85ff149a4cec4b487a30caa178431983e2805302a40198001016a00a43af810902ad02a600480632e62000455382e52d1229e43af851714c201ac0848abe81370ffc51e8a470136310c48b933b12d24544054880b264e14ac5c040298066018c8068ab5005229dc52181d50e7a28343d987b110060192015c3ff147a291c04d8c43122e4cec015896881c300cc0318aa9005229dc32c857b147a31d439e8c471b82301c1e183c522a23cf46468065124e0ce4294894d0c36038205ad009000100ce00480b500c60004b98873b00662acc58c81bd2eea50f42ff814506fe0fd4021cad90c0e29aa019c009016a018cb98873b00021b245ff8ab700860ec41728f390e7a0a6454483f514de367c035803282b300245538aa914ee367c1fa8a5e81f72dbc92c961f0e020cec80640b580c6059405a80011606056420c80fb0e7a2a04004806302ca00041fa8237111628f451d8c430bde49643d180090fe632f43af8cc10ce6403442984d5023d03ee03180b5111228ec5b789bb0012018c58180010d9232f407d41598012001c4458a3d188617bc92c87a30fe6200458286b707be32f4095c75d01d103ee4448a3d188617bc5218a0d01f603e456140fb954e2ad45548c8d26a6275207cc3ff008502d6581800100c6496440090091609018e0759487155e03e403184090d5d018e00480f901ce000472c875d008a018c35b83df0f8e1bdc6158ded0366108405a40f980122abc00080f90e62056409581090532196402280fb147a28ec6218b6f16ce3fc445e88290e022c62095c0f90e622abc0008109001204ac02a888a82b303e40ac82ac81f7222c07d8739057d0566004841901f21cc455780011cb201140848055111628ec5b78e15011e018c05ac0090d6e1f1c16986b32e061bdc2468359016a06cc03b80ed2ccd0426004836b112e0c3207cc5cd155e222451e8a3b18862dbc0848159015205ecb87868905ca10245b391dd1c2a056c8a490ad125a24c404887710af6441c07c880c82f7222455780010257002472c8a3b16de04aa0acc159290d057e022800882b728ec5b78a3d0812068a0accb03001204240008aaf1112011472c80170eba10645218a0d022602d4031800900421d7420c8a3b16de1adc3e386b30dee) (ReplayFast.packedGroup 6 0x2b64032c389191a0192040c9630bb10086004815f0caa548c06f401582be059400a800101fe3bc401080810ea2050c03487a325ba22cc35e804c82871d440af8ac3000e149425a88810806347c60f818c8103000c0af8ef129025a8c1c98c47147a290c1318a0d1a6e2c043458ac3160601061e2841c8043057c010804101bd00860af8ef100025a8c51e8c4301be0024040872f2a3e195424a820725da07b4abc8021023a50640df40ff82be059400a8001027e3bc409880ff0ea205a4783811f111628f451d89fd1886284c5b78b01160a3e4c0a0c00b0d4622f408a800106fa3d849da80db003e24a48f989c912e6100c6638cd90f0205bc6994131a90204c479080010277046c05741319de25a8c51e8a47122e28ec5b78a43141a2b0c2018cc7249e31bc09893371602512c58192a902760ef209fc00907c202041fc86172606171c23a84770916009cabc81af09460dda00ac01501d5049606280d4802b00540af8827024a2c046748ef701bd04960af81eb016204940248ac3000e18fc5808ef70255005600a80ea8267222c6228206823700240648132815f002400080c907c20bbc210811b02810056004876b06ce00549e8815f07ee059400083e103d60bbc0578131023e4b747a8813f27d6091ca9d83a90d2a3c1a08fc009000203240998009000203241f082ef0842047c0a0d1911b0a370c638841b051605343c9879508721e34054863a815f0024005815f07ee07ac0928131110e28f451d89fd18862dbc05792dd040e2c043318661160a2b0c9398345080605bcb8e931e815f002400080c9015e04ce12194190d8a4bb43e58650815f002400080c902be07ac1fb813107c20d9c1778421023636146e18c710836050c145814d087202ba098c827158605a431f8b010257043c58141258012057c1fb8ad4823f002400092ed0ae600041f080c90f9610d44298cf90515046e0048887147a310c00083e107524bb4b6293150f9619540fc4109980e310c07240fd801210641f083cf05de04c207cc009016a4dac677405f80be2af2076c1c306ba075a06cc0d90e7e537a071ca7b06be298a070c3df0c8d02d67758886815b0d2c0eb40a9a2420022049c8150ade215a043cbc11e9d011600481dd04350006022863f0001017e1ad8a7a80b329a41ae8ac480af0f7c0954055820a2ba2022c00900020114028c34b14cd013e3ae8e90809700241b08a268083162c1cc4001800203aa018c0090e9a302428b81b90dce124c11e80832a5247ba009c00b111228f46038c4707de16da001c65915a9000602a8003010e000400980c300aa000c01880410396012c8798a3d188602a402f88bd0f4637c423d80f90552366405a404b801200c40008013018601040e5800318120bd423d823d02110106000801300060382018c0090002004c3a582d30186015400180312e62010487991a714762dbc02587a300b1012e004800100261d2c35a8df10dee125c24681b3004e108403b80ed0202599c6b580010026030c02a8ab7016a013a020c0090006000400982b305ea1e8c11e8051111500c600483df0e961664035811a80270154001804b25ba010402b80a3147a310c8f48f450062004a02bc00900aa000c025804100ae0d4c200826b01c622240318a3d075239444fe96a12329015e0b58a3d1476310c5b78f4524b2588436940418b9a012c00180010126015c0588ef70081024e025800300aa0004047d5831c09012e049804b011e015400180510147222c444832b02aa2d243008ae681270154014408f8096000435e8055110212d40478157111622242ff82370e62028c135408f800212d444086bd00aa2abc035826b057901ae1ef8ef7006d012e00480032e620154025806b011e020430b840104d6222451e8c4323d219546308f76811f000cb98805502d6047cad4406b80021af40019731096a1824702858b17e219bc047814f0e622b0ca818889055628ec0e38b6f2551012e00480010d7a015400183f907be01fca94887b110201ac13580e3111228f451d8c4316de47a432a930303ee1b4c3da8f63117e1a0c1d484d10956086418f8435171e012a035c00900020f7c1fc86bd00fe54a443d888100aa10040a0405980aa000c8798051947a310c2f7404f80062a9c5548aab2b764d14027403185524cec05a40038012015400080030f4600c402880c3008a08f402c4051801200c400187a300aa0114028823700b3222c51e8c43117a196402f405180120114001805500023ef404940318012000c3d18055000200c402881770362016402282371e0e0ea405680fd00d502b62c6800880a30024001800107be01443a580590fa61f448d3952f0b3201aa028c0090062011403583df00021af402a8037029500c6004800300aa00040618fbd02ee0f7c02280510281000e02a800102be04cc0018237111628f46038c430062017c2bd8659040e182c2d7405f824a2aa2018c009000604cc0af80550002017c35a874b00b237c437b91a7092e12340dd81b3004e108403b80ed2cce03f47b880ad006200bc71d90310516219c30140fd910219c202fc06b00af08dc02f40038266057c02a800101864b740a4800301fa002406185cd1102182402b858b02a23ddc2e386550a7637046c4826a829304cc00080c325ba057c02a81410012030c440860900ae)) (q (ReplayFast.packedGroup 6 0x27f4baa8b0081632c445868327161d023608b80b1011a3c8202ccd97002a2c3cad0805902d9025e6e088890caa28f404b85c2811b02c4413805303d60054000808d2abe029c51e8dc11886197432f88bf02562c3456291511e7a3234b6b412b82562b0a058c053002a00040bb80d1039e069c0ca813f1b2e2be4b208cef0db617fc500824914aa492a029c0530f6a2c343de882725ba1e8c0f58015000202b4bb58bff0806104456280b1296e08420a5c1cd0479014e0298b06826b0d740874053a5ba005409a814b00a6029a0d5c01514c22afc3028887147633240af414b802a04fc0534135826a4b743b881eb111228ec664814b00a601540af8189821e042a0afc01514c242d455f4055802a02ec02a4053a5ba00040d588b301a2069c11e80e700a5053e743818882974b7409f8b0303d62b0c0878b00827f162c00081ab02ee05a40a880d1039e08f4130825d091e140cb004135a5ba1e8c0f580150002028c58c8b11016203b40878aca81630fe4459817702d2054406881cf039a08f4130847704ba038475c8267091e3dca051c3f9000222cc00a81770356054c064819b039e009c1d0808308ea470a046c3f9116605dc0d581530192066c0138d850119005600a80ea8137002c53d407195b20c9c56d406d82e606f2015d7b9157d008679e81f2802b057c000817700e2008401580a30d6a04d40038015029601a439884c2802b008401581350396001c051800300e2057c00a80b10f46075c7788203147a310c4ef809b11821e9c3dd87bd00da077a09ac07101461ad4015802102be00540008177026a052c39881bb054d04d603880a30f461672051c02b0042057c00a80a3000e09d40a580d900d1028e010802b000601c413a8ef7026900ae000807102ee00ac35a8015160e028c398874503762a02051c0a3004200041f0807102ee00ac2cc8015160e001c0af8887016a28f41d48c0718862cd49a3813e8147008400083e100e205dc0158599002a2c1c0af87a30f7a075c7788203147a301c6219347003100ae010807102be005413a80a3117a294c63a81351dee001c015413582be00547788134814709d400a815f00422c04583873f0146001c97380b5147a301c62193470d2a04fe56183c30031028e5808015160e1cfc32a815f00020f8403888810832028c7788889147a284c0f482391609028e77b80708057028c06c8886804300ac09f815f029e3bc400a826b111228f46218275004222f213ac015005109ce23b8475034a058c013405b8f46016c3d2427182ee0f841fc887a80db02c44e98111003e24944e4893b075601b209fc13f0001048e5218a0d073900e61f0803880e3057c00a97668017002c09140678016019a004c07100110076005801c81af035c0044085810a0022137c00b05f905860b0800880eb01d4004426d8bae0022134c64d0011008e011800884cb193c00442618cd60022059c0b300110976336800884af183c0044251939e0022029c053001101ce0398008849b32f4004424b8aa60022124c42d0011031e0638008848f12fc004423f9d2a002211ec4cf001108e61ab8008846b289c00440d181a20022119d15b001108b636880088453212400441f183e20022113c00b21b1089671e80088443137c00441a7834e002210fc2a3001102de05b8008843b0b4c004421b912e002210cce81001107e6373800880ef01dc004400f801e00220fac38d0011079e8c8800883c73ef400441d7856600220e9c23d0011073e6c48008839b17a400441c98c8a00220e2c397001106fe2dc8008837b002cb8e41bba66600220dcd64b001106d600591f283671c2c00441af942e00220d5d163001106a65018008834b55e400441a3843200220d0d3b10011067ea218008833b002ca3e419ba5da00220ccd2ef0011064e74780088323370c004418d981200220c5ccb90011062665b80088107020c004418796d200220bfc31d001105f6191800882f70c7c004417785de0022036c00b00d905be1ec800882d30f3c0044163837600220adc1b5001105660dc800882af06ac004415186c200220a7c00902be0fda0a5c23114a631d431f88888293039c0524015802a03aa02bc00908320f840b282ef0d6e03240948057076a10ec3c9828a8287002417788b30d6e0794b2589ce814b029400440cb95d2032c2bc8fd281972ba456c8b170af22fcc26640a582361084700403b801619642bd800106fa28f463a8c071886277c98b923f26a63cf41318c6f0f724ae419c85290a3e16d4903803b1fc101f64448a3d18864d4c79e9317247e098c2bd8659180e277c000837d080a5c048a88162802b0024000815f002a01f417a8ef10056209c05880a5000e222c51e84e115a9029600480cb02be005417a8ac31502100c39e80a5160503a6540873d1605032e0048015005600040af807d0006059417a8ef10eba22246238dc1147a098c3d18c4315aa2b0c69b8f3d08061a243dc88e5160a1fcc81988b301d101f6004816505ea0bbc03e87c70d6e046c064804f00ae108406585bb290901f600483e102ca1d7417a82ef00fa21d435c86bb039e128c1bb966714064fc42e992ed0fea0e2c29c407d80120f843ae97032f9e4bb401380ef00fa07c45014015802a03aa020cad91e7a010207fc38f16b1017ea4086591586197453d8ad700be) (ReplayFast.packedGroup 6 0x15411b88871476018400d810504a62b42030c01500aa08dc000800d027501560068045000205dc01188b300b20054aaf80539476332403840458002028c036400d802a00041be841f001a08dc4438a3d13fa310c02992dd040e02d408a804500aa042432e8ad715b6018453d4055801a014c0228015046e4b7405a8887147a310c51d8b6f142627f45828b011f1a0502022c015004608dc96e80b5110e28f46218207022a00040b4841f06fa1d4c0a88ad5008a042433083e1036a093c0d4978d01ea128c0d98bc10d7e3d3c12287270972321c114405380ca005402980170ee2008c006800100aa070406480b701030dd4adb406584a6008a029c771002a003411b8ad500360652006c023001a017c96e841f00020df40298007110e02d451e89fd1886081c08a8065001a008c02f8015002e00040b48177010256dc209875128ee0dd42b884b32062139c2df817c81030004011805f07c2061c1149339042e01e607a875128ee03cc61884af0945014e0118053028e221a032c65d15022c045828061826e06d202fc00102d200540bb875302a203440e781cd059e078c0fa80932b6e053c0fd400d800205a4011801502ee1af4407816d0426031c7c6805f0f463b8c6e080830caa05f411e8121206251dc006405f8426099418995b7047a020c10740598d7a22042c5822d04a1014e04e8006808300545b2801b057e1ed405740238082017c01192dd00a602c498c80648083017c01192dd00a600540208081068e0164030888d07263c1c51e8a430cba197c1e18a0d1a7a01e40628b1681030234020c05f0046365c96e8053002a010405d8089010200547c640818bfe005404b94a90c0a1a1410240418b16010202fc0cf00be02b40298015068e223451e89fd00462c1458080811aba2b52040c053002a0d1c4468a43141a31d496e80b500c20f0c6cb8b0515aa020458140cf80a6008c02f80ad083e04fc058c01501c6037456c40ad802a08da02fc00107c2008c6cb92dd00a600540bb83f900be02b41a3888d147a02c40fb80f88163365c96e8b0d161e56840678e9c80c3014c00a834700c22b12056c05f011b008c0298015083e3e344468a43141a561c030c88d147a27f46218d9725ba014c000837d072602d406d93b5022a06d202fc3f90083008c6cb92dd00a600547c685ff012e2c02011c1170ee2008c020805f002a558c443801b1476298c85b8ad080bf0234000811b084203240b481888083008c3b88053002a01841a396a3147a290c50680ad00be0e4c62382630162006c55e804115ad02c60298015068e017c623839304c65a8c51e8a43141a43c41e280af00f2010e00a8042815f0054b8240ad80c2023601180530261019600a8f8d2d4501860008771004603f402ac015046e006c56a4023904e00044598771002a014c03083472d4628ec032806d0046015203ccf3d0839008e0d58053002a0d1cb518a3d148628344ef800100f2311c57283a9004501e64fe865f15ca2c045408de521aa1072036c8b302ee0fe40a980c9033601e40f34065800201b40308053002a0d1c046865d15862c0c580806515010236029801503ee0d1c00088b302ee0e4c62387a30752098475c953b00f34ce40d1406d8b1622cc0bb81530192066c6c281e7030208ec1174061802a014c7c696a31476332403080e700da01c600a8fa701e101b600088b302ee3d5c0b4801507f2032408d81b7047e0962030c053002a00047c6841f06fa03f40388393188e1e8c58087bf033a0404304806d00c101c632a860900c101b60f680250a6214ec978822480c3173400088b31eee020c1238f7f0486087ca42401fa5ba081c0468ad2803715ec32c800106fa221c08496c51bea28f41e283c3180e310c4ef923b117a14a400f890b1392253490384590035014e02981eb002a02b403092dd1b2e01b4413807101da02c40e1888900c637046bf83c5078628f451d8661037a27f462181730b4624d2036c0611b2e4b74056805303d60054053955f1b8228f44fe8c07188622fcad1810f026a04542d18afd01b633bc03692a480c3045c3b880ad00a607ac00a8827015e029caaf8a3d180e310c09a86590af648fc45e8263021e1384084923b21424d4c0308529257201e417386ce821f04d400a90f10c0e29a40878a6a826b00545318abd15ae04d456c40af800202b40298015023608dc05740ad80a6005420f8ad5015a558c0dd813f9b2e4b74000837d110e02d451e89fd1886284c10386630cc204fa0ddc01500a602b4ab18ad5083e04240ca81168213221c51e8c430cb2042445e4195800200540a88169028a03240c4c1b7274202da056c41f00a62b540568189002a01420c4cd9725ba00041be88891b8228f4331866113fa310c50988bf027f06d406d8255161a2c3cad0964c815b014c56a8015027e02b432c80511b8102b6000816d1166005407e8181015a19546e0416d9166104c1208228827f014c56a841f002a04fc11b81098af61964000837d110e5b146fa8a3d04c614a4084413f800203f4014408d8cbe197436d80db037a05cc0b889350b0218943bf8aea80a7014c0468f208257370445f81150b3e036c13786db124a06f44db80050909023608b877100a602340f58015104e028c0d580a72abe28ec0c4805480a700040d38195011a014c0038887147a))) (q (q (ReplayFast.packedGroup 6 0x2b24b0f86a91a8a258c208810c8083222451e8c43180e00143648659247e4c5c131803b26a6010430390a10a52023495c4041802a29ac0208a6c8077167c00a90f1006d00b62cf8827147a310c60386c9002a00040bb88b3049a07940dc8b4f005a48fc1d4825700ba5e3491d83a10c0e43c41fd803a805b1f1c45986b7025209340648057030210ec14585310335008e00680232d8601940118223005901064008040805b0fe40328023001a2b0c581888900020f845218a0d147a284c1be8c8d15ca3fcc58289f51bca426c34186a91a8a1284096802d121a1ecc4b989c905050196011800d2d8601940144025804a058c0cc4065802a00040028139009305643af826d02f21fa404181a48083290c5068c8d13aa0752011c00d1112290c5068015000a093400b86b70f8e00040fb900915b21d74089804f043a066c1108026801b00340028001032622245218a0d042900360118001083e209c002800d006e03f40a44037911228f46218c0700020df432c857b247e01246e090a1031e00be294819c804700140008193111228ec6648023016200bc03883f901ce09c4125821b04e61722017c0050002064c01180b1002a005c0938029813e0012011c02315a9006e00081930035008e80480048037039c0a1400d802a402411b400b8af6181c1a1400581d60054006800b046e221c51e8c43000a006c10380230cb200a2011c015001608dc4438a3d1886006c0068f450752001400083e1010a00041f0801b002a002c11b8887147a284c006841f00462b5c56d80d715b9008e00a8005001a002c11b8887147a284c5218a290036310c1038f451f1a008c08a800106fa19840da825b005e00da011c00107c2106432a8b05160e07a4580401b800a003400a800b046e1dc4011801b0053038c56b809b15b9008e00280150046002c11b8887147633245b78a3d188600340008177008201940fb8029016a22f41d48067084209f40bd40678caa005411b8067000222cc00a84ab04ce1344bc69277086a067c0c240658082000400280150046002c11b8887147a310c006816904d21e8c45e865500ca01860b488b30842090ca0c8e9b08d218e4adb40418046000444084190471007e459816d04d238c40c04005802a002c11b8887147a284c62189fd147607ac0028041040e018400f86590959018600a800b046e221c51e8c43001a01047a2806d040d01060308015001a002c11b8887000a029c51d8cc90ee201cc020808b02be02d401f809280e7000401180630016005411b8887147a310c0028061147633245b78421005222f432a803900cf1a0c2f18ae51d6e299a014c00d0051018e35e817702ae0774b794061800a003400a8023001608dc4438a3d13fa28ec6648a431452310c000837d083e2b540a88109028a007496e8f45040e045433081b504b6097c01b85a301b64c7c8338b1f14da0d2c0504037961e41a45fe8b10805f221c51e8c431e8a097c1038661022a4b744fe85a301b64c7c83380a1163d007600083e1002a05b413487a3117a195413390a70d062b947948a66800b07ac00a800b046e221c51e8c43001a00740178207000a2b0c32c843e800b00540058237110e28f46218207001a3d144fe8a13000900be00a801d014e07ac0068023001608dc37f8771005e006c56b806715b900be01180011166005401b401d83d6003400a800b046e221c51e89fd1426310c20f8ad5021200747a28005040d0076000800b002a008c11b841f15aa042405e400b803a01842cf800d002a3e345408b0100162c1a00ec01d0112018200ec01d001a008c000802f001a00740478022805f162c440817702d2054406881cf034e07d40bd800f091e12ec23c820d03fa13ec29895b710420924224802f00e5018600e800d002a01847c6806325ba2c044448a3b16de28f45098c4313fa050458240618046007400081eb00c20fe40bb816902a203440e7814b04ba025e22d867a80130fe400083e1002a2204059827117e202e435f819b0011007600e800102ee008c45980590111024e1e180208113001c0298886803b00040bb80231166016435e800d002a0fe402a801d1f1a22246e08a3d0caa310c45f83a9011201960c1806481130004459801502ee07dc0d19339204e0ed43d08435037d019635e8001116600540bb816d04d2099c0ec868312d65a2c75188e71e4e386200ec023002a000402d80a703d6003402a8177116601642cf86ff000e221c51e8a3b13fa310c5b7801d160222fc1e188bd022a005403293b514ce2b944308de080cb167c492826f032e04aa00ec015014e2b1400e8aca80b7078c13440558d7a09c41fc81770f46016c134927701ea015423b84750336150c01340559166099c26e8c71086a0722006c015001a015496e8065046e221c05a8a3d1886081c08a80890cba2b0c32c83c315b602360628d3c8113003400a8089068e015496e8065046e02d44438a3d188627f451d8b6f14262c140a08b008113015400a8065046e221c51e8c43040e4b7405a806d93fa284c0f58005822a4b745828b01263e1a8c12f93b51a7a06f44e1800502e213da032c00102ee0154006801500ca0d1c4448a3d03ee2c040d78b0480cb07ac02a800d00c34b7400a955f147a27f462180a7160a2c046e08f610d46149c0954055904e008c37f80150ee2) (ReplayFast.packedGroup 6 0x143988015000e011c05f8e7310de0b2c0054025801a00040bb88b300b20092014c0090caa0084006803d01bd009601080de801300840068015008a00240538025000e04ca012c021001a011496e80090caa008400a80a707f200340028731000205dc0b280071e0e0ea401180f5178200942e2817b02fa172426a820910b500961fc800d000208cc0418271004a056c0ab8027012e128a012c00d000203d45e080050e6205dc0bf80790e4607fc037402387c205dc6c2819118e212aa010c00d018e017a006c005001a0ab200cc0050e62005400086b7043a1f1cb81804f0336009c0fb8220801b00340748004801b00341268f21001a0014000819301d1004e36a8b00801b3d44002400b8c12162c0028731000205dc1f3800b0336009c08e8f3f1b0a0644245841b029a02a2005c6090b1612542b985c706d2003a002c0eb0016001431f8001002a064c7c6400b800a005400681d30026006401480230042002a011c0290046006400980151112001400681d3147a310c60386c9104e00ac01f802500ca2b6a015c03b1579008601f8889147a310c0108b1f004b031406a844724e1008e00c8013083e00a4011800b805604bc4448a43145228f4621800106fa002c7628dd90fee0454012402b80662b72005c889147a310c00a800106fa2c7c5368adb025e48fc0059316804700a40068005083e006400a81d3104e00dc56a401980320034002801301860014000817707c2166400a8889000a074c51e8c4315862c147fe8ae51a6e2b54347868d26a601c200cc00d00020f8400281770b3200a40118018804b4d040da4019802622245218a29147a310c6038b07268e42349a0801880470034002874701f600a400083e102ee16640258169083e004c00a8889148a25140e98a3b1992290c4898a3d1886301c5728b0514ce2a0456a90a71cc602646898def1faa177c06084471a7a127c4a788bf02ba4e6493d81c700ba1ca430e81f11cbe087a005c00b0339004e002800d00261dc400a81d30dfe22240008023004a00c401a802b01ed00d64448a3d1886301c000837d025e008455e8abf247e089c98b4021807e0082018c005111200340118025002600540e98a3b1992057c01f9009011600869a28020804b004c00a81d3000200ac012802d947a310c6038b071586378c9a28018804b000445986b5002a05dc138802d03ee0094018816f0106095a018c6b5235607e4013871503dd00b601887a303ad00ae45986b50e8e09343e381650099008e002800d0026000400a888903a628ec6648a3d1886301c1be841f0036008c045812f0052010400a8ad1216a298a014c00d01860012011c0011166001403082690f461f448d58dc1004603bc32a8166803705dc02588b30d6a102c3a387c7101e085c35982690f2e1ca47768b510155004e00088b3002a05dcaff80592fca05d40d081b9048607840fb821f006a05a444c9419023207c2006c0050002003400988892292006c0c9812280375c04bae8327289d004e0068889147633240028015000205dc00980e71bfe00a4045801b08c61a14015401b800200140bb801301ce37fc014800d111228ec6648015011604bc51e8c43180e0df420f8193003600b4ab18041a47e4c5c13180e4805322cc0bb84210372090c0f281db00ae064c0cd953a80271dc40068889148e245c51e80050d92004c02084630d161a240148067025e01b401f8de300862ffc03e85e480db2224231868b148628a451e8c43002a2af48368a6126824d1c005822a80cf310c603801515962b7415f935300cb196491f931703a24282021d7011f2e2e02020c013001a222451e89df1886301c002800106fa107c0c98029005a19642bd923f262e098c01991fb296e06740728111020e010c2da94d917fe4d1c20880fe8067005415f8036805b2b7456c90ad296e2ffc9a38411008224c2014c0050026003401940138b9a00344448a47122e29144a28c75000a005400084190052167c00984630d0600b4032806700460fec39d8bff285a31bc6f18a6b00da2d62033c6b7116610d43e880e125e20a2c7b384a280cb167c00a90f12442010a016c015163229bc56582bf289e3234036922480270034014859f0832001435b80011166222451e8c4306fa107c0c9816d03ca060421d802d037219540d68dc1188e1e8c1318b0723f60674009810108f6040c01384a3086a0a2a02bc6b70fa21942014c02915a9010653d801514c6222451d8b6f14862834ad28c5d1d421c443558907012238da016c005002a027c11b4023833622cc0bb8191073e03bcaa4400d801a008c0168041002a29944448a3d0b3e28ec6648c4300ae0194065801514ca222451d8b6f00ce2bacbae8de1013223941d187092551019e4448ffd147a310c9a98a43141a1aa488f8963080e01c2020c023002a00b4532800d111228f46218c07000a00040bb80e7014a48fc033923a805b008c0068889000a00b40204071925a2d642238dc11e0e1984296406d802a00040bb806c808317344138889148e245c5228945147a310c0028015000205dc02083e108321c64341805726a6019430380731ffa0224b8080708113290c5068a3d0d52200409e4073802a01940008177162e5d746468071a44a01b64b3809500cf0ea402e825680cb00546b18a6a80af290c5068a3d158e)) (q (ReplayFast.packedGroup 4 0x73c0a5807b03ea003c0c184af0cf654c427d820b0895002e0038005001a00540008063001608dc0aa8201147a28ec6038c431992007406c801f262e196400990a0803f00540068237000e01ac016401d802a08dc000837d083e007491d8659247e22f48508111005d00760068001003e108400e400b801a001c0028001116600540bb8059001600840b58a3b1992022c39f810a80430004006806300f605dc0e7814b092a003c281851a801700040bb800d11660164031807b000e005402a805b00fe05ac251800f147a599c6218f71117a195401c40078002001c0c9800d03ae1e8c0ac87db034a1ad40028731179206341268049091a01dc1638024800f001c005802100464b7400a8237014e4a0c0998f07147a1964561865f0786310c0928ada80470084005800d04a6037a010c02125ba002c00a8007046e029c0998f070caa0ea40118025802a029c11b92831476332451e8c431e0e2c145338ae51586379404c83c315aa429c84e87b88047003400287310002220420c82c7096a008c07a80870945008600580050e62059408f400b800e2b5400a823700161964010805102650086006801504a60144029888a801700040a8800707c20654004c00102d200540bb818b02f65e3403a4007805200240108015014e0094099800d0042) (q (ReplayFast.packedGroup 3 0x1c7c6800b001a00240e980690006222c3d18a3d15aa377460390a2802300143988009001a03ec35a9703004e002c00a8007002e00040bb83e10b3203bc0e08081030d003e0048007001a000400d80188017002c004c0071f2a0012003c009001600040ac800d03ae063429e81a5002a074c0c98007250628f4621819b0f46123400781b102c208c41f0400f8002056400681d7031a14f40d28177046a001439881750431002e061800c8013001c002800b0012034c0084009800e00140078155002a08dc005800102a2080451e8c43040e19641f08008801f002c00391a3000a0034398800102ee05a40688151034e) (ReplayFast.packedGroup 1 0xcd01d6000400382a700090006001800f000a1cc4004800d01f61ad4b8180270002066c0058007002a02140fb8867038a0882001c011002a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438909 : (runProg 6 (evenMask 217) (s2438909,get4 s2438909 0) p2438909).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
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
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h48 h58 h59 h61 h63 h64 h91 h100 h112 h122 h127 h191
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have good : Claims4 f s2438909 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u63 Z2817 63),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z983,Z3780,Z983,Z983⟩,(R u27 Z1540 27),Z2226⟩,⟨⟨Z463,(R u121 Z3039 121),Z463,Z463⟩,⟨(R u7 Z1120 7),(R (R Z4040 u48 48) u112 112),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1701,(R Z2381 u112 112)⟩,⟨⟨Z633,Z3318,Z633,Z633⟩,⟨Z1274,(R (R Z4140 u48 48) u112 112),Z1274,Z1274⟩,Z1883,Z2601⟩,⟨⟨(R u65 Z821 65),Z3564,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1450 u61 61),(R u57 Z2076 57),(R Z2726 u61 61)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z2856 u127 127),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1002,Z3824,Z1002,Z1002⟩,Z1589,Z2278⟩,⟨⟨Z501,(R Z3099 u122 122),Z501,Z501⟩,⟨(R u71 Z1156 71),Z4059,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1760,(R u57 Z2490 57)⟩,⟨⟨(R u70 Z673 70),Z3372,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1319 u122 122),Z4159,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u6 Z1918 6),Z2639⟩,⟨⟨Z860,Z3602,Z860,Z860⟩,Z1477,Z2121,Z2752⟩⟩,⟨⟨⟨(R u1 Z379 1),Z2893,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1045,Z3861,Z1045,Z1045⟩,Z1628,Z2313⟩,⟨⟨Z559,(R (R (R Z3181 u58 58) u61 61) u64 64),Z559,Z559⟩,⟨Z1193,Z4093,Z1193,Z1193⟩,(R u100 Z1826 100),(R u121 Z2529 121)⟩,⟨⟨(R u71 Z717 71),Z3425,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u27 Z1380 27),Z1952,Z2660⟩,⟨⟨(R Z895 u66 66),Z3651,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1494,Z2161,Z2771⟩⟩,⟨⟨⟨Z425,(R u57 Z2927 57),Z425,Z425⟩,⟨(R u6 Z1076 6),Z4019,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u1 Z1655 1),Z2346⟩,⟨⟨(R Z601 u5 5),(R u63 Z3231 63),(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u57 Z1225 57),Z4121,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u100 Z1842 100),(R Z2567 u58 58)⟩,⟨⟨Z771,Z3500,Z771,Z771⟩,Z1412,(R u71 Z2002 71),(R u100 Z2687 100)⟩,⟨⟨Z937,Z3724,Z937,Z937⟩,Z1518,(R Z2196 u59 59),Z2794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u63 Z2823 63),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z988,Z3786,Z988,Z988⟩,(R u63 (R u27 Z1547 27) 63),(R u100 Z2251 100)⟩,⟨⟨(R Z471 u66 66),(R (R (R Z3074 u58 58) u59 59) u64 64),(R Z471 u66 66),(R Z471 u66 66)⟩,⟨(R u7 Z1127 7),Z4044,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1720 100),(R u63 Z2396 63)⟩,⟨⟨(R u6 Z642 6),Z3323,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1292 u58 58),(R (R Z4144 u48 48) u112 112),(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1890,Z2613⟩,⟨⟨(R u65 Z830 65),Z3572,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1455,(R u57 Z2083 57),Z2730⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2860,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1019,Z3829,Z1019,Z1019⟩,(R Z1613 u64 64),Z2289⟩,⟨⟨(R (R Z521 u67 67) u91 91),(R Z3104 u122 122),(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,⟨Z1170,Z4079,Z1170,Z1170⟩,(R (R Z1771 u3 3) u36 36),(R u57 Z2499 57)⟩,⟨⟨(R u70 Z679 70),Z3378,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R u27 Z1333 27),Z4165,(R u27 Z1333 27),(R u27 Z1333 27)⟩,(R u6 Z1924 6),Z2643⟩,⟨⟨Z872,Z3616,Z872,Z872⟩,Z1481,Z2130,Z2757⟩⟩,⟨⟨⟨(R u65 Z396 65),Z2899,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1054 u69 69),Z3866,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1634,Z2323⟩,⟨⟨Z564,Z3187,Z564,Z564⟩,⟨Z1200,Z4097,Z1200,Z1200⟩,(R u100 Z1830 100),Z2541⟩,⟨⟨(R u71 Z726 71),Z3443,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u27 Z1384 27),(R u7 Z1973 7),Z2675⟩,⟨⟨(R u27 Z900 27),Z3670,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1500,(R Z2168 u122 122),Z2781⟩⟩,⟨⟨⟨Z437,(R u121 Z2936 121),Z437,Z437⟩,⟨(R u70 Z1091 70),Z4025,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1673 65),(R Z2355 u48 48)⟩,⟨⟨Z610,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),Z610,Z610⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4126,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R u100 Z1849 100),Z2574⟩,⟨⟨(R (R Z790 u72 72) u112 112),Z3512,(R (R Z790 u72 72) u112 112),(R (R Z790 u72 72) u112 112)⟩,Z1416,Z2011,Z2691⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z3742,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,Z1523,Z2206,Z2801⟩⟩⟩,⟨⟨⟨⟨Z141,Z2835,Z141,Z141⟩,⟨Z992,Z3801,Z992,Z992⟩,(R u63 (R u27 Z1553 27) 63),(R u100 Z2258 100)⟩,⟨⟨(R u27 Z477 27),Z3083,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u71 Z1142 71),Z4050,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1725,(R Z2404 u48 48)⟩,⟨⟨(R u6 Z650 6),Z3333,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1300,Z4149,Z1300,Z1300⟩,(R Z1901 u69 69),(R Z2619 u59 59)⟩,⟨⟨(R u65 Z837 65),Z3578,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1460,(R u121 Z2100 121),Z2739⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z2884 u64 64),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1031,Z3837,Z1031,Z1031⟩,Z1619,(R Z2302 u61 61)⟩,⟨⟨Z527,(R u121 Z3148 121),Z527,Z527⟩,⟨Z1178,Z4083,Z1178,Z1178⟩,(R u100 Z1777 100),(R u57 Z2506 57)⟩,⟨⟨(R u7 Z695 7),Z3385,(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R u27 Z1345 27) u59 59),(R u70 Z1940 70),Z2647⟩,⟨⟨Z878,Z3629,Z878,Z878⟩,Z1485,(R Z2140 u58 58),Z2761⟩⟩,⟨⟨⟨(R u65 Z405 65),Z2905,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1060 6),Z3875,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1638,Z2327⟩,⟨⟨Z569,Z3199,Z569,Z569⟩,⟨(R Z1210 u72 72),Z4113,(R Z1210 u72 72),(R Z1210 u72 72)⟩,(R u100 Z1834 100),Z2548⟩,⟨⟨(R u71 Z732 71),Z3470,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1388,(R u7 Z1978 7),(R u100 Z2679 100)⟩,⟨⟨(R u27 Z907 27),Z3707,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1509,Z2179,Z2785⟩⟩,⟨⟨⟨Z448,(R u121 Z2940 121),Z448,Z448⟩,⟨(R u70 Z1099 70),Z4029,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u65 Z1681 65),Z2363⟩,⟨⟨Z618,Z3303,Z618,Z618⟩,⟨(R u121 Z1251 121),Z4130,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1860,Z2583⟩,⟨⟨(R u1 Z798 1),Z3521,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1420,(R u100 Z2043 100),Z2700⟩,⟨⟨Z975,Z3754,Z975,Z975⟩,Z1529,Z2216,Z2805⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z2844,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z998,Z3811,Z998,Z998⟩,(R (R Z1583 u91 91) u127 127),Z2265⟩,⟨⟨(R u27 Z484 27),Z3088,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u71 Z1150 71),(R (R Z4055 u48 48) u112 112),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u100 Z1733 100),(R (R Z2431 u112 112) u127 127)⟩,⟨⟨(R u70 Z664 70),Z3341,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1309,Z4154,Z1309,Z1309⟩,Z1905,Z2629⟩,⟨⟨Z849,Z3593,Z849,Z849⟩,Z1468,(R u121 Z2107 121),Z2748⟩⟩,⟨⟨⟨(R u1 Z370 1),Z2888,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1037,Z3854,Z1037,Z1037⟩,Z1624,Z2306⟩,⟨⟨Z555,Z3158,Z555,Z555⟩,⟨(R Z1187 u8 8),Z4087,(R Z1187 u8 8),(R Z1187 u8 8)⟩,Z1784,(R u121 Z2522 121)⟩,⟨⟨(R u7 Z703 7),Z3412,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u27 Z1376 27),(R u70 Z1947 70),Z2652⟩,⟨⟨Z886,Z3641,Z886,Z886⟩,Z1490,Z2150,Z2766⟩⟩,⟨⟨⟨(R u65 Z412 65),Z2909,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u6 Z1069 6),Z3881,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1647 1),Z2335⟩,⟨⟨Z577,(R Z3206 u122 122),Z577,Z577⟩,⟨(R Z1215 u72 72),Z4117,(R Z1215 u72 72),(R Z1215 u72 72)⟩,(R u100 Z1838 100),(R Z2562 u58 58)⟩,⟨⟨Z751,Z3489,Z751,Z751⟩,Z1392,(R u71 Z1994 71),(R u100 Z2683 100)⟩,⟨⟨(R Z921 u3 3),Z3716,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1513,Z2188,Z2790⟩⟩,⟨⟨⟨Z454,(R u121 Z2944 121),Z454,Z454⟩,⟨Z1105,Z4035,Z1105,Z1105⟩,Z1687,(R Z2376 u112 112)⟩,⟨⟨(R Z627 u69 69),(R (R Z3313 u112 112) u127 127),(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1263 u91 91),Z4135,(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R Z1875 u5 5),(R Z2591 u122 122)⟩,⟨⟨(R u1 Z806 1),Z3548,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1425 u91 91),(R u57 Z2067 57),(R Z2721 u61 61)⟩,⟨⟨Z979,Z3771,Z979,Z979⟩,Z1533,Z2220,(R u63 Z2811 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2819,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z984,Z3782,Z984,Z984⟩,(R u63 (R u27 Z1541 27) 63),Z2227⟩,⟨⟨Z466,(R (R Z3050 u91 91) u127 127),Z466,Z466⟩,⟨(R u7 Z1122 7),Z4041,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1710,Z2382⟩,⟨⟨(R u6 Z635 6),Z3319,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1275,(R (R Z4141 u48 48) u112 112),Z1275,Z1275⟩,Z1884,Z2606⟩,⟨⟨(R u65 Z824 65),Z3566,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1451 u61 61),(R u57 Z2078 57),Z2727⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z2857 u127 127),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1003,Z3826,Z1003,Z1003⟩,(R Z1609 u64 64),Z2280⟩,⟨⟨Z504,(R Z3100 u122 122),Z504,Z504⟩,⟨Z1158,Z4060,Z1158,Z1158⟩,Z1763,(R u57 Z2493 57)⟩,⟨⟨(R u70 Z674 70),Z3373,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1320 u122 122),Z4160,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u6 Z1920 6),Z2640⟩,⟨⟨Z863,Z3613,Z863,Z863⟩,Z1478,Z2122,Z2753⟩⟩,⟨⟨⟨(R u1 Z382 1),Z2894,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1048,Z3862,Z1048,Z1048⟩,Z1629,Z2315⟩,⟨⟨Z560,(R (R Z3183 u58 58) u61 61),Z560,Z560⟩,⟨Z1194,(R (R Z4094 u48 48) u112 112),Z1194,Z1194⟩,(R u100 Z1827 100),(R u121 Z2531 121)⟩,⟨⟨(R u71 Z720 71),Z3433,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u27 Z1381 27),(R u7 Z1965 7),Z2662⟩,⟨⟨(R Z896 u66 66),Z3661,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1496,(R Z2164 u122 122),Z2776⟩⟩,⟨⟨⟨Z431,(R u57 Z2928 57),Z431,Z431⟩,⟨(R u6 Z1077 6),Z4021,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u1 Z1659 1),Z2348⟩,⟨⟨(R Z602 u5 5),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u57 Z1226 57),Z4123,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u100 Z1846 100),Z2568⟩,⟨⟨Z777,Z3501,Z777,Z777⟩,Z1413,(R u71 Z2003 71),Z2688⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z3733,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,Z1519,Z2201,Z2796⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u63 Z2824 63),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z989,Z3787,Z989,Z989⟩,(R u63 Z1549 63),Z2252⟩,⟨⟨(R Z472 u66 66),(R (R (R Z3075 u58 58) u59 59) u64 64),(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u7 Z1129 7),Z4045,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1721 100),(R u63 Z2398 63)⟩,⟨⟨(R u6 Z644 6),Z3327,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1293 u58 58),(R (R Z4145 u48 48) u112 112),(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1892,(R Z2615 u59 59)⟩,⟨⟨(R u65 Z832 65),Z3574,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1456,(R u121 Z2093 121),Z2733⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2866,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1022,Z3830,Z1022,Z1022⟩,Z1614,(R Z2297 u61 61)⟩,⟨⟨(R (R Z524 u67 67) u91 91),(R u121 Z3136 121),(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,⟨Z1172,Z4080,Z1172,Z1172⟩,(R u100 Z1773 100),(R u57 Z2502 57)⟩,⟨⟨Z682,Z3380,Z682,Z682⟩,(R u27 Z1334 27),(R u6 Z1925 6),Z2644⟩,⟨⟨Z873,Z3619,Z873,Z873⟩,Z1482,Z2132,Z2758⟩⟩,⟨⟨⟨(R u65 Z399 65),Z2900,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1055 u69 69),Z3868,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1635,Z2324⟩,⟨⟨Z565,Z3192,Z565,Z565⟩,⟨Z1202,Z4098,Z1202,Z1202⟩,(R u100 Z1831 100),Z2542⟩,⟨⟨(R u71 Z727 71),Z3445,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u27 Z1385 27),(R u7 Z1974 7),(R u100 Z2676 100)⟩,⟨⟨Z902,Z3689,Z902,Z902⟩,Z1502,(R Z2169 u122 122),Z2782⟩⟩,⟨⟨⟨Z440,(R u121 Z2937 121),Z440,Z440⟩,⟨(R u70 Z1093 70),Z4026,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1675 65),Z2360⟩,⟨⟨Z612,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),Z612,Z612⟩,⟨(R u57 Z1234 57),Z4127,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u100 Z1850 100),Z2577⟩,⟨⟨(R (R Z791 u72 72) u112 112),Z3515,(R (R Z791 u72 72) u112 112),(R (R Z791 u72 72) u112 112)⟩,Z1417,(R (R (R Z2033 u8 8) u36 36) u48 48),(R u100 Z2692 100)⟩,⟨⟨Z951,Z3743,Z951,Z951⟩,Z1525,Z2213,Z2802⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),Z2836,(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,⟨Z993,Z3803,Z993,Z993⟩,Z1562,Z2259⟩,⟨⟨Z478,Z3084,Z478,Z478⟩,⟨(R u71 Z1144 71),Z4052,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1727,Z2419⟩,⟨⟨(R u6 Z651 6),Z3335,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1303,Z4150,Z1303,Z1303⟩,(R Z1902 u69 69),(R Z2620 u59 59)⟩,⟨⟨Z840,Z3579,Z840,Z840⟩,Z1462,(R u121 Z2102 121),Z2742⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z2885 u64 64),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1032,Z3839,Z1032,Z1032⟩,Z1620,Z2303⟩,⟨⟨Z549,(R u121 Z3149 121),Z549,Z549⟩,⟨Z1181,Z4084,Z1181,Z1181⟩,(R u100 Z1778 100),Z2511⟩,⟨⟨(R u7 Z697 7),Z3386,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R u27 Z1346 27) u59 59),(R u70 Z1941 70),Z2648⟩,⟨⟨Z880,Z3632,Z880,Z880⟩,Z1486,(R Z2141 u58 58),Z2762⟩⟩,⟨⟨⟨(R u65 Z408 65),Z2906,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1063 6),Z3876,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1639,Z2328⟩,⟨⟨Z574,Z3200,Z574,Z574⟩,⟨(R Z1212 u72 72),Z4114,(R Z1212 u72 72),(R Z1212 u72 72)⟩,(R u100 Z1835 100),Z2551⟩,⟨⟨Z735,Z3472,Z735,Z735⟩,Z1389,(R u71 Z1988 71),Z2680⟩,⟨⟨Z911,Z3708,Z911,Z911⟩,Z1510,Z2181,Z2786⟩⟩,⟨⟨⟨Z450,(R u121 Z2941 121),Z450,Z450⟩,⟨(R u70 Z1100 70),Z4030,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u65 Z1682 65),Z2365⟩,⟨⟨Z619,Z3305,Z619,Z619⟩,⟨(R u121 Z1252 121),(R (R Z4132 u48 48) u112 112),(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1866,Z2586⟩,⟨⟨(R u1 Z800 1),Z3524,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1421,(R u100 Z2049 100),Z2704⟩,⟨⟨Z976,Z3756,Z976,Z976⟩,Z1530,Z2217,Z2806⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z2845,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z999,Z3816,Z999,Z999⟩,(R (R Z1585 u91 91) u127 127),(R u100 Z2269 100)⟩,⟨⟨(R u27 Z490 27),Z3095,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u71 Z1152 71),Z4056,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1736,(R (R Z2432 u112 112) u127 127)⟩,⟨⟨(R u70 Z667 70),Z3351,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1312,Z4155,Z1312,Z1312⟩,(R u6 Z1912 6),Z2632⟩,⟨⟨Z854,Z3596,Z854,Z854⟩,Z1471,(R u121 Z2109 121),Z2749⟩⟩,⟨⟨⟨(R u1 Z373 1),Z2889,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1039,Z3858,Z1039,Z1039⟩,Z1625,Z2307⟩,⟨⟨Z556,Z3178,Z556,Z556⟩,⟨(R Z1189 u8 8),Z4088,(R Z1189 u8 8),(R Z1189 u8 8)⟩,Z1786,(R u121 Z2523 121)⟩,⟨⟨(R u7 Z704 7),Z3415,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u27 Z1377 27),(R u70 Z1949 70),Z2654⟩,⟨⟨Z889,Z3642,Z889,Z889⟩,Z1491,Z2154,Z2767⟩⟩,⟨⟨⟨Z417,Z2910,Z417,Z417⟩,⟨(R u6 Z1071 6),Z4015,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u1 Z1649 1),Z2336⟩,⟨⟨Z578,(R Z3207 u122 122),Z578,Z578⟩,⟨Z1216,Z4118,Z1216,Z1216⟩,(R u100 Z1839 100),(R Z2563 u58 58)⟩,⟨⟨(R (R Z761 u8 8) u48 48),Z3491,(R (R Z761 u8 8) u48 48),(R (R Z761 u8 8) u48 48)⟩,Z1393,(R u71 Z1997 71),Z2684⟩,⟨⟨Z925,Z3718,Z925,Z925⟩,Z1514,(R Z2191 u59 59),Z2791⟩⟩,⟨⟨⟨Z457,(R (R u121 Z2945 121) u122 122),Z457,Z457⟩,⟨Z1110,Z4037,Z1110,Z1110⟩,Z1693,(R Z2377 u112 112)⟩,⟨⟨(R Z628 u69 69),(R (R Z3314 u112 112) u127 127),(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1269,Z4136,Z1269,Z1269⟩,Z1879,(R Z2592 u122 122)⟩,⟨⟨(R u1 Z808 1),Z3550,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1426 u91 91),(R u57 Z2070 57),(R Z2722 u61 61)⟩,⟨⟨Z980,Z3775,Z980,Z980⟩,Z1534,Z2221,Z2813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u63 Z2820 63),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z985,Z3783,Z985,Z985⟩,(R u63 Z1543 63),Z2233⟩,⟨⟨(R Z468 u66 66),Z3052,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u7 Z1124 7),Z4042,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R (R Z1715 u2 2) u36 36),(R u63 Z2394 63)⟩,⟨⟨(R u6 Z638 6),Z3320,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1277,(R (R Z4142 u48 48) u112 112),Z1277,Z1277⟩,Z1886,Z2607⟩,⟨⟨(R u65 Z826 65),Z3569,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1453 u61 61),(R u57 Z2080 57),Z2728⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z2858 u127 127),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1004,Z3827,Z1004,Z1004⟩,(R Z1610 u64 64),Z2281⟩,⟨⟨Z507,(R Z3101 u122 122),Z507,Z507⟩,⟨Z1163,Z4061,Z1163,Z1163⟩,(R (R Z1768 u3 3) u36 36),(R u57 Z2496 57)⟩,⟨⟨(R u70 Z676 70),Z3375,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1321 u122 122),Z4162,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1921 6),Z2641⟩,⟨⟨(R Z866 u2 2),Z3614,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1479,Z2124,Z2754⟩⟩,⟨⟨⟨(R u1 Z383 1),Z2896,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1051 u69 69),Z3863,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1632,Z2317⟩,⟨⟨Z561,(R (R Z3184 u58 58) u64 64),Z561,Z561⟩,⟨Z1196,Z4095,Z1196,Z1196⟩,(R u100 Z1828 100),(R u121 Z2532 121)⟩,⟨⟨(R u71 Z721 71),Z3437,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u27 Z1382 27),(R u7 Z1967 7),Z2665⟩,⟨⟨(R Z897 u66 66),Z3663,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1497,(R Z2166 u122 122),Z2777⟩⟩,⟨⟨⟨Z433,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z433,Z433⟩,⟨(R u70 Z1086 70),Z4022,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1661,(R Z2351 u48 48)⟩,⟨⟨Z607,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),Z607,Z607⟩,⟨(R u57 (R u27 Z1229 27) 57),(R (R Z4124 u48 48) u112 112),(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R u100 Z1847 100),Z2570⟩,⟨⟨(R (R Z787 u72 72) u112 112),Z3505,(R (R Z787 u72 72) u112 112),(R (R Z787 u72 72) u112 112)⟩,Z1414,(R u71 Z2004 71),(R u100 Z2689 100)⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z3735,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,Z1520,Z2202,Z2797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2829,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z990,Z3789,Z990,Z990⟩,(R u63 Z1550 63),Z2253⟩,⟨⟨(R Z473 u66 66),(R (R Z3076 u58 58) u59 59),(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u7 Z1130 7),Z4046,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1722 100),(R u63 Z2399 63)⟩,⟨⟨(R u6 Z647 6),Z3328,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1294 u58 58),Z4147,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1895,(R Z2616 u59 59)⟩,⟨⟨(R u65 Z834 65),Z3575,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1457,(R u121 Z2096 121),Z2736⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R Z2880 u64 64),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R Z1025 u5 5),Z3833,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1617,(R Z2299 u61 61)⟩,⟨⟨(R (R Z525 u67 67) u91 91),(R u121 Z3137 121),(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,⟨Z1174,Z4081,Z1174,Z1174⟩,(R u100 Z1774 100),(R u57 Z2503 57)⟩,⟨⟨(R u7 Z691 7),Z3382,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u27 Z1336 27),(R u70 Z1935 70),Z2645⟩,⟨⟨Z875,Z3620,Z875,Z875⟩,Z1483,Z2135,Z2759⟩⟩,⟨⟨⟨(R u65 Z402 65),Z2901,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R Z1056 u69 69),Z3873,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1636,Z2325⟩,⟨⟨Z566,Z3194,Z566,Z566⟩,⟨Z1204,Z4099,Z1204,Z1204⟩,(R u100 Z1832 100),Z2545⟩,⟨⟨(R u71 Z729 71),Z3446,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1386,(R u7 Z1976 7),Z2677⟩,⟨⟨(R u27 Z903 27),Z3690,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1505,Z2170,Z2783⟩⟩,⟨⟨⟨(R Z442 u2 2),(R u121 Z2938 121),(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u70 Z1095 70),Z4027,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1676 65),Z2361⟩,⟨⟨Z613,(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),Z613,Z613⟩,⟨(R u57 Z1235 57),Z4128,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u100 Z1851 100),Z2579⟩,⟨⟨Z792,Z3517,Z792,Z792⟩,Z1418,(R u100 Z2038 100),(R u100 Z2693 100)⟩,⟨⟨Z952,Z3746,Z952,Z952⟩,Z1526,Z2214,Z2803⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),Z2838,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z994,Z3806,Z994,Z994⟩,Z1563,(R u100 Z2263 100)⟩,⟨⟨(R u27 Z480 27),Z3085,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u71 Z1146 71),Z4053,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u100 Z1730 100),Z2421⟩,⟨⟨(R u6 Z653 6),Z3337,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1306,Z4151,Z1306,Z1306⟩,(R Z1903 u69 69),Z2625⟩,⟨⟨Z845,Z3589,Z845,Z845⟩,Z1465,(R u121 Z2104 121),Z2745⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z2886,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1034,Z3840,Z1034,Z1034⟩,Z1622,Z2304⟩,⟨⟨Z550,(R u121 Z3150 121),Z550,Z550⟩,⟨(R Z1184 u8 8),Z4085,(R Z1184 u8 8),(R Z1184 u8 8)⟩,(R u100 Z1780 100),(R u121 Z2516 121)⟩,⟨⟨(R u7 Z700 7),Z3388,(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R u27 Z1347 27) u59 59),(R u70 Z1944 70),Z2649⟩,⟨⟨Z882,Z3633,Z882,Z882⟩,Z1487,(R Z2142 u58 58),Z2764⟩⟩,⟨⟨⟨(R u65 Z409 65),Z2907,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u6 Z1065 6),Z3877,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1640,Z2329⟩,⟨⟨Z575,Z3204,Z575,Z575⟩,⟨(R Z1213 u72 72),(R (R Z4115 u48 48) u112 112),(R Z1213 u72 72),(R Z1213 u72 72)⟩,(R u100 Z1836 100),Z2553⟩,⟨⟨Z739,Z3483,Z739,Z739⟩,Z1390,(R u71 Z1991 71),(R u100 Z2681 100)⟩,⟨⟨(R u27 Z913 27),Z3710,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1511,Z2183,Z2787⟩⟩,⟨⟨⟨Z451,(R u121 Z2942 121),Z451,Z451⟩,⟨(R u70 Z1102 70),Z4032,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u65 Z1684 65),Z2372⟩,⟨⟨Z622,Z3308,Z622,Z622⟩,⟨(R u121 Z1260 121),Z4133,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1869,(R Z2588 u122 122)⟩,⟨⟨(R u1 Z802 1),Z3545,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1422 u91 91),(R (R Z2061 u72 72) u112 112),Z2707⟩,⟨⟨Z977,Z3757,Z977,Z977⟩,Z1531,Z2218,Z2807⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),(R Z2853 u127 127),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1000,Z3817,Z1000,Z1000⟩,(R (R Z1586 u91 91) u127 127),(R Z2272 u112 112)⟩,⟨⟨(R u27 Z493 27),Z3096,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u71 Z1153 71),Z4057,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1744 u66 66),(R (R Z2433 u112 112) u127 127)⟩,⟨⟨(R u70 Z668 70),Z3352,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1317 u122 122),Z4156,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u6 Z1914 6),Z2637⟩,⟨⟨Z856,Z3598,Z856,Z856⟩,Z1475,Z2112,Z2750⟩⟩,⟨⟨⟨(R u1 Z376 1),Z2890,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1041,Z3859,Z1041,Z1041⟩,Z1626,Z2309⟩,⟨⟨Z557,(R (R (R Z3179 u58 58) u61 61) u64 64),Z557,Z557⟩,⟨Z1190,Z4091,Z1190,Z1190⟩,Z1789,(R u121 Z2525 121)⟩,⟨⟨(R u7 Z706 7),Z3417,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u27 Z1378 27),(R u70 Z1950 70),Z2656⟩,⟨⟨(R Z892 u66 66),Z3644,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1492,Z2156,Z2768⟩⟩,⟨⟨⟨Z421,Z2911,Z421,Z421⟩,⟨(R u6 Z1073 6),Z4016,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u1 Z1650 1),Z2337⟩,⟨⟨Z579,(R Z3209 u122 122),Z579,Z579⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4119,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R u100 Z1840 100),(R Z2565 u58 58)⟩,⟨⟨(R (R Z763 u8 8) u48 48),Z3495,(R (R Z763 u8 8) u48 48),(R (R Z763 u8 8) u48 48)⟩,Z1394,(R u71 Z1999 71),(R u100 Z2685 100)⟩,⟨⟨Z928,Z3719,Z928,Z928⟩,Z1516,(R Z2193 u59 59),Z2792⟩⟩,⟨⟨⟨Z459,(R u121 Z3027 121),Z459,Z459⟩,⟨(R u7 Z1116 7),Z4038,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1698,(R Z2378 u112 112)⟩,⟨⟨(R Z630 u69 69),(R (R Z3315 u112 112) u127 127),(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1270,Z4137,Z1270,Z1270⟩,Z1880,(R Z2593 u122 122)⟩,⟨⟨(R u1 Z811 1),Z3551,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1428,(R u57 Z2072 57),(R Z2724 u61 61)⟩,⟨⟨Z981,Z3776,Z981,Z981⟩,(R u27 Z1535 27),Z2222,(R u63 Z2814 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u63 Z2821 63),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z986,Z3784,Z986,Z986⟩,(R u63 Z1544 63),Z2239⟩,⟨⟨(R Z469 u66 66),(R (R (R Z3073 u58 58) u59 59) u64 64),(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u7 Z1126 7),Z4043,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R (R Z1716 u2 2) u36 36),Z2395⟩,⟨⟨(R u6 Z641 6),Z3321,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1291 u58 58),(R (R Z4143 u48 48) u112 112),(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1889,Z2610⟩,⟨⟨(R u65 Z828 65),Z3570,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1454 u61 61),(R u57 Z2081 57),Z2729⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z2859,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1013,Z3828,Z1013,Z1013⟩,(R Z1612 u64 64),Z2283⟩,⟨⟨Z513,(R Z3102 u122 122),Z513,Z513⟩,⟨Z1168,Z4077,Z1168,Z1168⟩,(R (R Z1769 u3 3) u36 36),(R u57 Z2497 57)⟩,⟨⟨(R u70 Z677 70),Z3376,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u27 Z1327 27),Z4163,(R u27 Z1327 27),(R u27 Z1327 27)⟩,(R u6 Z1923 6),Z2642⟩,⟨⟨(R Z868 u2 2),Z3615,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1480,Z2126,Z2755⟩⟩,⟨⟨⟨(R u1 Z386 1),Z2898,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1053 u69 69),Z3864,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1633,Z2320⟩,⟨⟨Z563,Z3186,Z563,Z563⟩,⟨Z1198,Z4096,Z1198,Z1198⟩,(R u100 Z1829 100),Z2537⟩,⟨⟨(R u71 Z723 71),Z3441,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u27 Z1383 27),(R u7 Z1968 7),Z2674⟩,⟨⟨Z898,Z3665,Z898,Z898⟩,Z1499,(R Z2167 u122 122),Z2780⟩⟩,⟨⟨⟨Z434,(R u121 Z2935 121),Z434,Z434⟩,⟨(R u70 Z1089 70),(R (R Z4024 u48 48) u112 112),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1670 65),(R Z2353 u48 48)⟩,⟨⟨Z609,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),Z609,Z609⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4125,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R u100 Z1848 100),Z2571⟩,⟨⟨(R (R Z789 u72 72) u112 112),Z3509,(R (R Z789 u72 72) u112 112),(R (R Z789 u72 72) u112 112)⟩,Z1415,Z2005,(R u100 Z2690 100)⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z3737,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,Z1522,Z2203,Z2800⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z2833,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z991,Z3792,Z991,Z991⟩,(R u63 (R u27 Z1552 27) 63),(R u100 Z2257 100)⟩,⟨⟨Z474,(R (R Z3078 u58 58) u64 64),Z474,Z474⟩,⟨(R u71 Z1139 71),Z4049,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1724,(R u63 Z2401 63)⟩,⟨⟨(R u6 Z648 6),Z3331,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1295 u58 58),Z4148,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R Z1900 u69 69),(R Z2618 u59 59)⟩,⟨⟨(R u65 Z835 65),Z3577,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1459,(R u121 Z2098 121),Z2738⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z2881 u64 64),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1027 u5 5),Z3835,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1618,(R Z2301 u61 61)⟩,⟨⟨(R (R Z526 u67 67) u91 91),(R u121 Z3138 121),(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,⟨Z1176,(R (R Z4082 u48 48) u112 112),Z1176,Z1176⟩,(R u100 Z1775 100),(R u57 Z2505 57)⟩,⟨⟨(R u7 Z694 7),Z3384,(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R u27 Z1344 27) u59 59),(R u70 Z1938 70),Z2646⟩,⟨⟨Z876,Z3623,Z876,Z876⟩,Z1484,(R Z2138 u58 58),Z2760⟩⟩,⟨⟨⟨(R u65 Z403 65),Z2903,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1057,Z3874,Z1057,Z1057⟩,Z1637,Z2326⟩,⟨⟨Z567,Z3198,Z567,Z567⟩,⟨Z1207,Z4100,Z1207,Z1207⟩,(R u100 Z1833 100),Z2547⟩,⟨⟨(R u71 Z730 71),Z3469,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1387,(R u7 Z1977 7),Z2678⟩,⟨⟨Z905,Z3696,Z905,Z905⟩,Z1508,Z2177,Z2784⟩⟩,⟨⟨⟨(R Z443 u2 2),(R u121 Z2939 121),(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u70 Z1097 70),Z4028,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u65 Z1679 65),Z2362⟩,⟨⟨Z616,Z3301,Z616,Z616⟩,⟨(R u121 Z1249 121),Z4129,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1852,Z2580⟩,⟨⟨(R u1 Z795 1),Z3519,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1419,Z2040,Z2695⟩,⟨⟨Z973,Z3749,Z973,Z973⟩,Z1528,Z2215,Z2804⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z2839,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z995,Z3810,Z995,Z995⟩,(R (R Z1582 u91 91) u127 127),(R u100 Z2264 100)⟩,⟨⟨Z481,Z3087,Z481,Z481⟩,⟨(R u71 Z1148 71),Z4054,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u100 Z1731 100),(R (R Z2429 u112 112) u127 127)⟩,⟨⟨(R u70 Z661 70),Z3339,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1307,Z4153,Z1307,Z1307⟩,(R Z1904 u69 69),Z2627⟩,⟨⟨Z847,Z3591,Z847,Z847⟩,Z1466,(R u121 Z2106 121),Z2747⟩⟩,⟨⟨⟨Z368,Z2887,Z368,Z368⟩,⟨Z1035,Z3841,Z1035,Z1035⟩,Z1623,Z2305⟩,⟨⟨Z554,(R Z3155 u127 127),Z554,Z554⟩,⟨(R Z1186 u8 8),Z4086,(R Z1186 u8 8),(R Z1186 u8 8)⟩,Z1783,(R u121 Z2519 121)⟩,⟨⟨(R u7 Z701 7),Z3390,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1375,(R u70 Z1946 70),Z2651⟩,⟨⟨Z884,Z3635,Z884,Z884⟩,Z1488,(R Z2143 u58 58),Z2765⟩⟩,⟨⟨⟨(R u65 Z411 65),Z2908,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1067 6),Z3879,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u1 Z1644 1),Z2334⟩,⟨⟨Z576,(R Z3205 u122 122),Z576,Z576⟩,⟨(R Z1214 u72 72),Z4116,(R Z1214 u72 72),(R Z1214 u72 72)⟩,(R u100 Z1837 100),Z2557⟩,⟨⟨Z745,Z3488,Z745,Z745⟩,Z1391,(R u71 Z1993 71),Z2682⟩,⟨⟨(R u27 Z916 27),Z3713,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1512,Z2185,Z2788⟩⟩,⟨⟨⟨Z453,(R u121 Z2943 121),Z453,Z453⟩,⟨(R u70 Z1103 70),Z4034,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u65 Z1685 65),Z2374⟩,⟨⟨Z625,(R (R Z3311 u112 112) u127 127),Z625,Z625⟩,⟨(R u121 Z1261 121),Z4134,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R Z1874 u5 5),(R Z2589 u122 122)⟩,⟨⟨(R u1 Z804 1),Z3546,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1423 u91 91),Z2064,Z2713⟩,⟨⟨Z978,Z3763,Z978,Z978⟩,Z1532,Z2219,(R u63 Z2808 63)⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R Z2854 u127 127),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z1001,Z3823,Z1001,Z1001⟩,Z1587,Z2276⟩,⟨⟨(R Z496 u3 3),Z3097,(R Z496 u3 3),(R Z496 u3 3)⟩,⟨(R u71 Z1155 71),Z4058,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1746,Z2488⟩,⟨⟨(R u70 Z670 70),Z3355,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1318 u122 122),Z4158,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u6 Z1915 6),Z2638⟩,⟨⟨Z858,Z3599,Z858,Z858⟩,Z1476,Z2117,Z2751⟩⟩,⟨⟨⟨(R u1 Z377 1),Z2892,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1043,Z3860,Z1043,Z1043⟩,Z1627,Z2311⟩,⟨⟨Z558,(R (R (R Z3180 u58 58) u61 61) u64 64),Z558,Z558⟩,⟨Z1191,Z4092,Z1191,Z1191⟩,(R Z1798 u67 67),(R u121 Z2528 121)⟩,⟨⟨(R u71 Z714 71),Z3424,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u27 Z1379 27),(R u70 Z1951 70),Z2658⟩,⟨⟨(R Z894 u66 66),Z3645,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1493,Z2158,Z2770⟩⟩,⟨⟨⟨Z424,(R u57 Z2926 57),Z424,Z424⟩,⟨(R u6 Z1074 6),Z4018,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u1 Z1653 1),Z2339⟩,⟨⟨Z580,(R Z3210 u122 122),Z580,Z580⟩,⟨(R u57 Z1223 57),Z4120,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u100 Z1841 100),(R Z2566 u58 58)⟩,⟨⟨Z768,Z3498,Z768,Z768⟩,Z1395,(R u71 Z2000 71),Z2686⟩,⟨⟨Z931,Z3722,Z931,Z931⟩,Z1517,(R Z2194 u59 59),Z2793⟩⟩,⟨⟨⟨Z460,(R u121 Z3028 121),Z460,Z460⟩,⟨(R u7 Z1118 7),Z4039,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1699,(R Z2379 u112 112)⟩,⟨⟨(R Z631 u69 69),Z3317,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1271,Z4138,Z1271,Z1271⟩,Z1881,Z2594⟩,⟨⟨Z814,Z3563,Z814,Z814⟩,Z1449,(R u57 Z2074 57),(R Z2725 u61 61)⟩,⟨⟨Z982,Z3778,Z982,Z982⟩,(R u63 Z1538 63),Z2223,(R u63 Z2815 63)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438909 ok2438909)

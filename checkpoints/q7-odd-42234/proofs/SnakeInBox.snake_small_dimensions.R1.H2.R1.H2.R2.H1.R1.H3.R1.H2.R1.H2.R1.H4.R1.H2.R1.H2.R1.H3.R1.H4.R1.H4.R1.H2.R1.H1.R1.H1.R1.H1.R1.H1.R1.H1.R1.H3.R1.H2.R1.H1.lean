import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2470577 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3547567) (lf 155653) (lf 155653)) (node (lf 11476967587) (lf 12080021511) (lf 11476967587) (lf 11476967587)) (lf 141300197744817) (lf 1558297154224209946)) (node (node (lf 253969) (lf 3211569) (lf 253969) (lf 253969)) (node (lf 10920724715757726105608) (lf 12886147096) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 113812943986883) (lf 6778806307)) (node (node (lf 117110136348821) (lf 3473749) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040452263) (lf 1572954) (lf 16040452263) (lf 16040452263)) (lf 14027432133) (lf 8855486620552901755048)) (node (node (lf 2214830107) (lf 3539321) (lf 2214830107) (lf 2214830107)) (lf 12752183462) (lf 1744981) (lf 132507057856721))) (node (node (node (lf 1597603) (lf 3293455) (lf 1597603) (lf 1597603)) (node (lf 125905424130211) (lf 15033171975) (lf 125905424130211) (lf 125905424130211)) (lf 6644342851) (lf 6510338127)) (node (node (lf 1433759) (lf 3211577) (lf 1433759) (lf 1433759)) (node (lf 1400875) (lf 116559507521576) (lf 1400875) (lf 1400875)) (lf 44535120453641) (lf 128108474179749)) (node (node (lf 87421443301523) (lf 3342687) (lf 87421443301523) (lf 87421443301523)) (node (lf 132504104607913) (lf 117661971955796) (lf 132504104607913) (lf 132504104607913)) (lf 7449731143) (lf 68726792429645)) (node (node (lf 1302559) (lf 57349) (lf 1302559) (lf 1302559)) (lf 11511308765289750364184) (lf 990910679573102740) (lf 3080313))) (node (node (node (lf 1122439) (lf 3162395) (lf 1122439) (lf 1122439)) (node (lf 56628003282983) (lf 12080021521) (lf 56628003282983) (lf 56628003282983)) (lf 55531042021443) (lf 122609909481630)) (node (node (lf 3422724115) (lf 3457347) (lf 3422724115) (lf 3422724115)) (node (lf 4094009381) (lf 123157382692916) (lf 4094009381) (lf 4094009381)) (lf 119311039013061) (lf 13208364209366475784230)) (node (node (lf 13745439023113) (lf 3408231) (lf 13745439023113) (lf 13745439023113)) (node (lf 31339638579237) (lf 15301640282) (lf 31339638579237) (lf 31339638579237)) (lf 62128917192783) (lf 62129856897071)) (node (node (lf 12819095703) (lf 475141) (lf 12819095703) (lf 12819095703)) (lf 33539064504349) (lf 118761685827734) (lf 208915598770236))) (node (node (node (lf 237573) (lf 3211559) (lf 237573) (lf 237573)) (node (lf 127005875298467) (lf 15033171985) (lf 127005875298467) (lf 127005875298467)) (lf 125908377215173) (lf 123710025113761)) (node (node (lf 29139004497941) (lf 3539273) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228259887) (lf 136351656640566) (lf 4228259887) (lf 4228259887)) (lf 13893214411) (lf 132506789404841)) (node (node (lf 119307817394327) (lf 3457393) (lf 119307817394327) (lf 119307817394327)) (node (lf 12148048020) (lf 15436054630) (lf 12148048020) (lf 12148048020)) (lf 132506252353741) (lf 62129856716849)) (node (node (lf 123708011454621) (lf 15435874309) (lf 123708011454621) (lf 123708011454621)) (lf 4228341815) (lf 136903762026697) (lf 141303352131776)))) (node (node (node (node (lf 286739) (lf 3227913) (lf 286739) (lf 286739)) (node (lf 29139809902627) (lf 475143) (lf 29139809902627) (lf 29139809902627)) (lf 141300197728417) (lf 123709890928797)) (node (node (lf 385031) (lf 3391797) (lf 385031) (lf 385031)) (node (lf 92919941079177) (lf 10201284632) (lf 92919941079177) (lf 92919941079177)) (lf 127007486189767) (lf 1876069)) (node (node (lf 1237015) (lf 3408215) (lf 1237015) (lf 1237015)) (node (lf 62125695688745) (lf 16107700336) (lf 62125695688745) (lf 62125695688745)) (lf 15906480325) (lf 1958125)) (node (node (lf 4093911069) (lf 3391869) (lf 4093911069) (lf 4093911069)) (lf 104465886920854) (lf 186922681647124) (lf 132506789224625))) (node (node (node (lf 172037) (lf 3227925) (lf 172037) (lf 172037)) (node (lf 125905692598437) (lf 15435874311) (lf 125905692598437) (lf 125905692598437)) (lf 6644392003) (lf 52232909938719)) (node (node (lf 1187857) (lf 3440955) (lf 1187857) (lf 1187857)) (node (lf 1342104577880981547) (lf 125355600674856) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 12101424440460528091144) (lf 127558718357668)) (node (node (lf 118208171548823) (lf 3473761) (lf 118208171548823) (lf 118208171548823)) (node (lf 8855301943827363070096) (lf 126458065109076) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 14966989007) (lf 13429788191944442740780)) (node (node (lf 6375612447) (lf 139269) (lf 6375612447) (lf 6375612447)) (lf 34638710399019) (lf 47834326425623) (lf 25233924152))) (node (node (node (lf 1122313) (lf 3490077) (lf 1122313) (lf 1122313)) (node (lf 56628540203047) (lf 475153) (lf 56628540203047) (lf 56628540203047)) (lf 55531042086981) (lf 1585320401457250336)) (node (node (lf 5570224147) (lf 3260741) (lf 5570224147) (lf 5570224147)) (node (lf 11879686315) (lf 136351522422836) (lf 11879686315) (lf 11879686315)) (lf 8560262142083443769540) (lf 131407143297191)) (node (node (lf 31337759301641) (lf 3539303) (lf 31337759301641) (lf 31337759301641)) (node (lf 33538930286629) (lf 1015898) (lf 33538930286629) (lf 33538930286629)) (lf 62128917192777) (lf 7449927727)) (node (node (lf 1318945) (lf 13422362629) (lf 1318945) (lf 1318945)) (lf 68723570810925) (lf 119311441764553) (lf 25636487230))) (node (node (node (lf 630813) (lf 3408169) (lf 630813) (lf 630813)) (node (lf 8486322024707295297670) (lf 15435874321) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 8412670172895966150788) (lf 123709890896033)) (node (node (lf 83417800140907063963435012) (lf 3260747) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449468971) (lf 14227767354) (lf 7449468971) (lf 7449468971)) (lf 1679437) (lf 136905372803301)) (node (node (lf 972865490711134356) (lf 3391859) (lf 972865490711134356) (lf 972865490711134356)) (lf 34638441930775) (lf 8855446076609906966672) (lf 13577312605488510795824)) (node (node (lf 8265006124671624773776) (lf 16643981317) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 4228309023) (lf 123709622395033) (lf 3219847)))) (node (node (node (node (lf 1204357) (lf 3244301) (lf 1204357) (lf 1204357)) (node (lf 55528357437477) (lf 13422362631) (lf 55528357437477) (lf 55528357437477)) (lf 1153027620231151776) (lf 121510263619740)) (node (node (lf 647215) (lf 3522869) (lf 647215) (lf 647215)) (node (lf 128104984289445) (lf 131951596797976) (lf 128104984289445) (lf 128104984289445)) (lf 127008023044291) (lf 59930162274341)) (node (node (lf 47830836387863) (lf 3539287) (lf 47830836387863) (lf 47830836387863)) (node (lf 11216124826914660876304) (lf 117661166649416) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 5436465227) (lf 16040681643)) (node (node (lf 12684861595) (lf 3506557) (lf 12684861595) (lf 12684861595)) (lf 31339772715033) (lf 121510599237829) (lf 9445818464107209818288))) (node (node (node (lf 1220741) (lf 3227927) (lf 1220741) (lf 1220741)) (node (lf 8412490009117514285188) (lf 16643981319) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 13624729795) (lf 6376054815)) (node (node (lf 663569) (lf 3277117) (lf 663569) (lf 663569)) (node (lf 95669055742114) (lf 11275305000) (lf 95669055742114) (lf 95669055742114)) (lf 114912455614661) (lf 61029808365639)) (node (node (lf 118209782145171) (lf 3228003) (lf 118209782145171) (lf 118209782145171)) (node (lf 3557187603) (lf 14362034262) (lf 3557187603) (lf 3557187603)) (lf 16040714443) (lf 15906676941)) (node (node (lf 4228112407) (lf 10200743941) (lf 4228112407) (lf 4228112407)) (lf 34638576115739) (lf 1540278906820018198) (lf 17181909224))) (node (node (node (lf 79791760605864921497911300) (lf 3359011) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 96218610196643) (lf 13422362641) (lf 96218610196643) (lf 96218610196643)) (lf 112713432342723) (lf 193520556703776)) (node (node (lf 10403094675) (lf 3227975) (lf 10403094675) (lf 10403094675)) (node (lf 12685025453) (lf 109963377180726) (lf 12685025453) (lf 12685025453)) (lf 8560262142083443769480) (lf 127558852591782)) (node (node (lf 10330320810210796666888) (lf 3342701) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 11363464596172608782372) (lf 136354475212896) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 114912858317001) (lf 16175194287)) (node (node (lf 10625756950164884652048) (lf 14362001413) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 11658900734476825231388) (lf 136904298930391) (lf 210014103650366))) (node (node (node (lf 1417361) (lf 3522857) (lf 1417361) (lf 1417361)) (node (lf 22542605918217) (lf 16643981329) (lf 22542605918217) (lf 22542605918217)) (lf 47834058006599) (lf 9445746397716005191888)) (node (node (lf 99516071190675) (lf 3178833) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702699) (lf 15301640250) (lf 11879702699) (lf 11879702699)) (lf 5436448837) (lf 136904835899561)) (node (node (lf 50031738724379) (lf 3539315) (lf 50031738724379) (lf 50031738724379)) (lf 30239992635415) (lf 5704933443) (lf 132507192107217)) (node (node (lf 2885984291) (lf 139271) (lf 2885984291) (lf 2885984291)) (lf 105565935550638) (lf 8265118743802991411352) (lf 3285391)))) (node (node (node (node (lf 1335431) (lf 3162383) (lf 1335431) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 14362001415) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1597507) (lf 6510338139)) (node (node (lf 1695889) (lf 3473719) (lf 1695889) (lf 1695889)) (node (lf 1044931881915957412) (lf 100066832859176) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 8486466157489704943750) (lf 13134568224772871192612)) (node (node (lf 84022336846697872777953286) (lf 3490139) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 132504104607919) (lf 126457259802696) (lf 132504104607919) (lf 132504104607919)) (lf 5302214727) (lf 62129722662989)) (node (node (lf 12684861589) (lf 3408255) (lf 12684861589) (lf 12684861589)) (lf 66524279119913) (lf 120960776315076) (lf 811059))) (node (node (node (lf 73735) (lf 3424537) (lf 73735) (lf 73735)) (node (lf 1368103) (lf 10200743953) (lf 1368103) (lf 1368103)) (lf 46734143692867) (lf 123160269340878)) (node (node (lf 1712273) (lf 3277119) (lf 1712273) (lf 1712273)) (node (lf 7315234859) (lf 109963242962996) (lf 7315234859) (lf 7315234859)) (lf 119311039013063) (lf 1612349146651181126)) (node (node (lf 7896026205551489900678) (lf 3424613) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3959840803) (lf 131955757547606) (lf 3959840803) (lf 3959840803)) (lf 8781650092566125297862) (lf 1080994217999302828)) (node (node (lf 12819112095) (lf 12080021509) (lf 12819112095) (lf 12819112095)) (lf 11584825526706189451290) (lf 119311441649815) (lf 25502392428))) (node (node (node (lf 7379454313395251101828) (lf 3195173) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127005338443943) (lf 14362001425) (lf 127005338443943) (lf 127005338443943)) (lf 125907840311491) (lf 123710025179345)) (node (node (lf 46730922074131) (lf 3408201) (lf 46730922074131) (lf 46730922074131)) (node (lf 15906349229) (lf 123157516910646) (lf 15906349229) (lf 15906349229)) (lf 1486230763086635074) (lf 128108608659657)) (node (node (lf 10330428900450345582600) (lf 3342703) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 11363464596172608667668) (lf 136354743648356) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 132505178595529) (lf 16040911023)) (node (node (lf 123705863954585) (lf 15033171973) (lf 123705863954585) (lf 123705863954585)) (lf 105565801316508) (lf 136903762043033) (lf 141303419248833))) (node (node (node (lf 1417373) (lf 3260715) (lf 1417373) (lf 1417373)) (node (lf 31338833158153) (lf 92369177608216) (lf 31338833158153) (lf 31338833158153)) (lf 56630687948871) (lf 9445746397715736690848)) (node (node (lf 117110136283283) (lf 3277139) (lf 117110136283283) (lf 117110136283283)) (node (lf 11745452199) (lf 1015866) (lf 11745452199) (lf 11745452199)) (lf 14027432139) (lf 132506789159081)) (node (node (lf 10404368998033204142098) (lf 3424633) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11437233557518980268054) (lf 5839151123) (lf 141303419363537)) (node (node (lf 6644097059) (lf 10200743943) (lf 6644097059) (lf 6644097059)) (lf 106115691421873) (lf 9150593986187708924056) (lf 3416479))))) (node (node (node (node (node (lf 286725) (lf 3383707) (lf 286725) (lf 286725)) (node (lf 11476983971) (lf 12080701492) (lf 11476983971) (lf 11476983971)) (lf 141300197744801) (lf 1558295504352788506)) (node (node (lf 385041) (lf 3244337) (lf 385041) (lf 385041)) (node (lf 10920724719606218145800) (lf 109961363914776) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 118210990497987) (lf 6913024067)) (node (node (lf 6641530511650192507012) (lf 3490133) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040583343) (lf 15033958496) (lf 16040583343) (lf 16040583343)) (lf 14832771277) (lf 9150634525732254580904)) (node (node (lf 1946378261) (lf 3187075) (lf 1946378261) (lf 1946378261)) (lf 12752183446) (lf 46734814781461) (lf 141303419347153))) (node (node (node (lf 873787397950718084) (lf 3326223) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517413499043) (lf 15033491552) (lf 99517413499043) (lf 99517413499043)) (lf 5033746499) (lf 6510338079)) (node (node (lf 1695903) (lf 3309881) (lf 1695903) (lf 1695903)) (node (lf 32438613270563) (lf 117659019165736) (lf 32438613270563) (lf 32438613270563)) (lf 44535120437257) (lf 130307497435301)) (node (node (lf 100615582834835) (lf 3375457) (lf 100615582834835) (lf 100615582834835)) (node (lf 7084346957107568115856) (lf 14227816532) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 7449862223) (lf 68726792429613)) (node (node (lf 2214846491) (lf 1105925) (lf 2214846491) (lf 2214846491)) (lf 11511308765289750265880) (lf 1761367) (lf 25233924152))) (node (node (node (lf 1237127) (lf 3195163) (lf 1237127) (lf 1237127)) (node (lf 56628540153895) (lf 12080783412) (lf 56628540153895) (lf 56628540153895)) (lf 46734412161093) (lf 1843297)) (node (node (lf 5570207763) (lf 3178821) (lf 5570207763) (lf 5570207763)) (node (lf 7315234853) (lf 125356405981236) (lf 7315234853) (lf 7315234853)) (lf 114912455598217) (lf 131407277777095)) (node (node (lf 31337759301653) (lf 3424615) (lf 31337759301653) (lf 31337759301653)) (node (lf 31339638579221) (lf 15435874394) (lf 31339638579221) (lf 31339638579221)) (lf 53331750395977) (lf 7584211023)) (node (node (lf 14966579351) (lf 1089594) (lf 14966579351) (lf 14966579351)) (lf 68723570860085) (lf 999917878962077846) (lf 208915598770236))) (node (node (node (lf 368645) (lf 3227943) (lf 368645) (lf 368645)) (node (lf 127005875364007) (lf 15033573472) (lf 127005875364007) (lf 127005875364007)) (lf 125908377247941) (lf 141302345490593)) (node (node (lf 46731190542357) (lf 3162443) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449485359) (lf 12214829110) (lf 7449485359) (lf 7449485359)) (lf 13758980291) (lf 136904835915977)) (node (node (lf 119307817394325) (lf 3482023) (lf 119307817394325) (lf 119307817394325)) (node (lf 103366241058964) (lf 136355548954736) (lf 103366241058964) (lf 103366241058964)) (lf 132506252353737) (lf 62129722499121)) (node (node (lf 123708011454617) (lf 15436128358) (lf 123708011454617) (lf 123708011454617)) (lf 4228341807) (lf 119311307448473) (lf 3162371)))) (node (node (node (node (lf 548883) (lf 3293449) (lf 548883) (lf 548883)) (node (lf 55528088969251) (lf 1105978) (lf 55528088969251) (lf 55528088969251)) (lf 141300197630113) (lf 123160135106764)) (node (node (lf 647175) (lf 3424565) (lf 647175) (lf 647175)) (node (lf 128104447402149) (lf 123155503644696) (lf 128104447402149) (lf 128104447402149)) (lf 127008023060679) (lf 59930162520133)) (node (node (lf 30238247673875) (lf 3424599) (lf 30238247673875) (lf 30238247673875)) (node (lf 62125695672361) (lf 16644571256) (lf 62125695672361) (lf 62125695672361)) (lf 15906611405) (lf 16040960203)) (node (node (lf 4093878293) (lf 3416479) (lf 4093878293) (lf 4093878293)) (lf 31339772813353) (lf 1531270608053633044) (lf 9445818464107210014928))) (node (node (node (lf 303109) (lf 3277077) (lf 303109) (lf 303109)) (node (lf 125906229469349) (lf 15436144742) (lf 125906229469349) (lf 125906229469349)) (lf 97322144410151951708749891) (lf 6376087631)) (node (node (lf 139273) (lf 3506491) (lf 139273) (lf 139273)) (node (lf 11745468587) (lf 126455112319016) (lf 11745468587) (lf 11745468587)) (lf 1477220814650114056) (lf 129757741613220)) (node (node (lf 118209782161559) (lf 3490145) (lf 118209782161559) (lf 118209782161559)) (node (lf 3691421747) (lf 131955623329876) (lf 3691421747) (lf 3691421747)) (lf 16040730831) (lf 16175177957)) (node (node (lf 2080595991) (lf 1187845) (lf 2080595991) (lf 2080595991)) (lf 34638710399003) (lf 52232641372183) (lf 25233924152))) (node (node (node (lf 40134926082057) (lf 3178785) (lf 40134926082057) (lf 40134926082057)) (node (lf 88858040197222780681601030) (lf 1187898) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 97926090784102505085681668) (lf 193520556818464)) (node (node (lf 3422773267) (lf 3342661) (lf 3422773267) (lf 3422773267)) (node (lf 11611234469) (lf 12080611380) (lf 11611234469) (lf 11611234469)) (lf 7969930299079227113608) (lf 130857454854342)) (node (node (lf 18143619751945) (lf 3178861) (lf 18143619751945) (lf 18143619751945)) (node (lf 33538930286613) (lf 125359358771296) (lf 33538930286613) (lf 33538930286613)) (lf 101553310987325458780586000) (lf 13503521126143398363182)) (node (node (lf 53328528793625) (lf 13422862408) (lf 53328528793625) (lf 53328528793625)) (lf 68723570810909) (lf 136903762043093) (lf 25636356158))) (node (node (node (lf 630829) (lf 3424553) (lf 630829) (lf 630829)) (node (lf 1384489) (lf 15436226662) (lf 1384489) (lf 1384489)) (lf 1630279) (lf 141302345474209)) (node (node (lf 83418980732527781374738436) (lf 3342667) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228243495) (lf 14362001466) (lf 4228243495) (lf 4228243495)) (lf 5436448843) (lf 132506789388489)) (node (node (lf 972861642219094152) (lf 3424627) (lf 972861642219094152) (lf 972861642219094152)) (lf 31339772698647) (lf 8855446076609772716176) (lf 1657386792661942320)) (node (node (lf 8265006124671490523280) (lf 16644087928) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 11732412989545260630046) (lf 136904298930329) (lf 3227907)))) (node (node (node (node (lf 1335429) (lf 3260685) (lf 1335429) (lf 1335429)) (node (lf 55528894308389) (lf 13422878792) (lf 55528894308389) (lf 55528894308389)) (lf 9445602264933595480224) (lf 1826911)) (node (node (lf 9961593105864873607174) (lf 3359031) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128104447385737) (lf 136349643374616) (lf 128104447385737) (lf 128104447385737)) (lf 127008023109831) (lf 1603340847750594628)) (node (node (lf 47832447000599) (lf 3359067) (lf 47832447000599) (lf 47832447000599)) (node (lf 106114751783085) (lf 13422510152) (lf 106114751783085) (lf 106114751783085)) (lf 5436465223) (lf 130857723052202)) (node (node (lf 10805813397) (lf 3539325) (lf 10805813397) (lf 10805813397)) (lf 66524279136297) (lf 121510599237781) (lf 9445818464106941382832))) (node (node (node (lf 1351813) (lf 3277079) (lf 1351813) (lf 1351813)) (node (lf 8412526037914533249156) (lf 16644104312) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 111063963566275) (lf 105784551419033653416149022)) (node (node (lf 1187977) (lf 3309885) (lf 1187977) (lf 1187977)) (node (lf 1417261) (lf 100067638165556) (lf 1417261) (lf 1417261)) (lf 119310502125765) (lf 61029808365607)) (node (node (lf 118209782210711) (lf 3309923) (lf 118209782210711) (lf 118209782210711)) (node (lf 3959873587) (lf 123159664394326) (lf 3959873587) (lf 3959873587)) (lf 14966972615) (lf 15906676909)) (node (node (lf 6375596055) (lf 10201636888) (lf 6375596055) (lf 6375596055)) (lf 34638576050203) (lf 1540282755446259734) (lf 17181909208))) (node (node (node (lf 110512261243017) (lf 3391779) (lf 110512261243017) (lf 110512261243017)) (node (lf 100616656707747) (lf 13422960712) (lf 100616656707747) (lf 100616656707747)) (lf 117111478853827) (lf 123710025212113)) (node (node (lf 84672462880915) (lf 3260743) (lf 84672462880915) (lf 84672462880915)) (node (lf 15906250925) (lf 116560447045686) (lf 15906250925) (lf 15906250925)) (lf 8560262142083443753096) (lf 130857387475110)) (node (node (lf 10330428900450345598996) (lf 3162479) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11363464596172608782356) (lf 15033401440) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 123709085573325) (lf 132507192058063)) (node (node (lf 88521357631641) (lf 14362386518) (lf 88521357631641) (lf 88521357631641)) (lf 106115557138605) (lf 123709622509721) (lf 141303956250849))) (node (node (node (lf 1679505) (lf 3162411) (lf 1679505) (lf 1679505)) (node (lf 31339370061863) (lf 16644186232) (lf 31339370061863) (lf 31339370061863)) (lf 56630151028807) (lf 8302034753247350751392)) (node (node (lf 117108257235091) (lf 3211601) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879702695) (lf 15435874362) (lf 11879702695) (lf 11879702695)) (lf 7315529805) (lf 128108474212521)) (node (node (lf 50031738740763) (lf 3252619) (lf 50031738740763) (lf 50031738740763)) (lf 34638307581975) (lf 5704933395) (lf 141303419363561)) (node (node (lf 6644080675) (lf 1187847) (lf 6644080675) (lf 6644080675)) (lf 105565935550622) (lf 9150593986187843240088) (lf 3293443)))) (node (node (node (node (lf 1597575) (lf 3211535) (lf 1597575) (lf 1597575)) (node (lf 88255274414894044026257412) (lf 14362402902) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 4765294659) (lf 53332690001999)) (node (node (lf 1302663) (lf 3506487) (lf 1302663) (lf 1302663)) (node (lf 1044928033423917192) (lf 11274764328) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 1646665) (lf 1603340847750348836)) (node (node (lf 84023517438318590189256710) (lf 3162463) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106114751766697) (lf 131954818023496) (lf 106114751766697) (lf 106114751766697)) (lf 6375989323) (lf 62129722662957)) (node (node (lf 14832345237) (lf 3441023) (lf 14832345237) (lf 14832345237)) (lf 66524279119897) (lf 120960776315028) (lf 679987))) (node (node (node (lf 188423) (lf 3473689) (lf 188423) (lf 188423)) (node (lf 30239321546787) (lf 10201735192) (lf 30239321546787) (lf 30239321546787)) (lf 55530236715075) (lf 1008928926440472734)) (node (node (lf 1204243) (lf 3309887) (lf 1204243) (lf 1204243)) (node (lf 3288703013) (lf 116560312827956) (lf 3288703013) (lf 3288703013)) (lf 114912455614601) (lf 1612349146651181094)) (node (node (lf 7896026205551422750854) (lf 3457381) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3959840787) (lf 136353804124246) (lf 3959840787) (lf 3959840787)) (lf 1712209) (lf 1957999)) (node (node (lf 14966595743) (lf 12080685108) (lf 14966595743) (lf 14966595743)) (lf 11584834533905444192282) (lf 122609976533143) (lf 208915598770236))) (node (node (node (lf 237585) (lf 3227941) (lf 237585) (lf 237585)) (node (lf 127005875314855) (lf 14362484822) (lf 127005875314855) (lf 127005875314855)) (lf 125908377182403) (lf 141302345490649)) (node (node (lf 29139004465171) (lf 3424585) (lf 29139004465171) (lf 29139004465171)) (node (lf 8707709976289488486564) (lf 125356540198966) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1486237360290627659) (lf 128108608659625)) (node (node (lf 88520954929301) (lf 3375473) (lf 88520954929301) (lf 88520954929301)) (node (lf 103915996881045) (lf 15301836900) (lf 103915996881045) (lf 103915996881045)) (lf 132506252353743) (lf 1080995317645164718)) (node (node (lf 123708011454623) (lf 15033475168) (lf 123708011454623) (lf 123708011454623)) (lf 105565801250972) (lf 123709622493385) (lf 141303889133792))) (node (node (node (lf 1679517) (lf 3309867) (lf 1679517) (lf 1679517)) (node (lf 89462576903014139050622984) (lf 98966247473176) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 98530627489893313900199942) (lf 9445746396616225063072)) (node (node (lf 99516339658901) (lf 3375445) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819226795) (lf 13423345736) (lf 12819226795) (lf 12819226795)) (lf 13758980293) (lf 136904835670185)) (node (node (lf 87421711769747) (lf 3449251) (lf 87421711769747) (lf 87421711769747)) (lf 11437260579666835849238) (lf 6107586627) (lf 141303419363505)) (node (node (lf 6644129827) (lf 10201653272) (lf 6644129827) (lf 6644129827)) (lf 106115691421857) (lf 52232909905947) (lf 3449251))))) (node (node (node (node (node (lf 548869) (lf 3178761) (lf 548869) (lf 548869)) (node (lf 93469629776035) (lf 12214255623) (lf 93469629776035) (lf 93469629776035)) (lf 106115557105825) (lf 12765570287405265141786)) (node (node (lf 647185) (lf 3309873) (lf 647185) (lf 647185)) (node (lf 10920724719606218129416) (lf 116558433779736) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 127007083520195) (lf 6913024035)) (node (node (lf 7822122132367603810436) (lf 3539285) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8781505959783715651750) (lf 15302393956) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15906513101) (lf 9150666052579047833768)) (node (node (lf 4093878299) (lf 3219847) (lf 4093878299) (lf 4093878299)) (lf 12282282134) (lf 186922681647172) (lf 132507057660081))) (node (node (node (lf 1089541) (lf 3178773) (lf 1089541) (lf 1089541)) (node (lf 125906229436579) (lf 15301640199) (lf 125906229436579) (lf 125906229436579)) (lf 5570617411) (lf 52232909938767)) (node (node (lf 1695919) (lf 3359035) (lf 1695919) (lf 1695919)) (node (lf 10994520702001000833058) (lf 11275026472) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1477224663142154308) (lf 129757943210180)) (node (node (lf 118207768879251) (lf 3408225) (lf 118207768879251) (lf 118207768879251)) (node (lf 8855234388183685070992) (lf 123159530176596) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 14027448523) (lf 13429734148748914294828)) (node (node (lf 2214846487) (lf 1089543) (lf 2214846487) (lf 2214846487)) (lf 11511308765289616048152) (lf 52232641470535) (lf 25233924152))) (node (node (node (lf 1368199) (lf 3244315) (lf 1368199) (lf 1368199)) (node (lf 56628003266595) (lf 12214255633) (lf 56628003266595) (lf 56628003266595)) (lf 55530505183301) (lf 53332689952801)) (node (node (lf 1812127763) (lf 3195205) (lf 1812127763) (lf 1812127763)) (node (lf 7315365933) (lf 126455917625396) (lf 7315365933) (lf 7315365933)) (lf 128107668906181) (lf 131407277777063)) (node (node (lf 18143619768329) (lf 3457383) (lf 18143619768329) (lf 18143619768329)) (node (lf 33538661834773) (lf 16107044954) (lf 33538661834773) (lf 33538661834773)) (lf 62127843418185) (lf 7584210991)) (node (node (lf 14966841503) (lf 1572869) (lf 14966841503) (lf 14966841503)) (lf 68723570860077) (lf 122060220711062) (lf 7449862207))) (node (node (node (lf 630789) (lf 3309863) (lf 630789) (lf 630789)) (node (lf 6715398561535624495238) (lf 15301640209) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 7822338331541218279556) (lf 141302345474265)) (node (node (lf 46732801155093) (lf 3195211) (lf 46732801155093) (lf 46732801155093)) (node (lf 3154468903) (lf 1572922) (lf 3154468903) (lf 3154468903)) (lf 13893198019) (lf 136904835915945)) (node (node (lf 720660063086346376) (lf 3506545) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 103366241058964) (lf 16107143280) (lf 103366241058964) (lf 103366241058964)) (lf 8265082710607389065360) (lf 1657386792662171728)) (node (node (lf 7084274890716363292816) (lf 16107044869) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 4228341791) (lf 136903762026649) (lf 3187075)))) (node (node (node (node (lf 548899) (lf 3178765) (lf 548899) (lf 548899)) (node (lf 55528894275619) (lf 1572871) (lf 55528894275619) (lf 55528894275619)) (lf 869299194305052832) (lf 123160135106716)) (node (node (lf 385055) (lf 3473717) (lf 385055) (lf 385055)) (node (lf 128104984289447) (lf 125354526933016) (lf 128104984289447) (lf 128104984289447)) (lf 118211393151171) (lf 59930162520101)) (node (node (lf 47830433718291) (lf 3473751) (lf 47830433718291) (lf 47830433718291)) (node (lf 11215841098488869093392) (lf 1572988) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 8707854109071898132676) (lf 1941707)) (node (node (lf 10478020867438799962132) (lf 3441021) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 31339772813337) (lf 1531270608053633044) (lf 9445818464107210014896))) (node (node (node (lf 565253) (lf 3162391) (lf 565253) (lf 565253)) (node (lf 125906229502117) (lf 16107044871) (lf 125906229502117) (lf 125906229502117)) (lf 13356277955) (lf 6376087583)) (node (node (lf 270353) (lf 3522875) (lf 270353) (lf 270353)) (node (lf 11611234467) (lf 131952670539816) (lf 11611234467) (lf 11611234467)) (lf 1477224663142154248) (lf 1062977070777794724)) (node (node (lf 100615985488019) (lf 3514795) (lf 100615985488019) (lf 100615985488019)) (node (lf 3959857203) (lf 136353669906516) (lf 3959857203) (lf 3959857203)) (lf 13893198023) (lf 16175177933)) (node (node (lf 4228112411) (lf 1089553) (lf 4228112411) (lf 4228112411)) (lf 33539064487963) (lf 1540282755446358086) (lf 141303956185305))) (node (node (node (lf 79790579942186610048679940) (lf 3211553) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88859811084653856798556166) (lf 1572881) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 97926681079912863791333380) (lf 1585320401457250336)) (node (node (lf 5570256915) (lf 3162439) (lf 5570256915) (lf 5570256915)) (node (lf 12684992683) (lf 12214288438) (lf 12684992683) (lf 12684992683)) (lf 8560226109437932765320) (lf 130857454854310)) (node (node (lf 31338296188949) (lf 3244397) (lf 31338296188949) (lf 31338296188949)) (node (lf 31339638464533) (lf 126458870415456) (lf 31339638464533) (lf 31339638464533)) (lf 101553901283135817486237712) (lf 16175194343)) (node (node (lf 53328528777241) (lf 14227767301) (lf 53328528777241) (lf 53328528777241)) (lf 11658617006051033448476) (lf 119311441764505) (lf 210014103650366))) (node (node (node (lf 9887797121271134814212) (lf 3457321) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 26940786663461) (lf 16107044881) (lf 26940786663461) (lf 26940786663461)) (lf 47833655337027) (lf 141302345441489)) (node (node (lf 83418980840616371454885892) (lf 3457357) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 7449468967) (lf 737338) (lf 7449468967) (lf 7449468967)) (lf 5167996997) (lf 132506789388457)) (node (node (lf 972865490711134344) (lf 3473779) (lf 972865490711134344) (lf 972865490711134344)) (lf 34638307680295) (lf 5839167571) (lf 1657386792527724592)) (node (node (lf 1335331) (lf 1015813) (lf 1335331) (lf 1335331)) (lf 106115691372719) (lf 136903761928345) (lf 3252619)))) (node (node (node (node (lf 1597573) (lf 3293453) (lf 1597573) (lf 1597573)) (node (lf 55528894341157) (lf 14227767303) (lf 55528894341157) (lf 55528894341157)) (lf 1153027620231053472) (lf 53332690034775)) (node (node (lf 1302673) (lf 3408183) (lf 1302673) (lf 1302673)) (node (lf 128104984289417) (lf 10201563160) (lf 128104984289417) (lf 128104984289417)) (lf 7896134315035445444742) (lf 1603340847750594596)) (node (node (lf 47832446984211) (lf 3391835) (lf 47832446984211) (lf 47832446984211)) (node (lf 106114751783081) (lf 123158724870216) (lf 106114751783081) (lf 106114751783081)) (lf 6376005711) (lf 1941613)) (node (node (lf 12684894365) (lf 3359103) (lf 12684894365) (lf 12684894365)) (lf 66524279136281) (lf 119311307415701) (lf 9445818463007429755056))) (node (node (node (lf 1613957) (lf 3375385) (lf 1613957) (lf 1613957)) (node (lf 8412526040113556504708) (lf 1015815) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1613893) (lf 123710025162959)) (node (node (lf 1319057) (lf 3162431) (lf 1319057) (lf 1319057)) (node (lf 3020251173) (lf 12080070708) (lf 3020251173) (lf 3020251173)) (lf 128106595147973) (lf 56631493189671)) (node (node (lf 6715326495144419672198) (lf 3375461) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3691405347) (lf 125358687682646) (lf 3691405347) (lf 3691405347)) (lf 16040714439) (lf 132507057823949)) (node (node (lf 6375858207) (lf 11274616837) (lf 6375858207) (lf 6375858207)) (lf 11584834534455804051498) (lf 12617996332616565440534) (lf 16712007896))) (node (node (node (lf 6198790635083801870468) (lf 3457315) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127004935774371) (lf 14227767313) (lf 127004935774371) (lf 127004935774371)) (lf 125907571876035) (lf 141302345490653)) (node (node (lf 1220629) (lf 3342663) (lf 1220629) (lf 1220629)) (node (lf 12684992677) (lf 117659958689846) (lf 12684992677) (lf 12684992677)) (lf 1663051) (lf 132506789404901)) (node (node (lf 10330428896601853558792) (lf 3285391) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11363446580124630417428) (lf 126459138850916) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 132505178595533) (lf 132507192058031)) (node (node (lf 106113677910173) (lf 737285) (lf 106113677910173) (lf 106113677910173)) (lf 106115557138589) (lf 136903762043081) (lf 141303956250817))) (node (node (node (lf 1286277) (lf 3195179) (lf 1286277) (lf 1286277)) (node (lf 31339370061861) (lf 1015825) (lf 31339370061861) (lf 31339370061861)) (lf 56630687899719) (lf 9445746397716005191840)) (node (node (lf 99516339626131) (lf 3244369) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819243183) (lf 16107044922) (lf 12819243183) (lf 12819243183)) (lf 7315497029) (lf 136905372803273)) (node (node (lf 50031738707987) (lf 3375481) (lf 50031738707987) (lf 50031738707987)) (lf 11437260579666835947558) (lf 6107619411) (lf 132507192074449)) (node (node (lf 2886000675) (lf 1105937) (lf 2886000675) (lf 2886000675)) (lf 105565935485086) (lf 9150562459341049888920) (lf 3326211)))) (node (node (node (node (lf 1335443) (lf 3244303) (lf 1335443) (lf 1335443)) (node (lf 95119098552483) (lf 737287) (lf 95119098552483) (lf 95119098552483)) (lf 5033730115) (lf 6510338135)) (node (node (lf 1433735) (lf 3522871) (lf 1433735) (lf 1433735)) (node (lf 1044931881915957384) (lf 12886278184) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 44535120453701) (lf 130307766132933)) (node (node (lf 84023517546404981246148614) (lf 3211615) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 132503030833321) (lf 136352864600136) (lf 132503030833321) (lf 132503030833321)) (lf 7449731147) (lf 68727060930637)) (node (node (lf 14832607389) (lf 3473791) (lf 14832607389) (lf 14832607389)) (lf 66524279021593) (lf 118761551593620) (lf 203416228479026))) (node (node (node (lf 319495) (lf 3490073) (lf 319495) (lf 319495)) (node (lf 56627600613411) (lf 11274616849) (lf 56627600613411) (lf 56627600613411)) (lf 46734412128323) (lf 123160269340830)) (node (node (lf 1543675923) (lf 3350935) (lf 1543675923) (lf 1543675923)) (node (lf 4094042157) (lf 117659824472116) (lf 4094042157) (lf 4094042157)) (lf 128107668906183) (lf 1612345298024710182)) (node (node (lf 1253401) (lf 3506533) (lf 1253401) (lf 1253401)) (node (lf 1482805) (lf 14362312790) (lf 1482805) (lf 1482805)) (lf 53331750412361) (lf 7584211047)) (node (node (lf 12819095707) (lf 12214255621) (lf 12819095707) (lf 12819095707)) (lf 1548349) (lf 122060287959238) (lf 25502392380))) (node (node (node (lf 368657) (lf 3309861) (lf 368657) (lf 368657)) (node (lf 100617059360931) (lf 737297) (lf 100617059360931) (lf 100617059360931)) (lf 117111747322053) (lf 123710025179297)) (node (node (lf 46731190509587) (lf 3457353) (lf 46731190509587) (lf 46731190509587)) (node (lf 1433647) (lf 126456051843126) (lf 1433647) (lf 1433647)) (lf 1486237360290619458) (lf 136905372803303)) (node (node (lf 84122774184073) (lf 3408241) (lf 84122774184073) (lf 84122774184073)) (node (lf 12617949348) (lf 131956831289446) (lf 12617949348) (lf 12617949348)) (lf 123709085556937) (lf 1974385)) (node (node (lf 106113677893785) (lf 15301640197) (lf 106113677893785) (lf 106113677893785)) (lf 103915929829532) (lf 136904298930389) (lf 141303889133760))) (node (node (node (lf 1679533) (lf 3457325) (lf 1679533) (lf 1679533)) (node (lf 10920724719606218145828) (lf 100065759117336) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 98531217785703672605851654) (lf 6913040483)) (node (node (lf 117108525703317) (lf 3391829) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040452267) (lf 14228652116) (lf 16040452267) (lf 16040452267)) (lf 14832738507) (lf 9150666052579048063176)) (node (node (lf 10604478619) (lf 3473785) (lf 10604478619) (lf 10604478619)) (lf 11437260579116744491030) (lf 6107586579) (lf 132507191877809)) (node (node (lf 87650737709102135901454371) (lf 11274616839) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 141300197744829) (lf 1558297154224275530) (lf 3482023))))) (node (node (node (node (node (lf 548871) (lf 3211529) (lf 548871) (lf 548871)) (node (lf 1351717) (lf 12214919222) (lf 1351717) (lf 1351717)) (lf 141300197728433) (lf 123709890928845)) (node (node (lf 253959) (lf 3375413) (lf 253959) (lf 253959)) (node (lf 97318121824421) (lf 117657945423896) (lf 97318121824421) (lf 97318121824421)) (lf 118211393167559) (lf 13060754226330580041762)) (node (node (lf 7822230220957683957892) (lf 3359063) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1450033) (lf 15436611686) (lf 1450033) (lf 1450033)) (lf 14832738501) (lf 9150666052578913616040)) (node (node (lf 2214830101) (lf 3375485) (lf 2214830101) (lf 2214830101)) (lf 104465886920854) (lf 1531270608053633044) (lf 141303419314353))) (node (node (node (lf 73733) (lf 3195157) (lf 73733) (lf 73733)) (node (lf 99517413531813) (lf 15301927012) (lf 99517413531813) (lf 99517413531813)) (lf 6644359235) (lf 6376087639)) (node (node (lf 927837191354318982) (lf 3391803) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1342097980676988962) (lf 123156577386536) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 12101424440460528091144) (lf 129757943210148)) (node (node (lf 100615985504407) (lf 3440993) (lf 100615985504407) (lf 100615985504407)) (node (lf 8855301943827497320592) (lf 125358553464916) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 14027448519) (lf 13429788193594314162220)) (node (node (lf 4228128799) (lf 1106053) (lf 4228128799) (lf 4228128799)) (lf 34638710399027) (lf 52232641470487) (lf 25233924152))) (node (node (node (lf 1630343) (lf 3277083) (lf 1630343) (lf 1630343)) (node (lf 56628540137507) (lf 12215001142) (lf 56628540137507) (lf 56628540137507)) (lf 55531042054213) (lf 193520556818512)) (node (node (lf 3422740499) (lf 3227973) (lf 3422740499) (lf 3422740499)) (node (lf 90673421238059478307651620) (lf 131953475846196) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 128106595131529) (lf 128108608413863)) (node (node (lf 31338296188951) (lf 3506535) (lf 31338296188951) (lf 31338296188951)) (node (lf 29140480991253) (lf 16643981402) (lf 29140480991253) (lf 29140480991253)) (lf 62128917192781) (lf 7449927759)) (node (node (lf 8191210140627843104918) (lf 1572997) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570860061) (lf 123709622509781) (lf 25636487262))) (node (node (node (lf 368669) (lf 3375401) (lf 368669) (lf 368669)) (node (lf 8486285992611741450374) (lf 15302008932) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 8412634141899923931268) (lf 141302345474257)) (node (node (lf 46732801187861) (lf 3244363) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228243499) (lf 13422362682) (lf 4228243499) (lf 4228243499)) (lf 113263389532354) (lf 128108608430249)) (node (node (lf 7969714099905612644488) (lf 3359091) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1499191) (lf 16644014200) (lf 1499191) (lf 1499191)) (lf 8855378520966094717072) (lf 1657386792662171696)) (node (node (lf 8264866511433774596240) (lf 16107217008) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 4228309039) (lf 136904298930377) (lf 3195139)))) (node (node (node (node (lf 9518817198302440767492) (lf 3195149) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29140078370853) (lf 1572999) (lf 29140078370853) (lf 29140078370853)) (lf 1153027620231151792) (lf 123160135041180)) (node (node (lf 647199) (lf 3506485) (lf 647199) (lf 647199)) (node (lf 128104447402121) (lf 126454038577176) (lf 128104447402121) (lf 128104447402121)) (lf 127007486173379) (lf 55531981545509)) (node (node (lf 30238650343447) (lf 3490135) (lf 30238650343447) (lf 30238650343447)) (node (lf 11216124826914795126800) (lf 116561655005256) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1695823) (lf 1941675)) (node (node (lf 10537361557) (lf 3473789) (lf 10537361557) (lf 10537361557)) (lf 66524279136309) (lf 186922681532436) (lf 8892402629997261095088))) (node (node (node (lf 1122437) (lf 3211543) (lf 1122437) (lf 1122437)) (node (lf 6641602578041397330052) (lf 16107233392) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 13624713411) (lf 6376054863)) (node (node (lf 401425) (lf 3178813) (lf 401425) (lf 401425)) (node (lf 11745452195) (lf 136350717116456) (lf 11745452195) (lf 11745452195)) (lf 1477224663142137864) (lf 1892455)) (node (node (lf 118208171532435) (lf 3195235) (lf 118208171532435) (lf 118208171532435)) (node (lf 3557187619) (lf 14228095060) (lf 3557187619) (lf 3557187619)) (lf 14966972619) (lf 16175177901)) (node (node (lf 6375596059) (lf 1187973) (lf 6375596059) (lf 6375596059)) (lf 33539064422427) (lf 1540282755446358038) (lf 140754200363224))) (node (node (node (lf 79791760533807327459983364) (lf 3277089) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 88859811120685952352403462) (lf 1573009) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 97926681115943859833552900) (lf 1585320401457250336)) (node (node (lf 10134659219) (lf 3211591) (lf 10134659219) (lf 10134659219)) (node (lf 11879686309) (lf 12886392886) (lf 11879686309) (lf 11879686309)) (lf 8560262138234951729288) (lf 1071984270166769830)) (node (node (lf 84626873552489231146975240) (lf 3309933) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 33538661720085) (lf 131956428636256) (lf 33538661720085) (lf 33538661720085)) (lf 101553901350691461298487312) (lf 16175194319)) (node (node (lf 10625473221738958618640) (lf 14228168788) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 11658900734477227884572) (lf 123709622509769) (lf 210014103650366))) (node (node (node (lf 1286289) (lf 3506473) (lf 1286289) (lf 1286289)) (node (lf 31338833174565) (lf 16107315312) (lf 31338833174565) (lf 31338833174565)) (lf 56629748359235) (lf 123709622460577)) (node (node (lf 86321931657363) (lf 3490125) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449600047) (lf 15033172026) (lf 7449600047) (lf 7449600047)) (lf 7315497035) (lf 136904835899593)) (node (node (lf 972865490711117960) (lf 3506547) (lf 972865490711117960) (lf 972865490711117960)) (lf 34638307680279) (lf 6107603027) (lf 141303419363565)) (node (node (lf 2617548835) (lf 1089660) (lf 2617548835) (lf 2617548835)) (lf 106115691372703) (lf 9150593986187843240136) (lf 3260675)))) (node (node (node (node (lf 1204359) (lf 3326221) (lf 1204359) (lf 1204359)) (node (lf 88253503491431971867082756) (lf 14228185172) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1153027620096835744) (lf 53332690034767)) (node (node (lf 1433745) (lf 3424567) (lf 1433745) (lf 1433745)) (node (lf 792726454291169416) (lf 98967321215016) (lf 792726454291169416) (lf 792726454291169416)) (lf 8486430125394151096454) (lf 1603336999258325028)) (node (node (lf 47832447049751) (lf 3440987) (lf 47832447049751) (lf 47832447049751)) (node (lf 132503030849705) (lf 125357748158536) (lf 132503030849705) (lf 132503030849705)) (lf 7449747535) (lf 68727060930661)) (node (node (lf 14832378013) (lf 3383707) (lf 14832378013) (lf 14832378013)) (lf 31339638497305) (lf 121510330671253) (lf 811091))) (node (node (node (lf 1105927) (lf 3408153) (lf 1105927) (lf 1105927)) (node (lf 8412526040113757855876) (lf 1106044) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 42336097181763) (lf 123710025162911)) (node (node (lf 1450129) (lf 3211583) (lf 1450129) (lf 1450129)) (node (lf 4094009387) (lf 12886376500) (lf 4094009387) (lf 4094009387)) (lf 110514274869385) (lf 61029808136231)) (node (node (lf 7895918115861830975622) (lf 3391845) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3691405331) (lf 126458199326806) (lf 3691405331) (lf 3691405331)) (lf 16040845519) (lf 132507057823917)) (node (node (lf 10805829783) (lf 11275378728) (lf 10805829783) (lf 10805829783)) (lf 11584834534455804051482) (lf 122610110881991) (lf 140754200363224))) (node (node (node (lf 7379382255801213173892) (lf 3178789) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 100617059377319) (lf 14228267092) (lf 100617059377319) (lf 100617059377319)) (lf 117111747289283) (lf 123710025212065)) (node (node (lf 29138736029715) (lf 3375433) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906218149) (lf 12214550582) (lf 15906218149) (lf 15906218149)) (lf 50032947060803) (lf 136904835916005)) (node (node (lf 10330428900450345598984) (lf 3309935) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11363464594523139899412) (lf 131956697071716) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 123709085573321) (lf 16040911055)) (node (node (lf 106113677910169) (lf 1089626) (lf 106113677910169) (lf 106113677910169)) (lf 105565801316524) (lf 119311441666201) (lf 141303956119745))) (node (node (node (lf 1679493) (lf 3244331) (lf 1679493) (lf 1679493)) (node (lf 26940786647049) (lf 1187964) (lf 26940786647049) (lf 26940786647049)) (lf 56630687883331) (lf 9445746397716005126304)) (node (node (lf 117108525670547) (lf 3342673) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040468655) (lf 16643981370) (lf 16040468655) (lf 16040468655)) (lf 12249124497688531386436) (lf 136905372803241)) (node (node (lf 10404224882845128286226) (lf 3408249) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11437260579666835947542) (lf 5839151171) (lf 132507192074417)) (node (node (lf 3422871587) (lf 1187975) (lf 3422871587) (lf 3422871587)) (lf 105015575691422) (lf 9150593986187843141784) (lf 3350935)))) (node (node (node (node (lf 1597587) (lf 3260687) (lf 1597587) (lf 1597587)) (node (lf 99517145063587) (lf 1106010) (lf 99517145063587) (lf 99517145063587)) (lf 5570601027) (lf 53332690001951)) (node (node (lf 1695879) (lf 3178809) (lf 1695879) (lf 1695879)) (node (lf 1044931881915941000) (lf 109962437656616) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 40136939708425) (lf 130307766132901)) (node (node (lf 84023517546408279781031942) (lf 3318163) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 132504104607917) (lf 13422788680) (lf 132504104607917) (lf 132504104607917)) (lf 6375989319) (lf 68727060930605)) (node (node (lf 8117414157133615939732) (lf 3506559) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11511025036863824265240) (lf 120960574849172) (lf 2039929))) (node (node (node (lf 581639) (lf 3522841) (lf 581639) (lf 581639)) (node (lf 30239724216359) (lf 11275477032) (lf 30239724216359) (lf 30239724216359)) (lf 55530505150531) (lf 123160269275294)) (node (node (lf 1812111379) (lf 3547567) (lf 1812111379) (lf 1812111379)) (node (lf 7315267629) (lf 12080332852) (lf 7315267629) (lf 7315267629)) (lf 128106595147913) (lf 1612349146650951718)) (node (node (lf 18143619768341) (lf 3359079) (lf 18143619768341) (lf 18143619768341)) (node (lf 33538930286643) (lf 15033172058) (lf 33538930286643) (lf 33538930286643)) (lf 62127843434569) (lf 62129856897103)) (node (node (lf 14966579355) (lf 12214902838) (lf 14966579355) (lf 14966579355)) (lf 33539064504365) (lf 122060287959190) (lf 208915598770236))) (node (node (node (lf 630801) (lf 3162407) (lf 630801) (lf 630801)) (node (lf 127005338427555) (lf 1187930) (lf 127005338427555) (lf 127005338427555)) (lf 125907840344261) (lf 141302345490641)) (node (node (lf 46732801122323) (lf 3490121) (lf 46732801122323) (lf 46732801122323)) (node (lf 3288719399) (lf 131953610063926) (lf 3288719399) (lf 3288719399)) (lf 113813212455107) (lf 132506789404873)) (node (node (lf 119307280507029) (lf 3441009) (lf 119307280507029) (lf 119307280507029)) (node (lf 12617949332) (lf 136354877866086) (lf 12617949332) (lf 12617949332)) (lf 132505178579145) (lf 62129856946257)) (node (node (lf 123705863938201) (lf 15301910628) (lf 123705863938201) (lf 123705863938201)) (lf 1564735) (lf 123709622493337) (lf 141303889002688))) (node (node (node (lf 918828892453732484) (lf 3178801) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10920688686960707141640) (lf 10201022488) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 98531217821735768159698950) (lf 6778806339)) (node (node (lf 117110136316053) (lf 3424597) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819226791) (lf 14362869846) (lf 12819226791) (lf 12819226791)) (lf 15906480331) (lf 9150666052579048063144)) (node (node (lf 1286173) (lf 3506553) (lf 1286173) (lf 1286173)) (lf 105015642742935) (lf 102157552558725185994768402) (lf 141303419347177)) (node (node (lf 11208532131) (lf 11275395112) (lf 11208532131) (lf 11208532131)) (lf 106115691323553) (lf 1558297154224275482) (lf 3514795))))))
set_option maxRecDepth 524288 in
private def p2470577 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x26d40158027180330041404c1b983621b2635c867050131664d489a10f4a25d440189950f961f242918c5898d33194633c333138131961ba8c639822224a630c321082d317e39d86cc854b0a9408989bd18bb08e462dc109070931663a48092912320044484c5786420a72628c5d117b531365ee88fc986b200c4ca87c897bb1fe44bb87a4875f2f8c3d242a5847204241528bdc86e31e9c4bb898b11120d52152c9d1054a26d411c8147035604241b88373075e27a461a86fb0de21bdc37289c913ba27944f0867d18a231344ec4c558b16314e3ff890298a300b401580270a92313e25788d90ff224dc34b4c4d8ba2312e016802b004e1a5c49b87f911b212ac23585c098931a5c623c58b188b24ec4b189009887162c620c355187f240c61ec92d111d30d609e89ab134600b40148027004a271461a89e117ae015c4e4829d064227943da85d10b9627644e68c3b8a9212bc2c78c3991b230de4c588fc986b00b401387b50f6217442ea87d513b227244f285490e7a12bc3e48c3387a2235a618cbaf111930be115829898571f245f1c97507a3265c4ca43af938227444da8239005600a41d783d117c627843d3897512ee200c3fc88a511120ed41aa83bd13722fe45f289dc97f319f46154be584560d725f1c02d004e2f8c4e487a712fa1ff446e84ab08d61b421e8c9b50472018c03089a9005a00ac014802713422fe45f289e10492024c40c87e5109622bc0e887a712ea25dc4be88030ff21ff44528889131223741da835507a21ee461789c9095612bc35a85491856279437689dc985f1be437989e518431c5c4ee4be5805a00a401386db17c61b844ee89c913ca30ac3d3879712ee25f43fc87fd11fa23742c584ab095e2734235854917ca17021d7c3af184130b65e98974985700b4015869718532efc3d34c2792f230964bd895e98431e9c4bb87f913121ef44f64bf997f230844f04c2388e61ae2610c02d00561e9c4bb897d0ff21ff449b88dd17b2272437989dd183f19f434b4bf997c62fe44e44c1d91ba306e4b1897c983326a400189a10126093c40e886392e6218a60bc74d0d990a9611c8109054a044c5ee4c1590062292609c9ab13460e1c1f783ed014d304640189750f4d302e2d685210f8d0a9608482a5181626f2607c32d181b00ac0148354981708e41c24c0987be0e1a603c3c313d930162458be698032fac4364bfb8dd62fc623084d297bf12ac468cbfd10dd0a964e882a50472051c0d5810906e20dcc121823f13c22fc45fd89e917ae27244e88061135200b40138005000226846008093103620743f487ed108623445ef817898032f6446b8803114a265460083b51381300618381c9077a2714600841698071b5c3d74c018faa27943a187c897f704240d58147047208fc12189e113a22f8c4e48bfb135200b401380051342024c40e87ed11a21eac23f897f17ff12ac5fec7ff11bd2fee0a38bf997b223745f5c7fd12fa1e9a5f1c02d005600a45f5848b12ee2f9c3fc89cd11fa24dc2c587970d2e2f8a5fbc90b12f6266a5fac7d50f612fce24586d097e327444f089a9005a00ac013800513420a14436886f0ffa1ffc4be88df17d627245ec84ab012611fc5f7c81d17db25cc4684beb97ae0eca152c23902120a945eec38513790b9604982e510351fc64e4862588ea12aa30bc5750c4a11e42d643b38f4e27a2172c7e910ea0a9a152c0610356000417282a50fe205e41d98239028e04244d4802d0052009c00289a10226090c4e889e117ba27a430b8093103a1fb446887ab08fe25dc4be87f90ffa23f446e84ab1392122c5f389cd17d315bc2c54be78b92170230bc11313a2090c4f0814702121eac4ba897d10061ff44ca88dd17b2272424586170f952f962e389d897c7277436c86d08c2f184c30b85c30b9e27625f0c7a7177b2ef44444bdd93a2278415283b3135200b4013800513422f5c4e48bdd012620743f688d117bf11fc25588d711b2200c3fc899511fa1f2c01680290c2617ec2c3cbc90b0e27325eec06300c226a40018bd911ae200c4ca82a710e61f9442581d10c2e1f2a5ecc02d004e2f6243cc56f13991fc617280630006211c3f88879054d2f6e3e987ae97b312ac28984ae97af122c37186d0854b018c0308003000205dc152884712aa21e25eac32d07860d425e9c997127d2f462238696979f19f434a4bcd8bd61eca5e5c3d300fd2f262e585be978f1aa435385090e6e01fa5e2c6a90d4e14242324bc38a6a0c0c0534bc1932e219a5dfc937177b262c4bb4bbb822e04545c24bb995160394560494592c625125dbc0d50b112ed610386aa976703541aa4bb188821a4a5d7c7fd12752eb608983769757111c2c24ba984860dd25d3c11301ca16bc2c48ba5973e241a5d1c7f911120d4a5d0c0df0b112e7e40188fa973b200c48385ac9727003c10a8b929737175c2e04b9990362e5e036880f8fd2203a3f1c7e3001d2e560078b9380da1f8c4c1880c972325d45c7c99711252e3640c898311e12e2e1f087c89713122c2de4b87888e2c525c2c24704922e0e00780930fce261440d4b819036024a5bfc7b916fb1fec4c64b7b92ce265c4ba4b7984ae029c5bbc0b3016a2dd60b68a3a96e704ac2e04b7184b61b425b7c21f06c12db611586a896d72da45678b6b072608ac54e4b6b86ba2da6567838f156d) (ReplayFast.packedGroup 6 0x18743e547ed80c226a400089a10f961f24317862705c632b21b5ccdd10d1001615281ab021200044d0836b06ce047c41887ed103a001467b89ab134626a44d08cdf073a26d44e2838504b6095c1c189e107de029c28780930e9233fe3e48cfd932a33ee4018cf992ea1e8267bc3df19eb04241c14cf389161b2a66fc029004e336a002c36b02120014421c3df07051fa63e3864987a2248a032cc4f106d00164f48061035600044d0836b06ce047c41787e9108605e441887ed103a23944e882a5005a00a466f87b30ba2172c4ec89cd0ade163c47d88fd10061fe4489892500ca001430c85fd0c9233c628884d899df0bfc0534ced8b1e152447f865119d71fec4934cdf935226844e287d70faa27644f286190c96248c40189950f9a1d0c3a28092993b240c3de87ff13212e7e5cf899487671b743d7436b93a20a940d58029004e26f44e2836b06d20dcc1d98cdf193933a641e8ce78ffe25fc3d24ce58c42193c671c5170f8d337e016802b0052009c0ac883b0ffa21b446e87b119620a044e489b5095e1bdc3d989e50ba215244ec4cb18056009c37d8cb0876700a401383b3193b336c4f44c4f9316222240dc6130b0f0ebc3e343b380c226a40148027000226843eb89d907ce0f840bb88430fd2206c0498621193a2654401883502b10dae15281ab021200a40138587189e0dac0ac8835107620f440187fd0ffe265446e897f076533360168027199a12bc633c54913c90ece63383b2999f2fa44ea4c6798ce2724016802719be1f2c4ec86130ba2170c23584aa98cf17546674c4f8b0e0a94016802b004e319c1c88395136a27a43d887b319361bec37886f70ba227844e489dd13ca27642a4867d189d338646c8cdd931624da633c029004e056441a88031126319c1ba4587854a06ac01480270b0e0dac0ac8835107a200c3ff899512fe33744ec8cdf80c226a400089a10f961f24310861905da32b266ec7d707652f5e5eb87b48b0f0a94084858699b71e940ac8cd992fe335e496883c8b0f00b4014858707220e544da89e90fae1f544ec89ed13ca335c4e6858f11f623f447f88030ff21fec4ca8925131a1f24328875f0f71335e01680270b962f243da85c10c261bec23587cb13922ffc4cf4587805a00a40138159106a20dc41e88030ff21ffc449899511fa25fc2c34c2b8f461cf46154cd58dea1eba360c3750f321b02669c45d0b31333e3d78bd784722f5c6674cd18ff625e2420c9831081333636e86f7199a2782667c9e10df6333612189b49997090c4f04cc98df61ed2660c7cb0a461f222c3c7cb06ea1e94309879b0b0e27a2656c09302f2206c5e0c98510850a960d58109028e0a945e08113138a26f465689d919320f7c30e8cc113d227b43e589951006219c44388d711f624d46628cc7805a00ac0138caf0f6627342f08281139226d4255847519362782662c9c10faa0ff44f2802b004e2f544dc838506ba32c4015825b045627844ee8717179d234646884ae99871bdc4f24cc18c3a32ea65fc45b197b137c2194cad938a26f403089a90002190c0e8884b0fca21040bc8c990c4e32f44f487d7195932f61ef8cbb8f4a2f8c3e54cb98e861f1a65bc803132a1f2a65ac321082909ee13d89b4996717743d94cb1850226d2657c02d0052328a656c02d005600a401383850f6617742f389cd139215b42c588fd0ff221a446c8281195712ac4da847504b62782654c22b0de61a9a653c97d128a1aea652c46300fd328e2b6858a99431ff44364c9f88ae166264ec7d50f8e1d0c4f24c9b8dca1ec25e0cbc107be04246498c99870626f264bc6130f8d325624885c499270f844e04c918f4e323e3de8c8d92ee322e4c5898899131fe44c487bc98d3174461dc7d70f5d2f064e88c6913d20a940a381ab0212018400089a1187626f408f882d105e20c43f287e90fda212c43f8843103a05dc5e0817898f7172c3da4bc180c226a463d89b5178227844e281d10c3226ac4d189a90056009c4d083850706098c1f780a70a1e124c04985c10b9627345f488fb11fa200c3fc899510d21f44171827a978326d409e8063135200ac01480270d5e2f044ec8619138a321c4dc832d06aa221c44488030ff2265443487d104f61cf43a4830e990f268c012838507060bfc133801d03fe0d741b083d507fa0414642c5cb0f652f062e88bc098f322243fc886905012f0601580270f6631e41408bc1132931ee63d8c8398de278263dc061135227140e886191356268c4d489a1070a0e0c12b83ef014e143c04987490fa2265440188fb17d227345e485cb0a6617025f4c02d00522fa263cc7d30f921cf44f24c3b987626d463c89e118f60dd43cc879b005a00ac0148027050221a43fc88fd126e162c34b89cd13ba32062e58c7f8dae1ed263ec6130f9531ee01580271126200c6354c79805a00ac01480270502219c43488030ff2224c49f88fd06ea1e643cd86bd0b1611ac4e685cb0b81312e2ea87ae987700b401480271896278437287b50f6217442e585d513b227344e489c50faa30ec4f24c4b98ce00b401483751896224c2e58803139a23ec2c74c77926e1aec638c7f91281312e3da86fb0de227244ee867d189531a615281470356042400089a118d226f408f88310fda207462c8c7113c131d630c87ca98e7184c2df4c7198da31be12d838498db)) (q (ReplayFast.packedGroup 6 0x22e61c2838304b60f7c691483d81260fac40f8955117109ee11586ed0d4d01864388113137a00144f48111021200a401387a512fe1ffc41e81590f4a25f43fe886d12ea200c4ca8061135200ac01389a107060f7c1c287cb0f92337c11c862f03a2212c3f288191236024c4f082e304b609ea69dc4750d7121c600289e910e20e6c69ccbdd111234ae60789c09a1f00ac014832b06e121c600289e910e226f408489b907060e141ef8d0f073a26d412d8d2393c21e844ba897710061fe44ca89370f92347c39e89dd13ca346e11586ed1a231cac3534d0f800a27a443889bd02120e0c1ef8061135200a4013800113421e944ba897f10061ffc4ca883d0f9605640d98d39023e0744671c82d1306212a62cc51519c5246e4218c5890e3009c014800513d20e544e88109021e33a40ac806113521e944ba897710061fe44ca88fd19261f243e585231a7227640e8884b0fca246c3198be9139a171c4384d0d862a1032655c02d004e34aa643c3210819208e49087f781261fdc4114bff90da237465540058212321c08989bd000a051c5ff89c51a1e200c3d98995198e27642f389c90bba27341c183df005a009c65788fd0ff223646704cc7870633161ef8cde98870f0c1db4c078a92193a5ffc38307be3432452c73d1a3e348c3e347f1805a009c66486e513922ffc4f040058212321c08989bd000a33143f888a51371237e2b68c42914b2704196802b00520d544438889111e200c3fc87ff114a21a446c8903198e08e41c383df180e0eda3f8cc87022626f40848cc50f6627143d88027027a00ac1c183851a220f7c1f68239100624fc68d89b5050221bc3ff88df0fe227843718d3b139134f62ba86150bfd34ee016802710ce21bc40187ff132a237c670c7cb0b5612aa662ccc5199b27643eb89c4998b26f44e289ed07060e141ef823919be26544018867110e24d46624c998056009c1c1838507be0ff411c87cb06ba2654145880318d626d2643c9d1021232640a38ccd0f6617544e485d113b200b401387b1190e26e41cb89b519361bdc3788ce113c1321e3d889c50f6617544e485cb139a17444ec813d005a00a4013858f11fa1fe446c84af0a92279437b86dd136a321c1c889bc99c327944ee85491a3e33842574ccd999a17442e585d513b227344e489c519db00b401487d519da279269bc8fd13162492666c02d005227143eb87d513b2279466689cd0b1e23f43fc892518e6192a666c9c5005a009c5e485c10c261ed42358ccd13921524255864f1a6333ac46d4ccd827a1b8c37d89b507220e5c4de8c87137132664e881091a6234dc2e885cb0baa27644e689c91a760f7c66788fd0ff232643d88cc391b221a4016802b004e333414084af136a15246614d3b8ba227642e589cd005a00a42c788fb100626543e58d398c32275269bcd310f6534ce21684969a632744084802d0052009c69985d10b9617544ec89cd139227143ea8d3113c934ce69983df13a20424016802b0052009c4e287d513da27945eb89cd0b1e23f447f87f90ff620dc434898d02b21ef43dc81c9077a1c5c4ee87b5081a1bc4183828513692f5e3ea89e50fae2764016802717921704309846b17ae27242a484a711b634d63fd89270c8d2f5e5e485c10a6611ac309848b17ae2782699c9d1021200b40148027138a1f5c3ea89d913da279436085cb0baa27344e48d318a92163c47e87f911b22494253864708d6184c2e246c1805a00a401386c11392152469889cd0b1e23f43fc88d9124a129c323846b0c26170a698c549005a009c5e485c10c2611ac2538cb711ad1b0601680290d8227342c788ff0ff626343dc871713ba34be37787b498270cac1aa46c197922f9c30985330916278439e87cb132a266c40187fb10ce225c4a18c130d8226f2696c9c91a571524257436b86d6347a694c73500fd21c62df86131975200640088709a4f1cac3c74bd78e7a1f1c4ca899b10061fec4338943182626f45eb86be9827304c3da823919611b065f3846b17ae1b02692c7470f8d21ae4bd886a9a470f4449a4d219a021ef268bcc4717a10a9631087ce800b04240028113137a0a944f488431a2d347e016802b183d347623086a49a2f1e844ba8803132a1f2c31389d4854b001408989bd0212210c1524d0196fa222a5ffcd1708ea2ffc4a347ed96fa23fa152c109054a001408989bd1a0204f468689c51a1e200c49f89950fda26e41cb89b51a371ec464d86fb0dee1bc44f089c913ca277423a8d198e7a2f7e33e86b88fdb06ac084838507061ecc11c83ed0f62345c4da8d1913c21b8c4e481ab005a00ac01387cb0fda16ac5ef827e9a3326d411c802b004e1fc446f87ff10de1fb413f4d178472096c37d86f113c227244ee8d1588ea344e33e86bc9a1f04f446b8d1113720e5c4da8d0f0f61344649a88d710ce00b40158027070a0e0c3d9823907da1ec468789b504fe1fc44f086e30dae1b744e489dd13ca12bc3b1869a8fe3268c0168027004a1abc133801d03fe0d741b083d5020a17843f84d0f805a009c64d86fb0fe22782686c9c50fae276430e87cb1a172654684c8031246192a683ccaf1399341633e873d0d753406013802902b220ec3fe886d11ba20d440189951a0232aa681c25b0d9932ae016802b004e0e1411c87b119620a0465589c89a0327143eb89d919bf) (ReplayFast.packedGroup 6 0xb40158027138a34fc4e680ff0f4e25dc4be87f90ffa24dc46e8625095e278429d8d071a93177c4ec8cab13ca0c84370879518ee35ba683c001005a009c3d5897712f225f43fc87fb0ffa23f449388dd095616ac6838871800a26c408480ff02d207240f1887098ef08ac1b04c67800a26c463b85cd18cd31de5bc8001021231da5bccd67137200045bc89d1000a26c46a485e3139a32bc48187ff111e04242f489d91a560e3c4de88fb100626546634d499ace26e45bc89d1000a26c4029810902da35244e68caf11f6240c40187ff132a223c4e281e3000204244ec8d2b071e331c4de4d49800a26c4029810902da35240008d6b0de61b9c4ee89e11a3e35c65df87a09ad704246b389b9000a26c4029816b01e600046a2838f137a35c42298d6b099d35c64d180251ae535ae0008b7913a2276400289b100a604240b689c503ae07246b88d6b13c21e844bb89790ff21fec49b89271a3e193c4ee853b17e135ce6af80229ae326ac4d18489014e096414e82f70d992de66b389b9000a26c40298001021226ac4d185d702da17042df84870376029c4e28b791adb0e3c6874d67800200144d88d6713a235b42f18d5c9adf1c5434d89dc9adb00046b389d1000a26c4029810902d603fc6aecd5d139935ae0f1861d13b135a63fc89250c95359e00289b10212014c2eb816b01fe319e4e68c670001359610f8d6384a20a6a6b0c1ff06b9357e12983849abb32bc6adc8fd0ff2352e4bb87a09113000444489cd18cf319c3d04c778b8227242358d569113222400080051362042463b8d4a9aa333443d04c77800a26c46a885e3139231dc4e880010212356c64189bc9ab700043d0888906d200144d88d510bbe276463b89d112ea200c4ca8cde9aaf00b40138d569aa7258c46e4d51800231dc4e888890212354c4dc838f137a35444e48c83990635666aa86249aa322240008d531aa226e26a9c005136204244d5802501fe05a42ce859b032e141c03f822706ca10244e24c77800a26c408485cd0b7e354c4dc80ff18ee198c0b44d53821200144d885cd0b8211ac000802d004e354c4e48d578956355646e87fd12fa1e826a9c889000235461c789bd138a00144d8810900a605b4201838298ef042400289b10b9a17042df85331356268c01280ff18ee05ac0b4859d0b36014c0dd8197085a141c05381e9092e119c2058259185d353e31a8d4d890e170a6a5c9b507260e644de89b9138a0e0c07f83fd06bd35260f189c496f326f41f68b79070d351e3a986ca911300044448d399a7226e26a2cd390001350e38a86a49a8308e43694d3f989a32ba696c26107093336331816c992718543254c77800a26c407f8109134600942e085bf0b3a166c25a8533085a141c24b84670db612da636c4610b4122264448001000a26c463b87a512ea25dc4be88030ff21ff44ca88fd11ba32bc4e685df0bc627644e4862513c231b464989bc98db000408483850472096c6364ccb87c2337a649cc9319bd189601680270c4931de00289b113a217344e680010f4a319e4bb87f911fa333a49dcc3712ed222600289b1021200043d289770ff223f44bc87fb124e222465789cd01fe05a44e288b988120d7a444c9d11112229666789cc911300144d8810901fe05a42cd85bf0392195c30988718c96276225bc005136204244d589a3004a03fc0b5859d0b8212dc02c47f184721b32000c9e918ce27a4000802d005600a40138c77138a1f5c3ea89d913da27944e0832d07860d5c444888d0ff21ff446c893b199a34b21d0c7b9023b0f444c340618bb21ed2000c9b900c227a400289b1021226ac4d1802518ee1eb400089c50fae1f5443889d913ca26f430e8383070a22943f8840300b205b2000c9e900c226e463b8005000226844e28871023a0e844168983113d21c63ea89e50fae27643d68005136204244d589a3004a0da445c8ccb0dc6333443889e0999b1bbc371891a98ef00144d887b50bd617644ec89d1138a1f544f2861d18ed01864f4806118cf00144d88ccd13a200b401387b10f6617b42f58d3f1392276447e89010ff21ff446c893b18ce12ba69fc5e51a0d333600289b10d8317643d9406193d21b046668061137200144d889c50faa27b44f2861d18ee1874016802b004e1ed445289c90a9212bc46c89c10ff222245ea48a58dde1b8c4ee88a513c11b0636089e898cf348c6334d358c3a337c676cbf70b592ffe4bd890a80c31b0403087b3000a26c43d881090bca17b42f589cd139227645ff8cce99332e942d64bd7932e241a030c9c50d8200144d881091356268c01287d70faa27644f2861d18ee1ed464c89bd17ae26d40308ccb939201640b6816b039203fc67689cc99872e7c3e34c778bca17b44e689c9195e152469a88fe97ff23f448087f90ffa330c5ff89bc80c31b8c665806097af1bc43728cc913ba27844e48d1f19ba330a360c9d1000a26c42ec87b30f6a04244e287d70faa27644f689e50d820f7c5eb8383139a26f4667837311fa01843fc8cc3139122e637886e5117227744f083730cfa1cf463b8d1e99632f4c49a40618dde1b8c0308cb09a471b74374891b9236278245cc6f10dca27744f08d1f10e31cf449d87c90ffa26721b5c1c902d901864f0836b13b90016084800513d221c408989bd00c20e741cd89b5117226e248dcd1f13b9))) (q (q (ReplayFast.packedGroup 6 0x2fc605c80b317e1398e4ce876b1cc3258c4b04e5f8a92129272ec16f1475396e3d0893b0b0939663758d1c9c931ba43ca466580de01cc724866514b6171c3084c3d84561b6c3544903920630f41a94e578e7a11d472acced0f8d394e6e983768ccb297c31386649ca30dcc35f481d903a024a727cb7f0f41393623a85b09c9713b426c48038daa1a92332ce490cca200c53b48e39306238c26c4e4980de01cc3074e478dda28fa722c42309b1390e049881f12aa213c0e74e418e761e426c2c39d1b0a28fa71fc651125724b44954e3d812a27dc07f80f9026938ee2658a529c7302d405985e51c3938de08485b29c6b15d46e04e3387861ef2718cbd7124538be121837897bb2f744c447f98ff226243dc4e2d813202543204e119c2229dc30988029c571cf43e34e298f461c5c5bf4e278f960f845254e259bd21afa711cbd3130d384604c80951c2138863b28995932a256e4cb895a9c3f02d4059838f072a290c51d85cd1c3b03fc0b74e1b823a1ef270cc7b9023a1f1a70bcb7f0f45370e4bb87f9131235e63de83c31495200e05b80b51af2261c40189950f960f7c6e14d79816e02d46bc87bc9c2b1cf4709ccfd0f8d384632a863e9c1f192c706c7bd1c17322c4924e0981aa3812703c155021217026b3c12b1acd381621a859c9c07084c5e74e018bb228ea6ffc22b053d37f639d87c684db09b43b34bef97de024a6fdcdef1bf333ac3d04df7817202cc24586e30baa13426fac5d50f6937ce07283549be3090c35d4def8a92191a638c2430f3a1aec63889689bdb0dd46f5c99b112f25ec44b4de99336250e4bd89429bcf084c1a88c3117a137964cf8c530b09378e0728de1989a16226efc0b5016637626edc0b501660e6c6ed4ddd81aa16326edca3b1bb304ac0b64dd780de26bc09581310209375623a85490b5a241c40189230c8d374e487892d113535a6484898b12d123f66b488fc974b15b423a84470b5a2e942c24ceb99d625e26e8c3df0f95373e1de87bc9b9b0d5444787ff8ffe240c6db4c99993236da6e5c21306b137261098c1e9a1334244834dc7873a1e9a6e2cbd712e9370e20a8a4e9b83044c2d74ce799ce243a6dfc8fb0226200c48385ae9b7b1cec3c74dbb8ada16126dcc0b7016634fa6dbc56d0b1136d60e5864e9ae335c434a4d85816e02cc1ca8d849b672efc34a4b7b8f3a2dec3d34db184c21b4a6d7c2610da136b61c28a469b5718743e34da986660dda5becb7d1271369e2a487649b4b15243b64da3816e02cc14f4da1888a1a4a6cfc43b08da12aa6cec5770fc5366e12186bc9b3315c42b98b949127224c4cb88349b2f03541b04d9593e626ac05480d901c62e526c9c3bd06b9309661288388fcf26143f34b999732024a6c8c1130b61363e0708352994703946514d8d8dce1b2a6c5c80d00d936261c78a469b0f0e6c3d24b7f96fe25e26c2c29d04b6291a6c1c56d1b0303942c44d7f888e1a4a3f2cc470d251f8e3f287e29afb0f7c1de84129af711d42d64d79877a105c5274d778f4203946b9cd7312fd35d64c88d7398a616226b7c0e506a535ae2238693188a16124abc0930e96208448f89569a93260c47143d9885e13ec23443d787b201e41eb4d4783fe0d826a2c7bd130e200c4ca8b8a9a7f096c14e4d398a0a14043524ce18eaa097c3664cab8926351a60cc50708c92fae5a585d116692f6649b8b150ba22c4249bc5d50bce2cca452c50708d122261cb887180960562436c32b065a2b323fec5bf097217123d4c1b70382104a25bc1e302d9018e084800110e226d40318393137a0e0c1ef84b713a200b4013886d13921ea44ba897d10061ff44ca88dd19c121b608489c5000221c44da8063072626f44d589a307060fb41f780a707be12dc4e88889000a26c43d48975100626543e58cc50c2627640f185570ff717a433c47a98f420002312c4890d95018e0008d3900022fac00289b1000212dc4e88871136a1ea44e48d3f139a042401289a31356016407f816b0bbe276403189a90056009c00189a110da237414082850c4a2f6465582df061e21fc3f2881910be024c08b824e8f5300144d889c5000212dc4e88d3f139a178c08480ff02d2078c4ec81c910e226d46a4802b004e1ea44ba897912fa200c3fd87fd132a249c4368281050a0b7c6728c1919bd12de00084b713921e8400289b1021200b4013897712fa1fe43fe88fd11ba12ac2358d67114912de00080051362175c25b89cd138a21c44da81091356268c49b8393137a0e0c1f783ed07be333c05388fb090e200c2e1899518f924de0028937136112de43889b5000212dc4dc83991a8912de43884b6983306c41b98c189acf17342e04d598c6a19c26abc74d0d953526000800513622fe469f89dd139a341e23085e3190703fc2ce49378212175c49b89e118cf122c2e0493790e226d400081090056009c49b87a3137a25f43fe838510da2de611c8280926f000443889b50056009c1218c0090e30424683800110e226e41c789bd16f227246338c8313a121c65bc89c918ce274444489c5000200144d8802d0056009c6ac87a11aae27844bb897912fa16ac3fc87fb0ffa23f449b892711ba32bc25789cd0a7603fc6a488709a1f181c2cc4d078002341c4dc8d0f137a00045bc89c918ce27440848c829a0f2de44e4800118ce274444480051362) (ReplayFast.packedGroup 6 0xc460578310839f02b40e741d1815a0742075c02901d503b601480ec861b02bc186421b8056086a10bc02b042d08660158218823f00ec08f411980760462126c03d0499092e01e824a849f00f4127447b807e11ea23fc03f08fd11f601f847c889b00b4226444b805a112a227c02d089d152e058854a809f009c027404d804e01322a7c0b10a9d1536058854c80a3009c02840e9805203a27b7c6ef1be93c6e1658f1a9ed302dc7b44f6d8bb2377a693c6d51a4d34ce0238d32983300d460c4db98dca36e2452c035114912660238498892b011c24a4497808e125a02cc04100b115ae05c856a8acb02e42b24569817215a22b3c0b90acd040e0188102820b00c408241078062041a192c0b706490c8e05b8322865302dc19441e5816a079202ac04100a907ae05a81ea80af010402b41e7816a079a5e1c047178504d60218134826f010c09b4139808604e2132c04504c904ee021813a88cb00d42324327816e0c9a11bc033046d07a605a81e884d301141344267808a099a234c03508d1119e01a8466846b00cc11a4231806608c2119c033046508be019822e87b300d41ec4f6b8de21ed27b4c2c9064d3d9e39886a69ecb014c0b64f6389261b4a7b0c6770ce2078c2fa4f5f932a1f227aec5370a521e4a7adc78d0a561e527acc05309a13d5e1c68bac9eab1924327498993121e927a9c05302dd3d461d78daa9e9f117c354488b92f6222a7a6c2290d4d3d2e30e8dd29e9311542194f4788be1ab24c4c98912ed3d162ba8b209e871cb4397807e903320640494ef388ea3bca7a0c4ad095e106c2274f3f87961ef279ec2ef05da0dd279dc3e91e73188c3e54f3781c20f2c1a9481580da247c40a4f358c4e3cce2ba85ac9e631e5c3494f2f9aa2257a796c66f0f293cae3c685050f253ca62a48e211b5525864b089631251374e1958113071a0de46e985b29e4f322c48448db92f6236c2564f258cfa2c9a791c48b1b191f9e3f3800e901f0c34036880f1101231e4b988c6918b26144624f218df617b43db490b92f6242c2d74f1f8df61ec278ec73b0f8a16cc23586ce9e37080411a4f1980a6059278bc73b1e2b11ac3654f13932a1d9a788c11315093c3e5fb8dc09e1b04743dd4989931626243dd4f0b8bda1ed2784c73b0d953c1e12386850d753c162ae86729e071bec6254b8d8a9a2e340494e138c32384a780c4550d493bfe0e4864e9dfb30b43d04ef39de61ae277dc4350a76132a4adc6f10f6124fe4ad893e9df31bec6fa4ef789ca10ca77ac57516453bce3cb85b09de31f642b187929ddf1d9c3dd8eed99162572775c45f0d493ba638a876c9a531cdc69448cd93062332773c6950d3619fc2254ee584b60e02771c33307c20eda770cb8b159d3b7e130838887e707040e28bc887e30fcc05083f09dbb11d43d08dc50b653a464c689271d221ef276dc3e90c621f2a76cc4950a4e14d43c74ed7977a0d4276ac3fd07013b4e0e283f49da31e8c61686bc9d9f0d841ae819902093b361f7812707052f165e280350d5135ae33e8d6a9d971bdc3d8496992d21e72764c49d0c8d3b1e2238b129d8b08843534ec3987212aa677c04519dd3b0601880350b393afe5748ae715da3af62b78baa9d77175466a4eb9941e029a75bc5cb0b353ad61098eb31c0520664c188189d6730c41a84eb1968e17845894d698f3a35a42d6480d80da1d2c40689539306254a67dc0930232207c4aa8832920f33ec4834eaf865a0d42756c5851d57311434b4ea99d0616b2753c447094a30e42c24ea58dea3a02751c2390d7938ee05c80b308d611d471d47ff81ca1ffc4c84d27817202dc3a68d269ccb17847324ea18e2e111c3dc87ed0b0923fe4bd88fe9d3f16ac256493992f624e241cc97b10713a3e747899c9d3b1f541d94e9b8faa1eca74cc79b0b11388e38b8d191c461ee274bc98d1d2b25ec46d4e938b922e22748c1890c95227645f889c9d1f251435c4e8d8cfa1c5c6bf4e8b888e163a71ece3d14d53a2610983549d0f11d4742c5ad0d723a0e4a2890c9d0302e405989f701321344269845309313046608893e9cff2f8c3e34e6b9a3237a43e548dd9bd21f1a332c6651c2202e405a806f00e6183c33c8e6f11ba299c332806f00e6183c70880b9016a19e47358a6f14ee39f638b8e4e9cf735444c64e79817202dc38a8e758e9a1e3a734c2550d9938f639e86b892f339ac53748dd8cca01bc039860f0c2229dc7348e111cea29cc46e89791485237670888dd14e602e405a867914ee16f4527809700e202643ec875b1c7a008421887a112ee262c4c482b10f7239de38a87129c7b26bc4fb8099092e11845f8859d0de603e407f8a3f004628ec112839d1c3f0d746edc7a3077a323a46eca73017202d433c8a770b7a16fc235848b0922294c4bc8a431c7a1b5436d87dd11ba28fa4bccd79131a25ec4bc87a51c3e376c5234e3d9cd629cc05b80b30fba23746ff8a3e91bb26bc4fb88dd0262008c130822507020ff41ae48dd816a02cc5238e3d1c3e16740b787a3086a28ec4be804b12c623742554e75817202d473686789ce71cec3e44e7187be0e02734ce110172199405a806f00e6183c33c8e691cdf29cc736c7d7149d39ae3ec8a4e9cd3296c52f8a770aea189c3d0897712f2262c4bd8989122a266c3de85ff0f960eac5254e6792f6242c2d64e658dde)) (q (ReplayFast.packedGroup 6 0x3f160e787f5109d3f0e2b7832d186e23e44878be90b0a36dc2ff85fd0cfa19fc34084470892039c07280df02e63f042d68bd71246191c325851111d3073c26c88e9109d3f0601f85191f7f11f400788d49f7b0cb461b890f0b0a19f42238b3716223eee37187b09f7311242c24fb789b23ed63f588e69f572afc30a8abc9f332c8c30a8b209f2f3e5c5b34dcd81ca37327cbcf931f2e2bbc5748a0914922ad45768aeb0ade1e84709897712ea25fc61b88f917ae0f444958db70bfe17f42d787cb0c8e039c06f8faa9f2f3e4c7cb8f989f5319fc7d44fb3877e2e527cbcf9716cd3ec642581ce9f5f15bc323864b18b2204c42781cf0302061c7d6c5ff0b1223fc48b4f979f2e2bbc5748a0914922bb4575856f0f42384c4bb897512fe30dc47c8bd707a224ac2c485ff0bfa16bc3e586470c96061c05f8fab835605dc28882ef1f4f2f045c04f979f2e2ac47d0c39915762b0455f856f0f42384c4bb897512fe30dc47c8bd707a224ac2ff87cb02e60f8c7d34f979f2e1e944bb897512fe30dc62788f917ae0f4449587cb0f8e0f941f18fa7065a303c7d08aa9154228f44fe8aa3154a15d42d685fd0b5e243c29085850b12107405e8fa98d022e0a7d3cabb158228045208abf157a15bc2d685890c9617fc2d78521030e02fc09f8b81104e03a27d0c7a512ea0f443e583e307ca1f1c4bf892b17ae25dc47c832d1f4228945328b4b166a2d042ba85ad121e17f42908647085213ac5c08fa591ca13627d0c7a512ee313c196897512fe24ac5eb897d1942084c1a883bd0822103c0e4830704fa08e41c381091f422c8c5908fa38aea16ba7d0c64b167e2ccc2b785ae9f2f3e5c7cfca9d07322ada7cbc7a512ee25d462788f907a21f2c57e8a9d156e2c1457f8b010ada0cb41098f969f333e644cd8cd11f3b1e947cdcf9b07260e645594f9b952e0e3c54c4f999ee21f2c5698ad515322acc56d8ad70ada0e6419682130f4a25dc62788f91f2f0d447cac3ab0bfd3e4e7c98b3f0c4e2cca7c9c6190c3a2cc27c8c33306e93e3e294853309a13e362a385411731131626084c50f1d3e2e08083d506bd3e2608985b29f0f3e1c54c839d14f93e1e1ca839314f13e161ce804b05093e0e23186aa85fb0bf418082049f03097c3694f7f8dbe1b2a7bec5330a5e10ca7bdc047008617027bcca7f1ee229f27bbc53309313dce7b98ae49eeb0f845674f73959e3dc61f087ca9ed3152402584ac9e3718e429b863f0142070c3ad86c30b8118f6019803106c118e631e80a30c7128de22e84ca9467114c2654a2f81660162515c59d0b36141c307819702de131c02c4a27955e2bdc5648a0716b1288e56d89f71565287e544811315ad286e50b860f0b31285e2ce819b0b31284e098838293cf00744f34a0f9c66282e3dc87171585281e1e1871713ee34043dd4a03808e011436949ff8cfa090c48786bd13f716a41bc498b8402262a4fbc21317a927d64a18bff08ea16b42d9879702121af411c8243070e2b7a4f3c0f913af0d841af82d5046126be2338598934f17844d1c6e30f69265e2f08d2e93170b2c117498584222f3a011c9e7004525ce4e9897292e3273c4b8496f938e25ba4b6c9bf12d925ae4f7896a92d3276c4b4496793d6259a4b1c9cb12c525564dd8954926726cc499493193c624c2497c9df125d24b64db892c923f270c48f491993ae2462053c9af014d24564d78914922726b44894041805e010201bc9a5006d22f601288bc930700cc78d497b85e23da202cc02f00b10156017805480af00bc02b404f8156013a026c0ab009901460558050809f00e4027404d80720132028c03900a1029e4d380a68037006c05340198032029a00bc017014d008e517802292e7286c0114971942e008a4b7ca0f004525b6503802292d728dc01149699446008a4b3ca330045258e509802292ab280c011493393f6008a498ca2b004524be5138022925b27fc011491f9416008a48cca1f004524564fb8022922727d4011409d813a008a04dc09b0045011e0238022808b011401140418082008a01bc037004522f64d18022813f027c01140438086008a036c8bd00d9003e45e800e8127247c04947f3923e1fca405c91f1015204e4aa88128feb25543fa47ef92aa1fba474c95511d1234e4aa88d291932554464485192e621423f5c9730fd5216e4b9885a906325cc418482992e620a2404c97310111a1e4c2868691cb26144724875930a21d242cc98510b1209e4c28826916b260c45a4873930621ca42fc98310bd20b64c1882c90fb25ec43e490f931625a240fc98b103d23e64c58914914f262c4534855932e215240bc997102d22fe4cb8912915b22fc456483f917e20fa410c92d10410636496818c91df24b448c48ed925a243a27bc96309ed10ae4b1842a858f258c16341fd92c607f23cec9710f3923064b7879c90fb25ac3ce485592ce1e72429c96d0f391a1e497868690a324c4343484992661a1a2bfc8f90afd13de47684f6904323bc27b442b918210aa163c87d058d07f642a81fc903f214c0fe481790a207f20c6c8490319024e41080929027207c049406d902e01b2408c81100d91fd6409806c801f1fd400747f38fe6003a3f7c7ef001d1fae3f5800e977700ec5dd4b85807a2e1276cc0471db13b4633e8ed09d4b1784752411b8076046a187c0af061d) (q (ReplayFast.packedGroup 6 0x409e120823d1705404e18f853b0f213ffe2e685989fd72d4c8098ebf159628d453a8ab116ce0e648138b611ffe2b8c3d1897d12ea25fc65083d112561f2c3e38d2507be0f941f1873b0e7a20645b2872b1cb21cac4f68a75163e3fac80c8a949fd7191c29d85430f220c1c3258feb1f09409e81383af14ee3dc43e38ae30e762c3467986cb0d9a2c7c2358493092208e41318261203625ac3d0801712fa3b346508d53152a012c25682830a920c1c3c98b64a04f1b5436c8b65204b37ec58f50238a86191a7f5c1cd1fd540867498c0519e614dc0e1863ea03f1aa4352901d85ae08ba80dcd390ac940660958382a02f0efc1078350a02b0a1414181ef049d404e6428ebea02315f42bd817317053f362b6899b133e23fc5ff8fcd10f9403e69b8584a01b2e744ba500b8e7a40263f48deea00f162c1aa9005886a081c354500384ca00840ff8bc4a00338c46f74fed97ee1f1a75fcebf1f263fb45a48b3d0aea3ff67fe87b09fff3dc41f0838b04863fe27fec6e90dae1bbc5b28b611ff7395c58f4ff99bd63e427fbc3e117513fd61f083769fe714d424a4ff19b822b7a7f7c6d70d953fb675f86891f262d245a98acb16ce2cf45588575065a0e643d2897712ea313c47c890f07a221427f5c20f1b153fa607e85a09fab116c219485187321f2c1f183e50f8e1e5c3d2897512fe2f5c49585ad0b5e3f4401f84270d6214847ea881d041221427f0c5270ac93afe75f8b5a9f2b0c243b54ebf9d7e3e4c7ca8b4916a62b2c5b38b3d156215d47f182131fc13f9e1f28fe587c62e627f1c3990f493f864bb897512fe313c47c8bd707a224ac2d685af1faa1f2a7cacf931f2a2cf27efc13f0c953e567ca8b489f6b1b743d84f958aea1e7c5a98f9507be2b2c558832d04263ed27cacf9515953f760ba8b949f2b2ac419685750f3e084c7ca8fb599be266c43e86810cfe19f42ba899b133224e45ff88f90b5a16bc2ff85fd007e00040ba8fb51f753f6e2f287b29f2b084c19685751f2a2154460890f1ad2248c44388ed11de26647ea85ae9fb320a44084fd583623f4401f83e30f8e1484409884f0bfe192c0b88fd49f2b084c2ba867d16c22c343d987b1134e179436e8b1f152a2d942a4839700963f6462788f91f2a3aba7ecc869124a0a143278307039210527ebc54909593f561d581cf072e3aba7e9c6e30f5d2fbe01f83e30f8e14845f7847c9fa302c4056864e9f2f1ecc3d885e1162a11d436e8b4c9d7f3e5c1ef8ebe9f9f297c00d8017003224627e6c92b0b5a3e843234fb3889a003c4654fa7889a238e47188c29f43109c28985890b0a037c24e84f11fa13afe7c98ebf1f4e1f2c4cd899911fe2ffc6688fb31f9e3f4c2ba85ad0b5e3f345508fa116593f3647c8be90b1217f42c280bd084613b42238fcc9fa72cec7d08aa29f9f2d647d08aa89f9b00fc7ea4fbd865a243a7d9caa5168e3e867d087a49d7f3e4c57489c114122bc455a8aed15d61f2c7e6856f133630dc47c8bff1d7e36ec6db85ff0bfa126c22080e701be3f3a7d3cb2f1f263e9c59a8b31157a1f2c2b78fbd13313e9e5a4856d1f4e27745128b4b15860cb43e5899b1332267c47f8bff10fa23e449585851b6e16b421385fd0c8e13b424e80df1fa53e9e2b68fa7137228043e5899b133223fc5ff88f90b0a36dc2d685af0bfa111c2248441017a3f527d3c7cb065a15b44cd899911fe2ffc43e88f917d216b42fe85191f7d3e5e7cb8f931f662bbc57489c1141229245788ab515da2bac2b78fcd186e23e475f85851b6e17fc2fe849b0882039c06f8fcf11da2f5c4cf89230f961f1c32581a70a3a0bbc7d381769f9f16b42d78fcf0356243c0bb832f0fd621127e6cae915de2bb42b78a491412242449289990b5a16bc323864b0f961f1c28981a505de1fdc40988d511ee211c7eb85ff122e23fc75f85851f9a126c224873d0a993f5e0d280c5030205da7e6cae915da15bc75f85850936110423e4fb39f263ecc55d8ac3137228045208abf157a15bc7e68c3711f216142ff85fd088e1124220817302ea3f542d688ed133e1f2c3e383e3076214745c0890f0d021f9a7eac5191f9e243c19c8fb69f9f19f43408fc09f9b2aec55e856f121226642d78f7102120e0c5594fb39f662cba7ddc5191f82136422284ef0d353ece1968f931f6627745548a2514ca2d2c59a8b410aea3eec61b88f9121e16146db85ff0bfa108407280df02e613b47e785ad1f9a3f4e28c8fd1889a230c46687e30d0a11f27e7c8ed17ae267c49187cb07c63eba7e6c5ad0b5e146424e864712460f443e58f711f970f8c67d4fc9906220727ddc57514ca28944348909124a26642d7864b0f963dc408481c9034a0f8c56d8b051f5e10541cb8145070e0c1c11c82829f670cb47c98b490ade3ecc7e48c37121e161433e844715563eec54f4fc9954615bc48489990b5e3dc4084838315313f1e7b88fc3921e26627d9cf930f3e2cf45a9856f065a3f0c48489250b5a16bc323864b0a2600040d28fb307160e5c67185ff122e23fc7df887c99c706940b88175039e338c08c4fb38162144c01f82130ade3f1c33f86811f7e23ec48288bf112217fc2fe8eaf02e205d42758fb29f7f1a0433f867d007e16146db844701be3efa7e3c0b1042615bc196887d11821e7448b8c53112217fc2fe8db71d5e05c427580e5077e) (ReplayFast.packedGroup 6 0x435686b90d516461864719898d130e222c1e889f70f8e2c9c3d886d70dd2455e594873d1655435619683c31c6626344c38991111622fc1e8892b181a3abc842901706a6082406f90d50c3215bc3e385fd10fa1474214915322ab1364475806d13e2003a8a9c4eb0c8d435606f8e33132224ac4c383d1131a23fc1f183e5143a297486a50d7a1ae454686f8b2ca29f14742148b82a29b06ac0628178a29714f423884aca29306c40d381568c3706d430d8b80a1ff06b487f42e785ce0a9a8a3c0191259451600c8966a2871874892911f0f6544965709125152541fe19683c320fd35b66b689bca2831e94518507f9e7e26344c3888b182a41fa89fcf3f1a023cda656c6210c460cb41e18e33131a261c4458c1507a20d4c1db83b50f92035c6564fd99fb203aa89ec991056b24ac32541f183e20ad4153513b8a4244e62d985ad0192046289bd11b07c60f941ef87b30bca447c51c8a810c3a44d6719898713220f444958516a26702f42bc85aea2632e5c84d8b80a25f1c8c38f8b27165644b637487b0a21f204c887882b001203aa895c31f0f2944a61078356a24f14f432751258c2618748188b3aa24728444cb8a24a2230f0c196888b06a63cdc7578209202e38cc4c38991182a0f4449583e307ca0cb41e19110a2430824153511f8b961794543511d8052009c0028154a23728547ed89f8a2332634719511788c21ab288ac12b02d5444e1f183e5065a0f0c310910ea223426c887d079170144362578a50a217223c66b8154a21311842cc51079d5e405c882c2091729440e2bc80c50b5d440622d8598a1ff0cb480b83530fea02fc4238178a1fb0024006857e97c32f8482f50fb834e192a87cc6c1151543de196898d130e222c43e8c15076e0ed40fd82a700ce083c0bc90f581be0d5a879ccc121e3436c4cc50ed8786204c4238e33065a26344c3888b182a43b41db50ef81ce0d5a876c32d210a0d4c06f8178a1d7039c874c3570b1208248614ba18ae62e82873c94510a5439633e8de6981718bc60550e18a4216b285bca6113b2288485b86c10f622c545998feb0dae2d3423a90e0a1c718bc6768d24a1c315b41968e33131a23fc5ff894310fa36dc2c285ad0d7e108406f862f204d437e3d290dd92ee436e6458e32a1b30a9c1dc45178c961f1c32381c90a2e104420a881905a2212c1ee817f039d435e71989911256261c1e8898d19a2222c47f83e307ca0cb41e18eaf210a405c60683530412037c3d28a3114e2435685e909b8c42426a869cf8d0c8d4346563873d1589433e22384aaa19b1b7c67950cb8cfa2f42864c819170243248618de0a193038c06c8d8b087a1f9a863c6810cfe1f9a862c61d2111430e2b885730fcd43064478c53111a2ebc8554ff98dd21b5c5b28b610e7a090c7fc87c8a17f08ec85ec819103a1fac21e8d8aa177080c1584fcb87ca3f2a85cc89513320ddc3e58c73821231ca85bc5ed211942d642a89350d2942ce0958c678bae319a858c26109264202857c4470b15427684e81cf0c9542b605580af050942ae22385850f2e2f42854c2e305da09f2853c421121d429640c8d8b0892163a851c57301be378221ec571087a16127e4c3771e7a3f2408d50a18b0a427e21a86aaa13b212c40c909b98b2191a84cca4714763db452d5097888e1a6a84ac5d51fa5424e39e8b06a1232c1482586e90e7a2c22847c0e51d15423637787aea1171d9c3b283091f1942262b685aea10f15b443e5085865a0f040738352a1071cec7c2804b05c60a045c08239172e1b4c222854308d612a20ddc1bb0825420600d8017008941fe1a98183076d41f60258282a0f73504140501d8d521a940ff901ca0f32f0443a82a7077241de05f8178a0eb1cac83750738e661aaa838c04b095d41be36a86a6a0db1c642a38764a0d7084c5f08eaea0d3084c34d506796ca1cf45b04cad85d232b2003cacb000e2d4a832c73b192d418e34190618d0a2e0a7f2c56f0f4a25dc4ba8c3711f20f442c285ff0bfa1f2c3e3817309da14747f250598f621f1c7f5c6d70dd23afe5a6873d169d001e7f58ebf156241648168006a0bf0e6480bc32d202d001e5588399165e1e944bb897512fe0f444958007169141761aa905b8f2e160c34b40078f960f8c1f28fd111f230dc2b790511f5e17f42c285890c96001c04584ed01ce23a282ccb2f16922d9c30c905b0f96414482c505b8ade266c47f8d8120b31b0454a50578e7a2e2a82ac4210899414e104820f1b3120ee6a9883aa0a315bc196839701ca360447d8905117e22442ff83ab06a531060728c411b0133c621486810fce003c42688eb039e19342758cf0a09f15c42b987e2a09b37bc548504b960a1b5c5835049825605a2823c0e514f13fae7f58b52a087184c0848bc89fd73fac56550398afa1faa7f5cfeb1d7e2ac481c8b5b205a084c1cc832d0f4625dc627835112fe24ac4ba83d112fa32843e583df07562d24586904320814116109867d1c06349434b8b8109ea2e5a821c399065a0d441de85cd0b922a5458f8f85060e104c0e4864aa08323e481987970bfd40fe393806d12a140f6025881d095a12bc5f6903b883611fa81ccc8516cd40de2e587aea06b29a45148b98a067337462786971c120d527f5cfeb16a540c62e6902f825616fa7f5cfeb205b18645a4502b8af6243a814c1cf0ca1))))) (q (q (q (ReplayFast.packedGroup 6 0x24ac7e8897517ae25dc47c8c4f0f960f943e3832d0aea243c2d688510cfe1ac45f7516fa26e3f9a8b6c7cb07c60f9419683c122ca0d4a8b5c21316b5448602590f9895a40ec2574fd7807e00e47eb8a10a19340c457f507fa2420ee2474c8e916a53ebe36c8cf297c30f848178ad891d340b455888e917c22cba474cb2f11d22d9a725c8e50ade3ebc493892511fe21f447c85850bfa108472548e99fc623a44bf892b1fa141660e78f8d0c9d40a63e3873d0f960f94443888f17ae215449585ad0c9e109c2a48bee9f2f11ac2564be18f960f8c1f28be116cd399e104835497c30e5c0728c0f1b0e2f844bf892b2135363e19683c11b1d303e05880ad015619440ac8839124d2f860728397065a361c28b897712fe30dc6278cd7181e0d5410490c9007600e40aa48e98f960f8c1f288e91fc625fc4958a35213923a61cc87a5177a421228bc39917c107ce7c69028800f001c0f98a97158223a455d85171cce266c4cc899f128624ac87c4e6795822afc30c8a41140226e43e587c70f620f941f190590f662b0c2e58abd0aea3ea43dc87bd1f2e0f1c83f4517952e2b2467e8ac915822afc30c87cb07ca0f8c733898d132233444958dc7156e1f2c1ef8a411402145c5604e6795822afc30c87cb07c60f945648a41140226e43dc87bd058a0f1c733839d0f4633ac7f24e679592290450089b91cce2b028b3c2a70775457e1e287bb05720ed27cac7451f29450e1f283e3170143e66458a4113721ef43dc83c5078e43e48a18c85157a192c32381cb09e62e5c5208a010f621ecc2f08ab91bde14f45638b810dd21b745618ac50cfa11d412086bca29f0f7c20851439fb629ea89bcc590a4212b283fca41140226e4391871720fd44d63918984a1f318746428abc9feb0ccc7fa507f972e2b1c5c086dd1a4a2b127f2c7cb07c60f943de87b90c8e426c1e284f31731399e6fc8e6698cb090c63248e9948226e45608a97157e18642b788e915923f944cd8999133e322c47c892b0f721ef42ff85fd058a13bc1e383ad00da21f4475842909b214443234fe5957e15bc5608619148228044dc87cb0f8e0f941f1905915863ea43dc87bd058a3e5c1e383ab172e17fc5c088bf1246426a7d4c98d130e22fc2ff85fd02ea0ec428e8fa910f923a62b78619148228044dc8fe520fe266c4cc899f11fe322c47c892b0f7a17fc2fe83c702e60eb4474887c9fcb15bc30c839d0f4a37844bb80e319163f9486ac3c50f7941fe30c87cb07c60f945208a011f5e2494645907e858f0a8c16350b789f2159283fc3e307ca290450089b90f7a1ee41e283c71aa2249c4cd8e66a0b31ec437486d721a140de5218017003600644aa4f978e421c74561912d158d399e84d88192262212c2799028973b135c2fe48e98852191c28888e883e7001c0f98b9d154e28f44fe8aa50c32456471983df07ca0f8c4c6898713222a7447f8bff07a224ac7338aa11f2e2abc7ed8a790f66172c3258aa3028e3e8a7cbca9d154e2a9430c89fd147a0e6c28b4e678c3215bc6c08516973b07cc0038399072e399c7cb8b51173a2a2a7cbd159168e2a245cecb9d21ad399e0f9839707320cb400383e507c6399c51089d914c22cfc5a88a8b1fb62e74592856f1c6626344c3887d117e0f442fe85ff0f8e14740ba8b81218e41645a54e6783e60e5c1cc80071cce3e5c2c091369f2f07cc1c58399072e001c733914307c60f941ef8a3114e244d45854e6787c60f941ef84eb1c6626344c38991117e0f444958e670c321f1c7cb8a55142a145c57e4f978c3223fc1f2832d0ade21f42fe85ff0a3a10a40b888e98b0a192c32384f111d1399e50e8a5d16022a2428b8b9d8d823e4a275c3e307ca0cb45968b47146229c42b786191c6626344c3899110fa22fc1e8892b0bfa17fc3e3851d085205c43fb881311d6213c26c81cf09d619320f9c32d000e0f0c5ce8aa7147a26d44fe8aa50c32456471983e507c626344c3899111162ffc66888bf07a224ac75783530f8e1e9455781f315423f6c3d98a790b96192c551813f1f4507ce2b780df10fa17f40f9914e973b001c83f9111173a43547338b2513ee2d2c719898707a21f243e58feb206e3e4a733c32d078638cc4c6898711160f441a987cb01ca43e47c94b9d967e0f9486a90b7164a1ec43d985cb0bc23e4c5998b150aea399c5a58a0713ee2d3c4438f971739399e36b9059169a266c23a8e66a16f0cb41e18e33131a222c1a989f701ca2d2c85b8a8aa1ab437c5a8507f800e43548ac90dd0f4a2d1c8ac8a5d143a41fc8af8a89195a435a8afd1591c66261c1e88cdf0d822cc286ad0d5222322444c98e32a1ab43548af83e307ca0cb41e18c0d1d5e405c1a9820922221864719898d130e26445ff88bf07a224ac8b3913f01ae18647e8864b22c204fc01f85b322d3321450c51679c662644495898707a2160488d91659fa2426c3258fb19032061c7d85111943a297488c8fdb22222a228afc3e307ca0f7c19683c322b638cc4c689871322222c66888bf07a224ac6068eaf202e0d4c10487a5146229c48af9163a27e035c8b0c6192136191c5c08b970fce13ac2bd85fca2bf2c2c5388a310c32145a8aec19702dd456e86f8b46a1ab0cb41e190d522b2287452e8b231c66261c60a83d1076a1f243e58cc105d2188c87651598c32435e719811d0f95) (ReplayFast.packedGroup 6 0x24e444586971c1338241ab4cad8e8e11cc7478d2494bf297c8ac8b0094bf0cb41cb913f07860f941f189c5149a283458091951c6528ae2bb85ac93eb13ac13983c3065a001c3ea89f50c2618647c98a5f168a172c6568a890f6a40c45158ad701aa0f841c58353189e42e2656c61914ba28744ea86210c460cb41cb913f195a1f147199143131a263c4458e612312405c38e908aa327322c85c512386161c7c3b35113805200ac1ab4cf18412444a4fac27321e2001c275827322461f2c7b883df13ea00fc01d8a1d22f228647198575131a2ffc2da49f593ea1f1c3a187cb07c60f942758273000e448c1e18e33131a261c4c8888b182a24ac7e8914310ea192c8c58e4293eb001c275827322461f5451689e514da2a445a285e522b238cc1ef83e507c20f8c4c6898715be0f4480c87c70f6a2ce42ba8cf11f522c6c5ab89f52325448e3ea919721e20e5c50387cb2336448c8cecdef1c1638ca8cdc3e307ca0cb41cb913f223220e4445911d202e3e348ccce331c16191a8cbc32d072e44fc1e18a2d13ca29b45a291591c660f941f19195931a261c4c8888b117e0f44495835317aa405c06b820922c13e360588f8c929f253c39251938dae2d728c8cbd711ad462e033832d030e060483f83569c9711ac89c4cf18bca29b43e58581065a126c7fc8d2f16ba2d5c69282130cfa450c4628e33131a24e443e8e030d2e15dc390844a84e72ac4275800704e62cbc58689ed146a0cb43ea8b65169218642b78e4b133626644cf918b10fa23e449590290bfa17fc6f7817502e62c7c6788b5b1f9a3dbc59e4e4b8c321f545b28a75146a392a8c7c46b231b15b42d6518b933a39844cd888b11fe0cb41cb80e506aa081c109858f16b610d435586a90e2a1bbc36b8b1f16c246062a491778e7a1d92428c04b10a145b63718cf2a2d74204828c12d0705392e19687cb0f8e0f941f190510e86392c5c04ff98bda268a77fc12b0bb205b2735c42708f9214683884ad087211fa1b5c5d5171109ce5868b490c3213ac00387d516ca39ac54a85e510a2266c4cf888b17fe24ac1398a2f163e15241b58b3d22da1ed457183e107163fe48b58efe86d715d42d7864f02120daa77fca95065a0d5406a8efe84e721444ce8e611336250c49c899909d6001c5a48e6b152a17943ea8b650c320cb48bb89a716c2265c5ad82130cfa1cf41399032a2ef2d241ef83e115c640644d38997167a2d848bb8b5a90a313ac0038b491cd62a543ea8b650c3227b453a8a350b023dc43e587c715c60f7c39e901916c22cf44d38575163e21448148def225322fc4914e6b8faa2d9430c8e6b133626644cf892b225244ec58f5129865a178474a87d522522d92735c3970faa2d9430c89ed14ea28d42c087cb0f8e0f941f1873b0e861cf43fb914316c2232c4d38b1f009615248c09189111a32846a984ad1cd63d028c4c3971b1e405c5cb51818096408c4938e9520e212b4222846b1fde2d6a8bbc5750cfa21f277fceff02dd458e2938568a0f718645804e6b88d6084c83d427393da28d42c0849b134e265c5b08b5b0cfa39ac8368d05121e1a5c20d8273047a112c3b588c30a8223343f1857908f544a61cb9129163e012c2a48def095a184c30e846b0b7a2cf2894c9a7132e2d848bb8b5aa1b31f5458650c9865a0efc894482d9502432477044eb905a46045578b5122c60e5c86c8b4709d6456286cd181155e20b48b1838b072e2d441e191251c6626344c38991111630541e890d8a30f1cac35250d992561f2c1f183e514e228c419691652136192c1ab91431032082410788751096073c0c090d8a2c729c451889e916a22abc1e1832d168e18648ac8e3307ca0f8c4c689871322222c45f83d112562f541a990170412458c8b251858fce450a8c1c61915494606416917f9cf638ca8bdd159164545be0738db6905b20b45b3516d8b9a04ac80c840302d944ee4cf9133925637ba416c82d133633447f18ab0a1070f845d6504599a23f8a416c82d16a5410602588892077055c06b811e9437286c487502982e217fa50dc3e507c620745f68831228644e42d7846b084e3f2c365847d0012126c34386890e0d23a6256903b20e120b64168b6690a31f2c1f283e30f8e1d0c409884f039e15d48a188e5104e3dc41968851205201ac1df820f06ae03ac00581752266136448488f90c0921462ba83e507c6204c4279059124e24945ff88f90bfe16bc0ba8fca905b40b47b888e915622b8c4288a95143640c44168b3c94372a547b88ae30f960f7c8bd482d873229d451a87cb07c60f943e38f710f4a25dc4ba897f189e2f5c495916d0c96073c425882d22762062428cab10732001c3ed89ed14ea28d481688e91b0e145c4bb897d12fe313c6a9892b1b1e2d24820885114362cf2820c7c70f96012c811916e94372d241cc8d8712ee313c6c7897f1256337428b89ed14ea28d43e583e307ca41045b08d25208a450c5ad8b9709d2408c58f85c908c2286a820c3991b0e25dc6278d8f12fa354c650851713da29d451a87c70e761f2c1f2832d22fe2d6c109906b075641042e48b1f009644dc841517f8e561b547d786a50d962c7c21a846b22fb012c255517ba03218e28bcc9f9203228128bbc2130cfa40ca8bac2630da545ce21a9070a2e304343f38577121e109c2d64bef84ba0e02428cd8712fe)) (q (ReplayFast.packedGroup 6 0x23a61398a971582465c8d08ac704da23a480451b5889e231c40848e984e60f8455983e307ca0f7c54b8ac1232e4684563826d0a922904500873d0e861fdc46a91b5157a406453d804b236e23a44c651b7a2d60f8c5008a4107ca1d0c40c89b9236e3a548b651b5a36a44ce8998990a36b0f8c1f28a0114821d0c40e883110321cf4562873b07c226e48b5916d1d2a2ffc8db91b5227146de39e8ac50e76152402584ad236b11ac7f78a0ea2db249c74890231b1545ae1e290d38e3e1eea136cab921a61f2c4cd8bff22d6267c495899d1cc22664645894311fe24e48b68ac504da2b0c4cb8a5f157629ec32591b31ede2af28d9cbff11fe422409f8db684db341438b826d179d45b637189a715761ee450787151ede1a9455e84351b7545ae39d873d158a1b8c8b686cb157a11ac4d3918d1575434e5208a0113720f7c1f283e107c62acc8b587c7133226744cf8c8b1cc224ac89187bd078e434a8b5ca4313761cec39e8ac50dc61b34365826104c61214244916b008946c64cd899f1fbf23fc5ff892b1b6e3f7c84451af9c161ee28d0d19704e646828d6c85900963e1408584ab043610ec3f351ab85c60bb414151a59032207443f8863234a40528d0cac1234246a630c8abea34f0b0c3dd51a5861e0afc8d1c3c50f7546868d1897507a246828d1c7a1159146865648a41140226e456087a112ee25fc6688c8b12563a447f2519f85060a0415d830ea33725643a5519784e62b2a474ce9511d146561f08c2aa31f175c817517b8d0a08f435d51658b32458621784fb08cd44fe705864ca1ff382c32850f7a27a38ca87ac92b0c99427e103909ea19315bc2c2509d88da28aa82cc46119e317242cc4be1a3122e025d9c4610b9241cc2ce8207176513ae170828284e7001c27581f304e61f54581427383e613ac5a983c3154e29844ec8a21065a2d3c1398cf1164a43c43e58cc10f921d1482a8a8b1c6626344c3888b182a0edc0d78b81054615bc7c9887d0bb238145f08b4a99e3435c3098cf1072e0e2c5458ad920623e4a678d0d7140e2d2c7c985cb1c66261c1e887c917c33fac3da427389d607cc5a78b53154e09cc5928cf10c261f1482a8a8b1c6626344c78e6120b22f84445909d16652f862ec8be0a13b28844ec8a61164a450c47f83c3065a15b443e8e051696297c8918b250ada2984510914313b20cb458a90e90b0a41fe07384431fcd41663158b3ea0ab0f0c1968e09a22209e2678c1f3164a13ac1f08ad907c60f941ef8b5307862a9c5308a21065a444413c8a8b1c6626344c383d10f8e1cec3a1873d228620745a6883119e240645994cf197fe2c9413c89d9144215b443e8cf11696381610990f5218d33c67258fee94bf17b469749f5902a21ec1e1832d14bd09ce27581f3169e2d4c55382730c2638cc4c6898f11163a5473089f50f8a0f0c53089d914420cb41cb8f37140e0d4c80b8b4b01aa265c58a804b19e23f9c2a28d6f8e3a1d92678c62f0a3e145459984a90b963812607c3e307ca43fa4faca8b0bca2f847c9427389d607cc5a78b5321e20f8456c83df07862a9c19687c704e62a2c2f287b51fd62d2c10987170f76263449c888b1c1241a2139caa70f8e1cf45a689a7162a1cec1cb804b140e2d2c7f58fef0d9a1ed423582610b96407c59984350956235c5eb8e37070507ce275800704e607cc4fa8aa11c6626344c3899117fe0f444958a9d0faa2ab48c187c71bde1cec39e8a9f155645b43718aa3231e1b2a4fac1f309d6001c54e87d504e6460c5568e33130e26441e8892b0f8e37bc39e8a9f134e2aaa0f9c27309d6001c4fa81f322b20f0c86b86230c4245ec719898707a21f2450e8a5d05470cb44c38c15076a0ba41db898d1116444c0498813170221ec42390f70ae6430c0bc820921dd07ce1e1832d07ca0f8c0f98afd138a29345068e33131a261c4c888ff11160f4449582792136450c874907b22c909e61cb8d6e83e71f5413c8619181e2c8c52e8a1d0c322d1419683c31c6626344459113130e305447f862107c60f948a1881d178233c406f80e702f20ee40f982a321861fac43e8e8f884216120f9c32d1c660f0c1f280e70c420f8c409884f131a222c8898991125607ca678d11321d1303e1e1832d072e303c6788a1501ca38cc680cd0106a5303e52a80e5181d33c61968397227e18641e18e33131a261c4458c1517aa0d4c80b8cf084f33a3c13c907e9dcf45b450c42799c66261c1e887c7132224ac8b08e33132224ac4c383d1131a222c1f183e504f2459486442799c6626444958fd1130e0f443e3832d078626344459113182a3a5447f89391dce416403480e706ae09e41048213213a415484d9142a0ab23fc46290c310fa41542c6509da26e16248619142a0b30f8c1f2909c9dcf1f1c196911307c60f945958a850e86450c4098875118a213c82c8def00d2462c587864d0bda1d7c6978b2704263b9a83fce33132224ac4c383d10f8e263483f916193f228b439e8def14523fe450850ffa0f2450a83fc3c3065a222c1a983e307ca4592747c3e307ca0f0c1968397227e38cc4c689871322222c60a88bf07a224ac8898bd506a6405c3e3820901ca035c52a8a1516561d0c8a1916120f1297e5ea90ff20fd27d613984eb000e27d43f08a5f07860cb454085e50f6a1ba436e8b05160e084c33e8e33131a) (q (ReplayFast.packedGroup 6 0x1c8fc860521ae0f7c1f084d707320e5c59d8ae120322a4a26bd0f122221f1c90087430e7a1cec19683c306a62f541048c0d07c2437c5188a2716762b845af91431f5e28bc58e8a1b1526035c8c487e70e3a151421b87bb168e264426b88208c0b001c13691f90c0a0e641cb8a9303c6435c8889202a40f450c1e1832d06ae08241098e33131a23fc43e858d08421a1a901c60507320e5c5498a7114622d1c87885750f8e1cf43a1920301aa05a408485af21b62422901d14307860cb41ab8209042638cc4c6898710fa22fc34384290bf91816888860521ae47fe90191ff0aea480487887c70e862f541049017065a0f0c1a98c0d228643743d18b2d210a037c7f387e71c66135c902c987117e17f28ffd0f1240648048ff5203807e28c450a900d8f4615b48065201a1be29c28ffc7c70e860f8c1f28bd50412405c19683c306a6450c86d89770f462cb484290791c6647ee45689928c0b435c87883e307c22f541049017065a0f0c1a98581140e1f1c39e874323f6456c2ba860510c2093c8ff9143007e00ec5188ce70b6947fe05580af14e21e8c60d82828c0b209c43a82a723fa0ee445488ab10fa23bc34384290c0947f60ba817101d547ee3e3874307c60f945ea8209202e0cb41e18353181a3cdc06b91fb0aea38cc4c6898719a222fc3d18a3114e220747f38b9d0fd547ee1f183e5168e287452e87a3228625dc4539078a3f347d45b151f7875e3dc28fac39921bd09b61368ab0a3d7314c46048df8ada2a82136c26d000e237c8f58b0ca3e72bfc8f8c627160147ae5b291eb23cd47be25a91ed885a119a8f4d1e9170147ae4f68a75146a190c2f585dd0ba2179c54a8b2f167a2c7c88286310c5e266c8ed8b811026213c41d888f18a6360a41dc0e5072e42148c481d10a8a110c444883b20e142be07290ae9047208c31951e9a18e215246fc8df16194416025856d01ca0e5c19688ff1072222c43e858b02aa0d546c79017088610840869104a37719d433d85290acd3ff64a18bff2375237e136832d000e3ff45ad821323ce17ac2ee85d10bce2a545978b3d11be2c7a8f3c7d70f653ff63eb87b30bba17445978b3d0ada3ff246fc39701ca111c46f51e5987e162a8dec84d03a12f8636b87b084db09b4558481f8c6e18d484045a9886a3772136cb0d04da28bc5f0832d000e2d945b391bd163e16a41cc897712fa25d44bf8613189e39846a98b8f07a2335c40f8a952382078c59e85d3143619d433c8ae30a060f841bb85670212149c2e151e3975e214a8f0ce610ec9477e01c803d144a084c14051dd816202bc3b551db87c647663a287c8a3af42b41098a64a3ab078c20851d397fa223a8e8c4430949392e4188e4aa39b431c4874e11a39a02d405c8e110cf5473e0e890409437078c50d51cd816a02e433c51cb807e00ec2d851c9900a013a8e3c4f11fcd4716142828105be0c3a8e1c06d11ed43be19683c121dd459e224871920d12f86003826d0fba28bc1968a3514ea2d9c5b291bd163e0e644bb897d12ea25fc62788a71cc2354c5c783d119ae405c2d4881f152a078c8e08b3d0ba6376457183e106ee3e445c5823b198206cc17680931f9221ec0629166903f0e6480b89ed14ea28d4321804b1b1e3a2459e8e9f103e1f243a28be1165e039444481a9102646fe42781d097c3012c30985c70b7a16fc2358109095a055c2a281a917c13a7e62c851f09593a266c7804b202e18c4317881f0f921d144098b81109e46240e885451d3e055a40fc7c51fce15143b284f520e116a68de897f19ae25d41e88bd712fa354c6508977163e2d945b389ed14ea28d4517832d0c861f2c7b887c707ca0f8c571873b0e7a1d0c4098b811066213c2d48a9503c6207c59e8a1b8ba6376240fca9515c62d8453a83e3146a0f944098833145e44e423586d30d96098c1308707103e2cbc2b68a1a903f29dc4f785df02de05b4079812712d6420422d8ef68b53313c1cc832d0096363c8c481d10a8a055c82084ad22e216a4104890f03f20a02136c00704da207a5d9c399161509b63098b6716ca46f41cc897712fa25d46278b8f07a209b43e4873b0e7a2d845d98a950bd2470459e848b0da6170c11c812b1f222b8a5d9c3990c260cb48e08b3d1d263ebc5978b5b01ca3a22136c61307c22b8c1368a950bd247048178b3c84db1f14627905f128a33741cc8a7713da27bc53a8a35065a363c8e18b6122f646fc8a18fe709d209b45ad91c1167a173c5d98b2f218635da5d9c4611766285c03f51c38c2647045c48b3ca383189c5a451bf8c562d225c4c5cf1711207e40f91bf0f95207e40f91bf933633448decfe316cd207e58687c70e760f8c1f083e507be126c1968a3514ea2d9c5b28ae307321cf43a187a316c2450c40e897712fa25d44048863189e32845eb881f152a013c0f185e9202a0c1c20683bd20d60d4c5ad80d50db205a436686cb02460984242896a903f313c66e839913da29d451a832d231209b45ad86d90d9a1b2c11c846b103e3ebc59e481f989e0e6419685ad0b661e5c8b88209103e0ea41a8426d84261c641aa869501ae431a003c00704e6468413687d5156d46ee23a91b98d721e5c2d651a98dba1ed2136c273158246a413651b7a2d6465e4748d8b20131c743dc48e9878e1ef2136d19704e62b1c8d08ac1152e09b4474913b0f95) (ReplayFast.packedGroup 6 0x111c2c181af0e76208401f803b145228442d88ee6904338145c0468782f20e5c25183c3065a2084719898d130e23fc60a83d1076a0edc8ed87c9198206bc39e82a3170215bc43e81fb1d1e1a1a251c9f51216128a4fac9cd138a1ac44d844a389460f0c19690db1332476c3e48cc113ea084c38b87bb131a261c49c888b182a1a541ab83b5076e07ec33f81af017e2e0a4fac73d1d2e41e435890910f6905e60bc8a0714ca20b45348c030fae2932416c73d1ebe47720bcc3c3065a43cc719898d130e222c60a83d117aa405c1da83b723b608240d782a710f62084049406b89ae036c1e1832d0c861f140bc85eb0bba17442f38027105a0e5c54289f9136209dc7199143131a263c4c388ff1116398460a83d1224601ac874871d181d20b619683c3004e1e7c000818d04ee4444416492181ca0552416c3e307ca0f0c1968279210a2f541a9901713f2082406f8e330fda42f213bc62f0a3e14545ec8a87009609e48e984ac831b0cb41e18027150a28545908b0f1c6626344c789871072222c74a8e6107a23a220bcc0db09ae09dc19683c31c6626344459113130e0f4460a898f1cc2264441683e30c8620847e5806b0e3a1c7c83f862b22863f9c43a80e7231605c40c6406b865a0f0c445911311fe1f143b28c59228601ac2b781791dde448c13a90ef172d05e6278858480d70f941f187f712420cb41e1888b0f8a450c47f86330ada21f4035832d0786444c8918c3280d701ac0bc482d8f8a0f8c1e1832d107620847e58e33131a263c4c3888b1cc230541e8908517aa0d4c80b820901be20b43b2871d1fce18ac4fa482d91fe0f8c1f28c59217909de06d882d04ed242e5268a390d622952416c3970f8a184c4858e33130e0f44416862720fd09de06d87c507c60f841f284d70c260f0c1968643107620847e5890b1c6626344c3888b07a22f541a9907f0c56189c8a188191026212c419882d23123cdc38e81d104ee40ea416d1e7105940ee41c903a84ef09dc777507fa3ce2c0274bd1e71501242e8f38afc8d631f5c7ed44d794da279451684d70bd617742e885e715222cac59c8b1b220a446206dc0db0bd617742e885e70d62435c19683c3004e242c1cb89f9150a3a5c543490b865a0f0c0138a071c6626344c3888b07a21f1c39e907904f227e44858a86a0f32c9c57e8b2900cb1f5c5f04027815a28e452a806514a1000601480270002303488589b09f5320fc48846b187860cb451689e514da2a445958b3916360e5c13c856d220a012c446888710aa26344cd8ca117ae1f2c7b887c70b5a0f941f186b10a42469206dd0d71f96036a5cec7170ed9036e26b88211c66036c4c383d10f8e1d0c19683c3131a222c889893907c60f945c08b9d04261c5c7028694973b38cc4c383d10f8e1cf483c40db930e0f443e387430e7a263c7308b9d072e0f8c1f083e5078641e438b84a301b602c4057876c81b7263449c82130d2a1e5c445832d2226261c60a898f1cc23ea406d44a3941a1f5c88d40db9272084c34a867f0d0241a4445832d06ae444c4358b81103a2314863886301b6093c887806b0616112c3b684a304fd41e63d987b50fae412a5cec3e307ca0f0c196882110763f2c719898d130e222c60a88bf07a22f541a990170f8e08243a18b8110ea0a9c1dc8183017e2e5c83c87e720222e727e5d1e7149920ee8f389c49043479c50644d7a3ce2c2221bc2d106490b9613683c3000e135c8fc91f5146229c41728821107610dc1cb8a930ba6177c59d8b2d0c6218bc61ace33130e0a8c61a483ba3ea0f0c19686271c662cec4c685d30b8e222c5498279165910de8fa882114e228c41e1832d1c6626344c3888b182a0f448768bd506a60edc8ed8cc1165a08240d78437170120865388a3113d21f1441d8821072e2a4c2f485d30bbe2c7459d8b2d0c5e38cc4c6898f11fe39848918dbb20fe36da607c0e71fcd20ee1f183e514e228c44f486430c56189c8a188191676212c2e785d30b8e2c745498b2d222220ea410ca7114620f0c1968e33131a261c4458c1517aa0d4c80b820910422cb413c90851526174c59d862f181d20862e391ff0c5e2cea032c0e504f2019444442e5a3ea184c172839707162a4c8758ae085cb20848fc91f514e228c41e1832d1f9618ac3168e33131a261c4458c1507a22f5480b83b523b6082417250ed87860cb460a83d1076e476c66081af21d920868fa861307c22b844108397152643ae8178b3b0c4e3f2e8fa8b469867450c19690eb1fcd05e65e0832d00d213c42c680df20f205e40fd83b8944f1c5c3b24821a3f247d4513911123ea2c2c1f08ae10f8a29c4518861307860cb41a980d51c66263c7308b470c56189c8a18b3b18662cb413c8820986729c44f49031152616748c484610e3a2c742a2876489af09b4003904909ae47e486b91f514e228c461983971526174c2ef8b3b165a3a5e878890ba22215b41f087c70e7a1d0c9038e3301be26347e5890a986747d41e1832d22222f541a982091d2e176c2e385df163a2cec549804b23fe1d0c29f84710f8e30cc25651ff87c60f945388a31228610de21b881c9d2f0f0c1968b2d23fe09e459d85d3152510de5388a3113d20f0c2ed85df163a2a4c06b91890fd61c742a284370f763a5c838494f902a253a824cbb321be2c2a410ca930c0b078c82444d784da)))) (q (q (ReplayFast.packedGroup 6 0xf0c1ef883b00b227d241dce890b07036c003827907ae1f6470883df0b0620ec02c8a929ab306641ee4c0385a206741ee458384da0f0c1968e0901b6001c136827907ae1f64708813d00aa0e5c1e1832d10762cb42c18b1d009638cc4c6888b1d2a2f541a982070412035406b8c02981f18ac6924c0394e228c44f589e90b36167430484351a5241bc5af84ab08e611bc8c2490b87a215d43138c0f0f8e16b436a8f1684f30f7c06d800704f220ec58587d9121520ee1cc90df04d909e613c905504d909e613683c301b6001c13c883b1c0a27d42ef8b2d073239524faca93151a27be1cc906a907741241ef87d91ab220ec2ed85c723ea2c7459d9111009629c451889e9072e363c5ea9017040e38cc4c689871d2a0f44395906f16be11d4601427984da412406d80070fb209b41e183df04f23a244fa89ef20d6242a744c26d1c0b381488c4e55965a41ac5934e05872e222c66889f70f4a2d6213cc0db000e1f6413683df04f235664f790df121527be1cc890b8822078c549427984da0e5c13c90df13d509e6136911104f1195e18f822e89bb156c6ac43a98b8214cc6994279800e036c3ec8e11072e09b41e183df065a2f548898353040e082406a80d704f220ec1d484dd20de166c2ce86090c0e38cc03f8987063e104c32b86690f22242c2de85351a65242e1cb832d17ae21544858e05181e27ba702d0df1675303e31385ad007e11d4236847114d246124f7c39722b5242e5898a5114222c6458886830c2e461226ec7d91c2234a430484dc90770e5c8a843a98fb238441e1832d0b3618243038e331a5201fc4c68987063e334460a83d108260b6c33482a10f220ee439d87a30f8e17ec5a342798dd63442136c0db065a001c13687d319662cbc1d483bd0a2e17ac2e885e7152a2cf458f80e504f215b44478c530b16111c8968b5a8a2f1f4c3d943a98fa62c346598b2f14ee27b44f78a75146a0f7c196883b0822103c1cb81c903c20c7c03f84e901ca1ecc2e885e7167a2c7c882856d1112266c41b8c37189e162c8c48355088e450c1038b5b0e5618bc485426d81b61d741968007075209b41de8a3514ea27b45868b6707323f8c4bb8975189e2f5c1a883530412035428b8b2f05ca037c54a85e90ba6078c5178b1f167a05942b68109211216c4317846d2309145e7f1897507a225f46a98ca112ee313c28b83990bbe2a546c78c0e986b118c4014c33816202ac886426d87c20f941ef875d065a190c51a89ed16ce20ec1cc8fe30a2e25dc4be897512fe30dc6278ca11aa60f4466b8d8f181e2cbc072826c981f27b453a8a3507c60f841f285db0b8e2c7c59e804b180611d4238881d0126218c442830f2029300e25684ab18b2471a4acc62716690ea606d800707522d9c1ef832d073225641de82e514ee2c3454a87d900b3078c20a82d107ba06740cc867b02de158c02c4bfb8ac219ea5dec1e302dd25661cc83df065a2564172883a93eb2c148ea8a8c92b30e641f083e507be0cb432183c1146a27b441d80e51fc625dc4bf8c37189e335c136c355041209b2485c7c71a4a1cec5b086d50d961e2c35685630ac210b4232426d81ca428c6c18de1218609b226ec7d91a52078426e47ff8ade17fa1d4c3a916cd13de06781028753036c00383a9165e0e6427b906b16b61e8c1f08ae314ea28d4309839907c60f94196864312ee25fc6278cd706a603545a4862b0c4e204c59e8833109e40c42ce8a9508c2363c8e78b1e89ef0e641f183e507be0cb41de83c1077e28d44f684f704261e8c4bb897d189e32841aa90ad1076035c1968b490c56450c863903289ef0ef451a83990eba190c53a8a7716b620ec09e80550b062c7c02587a312fa25d44bf8ca11aa60f4466b8e9f1026024c427888503a20c3c0ac834f1f090ea653a80db07522cbc1f083df01b6001c3ff8ae3161a1f6427b8a9503c6105416883dd0c1203f433d8675203205a42ad81270c8113de1cc906b16b629dc4f68a3507c60f841f2832d0c8604f402a8583163e012c3d1897712fa25d44bf8c4f1aa62f5c1e88cd71b1e0d443e391370412204c419884f1692074427b90408fff0f7c3ff883b961a2a543ec91d48fff3f8c09e839920d60cb44bb897d12ea313c6a983d106a61f1c06a873b13de29dc5868b5b00aa1f642c1859b0b3a2c7c3048607086a012c2578d29202601fa343c31f0f21160e2b18bfa89ef15d42d785ad22e214848a143a9946a27b482283a889bb104c3c2867a89af2cf450d8a9487533f8c4cd87c7122e0ea41d583e307ca1d7419689751692135c8a187f712b217fc3cb857d0af61f9c1048817204e1d2a26bc99b0f8e245c1d5851d0c01128e26e84f684db20bc426811f03a2054a06dc00704da009c06d42e581ca361c5de835281b72a7406d91e70bd617742e88a7915422a8c151c7ff1c6509de3a184711ca9063686e8d8682f3189c55240dba2fe2aba035c56d19ce16ba013c26d065a001c32182e50f3e036c26b806b02f217ac2ee85d10bce009c4d883970001009e19683c3004e06341cb89f9150a2a1c13b86310c4e30d20c6c32d0786009c0c682771c6626344c3888b182a0f4413c83b70f9227e454381af0c4e0a8a0bcc83b1f9605e41cb84a307860cb434382130e2e1eec4c689871272222c5ff8c1507a22f3c34d869506ae0edc8ed87c91982) (ReplayFast.packedGroup 6 0x19f4357802f0066178c2e689cb0dfa274c23a8ea3053548f62ef923c92df005400980110c7a255493c8933072e26dc4b7927b93ea490c4988023006a277c00a8013002212744b552798bca3b027afd279131a261c5ff8cd107a21e844f58f5f24f6271c8e392749ebf004c008801524f2263466887a113d618f44aa89bf130e0f444a1803513be24cc1cb89b712de27d4921893100461cf47af5275a4ea276a93dc9bf0706042409589d3218a276c8e389c6a4f3004c00880150c7a25544e18e3312d549de68280229d1b3a344b549f5937e00bc01986e513e949d600a8013002249ce1ef92718f96186448c526f8ada16c24ddc361137549b60d381a90f95499e17a8326a40f0bfc13340358026004400a803513d618f44aa920724ce1bc44968027123d49ae1808266a4230f0c48f40358f4225dc64580150022004c01a80330d561c54908526983b619ca933c03500661aa2932c3370ae6243a931c5130a9d498632885150a99497e21c8b94a3a7111c8e98d7ea40f00d40199206a4bb044c844525b8ade16221d9c7d3076526fe4df89c6a4b315243b552578b9a167292ac51f0d71494e431824c88e318bc23885aca4a306dc09d524f8dca1ed2926c4410fd5492e3e58cc11045492630a8dc0920703944818d829b7f15bc6c186271b7d430607290c09127055444983789ba7090c23a8dd2a38f17ac91e4077802a004c00885ed247a491c0118077093a471a923c7d519a9475610991d4a48b34043dd52438dee4832920c74d04ca1b3291fc3e906ee06cc3e5523b8e421ee291bc0bf02ed434e1e490d2821f0fa40878376a30b1e94889cdc50b6122c61e787f511612e8e00a8013002225aa4dfc011002600544b589c3137e48dc91480150026004491d8ba321be259a5d1d23b07860f8419980150026004488985d10bba17ac4e989cf1266044c0728ba2a2271f5c91d8333078600d40188015002600443db9185222616744b85185867a00540098011230a008a91ec031005e2ef291dc031005e0e341c789b313d648e62f58bbca46f270c4df83e1002a004c00889db0c7a25548ac8918a46b0e3c86f5233913a0de2916c56f245943ee30f90faa463045c2d7522f8fea22c41e6522d81ca30fa915c85512e9329e1218393194e1e8a914c63d13753ce61f28f3885cb0e6c17242a58e860a92913c7430c5e1f3a912c4f11b75488e0c58db6a4431d0c31087c684ef18bc13b521f8c2a37ba90ec3c31311486e12b83ed070d486673d87baa42f0f9c79e87c8a427322c90987b8a42b1d348665213986e243c3458584a4231ee44b5520f84161a52906c02f006648226d9c2131b661e8a905c1c102c94826190829ea40f1cac35552038ba2479a900c6d10eaa09928ffc67d04863e4444a889919ba32846a989450d260a0c25786bb0e2a0c1c29d8e40a3f319fc34087e2a183084c8608354a3cb0a6c14f82f3064d47562238bd106aa1e5c8f24dc9802a004c00886dd0dee24c46e4892c9d673acc8344eef8e7a3bba88ac031005e44528b8d1710045474e3cb858a9f533ea40aa51cf8cee1eb433951138dd2444c4ef5185a30a036a8e3c6e313c54696365918b8da21d6413251858de21b944ef9171893a24c23b1c7630509458e0b7816b036e07a26eac56d1ba901de01a802f00ee133c8b184d2a2b7111c1098eaca2a346bc6f7513785de2e6288cc6bd0222409a889c0150026004436e86f70dea24c449690e51395443e22484411729443642a8986974f15b45d3510b8b8e166a882c7330e6201fa879c2430d060de408a87eaa1db03fc1af50eb8b623a0e74186bca1d311dc23c8b82a1af22743ce50bd8ade3602851c56d01ca240c2c55079885a12625d1c37717462252835cc270f45415611586a6a09324e444590458d2a41063cc8350a077111c2b79033a3c61a4a80bc22b0e661cc41ae8361033201fa4b4ca630032005c4b450138d020cbc43e4b93841a2e4a7afcd051d3f1f2411c8e709d2f0f2439187ba9c471a04197890e893b388c38b8e97093924fe01f8e9e893b1cf47af87c70a3e127401f87c9127e06d433e871723ba1d9440c87f711e22354747851f083613c423d861d0a953d7e38b83a09e2f186452e449d893a3b9e38b8e969d3f2e5c7044e978ff2257224ec73d0cfa1c5c3b2849d1d1f1a4c744cbaf131e1ee249fc73d0e2e0bac1708d05127e1d9a72acb8f10aa0ddc1ba86830216043c5c24c3f87860d4c61f85889c13147c702c1b5170132961bb82eb06f12f2e2bb846d0b6127d612d829a9043035c19883528efb1f5489645838b3616740ce8ca487af3e2c5e542798de6014c267426d8d3e1a84286405984da0f0c1f183e107ca0f7c06d832d000e09e41eb87d900b2160c8fa89e913d629cc5188a7115c22d641098e0513ea17a42e985df03c628bc58e8b2d082a111c168831907ba06740cc81650212049c091877d107624d4443850f10421a5a485d11113ed160e1eb87d907be47d42c18a930bd2174c2ef81e3145e105416883dd033a06640b281090efa261c719483b8032006c021477d965a2cec2b68b1d0fb22f5c2d785b10c2611ac23a8f6116be1e243be86ca8b070f0c1968e09072e27a41e1832d165a176c2e38b1d167638cc4c6898711162ffc5ea83530412035c4858b4680b3160c06d800704da09e41eb87d91c22)) (q (ReplayFast.packedGroup 6 0x4a7e94f8e10a553153432752a78c3a27cc05489ab0f4225dc4ba897f19a2322c1e8892b1d221ee46d5801319be1c8c390874921f62e62952c0ff0b354a8e34b879906a94a7e94f8a4ea543134483c84d2a53f1f6494eca77093a29ba94dc3210f1927ee3cd89faa5330e149038382a52f007c082529386c20d740cc9292a52b0d841ae86a70d520664284929385b201fa948c61d0f8e16b4290847ca3b30b848ec511997a62f5c8dc85ad0b661d1c3cb85770af244628dccbd317ae46e2947c8ef133d4a362e58598a517142c0ce807ea07315ec81c528991f217f43ff87cb0a3a06b405f818305de204c40e8b81108e1fac86381770672243a5c6c6190f4225dc4ba897f1c26396c47c83d11256112422387ff0f96426c32381ad05de2e32943c56f16f54a162b185db0ce14a06370927f84b21b326d0c7211b4122d61e183c907d622d46c5527ba046191c325853d03122e6293bca470032005c00d896ca4eb158c3ec867aa4e700b4015869aa4871b34365848504c2011a914c68d208135061f08b8b06ea1cec6a049339476006400d8017126528ae2a38ec087af106c515401180220f5a40fc011103d20ee008883aa20b004488250178022405a2c1c0110b0542c600890b0a1030044840409d8022027204dc0110135010e0088042813f004404f4045802201127bdc0111ef5011e0088046940700445014d29802234a27a1c0111e853b3e0088ece978f00445e3407f802201fa908c50908cd483631387c6a3ab13ec27351c78e761b4a8d0c2cb056144560089114a2e3111c72d4ed7871e0cac76b87a29c0b145470251158e761cf45018930a22307d41264ec18c3a191a5c9c44908822e4a746c74d0d9d2e562d8851f0b5d26165e789851729372612090a90d752e8e1088b9584162e524fac20d065e0d524f5c6f512dd278e2f38fd293bf24ec2c549db81ca26924e9c5e7248d273e37b87b693971f5c65949c78dee2f6a4e1d11117a926fe025907124c612aa3b8c7710ced26ce3708d02934b111c62389ac92df179c3d7495588ea24b62ba86150b5918f624b85c4814f04443149088806b11d4018c44722f900be0259274804b18b43e54015879603841ac40138c5e3492008c03513be2e8c01289c712de005400980110062029c4b387a512fa251401786f90dce45c2053c03513be0054009801113ea490c8b84077893a008a018cba3006a277c4b78015002600444968031004618f44d2895480672ffc8624031802a004c008892d006a277c5d18025138e00540098011006601dc4b38031123d00ce00a8013002224cc48f8ba3004a271c4b780150026004401889eb0c7a491c4aa85e10baa0cb41e189cf1206274a018cba3006a277c4b787a512ee313c4fb9228805f00d44ef89bf005e00540098011006600c2012c025014e00d44ef89cb139e111c00a80130022259c00a80130022246403ac56f1cb500964b78025002a004c00880a712ce1eac4ba83d112ee322c4e389b31d82171c4ed92731d82171c00a80110026270c4df8075070604cc0f3896b1b9e104420687870fb5270e88a89be936700540098011014e259c4e9896f0f5625d45eb89b3021200540098011137724644dbc57524fd26ce00a80130022029c4b3896f0f5625d41e889bf07060f7c91e8918814f00944e3896f002a004c008863d12aa26cc0538273138526ce01a89df0026004400a863d12aa272c8e387d7126632cc4e7844701ca26cc49e8c530b1615bc48c49b3802a004400991c7126618f44aa87d71966273c072803513be111c6e48023135a26dc4fa8e8d126126b610991d50f322f42012c9c7004a27ac5fa8011002600544e3896b0c7a255401a89df014e24b44b78023134b281c48f40a7802a004c008927a804b271c4b7803513be26fc01780150026004401987ab12fa251401289b700630a6c12d920d047249dc4984025806200cc4dd89cb242225bc01a89df0f5625d45eb897d1aa632844bb8c4f191633744e380150026004410992832502111c2228971014e1a540128e9712d5029e01a89df04260cf438a8011002a004c01a89df1396111c4b8826b137e269449880a7070208e4768849f0501029e3cf89bf07da0fbc4e180a723421d3c3ec927c934b272c4df80150e9a355c366823904fa0a04183804b1db244544d94025806a277c4df89ad134a0054009802500221e5c3cc86810cfa0d441aa89e30316355c6c5846b0fc6035c05e89b30b6225cc88ac5cd22294a0601a89df042641a460f871513c61d346ab86cd08d608e4252827d0a760c1c3c75211806a277c00a80130022008c9409210a50710ec33f8696a42300540098011006a277c4b787ab12ee337431e89550426313c34a879906a225ac0098011002a18f49088954a5031c5c4b5527f8c4e16ba93ec55b0f1549e6402804ca4eb11bc255523d8c4e1f2a7afc5750c2a16ba4b7c9c7002a004c008896f24f224c24b7c015002600447af897112de259c31e8955073226dc1cd89b3247a26fc7728cfd24e949e600a801300223d7c4b8896f12ce18f44aa839b13660e644db803513be00bc019867d0f4225f44bf8945125649f42f185cd24f2272c4e9832108ea3a8c14b527d802200540098f5f12e225bc4b3863d12aa0e6c4d9923d13b626fc018802f02de44540e489d30c3a192a93cc03513be) (q (ReplayFast.packedGroup 6 0x2f5c1e88977191627cc0548097012a26ac04c87c70f962fc43a28fcf0aea39b46e08819012622ec8db83ea9c23050c52b8e110b8e02e405a86651c5a19da0a1c143012e025404c8b778ade3f3a0a1c14325d217ac53987a112ee30dc5bb52eb8f964b660d885ae96ef050c97485eb14e6174c52d8a4f14ee4bac317863116ee29bc3ec87a1017202dc05a897712ea322c1e887b90f7a1c541de879125b2104a5bbc1430bd629cc2e98a5b16ee29dc4f980a913561e844bb897519160f443dc87bd058a488c6c5881923b6292a975ca7702864ba42f48a530ba6296c2f58a7316ee27cc05489ab25d629bc3d0827712ee25d464583d117ae1ee43de87c70f9616bc16292230e8a06c45cc52eb828617ac5398a4f14ee1f643d080b7016a25dc4ba8c8b07a21ef46be87caa5d3293c0a180b5016638443eb8a731ab6162406a816e96ef29dc97487b9131a261c47f88bf028602e405a8097012a02645bb8a5b0cca174c33986131f9e15bc2fe84ed0b092dde52781430ada4b9452985e916ee38443eb8a72a5d329dc52781430e3a13d453787d91c2217ac2e98a7314b64b9e2b68e5aa5cb110c2c252e3816a02cc037816f02da033c08352df8e56299a96ac74d0f2507e6909844c8287050c7088a77017202dc05a92d514de199433b861325be1f1c39d87910f261c540fc92e196fe4b6a0fcc1f9147627cc05489ab0bce1ba437b86dd14a6299c51f8a6b006a11d488c88d6a5bf07e405c80b50286199433b861325aa29bc708856d13362ffc66885ad08d64b6c2f38a531af629ac96ec6dd1aad4b6e3d08a72a5b30f7c73952d5949e4b5453987a112ea050c05c80b525b2184c3328676a5b30f4405b80b50f960f7c20a52d594ee07e40a18e110ada02e405b80b50cca179c33b8a530c26395c5358a4f0f62105c20a86d7077a0f7c53387cb0e2e3c32968c54b0ed94ad63a283e70f9143861998a4a9cdf03941ac4e6d822218c42d74e3d8e3e1eec15e87669817148c870497997ae0f446054763844a0d8a0a1c14312f110863a487c88287050c3d08e6e828707e42b68a3b0b4629dc2c080a9135625dc4be8975186e322c6508d53128a2f5c2c485851b061ef43dc80e3086a13d452182c50e2a1c5c0368a6711961aac3528207045628fc210849b028611d453586d714e617d45ba4143809616c425681430ec510865338a53089a1b64210841b1c7907e652d81f914e639b495a52cd9336266447f8c8b1a861612832c7ed24b507e60fc8a671a96322c527866514ee02e405b80b50f721e8438a871712ea29bc1e887d90cee41943c851378e2e1ee20fcca3b25aa4b343328a5b14ee27cc05c80b50152025c04a89ab013207e42e786730c263f3c2b787a51bc225dc4ba80e3186e322c47c83d10b0a1ef43dc87ff0bfa1f1c3e584ed226d07e651d92d5259a4b4452981f9012a025c04c8fce83f329dc2b787a51bc225dc4be897501ca30dc6458ca1148616143de87b9086a110c21c82c50d563654103822b147e012c14081f903ee215289bc2c5035a147489b52d7840e0a02968d2d125ab0ef453b92d39cf61ef2968c71514ee4b3470b52cfa4b63f3a966ca3b07360e745218be5147d4b2e28a85230ec94b263a28b8096e31b6c5b852c78d721afc342824aa58b111c95e52c386c2033c76752c18396192a95fc0f102c94af63d08bbf0d2d470e8e1854ca57723cc2a64e8f8e2e3a3a95cc945133a36aa95bc4471d1d4ad62e88e10975b243c44a8baca5670cb45254fc38aea3f0c91e52b188d6355a733c32f1ccd39761f387450f9d2fc61e88cb896eb2fc408480b5016639740898b749cbb291c3d0897507a2199472e8bf119ee1f2a421c8430f954a9e21a86a4a53f08e43684e8182de05b4067813a9a8710d46a187b897e3025c04a8099120e2fc273fcd2714dd36162ba8fce97e326dc7e74b779d0229ac4f980b9016626ac24d8bf114ce199472e8d850dce1b7c3d08a3f14de25dc4ba8cdd17ae2ddc2d985af1cfe11ac3cb85790aee1d0c265847d086a233c34b820b0fcd2dde7408bf11b0a1e844ba83d112ee33740848b77021229ac3328e5d14ce02e405981130222043452392a7253e132a953c6c71ba20e2294fc6df14de10d43e389f3015226ac3a287431702431c349871714ed36167408bf10cca39745338a6b0b4627cc05c80b7016602a44d5807309a2134c235842d086a11a46c287a512ee25d466e83d117ae16b42d987970af215dc08487c70f961cec1ef82ef03624a7c51d8f89148e0e2412d8a3f0d261a5c38a820b0f1e1f9c537874317014a7e05a80b302d9397605c80b50c2618743398a629b0b02dc05a80b3012e025404c8d85147605b40b780cf027603fc48a8261206e0a741cc8a3e97e33a0453580b9016a02cc36c8bf109a2134c52b846b086a15b494f890911da30dc4bf858b0f4a03546c28e5ca53f15b47408a6b016a02cc2d881090b0a30dc4bb87a502da361451d4e81817202cc95787a112fa25d44a283d117ae4a7c7238a531d02295c2b685ad08d613443758e2b14dd391e5eb83d113e602e405b80a9135611d46bd85b323721e5c2bc85770e761cf43a387cb0d7a29bc0d8872b204e391c3c7529f94ce4a7c53192a714ed3a0635785a31d021bac2308a6f1c761cf48dc52af812a025c04c92ad8c4e3f3a955c10902d9) (ReplayFast.packedGroup 6 0x298c05489ab095a12bc2358443172e16f40e68e009b47236c52b8097012a026406a87b9131a23fc9674b7796ee293c3dc89911256263447f91070132025c04a903711b6295c0a18a631b46291c1c68a3b25c617b42ec8a5314b636ec30e8ec925f1368e04c8097012a40dc0a18da3256536e608490c49b4709d4533877d14de0d9c4c383d1131a222c47f814314c602dc05a86f11b72368c53582070e7a1f246d583df213210340728d81077a1e6c1ab51078132025c04a903714e639ec98c4dc39b861e825bbca4b243a29cc04c8097012a40dc46d8a5707861f044c688ff11162ddc19683c306a6037c5ea8207210a09d453389f3015226ac2c284350d521bbc3788a53147e4b9421c9106a43b026404b8095206e48745255245878649126c4c0e5071a0d4a46dc14314c609d45338e4f14e6399452988db0132025c04a8dff206e1bc43328d8914d64c7c75b8a5b08ea167c22d861d25d2245498e81090b664c6c484531f9c9e29cc46d931f04ea299c990c6f11c714c7e46d8e4f14e637fc0378103019e4c7600e814314c6026404b809511b6393c5398dff206e09d453386f11b1202dc0598f6b053a172c1348a5b07060f7c66f89992637322c98cd177149537fe13a8a670de202dc0598dfea62f18846924e2f81fe0d826c4c8db04ea299c36d80b70166292c6c48a731b72291c7178f711332322c8bb8dff148545de1e187ba9b13236c13a8a670db602dc0598097012a02648bb829f053a08ac12d8d89206d45de46d827514ce262490e83bd17ca290a8b9ceb7019e2f2271cc5e50f6938be0a18a630c3a31ec52d4cc785820af413e48dba5c228fc71c88db14d6331c2358e2e9cff1c243534e2f84ea299c36b86cb0e7645cc98b8a6e998f28fc71c88db14d609d45338cc71cfd317e11c8c5e998f28fc71c88db14d609d453386d70b96296c0a18a631cca294c7178a3b0096025c04a80990a9212b446b8e9507a2257c3b2873b1fde1b3424a801f004204dc663826491b7172c52d814314c609d45338e6514a638bc51d804b08ea4c64537854911b645da98cc27514ce4c5e3748bf5149d38ee91989489c7309d45338a3f18fe29ac71c814314c609d45338e6514a638bc51d804b0cca15248bb8e9520e212b421a8e3b251a296a8bbc14314c615244af9176a62b050c959c007149545ce0a18a6304ea299c7328a530a9238bc51d86650eca3ca44af8a5b1d2a45cc9464e2f84ea299c2f28e2f1c7329bc3748a4f0faa1eda717c099012e025471c90370bca04f413a8a671cca294c0a18a63016a02cc2a4816d02121ed436b8a6b0e7a1d94794895f2132225c959838b1c5d4ade33e92b6a62704247af5311840208c2798cc3719ba3cc2987c25307014c3600e8106a6171e846e28f5ea613178c07f8f52a08b33746279044a60f00740ff8ecea60b0084234530386560de296dc4471d1d454634081ef0d293ec606a8ea5877a0d7a6fbc7490f920bac978427584ea29cc6a58c8b14ee1ef41de8df712ea0f44527814314c602dc05a8097012a02642068ea387be1f2c73cc6191f9d37de13a92da935f0ef496942759d463ec43d982750132025c04a903702861ed43728273149509d67528a53149e1f54537814314c615247518a771cf201cc34486651bee295c7d889af1c721ed451d86e5147e012c8a88a5b1d6e4a3406a843508ce41c424888d911c23a542e08cdd107e257c084869b1b4a09d40aa51518faa29bc0a18a63016e02d404a85a30c3a04dc8a8840d07be44ec66f515194ee0ef41fe87bb0706292c4c38a4707a23dc27d8cea31bee295c52785cb14b629dc73c8fb10286298c05b80b5082a105c1ef83bd1e1a337a7d8cdf714ae172c52d8ea3149e29dc73c814314c618747528a530faa45445374ea39d4a37dc52b8665149e1a2405b80b500e201bc0398a6b0cfa3ec49818ea3003e119c2cf80f907ba105a751ca6b190a296c52984750bca025409b814314c602dc05a8097012a10541ef8cdf07ee266c1c289431d453d5e1958f56a6073ec43d949af803e26ba94ec01f02053ec652787d525393a966fb8a57149e3ec45358ea525394bf66f487ce9d4b1f5475d8ea49f6337dc4d38a569bef050c53189f301524bf45358a771cf21ee44c68987132224e447f83d112564c0c5298df714b6187466f8dab1b6e192c84d90fb05de46cc7d85303888e3cc67988584a5fb29dc97e8a4f093a29bc3ea9301816e02d420a841707be0ef497fce1b0f914bf633e8a4f017202dc39d873d14de29dc3ea87910f261c5437a92b714a54bee2f291a8a5f318742b685ad25ef3c9c3dc52f58892396a979c4f30ca1449e3109126a5e319f435d4e798e2e29bc36e8e78a5df07fc11852ed8e36362a974c0b701660a7c0ff829ca5630a7c14e81ff04694ab621884969ffb15b495885ac9c5b1d143b54bb58e2a2ed2713cffd133538462ba86271af5050e7088a4f0fae29cc332814314ae02e405a87a112ea0f447168a5b0b8e19cc3098e271c22293c3ec8a6f0fae29cc3d0897507a202d433280b90286295c7168a5b0b8e19cc30987c70f961d143a1897719164ab41f28a4aa55b29dc7088a4f0fb229bc4f980a9135620648db92e89c5b025c04a8099255a38b2974c9f3015220f2716c14314ae384452787d714e62dd42ef8a3b0fb229bc53b87a112ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e4539814300de294c1c9839d148e28ec2eb8dde817309d4533806f14a61bbc7b78a5b14ee199447d8bd7255e09d4533806f14a6399452b8f6f14b615b46ff86ef017202cc04b85a90b5a4224235810909a217b451d86491b82099c6d645a984ea299c0378a531cca295c7b78a5b0ada1bbc7fc8a3b1b82291c53b908902124b34421414384ea299c0378a530286298c2d48e650dde295c53b8f6f14b619942b688fb07a22f5c3e685ad0f86292e23586cb13e71cec6d547c384ea299c0378a530b523dbc52d8a770dde199447d8bd71cca295c3e6908902121f0c38a86a7044a1a942b68dff017202cc04b809920f2099c26885ed147637046d647cd84ea299c0378a530b523dbc9578a5a8b5316a413a8a6700de294c36c86eb14e6025404b80990286298c5358a6f0e7a368a2d4ca7300de294c13a8a670f9a296c0f9846108aa295c4f9856d122a1e94112893b0b5127ce5398a5714b6050c53180b501662dd43d285f312ea03c45eb8db902c91f3613a8a6721c21a9c112806f14a61a9422a891520aa28fc04b87cd148e09943d38975171e27cc53582431496293e1f08f9093e701bc5f98a528f9b01bc529827514ce04c4509929907be122c7d785c50e761eac3098be30f9926ae06a835e8ccb1f0c38a806f14a609d453386a50cca118452b45a984ea299c35485a906c1199613a8a670f861c549538dba8c9300741128ece80df01bc52740a981aa163a037d0e1015209d453380b9016e01bc37487d50f2901be04c809700de29ac537873d0286298c2a480951f9e01ce30c87c700e3267c4958f6c80df01bc039849b1356119413a8a670152025c03880990dae1a9c332801d0c920ac439d84e70e25199613a8a670dae245463d8d948c93050c5318a6f0a9201bc039849b135611940548665012a026431f917314b636ac3248ec0935743840a18a6304ea299c037845b14ae02a421a8097012a02644d587d514de15247e7856f201e3db24d5c27514ce02a40378097013226ac4f98be10eb527ce2178021012e01c41588712935709d453380b9016e392246dc27514ce438435340a994ee29cc13a8a6711b629bc6938a6b0286298c3d0897f125625d41e8897719161f0c4f980a9135639e43e387490f7a192c162926d24f539e60a18a63012e025404c8e789edb186432348db91b629ca723cc371b7538b606b83549baf47647164da39c263f3a6cac099004207fc24a86d080df01bc0f9c27514ce4384352406f84ea299c0378a5b03e629cc37486d714de29ac23a814314c6187439e91b9124637ba0f9c14314c601bc52d849b04ea299c04b809501321e7c6ca86db16ea17bc2fb86651b4640dc0f98a4a9b4703fc2cf4d958286298c535806f14b609d453387a112fa25d44a2861d1c8d290e30e86458b662fdc66f406f84ea299c6ca8a6f0dd21bb436a8a73147e375c037839d072628ec523812b1c0e1aac0ff929880df36545378dd704ea299c3748a730daa29ac3768a3f012e01bc52186ab040e089413386451c0e291c1218c011eda04243d38975171e368a7b6c0b50166059406a80ff14ae1e9c4bb897d186e25147b686bd093e163a7b6c7971bc1381e09583848c8b09d45338dd70d56081c5398a3b009630041218a47147629cc025814314c60e141c0810907be1eac4be897512fe32846a983d119ae0a043e487cb02ae1adc32284ac80df36545378dd704ea299c37486d50dda3db4523833d00de29cc3d3897f19ae25d41e88a3f093609d4533807101321aac117802103fe125c703812b0712171484cc3df18f9381e52b8143093628ec2fc80e50096381a037c66504ea299c038806f0d5616642cf822f0b9a3f7e00e81029edb09d45338a6f0dd229cc53b92351495375e13a92de9b2b09d453388db14e61bc436b8d951336375c98a4c79809631e46f94dd78cca4a34535827514ce025c6eb873d1716292a6cac66511b629cc9468a5704ea299c36b8a6b0de228fc05a80b311fe250c98a8d951eda090c1c88a3b0bb205bc39e80d50d761e5c2c44f6d94d609d453380971baf291c7b69107149e0894133929914ee375c39e835f1daa4c026cac8db14e609d453386f10dae168c332928d262a3a5444b886b1072050c5318a5714d628fc2a48fdf148e42647b6804b20e2110c21c9107040e0894142828125320c2c11e81091b2a0552883cecf2586007494c4fdf84ea299c36b8a6b0de228fc1218fdf1476012c14082070d56438653b87150f853f7e13a8a670de228fc36b8a6b048602d405985d902da04246d1d0e106f1236e6a888db0286298c2a48097012a026453b871d0e3e3f3c30c814314c6266c910892713e602a44d58e910c9e1f1c5cb926d2591236e53b87c3a5c2293c13a8a670f861df453747c391b61f0c52948db9b46296c46d8a570286298c13a8a6714be28ec3dc861d1c0326347ef89908f871f0c5bbc98d0f711f0e0a18a630a922ddc6ff8a3f1b46296c46d8a570ada27cc05489ab11fe2ffc2c492e501aa0d7c1de87c3131e2644730892b1b4a1d946f7865106160b8c605861f030e2e626d1ca4f16ee050c53188db14ae09d453389f3016a02cc0548e4f14e637fc51f8f6f14a6368c3dc898d131e264474a8e6112561df453785491b4a37bc328876506160b8c30992cb03522e04700804b147617640b74e018286) (ReplayFast.packedGroup 6 0xf64266472980da254439453c78db24c8a9e2ca9516ca3da45a953c3878645dc8fd83b6a78304ac1c353bf8b924b7a081c59d142e040a9dec59f02be166232dc65b0caa16629ddc315052d4ee60938386a76f0394572860d16194ed62488046a7671b4c3a9875500314ec609983ef07114e7624983ef07da4e727a0c04b1e814ebe24886d2a75b096c37093ab9a4e3b929d4c13327314e9e74985c90a5228ca9d2c2f50f214e8e3c887151afd4e860e19398a7374e6c1c2539f87de02cc1f6883b07094e7600c9392a7371b4c9ccc7590eae20ea9cbc7530eaa20ea42dc85b10214e56694878ea72712442498017008d25ce00d8017003225ca9c8c263216217129c7c4df0a72140421952638956498c257538d853a0a6c1678326a71701fc2318598a71301ec0c985670ce53b3e767810500f208c266cc39d00961eac66c8154a70f0e740258c00a70b1b3413180b8a7070b3c19253818a4e12529bfc5df2656166a9bec22506c14dee517816ca6f308b494986aaa6ef0c5c3c747e98fd219329bac38f0f4d4dce1798324a3a348948e851138ada444c3d04d4f8bd2381c09590191d9a353c059537187aa0f4c03f4ebb8faa3aea9b7c5cb0b794db637d85e10f694dae5409369872a2b3a807c447201e390a9b3c2210d514d963048f42a6c7087c1ae4ff38d9a3fcc36853618e2a369a9afc2250d554d764bb897519160f448ed935d26be1d0c31587c6a6bf0f948cbd16b232d4d764ba83d123b625dc645916b0f96330431691979032465a9adc05509954d661578018a6af1b6405c5355886a1682945c4750c4e2c4a4abc7c91982255a037c06f25154a4e0379292a52b01bc94a481f80de207a882c06f2209405e03790168b0701bc2c150b180de42c200cc06f0031005e0378016803701bc00d4d2980de34a27a1c06f1e852f1e0378bc680ab01bc02a405780de015a5e1c06f178501fe037807ea6a70b1491753518ada2dea9a7c5710ae62e129a6c215179e0b141a8534ba47a2d229a4c6550c154d1e1b0821f00854d160ca90ec802303fc008534385aa08d29a0c2d706c54516037801b22894cfe037822b20aa1aa42849292a67b2f4c5c78d9b0f320de299dcad904862d3299cc3af2479004603790ed06c2004499bc2d5033a0f6a99ac0fb06bd4cce3d0897f125625d41e88977191618742b68dab1e7e192c6bb909b0f9649b41778930a66301bc37184cd099217b402a47718ede1dc28a3c06f0036451a693c06f070a1b4469386cc9ddb3bb43b2532f8b7e4cb606781348a7b11cc29e84aca65701bc303860900fd4ca66f492f0a64f01bc00c80170036247a413c827105d4c961628b96a64701bc23091090d4a1aa450b850b05ae01fa964d24f158a4c745638f6b25914c7e4a2899d0e7a36aa98ec7d5139d4c6e296843109cd2fce3738bf2a63304c41c4531584420bf2980c0a1014a1254709c01f026d2e36709856f0e7a2e32974c6750f0619ca971c19303c94b8636a86cca5bf121c2de52cf875a17fa61ac6f918694b26561849d15954afe1908ef0a5670e5455952af8fb24a6a956c1e30cf148de30185fd035e48da940c6f90f2948d6097809aa45b1c5429d878aa38718745d2856d133626644cf88ff17fe322c4958dbb1b6e16b43dc87bd1d8211240c584790e46470a85bc525216d394e1f083331ca548761f0833306f946b62b68ea0a343048404d5173800e2ad2874c49d158d4386037866103c23d0c3c850c1819605da85dd1b30c9542060c191549d87012c761507984aa0a6a829c5d10b7940d613186cca04f0f847e0c90f13321f427dfc53301653eee3eb8ac09f4318c43e581b10b693ae636e86cc9cf30f4445f87cb0f8e17f4177851d12ad39962f584b69cbf1bd42f384c89c932ad41998ab29c8718543234e09a21a1ee2702caf104262a6a511ca23153137fe57a871715e1377e2238e5e907701bc00b883a9b8719f43494db98a4a13e42b44dad825216fa6d1c2570701365603780190036005c4b54d798932350626784d10a0211a2693c1c1178533be21a84ce987f014c14f4c3580a60a725d1c30101312e4e09985be813301bc04c4a6f800a29ba5bac3331a8129de3cb8fa094e715b47df4059867a0162013c26b004d294e1cb90c08c1b15bc5294273867a09ca305c60b00f61832537c03b235929ae2b785fc94cf108c7dd48b5879622d202cc26b00b1298e0158ba294b700ac5c94a57807e43a2529c32d187d036e19e80da948f00ac8294a3f807a409a51dc32d2459280e1cc8db2926302b4721491593c240d246dc7351869210e2118fc08f9b1d5494047c381623812332c03f1c11189617c90ba8b5314b495642018402468213ac4cf0a4e134a0f9c06f0032005c00d8930828701bc75c40b98c4a02de03780170036006450140b380de33ba04cc0192101025e59790c51679025641f890480df29dc05b8a730132025c04a80b3206e09d4533806f14a63dbc52d86ef0cca23fc4c68d78816f29dc04c8097012a02cc6e19036816b11842cf40b384ea299c0598225016a236a059c0b300de294c13a8a67122a11540f980b584ea299c0378a530db229ac3758a6f017229cc05b8a3f0b52296c9578e14816702e45398143016e28fc1ce8a3b0726291c05a80b302464afa05bc06f14a609d453380b7016608ac379829e8b53)) (q (ReplayFast.packedGroup 6 0x30c0755561863e5082aafc5e325494f5682793d50fc555762358d12837707140dd50e186321d44870555b81aa36daaacc89d06f54d6e32e81e326b5555e2b68ad292d3006c4b4505d99ba313c82e890eaaab00740825553844e0a5aaa8ca55088e30caaa7c34713bd55369878a13292d552e575832d15795526588861d1629551e0589545815a1942aa1c69709ea1c9aaa0c0b10156296423a84acaa7f0834173553d9b421e5c972553b868e162aa90d1a32a4154e619087d926e2103aa9bc2eb0f9136662c7858501ce36628d1c723234554d640388f3009a498aa99c7d918c10b6e5778e331581087610e82ad05b554c60f18416aa5f1f640ed8c60aa5b066c03f552b83360d92a94d26d0c9936d60368b9711ee36d2a93c74708f21ae26dacb810a9a36d2a92c267070d3a2689a87231d11548e3908e892a1950861569420a28f005c8a3552191d23f9aa8fc8f10a9954769b88410a153031c0a942e1a1521f2417082eb04f9546e0c48650aa33121c241939f1426518aa8bc2410e924bc2a8acc8b2475544e01f803d0d794c461659310aa2311ac08485c2aa1f488c3de550d88921c84349550b8fb254260f187faaa0f158c2e78670aa0b04240ab55038906011aa80c7d90ac21e242ad9371273e103aa7fd39f07054de603e9378a9fb4a4ca11835ca9f72bd45c58adea02f08ac80b86aaa9f3048c02154f78d3e1cc494954f581f60d92779c6830d71394623a8e511de553ce55c838f15a153c655d838f15a553be1998c64a9d31fdc47b94e8835306cc0d454ed87860cb41da50f38d0a43caa75c399073a29ea275c24109d506a60d48156a9d312ac25684f10a9d539e54d8393159953961cb8154a9c70f0c6a251e18a924782a70cb1f08ea2cf22aac5550f21537e1d087c8a9bb19c42048672a28b005c8a254db8ba64ab2a6cc5990b3e03fc2fb54d7903221fc187481784120cbc11e8816a9ab1a1c03f54d3964a152458754d19542090c56954cf8cfa34eaa66c0470086170aa65cb050f721c5c58454c99576084c55054c78ada35eaa62cacf07262a72a61c5290a6e1e42a60cac716722cac56f8ba7152152fe29985370da55176a2e8ab09ec31f647b04077813a027c04d8076a97b127457854bb84c60e02a5cc243153952de4368af916c22d945588acb15c64944121873d17160e2c6f654b581b62b1c5628a9714f62acc121873d072252ce1f08ded171552c639e86bea95f17ac8f34dd39ba62b1aa56c7bd2893512457254ab824e20ea770cee115c952a606d8ab6a94f177c95254a5813220ec1c354a38a66125aa50cc1d20e1527e57a80db158d52765fe8964a8f751ec3e3549b80fe526607e937ea92f010c0228386a92b2bbc30e8aeaa9271f1c849d0931611524616883dca91f00f435f548d966e370454743b98ed60afc3b242e787720b9c1db4c0d981a26e2a45cad11af62b72a44cb29164235ec587548781ca277aa42cfd114c1216e42d8216a9070ccc5705481819e010aa3fc38f073629f2a3ecaf117162b6aa3dcd950e7a2b7c7b88af49b2b2bcc7b88adc80ef005c6ca81f3003201daa3cc251040951de050875aa8eb2bd47198ac6a8e71c5c8bb5471844e0d72a37cadb093a2b7aa36cb07160a2c34a35c49d161151a60ed9274a8cf0f0c1dc54658b82033c7bd4e49967a2d846bd8b1e90db21b4724546387060e04021825d107551861f08ad2a8bf1d5418c94189bfb0f446fe525195f20f8457149e782de279c928816aa8bb084c565545b85f60bd416d545995b60e3c5615457838220eaa2acaf71c662b22632c39318c9514e597856d1679514657480db157551160519444a89f2bac0898a7ea89b4dc49f8544b989a36ea0dec1c1037a034c04d544987862adaa23d37106bd4e9618193a4a88b02941fb54438e2e2c12a12cb5916ce50945af544195b60e5454653c3865a4f0aa1fc56b0a71506e57b941b155d50f627d842f08c950ee57c8ab1004e2b2a1b1d37106c550e657b8ac9065a0edaa1bcaeb01b62af2a1ac0f501a550ce9618384a86344744d8542f9c0a2ad2a16c5c7285716fc2de883b026212340235429885a1252a13c0170045310e5b48b0a8f3b310c456879ca84b12745b1542380f601f41ed542184460b6a6e9cb5d155a2c6c56f8a911ba62ce2a0fd36b0f4550763e587c928021cf4a01541b804e2b22a0cc7d90f21505ea099415800e2be2a09c00715e22bcc24e8af4a823502c080822300fd277e4ef87a0a81f05ac0b68193020d5036595856d16714cee99d8aa6a8174dc41ae540995d615b457454079f3e1eaaa02cb3d0c3a2d4a9fcd3f91669500e5a6861d166d500659c861d169d4ffe5ae847516354ff659d861d16a14fee67e87caa7f318745a550638a02119272ace5510aa0f9c831407780ee24ba9fbc4750ada12945fe88c0a7eb01ec03e83dca7e705bc7b58a2ea55b1f649564c1198224bc29f8c22b06c94fbe0e5864b0366055a5fdc7d917f54fb638b8d70a7d70c549f4c3ed08294f9e19086e105394f963a7875110754f8e6dd85850ade2cc29f0c451099a4f7e27c8432a7bb01fc9b89334a7b7087c83c53d98a0e4dc23fdc5630ff54f5e2ed93c6a7ab0cec42a53d3825e17129e8c6db04422f129e7c5cd25494f361138364a4af03fc92b53cb8db61b327eec1711fb94f2617f826487b3) (ReplayFast.packedGroup 6 0x2f0c366568d808a011c368568b89124cc2b44cd8115795a1e00d80192cbd5a163688ba30d955a0e3ab80b8ad0314c429686caacff1b3429a86d0ab9f1f4c37b95ceacfb1cec97f53e5a7ca3d0c389567bacd22a52b3cc99b17fe59de57f8acf24ba2a02b3ac2430e7a37b2796c7d30dee3cb4ae78056ace70ef4b38cf0d0f95556659e8b2f16b62c7c5658ab12ab22a52afdc933228e55ec4b989632bf6556481b566f8042407ab36caf115e62bd424e8af8acd7078c2f58168aaaf555c56a5563aac62cda6c4c32b1b1159a65478a91093a2a32a35d46b160d599e38095d6accb1aa416b86a4a8eb51bc56e4a0f941e51d2993d5fb264e258c93b9147126607ccacf957aa1d32b1456590e91585598e0728356acc327745128a651731597e02380430b8959765658ae306562b2c5718a952cb70e346f956598faa3b2ab2bc12b2c8a406218bc3172cab095c14e565396c2432c5ad56518f2a1e2c17b8322ac9f1e6c4ed564d826620eab25c3170539423e8478b048ef71dec14e456989a2133c2808568ac931bec0305585ab0a2d82b09c6f12c25591e1c280b307055416a8285c49abf04ac6af564581660e12b21c043008a0e126f6cded0f91340668087bcac8347ac6c0563fab6236aab1ec61d0f962e7c6db524d91fe21f42c28337066a4932b1dc3370fd532662b68c98a45b48b45944eeb8e6a3baab1cc079045a2f1ab1bc6f1267d58d61978fb2ac670f5c23e4ef388ee3bcab18c8051b16013c10782849ed311d47b4562f886a12aab16c6e9230d58ae21a9186ac53073432556278bda3322b12cb9508f9588e23584c8806700cc4934f0b8dea3c2a846c5e72119588620b82f50821558eab18b34a8df51bc571561fa6e2105ab0ecbf71ee1586e7a19418ac331bc482a56178bce34baa35d46b16093f1e1998fc69a8730dc6458d431b755856379933eac2708acaee9611853e0a6c1798268ac1f453477155cd986e322c4878dcf2b99583619995a11b81582e3ec83190e561d443c6560981b6581e37d87b6ac0b2fdca6356038bce33563e98cd49e5b3cb498e4ffb8f2e3fec5b256018bda491aaffc11d1ee157f67658006abf7005c00d95fa92c7005c00d801912c557ee00c8970aae32e84ab855f98a0a15a26b4c57708ee35a2afbc31b045230faafac5e903b219d27acc5e90ac63d62af9c0e70b1157c638d8215179d4a262b792888c371e5c30d55c3803a570aaf7c3d526694d6e2b786029fcb3f447f2528980524a226dacfd11b6949ee7e8927a930b49cc4c2508ba3ba422a796c7d91e59403e2b6900e94ef00fc53b4c79872e31e25f8c62f17e1438e23c90e28cc319849ad55eb93825622a6bc0af29ad4e260cd9388a7e7297c9f9533d84864cf2013c33d004d438634295ea8cc7198c87053d180424f429d3c487274d49161969244aaa70c6caa948178d0a205aa33c32d28cd18162e986049cbf158c72f4e678732399a858c263216157b61f68da2a3ab0cf4621442f885e4752037c2d900dd4436196910d1c6557ae3a082450d7557a633e922ba4561e827f8d40d16722a44a008ff0a91b523456e55e78f2a3d6c2b255e5888e2b9a788cf111641578e115835d2bc3101c14f55dfabba08ac14f829b062a09a26cec5791b3957761129294a177187485d55db8a0e1a92aecc5ed1ea5575e2f587b4abab081c1b255d3844a2f12082c56d0cfa0412ae8c7d72b9f17ac3db50a386660f0c1c690a2ab1f11ac29d84c8aacf06dc0f255598ada276e1cb89da9e5b0c8414e829f03fe4d0c11a841705ae3cb2873c4752ab104168738104aacb0e3454053f796a62d2cab38b4ca5b74b6c3cb8ea0a45b559459340d181a20d7c1b094232b1d063e16a807e820b15b433e8853175e111ca6793f70d261cec91640d181a2063c08255cd8f36572e5db835ea11f2bec8478a80ab9319f422395beab8f142c2818794ab8b354c2574ea78ada11d42a48ea6ab8704c494c55c1800e2bcaadfd1eb0b0956f62238eacab771bc406d55b987160e5c53e55b78bce479aadac0db158556ce39e8b64ab631cf45ab5477814651daabfd57f152956be2858738ab5b02841f795ab84ce0e02aacc2432ab1509e00c9426ab5317ac07d81df27e5569ea4089d6ab4b479c5864eed9dda1ee2abdc0172af5568e1038d96a97b52f457a49e781fe17944f355599b22044c1c895591221568647688c0ab3f111c8ff4d17888e0d7c1ae80d5040e345aacec1ff008934d623a8d3491bf237c551559b99962a8aa31d39f28c547fe02583e1072247faaccc98d0f75565e00f8134a8c351845744c4d989a36daacacbbb1a25564e1c58ac8aaeb039caba5087a10e2ceaac8c22d0d55563e16a819100fd56365698ab31b0229f2ac5cac30cfa2b12388c7110409186e34186850fce295c30d85acab1329249175587837207040b6558596ba560e89b8b54ab030c6c206557f965e2cf46c18acaa9a32ba4a688f9115a555f6534954114a155ee00c801b125d55e60b7829306c927fe3cd89feaaef0494021557581be296aab9c7191b3155c633e8bcf14b61a4aab7cab5073629faab6c2f9040609a2ab5c2d505a20a5a6b8c67d1ae155a62f480fb03be3d4a1a3c3470d2d559e24e8b4ea7b3495caaf93d921d9094612893ba8327064c0ca835eaacb2cac24e8b2eaac72ce424e8b3c81d7))) (q (q (ReplayFast.packedGroup 6 0x1be437981090932520422884cb0a76157498444998382102c0e186fb0de61be401084991af14c2626293090f4225dc4ba8c3717ae4f345908f5f16454f366b18588a6132d1c59d8f5f1c62390a6bcc10926c60ef4b924d638ade15b459844c596a22d3c5a98e7d169512662ae84cb114a19ca091c12102c2014c09180a30252049c0eb95df261212640108d788933048c0b081d71ea6014c09080fb014604a495081272c22089c03f81c106b6157464393092bbe04246649726824704840b0810900a613147a993cd18ee078c0ee8cc9093220ec24384810a4e5c84269801d024658441348227053a01fc190845d2e4d12660b093cd0242014c18a8c3f053a087c12b8499024a120c2dd965e898b04840b0805301fe03c407d815b1ac6520426284cf0902120c41d813b062a59526b1c021043e57746b180192e42121c6a044c5a90211449b8807f06365c8a090c16100a61b9cb9b8121107612249e684d101e214ac6818cf302750486373805327b6058409081c103ae026c7a9848501f61344267850108174dc4ac0807e82c3014c20586e727b6058405197332e6a4dc20b0c05308161b9cb9b815f02c2175c2f185e90bda20ec24484c526e25ce4b988364ae734dc4373973710761224a268d3f0276007c2348417099a15643ed44c588161b9c02984c52e595cde12c831505395cd609093e101355cce0af840b0dce014c9ed816106ca576441d81210382026c20684852e630a1c368572d8912154426644c582be102ca2686e700a64f6c0b085d70bd217b4228850900865c74091835f0dce0ef4b96829d04b20fdc20a87db272e1312b96c10906425c92a26d44d08be30f2b92d7252e5a5cbe3d08b66ae5b1ef44c68bff2e525cac73e8b4716763d7c5a8572b968a2d3c7af8b38ae532d045a58f5f16695c964bb897519162f5c3de8b3d16a63d7c5a4440b82be31dc2eb85e30bd217b4084840b2e4a0d941de93f7284a1e844bb897519162f5c3de8096ae4b04242f685e90bc6175c205822b2e4d102e0b0805306421be461a8c3f03fe5c8c9b8821f0456175c2f1815f0bd217b4084972500861144b9380530df2157c20584ccae4b08ac2eb85e302be17a42f6810900a6048cb9386f90abe102cb925727aac648b49fb94250f4225d45eb90c4ae4b087c11584cd086a1424b9283210f1e0a741808268ae4b558c91692e728495c8eaec829d081a0dfc13455d9814a028418a829d016610329e6c0531ea6134426781dd0a0235969b893cd00fd102e029840b024a121c24181290086359441d440b80a6102c14e8c3f03fe1264766812304ae20ec2409720893309a405280a10931102e23581092e4a102caec9722ae4b04243d8972386424cfca129563222648b4876840526115c86021813b2e3f087c129829a8933126400f813aae3b04840eb8f18a7c312149f04e2d87360cc4716571b8db21a92b8cc52b0a6e19e2b8bc1010f6a0d841af86a1033a16829a2c1010bca4d140b744c18d4a3d6c3ca84c120355c5609293b50da55c4e2df81292d0d187e3cd8337066a16c430f8a56a49315d4924571195ee4914564570f95da1864577570d84721b3ab85c1a7034a0ddab84c3950f495c1e36d933ea46348c45965705845a1a9aa13c01b284d5c0e41d809907095c0636d9054adff2a741ce8a808fe31fc41ba56fd83ae1052b7dc01b2d415be61308380adef2cbc59594d31dd95bd65978b2b1cfa2c9ab79c6d50d95377e6ef8af4ad0f005cb4356e78e825b9ab78caf915e239f457a55e9866657a2b77c20304c95bb661f81ff04d15bae56a838f15795ba656f838f158d32961c796e8972b20446c587eb172a045465256e986564d42b73c24925e15b9612d93caa4df00fc01d926f14312e5640c87e3022a2e52b71c03f0076444c50c56e1888e277a918cb1d088e2d625c3cb25170e2d2a6efcae915de2bc46ef8ae69b732f1c114807e8c3f187c91843d99b720f62b6fc6d72d095b7601d8cfaadb71b9493f413f8ada25dc4ba897f19a230dc5eb892b1d2236dc8c690892396191c3258513027d5b66207841526e20b640ca83dc827f069409f8930ad571b9cb55569796363b24b4b54d3a9a62caab6bcb4d164a2c54a638b32adab2c946db8b32ada70c7c3c656d182ae28e2b67c053062d475e52091d714795b3660f8b5aa68301bc9a056cb96b62f7c5b053678de64d9a959d47f256629eab32c6d92cc95b260e58f8cad8f13c432356c5890a10cab61c05509995b0617882009a2b2c7c59e8d1516b55afe34884a49ad31a0c6b456bd90b22e02a82c46b0942541218ec31d044e0a7a6dec53b1b795aee07f8364ad731e845df8dc2ad6f0c7414f82d70f1d5ad660e84aea923524420a4a0396b62b2c5018ab0ad6711145cc56b183ae1032b57c5650f1d5ab612c93caad5709643675051a0a2026ab54ce311f115a9e079859cad4b1c549d256a38bc2581a71dc47504860e440898e3b1b3549fe3ac927ead431254b42569f978a407c117807d08c94eae12d93aaad035a0421896849d9f3b3c4eb5677acee2bf2b4ecaf51f222b7a0f4c19303d1338667080189c37386c3e34d319a6237bab4dcad52aae16b2b4cc5330a6e1b2ab4bcb39281a16b2b4ac5eb1ed55a4e17b82f30d995a465ab8a91155a276c58d45318d921e3a296c5310a5a36c2b47d6850166) (ReplayFast.packedGroup 6 0x7a2262d5a30b1512f65758acd15de2ad47a58a7e88fb1fdc46a856d211216b467d800b08f910c64cd87ca880b0a7414d831b04690f666818b7104a30fbc5e1416388be4414b8d4161890a1154266412180a65cdc19093e7187e02640eb812105aa5604ac38d570d9212e4b5b412180a6011419093e7187e095409081d700fe08d40b0959d090a115426681632dfa105c0e0819902c9058e3c1971a82c303bcb8e412180f601f42af823508be34a429884cc808b014c09088fd02c61b9cb9b93db04a201fc0b0832127ce30fc1ec809903ae05940788045090a56721ecc55f2e5a1d4c284878e82c305842f188fd04a201fc090816300a61b9cb9b85e9086203c4b8e8017289a3c64244972d07b21424202829d0c4a1c4c02981630dce5cdc21880f12e3a1d5c00b4405880a0d7a218c8fd04a201fc0b180530dce4f6c0b085ed097a117c2288430897b058c02986e727b605842f68c3d086223f4128807f00a6058c37393e084a3058c3738efa82c705842f685d70bd204840b180d518ee3c640e484c5097a0c841288c34897b058c06a8c7702c217b42f481210bae3c640e484bc898b1be425ec4c5097a1e844bf892b0a0918ee59e8c93169114167c9864a897b13145b18b4716ce2d6459d87170c2a44f43dc443192d6259c49782b59cfa008a128c35f02c60354128828702423c6447e8d6518ee05842f685d70bd20fec204838309320c0479594252ac64fdca3a87a112ea0f4466596f084a3048478c8365080a30fa0b1d6150242014c0b181c902ca03c40b085e30bda175c15a846b04a223f419086f9186a011461f80212b390ad60b085d70bc617a42f684bd047209441908c3484a348b4a1284312ac5058e0b085d70bc617a42f6825108d6058c63b82b5064230d411c84bd897a2cec59b84b7166912f625e8b2d27fa326225ec431164e2ca425bc7a1185a344a218c56d081735cc3d0416382c2094425984bd0bae178c2f485ed00a603c40b1843116da102c10f835b008e120400d8505096e0a72282c2870a0a09a2205c5ed0bae178c2f484b7187d0946b0a816104a2058c07888fd0bae178c2f485ed00a6102c25b829d187e07fc1ad80450fb6105a128c8fd0c76094405281610bae178c2f485ed024231dc78c840b096e12641c183fb06bd23f609080fb03ba3c6231dd6150242014c0eb8165014205842eb85e30bd217b420584b7187e12641ad850587de5ac225bc3210569126602996ed053909460b085d70bc617a42f6805304a203c400b8c771aca0c54205829d17460ad42af878f0a121332218c12100a6059418a95d906b630fa128c1610bae178c2f485ed04a21bcc205c6f905690946029825102c2175c2f185e90bda048402282b50456577c61f921b06ba0fe4a52404580a60c74022807e856b131424c87a112ee0ad461b93cd1f31011602983210abe30d4266845100890586090805302d612dc2058f6501aa03fc07881c903ae058431d82511a9a10c428284310c7604847b281d700a605ac07f86e72e0e5cdc00d8d408a0b141495084cf0ad2140418e807e88630484029816b01e205847b281d70c7609446a681c901fe035425b84310a0b1bec47e443182423d94029816b01e2102c0b0863b03ae09446a68047090a10c400d921b062a4a84b08829d044e2e8c17c807f0a0a1c4a6a6c5c30906533231dc1610242353431d4efb844e0c6c61f463b999204847b281c900a605ac07880ff01aa12dc47e8efb267e18ea77dc0530642156414e8c3f09a207fc240804491fb1bcc37c863b9df6131424c87a112ee25d415a8c3717ae4f345908b230b5624b224ccb2d168e2cec9e6861511f90586090805302d603fc06a81611f1e14cc29486f30df21b9c37d84cb086a126215ac2b512fd1266a12922d13be15bc5a48b43168212745a2416182423d940eb805302d603c425b863b04a2540c02981211eca075c25b816084a3087c128801882c3170431d412182421264094812502c2102c095805307ee0c5417f82972aa6087c03f804308a24c2e27184830865102e07d812383ba3d4a090c499025204940b080530242048c24184cb27be05842058f5303ba3592205c0fb02b6102a091c043043e094441d848709961544a054121893204a409581250242014c091815b03ba4c2c41d8d6508a2010c10f8250a61702949a3802108a209a4984d55300fd048e24c93d902461bcc21a86fb02421be40b08f5301aa03ec2058451290207b491694250f42277cb788d5112ea1e5c2b78571131a2d2450e8a5d13aa2d149ea91b68933048409186fb0df21bcc24c81272e424c2c06a80fb02b65c94b939309086a48b4a128d6313bd5c9e2ab855d10760fb4205530980a6058409197210df61be4379812102124c242655725ae42048409186fb0df21bcc0849726ae471204265530bae42048c37d86f90de60584084805326163d4ab90c1612ca912660b084992cab03fc2ce955f0a0e511a24cc1230df61be437981610212014c24c8e81261707240f18efb898a3bec5908b2d26162c8a77dc4c51df62d1c59d86151a123d7a77dc7a112ee25d46458bd72e525cac77d913716793bee3d0897f125625dc61b911308d636ec77d86508933048c37d86f30df204840b0810900a6075c7a980fb09324c262358d79a45a509488995628933070420580d50df6)) (q (ReplayFast.packedGroup 6 0x3adab22d6591619590e5fa8b0ca0c3173c24585c28e8304545dd86bf0d7a1d04830563d833a1842b08c98312f60a5a782c6071e09581e09790c916910496094812519c2010aaf5c5bb03865a120a5c56f0d82425464d86af0b46052c58b8a8d1552152430c804b1bde249c4928e9511f241c425685fd088610e428c847f1f4a233a0a5c56f2bd642542b786c115062a7c30c96110c96191cb1485470a82052c56890bf07be1f2c4cd899911fe322c2c480d52c0d42fe1c0838304c2033a0a5c619142229444e4814b13323dc4573414b8722072c30c856f186e16142c4844101b2052c5319289133621ac142828106160c2485f56118c322844528856f124e249449188ff07a216142c4844125134a243e3560786be373c58f55eb888e161461b8925268d07a677f9019037207a2aefcb13168a56665919553a5b62d228c5d18b1fdd4e5e63390cd02524e5a98cc79b07360d4a98acb710922096c36d967f2dca4c64b468edf262a59325b6c7d70bce581a0fccc8b186e15bc3de87b90b0a0b140c584f51b161fd4036882b11962544aa981f901d20d145b6890e83f3002c06081f8aaa730dc2b7858509ea111c392451b801602fc9ad87ff0a361362a1ac73d257218743cb8e56a5734ae469d51a98bca4d1492b92a52323141c307507ba09256623bdcd630dba2fd43bd907b16051dee3bd86dd17ea2bf436e8d6317ea2c0c36e8bf5161a0cf48c888fb186e23fc1e88925131a3a4432387b90f7a13cc1628a0d138a3f94af551918dba2fd48c88aff0dba2fd405c91a90ef62c342ea95530b1e50d406a899919163a9675287bcaaa72c142238afaa86b01842c780d50f960f7c7b98ee50702284c6a38ece9ffb36ec47d8bd71ff9464636e8bf501721dec8c88ff91aae11ac57d8b0515fa463422393d39c8e24228c8c6dd1ac62fd458186dd17ea02e43bd9191161a0cf45268a0d138a2a045828acf15fa4f4c3259629236626344cd87b90f7a3f943909352a7a7248c1e8892519161ef466f83bd07be0d747728381070607fc067519186ce0cf48c88b008ef71b746b18bf50ef62c0a9cac61d15fd1dee36e8bf523521ec497d85cb272a269c02b93d30ef62b3a9cad39527a71b746b18bf516061b745fa91a90b962bfc36e833d17ea02e46b191a925f6269c2e593d31f26293450689c5161a2a045828a9d15f62c040259435204615d43259629299a21ac74a8bff1b3e26dc084810d028e0e145318b78a99b245c4c6899b0bfa17fc7f294a4a86b249c4918bff07a21f2c1ef8383021226dc58053d396022bfc7c991918aea2c345408acf232237029cac6dd2755033e4eb80cf1d9d1dee5408aff15ca18740898ccb1336225c5ff921d1f1208e4235877b0d9d490e0108ff2a4833a548385201964a2e1c2c2519197fe266ca664fb5966615b45924f758c4e463277ac7150f753b668c884aa9ac71b743e987b08b6f3bd46b18b2083a73dd4572412f963e111c5ad40b98172089483a40b98dba02e400f8fb50fa63b6409787b527561d347f792e124861244216848f04c617c451786a52df6074c694412f817216dc36e96f32aa604ba77acd631de93b6605c845b2c5916de216962c82733dd47c8412fa4025bca068c7cb133626645ff8c8b0b5a1efc59e40b98dba5a34b1b80b9014203442db812d2481034605c80a301a21b74b1c8d2900fe1a9422f84951aad02e606886dd2d1a58dcb1c8bf5025e04e405c8d2900fe1a9422f94291db21b26052832282731b34b3f8755002d04beb7987532dbd02e636e968d01a21b2407a96370dba58e45fa835f0322034c0978a5f017204e417f94ba825f125405283230e563b62068c6dd2d1a32ac068812f2d0a005c5d1848b2d261cac3c7878d0fa6406a097c6dd195658dcb1c8bf5014204bc19193d303d616dc7d7901b2729034636e968d17ea1b343688755272604bc1c281eb0b6e34a41f880d08b6f05eca1a41eb8c6e17442df40d18dba1a94245806117ea46a409785cb0b6e119403d81eb01a2071aacec09502b14f4e09786c904ca4f4c0e2838283a7049c0e980fb02c9554e765876f20a9540e37b87b487e740c480c812b1ace14cc1f996448e7f56cc3e34473848611cc39f86bea99b263448b8f71138a29342ba85ff0bfa52963dc87bd09de51360c29352a7bf2b6430c8ad6a68f18646f752ed9e964cb289ed47100fd3e665778ae71bde2bd21d4c5cb07522f227a5c0a303863c66699936e8207167408180cf003e2f24a5185c09df71794b534d738e324bb26a6d04117a1100e77f8403203133ee116807e99df096c5f94cb788de11cc5c14c93883611ea61acb4f1c562d32616c4bf145d2db68fc872492cf18545ae8ba52c4e2c6a282c46b19dd046630a86430232589c58d850516562e9447e8b5c8a0b43b47ed80ff0bca38bc3da828b05260e0476a850502dd0466344864302320074010896721da3f6c07f83612b3a3b543f04967804200745b286151656259c06a835f06c20ef4ace87bd0702261c1ef8cb692cf36dcb1e88fb07be2f5c4b341198d122d941b3813d0aea18544f28a2d13ae035407f80f11656590c6db841911f622fc2fe85ff1b6e24045d788fb17ae326484491030a3206ac08c882f11ca431ca8684d892cf0e0c1c08109218a2cac298c0ff0a6123f637293aa8a63351c4eb4505ab0e) (q (ReplayFast.packedGroup 6 0x2cf28a3c35f288e01bc284859e89f31d3403e872d0f1e13e48a38712a3931cb42b0878aa28f189460b514583c617a47b24c3181ca084c1c5832b1be630c44d651158bb21eda86ec5eb076542863aa8753002d40de40f85c4a01f171c2de4fed84863b427eccedb0aea189c91e89b71c8a47345c042b989123dfa0fdc8a9122e26341db83b50bfa1f040fd842909de0ae47ee4fcf950e2a8c5888b2113b62cd27bdce1b16cd3a8e164832496d32bac1998ad484f716642cd845d020201fa09ccae516d21e9409c8b09149a28344e28b0d26ba2c0209ccb010eba2da45678a4d141a2b940e9833304f63a8c357874d027208e436686e10f462a744ba823f07a248fc4ab4ecf8c323cec754ce4524f53a8e5b48c6298e731cc7fa40778bd2014c03b41e5832607925b5c1ff04c92da65868b6926d62dac67cc9af21d92dae57e8b0d160233e42b78afb0f42396c4bb844719162daa67ccb0d159e4dac5808a4d141a271457281d30f4225d49ae83d1161248f467c939715fd2fde91e8bf7136d33b63138ced24792dae3de8b05077a2daa67ccae5160e293450689c5181e1f2463a87cb247a1d2458186130c5a2bfc40e85d30b7e04247518cf880234a9492b850700213a8e1998b8f243a1acc123903910a909ee13d8acf0f4625d41e88b8f03a631d43e5923d1606184c57f8ae50ba63fd408485be84f72c34583936b283e25dc4be89751602322c453894507a22e3c13d8b052a2a37dc0e98b07181e2b3c5268a0d138a1f2c3168ae510322e0419981392346362c43a8247078e05c4173427b959e2b940e98b0d066630ac3d18b0918ca43743958a9d04f62ada5e1c20d001227d41a8818b1fb12dc6b72931504b62dc45e181c107093a3637893aa9c9b00ec01e9303140939163e382ef0f95361636e86e501b534de2a48eec992f17443d94c57a41a2b524b6c5090b31247e2238a828ad3152480741f39c562cda05bc5cb09161b8c74980379f1e15a2011d31106b9006e6f780199a6e3af200bc01b0032005c48f802307be0f84a4b896c8047008c8a287a112ea0f4401b81f30f921cec05b4bbbad8e16120a1c04b29d100de01b814292d70e4c1218a4e806f006c00c801712d600dc199891e806f008c8a28037228e25ac00d8019002e31941f0891e92e734943a3851f0d7d25c63cc832f06621fac51f881d0e921aea4b5c01b002e0064a31496992ea2e3c121839312fa251435d879906f20dd40d886830d7e45ec5eb8ca11ca2044c08a8a570fc647242754963986e4282193c2d3064d24be30184ef0f711d062ba86270bfa39142d64037828600dc4b48023228a005c00d80190f4225d41e8874124ee247c1f0927092331cec389491387763b8c15b82a68e8300dc4b4801b0032005c75194968cbb426c15ac9310c9502662b78c40806f006c15a8037013225ca15ac2b5284e1f643a0865d2e060fdc65a4741806e315c4b942b5806e25cc01191450036006400b87a1222a25d41e88c972d0d026600c80172cbd01de2b186f909a1011e30b85751af611d472686290e8100de00d8019002e00dc4b5404186421be47784037806e006400d80170132244c020801b0032005c4978023228a011c04c88bd05690106020807706421be414e4913806e1bcc01191450f4225d41e8891303e63f3c31387c71c2a1cec95f9426922700dc3798f7a806f006400d801712c600dc48c48bd8dc23a3201bc6270aea008c8a280190036005c0238913117a00dc04c87a112ee25d41e88bd712f248f43e389b707be06c439d82ef292e1b3c5c092770db64734497496392c6008c8a281f31f9e24ce4838e108047008c0a1483b9d521afa011c0231076479c4b44657936e189c7f640738aea24ca011c83b12d201cc00c801b002e011c2ee85eb0bce195c01196df0dca3b3cafd46578036006400b968d004701cc4b980190036005c41d89690bba25c42b685e712c6195c01181f31f9e24ce3138e56907740dc4b18019002e006c32b8023126607cc39e80170032006c81b8963126620ec0f949338dc65a3241dc07312e618743e3899b1266250c41d493380e636144b9483b80e625cc779861d206e006400b801b122622f441d80990f8e438c4cd8bff0b5e24cc35d8bbb264d24ce4b1864300e625cc32b80190036005c02380411076026433e957b0dde15a42f689331b824c9e1c2896ca27744ec6d5503780e625cc30e80190036005c32b8023222a1f1c00c80170036195c89d802280e7006c62b85d10032005c32b85d5004625a44b185491f9e44540394f7b802e006400d968c98af006c00b80191ef5195e0a180990036006400b804118ae451c3ea970324ee195c81b877b17ea1bd43748963125e5ca44b986c12e4a4c9ab94c1f30486006c00c801708ea344c4a388ed1c22246262bc6f718ad26ee2f092468caf5c0c93b87d50032006c00b891f07c2195cb928fdb12e624cc7ab8113113623b44dd57278dd2344232bc0190036005c48f804725ba006400d801712e25c0c93b83e1228e0e2c195833d0faa07cc1218fcf06ea15bc44a8fbd0cfa55ec374872b0f5e5a7c35396030cae1302b92c5cb1ef55c862ae8a36ae3b158c2655463a8c625b2731c6270e7a398c3e356fd8db21b3a8e6c11506de4732b76d6ed0f655bee23a931f1a315bb63da86f70fc15ade2ce96a78a0e) (ReplayFast.packedGroup 6 0x10bcb608712acdf59fc3688ff3285259ba3a8c74f0ea2005aba2c5e70fc1093633e868104995d0e5488adf16725d060898bf6887f1f9c21f8b96a1af0ccc86b8f90ae7f0fbc5724f638eae3d8ab9ec5070b395cee07e819d0b355ce62f280ff02d55cde249969926dd5cd605180a507e95cce80089549f6f19f42208449005a250c2b78d050e7a346443e95130f8e07dc4cc88f90ffe17f406585191f6d5cc65ab900b162d5cb6493892511fe581e645925b290b3ec43de544dabbe5664a268def204652144f28b652dee23fc4c68e910f724d4c3de544d8ade249c49288ff191623e4b038ebd17d24b943dc87bd0bfe2994a2655df8c32577c068572b96362c7c58b849d163156665a2959916815ca677c8056ae4b24e447f887d2a7754ec5e857039b022a0200dcb5d1632006c5aa56f796363af45ab56d58e7a4832ab8ccdd186e55c2b5ec32b2c815ac630c8e18ad3703dc04d565b8656596a8cbc623232d1cfe39f8b60ad1b2ffc47f85b7279a5222386cb251646534c7b645b98d4a577411595ab25321ed409b809b0b721c3421955ada0ca1ee2ad5d29901420704ad5449f893e2c0c2ec8a8b0dae09ac44b875d11722b6499d8391149e2bba45cc5d90b96192436b87ad2b86441cad69299013608b435085b90866079c45c83811f074dcc20a41e78326079a45cc4e5273d127e36b849b04d628bc4a18feb16061ecc24f8ad9080622e411c838507023b549cf835d06be08943509481091a3df42de48b98dae570c5a68feb0d7e53dc23588b9044a1a84ad6809b086616f4272863e9173441c7c1940a893f2d344a1917b067a1a2424d826b145e225c4358a611442090c2398df10f2e1e6424f8309061622e4545804b07220a0408796bd043522e647f91a9164a2edc3d988b927e5127e5a6894304861afc6f887990f2e2d4c24d826b145e21ac47f968d07222a2c8d48b252d36081c13f849f0b095a6e5778d931a895a3644b8ba907c22bba92fc56f24b6161497280e301b2497ab43c74907c61f22902d2050f71597e56c8f7115dd587698d8712a0571a0c815536788c24d9aaffc45309910c1600b825f26b21d6418252698c6e49a217ec25f05fa1b32afdc4912bc316f431a957b8b8257ac2de538ba6564e2aa97d105292f1a9c352822d08c601faa31c1010c12166aa23c75922e9509e36c92bea7db0b5c11852bfad325a12904c6192bfd377e57c8b5315c62efe30c8f708ad3186459242878c322c52068cb4b0c322d0203ac09d0e2a01149139105050e0ef403a86e50f620184ae883fd1dca16dc7c985690e761b2c23580d124a21eec4c689871d2a2ffc1e88ddf1ee25a6a2b4cf932dee2efc9048b65163e2d6c5a4856916a548267c98e1a977f386c59e4075850e027491391050e2a01d2145d27313b901d61de804505162efc3d0897719161eec5a4812f00e92efe5b38b470ade4afa146c7ed0b190a2e5969219165d0a1e1af80f1050e4d8c04d428785160d7c06a809d008a489c88287150922123c1ae8709040e0a1c372828c850f16dc103927f0d9a005c14396b107be0a34ae88f930f96266c4cf88ff12565b542c494d30c8d0a362db8bbf28c64afc3d089df12ee30dc92d942685170a343ab828b06b90a361af80d5013a011491391050e2a1c2436586d30dca0964146828f2412005cac383df03ae105c3ed85d30b6e4fb4a23946394aa28544e68b2b165a2c8c574935d0f41511e2db93ed257e49c43d054279d8e2d029f6cb67165e04bc4ef429185225cc298ac7570eb2005a145c6cb05161b4a95fcb6316b23a8458e4bbf96ce2c7c5ad8b2f0f422efc84b522780f601e41ea80fb27e21ce2904c259051a5ac400b5147ab0e02ca89ec291082d33b656f83951521287e2e285bf091617e2284c57519d9027604f85090a16287c04e8255043e1c3e38782049fb31b841908298943f03e42cf409d813a0ef404f8509187a13fc04d96c50866451c24793b501fe0d6c02b8f0f1fb2287c3709208943f1c5450f4fd98dca57843d84f0fa73e3b9250fcf0f0f4225dc4ba8c8b07a22f5c3dd89ed14ea28d45b28b5b15c62d2459e9251244e3f6204ec09f0a1230f428584ff06be0d7487680f9040e087c04d96c50866287c2cc846b091e4ed436386c30dc21b9414885f70e1e44f400b81db081a0f7c1f7809ca27b0c14af683df013b3c3c3d0897507a24afc660803d288e027491e934b28c62d043cb93ec813b29644e88b3d262a2baa04dc09b0139287e1ae821f06be03e4876809f0a1230f428584ff0e2a5b14219859900ae11ac24793b52e6e005c89e94270bba4eac7c98a1f166a2cf45758ad5167257fc89b4a1f943e2a2c56c8aef2c3a3e2250fca1f0aea16b45ff898d13361f2c3dc9250943f287c56b8aed07c21912a13c09f0a1243b427f96c50a1616641af80f906ba087c21993b500ae5cdc2478017227a17dc0ed9426a8c72f5c1e8923d143e16c2a23c97517ae0f444bb89e514da2d5c5a28adf145a3f6459c5427a7561c2478786cd04720a1c20683df0f424afe4ba83d1171e4afc993513d8ef654bc2fb409f9f164dc489e409d813e027400b5327943229644e88b3d15d62ce498ad35d16614afe91e8a1f15ae48745764f0f95262d1c5708af71676189c2ba8f0f1ee149de3dc86272bfd49c64bb897519160f443dc91cda696))))) (q (q (q (ReplayFast.packedGroup 6 0x2d945a28ce315e904665a2811914be2d5a08ccb6512ce04f41b58b5d02322b7c1958a6d145a279433e9627155a0e2c109835107920f2c6b08c8b189e243c82e923b17865de26b0c24310d222544a0899904fa48fca8b897329ad259e58485ed158e046456f836b16ba34bc8f38b5716ca2d3c33e8619297a0ccc1f08fc71f8615bc59c93d91655046658485ed06d6297c5ab8967158e1eccb1391e7169e046459c812b1c0e406494c83fd1ac1259e1b585ed1612297c19e896723ce505a4b3ca5f16ae2c241b58b6d26da2d3c59597a312cd0dae7e98b4f06d65eacbd7436b86d63f4ca008b4f2d2e30dc49288fb11fe2ce409e8a2d165650345b28bd7218a0f447488cdf1c8a25e432581b112613f4e7e987d716115a5e7e997ad158e3fe4b4b85eb249e28bcba78e1d0cd64a92b4bd7ad1fa60dac59c8b4f2f5e2cacbd88b570fc25a5c6dd57b3821226dabd8c36b2f5a2d3cbd78b2b1ff22c6c59c84471b755ebe5638ff906d62ce42f2979f18fe28bc5a28b570232279abd6d74f2f575e7cbd4c33d293d1d2e046808f0e955d3e584836b16722cac6dd969716ae111c7fc8b1aad2f3f4c3eb8b2b06d650045a78b651672297c36b8d4312122494b4b4fd386d62ce453689e52e9e0d9c7ed8be11fa62cac5ab8b1b088e2d94bd48ac7116a2f345a748b58c3a36ec47d8c3711fe0f44492898d0f96391481187bd21f622d2bd4d74f17c22d5c1b58b390f6617ac5a7811916895d3e56f8b0906d62ce409e8fdb17c22caca068b571fa62c6c22394af16ca2cac5168b4f1b760ad630e88fb186e23fc1e88979124a3a4476d8e45056951366229068a16b0cac10990b49fa717b47e94d2196562d145b28a6d145a279461b81f927990dae69086e306d534862ec8d210f66493c517944d2bbf176495291a90cd63872a26cb091656348403086d7067a2c6c5098adf24062d3caef83e12899577e5959203169e018436b95df2dee2d12aefc8fb07a2577c3e54d21ae9e527a1a8cd2106a15e9e248957a9dbf0084248918a942717648178b732f4e284c76f57a78bb22dcc249902f038a595abd2d39d07de1b4495f837f27214ed61ea840c9dbf4ed42dd8edeaf475e8cb248b2b168a15bc2ec8f6b16ae5bdc629974f16ba19f4bc68af4af472cac5488b651df22c6c5a28a2d13ca186485e88fb186e23fc1e88925131a192c3de81cb07923aa24b3c9671671458e07f9162ae8f1784ba352439a7e10047724405a4861012ab2d565159d5e8656c861d15a95e7e2f2924e86d70dac679579d89221b2ab98c6af0c865cacaef95c92e615d863218007293e31065738bb5aec22bb2428c5491b0230dc4928651039a191c31086231202354c73088fb17a6297450e89d5072e276c02584ad20e22d0420d843508865e7446a88510e7a25c43b28bb518815e7603687f70e8a0ee2bcdcaa713b62d2abccc3e122b15e4e54a8b2f2f262c7abcbca81156e0e5c54e579594f6036c53f579395962ac44ed8b5aae075c0c57e572995fa4ede5408ab7276e2c028f5d0bd0ade47aaab2d565156d584e37880612e52584abc8ca8f1b022b1281ec99911b21524152903caf1f20e40ab578d865a2302741c4751d0635ea857d0af14f15e265aa978916315e2e7668016af132b1455589db151d15a62b48b22af0f2d0c2b78b28af0b2c4c2b78b0eaf072d042b78b26af032a942b78aa0aeff2a142b78a88947f044451f577d95aa15d456b577b953e2a8c6bd8aaaab3f2d045898aa515122bb45918ad72b3e2d0abbcd03910215dde5a08b13154a2afc5448c3116455dd655f856f15753f3e7e78abc825b2a6c1968a9681a7034c04d4043825a010aa48cb9f1b01256659b8627168514de4ac8b4086d71754371848b06d614dcabd537b83c61f6420b4f9f8dd63baa168c2d1000e2a6a671c5750c2a43dc719898d130e2ffc45f8f5f19c617fa6a8c78f080e1e2a675c7a119d6301a168ca9707360e3c7cf8f9b05a21f646a842d1952e0b446a8c0db1535300e03e80790c210b4653c81e327d2300c00b855b152e2ac4168841107be2a6c7198aa5130e0f4491e87cb1546184ca6d42d1956229e40f193e91806005c2ad82d1077a01bc6a883df07f259f4a0c4d51833a29e40f19490980729e416881e307de1044601841485a3078c9f48a971aa2005c1f7812708221054168937b0bd228bc6ac8164a6f7078c93a937a9aa32ac40f189b5147a156c33d86770ba6177c3098aa311be2a946a88917131a266c2ff85fd0f7a1ee491e8e4509de06b445a53e986324fa2bb9c855126a23ec5e89771869a162abb7c1e30bd219eabb6c685121e07dc35e491f923e2a12bb5c3912ed3090c6f656c98c965b243234e5382260e447298dc0aecf37a46f8575d88d65d72bb2c757273d479664d80570be21f5c8f24dd58c2a37528f2c22b2e020a7c16991e4aec71ed43d885d10fc1457607d915ca3cb08ac8f24037806e16f2947d28f0bfd574e01095d2aec31864805575f8d4a116403f575d8e763fbabadc0f5013534e669c9650a0c712c483157598bd631fababc3df217e5182baac5e70ba22c3c0398b20aea71f5c3d846458c3a042432257518822105c17a8324ae9f1b940305241a482249aba6ce0b243d5d2e2f09322ae933e4c6f757478f6a1ecc37a87e0ad83055c0ac80bd01d910be3c5878d0ab6) (ReplayFast.packedGroup 6 0x7cc07a8715064a50dc34e86271e1b2afc06d8aec8d3b5124786949283e71cac88281df01ea272c4cb81f3064b172c50b869d0f6907ce00395c12c0a527a0efc0f50e5650ec07a87310e561c540ef8ac7157e43443dc94df131e261c1ef8e6107a21d9c3e38ab7060e18647dd96d883bf1cac38a81df14be07cca478325152241fc5a2548f968641fc54743258e56036c19292458ade2bb2192c73d064941fe07295ac864b1bbc7b796171f264b343e341f381ea1caca2841df81ea1caca28872b145e0c94882871503e6491483f87b9131a263c4c38bff128639841e881df01b652dca478a9aa96f0464548548f8e7a523a0efca8f0bd6077c77f816d2f662cdaa47c36723ba1d9c184948f160e52bc547548f981e036ca6f87c7036a0fac45d8093007e523a83fca890bd641fa922c71501ea0394ad68aa5072e49120f9c7b9131a263c47f8e6103e6039492d87af8f5e2d120f9c7b9132224ac4c78e61209a04640f987af96861ebc59f504d95062a2cba7904c83e7263447f817f03e61ecc3f081dd02de464e06a925a83e704644c8892b130e0f444c68bff0bb250747c996d724de1f1c17781f3186a426c87d893092df1f5c4b75181954a59d45a14325864a03d43958715230252dcb1e80db23262bcab1ed0d129bd464ea5b94df0e7a04645568adf2e7256e419587b90ba2464a8c0c32501ea1cac8c094b795962d845718ab12b665da28c0c32501ea1c54003970f21170e843e547afa3022c4a192c0f50e561ebc1929682986b261c4c883d11256192c61a4325864a5d8484597af01ea1cac63494b728c10c96bb087af21165ebc07a8733220a1cc4395871507be5cf4192968303c25d42192d73d077a58f40ca8415060e0c9405280a10ace5e8c33d91cf0ba21902bd1d5c1293e3bbcbd157618e561ebc51783df2f5e03d488287310e2a04640ee973d2db2104418383bd033248e4ae08eef28755cf63eb9683800e5704bb08aeea3774b34a3d47af94be1bbc845872b0e2a1ebc2f385d523751ebe84597af01ea1ebaa5bc86d296a5e54a1b8ab5159a36fc57647af8dde1cac38a87af0fae5a0a8ddd73d2f45422e4cb97af01ea44140bf87310e561c548dd94b70f72263c4c38e6107a251ec9ef81b50f8a460c1f094fb22462704504908b15dd46ee3eb86090bba07848dd57af8e5603d40e997ae9c4b483423a8e24af5f424c5838ab7153a2b3cbb4c32b07165da26eacb6116922d4c59e8dd5163d52366bd8b12a48b2afc9228aeca9175234a4585af1af6044c54157ad95022a741c88acea1cf2c1c57f8a81153a2b3c8738afaae2f161457e40f5a20a03d47c580f5220a1cacb8b94f70bba1f843d857aba47a2bfabd4c6191685460e8c18aa68b73090c2dc574f9516186454445b9912e21ac1c8828102820de207ac733220a1cc439587152c6e53dc94987b10d465d3c9b893dd0fae0d7c06a80f50b725e8c3dc898707a226344a188ff28f615a49ef858924b61e5cbc09787168a1cf46f857a395f22d845588a9524a22b8c19995b32ed55d3e3d897630fc2585cba7977996ca2cf45b08b4900e62c7aba7d6370f621f843da85eb2ec65774ba785b9253203d4084835f077a1eec4c68bff160226dc57f574f83a6424ca6f574395f22b8c59e8ab11ca62a52b9ecf930b6e5cf4a3d92cd28c1279e20b89e708215cf61d0941cae735d0c5a257319c2a2d82b4bd5b319fd5a0ea1d9683000e2b32b41c00728a25e5455a87b901ca2634802c8ff1116163c802965aace71e8470a897712ea188464583d123b6465a7fdc73d16a650147fd531f96a650145b095b31ff72cf458f8ffb263e34eab02cae715de50d45754f13a3b60c2478955df9e5e4772ae1d5dd2af35d6c1af540f87be59ca99ec56d12f143ce0f185e90ce53486b41801699c7142c208840f032e0b4c03f49e785ea4e0a09fc975027e0f44722436b872625f44ba8969128a2e3c5eb933d1b36045c3cb879921e6302c79e881c851f0274b804119827a0dac5ae811916360a3c5a289e70bb217ac59c8b4f08ea24b4690890893cf0dac5a2811916362d744f3890919c6384459c4ce399c601824f3cc37051e2d145958b650ade04f45368a2d13ca279a77dc12b145e570c0f4940e99c72d941b5828f168a2cac08c8b1b16ba04f45848efb19c62ce457a91e7169e1b04abc86f1145e100aabccb450c322cac58d8b650ade2d7453689e516ae1c04b7b97310cfa548c22392b704d65e8c47f83391d5a1c8c748885a9fa728bc91c4efb95be2c241b5828f168a2cac5b2856f02322c6c5ae813d14da28b44f28ce316722bd41f09203169e18643e5899b133223fc4f34ce394da28b44f284750c4e3dd464c81f91211279e0fc858892cf1f5c360418f8c4e581491e413b81fe28bc9a2813b052a279c23190ed031e0d8214ad5df0d8104eeb9c85e51c3a06dc77d925702750a3e2f28295051e320c563428f867a17943da8b0912ce0a3a14ac5e50f6a0a543508e2f12cf2b1c37897a8852b2c24147c5e502320dac5ae8b651c721c04147807901fa07742cd816f2656067414a8b45169e55e42068ac707be4564a5e428f82320dac38085e5051e03fc6b2973d25490a3e563828f16ca2d143588b4f158e0dac5ae979929790a3e56f89cb169e3f6c08c836b0e0204f44b38b390256100c147838492cf)) (q (ReplayFast.packedGroup 6 0x2a6c66a8af315e203b456694cd15d619f457384751b36251c4768e1115d9054607694cd15e259b4422815115ce20d454d861f108a59b4a6680ed02a22b9c575861d133626ec7b9461f95e62b3444b8bff1286545c30f960115c9187e1218aeb1382292453f944f0722187c1bc48358bc2069e98e8ae482a35334575861d01da2b345798af10cfa27045248475195a05445ff89430b664274aca415195e659b457c8af1299a2bac33e92b90e921874656847501da2b344e08a491412249c4cd8e9120463dcc79d965917022a6c5cb8d9b196244d2076d4cd15d62bc4b368af915e621142c0867d138229245048ae513961f54b2c8fdb13762bbc54d8a7f15ce18740258475257232b488c8749126a20d446b8da1226a367c51f899b1d2245b466f881110320f7c0d38829034204448a4838302a20e5c7098137017603b251fcbff128616b42d98d13019228faa66d66d108a172c74d8ae4908b2b9457694cd15de18645748845159a5f04579856f15e219f4bd78ae7088e402c7568af5040e1f547659107285d5ebe57897af0baa2bacbd98af52f7f1f5437a87b0af6718642b796d5133623fc7db8584af5f491cbd954cd95da2bcc57295b715d22bc457397bf24062baa422caf315da5f045788ae914fe2114bd98ae524062bac4e997bf15cd21161b38aef0c322b94579856f0cfa27045248a09108a3cec6078e45103a493457c8927131a3a44bd794cd10da5902422c6190ade266c4cc899f249a23e4932892b108a1ffcb1492c102ed5f065748af32f822b92be1c6151c03380489b57c195da2bc4be08ae72f7e2bac2ec8af91d3652f2be0d6012f655efe3138ba4ac0b1df45798af52c0a2ba4576873d0c321f1c4cd899911fe322c47c97b115f1581657a813d15e6270452497bf132e2a6c5738a2f2c0a1cf42a4829515f22ad457686191a6e1f1c3f48e1b0e3a1c7c4cd81c903122e5c44b8eff109a2b3443681cf07165c2ab02c6432c095efe57985e5263a3dacbd946b58f321ad41bc54938c32524abdec20d2cba388abddc1e308295ee61e88f3aaf6f148c1718818af6b1c6c1089096903f381c83f8257103d5ecea5e8af8af6327042b785890f7a062c2c287b909ea29241628d8b1a9221042fe841d0ade17fc2fe851b02ee023c26c57af8ade0cf44e08a490f7a1ee43909353031606142c488fb117e1ffc313861915d65e9e9018aeea9eb2f1c1ea94f4af4718dc0949060aeff038c6f0576981aa034abb0c26100855d563d289771916512c27a87b8ae7b54546fb8b98ae7337fc3dc570f8c2618748188aeaad13188c936864aa583188c96056838db60f6477241f9986e07e492d56758662037c1aa565d8f2e1e6c82e443fa18e1a54349820d087d47ee8bb91fb29d957862e49322ab3b122c2e795e0aaff4e7c8285565a59a4832a47d7a724691c3e11082550e1e1a9aa45c043276b04c406951e18bbe166c88080f28acf159c29386350b79470e23590838c2616f283fc5d3205d3a0e33e8e82a0cb56742c44f2f96a615245b24efb94263bea0a5c581029522e690188b89cdf12748e14a73995e29ca0bdc5a3291504d63cf805881f30ccc841409b81f2026a098c17b0135041e098809a81df03bc04d40f381e6026a078c0f1013502ee05d809a803f007c083401d803a04d209bc01d026d38aebc0978520e25dfa6d3cab1270e2c7a636ca951562336458f4c35a0ca1ef23d7c221052e0a64379805681ef03dc58647658ade110c72d40f78f5e2d8407a8b67220a1cac3b28c350c12171c8859463220203dc04d9697287649441ef930e986b1ebc3b2872b01ea2d945b091050e2a56cc5a98b67186a285c2308b1f1e5e369a61acb530b925cbc58f91e112f91d9639580f516ce1d9461a8b528ecb1cac07a8b670f5e2d84b4b872b2b6644140f08b2f16ca2d2453a8a3513da05fc38a83df18da2a543d08e1512ee25f44ba862d0c56313c73083d10eca1d9c18391d9170213c45cb82bb057a4ed4565839b1cdd13c62b784f11cb531b61ef901924a130d63d0965d12e91ebe5b080f5167a1cac5b28b6716921e8461a89748e7f03f43048c6c81eb1cac38a80f503be07cc3d7873f1c562d845a48b2f167a56cc313920d13362ffca638b1f16da2c32715c6f11c560464ae88b070e7a2c0457f86271c3138ae71585e71ed538ae378895b1ed61f5c7158b2b16525d545914e2b9c5641fca5b8a83151e01cc544507f9c5616dc58086272b5a4b3407290d10f8d38ae5988a872b5a039455e4dd5aaca5ca239fc73f296e38ac5978dd514be2a52715d4b720fe1ee452f8987151e2a245438c3587a25b5239fcf930b6e04f439f87b9130e0f4461a8b2b1c562ca239fd57f173e1cfa61acf93131a30d447f91b32d111ebe0f981df0de203d43958061291e1ebc5658b49165e2d4c54a90bd11f659761e8963da05a1cfa3d7c1df0e2a1cac07a81f3291e1bc403087b9131a263c4c888ff1cc224ac7b7870d209a1ebc92d80e521a25ac4560548f83be1bc43958c692ec54bdeb2e8b2e83e7077c3788c7b03be07cc2ee8f6a83e7077c0f9872b0e2a5de483fd07f16ba2d1458d8b3925ee384283fcf9320fe1ee44c3899107a224ac32385491c562c6283fcb3f1f772d3434ecb1500e62cca192cb4516862c4ca1a8b3083e71bc4ba541df83e62c34395910503be) (q (ReplayFast.packedGroup 6 0x13cc2c784af01ca0132641d26d03a1308e3d08c8d1e7d268e1c7832b247d223e3a38c228c3f0e3c25ec3cb19210a460f187d9196907f615481fc833b06c43e540ed911e067457c8291097a37fc3dc899112562634076861f1ff229fc5748aef1346175485d8aea93e7350c492429195f2187c1488a5f14fe03b4371819d15d22924504888f15de268c2ea8aeb2812350c30e92cd1212249466f8e451cda426c41e488f9972187e30f888f0ba244ea447caef15f22bb425e8af515ce0674574861919a9187e57384bd15ea067457480ed15d6187c577861d1bde249c49188ff17fe0f446dd918d088e11ac57889f31fdd187e30f8af9033a2ba45739409097a2bd40768ea117c22bc2148c291033a49145744291833a2ba407682910dc62b9c36b8af1097a2bd47508af885231ec46418291289e2bac57284bd033a2ba43eb8af915de43144848c8b1a865ce2148cae5190612f40768291006f175484a848b0fae00dc927805485230a445788ae7097a2bd40ce8ae925b62be2148caf901da2b946348aef1a623b7c365873b05225c0457687152d610a460768edf0da208e4365873b15ca34c464184bd18d23dbc5778af515ce152453f8367033a2ba455a886d01ca0e346f68d0107be0ef473f82070522596c206888f039238fa76fc0ed1a62320c7b78a7f06ce06745748491178a081c1158ab510da0e3404c8aec9a632b946348aef097a2bd40768c831ede2b9c2a4819d14fe0d9c4e08a4915363b7c0258d31067a574c8c5846b095a23646a98c8b125240243de87b90ca207349a94d3181da06745e28207190629fc5738a9b00962ba455a969f2cb607fc44686d11aa63e5a641caf919062bc425e8af5033a2ba40768ff900c22b9c8d68aea990712f457a819d15d203b457295d11ff22bbc57380610a922bac41ccd43124a3b0241ac7d517c112f66418ae4833b067457244058bba0eca0cec839033a03b420286d719062bd461d8aef106a269c63d8ae715d612f42a48ec12dca248c39d83d11b5520d66418af501da101436b8c3b15de20e453f819d1536015441a8ae71a62012c2a48c7b15d659bc7608261124e407c74a8435095d20d636b85e108c2133c2698489106930ee2ee8c3a9a63320c2028ae715ea2bbc2a4883914fe2a6c02580ed0dae067425e85cb2e6e55ec23584ad1aa624a47b68aec99071654076440581da101457a85958dba2fd2202c839033a03b42ca86e5249e269c2ee85cb15ce015c202825b0979165641c8a7f033a2ad454d83970eba03b44e589a70b2920e607685e510724bec4d38c7f15ea2b9c57289cb15de2be4b8791332e7120e60768ff915ce03b4bcf8a9b033a2ad4566838b10da17944e08a4914122b947ed86b10faa31fc5778af515f22bc4a178dff0a923bb4b9c83510e861d144c6898707920f2c49c889707a241a491f96b2833b03b40ce88392f3e292e7fc813a907303b44d38ae70ef62bd4a668aef0a9229fc0ce8acd10722a6c372924f0b962bac760861d124e248c5ff83d114963e2241cd4cd14fe0674566839104d603b44d38ae70ef62bd457785490b2a1b5c63d95dd234a2bac2358ec10c3a5aa22cacae700962bd4577854901da1abc5248a0915f237fcb9c8eed131a26446458745107224ac9f78f991d821f1481e419d81da1dec4d38af5033a10d42048c830b2a493c54d8aed299a29fc5738aef0a9218646989070990703b44d3840900ae06743bd835f06c20b5464185cb0b263c6c3728c9b1dca34fc92192669e370b54118846326e22b92641c36106be0b544d3924f18fe08c401085932d4e119a204c9a72f3e17947ed8e2f21da28bc16a93451c3a01fc2049422833b06742f28c82833b03b44d38ae70ef62bd41b38a4914123c6c2ee85cb15de2bac0ce85930b3e026c3df92b90706384c0d0861d1bde248c1e88bf119be391441e52b986fe5cfc0769647091e3bda3dfc381070a0704709459384c258120cec0ed134e2b9c3bd8af50bba2bbc2a485cb15d6164c1af83bd033a2bb457c86150c8e249464587bf257237fa78dca7f01da269c573877b15ea1abc5248a09249e31fc54d85990b3a2be46ff87b9131e26446458e6112563c6c04d826107020e141ef81c1026e168cbd38aef1b4a4b04184903caf4f4cac11182ad04093c6e07685990f6a285c78d86c7086613f4a66860e9e371ecc3da877b07020e140e08e1309224dbc36986551e3558161c083852b2b070409b5399a7321c4aa66c9cb15c94ae636b952ea277479c57244bd95d62bbc30e913b01da1cec36586cd08d608e425e4efb83fe08ba6cdc10d01b2162c04a8154997303b45728bdb8fae278a5dac62f197103b60768ae4973f2ea43cc8df0834f360c5cf96d481db2ed4adb8bdb15d2366c53f8aef034e03b45da8aed15e63dbc5758f9323625b526cdc0ed176a1bbc57295d12c0a2bba0d3c1a715e934262ec8efa976b2ed45724cd59bde249c49288ff191623e4bd84bb581da2ed43be8af49963081cb934c41840e596a5dacaf315ce2ed4575847517b62ba45768f7515e62ed45758aed17fe266cb6a4bb595ce5e9c5da8af297b703b45798ae513961df4577899718822bd2422c6e917b520d6afc8d1c834f069c076461f8fae2b920d3c77d15c9054630a8d0912a903b6b36884502a22bbc2ee81a72cda054457788450bba) (ReplayFast.packedGroup 6 0x245c4c691371bd1002e6d18a1116360a1c4e48a512f0a2c3c541858511f630dc47f83d1117e24944c68e910ffe17f432392c10f7a1ee480485110ebe0b146c587cf108235247f384d9001605da6d1cda3150a534c55092410e19368e2b7858511f630dc47f83d1124a26348268a478f7a1ee416292c10c3237bc51689e51d5121462ec85d10baa41343069547154a2d144ea8a1d162615246f7862110a241c446c8e95186e322c4af85851f2a465c92248518c1a17642e885d5209a2d1458985490ca2073458085cb2b32287455295470b4610d422182c7157e21441cb8a47138603b2163c8b90d4a1c543dc80ed0c1a172c2e885d90baa26344c78987132223fc74a83d11256551c3868ccf209a001c6d185710ae65e042b797851e72426c5a28a1d0a922c048ed8e2b0ca222e440c8b81086a110c0e686a90d4a362c3f382070e2a0c2c1e282c69b4717542e885cb0c1a03b44c688ff132224ac3868007130e0f442c4858501aa10d41af8da30fc22c045f094929b4722e46d14de98c3217f47b68def2d8e10742888fa68c1b174459f85d1154e176454585cb164a37a45608bb9072e18340764de98b961744592856f169e37a42d1871717d61c7438f87151442276453085d90baa19240768ee11fd62d3494c9107020e08b458188b90d4a4b3422c8c0f0f9201fc0bf8fe69fd71b5c94a86a52ec608b4a1e97a507020e0c312813327313b865a7873b0e7a3fac5a6979d0d965d8c083849329fd37a62e885cb169e168c5ec8aa70bb217545818b3f0f72263447f8b250ade56b42c2920101aa2ee421a835f093e368e35283d52209357e2208696999b0f248d3904098cf359c8188533227531769cf80172b02095cab54bc982562e4c818921b0c6a005a2c1c361045a160c1af497badaa37a468249678e8618ac2c3475b822611ac335d29f2439196e66c8c5d270d195622d86aa87e31c6c34a432998ce175c09494270b790c165a294b7217a2b1a11ac2ab0e2507ae16685d1060a325c0f586550c0e18245e4936f09ee47b42ce41eb860a0b34946910b046a10b4233807b1fbe52041d481eb27265b6c18297ca846b0b34182910b251a458464b87d70ba2414c2e083290c6a18dc03d8079002e4cb439c8467004208d41f8957b28d90fc602b83f104ae0a5cb0882f70e250fc6a23870086534a747ef9464860b174418287b2864f4cb4acb84670b390c162e89463059a015c18290530b8218d431b86550cb6005c885932d0f6a0c9c38082632976515c369432784ae368c17a8297044e087c03f8457020d0c162e887b50ba20b3402b83050cb616742cc932b064e2e4c1f883290e010fc6a38956b04ae094ca1643278c0e4c6c2e8932b23ce015c99780a301420ca43808497044e008413482970eb60c9c4bd87128653124436397a701350c162e891e7059a47bc216807d0c0e1404885809b0cd618d431b85bb092e591c372832907e20c12335c5d128c6479c5e49567239d0b362e896a10f66018416692a524ae03fc33586550c0e4fcc8f7936e859b5a8403085d10f66259c6af86891ed65d64ad48a2f228e33341668225045a1a84abb807f09c610cc23590911dc2266c4a18b070d7e52e456742cd92ce5a842e88d5f1ed65d64ad48a2f228e074c58680f506ba0ef41ed822d20e60b34a1e967d0e25451e09583831c0e5cd48a34d5fadbe259ca36481f9abe207ab6fc0610dca28bc50985d101da259c08c8b0515f62a745678b0d15fa1c5c223978d127223fc44b96df0d263fd43cb8ddcaf1b2ddc58656df95fa111c49c88ff112e425c349826f0f2e48746eec1091bba05aab50d6df2f1a259cb5086e528d95f2e076943b01b6282abc6c5d10f695b7e2e88f6b2d431b043eb966e999b33342df566fa95203b2adcc07f265619c42808598a8af0c0ca2b540783b6005a62ac67d088e3154bc65003ab7229ec1c88ab284bf59bc80180a50142097cb5096df085a407a801d0032cdd282e5638a0b131a3344a0387a1159217440035407931a334454b90e92f962b243d18f9d280e001ca7597cd8256286c6338a2eaf97001c8f38ab6af9303b4a1d800701da527cada80db157a52a48f389cb0bce2aec8d68ab8af8f1b9468157c5932a4832be0c61326dd18a62ba8629022216ba7acc0532e3e158c2f48f5909a610b407894f902d557fe24195feaf6318d49df4b938c6e2e4a176c6bd05da1ae2bd7c7d51fb55cfe2e58e9aae6f03cc0b54dd98bae014cb678dd903ae40bc7c7801686db0db448752818fb20c842b19280ae1f1a1c99556b38ade45c267ac3df19ea26da1bfc37f0da55a9e6d8979d020e5a9ab54c6e104b61b3ab53c6cf04c640dab4fc7a517c6483265ec09f2bda0e0c9878133020e005c2468457197953366f58ccaa7df0c7c995520ba6e203ec9058410a4fb1f64850927d2142005c18c878ca5f7087c7ec52bf8b8216f409492be824b12442498124a5d742843c752b9825631ba2aad37107f21552933c5e924e9495631892eaa2774e7c80c50bb965e1b045e68b3d280a2e9281ec7d926e2104420781e11f330c7c03f4f1b931a261c66883d10f4a1f2c5a3861916a13b7e2e384930b7939fe4ba8bd712ee23e43a04e3f9b1635cc10a869a9a63141c2334cd59a4a1d1c92a4cb99a4e0e02646c4470f2e4af46bf8213042a083482788051b16)))) (q (q (ReplayFast.packedGroup 6 0x354c3b690ad09521c5484f57cf8f921f1c0da97cb2f9e2e0452e920d14b15f3e50e920d14315f2e317862b16615f168ec830caf4f2d1479a8b38af2b2d2479a8b3caf1b45ec11e8d130a4211ea930d2610c955e1e0ed86690ea25062bc2c07f2656334ab9dc0ff21da4a942ce973b23215266694873729315286a508dc6930322744c08d86af07176c93a57818ab64ab2bb0c3d11e713d760b281690bd228ba7adc1e30ee24dea18bc057062d1dc62ad8f5b0f263d740378770aeaf1f64bdd57458cfa2cd26d6c5d31b592e0e51889e917055b7e376929aadb71f4c65956cd867a400c54c838d14f1411e3be8b0093ef2a144fb8397154127de1e1832d06a62f5419e89f7208e5322b50c87705cd309e38b8c26ad171b8494d567d8e2a45dab3bcc1d2af9595e4be8d531865429e20f90a6a74b0c643ec81e326f6105403793a4a40f381c9039018ac6b11ac88956318fae326ab12c5970b22160ab08c3c105cd56de160885b1b160e7453188cd021a58948c2532f8b92495c678859d142e015404d807f09064cba613c7a1184e1db2ad4c47b2b1f146428f85fcaaf31a0419c8854aae730dcab98f309163084c1cc88b107e20af48fc9630a95752eca558382a76b06240c58158a53f0b540cc807ea48b17b49cc4b99973212cc37193b4a3e32bfc8f89676a3e747cc3e350818a6e2a3456d925d16692e66259914728d92de6ab1853712b2189c24e8b48896756dc8a384b30dc648b49fb84b916f2420451689e514da2ab45ab94b7168a2d74744856f0cfa548cae689251282266496096292a2e4c5c5cc5081867a42045328b4116aa2aa451289dd2f061cf470d87c7077a266c4cc899d06be23fc4a18c8b11f2398406a917b201217fc2fe91230b1a529420e8fdca103127438b9787168627845348a2920db1ee49028987117e17fc38b87b9130e0f444c688ff0f8e1f2c7228743035a2e04472906d09da110426c506d9d1e163405f90c696f327b45588b5b16ca2d245b090672c7a15bc33e899b1332267449c88ff128621f47db88f91cc25b34b65917b0b1a17fc2fe906d0422108c28c80c1210112e69fb80d129261864816849d168512ce8a38df50f6a17b4259967b0b6e12e49228381253e0e0a25ccf932ac651d46e08bff133651ea259c7b50bda37d48a384b3133623fc5ff84b90e761d5cab38f9316f1559e9cf90be96f316dc4cd8bff1fe22de406a835f077a386cba14b798b6e2664645899b11fe16245979137164d12e63da85ed1bea1b2c366846b260e275c06a85b71f2616b42c48b2089671ed42f68df52ace1cec36586cd08d612cc25c930716f2275c06a8f930f9603b4bab83e119322b52ab3cf930f8d524e5a28619169d509ea5b8b2b168a2b7c6df8b38a28f509ca4981df8dde57748a381df0d4e1a941169566a28f1bbcaee8c7f2af2462c24284b3228e5c6aabcc6ef252a08b4ba98c7f2af25c6c5bc84b92bf21d5c7f755798dde5774ab3c45f08aa4dc4abc807ea927524ca1354b98fae4902a49d49301d952d643694b4a9271bbc7d387b0a88f036c07654278dde4ed29f9c55d27a7117c26953b58f625d143da53999b7610d4323958f23190f5e4cf892b13362ffc47f8dbb195e28ac1eb8ba12c6a3f32625c6ef18954d1691a93b4a66311848c3532f8a06132a94fd307019d49161f7929f1c26491294fc38525324c1c0ff85e106ba0ff43d95245826e569a920c00701d947b607f8582a36b14ccb2b51a7a0e603b28a3c731220a4dc4abc509185e61032839c3c31a01294eb278a52a0a723fc4c68feb9c6603b2193c5cb26de17040e183269c771e6c71d4fb1872e28ec07643b38bce0eca7d3c7d7000d3b86be2876a9d5356c45aa4e2b8fae256a6f4c111021a2e0a6d1c585086a003a6c4c43508d6291a5bcd3312d1612149cf94bb07020e0cbb08016948f4f4c8c648c38bc24f1a428c8fb17ae26da420c61d1d82192c3af91b316ed1836185871f1b49182e2358f34898b337461b84c50d2d150649a893d175e0f44495898f19be408ca9045118f72186489942c78bca4d148b1428787863622007c6d70d49002e2e5800b16460a1c007892710a10a1e00585cb164626444958850801f002c5a285d516262a9430685490bb22a240258e95095e10d42e885cb2b32287452e8b2306ce1ee438a88510d4a24a449186d71cc20f445a18f9516021cf498b82c72016001c3e486231079002e30685cb0ba217642ea800b001e5d3c5488a851bde249c49288ff1916496c3de80d5077a0d7cbca400f8b9617542ec85d10c1a002c0078aad16561864025828711fe21ac92d830501aa0d7c1b083bd040e1ef44c3899107a224ac3e5864b07be05345bc8380850f249c4c6899b148d003e2e585d50bb21744306800b1b46168c2a486191eda249c492892311fe3a5464588f907a21ef43dc9137058a1c74007857b2f0215bc3e3844f0e7a1d0c46188cd2241003e1de802d0bfe17f40c2841d001e29548da400f8a9242f492d80d506be290454b806d009623ac256851909b1002e3058b1b050e5e145878a830016003c493892511fe322c85e925b0f7a3ec455c400f95f6191c2a085470a76272450884350a2223fc85e925b1572035406c835f06c20ef49b882070f7a261c45f85fd09aa143438a841d0a2224e46f484d90d2a23ac340800e8a23) (ReplayFast.packedGroup 6 0x25dc645821b07be373c208415f8102020c02e808500b6017c0af8915015e02c4612421b8102020c02e808500b6017c0af8915043620b4536421b83be0254538814f073a28e4526815f0fb21e844be89751aa60f44abe87cb0c2654220efc09514e2053c1ce8a39149a0e4c522808101060174042805b00be057c48a901922760f7c3d0897507a21f2c3e486130e7a3e5c53685d32f01053e0ef8a390102020c02e808500b6017c0af8915015e02ac04a8a7114ea1e8c4be8ca10506090c522823912fe335c60d8207015a29248fa8a41070a04246cb814e83bf0204041805d010a016c02f815f122a02bc055809514e21e8c4be8ca10506090c522823903be381c52c41df812a29c4774815f0f4625d41e881df0f96184c526897d1aa6168c30e821b14c1077e040808300ba021402d805f02be245405780ab012a29c43d1897d19420a0c0ef86b70486291411c897517ae0f7c3e293c114b238dc1c341df82be02545388ee90f4625f46a985870c260e242d18f5114c2077c51c8a4d04371f64a84957c83bf0204041805d010a016c02f815f122a02545388ee914ea1e8c4be894507123bcc2c380af01563284141823d12fe335c60d875d13e202b44d481df02ae02f42d587e30d72215c4a5867d0e4a086c1a7898887130204041805d010a016c02f815f122a025453887a312ea0f443e483df015e02ac4be8ca10506090c522823914b24f0451c808101060174042805b00be057c48a80af0156025453887a312fa32841418243148a08e44bf8cd7015a055c08483889dd30204041805d010a016c02f815f122a02545388a6d1dc31cf483591dc92cb0424b68409594ea259452c809514da057c040808300ba021402d805f122a02bc058873d1dc229724b2c965240629324b2c09514da0204041805d010a016c02f815f122a02c4530873d23ba25944959544984b1cf43b5488981ca222204aca4d0faa057c0568c2514825efc5288ee92afa1b04b9f8a3914aa039452e8889012a496a774cc251482475c46c4c25949a1f54040808300ba021402d805f02be24543d886f514a2309452c954108ea235c5eb8ee8984b480cb9f8a6114aa551cb968a5c8467114c2cc41df873a33a405580ad073a05620afca7504d6057c1198a4d03be29c405580b10f4225f44ba8e611aa62f5c612846b095a29442458a591dd33cd452e4ee7815e02c439d874d0ed629b2612cd570d9630945364c2783c638723b4c0af0162309a0efc0af01621decba98a6d046e249c4948e951cc21db438a871714ca077c0078435186508deaa38a60846708cc7748a40846708cc11b907514c908de5208a75046e08e43b491d710d11da610980af015609fa11bc15f182d08ce520815f04d60214041808100be016c02e898b1dce5984119823703fe01f416b876914da1d34b0e86ce8ed329d40af80af01621c5c366873b0ed225748ebd0db1491427e39584fb230d3b9e520826b1316427c103815f1dce29c4007901d215b1c24366509f8d46057c27d8ee984d6036c5244ee78732306a27dc74d0e2613ec98d8d5698371e8c60d90ac82bf017402f80810106021402d8ee92cc202bc53a815f14c23e5c53886dd0dc629b452887171dce36927e5cc8b226d3e5e5308b9d8f4225fc495954682bf29d40af805d00be0204041808500b63ba4b30826b015602c45ce8a71073a0e4c1cc8a4d1472291452095ef1f2e17a42ef87a114a229544be84472b893e5e76681e31f2e1c5438b8a6d0dbe1f64a8093e9145e4ab400b8bbd2fa252fa7cbcecd015e02c43dc898d131e3a54730876d14da1b7c7cb8f43145e5f445de4b9d80ba017c0408083010a016c7749661015e02c436e86e314da1c5c3b6895f1d2a3f2c41fca510bba55420afd7db14e21b74536805d00be0204041808500b63ba4b30826b02be475c435895f107e29d20afd7db14e21b74536805d00be0204041808500b63ba4b3080af015602c40af8239050621ac4af886f973a29d20afd7db14e21b8c52886dd14da02ac058815f10de21ac5fe895f095a11acbea4c258e7647720afd7db14e2017402f80810106021402d8ee92cc209ac0af90ac907f02bc0588b9c82bf1b8c10386dd14da0d84528820702be02bc05580ad0162035441f8c33095a111c348846b14aa1b4c09d873b14721da46128158907f035405580ad11b2238461b883f02b228e407f8a55088e427a0afc0ab015a02c41ae8381070a07041b08109273611ac25688e1107e055c51c8a4d02be3b543d957db80ba017c0408083010a016c7749661015e02ac3d1897d1942354c14182391f2e5f66beb8a6c9f2f02ac058874d0dbe1b4c7cb8a50afaf02bc0588c2714e94e8624886d30b7a4e842e0509f8b1615bc52e4ee9a13e1b5453686d714e202bc0558ee914820e643d3897d1cc2328414182392fab471c8ee4ee98dae1b6452886d51dd21b5c538839d2faa28e2774ca6d14e202bc05580b10f4e25f47308ca11aa642b42578207086a3ba435557d5a13e1b5c5388393149a2914a7b8ecd27361b1413082632fa2005c1b0835f045a4dc4be9c2b109c21c4abe8c6c504c2098c078801709ca1c4c312820100fa502a84fc6c708d61b6452886d50dae29c484f8a5d073a0e4c51c8a45070a381c1c0810914b20f7c5fb509f94da29c405780ab01621e9c4be8e611942)) (q (ReplayFast.packedGroup 6 0x29c404a8a3d015629043bd8a6d0dca1ed43568a75015e0214041808100be016c058805d0bd6179c2ee91e52cc21c5c41f949d0ed902ae04a8a3d00ea29c437280ab148a493c12d8c9b0ed217ac3eb85e70fa6015c69f82f727191da653a823723ae2492055c6ad14b2025451e807514e21b9405580ad149a1da4bcf8c3b147208dc089838d2f1e249a3b4ca5514ba1ab452c8a4d012a28f403a8a710dca02b405886271b7e28e4ae88a611c861fa4493873b17fe3c5479a46ad80ea29c404a8a3d0dca1ab45308c6914991ab653a8095147a01d453886e50c86293447e8c7b148a295435682370bb217544938925147229444458c8b0f721c54b2c8a6d25b6299482a86a718822902356c07514e202549278a3c865302b4058841b1eaa337a17bc2f72f8d085e2458328823f25dc4ba8c8b07a21eec6be87c880eb01d43d282170472047c522807512ea2e3c5278a48842f01d404a8a3d015e0214041808100be016c058805d042e1ab437086db14da59843d1897d1cc221ba356c769042e1b344be8e611dce085a30ac3e1149116ae2ad80168713181c5fd42178102020c02e808500b6017c48a86ad042e29b403a87ab12fa354c4bf8cd712ea0f4430a8b9d14c2025451e80850106020402f805b00ba29343ec838907be31f43e4873b25361cac2d5966087130e245ce8a61012a28f4148832100ae0a72356c08101060174042805b00be245410b8a6d0712294405880ab00ea1eac4be8d53095a11ac4bf8cd712ea0f4430a8a59173a298404a8a3d015a1bb4b3086ad0b56295430985c70b8204243e58157149a0f7c1488a388c2b0e2452885a300ea025451e80ab01621e944be8d532afa12b423586d10dc229b48e395de8b5729641c48a5100ea02ac05680b10d5a12b452a846b0b7a17344b285c4871316ac53683890e76577a1c4c095147a0e2453486e70d9916ae04a8a3d071229a43738c16871329345248095147a02b40588a75071229b437c876912fe16ac49587d914c23c5c32745ab812a28f4190811f148a0214041808100be016c02e897712ea337486d83d1148230bc14c9661040e2f3c38a929b0e762e2a1c4c075012a28f405780b10f4625dc4be90db1cc229043b687150e2e32a4532421780ea3b820b5c0fd2715057e0f185e90de645140298f532bee049c9f9807f0332066caec80170aae3e3c879411f823e290453a8a4900ea437a08fc095147a0214041808100be016c02e811f02be2984526804514a2085cb3086ad14aa43b41de816b14e9085e0558095147a047c526804514a21da44be8d53016212bc0efc435202d047e04a8a3d00ea02ac0568a390b5628e419e836700ea02ac04080ad00b6085c52881df0d5a168c3d3897f19ae05640ab96c1017a209c08f421794720d9c03a80ab010a020c040805f015a016c02e849b071220b448a87a70c2a25dc4be897f14b233744a28cd702b2055c05e8216905b025451e882584b63b943738d268c2b0cf403a80950156020c02f80ad00b61e9c33e897712fa25fc66e894519ae0564b6080d5104a20ac1b0885f1192081c34b844b001a11dc1258d1287130e245308a3900ea02ac056876912ee25f44bf8cdd128a335c495815902ae036410b8a591fa2106e30a8a5c842f0204041805d010a016c02f8095147a04246378915067a0d9c4f889a90b46047c1c2882f106608e442c90c711a6344c23d800d0836085c34b476980ea1e92356c075015602c422396b50f4d0e2651c8095147a01d405580ad071216ae5328c7701aa336a1c4d7d714da0e2452641df947201d404a8a3d015602b40ef8c6f021233a40ab416b815a02c487f87bc80eb3e5c04a8a3d02d629141c78395148228e452681e300ea0c843ec829126f60f7c1de93710ac229d410d86770c260714b3896a507ed086e2858e4125fd01d604a8a3d14da0214041808100be016c02e95df0e7a29a403a8a752e021da4b30416b82d628e41cd8a41149a086c1c495df14d90e2610d8095147a0e243d083b78fb225d41e887c907be32d40ed875087131f6404a8a3d14ea0c8410d87a112ee25d464583d10f920f7c81e840f0ac20ef477a87908437025451e821b14da1cec0208a5101560214041808100be016c058805d0f4225f46a98c33095a10d423596a92afa405cb30844714aa171c687809e8437355410d416b82d629b43d0897d1cc2354c8ee821b8e76025451e80ab01621cf4534825b0da6340c23586e7095a29420b5c15f1482293404a8a3d010a020c040805f00b6017419087d905224dec1ef939f077a29247ad832d0dda1b843d09661122a29744bb89750cfa229c1e88fbd076e17ec3e5415f812a28f440f814f02be05ac532933f012a28f436d81dfacee1e820afc095147a053c0af80d5103e296452a856d010a020c040805f00b601742f4805313be10d40ef966104361be4bec421b80ba017c0408083010a016c04a8a3d0bd2014c0ef96611eb25f620efc6f327e608ac94986ac82bf295404a8a3d103e296404280830102017c02d805d18ee59840b5815f06c105ae52a8a510f42111cb2b415f844e087c2f480532ad205ac03f810929f2157422896350995053e07f8e2f044e4dfa04ac1df14b2025453880ad0162053c530861d1bf2193a0a7c09514e2053c1ce8a39149a29d43d0897d03c639840af8a6d0fb2) (q (ReplayFast.packedGroup 6 0x2004512844709561ab446b4801827a052c25b8a290dae5d4c2f88c7e8d5b2f5c8e5414b896e28a44008c9b104e27e425b8a291002425450886ad144a27f441f85d10b96288450a8a5314021dec516814b143920fe40087b2905f03944d648278d82200641f875d096e28a4506876f142228d43568a250e2e215c510851114391dbe37180379ff200da356ca1d096e28a436b8c7b142a31fc2e8856f00c227e47b7803d00721ab4502876f11b2238461b8801217a16145008435187a1aa44fe820707220a023b7ca21096e28a450886d7007200fc2558fd7086a461c51646ad896e28a463f85d114423dbc5088be10dae00e401f8b710d5a12ac7eb8435145a003c3bd876f203a4b82356c4b714522dc436b8c7b142a31fc03089f911b230dc85e8a010172002c51a44b7896e209c01e803f0d5a19f451289610d7e1cf48968a2c8d5b12dc413882f1432544c4a0894919ba20044b0889d128e27f435691df072e44544fc4947aa262584512894717fa12dc413882f14323c0c508882f143212dc4138039007e27c244ed51312c228944a38bfd105e286425b8827007200fc44e8f03142227c664290cf1429227625b8a012a262584512894119ba2524413882f14321abc4fe889d140a1ecc5248c850baa081c50a8bd114212276413882f143212dc36089f9113a00f401d8391149925864a4889d100220bc50c84b7104e1abc01e803900762584500895b13fa27c4140820714922814526c379066603b2524c6c1190a441a4f8c827105e286425b86c113f2256c4fe83910f621ecc5068a050dd222e24b0c94719ae258450a84b7104e20bc50c803900761b044ad89f913fa0394a724961896e209c4179168896f12dc51848d38936217e3d08c1d1fad12de25b8a2d1dfa217a25bc8d3140a00f401f8961071e0e4c5008a0d13fa259425b496192c227c44fe4961807e00f47688a2511a6281401d8c63260625845004a45940a00f401d88991483487450448d3948220bc50c88d31492288452283df2031292631a907e948b1e844ba83d118ea2872520c8d3105e286480c939f141928f631b95f491a727e446989fd073a27c6413803d007200fc3d3897d1942354c4a2828310be344c35f8307145a289439d872b0f1a1e443758a11135314ec25648d393f2234c500839b007a00e401d803f1da2361c512897d12fe354c4a28cd710be055451680e50dda1cac50a8e5913522842469c8d30f4125864b28a0c91a700f401f897d128a217c5168a0d12ca234a464c39d072645e242cc39d072627e483f8a04904f209c464897d128a217a413c827146200f401f8859096f12dc5124859945a21645008a3d13e228444b0822d1482461c22a845f2b8601fa520c859140227c45088a0d14733e7c9b8496193e2284450688591402258451c4a3d80b61a244138a31141a28b451a87d9144226843758a11143a18643d0897712fe3344645892b1d221ee43de9023058a253a51cc85906ba28024f8c827146200e401f87a112fa354c4d4d62b095525965f286ed04560f545e34961a6e21cd47a348d39a26289242cc8591193209c437c7a11461217e01e803f29612166504897710a3436c51a4827907e21444138a2490a3214451088578fae2832428ca1d0c3220bc50c8f6f1422402c41fca2d0faa2832419c18522a910be3e980f52c5a10bcb93482f943a15d401e803b134200fc51a86270b6a24244868c8b11f2251468986bf0e7a20b602d87b90f7a17f42ff82c509de06144a74827893a28d23b6ca1d0aea189c2da47698b4649ba356c6ad145a28944fe8e030e2e28d2356ca250cfa1bd437b8a1113fa477c1cb8213141a2f443ea911a8a571b642458cf3099214acabd4615866a58ea282c5ff07561f2a1b7c05b17ae422408a83d1267a1f2c722836f23d1106e3de8af8880f3eac56043299742045442842f7a26e420211bd1c1167902c65c597a10f8d02be47584d8815b1c5c28840ab880e025614e829f04aa4d0a042d4430f71020e354842d1789020689b8b1680eb2cf4a028b2f025e291a02fc7171695017602d8f35121230dc64587bd0f724024911932480b729740578a75046e2964040808300ba021402d805f0156245403a8a71012a28f405680b105ee298420d864d124e24940a888ff191629449b68a550f7a42f49e683bd1356290217bc08101060174042805b00be02ac48a823714b201d45388095147a189c17b85dd0bce29545288073174a29b453287d312b50bde03a8a71012a28f419482f7149902be03a8a71012a28f451c8a5d0a0a2984ae780af14d9141611b8a5900ea29c40558a390c2a29743138a550102020c02e808500b6017c48a8095147a02b40588e4302a2249c52888ff17fe1bec2f680531b7614148c6461594ba01d453885e5012a28f4057832994da4c7452640af846e2964040808300ba021402d805f0156245405780b11cc50bde11b8a590102020c02e808500b6017c055891500ea29c404a8a3d16da01cc5284237949a01d4538808101060174042805b00be02ac48a8095147a29d411b85d11c564c74b30849d14d908de53a8095147a01d453882372cb229b211bca6100ea29c4040808300ba021402d805f01562454057849d0e7a29947b78a51046e258492c40ab812a28f43568a590156298419483df1dca185452240ab80ea) (ReplayFast.packedGroup 6 0x21c51a8a0d096e28a438b8a2d0dbe1d3477841bb811228c470b8a34831b021c40085db0b2225fc66b897517ae283425b8a29007200ec01f86e70802280402289f928c6063450c85b302ae055430981c901aa3c146b2418d810e12dcace8a28817306ec33c408781722834400818d1402021c51684a99f163d0a0c6ca35095206322c8c089228106360448a310f4a021c516818d13fa12dc514808914620e3c9d68a04831b022451883990319021e04384ab940202245188a3509521e82200c089146206362558a34810f28443568a210172283440084b7145202744fe8a2f010e27e40a5c5df184d021e02d808914621ab401e8039010e00ec4d0803f073a33646e3938712fa25fc6508d5319ae0a0c2568157057615140c3882681730224518803b007e052c0448a31142202e43568a211002171c0c68d550801063650880b9100202245188a350d5a28840c68a012656104c73e8a24882708b4b1286aa8803200401c803f2c5e16620c6c08914621ab451088010b8e12dc514875d031a2894200873b08261e8c2c389750c262e3c2df85bd1c9a12442c88106882702245188399082627f22c8c4b71452251c3538a090db6036a200c18d144a1ab45108401096e28a43ae87690c6e16423b4c08914621ab451088010b8e16fc3b68b93025251fc3b4476d831a289425b8a290d5a2884200875d0b23005cb5680db141106360448a31146a1ab4510818d13fa104c255c7a3095325dc86d8a08882720042e38a0d011228c41c7839b140a2f244fc40b9817228b20c6c213107102e60448a31007600fc05c814b94321e844ba8bd70ed902e65068a11031a02e451087d9100212dc51485c70296076c31b8675071216fc2de932b0c1204a40e08491063e104c233923526e23f7c2ce414b9422063405c8a210802052c00b4401900212dc514822f8c6a3b7a0a5c4b7145228440c680b91442283493e86e113fa428440085c7007200fca2f853b0ac2052c3298599086a47bc25491751aa629120a5c0891462289451a803d007200fc42c87a312ee25f46458ca11aa61ee41408691095102e651280891462200451a87a112ea2f5c05c8a19007200fc4be8d53095a14ec2558435194225dc645803d080208bc0a589fd0f721a449c3883913f2495c5004401896e1d34514422f941a0224518803d00721e2c3c7830708020c844fe88c90505063650884b7145200e401f86d520de1a9421a818d144216448508947045e14ec80d84a71956235c50c889d97ae02e2117c801096e28a436a86a508b641bc46d8a0d113a1e3c469832100fe570c1174591831a164440084b714521b54352845b20de236c506889d128e252450088e1292d25261038a0d1002251c41c89fd045201fc470c1d5033d227625b8a291002236c51a8a0d011228c49b88a011412436c00389770f4a361c44e418d896e28a436a859110021a9422d906f11b628d45068089146249f40ed88e100fe251cb4d819f26fe4dc44fc8a01031a28224a3c207044208944fe88391401067eb4d8131033d20e604488391461238650681db0fb20c7c16a84168b23200425b8a290daa1a942cb859111c241bc10388db142228d45068089146200f450489c3140258e4b8093dd13fa4e1c4fc48e1941a20040448a310b0628041cc839b13fa227644e89f891a702245188207096e28a436a9639045228044fe8839873220e2437c801143212dc51486d92bc120e60448a31007a00e46004801907227f425b8a2910de289436d880090df28540448a31107227f425b8a29007a00ec3d096e312fa25d46a98b8f11c2284467788d2900320e44fe8a15096e28a44378975171e2f5c4008b7124dd21be0448a3110de27e441c89fd1b0e4cfc500486f90de28544be8d53096e28a441c89fd12ea2f5c937808b142223845128b8f16e22002470c039007e433a469ca41140920064008a0490df0224437489d896e28a4370808914622274502838f140208aca7a489d8dc2096c4d983d927724282400c03d1001217e7668857a1424e12428d63927b920e650a808914625b8c0448a31096e28a441c8393073a28144fc8a0d025644ec7039019143a0294249826107be40dc510883f99fa31d241cc08914621e8c4bb8839140221445044839807200f44be8ca10502081c4bb8c8b101a28d2413c7f5237d20366c987bc900300ec52047698f4e2e4472646ad8112234c518414b811228c425b8a290dc21b9c42f8a2c81171b9c24585d7257d02260448a210d5a2f5c0a580b91431022625b8a2901122844371808b02961ab45eb926f14291ab625b8a29011228443718a0d12de288425b8a290112284437187b1134e28540a58a190c3a00fc8c68bff1336283449187d5145a28d497c8dab0ebe3b0205cc03b007e18742d940898296286404486271439022e61d8a0c81131ab40448a2113962832044c03f0296286401d85b3121a354c044849b1fad022602d814b14321ab425b8a29145a10145108a350116022401d89a1007e18742d9890917fe322c493899b204636ac05c8a250ef63a445008e97101902e651a84b7145202e450090db01d91ab60a58a19007200fc50a86ad144a111c76c87688d5b1ab44fc84b714521b5c50685952ba228b45108549096e28a436b8a150296286441c8a348d5b052c50c8a150ada126c01c803f141a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fca3f7c0390fdd1f9e01c87e6929300e402d90108fd700e43f547e380721f8a4a3c03900b62e0240ec03900b6207240cc05b007220623fbc03900b61fda409c03900b6204a049c03900b6024a3fac05b0fe9205602d881480db016c036481180b62042489c05b172d227602d8d8a8f0f00e47e6477f80b62e123b4c3910dff2aac554849d155916ee9ca8b028b23495471890fa8a5711d464c45238e2613f4b0e44c98bd25b0a25fd32b0bb609ea25bcb4916b62cbc2b7812f1d5912d61c28381179a565220dc5750c4e394a165d48315ed06ee37c84c8831b2bdc5af8b5915c2057633e8fc682b72b4c57485691ee100fe0dd815d0ed200fc0ad83bd09161e8c4bb897519160f445c78b750835056e0dd815b02ba5e8c0c686130c6a005c0ae81bb0916011401f815b03c6161c39d86d31f024f24848418d891616ea0aec1bb02b60574044c1e30bae022493a415d8376056c2eb85a30ed200fc022813d02ba4dc416587a312ea2e3c0c684b72cda148ca888ff4831b175c329865f03190b2e01f81bb27b2056c0ae93710f460b2c30990f3180623820aec15b0376078c2eb803f0aba057433986130f460b2e4ba83d128f5057601f876903764f640ad81e30aba057403e879f0bae168c022813d0a0e32441de9751269212dc37f96230a4505765b28af9232a2d820adc1bb0bae4f643b4803f008a126c0ad83bd26e213a4165868908be14ac01c87a3192225dc5a489ed165e2be45b085910ade0ccc815890f1cb6057434280bd1f650b2e1de85a3027a1e8c4bb8c8b08360ef43d18c9112ee25d45a48b2f16b60f445c7856f2af203120aec7a312ee25d46458b8f0f7a0de4558824316c1056e1ae82cb00fa06ec022815b0462117c985886e82b706ec9ec85a30ed200fc022813d004208940ff84b506be1dfc25f86130bae1e8c4ba83d10b82056c0ae87871a811dfe2eb848b0b8252fc094863e8ee7075c0948168896b08940dd85d70b461da401f8045027a16f4235848b0a450b2e25a81bb0bae17043b981bb0596175c094863f1f1e05741af4773896a06ec2ddc5d70b7912d60dd82cb0bae1da401f80450f3e11ac2458483090e12d42dd81dd00fe16fc0ad957704460d922ddc5a3027a234caee8522896b18fc2dd81d7038a05a4208840d01f63e643ed4313a60a08c2165c31303ba01fc0eb81bb0bae00fc022879f0f4625d41e882cb0fb612d4309863f0f96121c1ef8947059e103a25ac89d091612d49bc86fe8597075c0dd85a30ed200fc022813d0dbe1bac18f82cb0ee618fc25f889c8ee7175c243889d128e0b5ca6142cb807e06ec0eb85d70ed2011409e877f0ee6244c44e863f0a5e251c1658712928f0d940ad85c092271bac36f85a3097f11ac29143138376175c3cf89130906121c25f88d302da05bc09480fb002e01fc1898223081a105ca2d877f0fb5244e0dd85d7007e1e8c4ba83d10b7a184c3c3c9131ba210443c3840c92271e7c3ed914f0f95238699a807e91a703c4464d57702d1148e02d80390f4625dc4ba83d1171e23241998b8b1ee20f84062923f0a4600247e448c995e62bc47f68a9a818b016c01c88a706662e2c7b883e11fea485c91f85231f92024c062887b122522762eb85c302b60d7a437c0f106bd0bc61788ea28803016c3de9009245d06ee0dd8769007e100401d875d027a00e42db8f930f4a25dc4ba897f19a223e41e8892b0f9639141f4886f16922cf45978b530ffe25e42c8863b030624c2437c05b007219745928b3f13b207e232ec0391c8a3a4432e4859a4a24d2a200c1bb0ed200fc3d28f930072016c4bf892b12ea0f448fb87cb0f8e3914b2f8af515da2bac1f487430fee28ac4758e7e83771da401f81e30bd206ec3ec840110b11db602d8caf0ed906ee437855d0bd2078c3b4803f2ede181c42c886f0aba5dbc27e850b0c0e17a40f18679007e01140dd83bd1f3e234c44e871326220d8406a8c911191234e3098d510e76161a464cb3d189a2cba44ec7510eee071420a486f8bd24dc487681e30ed200fc42c8563037521663d2897507a225dc6458c37264e20e4084816901aa2164a30923d164521665c783d1195e4cf442c925b15d9216601c805b1db60ccc7b892170c4e08dc40c91b7168920e65eb8b8f1fea26dc5764827854e20061da83bb030a45323b6d22326a51da6571803f19220ef401f90ed15a61da43d245918ade378201fc03f072616448768ad30f421da64bb8c3715ae1ab64d5925a8b2300fc1c989af15c512de2f481e306ba0d7c116822501e24f7422884830aba10cc27e86728957016c01c856f0e2e41b2200c0ff21da0f4c9bf41bb8bd2078c3ec9275255a10440449445038a19020c6c1e30cea28f4bb786350aba005c9b896208113158c95693a5010f18d431b8016807f00fc1af80d5008a00ec6ad8aa524b62a8201fc045135e2ac201ec1e324cd00ee2f19654807302245188a0d010e00e4255803b140a0e4c1ca89fd008a27e201dc039010e02245188a0d096e28a401d89f9073a27f4787825b014612249cd403b895620040438a35141a00ec01f93d921da28641de8a1d0aea16c46448908807300e40dd808710de289450c8a35096e28a438b9215145900e601c8a210b2222744ba4039810e200425b8a290bb64f1c0c689fd0b2225f4650803d00720a0c18381bb144a) (ReplayFast.packedGroup 6 0x40476f8a8916861bc45898b4501da3da456b8cfb1dea01f4398846302661aac946822509fa402c362861307020fb4a154f69954a0e447c74f5596023d547accf8b2a5d3d567a38b010fae2cfc3ea89970f6a172c1928b311f262afc7a580ed1e8e2c043eb8b3f1692436c4cc87c719961cecb728ad69e8f2c047a3912d16893d1e5f08b4312b62a943cf89d50eba451c5898f471fb62a244e58c85167e2cc47c984751ed228ac46b4f479eaa3d1c5a14f5596262d1c4ad8aa50d5e3d645448f550f621ecc3be8b451f1a22e456b839101da3e3e19983e123013e363be8b450e7a19245918a890d5e2a944ea85b7166211d44888ad72b564a647098109290216c41af890917fe4dc45a48c371916266c07684e92a1e45ac8ed89132f9d3d6636087b30f6216dc59885eb0dd23e4c72b8b449eab2d1c4ad8f4ba08e3c327a3cbe1168d3c9640e886304953c660ec91a102cd3c5e36a909e8cdb19b433789e697530e445d446c58c4a1c4c362926a9e1740a4894962891c743347498c050dbe1d4caf5444f883a13b4471844e87534bb41d44f0597da2072781c3e101d93bf61c8804b095a235c1e88b8f01da3dc48218ff484d3028c0508497004209a277ac5bf070a0e0c2e081c51f7d3ba608392989dcf026cad58e129dc33d2c1d44edf8bca47b2163ce9b1e1628bc1634ed98c264dbca004e7f9cfe136276bc63f1e313b3e0d685fe9d83026c2cd4ea394b217fa73fc8e5128d39e607f8c768d935944af386c90ac913de2df938909ed39be990899700ae578c4ad4e6381fe17342c14cfb99f6502a72fc09f08c6405a72ac2532ad53936037859e97c72f8c5c54e439f164412720c1012b2201fa71fccab214240d400b4e378dd6445a718c5e30b41380e59e85c716a5113e276844e9a1b02949cf8d0c841f083c1e48ed69bf30b2c42a4de99f362abcac98ae09b6b55dc2df4d9d92564e6228ccb011b822ffc5838b03138a14646c54d99960e146455b4d978aea044c7af89c517fe362a28cc32b0aea0e34089813d249214640008657121219f439e8c8b11f220b232ec9270cb914662ba8fc3121e21f41f48909124a2664924865c815f23e464587b90f7a17fc2fe871f0e3a0614211851900da02ba6c8c7eb10393506a468b4299631fbc4234c799e4a2ca252ad745166d224e6588c7882f3090c13585b72f9605e44e88b3116222af4543862d0656039402588930b12042c52a88fa985b52d407649598de25caa421d1ad16a90ca61c5826b16862ca459b8dbf151e078c2f5895913c216dc1948c2d11f624145eb88bf112226dc79a85fd021259ac0b680d5145e0d5424d8209108530b613595d116c22ca44ac8b4313c21f5c2db925b0b0a035421a9239185a28bc72f908d284e0dee2558b54866f090c089839106f60de41f483e70f320cd419b8d4082f3189c0bc8b1312222a225cfcbd3171e2e7a15dc24300960e4447f886b12860a041418f0705762f124afc39112be26344cd91230f7a2e2c200818901c641925bccb3716721cf45bc4d8b922e26344cd85ff0bfa3dc45ca4d7d96da274c5cc4d738fc62272217c73b085d35962238bd10d260b0c42d4d61903222726adc119160e1cf42db8aff16022a7457d8627048611d441d4d559f5226da488c4750486044c1c88d9121d624443cc92329a8328548754d2795462a945558aad00e62a7a5c1caab093a2aa25bcc2430f8e266c44b8bff12861aec78386bf0f2e1e640bd89d116222a1c1c88ded021e1ad41f3810b178d2376ab1862716f22d1230acb61046e419ca7088dd2d950dee089839106f500e601c861486df00e41b7405b80b62e0a4a7c05b129d343e01c805b2b6d340e02d8fc499e7016c01c95729163016c01c88b0991b00e402d8c8c87af00e41eb41f98072016c0fc4ce98072016c6f44cdb80b638fa65bc03900b6492a2a0c05b00721502634c03900b659ca21fc05b007210fa620c05b00725eda619c0391ac128fe02d8a3e907b00e402d883c985f016c01c973c856b00e415a48b580b622d21b5c03900b60daa613c05b1ae5309601c805b2ae12f0e02d8bc2983b00e47674c1b80725b225fec03900b6465a5e3c03900b632da0fdc03900b607ea5e2c03900b6497a4b4c03900b625a2023c05b0072011a5cec03900b64a224b8c05b007225c223ec03900b611f25cbc03900b6443a5cac05b2949050e01c805b0285216e02d885a971b00e402d8b94970b016cb6e4b8180723672407c05b101d29d602d903e8e53016c3944a7180724932536c03927a929a602d80392a41299602d80392ae9186e02d80390c35298e01c94d694c300e46da482380b600e44114a5d80b600e4a744a5b80b600e46cc495780b600e44ab4a598072016c7ee4a57807247e252ac03900b63952528c05b00724d72526c05b1cdd291602d93529483016c9a74a3d8072016c73c4a3580724cca518c05b00722e32516c039207128ae02d8039223128a601c927a944b00e402d8a62944300e402d8a5a8f8700e43e1498580b600e44c2466580b6199250ec05b22d9286602d91b6942b016c52b493f80b624fa508c0392185283601c904e9413016c8c44a058072431a500c05b007242924fec03900b6450a4fcc05b00723f9a4f8c03900b644c2498c039126126b601c8f8c934300e47f249618072016c7e447f38072)) (q (ReplayFast.packedGroup 6 0x2c8c01a8b471626111c5528393058e25d40f18b310b6e277c06a8f5d021220e21d3cc3716022c8c1b383a7162628bc2238a1b27c50e9e5eb83d119162c040f18b2301121fec59885b70c264cf492a92130f9639143de83a710790b1e01a87a1168d03d601a8b471cfa2d2201acb010a822d1401a8295167e03d45a08d0916460b1c55f92031ac635f42db8b43162619f468b42c78a8234245918b45052a2cfc3068aa501ea2d043d68b430dba0b1c1d995d1111a2c4c5448baf105f0e5c41747ad81da15045a483c3065a183455280f5168234245918b45052a2cfc4e98b1321ca0e5ca578a888a830a5459f87ad0c1a1d747868a5313d61502529c75d0c1a2e622a0c541166127ae14a8b3f24062c022a0c0f516822c8c58991ad169100d614a8b3f01ea2d045808b490a82272c9018b231afa2cc45898035235a2d124cac7451e2500d607a8b41052a2cfc580854113962c8c6be8b13088e480c2db8b310fae2f34544860d154a358c5a1867d006a131446c4541852a2cfc58087d70c1a2a9407a8b41157e084c2a08b45132a22345d78a5315120e5c6848b23105e27ac5894d09852a272c59f4a5381ea2d0435895d12c022c8c36e8b1321962d0a4cacb490a822d14076832d0c1a2a9407a8b4104262c041de8295167e2f541ab839701aa274c7e98a888a8303b4306875d01b510c63e98d632db62f3488342c78c1a2a9407a8b4104260ecc20286dd16262c8cae88a89072e593c6f942958c8618340768007052a2d1445a8b230c8618342188a890bca0b1a218cb0101ea2d0414a8b49168a1dec5a1860d154a19f407688b51646190c4ea89bb2e7e2c4c5988f93009611d46568a2b0a82261c46b91351b4223a46cf89f9147e10c214ac60d0eba3c3407a8b41169212745a188b51646269c58985490c1a28bc07a8b4116921c5c45a8b230c862a944ea80ed052a2cc47c98f29132a1d0c8998def1432248cbb08818852b03d45a087170c1a2a9414a8a890ff2294a539c743128d294e025854911b22494256846b2f8237ba45ac8b515ae03d45a085810c8618345528b4914a62cc42db8f931c022d146848717157e4be485a8e19174e148415a8a729c03294c59886431f2616042db8b49116a2b5c07a8b411c022afc5d38b0115120ad4b008ec71b7538065298b310c863e4c2c085b7116a2b5c3068aa501ea2d043bd8b4304863a0c7588b1294a7294c5804d099692160430680f516822d145cc92db1625294e5a480f5168234245a2849d25b6294a684c8b50b022b5c30680f51d761f5436097770ef6567a529cb130ede2d0a45ac6430b0222d45a48d09151203d45a0860d154a2c047008ebb0b2a2c4c5a1844714a62afc8838207183e24f45d78c53131e52142c74e019692183407a8b41168a002cacc849d0f6a2c4c3718b429a13183407a8b410bb2284c3d98061168612745a286f50faa342245ac3670c862cc47c98e01162603d45a084470b0227545a48ba5116a56645a1877b157d367647f8bff1b39380607a8b411c022d0c5a4849d168a3ac637a8bf51601380637185810f62183407a8b010faa12ccbe44841809a202440e43a9a51a0ea475b47ad99661f5c580460d90822c8c30687ad19662cfa3d6ceb10dca2d0c4208b230c1a5a8c58987ad0c8632147008b309d631ec4306cf4b169221045918eff16861b943068b3f18762c02306c84116463bfc5a186e50c1a26444958b450c863ac463d97489dff2d1407a849d16813ac63cf8b131d623322753c5cb251a285c3074e0181ea2d0459f96fb1689210607a8b4110822a247008b3f1dfe3c845898c9b1d961b045a18ea716893bfe77f8b451e971f545804eff90822a2477f962716253a9e7538b309c03210454495cf168a17ac07a8b41169212749278b4290832d244208abf1eaa2c4c66485d51662179c59f80f516823e4c7a58b430ef638045a24f4b81ea2d0424e8f4a9eab3bfc7a5c7ad16893d1e99487c89dff03d4aa98b40908303d45a080e51dfe2c4c745884116913bfe5a488411b063be4598484191fe263430687adacb22c02306c0f5168210f689b8b44850f249442040f59e8e2c0407a8287087a128e7b786f100c2015caf1443d9e8e2c043eb8b3f1e96188c31087ad164603d41438f6f16261f545a2854901da2d244ea8aa5145e26545fe8819128e26344c789871322239447f8e61182a24ac328843d0c1a072444e83c7039a06045448ee31dfe2b5a21ec5490e3a10f422184a2932b3e544ca91da9e973d1c58087d7167e03d41438f6f162603b43ea8b45169237bc492892319160f443de8f71077a2b5c1ae822b001631fc8058b42850f3d1c58087ad0faa0a1c25986ef13e72f94192c22b1ece4dc2143cf4716021f5c7c98b310f5a2c8c59f87d5168a2d2458983251bde1b5c4f940f581da3d1c58087d70f5a2c8c59f8b49157e38cc86d898d130e24244cc88ff01ea2cc47c985b71b0643146658e4512f249545d08b8481eb3d5455f80ed1e9603d45a487ad1c6626344458b2300c22dc4544828715ad03d67aa8f4716022d2407687d70f5a2afc719898d1116436c4cc832d07862c8c3ea8b45168603d439e86a70f8e081c03096632e9d3d567a38b010faa1bc478647ad9e8e2c043ea8f550de203b43d680db157d1eb67a38b010fae2cfc3ea89971eaa1b5c19287ad0b06) (ReplayFast.packedGroup 6 0x185471d85eb0bb2501405b8b3d0c762d6c58f8b2f006a01d45d2846b16c24b7400c4e3b8f6e185405b8e3b0ba2514c11b97429c7718ec5ad8b1f016e2cbc57187b715622a546188acb025e00d45868ebd1202354c8388f2f0ef61f545b091ff15f11ede58f80b70c762d6c3db8035161a596400cc01916c91ede3db963116191ede30a863b016e2cbc58f8b5b16c219f401a856f0f6e174459e94e1046e2c3474296592b651ede5868f972cb22d9230ac6150f6e493c558401980322cba3dbce3b04d6185458680ed067a3e9c6c287b69c772d245658615016e1dec5b28b1f165e18ec5ad95a5003300647d44615963e38ec558950316ca18545864e3b84d618ec3d987b521b21c02521c745047e37b2335ca05128d185692787b30fae3e5a05bc6151ece02da30acb1f0c2a3da405b461594862b8c31d8b5b0cd62d8433e8615152a2cf477e8ab11c762442521cfd714862d4a7ebc0b71fae2cf47b4c5cb1ed13f5e31d8b5b0cd62d8433e80b70c2a2a544f685a30c3a3f5c2f08b1f29c232b458696591562012c51588d71b3e28fc4cd8cdf07be0e0c08485b3121a25146898239070119161ef86449faf02dc7b4ce9b16193d9e4dd8b0c9dfb591405b46b198b21ac26a3ca570d2d1ac640c951e8cd702dc36e9642816f1ac433580b711a31b9463d40b7961a19ac3588d4718f602dc9ce86c7070102de31d86150d6219ac6a38ef50b962a5402a80b7163e07ac7978b5b0b7a17040e18fd32df2041c468801704c64e82468cab1009652fc7be8239086a23447b34ef580aa02dc0f585cb1dea04cc0f38efd1ed23f4ebb2837e9ed3172c0998efd0b7a3e2ca5d96f9002e041c7be845728164dc403f82cf08193bf69ce90b10701351e31d866b0d62185402a80b703d62c7c7978ab10b962a54571943b17b611ac77e4bdb8b7a17040e18f68816f2f6c05b466b8cd6290e4e58b0c8cd72cf43588615152a2d4c6a38ab1161a326c9b680571f9a2b8c0898ae30dca03b49288ccb1486266c23588970cd53f3637292429a8f351c5864fc9a99a3fd26a3c6b1167a351c5b2873b04d62d4c31d80350c723f2457189a7163e3f34bca8f5f08d604246d8924113ae53fc04d8fd189ca4e3ca1f4fcd97fe249c90f4fc9967a00d42ba826b0c2a50141b397429f67112c34b4d4796ca2d4c35889a7163e25ee01a920d133e24ac90f46b196ca185454a863b16b627b45b090670cfa00d46a38ab10d622cf4b6a897b1336090411e89431f651ac658689cb0c761ac4b9585e1161a18546a3805515622d6c5b28b610cfa419c5a9963d1336250c5ef8df11a0a11ac571823917ce16f43d98133282e18fc2948ed5146628dc1af9411020d1ac65b08b650c76126c3584fb3aa4e3bcc67486569f33152c03688f69a8f18ec5b28b6126da2c7c358d77903d62d4c25c900a8c2b1794358826b2c4e38e4bcf8b1f0dee351c571861516a65cec565832b0c762d6c5b0867d20ce2d944f680352c7a266c4ce8939128621f473095f12dce3c1c516925911060c326a3c6b12f3e2d8471c86f71fb6589c2f286150fc23f0c766902f236a2dca30ac6b12f3e38e437b96270c760b3430a46b18d622c3241ac533070a071405946b18d62179431d8e9b106a284c20497c8906b1ac44e585e51d363f6c31d941701fe43b44eb8d471da91ac6558863b16b62b8c41a8b6104862c343588fdb16a61f545b28d05128a2674b1e483594962c347ed8fa715f118ee5868f990c7620d45b08fc91f662fd47e14fc99f92272c5974fc9906a5d4c37490670c762c7c5b08e2b15623e64a708237167a531c4868bff128a266c3e886bf07be08e4121838115c520d636b9753106a3e6459e863b163e00d45b28fa91f8b249c4918bff07a23cd4bae920c9f873fec5b24fb39f3218ec37486d7263e2d927cccf990dd2590a7ccc63b163e2d947cc8f9b1f2e1b5c7d98061152a2d4c59788b51f522c344938c9b094623fc85e8aca9f2f3e5c5a94fb38dae01845b2863b163e2ac47cd8b531e5e2a540258fb31cc2354c9e284af08d610d47f7800f0e764d827d9cb651f3618ec58f89291f532d4c8168dee9f37480c5864ec39d86162a7cccb0d13962d9431d8b1f16a632047cbcb61205a402a461c5cb28c64e2c774845b26f118ee31d85d51f1a2c3231dc63b1f2e2b8c59e86ef14be2a540898b0d12de2d4c04b8bff1336494466f463b918618ea7cbc63b161a3e3e3be9683228d18ee59e86ef14be2a54586877d12de265c8338b53280a2cbc3e3899b133e46cc495863a9f1b491c7b5914685f30be4b77426783fe099a7b4c01d2b2e569a21bc43708213d9e5588acb28ba0e5c1404f5588723c327a5c7352bb53c8603f937103360d7a623c447188e425a789c875128d3c3606f80e71ae53bfe85b87129d8f25a43d34eb19d7e524c39e97a89c03123477b412381fa048a684c0d526a90dc61cc837094a7014c8ae916293d7205444249d3906220722a8c4890ab213421b8c21306e10a6e0298551002e095c14d807f08ba134c28185989073049c7b2455180a6154403f827508a60a6c12994f92e6d0a6e14d82cf0539154622e855109a51eb609585b716620424b018b470f4225d45eb85af0c26542c58043a79602078c5a48035168e2c8c163897712ea30dc1d38ad7007e2c4c51784470a82174c054816e8a83))) (q (q (ReplayFast.packedGroup 6 0x2b6cbe18ad485b716044cd899917fe322c17b8ff0816f003c01a86192c4e1bec3da85d515022b3c6cb8afe815f297c057875d2cb202dcb2c85810f3e2a045678ab70ef6584c2db8f930a322bfa05bc689001e160401a856f0c325c0c4e288fb11fe22fc4c6882c815f02bc3f08f1e815f297c37d800f0b023e342ea8f93015e16dc8dd40af8936160414394c1015e02da143cbe5187a117c9b840b794f62af45598d4312124972057c689015e29f456a83d71a860a1c6d540af8d1202bc07280e7150e0f5c6a18dab1e76391449287431262192a057c0af150e15b415a8db6815f0cac5d3838d200a2744680892713363a441e4805d9c8a306a007c581001e02bc377851b1582297c5458bb900ba2b64195838d16063e347b789371f263ed405b8bd724b90176057800f00ba451c52f8b4f12b60b6c3f0451b815e003c377805d0b022e644ad822b17ca1f847a7937085b75a0c45c40af80ba4fdc01a805d169e2d2c4ec80af1f2612aa057c05d0bda003a02ecb032f7e003e58182db0faa003c36082db0b0202bc5c38b4b162a2ccc7c9805d0dba3ff2057cb030efa0b6a02ec05d1699003e01a80af001e2d3a057cb03015e2b042c08a8b162a27643ae877d0ef659645a58b87169a2a9c01a867d009615bc9008ead1ad623ec480820b0e42354c931802f01da100653688f0815f00d458182db0ade1df405742db969e003c01a40af95162c54b2c979a80bb2ccc7c98ba4801f2c0c2b78b150b0202bc007898d11fe21ac74a805d15162e749008be118fe1b5c92d85850c9217c406a84350c1a128c3548ad923162a9c103839108d6012c1af8285095a0ef43b08d4501d90176057800f131a2c5416d805d0de21b5c5538b4d093e1a7216dc56f05b62c52057c56f162a02bc16dcea1169502be057805d0de2490202ec56f162a27640308b331f261a7413b8b4d259a483491e8e450e763fbc2358f7500ba24244a388f91d9d02be2b78bb90b1223fc4c682da801f1ee438b8b4b0e2a1ef41de856f0eba2c542c09619154e02bc54588b90c921b5c63f800f0be2002c21a918b06be11ac06a8ec2815f1ee438b8b4b0e2a1ef41de8581015e176434e8b4d0dae003cae9970510de11649ee40af962a1ed463f8fbb006a15bc5a6875d1d7e2764057862b0a3624044c7899d24b64b942c287b90f7a1f2438f818b127a1004ac4832f0d0a214a28dc0350ade146c53585888a372d343788aa70eba3afc4a2917b1cc2448c01a856f015e18ac4ec851b13321f24200858514d723fc53544018de22a9c4ec843908863c34560849f131a1ef40c5893d0801146e2b78c37191623e497285850f7a10e40c58811113a1fac6a4851a815f1bc4553803513b21f1c4cd8999133a23fc4a1849f015e398492d92e50b0a5db456091231ea922e65458b4d006a1d7475f8b9d228e3e3437788b9126e3e4c0d38e1b15820ef45f248b98b4600d40308f6b11722f62306cb150eba312c55386f116e25d8c45c860c98971d741358c4b18a7002c63f4c4b96062e7659f8b15117315bc7508b4b169a2a2c4ec875d1d7e01cc5998a6b11fe22e42c48bb909462a9c15d849f15b2002c3da4a6b969a1d7475f89d9131a266c3dc87bd2012303c3e4871f14cf03b449ec3c713f122e64ad8aa718962c543608a8b0ade23fc15d858915b22ee43d988b90f6118ee4cd899d11fe250c73084c5a2f6448c5e244b78c32342c7b84237a15e2a7a05bc8fb110e401a00cc019016e1bd4b2140b7803202dc597863b16b62d9411b84b716a617b45b0963d0972131401a899b1732517449c8fb7183d17b63b787e12129131600c8ef9046d12de00c82370baa569211bcb3d016e514c5b28019165e18ec5ad8035046e2c3425b86fb16da2d4cbd98b6111fa2b8c3db979524ba11ac54a8f090bda13143e347b792122ffc61b899b1b7616242208b9c898b266c6ce899e896f02dc00c8b99287507a611c8cb880eb266447c899b11fe16240c185fe803302dc31d8b5b163e00d425b8075003252bc586407580ea13143db8a2f096e2c7c05b8b2f0c762d6c3bd8b6121761f543e98b5303d240b45d28b3c898b2b2c03a84b70c762d6c3db8a2f28ba131449e85d9025640645b9902f070a561c7df493d8c7602dc597812f163e2d6c59e8237174a291c5b0846b25b9131631d8b5b163e2ac45178075096e02dc59780350ade04bc4f68b65003217ac2628a13167a24f48b3869725065ed43408f0d0b1623ec5868bd703c64aac4db493d8ade24d4629893c898b12dc31d8b5b016e2c7c01a9667003112de05b8b2f006a15bc03a863b163e2d6c54a84b715965e4c07288fd16c2315457c44b7963e02dc01a863b16b612dc3bd80191f3613141038075096e23f4558863b0d5e2c7c05b8b2f152a00d42b7812f16b627b459e82370b26275c11880d506b601e42c58ec31a2e4a5c47d890108da1a0405d88bf175e1fac53588e714cd131603a84b711fa2ac431d877b16b602dc58f803500322cbc54a856f025e0d741b09433258603540cc955504c60e0c2c58ec307be23ec23583d1206e473225bc075016e2cbc01a856f0c7604bc5ad8b610cfa13144a08ddd096e50cc11c8d052c8a2d9225bc0b716c218ec5ad867d096d377605b8b6100ea18ec5ad867d220e12de10384b698a72f5c6298ddd136d185675e8b2e80eb) (ReplayFast.packedGroup 6 0x160400d800117ea1b7401a86190dea59643ea835d06c229241de80d50f7a5a344c64081801e22d44e2801b0eba003c2b7861901da02041e888bf0f961f1c7228f390bfa17fc28e81750762251c42a8429147a1a143f3408191f6261c3de94ad077a572a019c3d1117e1f2c3e38e450bfa17fc0d6851d1079006e000800f015e3e4c019808100360bdc0078001015e3e4c0198081003616042db87c721a23fac4c6899111fe24ac1828def0e7a2c6452f9790803716042db803506ce43a4ab1801b09360f5c7228feb131a261c47f8bff12f20c1485e92552daa11f21ebc99b133223fc6458305226e0f5a17bc581015e16dc01980ed000e1bc49664081800200cc920825b19361f841c086e504b659fc9cf4033800200cc47e80af0102266c4cc88ff19161ef41de835f01aa4f32040c0af0b022e6401980011f26003c04087cb0f8e0f7c39d8383070252ac13094f9006a18e4272848f0a7214ecb968f6c81031f2c2c985f107be31fc0678382806700040578f93001e160401a808117320bdca0e803307be2c6c4f28b5d023252dc5568b3927fe0e040a8852b220e012c5158239029a081c63542f78b023e4c4cd89992d1a322ca424033a83a1f1c1ef873d07062c6459b8109006637ba040d637006a02bc7c9800f2ac6006cb13967b2362003cab185810b6e00d47c98001283a36ac1ef8383021243143db8ea880375cac040801b174a58fa057c001001e160405782f7006a18640058ef901da58dcb95808100364c5c3e5972d07c60f94805864b204620644f294b716ae073444e8723256d002e5cc800b145e1ed43d987010fc2100c3249107045a1a7c35085199dd256ac3da8e01273e18fc226c3810b7a16a436242f7800202bc007858111fa284c2f682f7006a314c0408dd1217d0bde28c800e81a32ae40728a82815f4904000800f1df202bc3dc87bd058a034447e80350c320bdc58c8b1b15722a0c39e8cc321790bde00780350c3215bc17b89e516ba52dc18288fb186e23fc1e88925143a4c5c72292c110310bde6f7892711fe402cbc840d18002003c50981190bb244dc7b58b1701a2402c5aa40af932224ac0578a13023217647b5972b097237ba057c9911256263447f8035060a413430c90bd1bde2ae2000c00f000222d2054c4350151000600780011332322c3dc86190ade23e42fe84ef0f7a0b142ff8185133e24ac05786890c1a00b420e806d11960bdc226460d8002266c47f90c88003003c30c856f015e18340008585086a58b4a3d4001801e0004057860d0ade1a74435c7151b451a7630c8e450f8e1f2c2b787b9240a261c4c8851d117e24ac2ff81ad128e2f0434e8f710b1205de05f818302ed1a7635786190ade2b446f78a3c8c1b18642b788fb11fe22fc4c6851b83461ef217bcdef1059068e28280ec815f000400780350ade186405781a3137a2b4456d8add0a3619f495b88fb11fe3a4465687210e460f4445f89130f9639142ff81ad128d068e00786190ade068c4cd8999133e23fc64588f912561ee43de85fd0bfe13bc0c282c501323af44e48b19102a19f4459887d1f8e0cac1e641a3801e186405bcf7101d902be0078035015e000405b82f70345146e5688ebd15b50bdeb2c9240834702dc35786190ade02043e38e4503460bdcb7b8adf11f63cec51e42f78f7a1ee41628743226e402456d8ac31e763cfcb3041a38c3226344c888ff12565bdc6f789c909562c5a05bc619067a1dec04087cb034602dc4c8892b1bde3c0c56840b7a26e02da0d1c6190ade5bdc4f28adf11fe362a05bc7bd0f720b1458b89dd15b65cb460e4081933626644cf88ff191624acb7b8def010102be0078001116a02bc2b78619160a2bec75e88fb186e23fc45f8925131a17fc32587b90f7a068c1628e45138a28a2057c0351332322c3de87b9058a267c49588f9133623fc2b786190bfa17fc277818501323af457d4099962e27746f7894e8003003c17b80350c32026405b80011ee62bfc58389c5149a2c12000c2f7001e02bcbdf8000816f003c05782f700021df405b437b81ca07e205bc099001e00d430c8a5f2cf23dca04cc00f015e0bdc00086f500c202642ea8f8d159e175404c8f8d015e003c17b80350c3203b47b981d3160e0ccc4cd8a81153a225c5d44099801e02bc17b800101323aec5824099801e02bc17b85d5000202649238b068133003c05782f70132175400080350c3215bc33e80b7067a3a6c1bd89c515022a746c58e8911fe3ee42c48a7101c620421bdc00f015e0bdc00085d51d362b3a05bc67d001e02bc17b8001006a3aec05b8ab68133000437a806080bb19f41e48acf153a0cac1c58213121e30ca000c581006a18643cf9147173251d4874832b000204f408c8b830716017424e873d048638644ee8e1b0f8e37b438f871d0796267c1f383e91a0626b487a405d93c20dea000d475065618642b7967b2d9a03946c0964100020264ad68d0111f630dc34682c307960f44492805d16ad0bde057858105ee2e6492042f7815e1dec92040b78ade2a04b5e8ace815f02bc00780ed21b6266405b82f70a33186445a42f78baa0b6c98e8f7285b717b4a3d40b7801e02bc719898d11fe160486d8999124a242419e86fb1f263dc4aab958d248a2b52057d627015e1bec0078035016e59646fa82db0c3203b47bc8f7115be)) (q (ReplayFast.packedGroup 6 0xe8448b898d13361ffc2fe87bd247a0eac5ca43a1806a23fc5ff925b210203542c989d6814f000401981a7060a480ca5781790b0200d42db80a7131a23fc04c93e3088e2c6c58883298c4e12aa053c7bd0f720ef438b8a9116362ce42238d170c4e161433e87b711f6029c51e41a7806a069c582856f02f20c1457d8ea116110aee1d0923c84bf02f41bb41a780660aec12f963700025d64bd681a70ba200d42b780ed03a62b3c19990b9186e322c43587b8834f00d415d825f0dae069a12fc033060a16040bc9637000200d412f8119059a356c5688add00e62b5215dc30502f2000415d975902320b342958034857716040bc83290dae5d8c01a85b715fe1b5c15d8627259a24241c5ccf50f950ca60bc8b090b0200d4019830502f258dc883822d0c92000454e8a8115f62c1c4e290930a5617443da863b0d3e1f243e383df0c26113215dc033186e581a12fc0350ade00cc18281792c6e0cf454e8a8115f62b3c58389c521262c2402582bb12bd069e2b792cd03a65eaa0bcc0011ac600d42b78179108a1df437485d1259a10bc8f941798b0200cc0008d63006a15bc3e98bcd1d960c1419481a70f623a6c90183d702f21c5412f8917131a266c3de83bd07160d7c214823106b90e2e03e831f207a0e2c1ef8e73283110a61de87d32aaa03b40f0819b0a0a105c3098789239d0f5e3e98bcd1d96358c21441a78652000401987d3179a3b2c6b1858107ae17440d384298862099c1c284b5019d069e0008d630ba200d42b787d3179a3b2c18281a687af145c000432981421d4405080a5006600046b180350fa62f34765830506523a6c901831907161e4438a8179086253fc09b93ec871719bc2b0961e865300043e98c970142029400080330fa62f3476585810652591c09b80ce8653000418287d30b022f345828afb088e4f8c47d8bd723e1097e01a856f060a160449c88ff17fe348c2c485852102247c34584470e460364071887d15a20cd45cb41a783a6439a0bcc56f0b021ee4ad6898d127223fc5ff85852102247c2208449088e03640718a9f130a2c62068c19b0cf502160ec812702d9017600b855b0c6a536a019c00102f2069c01987d31d9600d402e8085151a3ec4554408580ba00d42b7803300021f4c76581a702f20c142c08feb131a24e447f8237010a2a0c6c18fcf2406423a042c2132155017601a856f006600043e98ecb0eba069c0bc83050c8626e45618ab914f62a5c223804b0b0a240447f8d53131a41c43dc87bd09e61c8c93188f312260f1c076403382f20c140d3803500662c6c0688b170e2e56b2019c0350ade0ca40d3805d06ce05e418280010c86097cb4880851d421f5c90187b3151a56d45f585370065097e2b7825e810b5a440428ea1131a2a3447f8d808653069c02e817911fa00d4b3490e901ca414c92d41a782f20c1400085eb179a1f4c08c82cd034e493c01a972b2ac601cc42141a7860a00045e687d3059a05e4be4405d800201743eb8bcd000201743eb8179034e0ca464d966928ea43a4072838d0656469a194c1a702f2511c2c09775060a2ae412fcac71d422b0a0d3c05d02f20c140008f2d034e400cb668a96834f05e402e830500023cb401a856f060a1d74076886d034e38cc3de87b913722b0c55c8a7b152e0f1c1e28721088e012c40a95bf2426221434688692389069e43680ed060a26340d3888b112e21f439d8a23149e08e43598eb92f11069e4c6898711160f445c58a2280bb00040d387d300ba1ecc2e883d70069017600081a70fa61d7455b8179060a17ac86e89cf160e2c1401a867d0ade01743de8afb131a111cb9241a7860a00040bc8ab7034e0b342f580ed288e436c4cc924f11ba3dca0d3cb09060a02144c688ff211d05e600081790ba23dac0bc80010ba231fc18281790002174442282cd085230b20d1c56f122e266c0d14179885200d42b783050b020004194825f02f221142f581a70c4e05ec4848bff191623e44cd851a834f05e400088450bd616041828429006a0ca412f8abd15aa2c445518b37150e0cac121889282f316041828429006a0ca412f81a702f10ca60008e2b2d2a0f5a0d3c429060a160412f81a682f30c140008aa315fe1f5c5e68abd15aa0e2c59b858102f22de20d3c035060a189c0d381191ba5069e1828a2f006a00042f383290e7a069c03986570bda2bec0848e64865300042c08add15560cac1948b068bcf183455c4429806a0c1421486d70dd2179c2f88ab9157a2b1c306c073158917c621486e92b7603b22f6ca87150601cc54745e788521bc437483050002160490182cd2f2e5ca2214c0012ea610a455b800118a217442eccf6b288d10a600097532bae00d4182842912b61f4c5848e8d0a572bec57f8073160d10a6bcb93b68067360c01988fa84bf1b5c12f43058002585c18243d7956e2a0457f8dbf159d0c1600096030b0200042f3830507ae2adc00085e707ae511c201d24f28d90f5e2c080010bce0c143eb8b6d288e278c874430599922e6217bc17101d202be3f7882a813300b4014858c810322fc3ff401ba54e1612007ce0d1bdd000600d80812cb24904007801b000202045fa86dd006a18642b786f52cb21f543be972d0c9607249f480af04ce0e041ef87cb1336266403a88ff191623e4ae685850f721ef42fe84ed0d160b1404c40af801e) (q (ReplayFast.packedGroup 6 0x25d44bf8cd119160f444958e9123463ce472289f085c70b8c46ec3bd10df323c16342e3853600d45a380a9154a0e4c56b8b01073a2a241af835d266a43b406a822519f62c8c437845905c64f3449d82c685c7481c095913b20324e747be85c481530a6c1718b2311ba2d0411582c712ee30dc64587bd0f720ef438a93f101521aaa497c9af06b9237601a8b470f4225dc6458b010f721c5c5a287210e462cfc01a82e316462d1c3d08977191625fc495897507a225f44a28c3719ba0a6c4ea87bd077a22e4345844716260114544839515ae4eb45a18df719aa0c14358951b185d22e62c2858f01aa575482d42e3806a0a6c5a382e315ae0e5467c8a8885c722e4589829b04d600d459f8b4713aa23745a287a112ee25f46458e6116022bb404f88e922d613a440a888505c6247e72f8b4085c7152438b8a271b4a0b8c18648dd8536346c46e8b4091730a6c01a8b4710d62a241ca8ad72c2a2d0445c8b4511bb2bb401a8b3f168e27543d0897712fa25d4645894507a223a48d18f39275a2d0c465c67d19aa30ba45cc035168e0a6cb0a8e7d168121ae02285e314a6557a14dc86b157d048e2f18123053620e60eb8838916b1a541a4c3490f75224e2ef8bc890f30bac35f486b806a2d1c8bf8aec90870c849bd47efa4a6207219ad151066a0dd23e9cd4f007d1ec60c595888f3f1bcc991478983de3c92385c7ef109d1bde01a8b470ada396c01a8b4713aa26241618691129d1b7634287ea8d9f00d43d28b468d671a442c2403988821a3c01c88548d531c5c66e8c8b186e081c3dd91d3077a03541a78365157d14963d2897512f25d546b0416186561e944ba8b8f07a2485c4bb8c4f1916243c6668f3f06ee378c5439755230a24fc03540b58db2347438a95e127ae4c8c2f085e30d5202d41ef86dc816b058435486d91a3a149488286b30e564c8c2f185e127ae578438a87db0169058636c8d1d0e561184b62870b02c102d69b3969b016a065c36e841103a51aa629286d91a3a1c24b7241618a4a1b6423086a9090a058414486ce8dbb3e4c938908b0bd51ace0cc806f0169149636c84611a3a1acca9781010d3905869eb84610db234740b096c50a4a57e2359c6d908c259943548efb0db242b468e469fabba026c34ece4d06bd10ce36c848b0266041c22a9681086519be1ef83ef07da1f2439d93568443088436d90788cbb25fc4958305213620f231dccd1060a19722f8c32109f2027a0a4c14914b9179633e8d1305da3c92202c239270d05ee5718acf02f6272c2f8417b8c7617c42028add28de05ec56889bb159d05ee56c863b0be2101456e946f15b605ec54c85e514fa26f43378ad52e7e2b3a337c04b0cfa11d430e8a2b195a24d446b91351b42367c51f899b1d22337c4fc80ec8c7718ec56f86e917ea2b3a31dc4050be2265c568863b15aa2b7403980348c772b3c2f884050cde1ba456f899715a22b744e58ad927be402a202c4050032000456985dd23ce2b3a202cae3080a2b640008ad30c762b6c38b86b3134e2b4231dc00115a62b3c36b8f5902f64902202cadf02f62b8c0008ad30ef61014920417b8d3e2b8c31d8ad902f62b6c38b869d15a21ace28880348d3b00049b68ad282f70004569817b0dca1a74ba58ad08d3b05ec31d8ad90d3a2b54bd08def1f8a00d234fcadf2cb22b3a34ec17b0dca19be63d85f08c7705ec372801900022b4c61d8ace8c1b10ec349417b8be205ec56c85dd138e3daca3a417b959e18ec32185f10bca5964306936d15be5e8456a8ad1200205ea31dd77d0c1b17c463d86f70de251d22f2c5f10bca183431d8acf0faa19bc378924f28e919be3378ab3159e18343ea94468cdf18ec2f88edf0cde292c09d86f528e919be2f88edf15b603fc31d85e50dee493c56f8add0cfa167421a8e8f15c518ee71c85f08c1b3f6c2f8cad300022b8a2f6c927131a266c74886470f721ef44d084f3148917ae5b38ae32e122a522f3c4f5129d176648b898d125d14de43c8a2c8a5708ac63b80d50b161e5c2db86bb103e08e4a19451b8ab615843ec953926e231840dc81e101664c22218c5cf0861131638f8cc70f7511361ce907c8863122c36f8daf2bf6041c2e0442f95122bb41ca80f907c20ccc0878cb68853024c44243d78dd611842ed85630742134c11480548743176c9959108860b25fc495897507a25a2214ac5610ab64e7c81e41a7864254c20d1c975171e0f444bb8a4f047603120a8c1a316060a540d1800115fa069c2e58aff1f2617945408afb160e2c0c19e879f0aea25540a88d991a6a438c4848bff0396436c4cd8e451079069e18281a3034d0c160d196ec834f09cc07641a382f217740d185d928d9068eb6d817980022bf2053c5d11c222c82019c6270cfa2f4c5eb88bf1456545ca938e6d0bfa11dc73f400182f20c140008581034e52bc3eb9203014e256c5f08d27006a16dc019898d131e261c47f8bff128639841e880990346189c4db923d19ee05ea0d1cb39166e2c44543873d098900ce01981a700021f5c0538be1006a256ca57920302f20c1469387bd0f720ef4162835d045a279c0f0807f09d2068c59c8b3716222744543873d0c76303c53387c883470ef401980350c4e068c47f86ac814f069c05380330002480c59a856d295e05e45ab8305162e27743eb833d006a14dc0398b551936) (ReplayFast.packedGroup 6 0xc7c3ec8563066e021c2e7867903c2076c03f801709c2121c29c4337806a2d1c5a480a90f4625d40d48b4506ce00fc544856306422a945c7897d128a25dc3ec89d51662288c3c586df0dd62d0c5a089ff066d288e01a8b47169202a4509c7151c2d278e01a8b4716920fa43e581b301521e8c4ba8b8f1fea2bb24afc1e11e8506a657681a915ae00d45a38b4901521e8c4ba8b8f07a225dc64589d507c20ccc660923f0f590e9e06a8f5c83532bb401a8b47169202a41d38b430f4625fc66b897507a2257c3e487cb0e76278c3188b31123e2c4c5098ee520322a94544804b0351284e1f6939f273a3d8c6d8837f206d278e5a48035168e0e9c5a1895f01521e8c4ba83d113c625dc64589d50f59278e0548cc113363344367495f806a2d1c05489d507be0f94a5d83830f4625dc4ba8c8b07a21eb42878bb5002e04cc59843a7969200d45a380a90c8627543d18c2b0e7a25dc4ba858719160f440da83a715ae2bb41f187ad015200d45a387a312ea0f444be89450c5e257a1d3c035074e2d1a4e7d70b03a126167498c05221618dc996491f8b46190c0548035168e247c5a189cf130a2bb45a287a3185625f44ba83e3128a0f444af49cf8b9e0fb49cf808725bd261614a8381070640f4099807d0c4a26124e3c9651549261603d87510e5a4f94a0c84e105e6005a4afc0a9006a2d1c615873d07be0f943e38381104608e44b9491f8b9e122c5c485c1010e3f4ca5d442f95da2e3c1e88035168e10bc199921691bb00d45a380a90f4a33444ea85ed167d21be0548035168e23741ef804b006a2d1c05487a512fe335c4ba83d112fa32844bb88a7191621bc0d487ca91bb0e041c1823902124e1c66c820701aa376c1b2486f809600d45a385730ae21e6c05489d507be33043e48aed0f5a46ac8af881d14c61fac7c281ef0899203601a8b470152077c3d2897507a225f44a2880d0f2e16dc703812b203208e476683df0f96184c2e2939108d61af45a1480d806a2d1c05481df16461e944bb8c3711ba572a229d13b0bae121c5b942dfa67a49543d641df815200d45a381df1512376c87641df954a114c589880d040e077c9b8835f01aa247a0efc035168e02a40ef8b3f154a114c589804b101a081c600886f0f4a25f46508f8505be25d41e8813d13aa13a46488307067a0ef415e82512b12244c2878f39128d21be3d2897f19ae4ed4648480d806a2d1c0548e1e88a700d45a380a90f4a25dc645880d006a2d1c05487a512ee322c7528035168e02a40ef8b3f0f4a25d41e8845303fe0e041ef939f19be1f2c5988613277d114e1ad813d03be3e2c04d845310de33ec1168f9f265e257c9cf825127064dcc0508e13070d257e2408cbe90df114c0ef813d04620b3c12884811ded09469cf840d03ce06dca7f41df9f162a940548035168e2374876835f06ba2a2402a80d5040e077ca088cfb00fe026c9f68b41059e21bc48f8b1308a638a45a2829528325c74128903c923f00d432d8b4690df00d45a380a90bb61e8c589897f00964e1c66b823918b605520efc2071512190c0548035168e275427481df0bb621bc589804b1b8e25f44bf8ca119ae3e140aa93b502b20af40d281d10fea213a0efc607040e2a2401a8b470cb6334c58940a9806a2d1c14d80a903be2c8c580891f154a0e741c98a8915ae078c07f85df23da38bc70e835f05aa4bbc517937126563b542ae976e923f00d45a387a112ee322c3dc895f168a0a6c0ef8b2316021c5c48f495f853602a40ef8b23160200d45a387d9087a2a241ca839d15ae2a9414a8321013e1e841db89378e5a1e42295c09f0c0e0a543ec8bfb0ce214ac1fd930f1173327c76046a986b6166a295c09f0642103c9cf896d298510f60f185df07124dc487641df81520a6c01a8b4703be2b5c1ca839316022a2455281e3087a2d14a9993710ac222e221ec035168e077c56b839515120a6c580803f16261e844bb8cdd087a2d0422387170d521a6a21ec75d006a2d1c0ef8ad716020e54544829b07262a9421e8b432e02489c882443d806a2d1c0ef8ad7074f1e84576897507a2415a0efc58101520a6c01a8b4716020e9c5a0843d073a2a94b418b4312ca2d143d0873d12ee25f461b894503be14aa21ecb0101522a2421e89371277207c5178a1a926f2a242c085b7166210f45898b0101520a6c1d38b4115da2754163897712ea30dc64583d117ae4cf4972950f24aa1eb45a28295126e206486a889c926f00d4b438e451686184c36a8f611e96214221ec0a916020e9c5a08aed0b0227540af8d4f166216dc163897712ea30dc64583d117ae4cf492a843d168a1eb68ed8819143110f60f185810f5a556c7ae43a7960202a414d8035168e0e9c1ce843d168a0a5445ccaa5064202a43ec8035168e1e844bb8c8b076e1e44345c7150f710ede39d83b6887b00d473e8b46874f2c042c080a9053600d45a38a890d161e844bb8c8b087a1f641d3468b95122c04054829b006a2d1c40f804516622c4c171c44725cd03d6489953481530b8c5a0829b015200d45a38aa5073a0e4c56b893716461e844bb8cdd186e26bc45c84471626393c345844119161c84391897501ea2d1454489d515da23a444e8a6d03da55e42db9215240d24de01a8b4716822c045448b3f13aa03fc8768e2f13ae2bb49b881ff09d2381c7c987a112ee))))) (q (q (q (ReplayFast.packedGroup 6 0x172c4b0859d08ce10b41934883910647124ffc7d7003234dc5924037a12a1b8c3ea803692db142c4b649d59eda2c0a2d7c5752b4216ba4e3c50b09fa1c4a4d7c151156d25862e596b692bf261c3de494b81da2bda46ec385260e4a62457c9132575132650a8331099100d601a8b0084bf4bcc3dc40c18182097a004ccc10666031400489608d1f1e5c34789de901b121c00b40e9986e33742c2858f0f2e15cc074882b0fea0b0416286988e4b5b1c22546b58d6a16c232dc3310fd5151e10982e08843444440043cd84b63d8c7874035806a2d22179c6bb0d7e1a0c23d42c78cfa25dc66e8bd1042625f46a98c4f186e111c163804d0736521c6c78c8c858f19f44bb8cdd17a2083410a8d7f12fa354c61b8447095e13cc52d429b888e19f43d092c512ee08541068cf2806b00d414d41ed926219420efce450cb906a62a38d6e830f0f9c2104141858a22bc478894b079a01a40c5818903be1c92054c3c50bcd00d60d48b43169200d45a380a9030e1e944ba83d115ae050459f8aed1e764c5c82b8b4503522d0c5a48035168e02a40c387a512ea2e3c1e8897d128a25dc6458ad713aa23a44b58a2303d9077e2c7844724c106a63578b49030e27fc56b4187830e2d140a08b3f006a2d1c5a480a90f4625d41e8922112ee322c4ea83050f5a2bb20c3c1a906ce2d2419e8141006a4eb40ef880d11ba184c7c99215030e17e416385bc83532d2419e814103523e4c46e41a9968606a44af8b4483530d9c0c38b43169206a41ef83ed15da196c5a0896503be2034133910683532d240d4897507a22d0c0a08b3f262e0d9c0c3897d128a25dc6458035168e275480c8aed11d23ce45118b4112ca077c8838267014a0bcc4d7825092bf2d2401a8b4702822cfc4ea8c6915d902f605e87e6858f124c248826104c655fc9c941ed938e2d020c3cad702822cfc1c083df1c0e0b1c4ba83d10f96184c5768f3912fa25146a98a39168a4e7c9d8838512be2d0c0c38b490cb62d044e38141006a09ac0ef85bd0c9217e408384551c01061e2878a8915ae11ac2468487020e2c4c0f68187164619245a080310bc928e60a08381273e0f7c9d8875d058e25d41e887c90f963ac44afc4932735196e01a8b4702822cfc4ea80a90cb61e8c311862112ee25f44ba8c8b128a0f444748a22830f257c5a18141167e00d45a389d516922bb405481870f4625dc4be8975191625141e888e91e724c5cb43881914322d145118b41044a1cac355846328162c02511cc8b13c7468c617495f8d5e050401a8b4713c60f7c5a480a90f4a25d41e887c90f961cec7c98aed12be2b5c6d8939d160127fe4af8aec93c71abc5a48aed12be5be456b495f86660f840548035168e050459f89d523ee3c6c3d286230c4225d41e88b8f242e2ff44ab414182822c02437c97507a225f44a2886e923f0804837486f8e7a2ed423a8d3b0def1afc3428f248d9f11d440c927914b91ace2ef91ec846708cc760466f8fee466a32dc03519762d1a264c579121d10be38e92ca876f3fd4087810b0efd0996195921683d3158c375878a835302a436741418282061e14d8b4882af1c746b0414183522d145a480a9006a2d1c0c38ad7052a1e8c4bb8c8b02820c841db941904ca257ca994141806a2d1c5a480a9030e2b5c3d1897f19ae25d45eb83d112fa354c6508977191630dc0d48b45052a190c55281df101a2c8c544805503d22d0c2178b4102ae2cc42db8e6d267a543c3378b130dd6196c0a0962b13bd050606a814106be444c9b8846b27e6117c264465b8cb6206442581d102b2035451c835e8cdf012c23a81430cb71d2427587c882af2d240c38ad703be20342178b410c9207a45a18b2315122a9401a8b4701521e8c4bf8cd712ea0f4432189d5123e3ba4589910725321064025886f040e0424600977f0cb6055c11e80d924da1c2c0e8442f83d22d0c5a4818715ae077c4068a89154a00d45a380a90f4625d45eb897d128a25dc6458c3719ba44d4a8b866f123e10bc589466f964602a401a8b4713aa2cc42db8e6d0a83543c29241e99692061c56b81df164620345448aa5006a2d1c05487a312ea2f5c1e8897d194225dc6458c3719ba06a419e89d50d5e07a45a0842f1626247c59885b71cda4cf4a8797550a820b842928957234620f22a0c0a9006a2d1c4ea86f704161acc687867f176110be0ef8b23101a2a245528035168e111c4378e5a83d3061c56b8b49101a2a245528035168e02a43d1897507a206a45a286d5252a081c2178b1303d24e1a217c66f1f3e40f21b9c3ef2079061e5a480a9006a2d1c1d781870e762e2c57643378642103a0c3c1a9168a2d240548035168e190c3d1897712ea322c0c3826526f610ba132c3bd26e21eec2b087152831061e01a8b47169202a43d1897517ae0d9c0d48b450c8627541908319154a0cdc1b981871662278c544843d0a8216dc5a0826516863504945836a84cb1b54ae9826525c1278e09e842e86e706a45a28321066e28bc18c831f006a2d1c5a480a90f4625d43ec86430ab6158400b807f03b6482c217418783522d1418c80870b460cdc5898321154a0c1c01a8b47169202a43d1897f19ae25f465089e30c862754a6d8a891f0a012c2268239047e090c65b8b4306e6055c66c92e1030e2d040e88211109a385c29cc72112250cde0d48b450632) (ReplayFast.packedGroup 6 0x437181e5164a00dc59080ed1576001c86d825b133233141c041e592de054209dc033006e05440bd813b0032000459381e516da0ecc6be945083cb00cc00089cd164203b41f083331f262c94665899b133224e444b8bff1916229c86d88e922be48ec55d8811113a3fe43bd88c7150a3c4459585b31b82487438b84250f2e2e0422581ef0d3104ee0bd8137006e16dc076960300323e4c0008c791f8d00de0a885d51d36054401b813780320004916403382a200cc09b89bb0bc2079437d936d0276272c9ec805505b61dbc9b6815127b201542f087b3273e0ff49df84870a520d7c5f38a3714665044a40476f87020e0c099951926de18fc052852904ce28dca0542db82a204ec4dd86fb0bc2265c9ec967b00324db4076817b06660f8416d8b5d16aa2aac1c887699f9642e216dc0ed02f60f84199815113761bec09d899727b259ec00c936d05b62e0c39e976a85b703b40bd83e1066605444dd86fb0276272c4cb93d92cf64db45568b5704862ea444c8897128a266c68982db08d63b6209dd36d02a226ec37d85e102a23e34874813b2c1203b237dc76f02a107964d385e102a226ec0a88f8d2ac504de0198b110b9627240a88137162a5cfc58d801903ca2c64b95873d1ed62a7c34fc2030f8e266c4cc899d128639848bd81a9006a177647c8c8b01da45ac47488110f7a28b42ff83ad20562962101c619006907960198b1102a2080c63d973f0b96006458d80ed19021b940f28b17153e3bd4541871702f60e44201c33307c21fe485c427b8c422ff2101c13700662c440a88ab904061f5463d80ed04e636144ac420380663214588413780662c44901815080670544019813713962c5209bc9a702a226ec2f08136827752e40a8413782a234bc3d987d727ed00ce0a8813b006626ec9b685e11a5e269c00c8035026e04642018b82826f168c32181510bc234bc076936d134e1ecc00389bb0a1258140ff820328160d7403e83fd070604dca3b89c704f5100e00c861d01da15d4201873d0e8627845aa8717226e1fe44c38999117e337c28bc5ff13fa05d41d88a051c11100e6d596b11336266438b871f0e3a250c47c89dd16aa3bcc8bd825c806704ec019840309ff0544bcf8c9b00ae3f32201c03303ca00640a8813b0b2a2c6c32185a301da036c55c82ad162e1c5c3fc89091332337c1ef8383262600d2156c1511f16165436b851719f64a54a4b826308c64e0c34e84ff0d3e0d6c7ea848f04a107960a880ed1fb610247d3403382a203b40f280331fb61f5406d972b1dbe2ae2019c1e5153e168c58c80191392054409d864301da2a0c1568b17000e1424b0281ff006a502c1ae857509d20ef4019895e855b00640a8877d1636079454f8b1913921cf46d5899b133226744a188f91cc23bcc8bd81a9224600d412ec61d01da15d475141e5963200640a880ed2cb22c6cb95963715721cf40bcd0db133236aa09dc61d02a203b40bd81791fb600643ea83e10f96266464590db03ca2ae4204813b1cf25caa0f2c1511fb61f5471c80190c863fe437d8a5f2826373c876417982f605e40f28151137605ec4d38997003203b4b3d81130ed23f220f2c17b02f203b430e8a9f150600d42ba8e5282f34db45418113006a03b47af8bff1336332a0a8c15115fe097455b840302f60ab40768ccb1332436c00c4151803205e40a88b0711a217720a8c1e504ba2adc357815083cb09740f280ed000e230c37d8c7a9187100c0f2825d01da001cb248dd48fc3000400c44039472177447e84028bbb03b40f2825d000d100e12e801926da26ba12eca3904ba0794ba3425d918632142ee81e50fc2230c201825c918700640f28f930bba0cf41568b07006a271457f8afb12aa1efe5ff85ec876b03b40bd833305424c446c983b48bbb28e401a82ad03ca1dec4d380190fc22f845828b09015a2bea28bc6d70f7e3fca284c9d71dce4a62201c1e50b965bb212ec01902f209743748c7a84bb00640008afd160e28bc0f2825d23520cf400c8403124a266401a8b051606303c0768619153a271457d8a810f96408cb1485ed13f224e489a440381da00640f28cdd1916100c5828afb0cfa347c5818da114d2104e3108cac8807322c66e8a2f03ca46a40768019006a2c1468f91a3055a18643de8a810f962a7457d899b133e250c4959517059b4b0451442ad83ca2c0a12ecab702a3054400c41e58032000457e85dd0a2e17740f28f6b08050796584803504ba2bec15685dd059a079457f42cd8d1201cc82587b4855b097400c80ed03d60b345848aff138a2bec54e8b0528d61c5ca54899508122a0402580350c4e15d4729817b055a164c1ef89d7070603540848d54855b03b42ba82770c4e14245fb846d021a04446748947055a281419c8fc0859b2c2412e85dd0f6a1c040f580ed00322bfc4e28a9d160a52a420497ad1502164c4eb809b08320b341ef8383021200d44db89090753322ca6542cd81da006438b899529be0ab60768743006a2fdc2ba923d19d2266c19c868110f909764cb89a728d9079653385d103d60b34b379463271601f42b381e52a5e4de436b9625075107962e89463271608b45c987b518fe53dc0f288c308260ab4102867304ba021a533c5d10a2d294e86d88949497012c8cf4a49a27a279a51fc90912a928e60bc801894473e4c71a8b32864f)) (q (ReplayFast.packedGroup 6 0xd42be857b2016002c01b81510002029c01a8033195a0cf44f28b570bda24e444b8da102ba07ac4c383d10f9607be1ef8cbc83d700dc19e85ed128603b48d188e903d622743a487e3048a4bc20aec00b13ca03b40bd83e1096e072c3bf969d028e0df20adc57500690466005956280c31abc00581510002272c019806500c22ab48058aa680c3054401b80010d5e018405b8c850016272c00c8065067a00cc07684a327ee04641b38035201627945ab867d0bda32b443e894306720cec09d892513324b047228bc70bc904ee0768c8b11f24b3c3de4119801600cc076817b201605745ab40b78016000401b81511546558c053c6f11cdd019600581510002272c7c985cb09723dac8c1406182a200044e5803301da168c23a806107be0f840bd8381070608e408485b117fe266c7c9800b02a200044e580331cae2d3c741800b02a200dc0008033286a58fc72f8aac80c300cc00581510002272c0308b4f00e600d2030cd350065002e0a880371d3600044e580192e7e3e4c3bd87d51d961df419e803301da00d400587970aea274459b8b351666447c0f78aa28017054400080372e7e1dec01a89cb00323e4cbd787d51d961df43ae833d01da002c5478aab169a278459b8e5302f617b42848bff2c0a18a40ff8a3d06ba261c6e7400b82a2000401b973f0ef600d474d89cb00323e4c01997af0faa3b2c3be833d01da002c4e88b351666447c5518a551f8e17b4785817b1272250c43e8509226a368419c833b2c0a227411c87e308de344a005c03502a200dc00089cb00325cfc7c9877b00665ebc3ea8ecb0efa1d74708890917fe322c47c899b001605ec284960504723a0c4ee882c80170544000973f13963e4c05b400182a200dc019849b01da0194053800b0faa1dec00c86c100023e4c01a85b7139a2c94a44890917fe322c47c8927133640a44d0400b80ca00cc24d80a7023200640058001164e1c5c3dc8e0b0e19002e053811900ca00dc0198151003200044e682810276018425186d715422ca400580350ad21cf40ad89ff1336266438e894322f6177209dc0a70232006400080650066126ca698b25164250d409d8b288503019400c8001164a029c01986c117c23e4c5908b292e6600d2053c7e1006601940a88037067a03b44e68b25150a029c3ea877d1d961dec00c8c79164e2a84594856903df32b42f689391286368489a951703d6261c4c883d112561f2cb1489f883d703b44748a6912261f2c4a3899f12564b02053c01900ca00cc24d94d316562a1459289cd006e03b401a870d0a22249c49287170e3e1c7474a8c8b164e23a44089637118e3d04550406582a203b400c9203295e00045908a8500ca2a84053817b28c20ccc788839106ee226c4768137936e00d2053c01900020194550803702a252bc54292030fae03b4053877b17c22cac59390bf2ace1c5c1ef850f132a2734590803517ee48f408889991032322c50c40a7826e00dc0328019000205449018b21295e479cba980331652237401a80a717fe266c06786e92daa2caa09bc03702a252bc3eb9203260e12d2032c01900020544ba986e51c565964916403783d600640328001026e05443eb8037193651420f5c13700ca00cc24d80ed0032000455d90db124a1c3209bc0370b2a0542081ca2315150196032803702a2040cbcf86e511fa30ec0bd81370031079621b8414820749044e5815080cb0194019849b02a200dc2e58e9d03d603b4468800680cb00dc36b8c7b02a2040c00c80370dae38e4019849b00ca03b409b817b09fe3e9a09dc0351f8a3db209bcf93006e03b47b8899b1332225c5ff90db157a29ec3ad8f8882072f8401bc7e102062aec00c803701da436c49286430066126c0a8870d2cb209ca081c151020600dc32180ed003204dc3ea95fc826f00dc01a8619006603b409b813b0a9250d48cc8abc827700cc0768ac71672436c51f4137806a00dc01980ed158a2cdc5ae90db124a487a081c037006a00cc0a880ed0b96186474d801902062b148ce8b5c820700dc0a885cb026e3a6c3218033093603b41f98103086a3b8476b850f02763dac003413b806a00dc00c8619006603b4874967b141e456486d900b131a24944f28b57127258a4811867d0d2e08544fc4137806e190c2e5803502a203b40bd80192f324b248b940378fc200dc09b8b250b96054407687b31d364fdc7b58fa6826f1f8409b813b165104de2e881510fae1f8409d8137179a079209bc1510fae1d7409b895b28a107963f08a8501da006455d90db10d20f0c19681510fae00d40198b2b108a4c7463c8b27154227dca64804b072e221c1408eb510aa08f48978537110504ee0a887d7190900de01a803702a203b43eb87d500322b045a68b33169e436c4cc96d4806f1f840a880370276272c55d413b8fc2054409d89cb165104ee01a87e1027603b400c90db12123844019413b99662c8201bc035006603b45608b4d166615d400c8f9321b624246bd4033806600dc3f08b0e806f00cc01b813b02f603b41f08a5f1ede00640008b211e222fdc01a413b82a21bbc0768f8f0efa3dbc8a38019006a00045908b2916565b544cc933f21b62aea01bc033027607bc16d80ed006e07940034037806e1bd409b42db82a207bcbdf84b283df00dc0a89659026d00de37180370ef64eac5cc40378032) (q (ReplayFast.packedGroup 6 0x144600089e88a1300042f9450580022b8227fc00116c512e600087da896b00043ef44b380022d9a251c0011639127e00085f6889f000459d444b800217d221bc0010bf110260008b2c87e7000456443b580022a4a1d9c0010e090dde0008b5e864f000437e42f180022d6216dc0010e0d0ab60008702852710d46e14281843e51e212ec1331a5909167228b84840b00b44e692e713a107ce2fe8603035e43020f5c7210ff248144929152818f3e8c2ba80c72206230447785fe82f7026c7608d310b3900de01b93ce82bb2d8457195e916b5054633f8681171904ee37c80530bd24a8208cc0011615040e000936b161503b60008ae116762bdcb068a92815b0004b9740a79e861e2a032c00116ce2cf4a0289070b5901862c2858901c62e5a01bd0ed266e38ba019c001212633fc58540198bc64c8a005c0011b822cea000c01902f605440008035006e0184204811900ca272c07683e10f96266c5ff8103014e00640bd800b00ca03b41f087cb133e24ac4cd8bff006a00cc9248def296d029e00c817b0016054400089cb00ca03b41f087cb133e24ac01a811900662ccc9a38b3880330544000801900c200d401b84090232002c4e58033093623f4156813b014e2ce40568b34814f00d400c806501da15d4053890917fe322c47c899b0a0a1ef2053c0370002018420481190066126c053873b0b26054447e89cb055a275c04d8639006a002c79a89b708d604247e894fe8277029c000803700c2102408c859302a223f44e5803309360ab44eb809b083200d400589d9169e2a2c5998b4b0e861d140ae8bff027626dc3408ce882bb002c0a880370002272c5a7801900c200cc24d8409023223f41568b4b0e2e2dda09dc061000200dc20481190b2605444e58b33006a15d40198a8b014e002c5a787450e86126c47e82ad13b2275c04d841901da2ffc43e89b7067233a2053c001006e018420481190b26054447e89cb0066126c15689d7013610640058019006a03b405389d9169e2a2c5998aa7169615d432b920d0e2e09dc0868111133626544a3893919d2281490740a780c2000401b8409023223f4019849b02a2272c1568019014e04ec38b897b166904ee053803502a2000400c803700c2102408c859311fa272c019849b055a275c04d8419001601944f28b3916ae1f1c2ba87230e42266447c813b121e1a0412e40a7806a5ac400c4061806a006403080a716aa046459b800b16ba054400089cb169a00ccba69136814f018408c8b370aea054401b800113962d34019800b16ba152403285810d123b7c0538a8f1556012c90f8927124a3a5447c90712296113c2fe411980c2002c08c8b5d02a200dc00089cb169a172c00c80650066126c0f5815d1d4e25b46f789251246322c1e891371b2a2d5405386ab044a14620f5c11902a200dc0008c7b001600cc24d807d00f20f4c67d94710e0105760a8803702ba141c790415d82a200dc00080191396018408c8b4d00162d7403280331d6e04046f7807f124a118c64595828233054401b80010b9631ec032800b0066126c07684091902493c77a817b064e2f6c1f08f7102021b0c24886c71332026c45383b5040a088c03f896d138e02de8b2871280cb080c00080b701da00dc0a889cb00c22d3420480650016172c9278ef502f62a9c545839107c20ccc5a78b4b0ed2006205bc1510002272c7c9406582a200044e58c811f2501860058151006e00044e58033093603b4357806104d6046438080650c263e4c101936f0b962d3c75f849f0b52160c4cd810120ae1f240bd83df19f60e0403e84630e624d7c3624065806e000400580330936018413586af02321c040a880b70b96160c08081eb0e76019449183d10f9651ec1ef8cfb070201f42318625138e4a32032c00b0066126c030826b0d5e0464380800103d607cc3a387490e7600dc05b8151139605745a789e50b96160c0808065204658a432592c10392206444e82b300fe118c94686ab138e0d6c178820105f610320f5c00b0066126c030826b0d5e04643808019000200d40a889cb02ba2d3c4f2868900ca012c07687c72d62266c4cc899f1d2a250c64588a711f224ac29e917b204658a496081eb04820f8c35d894f0f32457a0f5c81d145a20b20aec001001600cc24d806104d61abc08c8701006e02dc0a889cb0e7a1f1c4cd900b093d02de005803302a200044e580b7006611d40a880370002272c2d1800b00323e4c0ae943513ca0cf43df97a682bb1abc0a880011396002c75f85a300663e4c0f5411980661abc00581510002272c63d8f930232057475f81eb9c4e1f1a0aec033023211d40a880011396006463d8f9300c20194025800b01da50d44f28a2b130e235c29e815d13363ce4722881921aa28720aec033023211d40008c7b00162ffcbd3411982a200044e58c7b1f2600cc00580b79672402c599406580160184a5b81510002272c0328a8b13621cf434f801880cb018413586af0016000401b8033093638e476f870080c31abc0a880370002272c019849b00c2019488f87b5016e046407f91a912c228bc14993712d7504660058001006e054453c80a72cf5019601a8061001652dc039803280c300cc0a8800113960184553800b155a1abc032900a80c301843cd87970d5e002c0a880370002272c01980a700ca056c08c801927ee) (ReplayFast.packedGroup 6 0xd42dac4b324ee252a1b4c96d0e7102ae34f8b6303221b041b480ab0b950da634f8aed03221dbc5b185190b96022c227863909fe12cc24e849b0e2a2e043fc8797121226645da8f3b19be397440e836917da39ac2da4b8189660fcc38a88b51332332c4a548b599ba322c45a4b799cfa2b2a055c08b00a6078c2f491451d02561c0e180ab00de5604ad740ab8dce19d433980ab0aba560439c4b778d3e2bb45c58ccb21a2022c3d9440b8ade102a0c8cb6303212db63d08b51956a2d1e528803484f3014c7a98f6504425204242827883231cac25983f303220e365a48998832306445768b450a32080c3e5419187e612cc5768b470322005c34f8b49133213fc4a583e10f921cec39e96ad06ed064657683f3071a0ed436081e3096613fc19587150d3e09ac0d08b6d16a20ef43dd898d130e225c1e891050322252c1f091fb0f96476c82b8cc10c2620740e38863021244441be4b518d822bb41f9838d076a078c34f84ff09662db4206830716a12db60d0832b0e2a0f7c0e2894b21b60f0c8bb93c323f62664b38898d0f9233048ed905711161cec409894706ee44144238875166205fc0f8844f06ae189c83b4b678252175c7b2431b86360b64a984b4795da2d1c5b1871509661ee44c383d104063dc44a54b6396c62bb25a3caed168e2d8e1c78acb16bf1c547274b47968e14625a8c4ff0e2a00d4384894b07c2436c1e189992ce23bbc91e861306ee2cc42274b478e5613fc38a84b315da0fcc1c683b5168a1a7c5a3844f16a226645acd23d00692d461f98b49a1b6252a5a3c635168e1d5c5984b4786ee1cf4a6f4b4587c2252a5a1c4f90ac92cfe3d08b3b962600d2152c5050f4225d41e882a512fe24ac4bb8c8b0a922cb479f87c90c461d140f64b318db6174cbce93cb04aa36d2596cdfb0a092c8e2e995fa963b188c31087c50ed60ee48ec842988520c42589c97507a2186431d4b0ba4423ce48ed893096030284052968e95ef174c2df4aed9566141457187a112ee436c56644998df20c84052855925d61262570d18d0ada20745f696331cb52b5e30e8dee959315d49068e4524aa4a446058f04957f0cf41cc82d0955f113c1cd8a8680331bcc00c48f58fd623d2040c17101021612552d4bb2c9a0e0a54fc6d306fe36c48ba9036952741fc1d085c722162e4c88085bd25c6125c2ad86729513005c850917494e3189ca634a6d8daa38fa535c4971a6619542ce822d253929a626885352541299e0ed90a0870f096c1c349eb802a27ac8e24a5f86320c043c8428380960e441414a55978a0ed2521d3710ac2536a51fc38d076921467cf88509473359ca519030946f091c90e445f88be11549b895c319f528ae22d86a4942f1b6c7a6460f8b921184678935f142e4cbc03e860e945318642f64a238abe4f4a50fc79b0c324a3c3e34081810223ea507c6130bf126ce4458913136643bc1068a109367039c47f888b0b1a1a4487745d1872e0ed22c1c3f30ba2160c4d98528940705cc4ffc1711ac127de23b8441148d23f606c882c8e7f23f454a4737967a12cc8068b2e87430e8439f83d79a5239621d0c3d707421cdc71b49e98bb61e7a4e9c1150fcd272e19e839b0efa436c54a49c9882e06640b4483582562dcc41a902e93771b7c65c451584c232e2278c7a112ee30dc28a922509e2208a3b3c76709e61daa4d7c5cf010e4b7c00b42ff9c0e0bfc80c49a78c4e00d24d0d5370d7d265e043907e92f72bfc57e856d245505463cb815083f71e640fd47b78c4e1eda188d7c50621000e197800283e71e6c0f9413f8c3a04fa1b5c47506d5140e0a7886a82a31e640a8421b8a06086a3dbc5750f6d25be006978c92c35a5c259400380062f0a0aec15d096509961c7826492bf0f9c521495b87263b1a21fd273087d256691d8a6880eb15bc03a49558df217c249ec3c51279241e3ec8f5a90bf1b7c42f455587fa15522b5c5731b35159e2b3856a91fb369c25948ed98da12ca008c5cd0021235eb7a840891a35bc44a548c3940612ca102c2050a2123062ed978491371bb46dc4871873a21c2441c0291e19216e0028ce8908b1be46ec41218dce0482416c02d172d1ff6015885a8fc3021ca1645518dbe15423efc5c92bfd1f760378ce28e7f178c39f470f8db61c3a15cc75305711f6e2ed972087b31b6c1ec47d78df25b3a3eacd6d0a211cce39997048f7f18dc6d647b59aba14423d9d6eb089d1df6ab7894a8ef753cc251476fa8b20bc23b4d4f108111d6ea73894a8e1b2fe42884707885a418a09cc13902310b46168852884f3115413c4705a14226ca381c6f512ed1c060d289308dfb2adc3d086fb92ee2c3437ad0db15c91bc63d0847512ea2f5c8dc91390e8e1d244e946ef9cb211842f18a171a511ba62e285270ffa125a372c4ff0a32496425146e396ca5cc425946d78f1e1e2c18c84b48d8f55dc5cd46c3872a2a3a2f5d0f11ee1000600085ea8d830004621469f800237a231cc00127f9180e0008df88597000416545f98002287a02dc00100b50636000818c8bef00047bd45f580025c422f9c0011af117be00092308bc3000484345dd800253622eac0011ec1174600091d48b970004a1245b7800250e22d6c00128a91656000941a8b0700045d94059800201622b4c001224914f600085ee8a6f00043ee452980022aba28cc00116a1)))) (q (q (ReplayFast.packedGroup 6 0xad46dd4019806a03a425980e9129603a400c844f15da0fcc31385ea8033041434f86c100320c8457680e9015628fc259870f06ee06444218291077a007c3b7821d283215842ad8035094619f41f9894b21b62504447889507be168c1958511027a09a415088a9115622b449c887d11de264c6d082fb011a1d240b542fb8af6168c09e849702360684316801705f61c4c26a860082371dfc40e921d1062046a24bc17302e2251c3e0872312250a861f9894b21b6250444788950a2216dca768173054205ac389874909ce207420c88310efe046c90e42698afa05d43ce421d8ba60a4442183210ea21d3ca2b86370ee6170ca6d93f5253e09a43ba8298803f174c14887d903c61c3c19086ed2dbe0874b0589070ea2515c04387730b86272400f8496832303a40c8424987ce1d241248f468ed31c8c10a86948e7348ec5be8da0843b1bb410e470f86421b840eb834b9aae13e47f08e7484f3124c36541d78dc20c8414892af120e4284a2b863715ed0416360801901d20fcc51f8aed0112146408284b28243075c5b34019803203a40ab8a3f0d3e04842e5808b134e113a090c01902ae03a451f8aed0d3e1b0413c808b024218e213cc4b309fe0d2c1f9401981d212cc27f815707e628fc34f801901160ddc39e838d0f8d00660ab8a3f00321a7c36080e9096613fc1f98aed04f21c5c178812106970ddc39e877a84f303a42598b9915d9006607484b309fe28fc34f815715da09e400c876f0e2e2e6213cc0e90a32113c25984ff07e628fc09e8aed0ed215b415a85892be60d2c70787bd023a09e218ac6190ade37bc4938925124623fc47c83d10b0a17f43e38315088610e428e8fa483033c1c0b586830fd505ae78386bb0d7209245e3415781d212cc27f8aed07e60cac28880ab147e1a7c0ab864303021cec39e87450e860ddc0b5876f0e2e1c3c2d1894b07c2436c1e1947327862664b388b9b13191c3e25984ff0e2e1ce4227459b8ba62e520b5c6db02d61c4c3878a1724fe0ac20b5c6a5287a05ac50b932a82d7177c2cd8a1702d5060607484b307e60e34074818115d91e0695a87c70f861f22319c5d3010e2c8c6da430d91022474186808d012218ca0c0cb8b1295055e07483f30a322bb451f81810406055a3bdd4e31295149e73083d11639055e27f84a30a321524259851102ad12663a28a72862b4ad479d8a730f8d055e18a864d0fd2249449187450e86322c1e890d30f723cec0ab4315a27e3cfa0c0c4b3062a0f2c79f8181130e3054771894a862b146425984ff0a2204f418a86230c4224c43a283e729be1c7438f8d02862b146427f813d04f2267c49584ff094637bc28c4279a56a3cec3e38743126108765158ec501e62322074caed071e03a455a412183c617a413c40e981d25ba410e87690f022bb41c78acb078e0f1434f83e1176626e451f87a127f625dc4ba8e7d0c26322c1e8876f20121f2495a89130e7609ec5808ac116621eca074c21d0ed21e04576838f15960f1c34f8bb3137202ac51f813d0d8204843bd83150ede111c3d0917112ee1e5ca9180e8862b2ecc3608a3f0d3e1e041de832126f602ac09086e1062a406c73a43158ea61e3c29386ca824304840518498843b2bb41f0821d0f020ef451f86c10d3e0c849bd8bb30dc22bb41c793fb0c26101c2e68124843b2bb434f838f07c22ecc3c083bd015628fc36089ad158233f43e48f710e76184c10e8b59157908762ef808b045e2cc42de85bf172a12440949577062a08749ac932b0e2645847ff49ad99fa5ba43c08aed071e2b2c1e383c50d3e26e451f813d04d64ad479d8ccb16ee3dc458589ad0f661dec309827b0b9a16f4645846b172d2ece576838f17665ba456287a112ea0f4482b8ab497671a7c576838f0f020ef451f86c106424dec560813d167e2b2a5d8c3c715692e763c7853b1eda00d25cdc1af128e32dc0ba85fb140a21f25cac0872e252d8e3c78fe10d952c061e8933d1db6251a3fec7c71b7a191a3c0caed071e4b4c56540ab96c602aa32cc6930d361a0416087fc86370f9c1f489f0815702ac0c8c51909660fcc576810592965e6401a40ab947e1b0434f81910ede02ac57683f306562e54190829f26f61f6418d8b9b0ed22c042e9844f00de078c25984a30e12252c86d88d91212196433b853b0f024ac4082804906ee3c5425346598c261964a6387930dc20dda580c32126f601bc3ec829103c61c54974867b038a1e041fb8b01006a0ddc2b7867d20652e6e0f185df0712526a5cac69f147e064405586c106420a7c21a85ef172a1f640f1937b0bbe0c6c1c4806f1fd201fa5cacaed09661c545ca8b99968a422a5cac2030a31049695f81250b7d0b5e07e8f42853f014c37c92b105ae0a7a51fcaed256628fc1f9434999ba322c1a4869a815702ac3cb819116c60fcc3b7871515da12cc45a8999006a2d143e5894b0bf64f0a5c0d47312950da62b7803481572e040c880ab16c6128c1f9876f15da0da427f85190a921c545ca84b2972f23644928999095a449c79d8840972b00d48d78f6c86d313fc2e984b3172a10241b4871505662d144a590db078651cc9e191fb133259c44c692b5198206bc8098f13054d2e5625184ff1d4212ca5c6ccdd186e2e1ebb890969707045c08a805a97032d8c5768b81089d14fe29f87431c422ed25c0c7150e73) (ReplayFast.packedGroup 6 0x396a098c113026210145428b2f0ad6361a202c431275a28243d38977080a20be57890db16b5101666e840521b650bc54d8a7f15ce59744ed4405952a2c7c4178ab08263044c21885a30d5e190c3ae8acb15862aec53d8ab9088e1e844bb897d19ba30dc6a9953d275a1d3454b8031294226fc235851311e21b4c8ba8db1119a40dc23f8419020d044e0988019022612cc17883f308120ed4227850502321d342028529008217bc851894a880b0cac1098dcc822704c400c8405022630a659789eb8f4a15ae4bb8151a1b62ba2089c405026200640a889dd02262d6a0a8c40502621d3400c856b0faa1e944bb897519162e3c5eb8f3f1d2e054446fc0e511bd05465438a7d2eaa045c0a88ca491bf006437dc7a512ee30dc92d80348ad72b8ca298b0d152a039419583712dc22ac40208b1e880b04c400c8a7b157a2acc3d28975171e058607c8ab482272a3459a8adb0ada044c0b041318262071e37e811882ab1bec3d241318fb2055417883f308120ed422780e50ada08dc2948397134a1d3425182b91efe1b7c2b1939f08d6121460b90350f1609846908f43008604c40ed81c70c26326211bc7d906422fd438241558c861d749d6874d1412309caac87a112ee25f44bf8c8b189e328466b9431080a05545938aa1150a53245878e972476012c4f54155941255643d0897f19ae50c44ba8bd707a225dc6278c37184608dc5548a8d166a2c5c0728ca30ada4954733843902a908deaac8c2314121e844bf8cd7286225d45eb83d112fa32844bb8c8b186e237c11b8e971f723f3c109889d24aa25e41708818880b1e844be8d5312ee322c61b8cdd2ab228245618abb14f62af455c8a97006254f4025950f088e11ac236856b0da628942024c278e9a1b7c15c8f7f182e40d49cf848504c241446904c1d86421b8469f48df91be084cb2e4c0b8d021a525fec17502e6016a5fcc61d201a1e9423589751bfa1b2a5dccbb915b50b1e1638a11100d16be31385ae97ef10743d04bf583b60fbc20a4be191f624145c78891149e596c11c8be097d74ae402b8d3e97c3081c7ec4a3f99ba30dc4878fb92be628fa5edca051226035c10a835483bb077407d816e8c8f426c323864b0d6201a44984921873624825ecd0fd1e492f369cf8aa497932c64568905715cd2f1e40e8a2d10452dce373812284cf0bfc1338e06901b4e7ca55412182562dcc090921b10192dce2eb8b7297872a141cd8aba97831f2c5ddc3df1dc9046e199867d2d0e48ac932857102352ee69fc91f6963b10743d247f18a922c7201cc7a312ea2e3c1e889a306564ad44bb8c4f186e337431587f1166215bc01c436f8ada0f4479d836e8c5318a441e46c3a0ae1b0a210d057149e3fd419983e108412dbe2d1897507a247dc5c583e10c262dba5d9c6e720412e8656f940123ee2bd241ac83520312826a7582d0834b069450491bc889b0bac2264a3f947e162a018ca7b152e00c455c4a3f99b6037c52b4039a456251c40c881d140a336c01c967480d72ce43138b2b147e4ce4806806b05de14840d8866e90ef2aec2b68abc8b4f15bc7a241158f4a25d41e891db171e48fc1f091f717163fd465b8499022a169c43b4b998656045c9a892b52f7a19fc40e8bed0fd639ac08a91128e1704544db4155809621c40aa81d1021a1c2a36ed02b0dba243a347c8830d1e0d520bbcc37174230dc2b785850882388c6588176883b18642b7897712ea25fc1828c3711f20f4451e892b177616142fe8e45181e107473f4b978e9a4b825cac67d0f4a25d41e88977262e5ef49158a11128d25be4b7820b258905de2b78c3702ed2df62b78de518e92906078836082ef23e42c481770ffd0db6520836c96ef381c09582392aba17125b7c97712ea0f445c78ff50012042409e85f896cf00b4014802b254626e23eac7d513712d6665789d092e3357c4b847d7966e2a3c3eb8996966315bcaf94b0ba42e255a57bc62723ed2bb636c959c94e748947cc4a3fad3e2ce235ac32b194a40ac34287eb022a1ad24d6ca9b103e29fa483c907135a1d640434a1789161b4a4d6c90727524182483c48b22ea241a454c7671151264e4a388191226309c2248dc28197285406585fe923b13d46dd41f783ee092a264c5a50991241e0438b8891df11046c848c98cfe220a456ccdd186e54ec48740bd97ae15b484e90892dc255e405e48ab8ada0dba454cf990ed51fc62b78fb8822f18c408b806a849b0dd448787f1049a09ac16d4877940a48aa424c0d70216054a32dc32f0cb520c67088b328fe70cb45168a5910ee584440847e98fe621223d9c46b0bc91e7e6028e93091642cc0998db11b1a18fc0838055274d1e76457864e8993388c264477f884617f23bacc290d351dbe90687c70c322cca2b3c5010acd1d5663a923d16651b1e07f86c685eb22e403f417d843e0bd2069c07b16de167c22b81072a9a034c0de817c8d8f117471846c184a6581217ac253261e0e1414b81c105ea0fd22dbc1d30b764fea24bc1e30bbe0e221ffc03d27de5eea17dc1b525b10ad630c8586854317243cf42998f360ec42ff42698a0a252c1659026843b122c2e787550dbe158cbce96ab1f021344363805483231b6424591a482d7102c25940d180fe4f741af844b01a104160f083ff2c3503a614b82990df2015a055d363013502360c98d28803f)) (q (ReplayFast.packedGroup 6 0x246c0718c8b1e7e30dc66e97bd1c46006455f839b191a207c541424b93c22c6422387a1049625dc3cb86810cfe337461b8c8b2dc254f474b8882858727b458f812f16c219f4125c7a1258a25dc4be820d042a337461b88ad1aa632340348a5a825b04b4125867d0f42308c4bb897d19ba30dc6a9891b01c6388c2b68c8d1621092e59b82e3163104b6a298b1f025e2d8433e88ad12ee02b204ac03100920254161880505da00c43d1897712fa25d466e8c8b2f7a25141e88b8f12363a5c79f88df10ee19f4a8a8df719aa205444e8c2f10ca28344d1824b121e3b442358077025921de2f4856315561be4029807709a6120c452803d160d20165b0867d05da1e8c4bb860b06d2243a305c32d15f10b0e024809505da00c430582c285db0bb437e47b392ee5ef4071460b8f4625dc66e97bd1236237c305867d01c5182e2f4856315561be40298a6900822c1a161c09500920b0c58682ed957e210c01e806f25010b0e0188b610cfa2cf4a29809500921e9c4bb897d12ea3374bde890f128a0f445eb952724aa0cac161826b0f6601da161c67d13da2ac4a2e8970812b0124018809505da006424d82c313da2a545b08ae301ca19f49ba832b12ee25fc5bd905d186e313cbde926519ae4c645068213100a01449da8a210b1d0bb62e785a30c160bb2419c9770faf436c579460b8ac60b0c37e8a0907361f64940832100821f5c38a873b0cfa22d44cc87c90f8e0f7c309840f0fba5372161c7a312ee337448d82c285db1d741768a948b57173c2b195070cf6198c04342ed96c20e6c3d3897507a225f44a2867d06ce168c24d8cd506d20e6c3d3897d128a25dcbde8c4f186e19f407289ed16f64bd42c583310882196c3f3894d10c2233c6498d1305da07dc6d98dcb058a1c9a04ac09518461e844bb897d12ea3374645894507a22f5c48d8e9705860e6c5578a8f0ada438c92a8c2e85871e844bb97bd01c61e5c3cc921281c71e844bb8c8b1d2e3374611950d113a28349158331105a553c95e4095952a2cf41cd80e518990126018875d159626e402487a112ee025409e8512812b2b1455c958b15961e844be8945111e25d45c783d112ee30dc56184472d724b1416189b914f6025400c8ab322e21e6c0878c2f01c63a2a04acab9088e5ae438a82c3040e025455b82578fb20c845fa80e90ea2095c2d59418812b29ec55c87a112ee30dc4dc8a9704162f1401a4049958600c45628049012a2b2c00c87a30c162adc08fc7d925020c8402087151e861cec3a881d5023d182e01880190f4625d45c78ab3158a2a5c4b58ab4812b02540448ab6880b10143d0409586d2025437e87d90642129e020813797ea1d42089d14927f5025653d958b159648ac3d0897d128a2b144ba83d119aa25fc66b8ac312ee545466e85a31372282454b977f226a227461788cd24da25bc72d88fd215220b2024cacb13722af443b87a121c625dc4be8975186e322c4a283d117ae543c92a8c2f0e4635c416087ba8063044c20483f3006201249cb85ef012a0064282832b026e30042944137a72e128c1f982f109660da448e8213134a04dc340867f185904de8f18bd0812b4ae45178a1b023101260898409089e0fcc17880310c16128c2f781370032141419588330a52046437083f306561d3425987d90642069c5a28793012a14ec4a5804921b6225446c8375094e08e423588bc906717bc25184090ada0bc425989a510661a0433f891d185b220c390944d1f712476109872307923aca419c4a305e210242b6915a826f128c227856d096614449d685290426046409b80d50b16311c47d8901120a1c8c3908bd7117e2ebc448803508e22f4494186270f321a042ff85fd06ae440c4194137a75a28bc2b681e302ca04242c288fb17ae04da305c113089e10241788035047f1edc3054113847e2cbc55d811313d5237e1098fe312ee33746458c4f2f7a3a5c79f923b2cea22744168d46847f237c0898031047e4e5c60087a712ee30a486d8af111be044c018823f272e30043d389771852436c6278cdd185a04f448e4c2da72e30045178a1b15ce50bca248d4c985330dc66e8b5b13b62c7a600c74d0dc249fc734863293b7517485545258f4a25d45eb83d124aa14922a3c2650a8e2a6211fc8df047e044c01887a712ee30dc5ac813d0eba144a48ec75d08fe00d211fc8df02262cf4a29823f025e512a11fc8df02262474571874d006204f424d823f00822c3211fc32b16b627b4558945d0f4e25dc4ba8c4f121e59d452b8a05100a013c600823f160124765ad89ed0eba4eb4558945d0f4e25dc4ba8cdd186e313c5eb860b163e26945e8909701ce48a448e82c514e9182e3a680350c163dfa46fcacb137200c409e875d0df71e844bb851383f200d223fc7a50faa10160fc897682271bf400c8237157d00c6089803109660bc41f98409076a03943a692150946101400c85051862046429487d92d161c542fa4405a42a128c1f982f109664eb4294894b072e276c19683c30f2e379a098c2370a5100c60988019006230a401881310032101446f87ab12ee436c53f4405952a039437d40318262006408986430eba2b2c5618abb15661e944bb897d12ea337461b8d53171e485455c953d00621b8460b8239149e2ad2018cab9088e29ec2d186af152e00c4a5089bf0a2623c4466847f0ae2) (q (ReplayFast.packedGroup 6 0x7c08c404f802a046200fc0150812013c25183f305e2007c1bb84b3256e1c8c33e95230a221f940ac95c9113a2834106832e803f00c400a8409009e17bc25983f3058e14140fe86e1003e025c60b870f04721c543dc894b131a225c52740978946102417883b501ca3a2c5f0894a803f12cc28c844f012e15b400f42c787e60a7c0fe404f802a00c4027840883fb09cc4a5404f80a20ddc24d84b30a320fcc17885110eba013c29486f906420b1c28281fd076a30fc103832f9386252a0fec2f10cfa0394b5e84b3065634041e483c302b20bc433e85112a46092441b889d041a27d4123887303fa2232163c3f300a21d7428884b305e2146424d8377009e14a433e85b1108a0ed43f2823fa3d600d2027c67d1d12084ca91823f02b24174408891310d224944a08999101222044798dc92136471493089470396013a11fc79b065e0cc443b882d1d59025e31c8ba7089d01461789215006a08fc227401585c61d74028801513ba2d6c561839b080a2d0200ac03100a21bf400c8015012e2afc163829f06831e84611897712fa337461b90db1aa6246c19f9213191a2b9a14fcc1d053e015a163c0510062005400c86fd012e0e6c55f8a95053e2d8433e8b1f025e27b43d0897719ba594c106834115f20b1cbb9429f84b61c141f793b8812f2b2c4dc8ac11572111c3d0917112ee25f44ba897f060a1e5c61b8c8b1e6225141e8892b2a46163c3de87232136062cac48c2f000e4eb4562405180a202565ad809515850146018801500a20d1c018801500a2025c102c7a512ee30dc6278c8b1d2e081466e8b6706dd08163cc8426812f00c400a87a512ea0f444bb8b5318524eb45718f3b012e038e5b78af8812f2d4c1e88f3b13da50144558b3c80a32b2c4dc8ac115721e9470b844722e225dc4be897512fe0c14391872119221e5c3cd85730ae230dc4a283d1171e24ac962858f2136062c6178913144a2b144a38a97242e4eb4559401585c6025c00c80310dfa00545618abf07362a344228b35169628d45ad40158062025c37e801900a22afc412839b0b12025c01886fd0032014455f88250736005419f820502422a3c4d887a10cfa25dc4be8975060a308c071922b19ba30dc645894507a2083482d8e971bee4c5c5004205812e00c402886fd00322afc1cd8825002a0cfc102829f0f42308c4bb897d12ea0c14612894507a21c8c98b8c2e853f0c8437c8a8f166e500c14f856d242624944cc87fc867f0d0c19f8c9d1d3100564ec8a8b169a211433e8fb5002a2cca2c4c36716c22a5433e87a1108a25dc4be8975280a514c59e894507a22f5c99e93fb1f7a37dc92a883c80a32b2c56087a112ee01443fc427f827e1e8204bc097165e27ac55d4097806209fc04b834d812a2d6a04bc03104fe025c1a3c7a512ee30dc6458c4f069a3a5c1a38c0d084e0dbe3d987a4868f1e944bb87990f360d1a1a6c7a512ea0f444be894513da2d845a98df70c160c145ca4097806209fc3d28977186e322c627834d012e436c74b8427242a0dba213c7970d0216221b7d35115d5025e1a680310f4a25dc6278c0d0d5e09fc24d921516a61e944ba8bd707a225dca029453167a025c39b8e451c46243c1b7933d24aa109c42d847c8b1319fc7dc868e869b00c43d28977191630dc13f879b065a0cbc1988af91d2e3cfc416858484ff2b2c5608e170f4a0146565897f125625d41e8909b12ee322c3de897d128a30dc5618723060a26e43ae813f157a48545628df7185e2064474814080931f640f193e9132d00c602482f1006210241f9805109461f941bb83692b9108f63cd834106863122028c03100920ddc20483f305e201443f283690cfa0fcc2598855126a1da4204867d10aa23ec7dc8935121e2504434801906ce126c1f9875d0b1219f428880e701ca037c1a689130d2e201c44088a1105a013c1d19517047a0c3c13f4051809200c40288408853f0c8414f48838fca0fca43bc32f0f3601a479f80e710ee220a3f2c32d129501461bb83f305e216c43f28050906f15cc506882d113a163c622950c80a30fcc259889109660fcc0ac8051023105661e580e71a0101461b4849b0cfa12cc288890f10aa20dc4a08999126a221c66a8df72a1a244c403894724da02241da80e51be60564109805090ef0f2c43b85888fcb0fcc17884b30fca2246391888f8792085483d47e585e20ddc33e83f30b621f9408c48838fda296a3f2c331065e1e6c2598089076a03943f2882d1aea3cfa3f2c7e50b1521de48288ff112226341ac86910f8116c6227856d06ee19f4259851121c60d1c4848941133249546fb88190b62178442a898d126a3a5c79f950d113916c62b6867d0a220cac1978331142a016c2d885e508822e141098eab19451f963f289010e2a2ebc9408697042614a21a3ccdd186e322cbde890f1d2e3cfc198882d068e162a417c12b2436265a402c63127f606c476e404980920b8e1718aba8ad728542f242ed9c46322c74b951511f2189c79f889d185e17f43f184231f410b8e597856b0f4100563d0897d128a25d41e88df719aa25dc6458e9717ae313c9158e2324aa0cac1988a15185e16c42f28b8504260e6400a424b840a101204ac24b0f490126024809505871e844178976849725dc86d8af0812b00c402480950586092c3d0867d025a25dc4be8cdd1aa6) (ReplayFast.packedGroup 6 0x29d415f804f1f0a135a0c4c97f19ae25dc47c8c4f061a0d641aa818503121e6c2ff88710c4e135a186c0d501c22a542ef8bbc85df1f6436f82050ac644ac99542e38fb22ac438a84f509e613bc34b874d0f2e00c42fe8b1f145e189ca5084d681cf2b2c5618e2901ce00d20d1c5210cdd039e5638ab701ce068a163d78314ce01020d1ce171595039e0d183210dc2039c5598ac313722b2c38a87211cea1d3429d92af158218643d18c9112ea25fc1e8892b1ee219340c48a4483472b0c0d18e291595068e0d1803485870f8491f8b0a83472adc5658e1715862a5c3d18cd101ce2acc4dc8acb002a1c8c3908c910346001c5608a450537186474841a3958e1d3438a897513722b2c35785810c861f640188ab9009e2ec452281a3012f012c04b40e795862b2c71480e6847b294455a40e7956e2b1c9d691730f4625f46a989751596039c70b42058dbe176c01e946900aa42842a88ef1025b0c6400b40e7958e1f6454b86af002a1c543a68031157228bc073804f0069039e55c8abd0b8e08bc50d8b93151229ec00b846b009626a4a2f409792fe335c4ba83d112262044426882919065b02027cbd707a215d491e920d24aa11c4177866e8063158c36f878a802b005401885cb012e00c417884b3002a13fc38b804f081214643dc898707a2263c730898d11fe24e41f98511047a039c282832b1e7604b2073c03109660bc41f9801509fe1c5c20487b9131a08f496d84a301ce08144128528840b222c49c821318160812027c04f012f00c400c82f10966005427f871708120fcc04b898d127223fc2ca82c30f2e15b4349829b089d0b0e20482f1104a128c2f78b86847f2d24259404f8062013c08c412da56a056411f8156809f00c41788409002a13fc027889512ba2664096429b99de17ba073c4b30e2e0fcc07385f4840b084c8349675105904b6259871707e614440968505065648fc95a815902ae08144c6893911fe08f411fc913087e15cc7dc423d8792085482442059d2e0606804891282af251c24c8c59144d04b625983f30e2e025c4c688ff1116252c2fa8bd501aa03941da8a650c0a36ec2274097970212ca027c03105e212cc00a8fcb09fd00c600a804f245a0054018812c80a315bc36e4039a4b20bca018c015009e00c401c8051012e1bf400c839b157e4fdcb3d83410f4204fc090956280a3005401c804f13da2d940568b61053625dc33e8b1f19ba30dcaf880510dfa006455f839b152a0484ab1945322de388c4878331105a08f2027c2e3002a013c096cb5b025a2b0a027c0150072013c096d17f11a1025e1028038809f005401c804f00322afc1cd8a9525722094197404f961a00540188039015a25dcbde897507a2313c61b8b5316ca27b4910804f025a2b8c1958f3b256a251c5088fb92be628fc487812f17b6025a096c04f002a00e41638cef2875013e00a8039009e08fa01ccacb1cfa2b1a018c2e30dfa190c00a803100720c3409689dd16b62c5c5ab8b550f4256c470a8c2312ee25f44ba897f186e322c86d8e611aa625141e88cd721a640243e48811102a1fd448981b5101222ec4278c8302ae0fac33287c32cc206042568473009a0e3c42441578f924764175876b0d7629dc35f412d861a00e40188015025a0b0c0ab8abf073620bcb3d430d802a00e4018864309360d0c3d182c312ee25f44ba89dd16b62d5c5aa8c8b1cc225141e890db1e7e434c80495b11856244c3e381b5116e02441f586650f86598458086bf0ed6303c121830c812302448ec88a88687005401c803100322afc1cd967b0bd2078c0908839228a014c7a99563021203542b685f313be11ac21a84cb0aae157400b8c5d00fe066468642c3840a01463d1897719ba246c4ba83d112fa2514627906716ca2d8460887c92d961f1c33e95f11bee06d428f899306da421441e403980620b0c0288031002a00e40ab8abf079a1e844bb832f21b637fcaf28348865f1e844bb8b1f025e2d94a298b8d2dc222b471187190e36232201cc01500a200c41638205007200d2163c23f040a1e8c4bb8c3719ba2c7c1e689da847f00543d1897719ba313c5b3897517ae0f4461b8205163e04bc5b29453167a2be42c588ad267a49548ed80df0cd50146018817700a20d320fec7a512fa39844bb8c3712ea15b499e8a731f2a14920bbc019104a2afa04bc49b13da2d945718a950f460cac045897712fa25d442a8ab128ba036c66e8c4f194241048b383712cea039c4584051806200540278035120e081401cc7a512ee30dc5f48975171e0f445b28ae30072268c8fb8176809f00543d2849b0d5e013c1028977186e2d644ba83d116ca2cf4571933d1731013e1028015104a50ea018c015158e2de4561401f8f4625d41e892b512ee322c3dd897d1cc2045c99e852510320af447892d0802b013c00f801906ce00542598409006214641f982f10a2201441bb867d012e128c2f792b7047a5dcc39187210ae615c40fe826b047e0e8c450894b0b5a26cc4c6423f8cfa104c0728e8b11f6240461b83d117a62ebc4928df717a24b04106805a812f014400a83770062007c00c836708120fcc1788097047e04840fe423f85e20ddc33e83f3076a220c11f40978cfa12cc28c85110c72113c2b68a4d21c644343e58e450b2220f2028c01f0032005401882c7002a0144204401f802a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a52264c7a312ea0f444be894512ee12b41e38c90895b322c8d1867d19aa545461789f9004911ce034847180060efc5624445802a10ac1908893084e03a42d48207130639dc5e744278b8e16f4043866327d50bb66278cdd0cfa27b43fb881d12a2196c487934d145a0834aa18bce8527158c94081bb0e2a0a4a034c0031596025c00a8b0d16c21e8c4be894505da171c0348b6520ce34648e1858680d310ac58f80350eba2d8433e87a312ea0f444be894519aa37dc5c78977189e33740348bcf0d2e4a0c27a81f30c5a1f2c1f28af883e727b43fb881d12a2196c21340698eba23e466e8b610cfa27b4103820d08e6204c40e8471108e28b40348445121e3ef40f984ef0d2511ce19087d9134618b457187cb103e095c1ef872d2db111c610a820d19ba2d8433e89ed0fee20744a88a2d0e4e243c306865a88571f642d5936525010bb65b0867d0f4625d41e8897d128a37dc4bb89ed167a0bb45b290671a3230ac2c381b509910bb63d1897507a22f5c1768034884f4d3439343ff8bb60104a34875085db2cf4313920d0aea1cec0208e48812f000c07380970f4625dc17683cfa1b659b2176c0030f4625dc00a86f50f4625dc66e891b12ea0f444be894505da0efc33e8cd5079e1d4416982ad14260f021e7cc8b1d2e068479f8c2e87831f643a8878b0f1a156c09643bf90661e8a176c7a312ee25f44ba83d10fae19f44a28cd521b62bac4bb8cdd123625d45eb83d112fa251401a82718cfa15d4487833105d9025e04b8ab482ff18a491e409781ce000c56287a312ea2a5c4bb8cdd226a2e3ca8a90e912d62acc1388ab7002a171c5c98751152e26e432180030b021f6416982ad145e2ae48e48a1b14f6025c0bf8f4306ab5b4c03f42d38fb20b4a138c0e700062b14ac590e9002a2af455b8a970f4625d45eb897719ba09c460f843506aa2ae41acce1100690d565eb83d10bb60d5402a971d08d63cd401a42718f4625d44be894507a233546fb897719ba44d45eb8d530eba190c1058359157211d4768880504e229721acc9451bee545464589b902b6243c1aa8a7b1cda0b646178691078e1eea1aac7d92a1642641ff42d98f360cec92a8a150fee251c79a88eb0fce136c21542d38b564d94102c5632e1e16aa0c4d50b007a0ffc995939f0e5e0c7ca6140e780062d8433e8ab115961e8c461897712fa25d466e8c4f128a0f446fb8cd501ce2d9401390671856329c2c381b51079039e5658ab116c2517460f84f50eba2be44f680e720be29d205cc5db0dbe158c10282ef26560b6416987932142076c05c40e7878227ba001c0350006039c1ac81890f4625dc6458f3f21a638a43d1897f125625d41e88977071e27745a589130c320ad43fc84990ebe54a20c4c35900062d4c3d182b50c3225dc4ba873b11f20f445eb8355204a1abc24d8f23167a18642ba818912590d6607387a312ee0d6486d8af1000638a41ac438f8e3a385a1a6c627213a0d321accb0d0f460d644ba8bd707a2190c00a836d167a380c1e68ae3070f2be41b7cb8f07a20f8463987ca86db48f44db83df02120e1c928435980060d563ae943a869b15d4313920d247a388c17d8e45136e12644e9883c869708bc245957a8693189c71a43479c522bc21a1c7030f490d063d2897721b62bba19ac3e1149e330419a87ee84cb1e94006c97721b62bd2001c0350f4a0034001897712ea25fc645892b04ca2c243708341096a1ee438a874d0f1614ec4ea4341802a0ba4197c5c70dc257ec3a68d5724fe39a49c98087246a16fa186cafb009e2bfa174c6af058f093c57f4265801a039c4bb90db00062bd419086e104ca25dc64586af058e48543dc82e38e2a0d2a163c97507a21dbc3aa87c5057e093c59942bf92fe24ac4ba83d112ee322c3dc87150ff909964bb8c8b21b6099457a427d849e2ce2132c18b0f71093e5eb83d10aea189c906897924aa3914337418b8dc21c543a692ae801b2c343d2897516ca000c9d68ae307a200540068dde83131dfc564400d96ca00349b28b650c8625d437086af058e2c7c0278b3d1c0657ec9088598801b1b84957873b0f462f8c57c400381ce000c5ad8aa923ea2bc2001c0031c2e000c0738b651562517446187a30eea1e5c3cc86810cfe25dc1b888f9208a062c3d1897507a225dc4538ab1031200320c5c4ed088a17f458f8627242a2cf20c4c3bf15f100360c589ed102a227443d88b30fc60f3c05f813507761f2417482a68007039c00a8581001a062435787a312ee33746278b670e461c843d1897719163cfc40888c7102a22144328975171e0f444be8ca1189e337454e800304ca093a0c4cb0d001b039c35780150b021e8c006897712fa25d466e8c4f19420f445c78b670312436c2a38a9b049f1c8c3d1897719163cfc3908815110a0c3c40888c710ca244c4ba8b8f07a225f46508c4f19ba084c001827d134608ec4a38a2d0c5628f20c4cae30f4625d41e88b8f13460994357925112ad00361b380e70d5e00542c087a312ee25f44ba8cdd1916313c65083d116ce062479f87230e42436c40a881110ca22144638a9b0007084c170830f04fa093c00680030d023e147d941898f4625dc66e8c4f16ce25d41e8836728ba06240038b5303bf18640ef8c7483132ac45b287a312fa32844bb88f919ba25d438a86af05c60bbc58f8a2f0312) (ReplayFast.packedGroup 6 0x25d44bf8c8b19420f444958f3f262e1cac72c8ae705c22b341218f3b030e083c4a3891314c6150c14181ec85c32bcc3d1897d0e5639645738ca106ce0b8432a8a3914fe00d4025883f09d60d0a170c3670f4625d41e8897d1942081c1708035068725d41e8865d107d0aa61548ab705522c341a182a980b21bb419082a915962b04176c2130f490aa619080590dda0aa45b082ed280a1e944be89751aa60f443e3873b0e56461c3c78e59086a14ec58f94e109490bb6154805905da49441a8c33116a50bb65a982ed08b6553419ac3df066320fc01a42ed8dda461a15fc2130f410aa602c83210dda1e8c4bb90db15de084e034803480b3019402c811883ef1de433941f38e2a59c20adc5db0ac65e0ca34803d250a078402a86410a663d0c519821280b3019425982f107e607cc02c84ff0e2e223c227851112960cb4a3990db078626344c3899920f630545da820d006a15d491e887d13fa281443a813182ea0b9a02cc065089e035c1f9815b006a189c0fb894b07e612cc1e185eb2ce2141402c813083ef0bc4259818b0551056e032844f07e60bc41bb81f7129612cc33e832d22ee26340ad887c83ef01941bb81f7089d084e3ec85db250a158cbc19469007a3ddc0f0875100aa1f6ca6a41f780ca12cc17883f3129607dc485852883ef019417884b307e6035c4a590db1282236438a83212502128ca6784750e76506429d96bf138507ce00a80d70b8e019417881f30b9613fc1f984b312961654a3983cd130e0dbc28241f383ee005406b806507e60bc401a894b096614441e181f320f60ddc109832f0a5107ce33e90db078645dc4a0899920f6261c66a8df7042a083460a81f283ef005406b806507e60bc4259871709fe07dc19782a98a52242c4a541f780ca12cc17880350e421c8c1bb867d07e612cc288894b0b5a0cb44e1898d130e083443e8c150af61fca0f9c32d1c1228b44a496a081af019406b811883973a5c91d81ad9e7e244a075c4b3078617acb388bbb0a09035e03281ad05e203ac2e584ff089e18e428c83f30966252c2ca90db0bd624244cc85051e72476c3e38bb504b6251c40e873b0da6035c72541c992960fcc25985eb000e4eb428241ad80ca0bc407585cb07e614644a584b309fe51cc86d8a07131a22544cc852912720f34259849d0e2e141479c91db0669060e25990db13321f2c2f583df2a9a1412047c08f03961e720aac8bf1d9e28f20a9c9391b421a543498811041a10ec516865b10f903ae032801505e203ac1bb83f30966252c86d8895000e1b849d68c170a0a08e452740eb8a32160433e83f3096614444a5832d21b60f0c4a0899919aa37dc79c881d0126251c414887b01ae054c3dd85f520f626344c381f110fa3054a33818301d5054e1e1832d0e46032479f89871a020d4460a81832a7d035e25983f312960f0c288809701921eec2fa907b131a035c10a8939087d03263918538812f0f0c19680e11a0100e640891d905d62fb401c4095a5024d941ff40698c320afa032c0950006019487487a312ee01a41e78b6080d301a400180650f4625f44a2897507a219f466a8df727ee00542c090e908e656cc2c386231026187415a86bb0f925054b36826b012e0f845ec406580ca030e0aa8ab680cb019406180c90f4625dc86d867d19ba322c26b8003123625d41e8897d128a23e46278069002a1604a8a8cd51bee0d0479f88cb10222054036889d0c4649b479d882910f623ac3e582a907be06c40d681c903e6054c56681f71535054e3cd837102a603aa0fbd54d08321364300803483e701a43d1800312ee337448d867d1916135c86d951512ea0f444be894519aa37dc1a08f3f1196188c9368f3b0f9606c40e4881110c625fc495875d121e196c0f9826b03ee3b44237879c83e71f2c1ef891b0eba204432d886d1c0a40649418a6114fd07264bf892b0eba193c4578edd15d5054e1098817183e38b420f87e281cf19f466a95151582337464584d7080e2af474888cb019b01b4936880511ee4aa2064c0690186000c3d1897719ba246c6458065019223a455a40c9958219f43d1897719ba322c26b897507a225f44a288cb1e722ad2061c47100cb01a4001801515962d84073806516c21e8c4bb8cdd189e025c3cd934d12fa25144ba83d11bee19f466a8b8f114e2d4c57c8f391026024c423887b01862b8c9288a4f1fea31d4123882681872d843d1897507a219f44be894519aa37dc5a98f39012621ec409897719ba313c04b879b269a168c135897f19ae229c3ae858106ce07cc87e85e5054e11ac2128d670afe2a5406180cd019220840a983bb077a07241ef8c8683e715ec176409796c21e8c4bb867d1f7a2be2032c7a312fa25144ba83d11bee2f5c4bb8b530eba2cf466f80650aee15e457c87a312fa25144ba83d11bee19f466a8977189e33744f68f3913fa1f9c1068d710d2e13d40f940658cfa243c711833113da2cf40329255142901a60018069012e43a4239c7a3079e25da04bc069012e10b63d189770dea2ada138c24f12e9025e239809700d2000c00a87a312ee337448d80350cfa1e8c4bb8cdd1916135c4ba83d112fa251466a897f19ae2f5c5c784c909b63cfc1388c2f24da18b44d187cb07be06c457585c705221f6453f8acd02a6109c06a954d085a167226dc4c91569135e39187bb0582)) (q (ReplayFast.packedGroup 6 0x7fc0b392e1261a066c0fb86748443016436a8cab2142005cb428ce11f5e5e743e6969300b21b54110873508ca407a110c0590daa1e3c3838802834b1b5465580b50b8e57ec0d280a10c6e166c2df8057246a088417641a58daa32ac00b87cd05d9050e0aa83cf015d04ee5838aff08e62bea061c0c315f903160a1804b048246ac35f40c3986e0dec92d40af815e0464057894b09660fcc86d890906ee030c01a815500b2031425181a503b61f6425990db112a0cb41bb8637027608242e994db02520aac33a856106422724308413b8c6e076c3ec83770b8e2e4c1c486750a0a18247fb889b0a5103160ed87d9129612cc1f983c3065a028c02c83a1026a10242278903076a00f4a85813b1806070c0e28f5d0822066c1ee40af815e2c340578ab721be2b94057c0c3006a055402c86890eba02bc4dc8acb158a2ad40628abb03a22af409a8ab90eca0d3e70b8425192104d60ed87d90ac604d20e8c56f2eaa1e9499c90e312ee24f464440c5958a076c3ec805907422ae423987a3157a25d431b85c717262e3c1c48675156618244b5889b152d02be0618155034200d432180590d12031419680af21be27b45b08b2f0ade0d3c58f84730f4e4a1c59e89770d0a30dc59881d10f7e2a520e8c7a712fe335c4bb8c4f01ca521c6f9835308860b044898815109a21740e8888904310d3e05790df165e15bc5b089ed03b61f642b18135167a1cac94081e915621cec4ad8c4d1aee2b8c06a8a95024e3d72057c1db0fb2190c2c083a121be2d8458f8473167a380c31b8389172619d4571860926560c7c44d80af077a1ea42df40af963e11cc59e8a2f156202bc4b58981152903163ae8af9018a0d3a09ac6370b9e19e2062caf903b61f640518059074210743d186370b8e25dc33a8c8b0c124cac3de8d29063e0ef49bd87a914d6170a061c0c31296046402c8155006a0fcc06284a30966436c4848895065a0ddc09a840914e2113c10482ab0dda061a155c529145e3fdc50d8504841310242598a3b076904d602c8155006a0fcc06284a30966436c4848377026a0696708844e826b05543ec8059018a107c3048d292656171c3ec87510d0e156c32980170556148c2de40c58dd6061c08c40c3806a055402c81a5018610b40628aca815f0cb44f6813d14362b8c4b58895189e229c8158eaf06a63b8c1048175015e47f2062cb0d16c22c7c3d1897517ae384459e8b8f07a225dc57c832d026a05442b792871aee37843428a9501aa03143028ae2826b1f645b087a312ea2e3c1e88af90b8e18249958d29030e1bb45178ab112d604d457187c90f96286c39d86130d0e403c2ad8a6a885b030c0d2803502aa0164344875d085a26e45628ab51572385c3d18c910e2a25d455b83c5078e253c5c78bd70fb21d443b284f509e63844b6f8abb157a2a5c995896b29421a1c5598a7b0ca640c2216c1a5006a055421690df0fb201643ae834f0c124cac6488d29063e0ef4bc38416834b00d406181a508e22b1455c8933157911c6238849d96c22cf458f847399ce3842238d0df083b2bcc575893315cd06960d28ab7034a2c340d280c3006a1d7421d944902aa016488580d5083a21b4680441d8b8e1664231910122162a4c31a8d3308390696061803502aa0164344875d0fb206944dc8acb156a2ae43d189771916107c55d846f8eca1ee43de8425878a0f1c4a741a5818600d40aa864300b210944f68b6115f22c7c2378b2f0ade1e9c4bb897512fe30dc6278b8f19ae2cc40c386ed145e2ac44b58ae314362a540729487009621c422181a5124111be3ec841e884b055406180350eba109421dd0df069f270457487a7069e25da212c7d900b2107e2e3910b0b32440426e8d3308c61076273872b0ea21c4c9ac94648187030c0aa80590dd6061a1ffc2592c950f3e02c86d51e2e1cacb05891e8277158c09d43438fb21bb41908bf5030d0b8686d8999112a0cb41f094e3247e3cf465b429fa9324784109c6ed1d89061e39583c082ab084c14f8409006a14640c3856f0c3212cc1f986af0eba252c2d6915902aa261a14fc2e10427084c5818187006a1abc3ae83710f49084e1a1875d042600d414f8b1d165d0a7e109803500b2061c3d2897507a231d4a0a80b5053e4942109c21300b20bb40c3437192fe24ac4ba83d10c321f1c7228305213619ba176cf17131641d2109c321030e1e9402c86d50425061e176800712960bb4003818715dd0d3e2b78d7703f1061e1769415030e0bb40038ae900b21a243ae87a512ee322c3de8e17058a25d41e8897f1256426c1828c37199e25f44a28ca1000e2a6cae08ab51e7e253c27a92f30b0a163c3cb80e5069e372449842ed85da12cc1f980590dda252c4e182071a210bb617680c282a3054459742ed85da0d0a1b5cae915f204fc575434395820d045a942ed86420164376818706860bb456543438eba0dac86f8343165d0dae3ae8ae906871e9420e8034830f061c170c05907e60b84003894a85c3046419086ed0a3212cc4a590db124a2664170844f1b561cec3958b9c85c3252c154c6ed0e5628ac1018182830f01641548007030e1e940f6c97507a252544e08af315d62a6c3e58e451a4a1cac72c8ae7100a0dac41e41878552001c55a82a9000e50540c3805883bf25d41e881de830f1d744e08af315de2a6c3d1897712fa) (q (ReplayFast.packedGroup 6 0x4eb455f917280d302bc00c80e102460fcc07383b5072e14a408c834301c2048c073806906ee0254251844f07e612cc5a4890906b1025600a83f3015e0ed408c8397012a14a2073c123023201a4091844f015e0064070814901ce060c517818906ee128c20483f3047e2424538803483131f640f193e90bbe125c042816f002e03f42ad97191a5253520c1c0af003203840a486eb0bd200f41d081e3030e049c60181691f3e54b20a4c0e103c6039c0578019002a177c0c18a2f055a02140b782d70781048e07080af0032062450486fd068602bc07081890dfa28240348123157a29ec56280151586562c3d0897d12ea354c4a283d11bee549c4d38643015e1d7404a8ab908ea20140a48edc83131bf409e8123159601a455e8ac5137203843ae8189033a1bec55d419d815e04f400c836707422ae44d3814c831301a40918abd134e048c00a8ac5015e038409e8069157a00641b3814d1572060e3ec8188824703840578abf0dfa066c073c7d9064202bc00c8291034e078c9cf87710ab61bb400a85df2e3219ec037941881c301a405780e707e61464227863902460ed41cb852902320384376832109662d2428c892513321cac109803481c30fcc05783770966006400a82f101c211d45a48909128226642d98d130f96042411c8c0881c30bc42c085110966252c33e832d21b60f0c6b4892513321f2c69289fd12b223144c687251272222c43e85790fce083434c835701c20322091c0e7030503ce44f88a11032072c4c6898717fe0f440ce85b281cf01a4057875d0dfa03cc4dc8ac1158a3eac55e80e71586048c5048a7b06421bb4114805715720a7423a87a1100a3b7411c93fb12fa25d4086894507a22f5c35e8e450c3508a6057806901e62b14091875d01ce2b0c50486ed26622af45608acb04fe2f0a091cabd15823eac057801906ce04f4091814d1571048e3ae80e715862b043778abd159609fc55d40e7959626e43d0897712fa25d44bf8cd1128a0f4449580e681e701a4057801906ce0e6c09180f3150e2a2c547861d04520534541422989361874057839b13622a54344875d0e5639645e1833f0f0e3914186877c81e702bc00c80690dfa048c55f80f304522d4c597875d05532fdc01a4229957e03cc10487a0842718643fe420992ee436c1b58aee81e71bbc37683210e56461c51586a70426118ca7c80f30452226c90d82b129161d4477f82ec824702bc55f80690dfa006400a82090246066a104c39b06ce082414bd405167a2d840a68b1e84131e844bb90db15e60d9c104427390622c52104caeb292a2b9c0a6c8050de1048e37c812280d301a4104811907e602bc00c8049076a0e5c294834306ee0bc4057801900920fcc1da83970a5212cc0578019009200543be90db128210ac02b814c841301a405780190dfa01245048209158a0d0c56589b9015e0064024803515861df43d0897712fa25d4645894507a2094e47484ac841302bc03486fd0fb200640248a0906422fd43ae839b152a26c4104825304e61bec5e142738dda0e8418b87e0841302bc03486fd003201245048015085602bc00c86fd0092015c5048015139625043be839b151e2a3454a814d8fb20c845fa8751084e11ac2d48d130472111414b8baf1306263cb3e871280d301a428c814d041200d425983f3015e0ed41cb85290efa16b44c688ff217a0aa4204420980d2060e1bb83f3015e006401a8155827a14642598367129609cc8ac90db04d60f8c1f2899907464c5c40c889e829b01a428c837707e612cc0578019002a0bc433e8155076a0e5c2948119006a18640c182090946104c39c861909660ed41f985110efa16b48ac832d078643dc4c683e307ca07340a6888b1032227410a835684131be415f85c90fbe2f9c2de85590555060e0c1894a82ab40c46b385330c7e071480c4069815e1bf4104815514121bb4190803506aa2b2c0348ac086ab00d405786fd02aa282419082090dda0e6c5458a9500d301a43d0425384a61eba176c72b0ea21e3a15fc483090e4e7caa6415584121bf40aa8acb158245cc3768321057d05560aa813d0eba00d41768b5313b2101459242ed8eba0bb45fb8b2e85db02bc00c836722fe0bb2186d0db1332249487b926d0c8d0bb60ef87a0855704cc31f4209841226e45618acb2b162b0456287a112ee25f44ba8cdd191625141e884d7156a09c664588e91e72232a104c01502aa02bc0cdc7a1139625da0aac0af0dfa319c00c4143957e2ad2061c4831e9102be1048155018602bc35780350eba066c09e814303a60464176829e8337066c3d2827105550bb623f843b15750aae2d3844f157a2a1c6f18b20853f4ce459e415182a22aea0cbc6d521424e1481a96f30896005c2478533270219c433c878b032e34a2077c2370fb2078c9f480ef07de049c5fa84111eba0c7c6ac40ef8daa428400b86cd2de6156c130848f0f1653e469480ef1eb9055602c80af05da08240a18059015e02d446d80c30d5e00d40aa875d1136182414f8119283e0c344ba42219e4e26da104c059015e07fe9d682ec83ef2b3486f8ab2834b34a41aa416798ae48345c58aea8187050c08c805902aa02bc01a8143034a08840b38ab70eba1e944bb897f19ae50c40618b0c83370fcc104894a82cf18dc05086d5272e174c0ec81290c66170c9e88083145e) (ReplayFast.packedGroup 6 0xc4bb897d12ea25fc6458c4f1cc20f445c7892b024600a410b81cb03622b6454c8ad10a922cb41528f95036a07220e5c069169e2b7c5568f3f0656083c79d921713e2097c84d8930824725d41e8897d1cc225dc645806900262bbca4f8a9b138242cc57385491bf63e5431181c88057004c01583cd003100ae009806900062dc401589b915822b1c55987a512ee25d464583d11e76488495a881914322ad2015c7a50026000c5b8897712ea322c62790db07a22e3c014802b024606c64d181b08393434c79f81a683634ad4869861f15de069e91081818302251a0a8c0b517e63ebc11c873b06f21f1c0848a0e824725dc86d801316e22b32032c32b21b60f8485c403992ce0e3c6b0402b92ee436c0348af48027004c0158069287500ae0098acb00562a541cd806916ca2d843d18977189e2be46c7826b12fe335c4ba83d112fa25146a98e6100ca1a2401c864320ce161c3e48b8b2d0e06d49288123167a2ed407e8819163e21fc47889e903122cbc278854a82471f240da861304d6190c0918b1f02a22064049884b10fe219464181892a0a4b1a0a8c9ed18b24b2c28f84a5077213d439441238b9e0afc2de402b80d2004ca1d801315f2048c0158b3d00d22d945b0803902a200649288c2a82a309ac1b3815f01fa2c7a091c01300562cf45b08b5b0cfa2b2c196806920ce48ac3d0897d12ea25141e896cb0b4a1f1a015c03900d2004c5b28b61105e00648ca8ae28027004c562917f15e5004e009802b156903f63d08975100a0f44b43886e8057004c07e89b9006a29443d04013806a004c1cd8399003200e4015812302a2352a0c4c3b906221daa0a8cabf21b6272c0af841c824745fc4d6402b80d245fca5e4029805200ac60989bc812315bc6f1406fa1a640240d64013802603f4023c7a313722d42009c0fd007201bc00987a312ee313c86d8d2b15e62a6c5758047159a1cf44b440478c860d9c048401380de019407e803900260efc3d18123071e25dc4be897510da322c62790db128a2e3c5eb902b097a434c6958aeb159a011c408857515ce1ad44f4815082470d9c03780fd0072190c048401384d601bc07e80390c86069c1df886d0f46062404884bd12ee25f44ba8c8b189e39841e88b8f21a634ac009923f02461cf495a84290ecd069e3218367077e02463d1897712fa25d46458c4f21b639844a283d121a634ac5758bb50e7a30ac2c38631107a476417586bf08ea12f4454406f81fa00e403787a312ee25f44ba8c8b189e436c7308ca1128a0f445c790d31a562bcc54d80351e7e0e3c489809110da2b341218c65260606c4607895f128d02461c78913116e190c1b3873d1856161c31683eb1bae090404884eb09421afa037c0fd04d601bc1df87a3071e12f44bb897d12ea322c62790db1cc20f448698d2b159a048e39e92b5024501be07e8039077e1e8c1c7897719163cfc3d18977189e34ac64590d3122622044ba83d112fa251473090db04d60194344873d18560c442c383df0ed626b4aa687c308324384037418980d21e8c25e897712fa25d46458c4f21b639841e88b8f21a634ac56692b528f6268c39e8823085e048a07ec069158e003600687a0812b18c41f287ca80df2054408885d01f900e60378acb00722a541cd809481fb086471687ea80df01a403789b915822b1407e8ac6829301a4a4f406f80d200e4037839b15222a3c54589b118d21df2037c34101ce0efc39e806e81cf01a4132403981ce01a4a1d80e7027a052434f806900722b044ec8ebf169a2d3c56c8aa72676161c3d18c2b041e25f41f384bd128a1afc1c7893e80731a7c0348039137243445628ab3158e2a5c7a885871f3a30ac12186230c4225dc4be897f07ce20744a38c8b1cc225144958bed224606a417989130a92546c3de40398d3e06240d3873d1ea200e20d3cadd15560cac3d1895f097a25d410783d11e7648841c7891480731a7c3d1873d185625dc4be897512fe161c6458e61128a0f4449586230c423cfc86981a90faa00e44f8419d97da0bca0c4c69f00d22d744f28adf155a1e8c195824318ca25dc4be897512fe083c25e83e907ce322c4a283d1125625cc498894704be244a0a4c0e7000e050c073800702922bba0c1c97507a201a4a00863a829301a4073949f2b821cf46158f5107be4064a1b40efa14e1362073c0e701dd048e489880f0f021daa077c0690032048c077925116c230ac5b24123803201a45628ab3158e465455a40ef80d203bc75f8aef29c62b62077c069003207dc86f87d50f4a2bcc57a897712fa25d44bf873d1856322c73083d1125612f40d490d30635039e07780e715822b140348ac7137203f66348ab481cf039c077c06904d603bc58f8121280a1b8a077cb6100d22d945a987a11e5e2584371897d0a4e25d2073c3670f4225dc86d803501c3077c57740af92ea0f44a0e897d128a39843e39403036a5004aa487f1166621bc23a8878812b01a48338b5300df0ad401a4069815e01a4070809500d202bc00c823705a201bc042d4eb0ba20fca037c0af003201a404a82370fb203bc0f1801527d202e42ef8497145e05bc04280fd2142005c03f855b063e1a1c33d806f26f5038637e874d0b05025604a8069015e07fc00c4095812a02bc0348019275a0b441f983970a320d9c00a85690391025605780690032)))) (q (q (ReplayFast.packedGroup 6 0x66c0a880150bbe003404880350aea189c06d87a112ee25d44bc90db07a22f5c57889c10699036e58b8ae70e2e0f0c5dd9670812301a40068015000e2744575954b16222cd486d83c30e2e51cc4ae8999131a261c8ed89391116305401a802502ae21d406d809102e20b9c1068c0a81b70acc10a932b06ae342434d409190ea24e41e18153087e1a04098402587ca0092014c0910052004c001801d00d2001c32180db13722b1c55e8a7b152e1e944bb897d186e322c7308ca101ce2ae405a86d91576543c0fe912318be1312073c7a512fe335c4be8ca112ee322c091804b01ce4ed43de40db812200a4009801d000e190c06d40e792ea0f445da804b071e044c489814881b701a4a1b80e70f4a25fc66b943112ea0f444bb8c8b00d2036ca4f9437153629fc57390d3176a012c089838f035a05264ba83d112fa328424c89470f92476422641138f4a25fc66b8631022502460348035029226e40488ac6829305240148035003a060c3d289771916434c03487a512ee322c79f897507a2036ca1b89c10c4e39140b04183800e078c0098003016a177c517816d0f4604244ba8bd700d226dca1b416180d250dca2894090a490526014814881cf01a4a4f80db15361e8c4bb8c8b21a62704001849b016a514461181fc8053007401480e7157a29ec3d28975171e004c001968302c22aca073c029003a039a0c0cb3915220d2456f40e78026000c36d826b01ce5a0c3d289771916434c4ba8bd7171e0f444be8e61189e437c3ea886d03ee29fc575944f242e48fc7ab8bf11e6e4c0c0498947047222144898f1d06221d9a014c01300060074034815100522b1c55e8ab30f4225dc4ba8bf111f20f445eb92b51db61fdc4758181071e1d020c0c06900522b1c009801d000605445598abd0f4225d41e892b517e23b6c4098847103a218c5c78977114e09ac2108ab48053004c001815101ce00d401489bd0f4600a45288acc82a3096cb7283d927724c520a1d50f0a49007603480070026007400c80ef157e28240718a0b156903be009800716e2011e00a8039845e2f3200ec047006a03bc01a8047003a07dc014c7a3097a25dc4ba8c8b189e0f445c790d3005200e2091c71f06161eec1608f8481df26e4048c23d0f4500e695a89a3007101b636d808b27a218ca032ca510f45011e00e8069000e2b1c56f804700da2a440488b2b0b8e0192036c01d000e01a456f8ac70ba601960328af4808f01a456385a3000e190c1708af4803b00740238013000e000c071801d16e201a401a812300da0244a28406d96e226c453c8a850f4647d44b3856f12ee0e3c6488c3711f20f2c1e4806d0fea23ac423925b1cb648dc1a280ee824700d400980070006038c00e8b71016a171c1178b930f46005c4bb897f05ba322c86d8cd721a63cfc53f8ae7286200e431687a312fe335c01c93fb2292012c54d40e396e25f3200ec01300062dc40a440078026007400c8003000e2b8c0348b6516a62b2c07194050f4a25d44bf83d12f7224ac91092b5103a2fb40918def163d048e59e86af093602d459787371cd63292071c069000e2b2c00e8ae30656004c00c800316ca2d4c35785a301c62a54000897d12ea39846a983d1171e488495a8f3b103a20645f6887f02462c7c797912121f22ac40c4873b279608e49818375028a1fc4675412380d200044ba8b8f07a200640018acb15c60cac0a8943a81c7004c00e8019000e2b8c3d08b5312ea0f4479d80e30b9a0e1a00ec069000e2b2c00e8a951b0e25d41e88013024650145e0943a824701a40038acb003a2a54009839b00062dc4a1d402b9f5e06c439d881a803b001c5a9806916ca007458f87a112fe24ac009802b280a37ba015c069257250ea00ec0071596004c0bb8013000e2d4c00190b3016a1b6459e8bf9165d001e003802b080e01a45638ac1003a37ec55c401d8056007400c8013104a45ca015c01d033600ac8bf8aee80571e84009801d02ee001c0a1401d800e01a400980030f4a25dc4be897512fe33446458e6107a224ac00e89b915822b1c2038abd1d22391409f8abb016a2ae4603926d034e1c7c3dd82bd1b49007600380690f4a25fc66b8975171e0f444bb8c4f1916004c0c19431003a00ac5a78ad915162ccc869832b256a268c5da8f37030100ae3d2897f19ae50c44ba8b8f07a225dc64580030d5e00ac05a81a3024625fc49597a11bde2b420d1c0690f4a25d45eb8b8f07a22b7c548940116720cac90b89a31f12068c3e3402b92ea2f5c5c783d112ee322c03481c91fe100763d2897721b62bbc0c1801300d2001c00187a512ee436c015836712fe335ca18892b12ea0f444be8d531cc2322c00e81cb15222c6c55694011672012c3e58e452296452441e41c9824606de56a813f15a5060e3d2897721b62bbc009800700061e9400e814392ee436c0a1813d0305050ea4a8dfb15cd00aeb728aeb15de1cec7a8401d816a0822003c02b000e050c0158007156a00743d24123a56a268c0e4401d8056001c577812312ea0f4400e81b712fe335ca18802b125625f473089771916001c0e5ca9b15ce15247ca81c90c4637ba0dbc02b029100760918013000600ac03484b9016a1b647d7848b0e761b443e487c706020f7c30981b1032207942fc81b7003906c624586d91b5e10cc2e241238056001c3d2813d0026) (ReplayFast.packedGroup 6 0x1e8c4bb8cdd123625d45c783d100da00642e38027006a168c0378085804a13246078adb28fa0ccc1f08a4f001240ac1db406f8b8e0dbc56e406d8032171c01380350f4625dc66e891b00b101a600185c7172657b404f8087002e181c06985bd0aa61234a6e80aa80b32944001805909922c142958b5680b3000c583852b16b9009e001966d15e62bc4572843d064214ac01385992656385c1e987152f0e54ca013c7a312ee3374190867d086a370c34b8715040e4a040749161047255b448c8c108033168c00c8027008f27b45b08af916b62d4c57192510cfa0ccc12487a312ee25d445383d1171e31d43e48cc11e72293c7fa8093102600241db887b108e429c40081f12579009e00c8027006a1e8c4ba83d1008e2d2c5df8ada808f1e8c4bb8cdd123625d41e884c9169a18646ca402795e627045668aef15e219f43d1897712fa25d46688cdd191625141e884d719aa3cec617829b006900662d1801915f22d4c0138015152a2ac45b08b5b0f4625f44a2897507a237dc5a98f390cfa33540498885103a2fb4650897711f2011c39e80350c3231d41ef83810472467c768804b08f640ac21183b10c01011e3d1897507a200a674f8c10804f2c3400187a312ea0f4401a81ef18e900663d1897719ba246c6688367006a038400c801d800e28a45a5401994a213241b88b4c802b000c1338e2e801b2c1c4e28b0515ca2c0c3d0897712fa25d4645894507a2468c1384007867a000e0e38015000e0064001800d003a0214b418528803b00340018069002a001c00c81510b290036001800d089e01a400a8007003213fc1f984b305e21c5c00e83b5010a14a4412894b0946436ca39853f121226644c691db006a189c2ba89b7213a404c42d401d80d2000c09e8595000612cc03484ff05e21c5c006844f002a001c00c836707e609ac41283a31296128c44f90db0a7e26648ed80951031003600a800d000e0064001801d01c62dc4013401d800e006400a8047001900560018015076a0fcc006801d012e10244a5844f054612ca00ec003002a0ed400683f30966252c00e83c30812039461a8034802b01a4001859500060ddc00a84a30052113c23a806909fe04f439e800d000e00641b383f30a2212cc13580970746102445088a30ada01bc8718e57131a261c318894307a22684049402980d200340038019000620bc2ca4015801a000c0348015000e00640af8594802b000c03485ca801b00540038019001a000c28c806907e6016422780290b29005600184b300d213fc1788717000e00341f980590c720054042852901d6252a00ac00300b218e422784b300d213fc1788717000e0064006851907e604f400a84a30a7e3ca439d87450b2a0d9c28884b304d6096c1d186d308d603ca00ac003002a001c00c800d00d22dcc2ca405980060034003801900da021402c406d801a01a4003801900064ae42ca4027810a14a2006c00306ee01a42e58003001a102403484ff0e7a001c00c83f3006a14640aa86190ade0ed4a4887c6801b01a400184ff0e7a14641f984b3001a01a400184ff0e7a14641f984b31296165486d8027054225744cc84a30f8e1fc43e44059879a14a2009c71d0a8a3bb2003c03500b2001c034800307e612cc2ca894b21b62664009844f0c4e48342f5873b2dca1412009c4b321b6225436d8b710a0a538c62f8a4e800f01a400184ff07e601b420480071296113c1bb851109660cb486d83c3133202548ed8bb50f5a263444585e106a61a0c34280df00b5001e001806d081201a427f83770e7a001c1f984b30b2a252ca718505105e0ed4072801280db000c003806d0121025e0018091889e01a427f83770e7a172c1f984b30b2a252c13589e921b6538c2518941133211d469d809523b62ed437b406d800e00762e3800300d2172c27f83770e7a0fcc2598595129627a486d94e3133214143e387c9105e184c1ef85bd2a9a123422d84f70b39001e03480030b2a000c1f980d7000e007431c84b30a32113c01485050bd6252a014c4b32dca252c39d8178803b12cc5b885050ef612cc39d93cb0472252c5298a4e800f000c0348595000601a427f83770e7a14641f984b3000e0036227838d1b55001e00183f30966001c204800d076a03944a58013865a41ca006c0030a3212cc003840904d601a427f83770e7a0fcc288813d0fca056400684a30a92402c77686230e3a1c7c68189130ca2220449489231cc20f440c4400d800612cc03484ff06ee1cf41f981210ef61412003c00306ee01a427f80d70542128c28c854904d61cf41f985110966001c1da894b012e436c4ae89990dca0ee40d491db101d001e001806909fe0ddc39e851907e612cc09e894b21b6538c4cc85690f8d000e009800d1596000c00c8abf01de2cf43d0897507a22f5c1b68034800701a4006943b0026000c003800d167a004cb4187a112ea0f4442c4007801a2b2c009800700d22d94001968315c60cac4f68aed163e1e8c4bb8975186e313c1e88b8f13464ad400e8b2f0052259c5988765128e244c0368a9525ee0b04172406d8db649fc0364029801a004c003800300d22d94b418ae30f4625d41e892b515962e3c4d185a30c86494465b401d801a004c00380030f4625d4b418ae30b8e0e1a006c00d00d22b1c4dc8b6c801b00a400c801d00d2001c0098177157e)) (q (ReplayFast.packedGroup 6 0xb1406f84f51cb503ae356800280db000c00c806d15de036e2e39463271601f467d40cb876654ba055c09b06c501b600387a319a22704514803480d3398c00140478e7a38f200cc019161a00640364027aaf219f44a295270676495497a968711de0b6200cc02716b62d8433e8019167a2be43d1897712ea23e41e880350aea189c91e8299121d00a659e8af907a202545b0968717ae2d6c33e89ed280a00d42ba8f35245655e4065402780060064014802716aa2bc459a89dd15b62ee41f08c2b16ae0334546843d00d1009e0148019004e03ac01380db0052006433e87a312ee25f44ba8cdd186e322c4a283d11236135c6fb84c9008d009e06d80290032009c4f08af315ba2cdc594811706660f843d2813f022a25d41e88b8f1615009e06d8029003219f43d1897712fa25d466e8c37191625141e8891b09ae37dc66a80270c86011c055809511d230ba023caeb159a502457481170a81009e3d1897507a225f44a28df712ee337433e8c8b09ae246c61b8019004e09c402340db8052006401a80db01d72bcc56e8af7166d036e0018019005200d406d87a312ee25d466e8bd712361324b368aeb159a10f43138e3514fd036e00387a512ea33441e8876f0eaa1f146ca965f0e1a17b2066c7a5172203e2055c0db15a9016600185db046500a600c802916aa2bc459a89dd00b201a659381d10069016600c802915e200d40018b55166a11cc58b80690bb6189c7c589dd0f46161c02c873b2b623d0c3ec82950d0e4cac0ad4069800e2cd431389dd16961e9466885ec805300640148069006a2cdc4f087a312ea0216528824e80d31e8c4bb8cdd123601a4014404796662c947da814280530d9c00c966d15e62704575875d0cfa1e8c4bb897d12ea25fc6688cdd186e322ca8a894507a22f5c49584d71bee549c01480472812050c574404780060d9c21e8a7f02fe00d2014caeb13822bbca4a8cdf1d22033441e4019810a00a400c85a316c22be45ad8047165e2b8c33e864306661e8c4bb8975121e15bc06d40858052168c055864301d62d5457889dd15b61e944bb897507a22e3c04280db87c20ccc1e88b8f01b63dc2075c0ab0c8600a400c85a301d627845798b290f4a25dc4ba8c37191603bc8d1806114a207e2077caf315ba0f8419983d1171e365406dd2171982036a075c7a312ee545407587a312ee337448d806881d7337433e8c8b09ae246c61b801915d200d406fc0070f7a1ec492d402f841600bc47a89be81b748fc411402981be00645978af901b62c345ad8b610f4625d41e880eb20ce00a2075cb6116b61e8c4bb8cdd009203ac2e78135006a54642b7829300aa5c7421a8e5a81d72a543ae8b6116b619f43d1897d128a25d41e88cd51aa625dc66e89ed0c862c7c09796531afe081c38a8257156241c4017820b09e610042a740df81be2c1406f8b070f4625dc66e891b00d22b9406fc01901be2bc45938b550f4625d41e8968712ee322c61b87b916aa00d43de8c0f0ade00941e383c50b0a13d4b3040df8032036c06f8af3165227843d189771916468c0758b4716b903ae3d18977186e25d44f08049151e00d4030c56f24b655e406c806081cf000c14a87d917ea039638a87510f21037e3d1897719ba246c06d801901be01a4001867d2cda2ba402488dd220e0154099820717a2307c57384350b9e5464b8e40df8f4625dc66e891b01b6006403480030cfa25dc66e966d15d21f6414a832117ea047c3a893a315cd036e00c80ab16c22d6c5a980d7965e28c401a40d3a73e0e02055c7a312ee337448d897507a2322c00c802701564fdcac28e1711d23ce498b968718d2251c0648b568157000c00c80270f4625dc66e891b12ea0f446458c3701562d545a58b272d0e385c4748f39262e32444a383bd078a244c27a89ab0b1d02ae3ae8019004e1e8c4bb8cdd123601a45a682a9165101a62648034804f001c3d1897f125625d41e8897d128a25dc6458c372cda2bcc5748aef15e21d746fb87b9262e32440a083051031006600c802700d22d8457c8b5b156202ac571925129dd02ae2e387a30156025c58640ab92ea0f444be894516c2419c5ef91c30f8d025e3ec80030b8e518c5c98097273e0fb431a84dd285656e430382232815025e00182950b8e518c1c0903d00fa25b4adc8a5f010d01a6034806d80da00d2034c069004e1e8c4bb8cdd123625d45c783d10032168c01a809714a200940428add1b2a0ccc5c5862b242e19ba04bc003006a25d41e8897d128a32844bb8cdd2cda2bcc54d8af1012e2b343ae843d1bee303c1219135034204d453f8a6305062b9a034c03500d201b60368ae480d3000c00c80350b8e2e4c01387a312ee337448d9463012e2944055806916b902ae00187a312ea0f44012897719ba246c528801512fa32842e3946309925a1c6078aa916ae2a3440c87d9052a21fc05583df273e1f2431a873b020a19e2055c00316ae0e0481e823900fa467c460804b162d025e00185c728c659b4034c7d91e861d441e082050559009e00c802716c22d6c33e8af913da190c2d187a312ee25f44ba894507a22e3cb438cd500d22b8c1998f71149e48fc4878247178d01a60348b0c8123000c113821f26560bd2037c003064210f42e39539066e32d42b0860712da1aa40ed84dd28322e8c074406d938a2c1c2648b04804f) (q (ReplayFast.packedGroup 6 0x1214abf40b18006006436f80b502fe00fc90a87a512ea25fc1e88b8f17ae335ca188183030e06240668003003202d40bf9215007e1e944bf8cd728621b7c4ba83d1171e2f5c0c18189030e24ac4be8ca112ee322c3ae849b0d5e2b6456d97a1234602c491d88e91c8a29844898ce50a42218444085b3061e25540a29015153106263d28975171e0f444bb8c8b16662cd456a8b6923463ce491d88e907c2485c4898cc1128d061e5458a7d19962a1a0c1ca7f292a2b3457587c71b823e2439d846b2e1a27ea0bfc0030dbe05e41de93711312157c38a874d1aa105e6001885f0dbe145405a93ab06ba0ae411882cf04a105de61b815f03f22caa0bad4a700050586654800282b3341c001401b8ade006a0a9c5310005017e02f8b4e82771e8c089c3a912ed03160a9811280db000c71790ed01fe089499b929900cb167c22d94f880a3101454240118022000a00cc01900da2c3200cc019006a01b457289c500ca2c2200cc06d160e1d7401a806d00321a240628ae5138a2bf42b78c911c2e1e8c1e283c712ee25d4668894f07a2176460780252d0e05d41d680511039031600180191a361cac3ae8e59000600d403687a312ea0f44607897d128a354c6508cd100322b944e2813b153a2bec01296871cc6024c5408885009603cc062919f160611ac35b85c72106161a07ccd1b000501b6001801900da2d8401a80f920ce2d940ac8c2b056a161c1ef925116a6189c59e814907020e0c32482392586081c11580c30e7d056600c806d006a03e48338141056a2d4a07cc00300da2be45b0801912ca2ac407c806d006a1d7400c815902c204840ad849c82c32cbc5fb8b5282b3000c036801912ca2ac401a8b6102b2036c1d0843d025a2cf458f8a9515c615d44884159800601b400c8965156200d457c8b6116a618640ac8ae312d637ac7b8415980da00d45a98619003203bc59e81530aea1eac6e28e4882ab12e40a1940481f32b8c631896a8153000c9b88be480f7078c2e9816c80db00d4054807b01f201b400c81410f4a25dc61b815f14a22d7459c81d1165505060018f8b19f6118c03e87311182034600194970d5608ac1d940a980f603e43d2897512fe33441e88cd7006a1dbc75f8b13223a03ca03dc00301f201b400c86890eba259401a815502b2169c03d87a512ee25d461b8c8b171e057c0a088e90f721ef4054858480f7000c0aa87d9052a056c0b08079800601ec03c81e107aa03420b0c00319f61e8c4bb8c3702be1a24274875d069d057e5ac89cc8143000c14a85d50a1a138c297939f0c820284021952482b7000c14a89650dd6041402a815b00f60f54ae1903d08aa4e7c24084cc82b7000c3758eeb19f5056600180190f4a25d41e8812d02ce1cec0ac81e107aa040430487630b3e116c055819f030d056600187d91a5205642319371034a01fcab080aa82b3000c694935f0d5608b4995807f0b3e158404d84e30a1904b600187d9052a3e2c6948cfb08c6181c9af859f0a1a026c26f86ab273e0d6c208840f03b604b20aac7a512ee25d46688c3707a22f5c3aa876f07c21f140ab81550006259408985a72dae522466780f282af2b644de80f282ab000c3d2897507a21dbc3aa87c512fe335c4bb88f91f1633ec2748c91077a0eac87686012862147449e415380063e2c1eb40ab8006118c22d86a10155048e0018d29292d044e37581050a1201545118003020a0154375937119f6570c22a84d304ea044c352410580061bac42840f98b4601b43d1897712ea322c1e88b8f020a00d401280f9024651ec315815106662e2c90b8ff50012455c40c881d000a042c2b78a190dba19ba0a8c9bd14a22b7a091c01900da1e8c4ba83d1020a00d407c81230006052432487a312fe335c4bb8c8b0d12030ca188a51163611bc59540c3800605242e7961517260154774951908aa030c2de84cb1c02138c330865f273e54720a4cd4f1275048e25c812307be050c1f0947b0c322b620a1c003023e33ec03e838120320e0c09992c303ce08ac7c141238f9231d475f40f9800600d408287a312fe335c4ba8b8f12ee322c036801912ca03e40908123028223a43de87b90ade0f143ae86892862179c72d414196525184a6841318dd604d40c341238eba1e8c4ba83d1004a168c09e8009137a101456941218006259414a80490c9223748838ee902661cac0c387510d425064700812c81f3000c4b2897f19ae25d45c78977191630dc66885a30242048c88e80f8824725d41e880251626002456c412180061ee438a896502421924774812328620f54079835f23262c92091c003252e3a92090c003203244ec133874f0aaa0d7208fc00300f20f540c98be52ea100264ba8b8f07a225dc1f080091715045e67d8002822b0d7400141138f0a0942082c7a3003200d408280db81b6000a082c019020a032e0018f8b19f6037c065800320b2142c307410580060064034897f19ae25d45c78cd100da2594a1880ef01f303cc56c933b149d03ce0038a2881df000c4b28f8b19f634a403e846326be3ba451580d389c6380436280d281bf397c001406d800e00643d1806d12ee2bac61b8c8b01be2ba4baa8e4f0eda1ef206fcaeb15e625d41e880df006a5b5420e83a115e9037e0018af3292a385457a896503d901b64e087a312ee30dc645806d15d200d43de87b90ade) (ReplayFast.packedGroup 6 0x2600287a30eba00d400c86af06e22c0a002c0050012038400c87a312ee322c01a86af00d5002600280e10f4625d45c783d1006a069c00480030f4625dc6458cdd03b206943dd83bd21da06b20eccc210515069e00180e1003e076416d800500321e8c4bf8cd712ea00d4357851513ae03fca1881a704f9076600280e100321e8c4bb8c8b006a1abc0ec806bae7225dc61b815f14a201aa0ecc019000a018c07087a312ea2e3c1e8803500121e8c4ba83d1068e054452883e1247a2742031c003013a3c3caf6809f0eae01f4270871304020ac471786c0800b0064070801f000a0b6c0de87a312ee322c03141bd8a2a5e941c18aa5020e1d5cbce4063ae721e8c4ba8b8f07a200d40048975171e018a002c0e100320f342d180048323000c2e39463012208bc9e7859900ae159c934801704b24eea004c0190d5e064457a40058f4625d45c783d112ee322c01a80190d5e5ce40a8802503223fd4004800514a1038650980e100321d7401a801f0d5e06f42d387a712ea093c0e88b1122e22cd20e8cb0f009e2c820e4c74d0dc20c8495784f916c506f60e8800301c21d7401a87a312ea06f421e8bd7171e0f4400c86af049e072403b8ad4837b1e8c4ba8035003e006435781bc83a300640d880e10396038400f80190eba00d435787a312ea06f61b881bc8397000c7c5874d0fb210f414a859328be1a1c4eb82b100fe026c2718712837b2ccc0278b148363000c37085f081c3284c07041a380063d0c3a686e10f9a32ac734979d002e5d6c9a240e1806a1d7400c81a3003e03843d1897712ea30dc1e88b8f036215bc0de856f0f4625d45c783d112ee30dc3ae86af00ee2b445d58ada837b2b9c5d58af0836300643578ae900ee2b4a070c003003e00640d881a30e9a1d7401a836701c21f6414a80490d0e1e44a2f81bd06ba4b0c1fc8382837b4c44118871304ba14b400b40e180321abc3d18e1712ee25d466880e1186e322c3de82c5037a15bc04c840500c200720dec371164906c63a686e1064232ac95784f92d5d068e00184a917ba068a0d4c003037a072c3039370834700d400c801f034606a43ae87bd077a06c40e5c0030e9a1f642e381bd26560c7c34394210ca605ec24885bc83631e8c00c86af06e21e8c4ba83d1171e06c20dec00303461d342e3822f221616648b0871305f2305c36993af23de026c280926926b106c600c86af15b201dc57741a98006004400f80190eba1abc1b380970f4625fc66880e119ae50c400e87bd0f720ef41e380c906be213406a897f19ae25d41e8837119062a9c54588711629068e3708321065e32ac5a18e74832301dc56f4181800640647038261016603c40de40b1abde000a03bc3330585007e00c80b1016a007c01a81810b4e1e944bb8c8b0f721c54b8d843500ed0606001801901621b642458faf0da21d640c0819116d64a520c8c0031f5e1c24b804181803200ac058c0b10276007e509801e82ef06a4574401f82ee02c400c86af034600d40c087a512fe335ca18801f032201ac0d6c97517ae29440e44191800602c400c848b035a1b643538225032106b64ba8b8f07a225dc64580192e722dd40a8405f99a203cc5778a51169d007e00180b10f4a25dc6458cd100321abc143805f0c8606b40358a51003d06b6373959c830300d40d18177016200640d880550f4625d45c78bd7035a071c0c081c900c7054452880631fe9072653f8acd06922baa0e3c0030bb6122c7498c052f621f6c043863728c62304acb84e70eb208d20d6c0b10f4625dc6458975003202d40d697390b920dbc0a841b1834600640d880030bb61b9c04f8f8b0c0e11742ae88b90122143412a87111cd106de2ed834a8363006405a80b1176606b200fc0b10f4a25dc6458c3709362bd45748dff159a2baca0497552a1e007a0d6cba11c2e37fc38b8bb88347000c00c817703461e944bf8cd7286200d40d686d908be5c6a0d6c0b10f4a25dc6458cd100321abc02f8907034e01aa02fc7b901e6017a0d1c0030032209402a8367016202d43d180350266068c2ed81ad0b2601644eb932b0c0e026c2cb83d32816121426586670cd229220d6c0030bb602d428a805913ae026c2cb8485099d068e4bf8cd719a20384a188a5101e62d3a099cc05120e04cc98a879e82ef000c00c803f1d9a20340d18176835329445954177814a006409e80b121664c543d2935712ee30dc0af803502ee069e70b81a594a237fa0d1c003101a12247668045016a43b471783d325de4e6a0cfd639000501de3d28977186e5c5a029c0030ac61b7c2f4805300ee4f6c2a88485033e03c478c40b1816200643ae86af242a1e944ba82c700690686001932b0d8e01fa0cfd0a126ee005a0cdc8570a2a0764093816901e2065e2428d56830f096c4dd40b1803202c43d289771916061a0c4c04114ce54ca0c3c7d90e9a1a2c01841839712087404340b9800602e404e928082ff000c3ec88250172217c21881971f3e0dca058c0b1030605fc3d2897507a216ec7b94183816212d400c87a512ee322c3dc87150dbe1d349d68d57206a1e343c583230abe0b24b0e40b18006006436f80b1184e00fc3d2897512fe0f445c78bd719ae50c40bf8183030e062414386df0e9a3c5c83a872b230e0be410096fd09621b5a0c4c7a5031203340c9c1b715b105fe90a8018828b))))) (q (q (q (ReplayFast.packedGroup 6 0x1e2c18c874f00cd02ce001814900aa025c2e781352a325c740598c030a0e4dc430883132a5502ce00185cf026a54640a480552e3a1f64a8384dd010e4e7c5f7903d08a23ba2016c003000a1d740008965003a00d4062806f012215bc059806b1cb61e84016897712fa25d40288c8b128a0f441ca88e915ba12b456d40b386421f642b18041026a4a04072873b1c32537c30983df0fba541a048cad3072a2a12037c003018a0c843ec85c728c6024403780e9288a02cc0ed8389013d031600185d303c60a4442180c5038a0fdc9b88561274a2fea062c0031486210a00ec0050642039c72740058006000400280c5003a3e1c01f81ed0069036653f8395159903160028001006a079406c80c503db1e844ba8bd703ce09cc5a641e799a22c4c079839d136903663d0897712fa25d46688cdd128a0f4448d80f319162d2c57788e901b10796001800506ce00d44b2826b03ca2d345a58aef13b22ccc33e87a10aea189c915897d12ea4fec8719579067625141f283e30ad507963d0897719a2337448d80f283bf468c46541bba73e5e2ca7f8bef29f105ae31280e8800b00040b580051f0e04f43d08b3b02fb2a9c1c98ad8800b000c0b580050eba00044b281bb027a00d43d0897719ba246c202807728c205f20ddc7a112ee25f44ba894507a206ec0ebcad9072a2a2a0ddcc8b11d23ce40eb839515ba26f40dd8ada83af3ce464588e9151e26c454681bba62e278a0b5c0030eba000400e803502d603bc0dd81530f4225dc6688c8b0f7a0ef41af80d50816273407941bd8dd63c020ddc00304ce24ba0b5c7a112ee337448d816b027a005480c81f907be05f641f8b2482d71e844bb8cdd123633440798153954e0e74545401d800600144b287a112ee25f44ba8cd119ba322c4a283d1123600d400e88e901e603662568b4c80ef000c2e6809f254a141c92b4067ac9a53fa00cc0030b92027c2af845d037500160008aef000a2b341ca8b3e800b0d9c57787a103be00d2000c00515f2006403b8b65000203640a98ae324a200d414f83af0f4633048ed80250fee2354409884f10561f2439d894718ea0ccc58f897d12ea25fc6508d53171e335c5278ff516ea08e423593cb156228bc11d8b0d000e04245a985a313da1abc03d8a950096042c8be90f90fce1d8421c8a6f00ce075a0a9c0d9000a000400c8035161a054c59e86270f5625d41e88bd70715054e001970702a64e741d783df0f9231d439d8a9f16a5054e001838307024064084823911da568c39f40d9800a01dc5b2800115f227b400c8b5b0f4625dc4ba88a707a22e3c8ed80d915c649441998f711716293c7fa923f19821cec4098093103a211c432887b02a609342fd8a2d03ea0eea0a9c333100207d415382b700ce583a06cc005161a001457c807716ca000458f87a312ea0f448ed803512ce00944a38b5b13da00640668b3d0c4e48f405e8099165d03360de83cd05b500ae001825b18de4ae49d7805702fa041a000c00515f2006400080350032036400287a312ea2f5c015816a80032c340018ae3007e2a5400080cd12ea2cf41e88b8f09162dd206cc00515f200643d1897507a22e3c01a80d915c649445c58a4f247a1cec11c8a171679036601a800500ee2d945ad8af90032054c4128ab1165e1e8c4ba83d123b6259c012894712fe24ac5eb897711f2337406c816b967a33d499c40d98ade27b448390b316a605ac54a86192052036460d8a0504220fc20a9c019006a00143d1897517ae0f440998b3d19ea48f203bc01901c20014586800516b601dc0a98b1f0f5625dc61b81c38c2a00d20bccb5307a22d6c4f68b3d280a337c05e933d13f9054e0028077165e1d7400c803502a6309c9288183053d054e58e8b5280ef001457c801900ee1e8c4ba8099006a0f4463a923d16a62cf4701809706de2b8a04cc00307be4944772838107060984084815313ae035447640778006006404c809d00ee02e63ec80b880ef00143d18975171e0f443ae8af900321abc09d807715c504ee00186df10be238c0bc859300aa4dc442b82b927c255fa04cc00515f2006404c8b53006a186461391f715c5026694082ee800b001409d87a512ee00d400f81c3161230dc2b7809903c905ee25a8d390d910016001813b000a1e8c4bf8cd7006a070c0bd86b328622c243d181c303cb29445724083a57e08ac04141e180061b6c4f941c382761e8c0e180eb806a25dc6458c37003e1ef41de80ea80bf00d44bb8c37003e2fa402f41c383860014721800283af273cb6041c3800600140bd801902760a3c0d3800308c64dc41af800308c64dc422d809b044a0d720d3c00326be1a9435593792656167c2cc809b1c820d6c27181a6835b1acc00141a78cda09b20bdc03502761e8c0bd813d034b017c58989d882f725fc66b813b2862017a09dc00501c2006200dc715003504e60e194fe824b000c36a89f281c31b540cf8f170c4a2e5a05bc385070617141f790b08013000c370809d0b9a075c07f81250ee65a6431f4005800a002409d404f9636013c59c401f939a05da004c005006a00243d189750eba0ba400c4009806a001400f87a312ee322c004806b12ea30dc3ae8b052346271457e806103f101ae5738ae92d662bc2004c0050272007c00c800900061d342e3822f28c62e4c7a18a89092205ec9ac8523016d) (ReplayFast.packedGroup 6 0xef41ad832307be05a42dd81f3098103960018079000201ac00293ad161a2bfcb7f80e501fe43b471789d728464cdc01082611376119c2ee40e5960609fc57e407980d6001400080792dfe026680c82ff2e6a3b4c0958c95030101e60c38ee518de00acb9a945680d7000c00280990fb20a5402480e500d61b540cf817f00f201fc6948f4b0f1617543a98139214101ae07280050002026402493ad026e01940f28c270f4225dc4ba8c371916057c01a811b00d60e748d18061154104de00180e5000a026402493ad052a1f6409e885f101a078c01a875302362cbc59e8627026e24248c689b708d604243658db10da63d7407d80f11e86139434386c4826f2cbc42f812f0092391c59e40bd8f424fec4ba80bd13f9046e00286af0eba1e844bb8975186e057c0fc81d081cb000c002809900924eb40968f8b019f3d0c0e540498006012404b80e5179a028c3a984930c6a29b46d880cf016d026600280e10132001409b93ad0002046c57c8b2f00ca1e8442f897502f22c7a08dc005275a000408d8099026e1d7409e87a112ee334461b815f006a07e40798b248133000c0028f8b0132236c67d4099800a4eb409b8001029a0194a02885f01324fea0a6d3ad0236000c9d68f8b101a3b3407f8e2f13ae4c44130852d27ca0e1209bc0050002039407b8065000a039400080f7023701440a94105a42a001207bd0191d9a381c09583df27f6184c9c840e58dc233bc1908bea81af054c028806595620e7454a40518f4200760f38034800b000c0008005003a53140e980510b6e019468d8ae5160e2c14567867d066625ea032c0030206053ca62405180020194a628103161a01b49b4875d138a0142036c14f000501962d1806500da000c0008d1b298901b657e800126d22b944e28b07160a2c0c56787a127f625dc4ba83050c420f445c7811a80cb000400c8102803b0014000801d00ca5bfc0368aff01422c3400087b52dfe04f43ae80508143000c07f90ed1c5e0b549bf406d85fe265a032c005161a03e40028b07006a1e844bb897d12ea3374645894507a2246c5728253160900760028b0d000a0074013803700025bfc57f813d0eba1ed4028c035080a2bf201bc0012dfe01b4006402d80ca0592013c0012dfe481c17f901900425cd4769812b231e18f200ec005003a2c32011c0272455007600280f90019006601b8002800b0004002801d152a0e741ca8ab115c60064011800312ca2d8458f8029165e0c843ec8bf5052a2d6c01a856f0fb21d443c887151ad500a600183210fb22fd414a809f0ea224da011c003000a006458f8001003a2a541ce8ab112ca2d6c3d08977186e070c00180050002007454a839515c60e745588b530f4225dc4ba896511f200a401a81ef107d00660028001003a2a541ce8ab1072a2b8c19080e5000600145b08001003a2a541ce8ab112ca2d6c5a980d700060014000801d152a0e54571839d156225943d0897512ee23e401482bf00310076001800515f2000400e8ae324a20e4c558896506a210f4062945302b90076001800516c2000457c801d163e008c3ec843d03c60a540a48035165e4fa459e945329c238443138909121a337461b8d53128a4744bb6802d1562014407b807919f601f4082918726be028415889c70eee04da082c003086a11642c580d51eba4df4a7c40a180064d7c0504051963e2d84b29826f1a2900b60018007163e2d844f6826b12ca2d6c097867d01023592011c367000a2be400e813d16a60a5c19a9018803b000c09e8b6113da00fc022810506ce2ac45ad867d003a10f40f187d32a1600d45978b3d28a6184c4fb80231212250430b80c7136e545c0848b851eba06ac06a8fac8047001c61b88f9121e36dc3ff833b06720bda00ecb6116b62d4c06b8003008a00fc00a90ed1c5e50141e992ef1ce24fea002c0030eba0004002802d003a00d40118f87027a00fc21e814c804700d400e802d0eba000402887a112ea2f5c01185a7029a0e7455186272ef5008e011801d00a200b400087a112ea00d4002875d025a07940f6824f166d0146000801d0046015401a802d000a1d740ad803d0f4225dc4be897519ba322c4a283d1123601441ce8aab1552094c54d403d80060a542ed803d2656181c1e9903d28160d7c9cf82230b2e5c8c04d403d80061f64942805900423ddc3ed937128220d7a011c003000a0d9c01a802d027a10f4011803c829b1e844bb8975186e2f5c0af840516522c847088b0e807b1d741258b2916422c3c313814c804700d40168005003a000c21e803d180604140f187d90ff6184c2d381f500461ee4902898709aa0f443e583df08221f740fe4023800610f460187d903c61c540fb84fd03fa10441f7875100461c4a0fec3bd07f2386c39d87130c4a0e020fbc003087a300c79041f5aeae4dec073940e83cb2aa41ce8a8c803b000c01680050002259400e803503ca05b4a2081ed16be4a020f6c41d0f4225dc4be897519ba322c4a283d11236094a0f2c003006a00b4002875d027a10f414883df27f6092c3138b2082db2a3c1ca8adc826b000c9b895392a665114181940681cb1f64253402d800600143ec8001005a03947c3803f0ba6078c51780e982da04a402e8319082e10541de937107be086c5fd40e5800600b400287d9052a025c09080b3055a1e845bf871501ce)) (q (ReplayFast.packedGroup 6 0x2cd48678b2080d72c6c5ab90cf1655014e0238f0f001208bc031404784d60014000808500d6014c0b687a112ee25f44ba8c8b1cc20f44a3d808d11d25a1c67686c30e7a011c80489bd0f92244c40787c30ed5023606c800080d700140354053827a0024042808d00a6022c321826b015e00143d08977186e057c4ba8bd707a225f44a28c8b019603a45ae8b3715ba28648ed8edb176a2062074c0050f4225f44a2897507a22f5c0658d532d0e03a45e4905701fa2b52074cb1b29f6503459c874724aa1b3a065c00515e62bd45758acd15ce1cf472887c8815f002402980a98006174c11581e301521cc435585010a0e11643398a41010e0abc14040538006023404280090c8609ac00280012cda51d4029922d008a5cac03580cb01471e844bb8cdd1236322c47480a3000e1e844bb8c8b19ba2d745aa9009088e1c5c32c92188147001c3d080af12ea0f445c58f7107c225dc64588e9171e3374b4395b1196e19f4a8a81b3146e3592046c08500120014000806d01190216001826b000a0d9c04280e901462d8457c8b65167a03f4b0a8b1e8147028c078c00501d61e82074c003014602145f283d326e20f5463b822b0012207caf694332aaa4a5c961808700ce1894aa686e9206e0ff41fd8535138e19da051c085001200140a0408580120014b368085245a1e844bb897d12ea33741e88bd71236028cab1856d0196008e5b08b5b0cfa008a065c7a112fa25144bb8c8b186e25d4a8780c599ba246c1e88c8b267a02543d68b5d03be2d5a051d22d0f4225d41e8897d128a25dc66e836704d657b403380a30a1e26bc0628b6116b62c7c83386e32ca62584b4392f1036a1e22062d22d0f4225dc66e891b2e5600d4057c56f14a245c45ab40858006000400280092cda02bc7c5809f00fa181c460832700ae5c7c45c85c70f4225f44a280c50006001404f80090c0e00047c5807d11820c9cb3680af00ae5c7c45c87a112ee337448d85c72ac65cac4ba8bd7006a384404240af8006001c1b3826b027a01140a4814f073e558c91687a111461ed44bb897d12ea322c4a280af018b2d8483394e12d9502be1e8933d012a024c3d6968716b9002600481e1015e000406580c50f4203a406881d681d302bc06580c501cb0014028c7a1027a0142065c0af0002032c03c81d70f42034601a8cd116260e540ab40cb800a032c057826b027a01dc3d088d112fa25d46a983d101a22d4c9288b2f163e04bc5b28f2f1e7233048ed8841095d0346002807700bd032e00180af00120014000803f00f22ecc02fc05f0f4102be0048ee518de0f7c3d0897507a21f2439d80af0eaa00d2057d39d06fd01460d280348013001400080510012075c3d0897507a2080ca3d408d81be014a045d6150005014ea3a83952cf500260018051000a12e413583670116014c5f2811f26e2023424f80cb0f42002405740cb88c625b4068408d8006014c11580510116001425c808d086e1e840a192c312ea0f7c2df83d118f9023600280ca8117000c0298be50de60c92029c00527ee1e84668897719ba246c01a861901e61b8a028c003000a01440298e790f42017c035cb6124a22582029c051000a59b49fb947507c20cc2028c003008a04f41b3805100a62f941de87a1191e0a5a029c00300a20d9c0028045027a4fdc3d08b3b052d0146002901907be01dc3d0897507a21f24004c05f20cd0016000800900d60014028808b298a040c586806d00a64da408d408b80025314600810280a7000cab48f4300a501460358009000a12d42db805100025314081874d00061b84bce8e6901e2022ca11835e81171b8404581a30f15022e13c856480a3000c00094c5161a040c9b4875d011621ac2dd8f731336266447f815f006a07e457e4009800600240358001011a3e1c01f8051087a024409e811a80a302340358051000102860be809112ea064c1e883932b350236001800900d6001400086e1064202343ec80e500f2028402b851b0f261e548508135013a142c0ed844b17f502860c5818900820ef439d87bb014200d2072c0030fb20c843708045087a0a4442193710ac23cacae390a1038a1752046c005001201ac04680c51cf61ee438a81c8818b4944a0293fa814304740b3408d80060014004806b007e0284284874d0dc203140cb800306421b8427c9371011a3dfc60b84bb05121e3c1b2975b1e85031600183210dc213e49b8812527ce0ffc18e85510c4a005c03f81d518c20314242961d08d21e0c26940c5899e13443c184fa814325540014009800601ac00080091f0e00fc517809101421f640f185d301d10286000806b001201460be805101232ac41c98ae28013000c00286e10642002404887d90306015c28d92d481230004035800900f2001404683210dc2041402b82e307fe06c421b80911956005ca4784370bf2170401a8491272656b40df976880f32b8c1ca8a948013001403580c50012000c022812500f22d4c9288b2f025e2df401a408d8006095497d407980060c8402286e105c6393a035c00100d6001403c93ad011a5bfc0508b0d027a039408dc11b0069039600186df0bd2066a046c003000a00040358079275a5bfc25a80e50daa067c94a8127145e05ec694808d0d4603ec0b7869d0a79049e00186d5252a067c58696ff1f3e26ec15c885711c2098ca5581270372) (q (ReplayFast.packedGroup 6 0x26c00140bb9c5e000a057d463000502b6ae98002813b027400140a3ae02000a04fc09f00050116022800281430d7c001409998ee000a04ad341000502469ec8002811b001cac44085a9ee000a041c5dd000501e680b800280cb502c0014061a6e2000a02fd257000501669ee8002809f1924001403fa586000a01dd5dd000500de7c580028067275c001402d8202000a013c0ff0005007e07d8002803b001c1d2400d87a6000a004c22d000500161128002800300040028009001a5bfca628b0d003a2c2457e801f004e026457f856d0f421ed44bb897519160f445eb82de804f0024572401f801200740028b09161a2c1c00f8aff0f4238543da897712ea18c43178c8b07a21eb4572401f80020024006802729890076001800100120034a6296ff01fe38bc87682d5266e0f6c0ca801d02b24df4517802c803b000c0008009001a5bfca628e2f21da4cdc07f8b0d000a275c00f82db02ea007200fc0030002002400694c52dfe43b471782d507b6065499b80ff161a001429b85e31c3a168426184c70cf6007628a8036801b000c004800d003e007463b8be52846066494b803308ca405a019c0032c2a007200fc003000200240068103003a08ac63b961517ca53f432a810100ae026c72a83da803b0004004800d02060014a36825b1dca31bc412973528ae07040158e13092a4e6a006c003001a5c1c3d08009161a0014089400d801200340e9800500650036004800d161a000c00297070f4225dc6458009299500660018e2f21da4cdc9de400d800600240068019045631dca7e80d50d5610d457e836913bd0066002800928d900360018367027a002400c8e79029e140c006829680131e840008009003e0074032800501d5007e00480050002007c3ad87a1006a00ec048815114a20e4c4da403b95be0e4c55640238006078c39995dd0ba6077446991052ebd007e00f801d000a008c57c8b2f007600fc0718b3d015a00d44ba862717ae4fec67b9088807f203428786af16ca2cbc5a980ad01ee25d44bf8b3d280a0f445eb892b15ae391404a8ae080770014011801f003a00ec0a48b3d134e1b8a01dcb610dc625841ef815480470074078401f803a0024000802300ca079401a80050f4225dc6458c3712ea5ce400f87b923462fa438b80610809008e001803b0c860014004801d000204f4027875b012200fc011808507261e844de8adf15aa25dc4ba8bf119160f4404a87ac8047000c0028009009e00fc16d8a2f004600ec0f185d3164601ec0b788d30252016400180172d1e5a4c17e835b0819016616d8493262a1b2a027c023101a143c01d81490d5e001400e804f13da2be45ad8b2f16ca02b459e897507a22f5c8ed8095006a189c05e8ae0809f008c406850f0076052409e8005003a1e844bb8975186e322c1e8815f006a5ce40bb8405008f00943d64023800600ec321801d00120014000966d245a008cab181490fa60244a3a972b0726028a011d22d0f6a1e844ba8bd707a225f44a289770ada008c64588e9018900ee0028009003a000401d805f00c900ee00e800511a20024000813d00761e844ba80a107a22f5c1b380470d5e2034287804f16a62cbc5b2940502f22cf479c91db08f9013e00e800500bd011e9fb9563245a187409f86e28077002400087a100760244068817c8077001401d87a112ea0f444be894512ee322c00482db20320f7c9fd87c90c261cec023939d0d95011e002901907be1f24ac28b772b6100ee0018453007d00760018009000a3e2c0238cfb08c6007488281a6803b1e8400080090076054c00e8064808f000c004800100763e1c0328055000a079402386af01ae00e42c989d7013601443d08975006a39f4027405180063e2c2ed80591182181c1e9940b090a28cc333866913cd011e0329669073a1bfa01dc0030012001400080ff007628bc026804700d20d849be822d00a202447e18b6127ba2034231869d00d702943ab97d280a30024002803b145e0144026c14b0005011e00180050012000401d82db01fe004407280911f862d84001851513ad00ee01d8002801300140008047009a00240f0806a8013000c03c80470012190c135813d008a0784041808d16b62cbc58f945322e1020e0018045008e01e40f0808316b62cbc58f96b30069023600280010f4225dc6459739010b001c3d08977186e057c4ba83d112fa354c4538c8b19ba02148b591db14a2235c80488e9102a244c451839f07c23dc45808cb716222cd40d784470e2e1964771408596362d5c59584472a7a468c47480f48107000c0228079008e00242e980850db6020a042c0050f4225dc66e8c8b2e7202140ec8b46810b01e400287a112ee04f44f28513165501e6001804d008e002400280012e0e01b4035c079288239f467640538006064499583d328e101360018047000a5c1c77283df104a1e844ba83d1009a03348e6404d80060134023800500a62094b8387a112ee33744ba83cd0d823b941f78c6f1c2602ec61b815f19165ce40848b4702be2f5c58d8b571656503459c91a32a7a55e44748bcb1ae50136001800700a6011c787850f1dca0f7c12d970706ce00241358005000204f40228149073e227c451880b009a02140358af8810b00143d0897719165ce4035c7a112ea0f444be8d530f921cec369846b00d6476c40c80951622) (ReplayFast.packedGroup 6 0x184c33a94db0ac21842037c001024a049c344875d0a321864b58801d0f8e17dc16284a3133e0f1c4a7892b204500f6000801501ca14a401a80290812252c1bb803d024204c428282cb094628bc0374071824a049c1f087d903c601ec0848129243a017444a88970632243c20b83bd03f501be0008127024a090c1f0856f00d20ed41c88ba921ae22543428c371916229c8af8bc480d304943ec81e300f60424094921d00ba225418c8c8b1b9e105a01ec127024a00041bb87490e8e005439580e50a5200d401484090ade252c28c861901e623fc44b925b0b0a035421a80f1230e1aac0818207007a141416582431ee2487425b85b900ea1c0201ec0a11dd2034c030401d80020494093851908121bac8c38435003a4322014c0010232000400a872b1cb200d41bb8029089e15d401780010e56396425180f90a5206b409683b512221412017c001024a049c22786270aea128c28c80711af500a6000894b002a03bc06d80690a0a0b2c28c83b500020054072852907220ddc121875d07c23e446f68899112e1d1c3a48ca113361cac79c8e590126128c4428a4a802b000408c8001024a049c00a803506ee0bc433e894b005210242b7803d0a5200bc2278627174a128c03b806f0596180c13485e1126a1d1c3a48917226a543450187fe80ef0004227862706ee0bc4204856f0cfa0ed44fb80891d0a11e4047807710a616bc4a2917b10b5023e1f192fd2a2d02260008125024e0ddc227862705e227dc2b7867d0e8e1d2403b85e110aa16bcadf8917126a044422487ff226a27fa03bc0010c4e0cec19c885b00b626dc0b9890911f21ffa037c5630fb25dbc601806f1d9a1d42037c06f0e5a03aa037c7d903c64fa40fb89c7056208043128021037604540658380805f000401e8529006a00a4204856f129600541bb82f10cfa00bc28282cb07c2090c48790d7112a0e4490e83b502120224517807a805f0004092812706ee0bc429484090ade190c33e875d0166052425185ef076a01dcade90c91ad60cec48087211aa600ba01ec001006a00a420480150fb20ddc1788321007a113c3138ba500de129c251403d800210242b787d905e200f4165806f0c2601dc02092812a0e142c09a407780021024ae484a280df000409281270ade0bc433e82cb10fa245c4a582690ffe1cec3a3874902e205cc02089470946032481d403d80020c8420487d905e2039c5fa95ed135e35ac25140298002252c00a803506ee0bc433e80f5076a01bc22785750c4e00a4294803d0a0a0b2c1f08391175900f6000837705e203d402a844f0fb219f407b8037007a128c1568e870e76029a014c001006a01bc22786270aea005407a837705e219f401480ec80df000400a80f5076a252c3ec837705e219f404b85c70a0a0b2c05783e100de14a41218ba9113232844a28df10e763d0c16984a3055a0a0c183878c80df025c037407197fe03ca022d7670f8d00560008125024e0bc401a85190c320ddc33e875d12960054204856f031a3f1c02f84a3008a14a403b813d00e2113c52687b721c643140638f39048901de0008127024a10242b7894b0a321864178867d076a023c0798e1b10fa0eb450f40718bae20d2022c001024e049428c840900be128c2b7861905e219f43ae804501e607ac1da88ff10fa01c4785925b21920cec19c844111fa1facaf6872311ce019c902850f09b1017e0008125024e0bc475e801d91fe03ca00ac001129600d428c861906ee1d7400e8529002a1414165818d025615d41da844f00be03f40589190802b000409285291296146430c837705e219f403b83b5002a034422783bd0aea1ef44c6898710fa0f4445f829919bd01de0008125024e0bc44a586190cfa023cb5887c71c361c8c390899b1332267c1de83c71272250c47c892b022a2044a8b917b0d72081c516958f183e3b2403b408f8002049c092894b0c320bc43a38749011e1c8c3908077013e1f2c4cc899f191624ac16687bc813f049c09289f9127a0734707408f8002049409387490e8e0bc430c867d0f721fe44c68987133224e445f8f390f962f3c14c811d103901de0008125024e0bc4391872100ee26644cf8c8b125623a4047811a80ef049409387210e463ce43e586b112b227e44c881cd21e9007609281270002252c17880350a3218641bb826b00ee1414165818d07c23dc42be857b1336266444b8c8b0ff248ec47491a30192227445087e3048e3e441be801d028e12da03bc00112961d7403b809f09d201c60008125024e146430c82f10cfa113c2ba80f321c62ffc43e8f33018e35ec19c84770fc61f9c47889fd0a9a01c466f4077813e1cb403e832100ee57b4033874f09c21c4c100816a825f0004092812705e223a48d1889c82570004092812705e2092412183e107222ea46f68895112e1d1c66e8c8b133644d491d88e91e723582093c0010a21049600084b28037006c3dc4123805a048a08ec20b145a215208dc0c9128d044e31683e90f95041605d80691c0e4ae41308230800707740014103a6be000a080c60f000503fe5f2800281fb4f3c00140fb8a36000a07bc295000503d621e8002800f001c6c540f1a6f2000a075cf21000503a6ae1800281cb259400140e391a6000a06cc7330005035e25f800281a343b400140cb8aaa000a062d52f000502f6bad80028137)))) (q (q (ReplayFast.packedGroup 6 0x334031402d8016049400680010e2a1c5c05182f080531abc006c001001a046200fc001024a002c17885ef1d1d00560838e0100cd0036003800b0002007c282803506ee0054251873d0b9600a42948243001a3894227400d800e00042e5801506ee128c01a801f00520ecc2948a2f001900a60058125024e0004282873d01be252c204905707c20c544cd818f1a8a146447f8943089e0f1478380a914a9007e0038001001600d400a84a30b960ddc00f83b3004e00a4039844e8053001c000800b024a049c1bb873d09461024009856f076600ec2948ee90832252c9668c0f0f9200944fe87ad11ca26344c7898709b2250c73088bf26b645ec8918a58804f00dc062401f8002049406f809901fe01e420480d5077a10d42b7828d0f79003600380010016049409383770a0a090c00a84a30e7a172c4a5800d20ae0e444cc899d133e0ed46458e611256008c3728519061209ec6f74015800e0004092800b004e141401a801f06ee1cf42e580290812022c294802d089e189c9068e19008a386c4cc871f0e3a1a1447c8014805b002c0038001024a0ddc01385050b96022c2948243006a126c39e85a3005a1ee470c94df131a18ac31683e71286067440e402d8002001c00f85a306ee172c0458529006a00a4204856f004e126c000800b024a049c38e871f0a0a090c39e894b0596415c6a28c71133626641e38683128623e448986bf119e56a2014c00713d211842ed81a701e24414995802d0b41009e0038001024a002c01a801f06ee1cf42e58141011610242948027089e189c9068e191c36266c4cc871f0e3a250c47c917b0029009e00381410292013c061401f800e002c0928001024e0ddc39e85cb0a3200d430c96b10f8e1c5438f871d133626644cf8bff128623e449581610a52386c8bd80150812056408083b5089e15d430b8ef31a7a58a42fe910322a9005600581270e7a15bc3ff8185011a0eac52c83ad0d063f02006c0010a0a252c16594b28017001c00084fe800f00540708001023204940008049007a00a422780070a0a003420480350ade0bc43138027094617bc8648a4711f623fc2368bd7117e263400590890e1617fc3e083b502120ef40c281e3005e4dec7ae8529063e035400f8c4700fe13a451240278002005401a8029089e012401e85050e9a01042948031004e0ed2018c7d9002a1d34018872f0dbe472402c404980020494014800d0c72146401e844f000e141420480350ade0bc43ae82bb00be1edc3fc82fb07ce497449289990c8d00be3ec80150dc20c844218c6100ae076c07d90a10f2500a60928001000e00d4178800d081200a402484a2800f00040938125001a00543a68715005e1f6401885ef007a141420480350ade012c2278627219223fc003404b8002049c09282f1002a1d3438a802f0fb200c4251818b0a5200342f7803d0e42141420480350ade252c165805d076a0e4402590c92b7e484c47f868d10d222544cc898d000e0a140878b8b188204ba02ec001002a00bc0c5874d0e2a252c3ec8031145e00f4282807b00d204a411c805d1ec61b4cb8a945f26b21584b0e402f800200f4178800d081200d400a851900be128c90a802e80931ee43f68ebc807b000408c8125007a1ee44c688ff000200342048035002a309c2f790c8807b00040068015184e17bc20480350d5e1d7401e844f1b76093c47d403d80020494093800d002a309c2f784a3275a14a417887210e46102401a856f0d5e1d740248bcd0a32143c4a58ebd0c3223ec4808c3711fe020450e83d1117e354c49280c913f235244a987cf0bfa192c426874b09b2073c211917c805f113c00081250ada14144a582cb1996484c4cc4029a42a0052006c001001a0462013c41b1295003600a800d0daa048c46d806101410076ba0844e801b000408c8001004e14a44a5800d076a00a4282801d089e106c01a401d805200742e380af002a02e47a181a88053009c00e8015009200dc06740278002007408c80150dc20c849d6809d0fb24abc3ca8561026900760008119000200742948519129600341da82f1004e14141658035024a049c1c883e10c323dc44cd8999112e322c1ba8da92476468c474823b021622744088a2d14ae3f1a013c001024a049c00e85290a32252c00683b505e20054357875d004e113c2c98639006604ec04d84a30832012c01a8575049e03cc0f58f0b130e248c4338bff2346192c7d18913028e04344408a252389009e00a8037179a1d4c2498db10066026c7a18e0109ca115c389931100c90076000801d023100360008119000204940068505129603d428c8027006a18647b8899919161ef41de80a0803b06c400a400d800203d428c8027002a034405d93ad00663b3400692ef020a4ecc1c08385089e11ac3224015800204640008035007a113c313801501ca14a401484090ade252c1bb872b003a1f64017806f094629c423a8bff1076266c11c82430fa239c4282406f802a1cac3758f9f037a036403080e900fd00be00086270ade1cec3a3874903d2128c53884751212243452388f9128a10e43ff976d17f9007600e802e807b000400a80e50a5200d401484090ade252c1bb872b007a01bc09081310a0a0b2c2518a2f07c2090c03883b500960e445d48b9f112a219c96b896280e300043ec84090ade078c2e9800300e2) (ReplayFast.packedGroup 5 0x1cec3ab8657021253fa003c001001a005422780350c4e10244a58011004a021400381031b1236c2003c00d000e00440428019003a4e7c40694ff070252ec01f801700124e0c0ed80430d8a10342718060803b0044052801d022e0194030820101421c4c27280bc804b00340058125024e15b400892cd0d96009423587ad1e4e3cd200ac00d002205245e6804f014a1d5c31a8493016e5a9c00a86a1007d007e00680070022006402680270072164c04280ab034d004e0008125001a004436c80b5006a241c204856f089e046401d80130e765592009c00d0d964e142448144801f001c00084b9002604640038001024a002c25185190022047c01a8619003e10242b79347001e249c1de88ff176e028200fc00d0022045c03e9105003203142318103003a2f349cf8083070213f4362401d801a01f40354013800e000425c8119000e0034008811f02c6045a008c001024e049400582f10e2e0064294894b0022102400e84a30bde00d42b787b9003e26344c387990cfe1a042558995127223fc60a862b0c5a5ed484b858d1032024c02d80bf01ba227443d801303e21f141dd401d8002002c0938125002210241788035003a0ca4227401d80160004092800d00220bc438b80350f72261c1e8894b003a14140178f710a32184c5c4401d801a00040058127024a102417889070a3218642554011800204640058125000200d400c801d0946252c17887170a52004422786270aea14fc4ca802b0a0a3dc47e3899b0cfe1a045ff8b831f4500ae0058001024a0bc438b844f0576002c000812505e21c5c1ef83830f7204241104011801600040928007001a00d400c801d12960bc438b8529019a1414008802f076a14641c885c708050076000811900160004092803512960bc438b801d0a0a00bc28c802b0b6a113a015c00d00322e2460280910c6e01544c280d7265a02540e3401d8002003400380190266113c01b801d0a3200ac2c980550066014404d402b8176034416a81a0803b00040058125024e15d431382f10e2e44dcb5887f9130e1d0c4cc88bf0a2e48f200cc001001a00640f08118803300040058127024a00d4178802d12960064204856f0f7226344c383d1182a007428282cb07c200bc93b92b517163dc4abc8113198212645cd88751dc60eec1e282a6803b002c0928001001a10244128ea10945006600680070002252c01a82f1003214141f08119005600bc28c806d00a600741da402f8016049490491368057000400686e7006a00ac22781b7176500ae092802d05750066006882518de3b9412d81c127364c54017973507ea00aca148019260100be0068007104a)) (q (ReplayFast.packedGroup 3 0x3c1f08013002a006451780110ba6078c03d800302524c5408b8017004200140818115183250f428094dd0e260abc0434017801a01f409493150032038cb8a84e30d890056000800d003214a42518a2f0812004405686a5234a10d42358023076a45f461c90c880270004092800d081215bc00886d90026113c966923c802700345768010801f000400880190a5206b41da841b01b6113a004c00b0002001c282894b0a3200d430c8f71133626644cf88ff191624ac0048def09450026000800d024a004436c80b500361022003c00102320004005800d0032003c0098a2f0946007c2048015089e15b413b8035000e) (q (ReplayFast.packedGroup 2 0x4241d340038002252c0038505006a0024007840907c2004c251856f0596002c43e800d003228bc00885d300064414002400d800200a409383e10016225c47f856f00221a2400c8529076a0e4492d8585149e030421c823b0fd1002e0058125024e26344cd8cc1008d0016000800d000e002401a894b0a0a) (ReplayFast.packedGroup 1 0x1023200044a580070a0a0f841658019001200d400784090ade004c251800b11fe2ffc43e800d03c6000c22789b724b6))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2470577 : (runProg 6 (evenMask 217) (s2470577,get4 s2470577 0) p2470577).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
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
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h44 h46 h52 h58 h59 h63 h64 h92 h117 h122 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u126 := (R u125 (R u121 (R u117 Z3136 117) 121) 125)
  have u127 := (R u125 (R u121 (R u117 Z3142 117) 121) 125)
  have u109 := (R u125 (R u121 (R u117 Z3148 117) 121) 125)
  have u93 := (R u125 (R u121 (R u117 Z3149 117) 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2470577 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3339,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z824 65),Z3947,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1622,(R (R Z2300 u46 46) u61 61)⟩,⟨⟨(R u7 Z285 7),Z3546,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z975 u52 52),(R Z4019 u32 32),(R Z975 u52 52),(R Z975 u52 52)⟩,Z1773,(R u57 Z2497 57)⟩,⟨⟨Z466,Z3712,Z466,Z466⟩,⟨(R u71 Z1155 71),(R (R Z4093 u32 32) u109 109),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u70 Z1944 70),Z2696⟩,⟨⟨(R u6 Z635 6),Z3864,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R (R Z1370 u89 89) u92 92) u123 123),Z2117,Z2897⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3388,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z875,Z3963,Z875,Z875⟩,(R u1 Z1650 1),(R u63 Z2390 63)⟩,⟨⟨(R u71 Z311 71),Z3582,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1004,Z4037,Z1004,Z1004⟩,Z1806,Z2583⟩,⟨⟨Z501,Z3757,Z501,Z501⟩,⟨Z1207,Z4113,Z1207,Z1207⟩,(R u7 Z1977 7),Z2770⟩,⟨⟨Z686,Z3895,Z686,Z686⟩,(R Z1398 u32 32),(R Z2169 u122 122),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3441,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z905,Z3983,Z905,Z905⟩,Z1701,(R (R Z2434 u109 109) u127 127)⟩,⟨⟨(R u1 Z376 1),Z3627,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1074 6),Z4055,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1836,(R Z2620 u59 59)⟩,⟨⟨Z529,Z3786,Z529,Z529⟩,⟨Z1271,(R Z4133 u109 109),Z1271,Z1271⟩,Z2019,Z2813⟩,⟨⟨(R u71 Z729 71),(R Z3911 u93 93),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1487,(R (R Z2220 u105 105) u123 123),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3500,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z939,Z3999,Z939,Z939⟩,Z1733,Z2470⟩,⟨⟨Z433,Z3660,Z433,Z433⟩,⟨(R u7 Z1118 7),Z4074,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u117 Z1881 117),Z2680⟩,⟨⟨Z560,Z3829,Z560,Z560⟩,⟨(R (R (R Z1319 u89 89) u92 92) u122 122),(R Z4156 u126 126),(R (R (R Z1319 u89 89) u92 92) u122 122),(R (R (R Z1319 u89 89) u92 92) u122 122)⟩,Z2051,Z2869⟩,⟨⟨Z781,Z3927,Z781,Z781⟩,(R u63 Z1547 63),Z2263,(R (R Z3314 u126 126) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3353,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z847,(R Z3951 u93 93),Z847,Z847⟩,Z1629,Z2368⟩,⟨⟨(R u7 Z293 7),Z3564,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z980,(R Z4023 u109 109),Z980,Z980⟩,Z1778,Z2541⟩,⟨⟨Z474,Z3718,Z474,Z474⟩,⟨Z1170,(R Z4098 u32 32),Z1170,Z1170⟩,(R u70 Z1950 70),(R u125 (R u117 Z2728 117) 125)⟩,⟨⟨(R u6 Z647 6),Z3874,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1374 u89 89) u123 123),(R (R (R Z2140 u44 44) u46 46) u58 58),Z2904⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3415,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z884,Z3967,Z884,Z884⟩,(R u1 Z1659 1),Z2395⟩,⟨⟨Z315,Z3593,Z315,Z315⟩,⟨(R (R Z1028 u5 5) u53 53),Z4041,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,(R Z1822 u52 52),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z507,Z3761,Z507,Z507⟩,⟨Z1215,Z4117,Z1215,Z1215⟩,(R u71 Z1993 71),(R Z2778 u53 53)⟩,⟨⟨(R u7 Z695 7),Z3899,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1430,Z2185,(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩⟩,⟨⟨⟨Z141,Z3456,Z141,Z141⟩,⟨Z916,(R Z3987 u93 93),Z916,Z916⟩,Z1710,(R (R Z2457 u44 44) u46 46)⟩,⟨⟨(R u1 Z383 1),Z3637,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1086 70),Z4060,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1846,Z2639⟩,⟨⟨Z535,Z3792,Z535,Z535⟩,⟨Z1280,(R (R Z4138 u109 109) u126 126),Z1280,Z1280⟩,Z2028,(R u63 Z2824 63)⟩,⟨⟨Z739,Z3915,Z739,Z739⟩,Z1499,Z2251,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3509,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z950,Z4003,Z950,Z950⟩,Z1744,Z2476⟩,⟨⟨Z442,Z3666,Z442,Z442⟩,⟨(R u7 Z1126 7),(R Z4079 u93 93),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1905,Z2684⟩,⟨⟨(R Z576 u92 92),Z3835,(R Z576 u92 92),(R Z576 u92 92)⟩,Z1328,Z2061,(R Z2882 u52 52)⟩,⟨⟨Z789,Z3933,Z789,Z789⟩,(R u63 Z1553 63),Z2267,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3375,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z858,Z3955,Z858,Z858⟩,(R Z1636 u92 92),(R (R Z2380 u109 109) u126 126)⟩,⟨⟨(R u7 Z297 7),Z3570,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z990,Z4028,Z990,Z990⟩,Z1786,Z2560⟩,⟨⟨Z481,Z3724,Z481,Z481⟩,⟨(R Z1189 u32 32),Z4103,(R Z1189 u32 32),(R Z1189 u32 32)⟩,(R u7 Z1962 7),(R u117 Z2742 117)⟩,⟨⟨(R u70 Z667 70),Z3878,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1383,Z2154,Z2909⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3425,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z894,Z3973,Z894,Z894⟩,(R u65 Z1679 65),(R u63 Z2401 63)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3602,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R (R Z1051 u69 69) u93 93),(R Z4046 u126 126),(R (R Z1051 u69 69) u93 93),(R (R Z1051 u69 69) u93 93)⟩,Z1826,Z2606⟩,⟨⟨Z516,Z3769,Z516,Z516⟩,⟨(R u57 Z1226 57),(R Z4123 u109 109),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u71 Z2000 71),(R u117 Z2785 117)⟩,⟨⟨(R u7 Z703 7),Z3903,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1440,(R (R Z2194 u44 44) u59 59),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩⟩,⟨⟨⟨Z164,Z3477,Z164,Z164⟩,⟨Z925,Z3991,Z925,Z925⟩,Z1720,(R (R (R Z2461 u44 44) u46 46) u64 64)⟩,⟨⟨(R u65 Z399 65),Z3645,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1097 70),Z4065,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1850,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R Z549 u44 44),Z3817,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R Z1291 u58 58),Z4144,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z2038,(R u117 Z2836 117)⟩,⟨⟨(R Z763 u32 32),Z3919,(R Z763 u32 32),(R Z763 u32 32)⟩,(R Z1507 u32 32),Z2255,(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3515,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z954,Z4009,Z954,Z954⟩,Z1751,Z2482⟩,⟨⟨Z450,Z3689,Z450,Z450⟩,⟨(R u71 Z1139 71),(R Z4083 u93 93),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u6 Z1918 6),Z2688⟩,⟨⟨Z590,Z3841,Z590,Z590⟩,Z1336,(R u57 Z2072 57),Z2888⟩,⟨⟨(R u1 Z798 1),Z3939,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R Z1582 u93 93) u127 127),Z2271,Z3324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3382,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z868,Z3959,Z868,Z868⟩,Z1640,(R u63 Z2385 63)⟩,⟨⟨(R u71 Z303 71),Z3577,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z999 u92 92),Z4033,(R Z999 u92 92),(R Z999 u92 92)⟩,Z1798,(R Z2566 u58 58)⟩,⟨⟨Z495,Z3739,Z495,Z495⟩,⟨Z1198,Z4107,Z1198,Z1198⟩,(R u7 Z1971 7),Z2765⟩,⟨⟨(R u70 Z676 70),Z3882,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1390,(R (R Z2164 u105 105) u122 122),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3434,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z898,Z3979,Z898,Z898⟩,Z1695,(R (R Z2429 u109 109) u127 127)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3610,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1067 6),Z4051,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1830,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z525,Z3778,Z525,Z525⟩,⟨(R u57 Z1234 57),Z4128,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z2005,(R Z2805 u126 126)⟩,⟨⟨(R u71 Z720 71),Z3907,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1453 u61 61),Z2205,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z190,Z3489,Z190,Z190⟩,⟨Z931,Z3995,Z931,Z931⟩,Z1725,Z2466⟩,⟨⟨Z425,Z3653,Z425,Z425⟩,⟨(R u70 Z1103 70),Z4069,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R (R Z1875 u5 5) u53 53),Z2676⟩,⟨⟨(R Z553 u44 44),Z3825,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R Z1295 u58 58),Z4150,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z2043,(R u117 Z2845 117)⟩,⟨⟨Z772,Z3923,Z772,Z772⟩,(R (R Z1530 u93 93) u126 126),Z2259,Z3310⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3522,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z965,Z4015,Z965,Z965⟩,Z1763,Z2486⟩,⟨⟨Z457,Z3703,Z457,Z457⟩,⟨(R u71 Z1148 71),(R (R Z4088 u93 93) u126 126),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u70 Z1935 70),Z2692⟩,⟨⟨(R Z602 u5 5),Z3860,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1346 u59 59),(R u57 Z2080 57),Z2893⟩,⟨⟨(R u1 Z808 1),Z3943,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1615,Z2275,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3341,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z830 65),Z3948,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1623,(R (R Z2301 u46 46) u61 61)⟩,⟨⟨(R u7 Z286 7),Z3547,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z976 u52 52),Z4020,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1774,(R u57 Z2502 57)⟩,⟨⟨Z468,Z3713,Z468,Z468⟩,⟨(R u71 Z1156 71),(R Z4094 u32 32),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1946 70),Z2697⟩,⟨⟨(R u6 Z638 6),Z3866,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R (R Z1371 u89 89) u92 92) u123 123),Z2126,Z2899⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3390,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z876,Z3964,Z876,Z876⟩,(R u1 Z1653 1),(R u63 Z2392 63)⟩,⟨⟨(R u71 Z312 71),Z3586,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1009,Z4038,Z1009,Z1009⟩,Z1812,Z2586⟩,⟨⟨Z503,Z3758,Z503,Z503⟩,⟨Z1210,(R Z4114 u109 109),Z1210,Z1210⟩,(R u7 Z1978 7),Z2771⟩,⟨⟨(R u7 Z688 7),Z3896,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1400 u32 32),Z2170,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3443,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z907,Z3984,Z907,Z907⟩,Z1704,Z2435⟩,⟨⟨(R u1 Z377 1),Z3632,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1076 6),Z4056,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1838,Z2626⟩,⟨⟨Z530,Z3787,Z530,Z530⟩,⟨Z1272,(R Z4134 u109 109),Z1272,Z1272⟩,Z2022,(R u63 Z2814 63)⟩,⟨⟨(R u71 Z730 71),(R Z3912 u93 93),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1488,(R Z2221 u123 123),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3501,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z942,Z4000,Z942,Z942⟩,Z1736,Z2471⟩,⟨⟨Z434,Z3661,Z434,Z434⟩,⟨(R u7 Z1120 7),(R Z4075 u126 126),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u117 Z1884 117),Z2681⟩,⟨⟨Z566,Z3830,Z566,Z566⟩,⟨(R (R Z1320 u89 89) u122 122),Z4162,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z2054,Z2875⟩,⟨⟨Z784,Z3928,Z784,Z784⟩,(R u63 Z1549 63),Z2264,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3357,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z849,(R Z3952 u93 93),Z849,Z849⟩,Z1633,(R (R Z2376 u109 109) u126 126)⟩,⟨⟨(R u7 Z294 7),Z3566,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z981,Z4024,Z981,Z981⟩,Z1780,Z2547⟩,⟨⟨Z477,Z3719,Z477,Z477⟩,⟨Z1176,(R Z4099 u32 32),Z1176,Z1176⟩,(R u70 Z1951 70),(R u117 Z2729 117)⟩,⟨⟨(R u6 Z650 6),Z3875,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1377,(R (R Z2141 u44 44) u58 58),Z2906⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3417,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z886,Z3968,Z886,Z886⟩,Z1661,(R u63 Z2396 63)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3595,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u117 Z1034 117),Z4042,(R u117 Z1034 117),(R u117 Z1034 117)⟩,(R (R Z1823 u44 44) u52 52),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z510,Z3762,Z510,Z510⟩,⟨(R u57 Z1220 57),Z4119,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u71 Z1994 71),(R u117 Z2780 117)⟩,⟨⟨(R u7 Z697 7),Z3900,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1431,Z2188,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨Z161,Z3469,Z161,Z161⟩,⟨Z919,(R Z3988 u93 93),Z919,Z919⟩,Z1715,(R (R (R Z2458 u44 44) u46 46) u64 64)⟩,⟨⟨(R u1 Z385 1),Z3641,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1089 70),(R Z4061 u126 126),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1847,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z538,Z3810,Z538,Z538⟩,⟨Z1281,Z4140,Z1281,Z1281⟩,Z2033,(R Z2829 u53 53)⟩,⟨⟨Z746,Z3916,Z746,Z746⟩,Z1500,Z2252,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3510,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z951,Z4004,Z951,Z951⟩,Z1746,Z2477⟩,⟨⟨Z443,Z3670,Z443,Z443⟩,⟨(R u7 Z1127 7),(R Z4080 u93 93),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u6 Z1909 6),Z2685⟩,⟨⟨(R Z577 u92 92),Z3837,(R Z577 u92 92),(R Z577 u92 92)⟩,Z1330,Z2063,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z791,Z3934,Z791,Z791⟩,(R Z1555 u32 32),Z2268,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3376,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z860,Z3956,Z860,Z860⟩,Z1637,Z2382⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3572,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z993,Z4029,Z993,Z993⟩,Z1789,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z484,Z3733,Z484,Z484⟩,⟨Z1191,(R Z4104 u109 109),Z1191,Z1191⟩,(R u7 Z1965 7),(R u117 (R Z2749 u113 113) 117)⟩,⟨⟨(R u70 Z670 70),Z3879,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1384,Z2156,Z2910⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3427,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z895,Z3974,Z895,Z895⟩,(R (R Z1687 u105 105) u113 113),Z2404⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3603,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1057,Z4048,Z1057,Z1057⟩,Z1827,Z2607⟩,⟨⟨Z519,Z3773,Z519,Z519⟩,⟨(R u57 Z1229 57),Z4124,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u71 Z2002 71),(R u117 Z2786 117)⟩,⟨⟨(R u7 Z704 7),Z3904,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1442,(R (R Z2195 u44 44) u59 59),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩⟩,⟨⟨⟨Z187,Z3479,Z187,Z187⟩,⟨Z926,Z3992,Z926,Z926⟩,Z1721,Z2463⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3647,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1099 70),Z4066,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1851,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R Z550 u44 44),Z3818,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R Z1292 u58 58),(R Z4145 u126 126),(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z2039,Z2838⟩,⟨⟨Z766,Z3920,Z766,Z766⟩,Z1518,Z2256,Z3307⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3517,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z956,Z4010,Z956,Z956⟩,Z1752,Z2483⟩,⟨⟨Z451,Z3690,Z451,Z451⟩,⟨(R u71 Z1142 71),(R Z4084 u93 93),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1921 6),Z2689⟩,⟨⟨Z596,Z3854,Z596,Z596⟩,Z1339,(R u57 Z2074 57),Z2890⟩,⟨⟨(R u1 Z802 1),Z3940,(R u1 Z802 1),(R u1 Z802 1)⟩,(R (R Z1583 u93 93) u127 127),Z2272,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3384,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z870,Z3960,Z870,Z870⟩,(R u1 Z1644 1),Z2387⟩,⟨⟨(R u71 Z308 71),Z3578,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1001 u92 92),(R Z4034 u93 93),(R Z1001 u92 92),(R Z1001 u92 92)⟩,Z1799,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z496,Z3750,Z496,Z496⟩,⟨Z1200,Z4109,Z1200,Z1200⟩,(R u7 Z1973 7),Z2766⟩,⟨⟨(R u70 Z677 70),Z3883,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1391,(R (R Z2166 u105 105) u122 122),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3436,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z900,Z3980,Z900,Z900⟩,Z1696,(R Z2430 u109 109)⟩,⟨⟨Z368,Z3611,Z368,Z368⟩,⟨(R u6 Z1069 6),Z4052,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1832,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z526,Z3780,Z526,Z526⟩,⟨(R u57 Z1235 57),Z4129,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z2011,Z2806⟩,⟨⟨(R u71 Z721 71),Z3908,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1454 u61 61),Z2214,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3491,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z933,Z3996,Z933,Z933⟩,Z1727,Z2467⟩,⟨⟨Z427,Z3654,Z427,Z427⟩,⟨Z1105,Z4070,Z1105,Z1105⟩,(R (R Z1876 u5 5) u53 53),Z2677⟩,⟨⟨Z554,Z3826,Z554,Z554⟩,⟨Z1312,(R Z4151 u126 126),Z1312,Z1312⟩,Z2045,(R Z2857 u127 127)⟩,⟨⟨Z775,Z3924,Z775,Z775⟩,(R (R Z1531 u93 93) u126 126),Z2260,(R (R Z3311 u126 126) u127 127)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3524,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z972,Z4016,Z972,Z972⟩,Z1768,Z2487⟩,⟨⟨Z459,Z3707,Z459,Z459⟩,⟨(R u71 Z1150 71),(R Z4090 u32 32),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u70 Z1938 70),Z2693⟩,⟨⟨Z607,Z3861,Z607,Z607⟩,(R Z1347 u59 59),(R u57 Z2081 57),Z2894⟩,⟨⟨(R u1 Z811 1),Z3944,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1616,Z2289,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3351,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z3949,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1627,(R Z2302 u61 61)⟩,⟨⟨(R u7 Z287 7),Z3550,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z977 u52 52),Z4021,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1775,(R u57 Z2503 57)⟩,⟨⟨Z469,Z3715,Z469,Z469⟩,⟨Z1158,(R Z4095 u32 32),Z1158,Z1158⟩,(R u70 Z1947 70),Z2698⟩,⟨⟨(R u6 Z641 6),Z3868,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R (R Z1372 u89 89) u92 92) u123 123),(R (R (R Z2138 u44 44) u46 46) u58 58),Z2901⟩⟩,⟨⟨⟨Z35,Z3412,Z35,Z35⟩,⟨Z880,Z3965,Z880,Z880⟩,(R u1 Z1655 1),Z2393⟩,⟨⟨(R u71 Z313 71),Z3589,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1025 u5 5),(R Z4039 u109 109),(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R (R Z1820 u44 44) u52 52),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z504,Z3759,Z504,Z504⟩,⟨Z1212,Z4115,Z1212,Z1212⟩,(R u71 Z1988 71),(R Z2776 u53 53)⟩,⟨⟨(R u7 Z691 7),Z3897,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1401 u32 32),Z2181,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3445,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z911,Z3985,Z911,Z911⟩,Z1705,Z2444⟩,⟨⟨(R u1 Z379 1),Z3633,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1077 6),Z4057,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1839,Z2627⟩,⟨⟨Z532,Z3789,Z532,Z532⟩,⟨Z1275,(R Z4136 u109 109),Z1275,Z1275⟩,Z2023,(R u63 Z2815 63)⟩,⟨⟨(R u71 Z732 71),(R Z3913 u32 32),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1490,(R (R Z2222 u105 105) u123 123),(R u63 Z3231 63)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3505,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z945,Z4001,Z945,Z945⟩,Z1741,Z2473⟩,⟨⟨Z437,Z3663,Z437,Z437⟩,⟨(R u7 Z1122 7),(R (R Z4077 u32 32) u93 93),(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u117 Z1890 117),Z2682⟩,⟨⟨(R Z574 u92 92),Z3831,(R Z574 u92 92),(R Z574 u92 92)⟩,⟨(R (R Z1321 u92 92) u122 122),(R Z4163 u126 126),(R (R Z1321 u92 92) u122 122),(R (R Z1321 u92 92) u122 122)⟩,Z2059,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z786,Z3931,Z786,Z786⟩,(R u63 Z1550 63),Z2265,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3372,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z854,(R Z3953 u32 32),Z854,Z854⟩,(R Z1634 u92 92),(R (R Z2378 u109 109) u126 126)⟩,⟨⟨(R u7 Z295 7),Z3568,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z984,Z4025,Z984,Z984⟩,Z1783,Z2548⟩,⟨⟨Z478,Z3721,Z478,Z478⟩,⟨(R Z1184 u32 32),(R (R Z4100 u32 32) u126 126),(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1952,(R u125 (R u117 Z2734 117) 125)⟩,⟨⟨(R Z656 u46 46),Z3876,(R Z656 u46 46),(R Z656 u46 46)⟩,Z1378,(R (R Z2142 u46 46) u58 58),Z2907⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3422,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z889,Z3971,Z889,Z889⟩,(R u65 Z1670 65),(R u63 Z2398 63)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3596,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u117 Z1037 117),Z4044,(R u117 Z1037 117),(R u117 Z1037 117)⟩,(R (R Z1824 u44 44) u52 52),(R Z2593 u122 122)⟩,⟨⟨Z512,Z3763,Z512,Z512⟩,⟨(R u57 Z1223 57),Z4120,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u71 Z1997 71),(R u117 Z2782 117)⟩,⟨⟨(R u7 Z700 7),Z3901,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1434,(R (R Z2191 u44 44) u59 59),Z3095⟩⟩,⟨⟨⟨Z162,Z3470,Z162,Z162⟩,⟨Z921,(R Z3989 u32 32),Z921,Z921⟩,Z1716,(R (R Z2459 u46 46) u64 64)⟩,⟨⟨(R u1 Z386 1),Z3642,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1091 70),(R Z4063 u93 93),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1848,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z539,Z3813,Z539,Z539⟩,⟨Z1283,Z4141,Z1283,Z1283⟩,Z2034,(R u117 Z2833 117)⟩,⟨⟨Z752,Z3917,Z752,Z752⟩,(R Z1502 u32 32),Z2253,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3512,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z952,Z4007,Z952,Z952⟩,Z1748,Z2478⟩,⟨⟨Z446,Z3675,Z446,Z446⟩,⟨(R u7 Z1129 7),(R (R Z4081 u93 93) u109 109),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u6 Z1912 6),Z2686⟩,⟨⟨(R Z578 u92 92),Z3839,(R Z578 u92 92),(R Z578 u92 92)⟩,Z1333,(R u57 Z2067 57),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z792,(R Z3935 u126 126),Z792,Z792⟩,Z1565,Z2269,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3378,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z863,Z3957,Z863,Z863⟩,(R Z1638 u92 92),Z2383⟩,⟨⟨(R u71 Z301 71),Z3574,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z996,(R Z4030 u126 126),Z996,Z996⟩,Z1794,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z490,Z3735,Z490,Z490⟩,⟨Z1194,Z4105,Z1194,Z1194⟩,(R u7 Z1967 7),Z2753⟩,⟨⟨(R u70 Z673 70),Z3880,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1385,Z2158,Z2911⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3432,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z896,(R Z3975 u126 126),Z896,Z896⟩,Z1693,Z2413⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3606,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1063 6),(R Z4049 u93 93),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1828,Z2610⟩,⟨⟨Z521,Z3775,Z521,Z521⟩,⟨(R u57 Z1231 57),Z4125,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u71 Z2003 71),Z2791⟩,⟨⟨(R u7 Z706 7),Z3905,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1450 u61 61),(R Z2196 u59 59),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩⟩,⟨⟨⟨Z188,Z3483,Z188,Z188⟩,⟨Z928,Z3993,Z928,Z928⟩,Z1722,Z2464⟩,⟨⟨Z421,Z3651,Z421,Z421⟩,⟨(R u70 Z1100 70),Z4067,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1852,Z2674⟩,⟨⟨(R Z551 u44 44),Z3823,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R Z1293 u58 58),Z4147,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z2040,Z2839⟩,⟨⟨Z768,(R Z3921 u109 109),Z768,Z768⟩,Z1519,Z2257,Z3308⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3519,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z962,(R Z4011 u126 126),Z962,Z962⟩,Z1754,Z2484⟩,⟨⟨Z453,Z3691,Z453,Z453⟩,⟨(R u71 Z1144 71),(R Z4086 u93 93),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1924 6),Z2690⟩,⟨⟨Z599,Z3858,Z599,Z599⟩,(R Z1344 u59 59),(R u57 Z2076 57),Z2891⟩,⟨⟨(R u1 Z804 1),Z3941,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R Z1584 u93 93) u127 127),Z2273,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3385,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z872,(R Z3961 u109 109),Z872,Z872⟩,(R u1 Z1647 1),(R u63 Z2388 63)⟩,⟨⟨(R u71 Z309 71),Z3579,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1002 u92 92),(R Z4035 u32 32),(R Z1002 u92 92),(R Z1002 u92 92)⟩,Z1800,Z2579⟩,⟨⟨Z498,Z3752,Z498,Z498⟩,⟨Z1202,Z4110,Z1202,Z1202⟩,(R u7 Z1974 7),Z2767⟩,⟨⟨(R u70 Z679 70),Z3884,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1395,(R (R Z2167 u105 105) u122 122),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3437,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z902,Z3981,Z902,Z902⟩,Z1698,(R (R Z2431 u109 109) u127 127)⟩,⟨⟨(R u1 Z370 1),Z3613,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1071 6),Z4053,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1833,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z527,Z3782,Z527,Z527⟩,⟨Z1269,(R Z4130 u126 126),Z1269,Z1269⟩,Z2016,(R u63 Z2811 63)⟩,⟨⟨(R u71 Z726 71),Z3909,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1481,(R (R Z2217 u105 105) u123 123),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3495,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z935,(R Z3997 u109 109),Z935,Z935⟩,Z1730,Z2468⟩,⟨⟨Z428,Z3656,Z428,Z428⟩,⟨Z1110,Z4071,Z1110,Z1110⟩,(R (R Z1878 u5 5) u53 53),Z2678⟩,⟨⟨Z555,Z3827,Z555,Z555⟩,⟨(R (R (R Z1317 u89 89) u92 92) u122 122),Z4154,(R (R (R Z1317 u89 89) u92 92) u122 122),(R (R (R Z1317 u89 89) u92 92) u122 122)⟩,Z2048,Z2859⟩,⟨⟨Z777,Z3925,Z777,Z777⟩,(R (R Z1532 u93 93) u126 126),Z2261,(R (R Z3312 u126 126) u127 127)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3531,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z973 u52 52),Z4017,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1769,(R u57 Z2490 57)⟩,⟨⟨Z460,Z3708,Z460,Z460⟩,⟨(R u71 Z1152 71),(R Z4091 u32 32),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u70 Z1940 70),Z2694⟩,⟨⟨(R (R (R Z630 u69 69) u93 93) u109 109),Z3862,(R (R (R Z630 u69 69) u93 93) u109 109),(R (R (R Z630 u69 69) u93 93) u109 109)⟩,(R Z1348 u59 59),(R u57 Z2083 57),Z2895⟩,⟨⟨Z814,Z3945,Z814,Z814⟩,Z1617,(R (R Z2297 u46 46) u61 61),Z3335⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3352,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z845,Z3950,Z845,Z845⟩,Z1628,Z2366⟩,⟨⟨(R u7 Z292 7),Z3563,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z978,Z4022,Z978,Z978⟩,Z1777,(R Z2511 u53 53)⟩,⟨⟨Z472,Z3716,Z472,Z472⟩,⟨Z1163,(R Z4096 u32 32),Z1163,Z1163⟩,(R u70 Z1949 70),Z2699⟩,⟨⟨(R u6 Z644 6),Z3873,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1373 u92 92) u123 123),(R (R Z2139 u44 44) u46 46),Z2903⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3413,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z882,Z3966,Z882,Z882⟩,(R u1 Z1656 1),(R u63 Z2394 63)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3591,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4040,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R Z1821 u44 44),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z506,Z3760,Z506,Z506⟩,⟨Z1213,Z4116,Z1213,Z1213⟩,(R u71 Z1991 71),(R Z2777 u53 53)⟩,⟨⟨(R u7 Z694 7),Z3898,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1429,Z2183,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3446,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z913,Z3986,Z913,Z913⟩,Z1707,(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨⟨(R u1 Z382 1),Z3635,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1079,Z4059,Z1079,Z1079⟩,Z1841,Z2630⟩,⟨⟨Z533,Z3791,Z533,Z533⟩,⟨Z1277,(R Z4137 u109 109),Z1277,Z1277⟩,Z2025,(R u63 Z2823 63)⟩,⟨⟨Z735,(R Z3914 u32 32),Z735,Z735⟩,Z1491,Z2250,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3508,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z947,Z4002,Z947,Z947⟩,Z1742,Z2475⟩,⟨⟨Z440,Z3665,Z440,Z440⟩,⟨(R u7 Z1124 7),(R Z4078 u93 93),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R (R Z1900 u69 69) u109 109),Z2683⟩,⟨⟨Z575,Z3833,Z575,Z575⟩,⟨Z1322,(R Z4165 u126 126),Z1322,Z1322⟩,Z2060,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z787,Z3932,Z787,Z787⟩,(R u63 Z1552 63),Z2266,Z3319⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3373,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z856,(R Z3954 u32 32),Z856,Z856⟩,(R Z1635 u92 92),(R (R Z2379 u109 109) u126 126)⟩,⟨⟨(R u7 Z296 7),Z3569,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z987,Z4026,Z987,Z987⟩,Z1784,Z2551⟩,⟨⟨Z480,Z3722,Z480,Z480⟩,⟨(R Z1187 u32 32),Z4102,(R Z1187 u32 32),(R Z1187 u32 32)⟩,Z1958,(R u125 (R u117 Z2735 117) 125)⟩,⟨⟨(R u70 Z664 70),Z3877,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1379,(R (R (R Z2143 u44 44) u46 46) u58 58),Z2908⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3424,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z892,Z3972,Z892,Z892⟩,(R u65 Z1673 65),(R u63 Z2399 63)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3598,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u117 Z1043 117),Z4045,(R u117 Z1043 117),(R u117 Z1043 117)⟩,(R (R Z1825 u44 44) u52 52),Z2594⟩,⟨⟨Z513,Z3767,Z513,Z513⟩,⟨(R u57 Z1225 57),(R Z4121 u126 126),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u71 Z1999 71),(R u117 Z2783 117)⟩,⟨⟨(R u7 Z701 7),Z3902,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1436,(R (R Z2193 u44 44) u59 59),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨Z163,Z3472,Z163,Z163⟩,⟨Z924,(R Z3990 u32 32),Z924,Z924⟩,Z1718,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u65 Z396 65),Z3644,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1095 70),(R Z4064 u32 32),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1849,(R Z2643 u113 113)⟩,⟨⟨Z548,Z3816,Z548,Z548⟩,⟨Z1286,Z4143,Z1286,Z1286⟩,Z2035,(R u117 Z2835 117)⟩,⟨⟨(R Z760 u32 32),Z3918,(R Z760 u32 32),(R Z760 u32 32)⟩,(R Z1505 u32 32),Z2254,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3514,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z953,Z4008,Z953,Z953⟩,Z1749,Z2479⟩,⟨⟨Z448,Z3677,Z448,Z448⟩,⟨(R u7 Z1130 7),(R Z4082 u93 93),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u6 Z1915 6),Z2687⟩,⟨⟨(R Z579 u92 92),Z3840,(R Z579 u92 92),(R Z579 u92 92)⟩,Z1334,(R u57 Z2070 57),Z2887⟩,⟨⟨(R u1 Z795 1),(R Z3936 u126 126),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1566,Z2270,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3380,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z866,Z3958,Z866,Z866⟩,(R Z1639 u92 92),Z2384⟩,⟨⟨(R u71 Z302 71),Z3575,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z998 u92 92),Z4032,(R Z998 u92 92),(R Z998 u92 92)⟩,Z1795,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z493,Z3737,Z493,Z493⟩,⟨Z1196,Z4106,Z1196,Z1196⟩,(R u7 Z1968 7),Z2764⟩,⟨⟨(R u70 Z674 70),Z3881,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1389,Z2161,(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z88,Z3433,Z88,Z88⟩,⟨Z897,(R Z3976 u126 126),Z897,Z897⟩,Z1694,Z2415⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3608,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1065 6),(R Z4050 u32 32),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1829,Z2613⟩,⟨⟨Z522,Z3776,Z522,Z522⟩,⟨(R u57 Z1232 57),Z4126,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u71 Z2004 71),Z2792⟩,⟨⟨(R u71 Z717 71),Z3906,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1451 u61 61),Z2201,(R (R Z3104 u92 92) u122 122)⟩⟩,⟨⟨⟨Z189,Z3488,Z189,Z189⟩,⟨Z929,Z3994,Z929,Z929⟩,Z1724,Z2465⟩,⟨⟨Z424,Z3652,Z424,Z424⟩,⟨(R u70 Z1102 70),(R Z4068 u109 109),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1857,Z2675⟩,⟨⟨(R Z552 u44 44),Z3824,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R Z1294 u58 58),Z4149,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z2042,(R u117 Z2844 117)⟩,⟨⟨Z771,(R Z3922 u109 109),Z771,Z771⟩,(R (R Z1529 u93 93) u126 126),Z2258,Z3309⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3521,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z963,(R Z4012 u126 126),Z963,Z963⟩,Z1760,Z2485⟩,⟨⟨Z454,Z3696,Z454,Z454⟩,⟨(R u71 Z1146 71),(R Z4087 u93 93),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1926 u46 46),Z2691⟩,⟨⟨(R Z601 u5 5),Z3859,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1345 u59 59),(R u57 Z2078 57),Z2892⟩,⟨⟨(R u1 Z806 1),Z3942,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R Z1586 u93 93) u127 127),Z2274,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3386,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z873,(R Z3962 u109 109),Z873,Z873⟩,(R u1 Z1649 1),Z2389⟩,⟨⟨(R u71 Z310 71),Z3581,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1003 u92 92),Z4036,(R Z1003 u92 92),(R Z1003 u92 92)⟩,Z1803,Z2580⟩,⟨⟨Z500,Z3756,Z500,Z500⟩,⟨Z1204,(R Z4111 u126 126),Z1204,Z1204⟩,(R u7 Z1976 7),Z2768⟩,⟨⟨Z682,Z3885,Z682,Z682⟩,(R Z1396 u32 32),(R (R Z2168 u105 105) u122 122),Z3052⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3439,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z903,Z3982,Z903,Z903⟩,Z1699,(R (R Z2432 u109 109) u127 127)⟩,⟨⟨(R u1 Z373 1),Z3620,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1073 6),(R Z4054 u109 109),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1835,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z528,Z3784,Z528,Z528⟩,⟨Z1270,(R Z4132 u109 109),Z1270,Z1270⟩,Z2017,Z2812⟩,⟨⟨(R u71 Z727 71),Z3910,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1486,(R (R Z2219 u105 105) u123 123),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3498,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z937,(R Z3998 u109 109),Z937,Z937⟩,Z1731,Z2469⟩,⟨⟨Z431,Z3658,Z431,Z431⟩,⟨(R u7 Z1116 7),Z4073,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1879,Z2679⟩,⟨⟨Z557,Z3828,Z557,Z557⟩,⟨(R (R (R Z1318 u89 89) u92 92) u122 122),Z4155,(R (R (R Z1318 u89 89) u92 92) u122 122),(R (R (R Z1318 u89 89) u92 92) u122 122)⟩,Z2049,Z2862⟩,⟨⟨Z778,Z3926,Z778,Z778⟩,Z1534,Z2262,(R (R Z3313 u126 126) u127 127)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3545,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z974 u52 52),(R Z4018 u93 93),(R Z974 u52 52),(R Z974 u52 52)⟩,Z1772,(R u57 Z2496 57)⟩,⟨⟨Z463,Z3710,Z463,Z463⟩,⟨(R u71 Z1153 71),(R Z4092 u32 32),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u70 Z1941 70),Z2695⟩,⟨⟨Z633,Z3863,Z633,Z633⟩,Z1365,Z2086,Z2896⟩,⟨⟨(R u65 Z821 65),Z3946,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1621,(R (R Z2299 u46 46) u61 61),Z3337⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2470577 ok2470577)

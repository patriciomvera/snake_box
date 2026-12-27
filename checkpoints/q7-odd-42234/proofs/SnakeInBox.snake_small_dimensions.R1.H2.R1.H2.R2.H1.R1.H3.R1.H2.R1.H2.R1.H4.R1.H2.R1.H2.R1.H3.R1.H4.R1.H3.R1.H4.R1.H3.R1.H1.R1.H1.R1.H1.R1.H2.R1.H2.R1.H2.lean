import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2307236 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1144046262788145326) (lf 286725) (lf 286725)) (node (lf 7084274890716363292816) (lf 12483436602) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1548349) (lf 6107619411)) (node (node (lf 385041) (lf 3187075) (lf 385041) (lf 385041)) (node (lf 128104984289447) (lf 835636) (lf 128104984289447) (lf 128104984289447)) (lf 1581121) (lf 423388948615282762)) (node (node (lf 100615582834835) (lf 3309887) (lf 100615582834835) (lf 100615582834835)) (node (lf 7449468971) (lf 128657491050586) (lf 7449468971) (lf 7449468971)) (lf 113812943986883) (lf 140202699612319)) (node (node (lf 981871590655615122) (lf 14630821978) (lf 981871590655615122) (lf 981871590655615122)) (lf 34638307680279) (lf 7315497035) (lf 495455339820105802))) (node (node (node (lf 1597603) (lf 141303419347177) (lf 1597603) (lf 1597603)) (node (lf 93469629776035) (lf 15704662122) (lf 93469629776035) (lf 93469629776035)) (lf 95509714830349899919622172) (lf 1761367)) (node (node (lf 927837191354318982) (lf 3260685) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 58827831894059) (lf 12214796342) (lf 58827831894059) (lf 58827831894059)) (lf 106115557105825) (lf 68725987057755)) (node (node (lf 13745439023113) (lf 3178833) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737416622121) (lf 1015908) (lf 35737416622121) (lf 35737416622121)) (lf 396360752573235208) (lf 436900847076114464)) (node (node (lf 10805813397) (lf 17046741118) (lf 10805813397) (lf 10805813397)) (lf 1515577) (lf 15906611405) (lf 62129722712141))) (node (node (node (lf 1122439) (lf 68726792364093) (lf 1122439) (lf 1122439)) (node (lf 30239321546787) (lf 119856968712216) (lf 30239321546787) (lf 30239321546787)) (lf 69823350956079) (lf 118761685827734)) (node (node (lf 3422740499) (lf 3277079) (lf 3422740499) (lf 3422740499)) (node (lf 1053937981860438178) (lf 117660629778496) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 6644342851) (lf 1826911)) (node (node (lf 101715631349911) (lf 3162479) (lf 101715631349911) (lf 101715631349911)) (node (lf 106114751766697) (lf 17046683772) (lf 106114751766697) (lf 106114751766697)) (lf 119311039013001) (lf 9445746396616225063072)) (node (node (lf 6375858207) (lf 12886007872) (lf 6375858207) (lf 6375858207)) (lf 35737953443865) (lf 14966989007) (lf 132507057873069))) (node (node (node (lf 368645) (lf 140754603065566) (lf 368645) (lf 368645)) (node (lf 819747502366670982) (lf 123156577386536) (lf 819747502366670982) (lf 819747502366670982)) (lf 106115691372719) (lf 14564384921)) (node (node (lf 10537312403) (lf 3309863) (lf 10537312403) (lf 10537312403)) (node (lf 12684992683) (lf 131954818023496) (lf 12684992683) (lf 12684992683)) (lf 11953940561512800755716) (lf 69825364418591)) (node (node (lf 50031738740763) (lf 10201636888) (lf 50031738740763) (lf 50031738740763)) (lf 3959840787) (lf 12175328519692063703115) (lf 59380406452260)) (node (node (lf 35736342732825) (lf 16107233392) (lf 35736342732825) (lf 35736342732825)) (lf 34638576115739) (lf 101553310987325458780586000) (lf 69826438324303)))) (node (node (node (node (lf 286739) (lf 62129856946225) (lf 286739) (lf 286739)) (node (lf 8265006124671490523280) (lf 13422960712) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 33539064504349) (lf 6107586579)) (node (node (lf 385055) (lf 3260675) (lf 385055) (lf 385055)) (node (lf 128104447385737) (lf 1015860) (lf 128104447385737) (lf 128104447385737)) (lf 292768064666533936) (lf 423388398255423514)) (node (node (lf 118209782161559) (lf 3227973) (lf 118209782161559) (lf 118209782161559)) (node (lf 11879702699) (lf 139652607492186) (lf 11879702699) (lf 11879702699)) (lf 927851487757353094) (lf 9371954918371161129118)) (node (node (lf 4093878299) (lf 1089636) (lf 4093878299) (lf 4093878299)) (lf 279253966913945622) (lf 6241755205) (lf 495454789460115498))) (node (node (node (lf 172037) (lf 141303419314385) (lf 172037) (lf 172037)) (node (lf 55528894275619) (lf 1187960) (lf 55528894275619) (lf 55528894275619)) (lf 105565801365676) (lf 47834326425623)) (node (node (lf 401425) (lf 3211535) (lf 401425) (lf 401425)) (node (lf 10994736881380318609451) (lf 109963645616186) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 141300197695649) (lf 68725987057741)) (node (node (lf 48929945346057) (lf 3227987) (lf 48929945346057) (lf 48929945346057)) (node (lf 62126769446957) (lf 983142) (lf 62126769446957) (lf 62126769446957)) (lf 110514274869385) (lf 123710025179345)) (node (node (lf 14832607389) (lf 1187975) (lf 14832607389) (lf 14832607389)) (lf 66524279136309) (lf 5436465223) (lf 68726792478797))) (node (node (node (lf 1122313) (lf 68726725247036) (lf 1122313) (lf 1122313)) (node (lf 56628540153895) (lf 128653061865496) (lf 56628540153895) (lf 56628540153895)) (lf 69823216705591) (lf 53332287348809)) (node (node (lf 3025491222364862709779) (lf 3277083) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 3288703019) (lf 12885737536) (lf 3288703019) (lf 3288703019)) (lf 6644392003) (lf 53332690034719)) (node (node (lf 101715631349909) (lf 3342703) (lf 101715631349909) (lf 101715631349909)) (lf 7084346957107568115856) (lf 8560226109437932765320) (lf 6778806307)) (node (node (lf 14966595743) (lf 14362402902) (lf 14966595743) (lf 14966595743)) (lf 94300641436780481776779288) (lf 16040714443) (lf 131957301805228))) (node (node (node (lf 9887797121271134814212) (lf 1153061708313116862) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 26940786663461) (lf 131952670539816) (lf 26940786663461) (lf 26940786663461)) (lf 140200686117023) (lf 15101272265)) (node (node (lf 30238247673875) (lf 3309867) (lf 30238247673875) (lf 30238247673875)) (node (lf 15906250925) (lf 119861129461846) (lf 15906250925) (lf 15906250925)) (lf 918844288368394372) (lf 123710025195727)) (node (node (lf 10404369013426501156891) (lf 1089588) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 33538661834789) (lf 129206375243971) (lf 60480052543526)) (node (node (lf 87045020344130017658339344) (lf 1106044) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 279256166205571098) (lf 123709085573321) (lf 110620845065368920025317422)))) (node (node (node (node (lf 1204357) (lf 62129789599792) (lf 1204357) (lf 1204357)) (node (lf 3422855203) (lf 14630920282) (lf 3422855203) (lf 3422855203)) (lf 35738221977645) (lf 14832836757)) (node (node (lf 1433745) (lf 3178761) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034123428) (lf 109963377180726) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691421873) (lf 122610245001371)) (node (node (lf 118209782210711) (lf 3227975) (lf 118209782210711) (lf 118209782210711)) (node (lf 11745452199) (lf 131956428636256) (lf 11745452199) (lf 11745452199)) (lf 1646665) (lf 53332690051161)) (node (node (lf 6241394717) (lf 15704563818) (lf 6241394717) (lf 6241394717)) (lf 105015777091735) (lf 13758980293) (lf 130857723322570))) (node (node (node (lf 1220741) (lf 8892402629997261095088) (lf 1220741) (lf 1220741)) (node (lf 55528894341157) (lf 17046839422) (lf 55528894341157) (lf 55528894341157)) (lf 1564735) (lf 396364601467912214)) (node (node (lf 1450129) (lf 3326223) (lf 1450129) (lf 1450129)) (node (lf 102815948431523) (lf 12483067962) (lf 102815948431523) (lf 102815948431523)) (lf 9445602264933595545760) (lf 15101305051)) (node (node (lf 3246879176145877778452) (lf 3195229) (lf 3246879176145877778452) (lf 3246879176145877778452)) (node (lf 91882494649641645491191824) (lf 15704457322) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 128107668906183) (lf 123709890896033)) (node (node (lf 2214846487) (lf 11275395112) (lf 2214846487) (lf 2214846487)) (lf 66524279136297) (lf 6375989323) (lf 62129722662957))) (node (node (node (lf 79791760605864921497911300) (lf 8523726942) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 88858040197222780681601030) (lf 139648178307096) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 69823216672799) (lf 48934106505241)) (node (node (lf 84672462880915) (lf 3277089) (lf 84672462880915) (lf 84672462880915)) (node (lf 3288703013) (lf 12885917760) (lf 3288703013) (lf 3288703013)) (lf 13624729795) (lf 69825498701903)) (node (node (lf 7969714099905612644488) (lf 1105925) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3691421747) (lf 1663051) (lf 7181459523)) (node (node (lf 12819095703) (lf 15033491552) (lf 12819095703) (lf 12819095703)) (lf 106115288604825) (lf 8781650092566125297862) (lf 69826572574823))) (node (node (node (lf 1286277) (lf 141304358772929) (lf 1286277) (lf 1286277)) (node (lf 252227970163589156) (lf 12214255668) (lf 252227970163589156) (lf 252227970163589156)) (lf 140200551866543) (lf 1008925627905540248)) (node (node (lf 47832447000599) (lf 3309873) (lf 47832447000599) (lf 47832447000599)) (node (lf 8707709976289488486564) (lf 128657222615126) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 47834058006599) (lf 140202833862871)) (node (node (lf 102814874558611) (lf 12483338298) (lf 102814874558611) (lf 102814874558611)) (lf 270246767524986916) (lf 129207314800843) (lf 16108036296)) (node (node (lf 106113677910173) (lf 10201735192) (lf 106113677910173) (lf 106113677910173)) (lf 105016045559963) (lf 132505178579145) (lf 140203907735787)))) (node (node (node (node (lf 1335431) (lf 141303419363561) (lf 1335431) (lf 1335431)) (node (lf 3615787041520735256611) (lf 1187940) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 68723839311901) (lf 14832672917)) (node (node (lf 1695879) (lf 3326217) (lf 1695879) (lf 1695879)) (node (lf 8560118009301034107016) (lf 12214632502) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115691323553) (lf 120960977551514)) (node (node (lf 7896026205551489900678) (lf 3244363) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 16040452263) (lf 835684) (lf 16040452263) (lf 16040452263)) (lf 44535120437257) (lf 53332555800609)) (node (node (lf 10805813403) (lf 1089656) (lf 10805813403) (lf 10805813403)) (lf 104465954168982) (lf 14832771277) (lf 130857655943338))) (node (node (node (lf 73735) (lf 811091) (lf 73735) (lf 73735)) (node (lf 92370051022980) (lf 102264782405656) (lf 92370051022980) (lf 92370051022980)) (lf 69823350956091) (lf 122610110881943)) (node (node (lf 1812111379) (lf 3277077) (lf 1812111379) (lf 1812111379)) (node (lf 129204361715875) (lf 12483231802) (lf 129204361715875) (lf 129204361715875)) (lf 1597507) (lf 14832853149)) (node (node (lf 88520954929301) (lf 3342687) (lf 88520954929301) (lf 88520954929301)) (node (lf 132503030849709) (lf 16107143280) (lf 132503030849709) (lf 132503030849709)) (lf 114912455598217) (lf 8302034753247350751392)) (node (node (lf 4228112411) (lf 12214919222) (lf 4228112411) (lf 4228112411)) (lf 66524816023605) (lf 7449862223) (lf 68726792429613))) (node (node (node (lf 7379454313395251101828) (lf 141304358887647) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 100616656707747) (lf 105564391079976) (lf 100616656707747) (lf 100616656707747)) (lf 106115691405495) (lf 66526963769369)) (node (node (lf 29139004497941) (lf 3309861) (lf 29139004497941) (lf 29139004497941)) (node (lf 7315234853) (lf 123158724870216) (lf 7315234853) (lf 7315234853)) (lf 55530505150531) (lf 52232909938719)) (node (node (lf 7969822190145161560200) (lf 1187845) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3959873587) (lf 58829979639883) (lf 59380406698052)) (node (node (lf 1318945) (lf 1106022) (lf 1318945) (lf 1318945)) (lf 1531963) (lf 53331750395977) (lf 69826572574767))) (node (node (node (lf 1679517) (lf 141304291655872) (lf 1679517) (lf 1679517)) (node (lf 101716168335525) (lf 14362001460) (lf 101716168335525) (lf 101716168335525)) (lf 7084410014100092207262) (lf 52233044189211)) (node (node (lf 47832447049751) (lf 3277117) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228259887) (lf 139652339056726) (lf 4228259887) (lf 4228259887)) (lf 56630687883331) (lf 122610245099727)) (node (node (lf 120407194820755) (lf 13422862408) (lf 120407194820755) (lf 120407194820755)) (lf 270246767524872212) (lf 1679437) (lf 61030211084331)) (node (node (lf 106113677893785) (lf 1187892) (lf 106113677893785) (lf 106113677893785)) (lf 104466222637210) (lf 8855378520966094717072) (lf 140203907735727))))) (node (node (node (node (node (lf 548869) (lf 1144045712696787118) (lf 548869) (lf 548869)) (node (lf 8264866511433774596240) (lf 12885426193) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 35738222026805) (lf 5839151171)) (node (node (lf 647185) (lf 3195139) (lf 647185) (lf 647185)) (node (lf 128105521160359) (lf 15704342580) (lf 128105521160359) (lf 128105521160359)) (lf 35738356260913) (lf 423388948615282714)) (node (node (lf 118207768879251) (lf 3350935) (lf 118207768879251) (lf 118207768879251)) (node (lf 4228243495) (lf 131956025983066) (lf 4228243495) (lf 4228243495)) (lf 118210990497987) (lf 140202699579599)) (node (node (lf 1286173) (lf 15033171973) (lf 1286173) (lf 1286173)) (lf 30239992635415) (lf 5436448837) (lf 495455339820105770))) (node (node (node (lf 873787397950718084) (lf 132507057856721) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1351717) (lf 16107044881) (lf 1351717) (lf 1351717)) (lf 106115557187757) (lf 48934106488855)) (node (node (lf 1187857) (lf 3293453) (lf 1187857) (lf 1187857)) (node (lf 58827831861283) (lf 12214829110) (lf 58827831861283) (lf 58827831861283)) (lf 141300197728433) (lf 53332555816989)) (node (node (lf 31337759301653) (lf 3211601) (lf 31337759301653) (lf 31337759301653)) (node (lf 62125695688745) (lf 17046683748) (lf 62125695688745) (lf 62125695688745)) (lf 396360752573218824) (lf 436900846807679008)) (node (node (lf 12684894365) (lf 139271) (lf 12684894365) (lf 12684894365)) (lf 35737953558581) (lf 8707854109071898132676) (lf 68726792478821))) (node (node (node (lf 1237127) (lf 8389492828) (lf 1237127) (lf 1237127)) (node (lf 56627600613411) (lf 123155503644696) (lf 56627600613411) (lf 56627600613411)) (lf 69823350956063) (lf 999917878962077846)) (node (node (lf 5570224147) (lf 3162395) (lf 5570224147) (lf 5570224147)) (node (lf 1053944578930204834) (lf 119859653066816) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 5033746499) (lf 53332690034775)) (node (node (lf 119307817394327) (lf 3211631) (lf 119307817394327) (lf 119307817394327)) (lf 132503030833321) (lf 128107132035209) (lf 6913040483)) (node (node (lf 10805829787) (lf 13422362631) (lf 10805829787) (lf 10805829787)) (lf 66524816023593) (lf 16040730831) (lf 131957302051020))) (node (node (node (lf 368669) (lf 140754603065534) (lf 368669) (lf 368669)) (node (lf 819750800968704134) (lf 11275108392) (lf 819750800968704134) (lf 819750800968704134)) (lf 106115691372703) (lf 123709622509769)) (node (node (lf 10537345173) (lf 3162411) (lf 10537345173) (lf 10537345173)) (node (lf 15906218155) (lf 13422755912) (lf 15906218155) (lf 15906218155)) (lf 13490495683) (lf 105784551419033653416149022)) (node (node (lf 50031738707987) (lf 11274616837) (lf 50031738707987) (lf 50031738707987)) (lf 92484965266054652776169490) (lf 120410416455883) (lf 56631493189671)) (node (node (lf 53328528777241) (lf 983047) (lf 53328528777241) (lf 53328528777241)) (lf 2287666513556575436826) (lf 101553901283135817486237712) (lf 69826438324271)))) (node (node (node (node (lf 548883) (lf 62129856716849) (lf 548883) (lf 548883)) (node (lf 1335331) (lf 14362001425) (lf 1335331) (lf 1335331)) (lf 68723570860085) (lf 12470404365078690807826)) (node (node (lf 647199) (lf 3293443) (lf 647199) (lf 647199)) (node (lf 101716705222793) (lf 17046683700) (lf 101716705222793) (lf 101716705222793)) (lf 292768064666533920) (lf 122610379350219)) (node (node (lf 100615985488019) (lf 3342661) (lf 100615985488019) (lf 100615985488019)) (node (lf 11879702695) (lf 15033204832) (lf 11879702695) (lf 11879702695)) (lf 963880284776317062) (lf 9371954918370892693662)) (node (node (lf 6241361947) (lf 835589) (lf 6241361947) (lf 6241361947)) (lf 252231819058266134) (lf 7315497029) (lf 131407546245323))) (node (node (node (lf 303109) (lf 141303419314353) (lf 303109) (lf 303109)) (node (lf 29140078370853) (lf 1015825) (lf 29140078370853) (lf 29140078370853)) (lf 105565801365660) (lf 52232641372183)) (node (node (lf 663569) (lf 3244303) (lf 663569) (lf 663569)) (node (lf 96218878664867) (lf 117660227125306) (lf 96218878664867) (lf 96218878664867)) (lf 141300197630113) (lf 68725987057693)) (node (node (lf 18143619751945) (lf 3277139) (lf 18143619751945) (lf 18143619751945)) (node (lf 62126769446953) (lf 1015910) (lf 62126769446953) (lf 62126769446953)) (lf 119311039013063) (lf 141302345490649)) (node (node (lf 8117414157133615939732) (lf 10200743943) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35737953558569) (lf 6376005711) (lf 68726792478765))) (node (node (node (lf 40134926082057) (lf 68726725247036) (lf 40134926082057) (lf 40134926082057)) (node (lf 56628003266595) (lf 131951596797976) (lf 56628003266595) (lf 56628003266595)) (lf 69823216705583) (lf 66526963769431)) (node (node (lf 10134659219) (lf 3178785) (lf 10134659219) (lf 10134659219)) (node (lf 3020251173) (lf 128655746220096) (lf 3020251173) (lf 3020251173)) (lf 3615931174303144902723) (lf 53332690001999)) (node (node (lf 119307817394325) (lf 3252619) (lf 119307817394325) (lf 119307817394325)) (lf 8855234388183685070992) (lf 8560262138234951729288) (lf 7181492323)) (node (node (lf 10671579287) (lf 14630469639) (lf 10671579287) (lf 10671579287)) (lf 106115288719529) (lf 14966972615) (lf 1957999))) (node (node (node (lf 1286289) (lf 140203706269886) (lf 1286289) (lf 1286289)) (node (lf 22542605918217) (lf 11275272232) (lf 22542605918217) (lf 22542605918217)) (lf 105015911309487) (lf 15101272217)) (node (node (lf 47830433718291) (lf 3178801) (lf 47830433718291) (lf 47830433718291)) (node (lf 12684992677) (lf 123159664394326) (lf 12684992677) (lf 12684992677)) (lf 1630279) (lf 140202833862875)) (node (node (lf 87421711769747) (lf 12214255621) (lf 87421711769747) (lf 87421711769747)) (lf 29140480991253) (lf 129207314784459) (lf 56631426072614)) (node (node (lf 87046200935750735069642768) (lf 17046683655) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 270248416591036442) (lf 132505178595529) (lf 110621361578709332567638062)))) (node (node (node (node (lf 1335429) (lf 62129655382064) (lf 1335429) (lf 1335429)) (node (lf 6644080675) (lf 15033171985) (lf 6644080675) (lf 6644080675)) (lf 35738221977629) (lf 1777861)) (node (node (lf 1695889) (lf 3211529) (lf 1695889) (lf 1695889)) (node (lf 8560081976655523119240) (lf 117659958689846) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197744829) (lf 122060556427466)) (node (node (lf 6715326495144419672198) (lf 3342663) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819226795) (lf 15033368672) (lf 12819226795) (lf 12819226795)) (lf 44535120453701) (lf 53332690051153)) (node (node (lf 4093878293) (lf 16107044869) (lf 4093878293) (lf 4093878293)) (lf 101717107859607) (lf 14832738507) (lf 130857723322538))) (node (node (node (lf 1351813) (lf 9445818464107209818288) (lf 1351813) (lf 1351813)) (node (lf 88253503491431971867082756) (lf 92369177608216) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 35738356244535) (lf 423386749323493398)) (node (node (lf 1712273) (lf 3178773) (lf 1712273) (lf 1712273)) (node (lf 129204227498147) (lf 12483084346) (lf 129204227498147) (lf 129204227498147)) (lf 9445602264933595480224) (lf 123709890977997)) (node (node (lf 3246879172297385738248) (lf 3277149) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 91882494649641645356941328) (lf 15704490090) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 119310502125705) (lf 123709622460577)) (node (node (lf 4228128799) (lf 425991) (lf 4228128799) (lf 4228128799)) (lf 66524279136281) (lf 7449731147) (lf 68727060930637))) (node (node (node (lf 110512261243017) (lf 8523726910) (lf 110512261243017) (lf 110512261243017)) (node (lf 88859811084653856798556166) (lf 11274715176) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 96111964126363120197550110) (lf 66526426882073)) (node (node (lf 1220629) (lf 3178789) (lf 1220629) (lf 1220629)) (node (lf 4094042157) (lf 139650862661696) (lf 4094042157) (lf 4094042157)) (lf 111063963566275) (lf 69825498701855)) (node (node (lf 7969822190145161576596) (lf 1089543) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3959857203) (lf 58829040083011) (lf 7181459491)) (node (node (lf 14966579351) (lf 819207) (lf 14966579351) (lf 14966579351)) (lf 105565532897448) (lf 1712209) (lf 62129856897103))) (node (node (node (lf 1417349) (lf 141303419248833) (lf 1417349) (lf 1417349)) (node (lf 252224121671548936) (lf 12482723892) (lf 252224121671548936) (lf 252224121671548936)) (lf 140200551866527) (lf 1794139)) (node (node (lf 30238650327059) (lf 3309875) (lf 30238650327059) (lf 30238650327059)) (node (lf 1433647) (lf 131955757547606) (lf 1433647) (lf 1433647)) (lf 56630151028807) (lf 123710025162911)) (node (node (lf 120407060603027) (lf 12885426181) (lf 120407060603027) (lf 120407060603027)) (lf 270246767524986900) (lf 129207314768067) (lf 16108036264)) (node (node (lf 106113677910169) (lf 11274616849) (lf 106113677910169) (lf 106113677910169)) (lf 103916399583387) (lf 132506252353741) (lf 132507192090831)))) (node (node (node (node (lf 1597575) (lf 132507192074449) (lf 1597575) (lf 1597575)) (node (lf 11208532131) (lf 835601) (lf 11208532131) (lf 11208532131)) (lf 68723570810925) (lf 1810581)) (node (node (lf 1433759) (lf 3178765) (lf 1433759) (lf 1433759)) (node (lf 1400875) (lf 12214648886) (lf 1400875) (lf 1400875)) (lf 141300197744817) (lf 122060489179290)) (node (node (lf 7896026205551422750854) (lf 3260747) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16040583343) (lf 15704342628) (lf 16040583343) (lf 16040583343)) (lf 396360752573235268) (lf 53332555735073)) (node (node (lf 10537361557) (lf 1015813) (lf 10537361557) (lf 10537361557)) (lf 101167352037526) (lf 15906513101) (lf 1941613))) (node (node (node (lf 188423) (lf 811059) (lf 188423) (lf 188423)) (node (lf 94569074278532) (lf 105563317338136) (lf 94569074278532) (lf 94569074278532)) (lf 35738356211759) (lf 122609976533143)) (node (node (lf 3422724115) (lf 3162391) (lf 3422724115) (lf 3422724115)) (node (lf 129205167055019) (lf 12483264570) (lf 129205167055019) (lf 129205167055019)) (lf 4765294659) (lf 15101305037)) (node (node (lf 84122774184073) (lf 3195245) (lf 84122774184073) (lf 84122774184073)) (node (lf 106114751783081) (lf 139654083887216) (lf 106114751783081) (lf 106114751783081)) (lf 128107668906181) (lf 9445746397716005191840)) (node (node (lf 6375596059) (lf 12482723847) (lf 6375596059) (lf 6375596059)) (lf 31339638497305) (lf 4058707078566841499718) (lf 110016382146554406048989228))) (node (node (node (lf 237585) (lf 141304358887615) (lf 237585) (lf 237585)) (node (lf 100617059377319) (lf 109962437656616) (lf 100617059377319) (lf 100617059377319)) (lf 106115691405487) (lf 66526426767385)) (node (node (lf 10182728842672787832836) (lf 3162407) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 7315365933) (lf 13422592072) (lf 7315365933) (lf 7315365933)) (lf 55530505183301) (lf 69825364451407)) (node (node (lf 1269787) (lf 1089553) (lf 1269787) (lf 1269787)) (lf 3691405347) (lf 58829979607107) (lf 59380406698020)) (node (node (lf 35736342749209) (lf 15704342535) (lf 35736342749209) (lf 35736342749209)) (lf 34638710399019) (lf 62127843418185) (lf 69826438324327))) (node (node (node (lf 1679533) (lf 1157564758318907584) (lf 1679533) (lf 1679533)) (node (lf 128104447402149) (lf 14630469684) (lf 128104447402149) (lf 128104447402149)) (lf 9371810785588751483038) (lf 51133398278219)) (node (node (lf 84022336846697872777953286) (lf 3162431) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7449485359) (lf 123159932829786) (lf 7449485359) (lf 7449485359)) (lf 56630687948871) (lf 140202699612375)) (node (node (lf 120409073901723) (lf 14362001413) (lf 120409073901723) (lf 120409073901723)) (lf 1499191) (lf 5436448843) (lf 59930565173323)) (node (node (lf 123705863938201) (lf 12214255633) (lf 123705863938201) (lf 123705863938201)) (lf 855787295844155546) (lf 8855446076609906966672) (lf 140203773485263))))) (node (node (node (node (node (lf 155655) (lf 1974385) (lf 155655) (lf 155655)) (node (lf 8265006124671624773776) (lf 12886089792) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 68723839311931) (lf 5839151123)) (node (node (lf 253959) (lf 3219847) (lf 253959) (lf 253959)) (node (lf 128104447402121) (lf 16107044916) (lf 128104447402121) (lf 128104447402121)) (lf 35738356260897) (lf 423388948615217178)) (node (node (lf 100615985504407) (lf 3178821) (lf 100615985504407) (lf 100615985504407)) (node (lf 7449468967) (lf 14630715482) (lf 7449468967) (lf 7449468967)) (lf 118211393167559) (lf 140202699579551)) (node (node (lf 2214830107) (lf 15033475168) (lf 2214830107) (lf 2214830107)) (lf 34638307581975) (lf 6241787981) (lf 495455339819909162))) (node (node (node (lf 1089541) (lf 141303419347153) (lf 1089541) (lf 1089541)) (node (lf 29139809902627) (lf 16107315312) (lf 29139809902627) (lf 29139809902627)) (lf 106115557187741) (lf 52232641470535)) (node (node (lf 139273) (lf 3326221) (lf 139273) (lf 139273)) (node (lf 10994520702001000833058) (lf 139650191573046) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 141300197728417) (lf 68725718605901)) (node (node (lf 18143619768329) (lf 3342673) (lf 18143619768329) (lf 18143619768329)) (node (lf 62126769446959) (lf 15704342630) (lf 62126769446959) (lf 62126769446959)) (lf 114912455614661) (lf 436899747296051232)) (node (node (lf 14832378013) (lf 1187847) (lf 14832378013) (lf 14832378013)) (lf 31339772813353) (lf 1695823) (lf 59930565189709))) (node (node (node (lf 1368199) (lf 8389492796) (lf 1368199) (lf 1368199)) (node (lf 30239724216359) (lf 10201366552) (lf 30239724216359) (lf 30239724216359)) (lf 34638576148527) (lf 122060220711062)) (node (node (lf 3422773267) (lf 3195163) (lf 3422773267) (lf 3422773267)) (node (lf 1053944579064422562) (lf 123158187999296) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 5570617411) (lf 53332690034767)) (node (node (lf 119309428007063) (lf 3285391) (lf 119309428007063) (lf 119309428007063)) (lf 132504104607917) (lf 8560262142083443769540) (lf 7181475939)) (node (node (lf 10805829783) (lf 13422878792) (lf 10805829783) (lf 10805829783)) (lf 66524816023577) (lf 13893198023) (lf 131957302050988))) (node (node (node (lf 630813) (lf 140754602934462) (lf 630813) (lf 630813)) (node (lf 819750800901554310) (lf 11275124776) (lf 819750800901554310) (lf 819750800901554310)) (lf 140200686117047) (lf 123709622509721)) (node (node (lf 702645114753925252) (lf 3195179) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11879686309) (lf 13422788680) (lf 11879686309) (lf 11879686309)) (lf 13758931139) (lf 105785658223678075989245982)) (node (node (lf 10404224882845128286226) (lf 11275378728) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 33538930286643) (lf 129206509478091) (lf 61029808136231)) (node (node (lf 53330676293661) (lf 1106040) (lf 53330676293661) (lf 53330676293661)) (lf 279256166205636650) (lf 101553901350691461298487312) (lf 69826438291535)))) (node (node (node (node (lf 548899) (lf 62129789829200) (lf 548899) (lf 548899)) (node (lf 2617548835) (lf 14362484822) (lf 2617548835) (lf 2617548835)) (lf 68723570860077) (lf 14832836805)) (node (node (lf 9961593105864873607174) (lf 3326211) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128105521225897) (lf 102266795671606) (lf 128105521225897) (lf 128105521225897)) (lf 292768064398032928) (lf 122610379350171)) (node (node (lf 118208171532435) (lf 3162439) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819243183) (lf 15033221216) (lf 12819243183) (lf 12819243183)) (lf 963883583378350214) (lf 9371950412022486253726)) (node (node (lf 2214830101) (lf 1089638) (lf 2214830101) (lf 2214830101)) (lf 279253966913847318) (lf 7315628109) (lf 130307900137643))) (node (node (node (lf 565253) (lf 9445818464107210014928) (lf 565253) (lf 565253)) (node (lf 55528357437477) (lf 1187964) (lf 55528357437477) (lf 55528357437477)) (lf 103916332482716) (lf 423386749323591750)) (node (node (lf 1187977) (lf 3260687) (lf 1187977) (lf 1187977)) (node (lf 102816082665643) (lf 119859250413626) (lf 102816082665643) (lf 102816082665643)) (lf 7121298999747529801888) (lf 12839366271999406604316)) (node (node (lf 48932092846101) (lf 3342675) (lf 48932092846101) (lf 48932092846101)) (node (lf 91880723694654925561987088) (lf 17046683750) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 128107132035271) (lf 123710025113761)) (node (node (lf 1302559) (lf 10201653272) (lf 1302559) (lf 1302559)) (lf 35737953558553) (lf 7449747535) (lf 68727060930661))) (node (node (node (lf 79790579942186610048679940) (lf 2089087) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 56628540137507) (lf 10201530392) (lf 56628540137507) (lf 56628540137507)) (lf 69823216705567) (lf 53332287348761)) (node (node (lf 10403094675) (lf 3211553) (lf 10403094675) (lf 10403094675)) (node (lf 4094009387) (lf 131954281152576) (lf 4094009387) (lf 4094009387)) (lf 13356277955) (lf 69825498701911)) (node (node (lf 101715094446217) (lf 3187075) (lf 101715094446217) (lf 101715094446217)) (lf 8855301943827497320592) (lf 8560262142083443769480) (lf 6913024067)) (node (node (lf 12819095707) (lf 14630838362) (lf 12819095707) (lf 12819095707)) (lf 106115288719513) (lf 16040714439) (lf 62129856929895))) (node (node (node (lf 1417361) (lf 141304358904033) (lf 1417361) (lf 1417361)) (node (lf 26940786663433) (lf 11275305000) (lf 26940786663433) (lf 26940786663433)) (lf 105015911309471) (lf 14564270233)) (node (node (lf 30238650343447) (lf 3211569) (lf 30238650343447) (lf 30238650343447)) (node (lf 15906218149) (lf 14362116182) (lf 15906218149) (lf 15906218149)) (lf 47833655337027) (lf 123710025195679)) (node (node (lf 102815008792731) (lf 12214902838) (lf 102815008792731) (lf 102815008792731)) (lf 33538930286629) (lf 120410416439491) (lf 60480052314150)) (node (node (lf 87046201075363972919820304) (lf 17046757502) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 279255615845777434) (lf 132506252353743) (lf 110621361578709332299202606)))) (node (node (node (node (lf 1597573) (lf 141303419363565) (lf 1597573) (lf 1597573)) (node (lf 2886000675) (lf 15033573472) (lf 2886000675) (lf 2886000675)) (lf 68723839311925) (lf 1777813)) (node (node (lf 1302663) (lf 3227913) (lf 1302663) (lf 1302663)) (node (lf 8560118005452542083208) (lf 119858981978166) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115691389089) (lf 999920078253801626)) (node (node (lf 7895918115861830975622) (lf 3162443) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16040452267) (lf 15033401440) (lf 16040452267) (lf 16040452267)) (lf 40136939708425) (lf 53332690051105)) (node (node (lf 6241361941) (lf 16107217008) (lf 6241361941) (lf 6241361941)) (lf 105015642742935) (lf 15906480331) (lf 1071986469458493610))) (node (node (node (lf 1613957) (lf 9445818464106941382832) (lf 1613957) (lf 1613957)) (node (lf 88255274378863047984037892) (lf 10200973336) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 35738356244527) (lf 423386199232135190)) (node (node (lf 1204243) (lf 3195157) (lf 1204243) (lf 1204243)) (node (lf 129205167038635) (lf 128655343566906) (lf 129205167038635) (lf 129205167038635)) (lf 9445602264933327044768) (lf 123709890977949)) (node (node (lf 3246879176145877778440) (lf 3342685) (lf 3246879176145877778440) (lf 3246879176145877778440)) (node (lf 97318524526761) (lf 139653681234026) (lf 97318524526761) (lf 97318524526761)) (lf 128106595147913) (lf 141302345441441)) (node (node (lf 6375612447) (lf 1105972) (lf 6375612447) (lf 6375612447)) (lf 35737953542185) (lf 6375989319) (lf 68727060930605))) (node (node (node (lf 6198790635083801870468) (lf 8523595838) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 88859811120685952352403462) (lf 100066832859176) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 96114251527134608856825886) (lf 66526963769417)) (node (node (lf 29138736029715) (lf 3195173) (lf 29138736029715) (lf 29138736029715)) (node (lf 7315267629) (lf 117661166649416) (lf 7315267629) (lf 7315267629)) (lf 1613893) (lf 52232909938767)) (node (node (lf 7969822186296669536392) (lf 1106053) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3557187619) (lf 58829979623499) (lf 59930162520101)) (node (node (lf 14966841503) (lf 1106020) (lf 14966841503) (lf 14966841503)) (lf 105565532897432) (lf 53331750412361) (lf 62129856897071))) (node (node (node (lf 1679493) (lf 141304291786976) (lf 1679493) (lf 1679493)) (node (lf 252227970163589128) (lf 12885426228) (lf 252227970163589128) (lf 252227970163589128)) (lf 140200551833775) (lf 52233044189267)) (node (node (lf 47830836371475) (lf 3211577) (lf 47830836371475) (lf 47830836371475)) (node (lf 3288719403) (lf 14362280022) (lf 3288719403) (lf 3288719403)) (lf 56630687899719) (lf 140202833862863)) (node (node (lf 120409073885339) (lf 12885991488) (lf 120409073885339) (lf 120409073885339)) (lf 252230719546621972) (lf 981897982156300482) (lf 15638003880)) (node (node (lf 123705863954585) (lf 11275477032) (lf 123705863954585) (lf 123705863954585)) (lf 105015911211163) (lf 132506252353737) (lf 132507192090799)))) (node (node (node (node (lf 1335443) (lf 141303419363537) (lf 1335443) (lf 1335443)) (node (lf 11476967587) (lf 1187942) (lf 11476967587) (lf 11476967587)) (lf 68723570810909) (lf 1613973)) (node (node (lf 1695903) (lf 3195149) (lf 1695903) (lf 1695903)) (node (lf 25841543503907) (lf 128655075131446) (lf 25841543503907) (lf 25841543503907)) (lf 141300197744801) (lf 1810525)) (node (node (lf 1253401) (lf 3293515) (lf 1253401) (lf 1253401)) (node (lf 8781505959783715651750) (lf 16107044964) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 360328107062231048) (lf 436900847076180048)) (node (node (lf 12684861595) (lf 1089660) (lf 12684861595) (lf 12684861595)) (lf 855785096552431766) (lf 14832738501) (lf 62129722712165))) (node (node (node (lf 319495) (lf 679987) (lf 319495) (lf 319495)) (node (lf 94569275629700) (lf 109961363914776) (lf 94569275629700) (lf 94569275629700)) (lf 35738356211743) (lf 122060287959238)) (node (node (lf 5570207763) (lf 3211543) (lf 5570207763) (lf 5570207763)) (node (lf 129205167022243) (lf 139650460008506) (lf 129205167022243) (lf 129205167022243)) (lf 5033730115) (lf 15101304989)) (node (node (lf 101715094462613) (lf 3309933) (lf 101715094462613) (lf 101715094462613)) (node (lf 132503030849705) (lf 1015928) (lf 132503030849705) (lf 132503030849705)) (lf 128106595131529) (lf 9445746397716005126304)) (node (node (lf 4228112407) (lf 12483354682) (lf 4228112407) (lf 4228112407)) (lf 66524279119913) (lf 14027448523) (lf 110016824881924623630434348))) (node (node (node (lf 368657) (lf 141304358756543) (lf 368657) (lf 368657)) (node (lf 100617059360931) (lf 117659019165736) (lf 100617059360931) (lf 100617059360931)) (lf 106115691405471) (lf 15101272279)) (node (node (lf 10182836931262867980292) (lf 3211559) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11879686315) (lf 13422608456) (lf 11879686315) (lf 11879686315)) (lf 11953832472922519257092) (lf 69825364451359)) (node (node (lf 32437539397651) (lf 1187973) (lf 32437539397651) (lf 32437539397651)) (lf 3691405331) (lf 12175256455500821782594) (lf 55531914428452)) (node (node (lf 53328528793625) (lf 15704580202) (lf 53328528793625) (lf 53328528793625)) (lf 34638710399003) (lf 62128917192781) (lf 61030076833871))) (node (node (node (lf 918828892453732484) (lf 141303352131776) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 101716705222823) (lf 15033172020) (lf 101716705222823) (lf 101716705222823)) (lf 9371810785588483047582) (lf 51133398278171)) (node (node (lf 84023517438318590189256710) (lf 3211583) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3154468903) (lf 14630551642) (lf 3154468903) (lf 3154468903)) (lf 98530627489893313900199942) (lf 122610245099679)) (node (node (lf 120409073868947) (lf 14362386518) (lf 120409073868947) (lf 120409073868947)) (lf 34638441930791) (lf 5167996997) (lf 59930565173291)) (node (node (lf 123708011454621) (lf 12215001142) (lf 123708011454621) (lf 123708011454621)) (lf 103366643761306) (lf 8855446076609906933904) (lf 140203773485231))))) (node (node (node (node (node (lf 286727) (lf 62129856946257) (lf 286727) (lf 286727)) (node (lf 8265006124671624741008) (lf 13422362641) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 33539064504365) (lf 6107586627)) (node (node (lf 647175) (lf 3227907) (lf 647175) (lf 647175)) (node (lf 128105521160357) (lf 983092) (lf 128105521160357) (lf 128105521160357)) (lf 35738356228129) (lf 414381199000682522)) (node (node (lf 118208171548823) (lf 3195205) (lf 118208171548823) (lf 118208171548823)) (node (lf 7449600047) (lf 14630748250) (lf 7449600047) (lf 7449600047)) (lf 118211393151171) (lf 8265145767599913156766)) (node (node (lf 1946378261) (lf 819205) (lf 1946378261) (lf 1946378261)) (lf 279253966913945638) (lf 7315529805) (lf 486447590205374506))) (node (node (node (lf 73733) (lf 141303419347121) (lf 73733) (lf 73733)) (node (lf 55528088969251) (lf 983057) (lf 55528088969251) (lf 55528088969251)) (lf 864795044787617948) (lf 52232641470487)) (node (node (lf 270353) (lf 3162383) (lf 270353) (lf 270353)) (node (lf 10994736874783114616866) (lf 105565599039546) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 141300197695665) (lf 68725718605853)) (node (node (lf 31337759301641) (lf 3162451) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737416605737) (lf 16107044966) (lf 35737416605737) (lf 35737416605737)) (lf 128106595147973) (lf 141302345490653)) (node (node (lf 12684861589) (lf 1105937) (lf 12684861589) (lf 12684861589)) (lf 31339772813337) (lf 5436465227) (lf 59930565189677))) (node (node (node (lf 1630343) (lf 8389361724) (lf 1630343) (lf 1630343)) (node (lf 56628003282983) (lf 10201382936) (lf 56628003282983) (lf 56628003282983)) (lf 34638576148511) (lf 1777753)) (node (node (lf 5570256915) (lf 3244315) (lf 5570256915) (lf 5570256915)) (node (lf 1417261) (lf 12885721152) (lf 1417261) (lf 1417261)) (lf 6644359235) (lf 69825498701915)) (node (node (lf 88520954912905) (lf 3309935) (lf 88520954912905) (lf 88520954912905)) (lf 132504104607913) (lf 7969930299079227113608) (lf 6778806339)) (node (node (lf 12819112095) (lf 14362001415) (lf 12819112095) (lf 12819112095)) (lf 66524279021593) (lf 14966972619) (lf 130307833036972))) (node (node (node (lf 630829) (lf 1153061708313116862) (lf 630829) (lf 630829)) (node (lf 1384489) (lf 128654135607336) (lf 1384489) (lf 1384489)) (lf 140200686117039) (lf 119311441666201)) (node (node (lf 1237015) (lf 3244331) (lf 1237015) (lf 1237015)) (node (lf 12685025453) (lf 139651399532616) (lf 12685025453) (lf 12685025453)) (lf 13758963909) (lf 123710025195735)) (node (node (lf 10404368998033204142098) (lf 425989) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 31339638579237) (lf 120410282221763) (lf 60480052543558)) (node (node (lf 53330676293657) (lf 1015815) (lf 53330676293657) (lf 53330676293657)) (lf 279256166205636634) (lf 114912858317001) (lf 69826438291503)))) (node (node (node (node (lf 9518817198302440767492) (lf 62129789829168) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 2885984291) (lf 14630469649) (lf 2885984291) (lf 2885984291)) (lf 68723570860061) (lf 1810649)) (node (node (lf 1302673) (lf 3350935) (lf 1302673) (lf 1302673)) (node (lf 6789194545579406164104) (lf 105565330604086) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 292766964886405152) (lf 121510733373595)) (node (node (lf 118209782145171) (lf 3211591) (lf 118209782145171) (lf 118209782145171)) (node (lf 16040468655) (lf 128657893703776) (lf 16040468655) (lf 16040468655)) (lf 963883583311200390) (lf 1843297)) (node (node (lf 4093911069) (lf 15704342533) (lf 4093911069) (lf 4093911069)) (lf 279253416822489110) (lf 14027432139) (lf 131407411765419))) (node (node (node (lf 1122437) (lf 9445818464107210014896) (lf 1122437) (lf 1122437)) (node (lf 55528894308389) (lf 17046683665) (lf 55528894308389) (lf 55528894308389)) (lf 105565801250972) (lf 423386749323591702)) (node (node (lf 1319057) (lf 3293455) (lf 1319057) (lf 1319057)) (node (lf 129204361732267) (lf 123157785346106) (lf 129204361732267) (lf 129204361732267)) (lf 9445602264933595545776) (lf 12839492374438441746460)) (node (node (lf 31338296188937) (lf 3178845) (lf 31338296188937) (lf 31338296188937)) (node (lf 91882494582086001678942224) (lf 131957099724906) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 114912455614601) (lf 141302345490593)) (node (node (lf 2214846491) (lf 11274616839) (lf 2214846491) (lf 2214846491)) (lf 66524816023607) (lf 5302214727) (lf 62129722662989))) (node (node (node (lf 79791760533807327459983364) (lf 69826438225983) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 56628540203047) (lf 10201563160) (lf 56628540203047) (lf 56628540203047)) (lf 69823216672815) (lf 66526426882121)) (node (node (lf 10403111059) (lf 3244321) (lf 10403111059) (lf 10403111059)) (node (lf 7315234859) (lf 12885884992) (lf 7315234859) (lf 7315234859)) (lf 13624713411) (lf 53332690001951)) (node (node (lf 6789122479188201341064) (lf 3219847) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 8855301943827497287824) (lf 8560262142083443753096) (lf 6913024035)) (node (node (lf 14966579355) (lf 15033171975) (lf 14966579355) (lf 14966579355)) (lf 101717107875993) (lf 16040845519) (lf 69826572574827))) (node (node (node (lf 1679505) (lf 141304358904001) (lf 1679505) (lf 1679505)) (node (lf 26940786647049) (lf 139649252048936) (lf 26940786647049) (lf 26940786647049)) (lf 140200551866551) (lf 123709622395033)) (node (node (lf 47830836387863) (lf 3244337) (lf 47830836387863) (lf 47830836387863)) (node (lf 15906349229) (lf 14362132566) (lf 15906349229) (lf 15906349229)) (lf 56629748359235) (lf 123710025162959)) (node (node (lf 120407194837147) (lf 12482723845) (lf 120407194837147) (lf 120407194837147)) (lf 33538661720085) (lf 129206509461699) (lf 132506789159081)) (node (node (lf 88521357631641) (lf 10200743953) (lf 88521357631641) (lf 88521357631641)) (lf 105016045559979) (lf 123709085556937) (lf 110621361574202983892762670)))) (node (node (node (node (lf 1204359) (lf 132507192107217) (lf 1204359) (lf 1204359)) (node (lf 3422871587) (lf 819217) (lf 3422871587) (lf 3422871587)) (lf 68723839311917) (lf 1810629)) (node (node (lf 1433735) (lf 3260681) (lf 1433735) (lf 1433735)) (node (lf 8560118009301034123400) (lf 123157516910646) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197744825) (lf 122060556427418)) (node (node (lf 7896026202252887867526) (lf 3195211) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12819226791) (lf 139653010145376) (lf 12819226791) (lf 12819226791)) (lf 44535120453641) (lf 53332555800657)) (node (node (lf 6241624093) (lf 983045) (lf 6241624093) (lf 6241624093)) (lf 104465954168998) (lf 14027432133) (lf 129758144315562))) (node (node (node (lf 1105927) (lf 9445818463007429755056) (lf 1105927) (lf 1105927)) (node (lf 95119098552483) (lf 100065759117336) (lf 95119098552483) (lf 95119098552483)) (lf 35738356244511) (lf 122610110881991)) (node (node (lf 1543675923) (lf 3227925) (lf 1543675923) (lf 1543675923)) (node (lf 102816082649251) (lf 131953878499386) (lf 102816082649251) (lf 102816082649251)) (lf 9445602263833815416992) (lf 14832853197)) (node (node (lf 3246879176145877762056) (lf 3318163) (lf 3246879176145877762056) (lf 3246879176145877762056)) (node (lf 106114751783085) (lf 16107110512) (lf 106114751783085) (lf 106114751783085)) (lf 128107132035269) (lf 9445746397716005191888)) (node (node (lf 2080595991) (lf 12214255623) (lf 2080595991) (lf 2080595991)) (lf 35737953542169) (lf 7449731143) (lf 68726792429645))) (node (node (node (lf 7379382255801213173892) (lf 69826371108926) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 96218610196643) (lf 102265856147496) (lf 96218610196643) (lf 96218610196643)) (lf 96114251527134608588390430) (lf 53332287234073)) (node (node (lf 29139004465171) (lf 3227941) (lf 29139004465171) (lf 29139004465171)) (node (lf 4094009381) (lf 119860189937736) (lf 4094009381) (lf 4094009381)) (lf 55530236715075) (lf 69825364451415)) (node (node (lf 7969822190145161576584) (lf 139269) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3557187603) (lf 50033081278531) (lf 59930162274341)) (node (node (lf 8191210140627843104918) (lf 835591) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105565532782744) (lf 62128917192783) (lf 69826572574799))) (node (node (node (lf 1417373) (lf 141304291786944) (lf 1417373) (lf 1417373)) (node (lf 252227970163572744) (lf 13422362676) (lf 252227970163572744) (lf 252227970163572744)) (lf 140200551833759) (lf 52233044189259)) (node (node (lf 47832446984211) (lf 3277113) (lf 47832446984211) (lf 47832446984211)) (node (lf 3288719399) (lf 14362312790) (lf 3288719399) (lf 3288719399)) (lf 56630151012419) (lf 140202833862815)) (node (node (lf 102815008776339) (lf 13422362629) (lf 102815008776339) (lf 102815008776339)) (lf 270245118056103956) (lf 1053955576194228418) (lf 1925227)) (node (node (lf 123708011454623) (lf 426001) (lf 123708011454623) (lf 123708011454623)) (lf 104466222637226) (lf 8265082710607389065360) (lf 140203907735759)))) (node (node (node (node (lf 1597587) (lf 141303419363505) (lf 1597587) (lf 1597587)) (node (lf 11476983971) (lf 15704342545) (lf 11476983971) (lf 11476983971)) (lf 95507501207548606221221916) (lf 120960776175764)) (node (node (lf 1695919) (lf 3244301) (lf 1695919) (lf 1695919)) (node (lf 58827831877675) (lf 131953610063926) (lf 58827831877675) (lf 58827831877675)) (lf 141300197728441) (lf 53332555817037)) (node (node (lf 18143619768341) (lf 3342667) (lf 18143619768341) (lf 18143619768341)) (node (lf 1450033) (lf 983140) (lf 1450033) (lf 1450033)) (lf 396356904081195016) (lf 436900847076180000)) (node (node (lf 14832345243) (lf 17046683653) (lf 14832345243) (lf 14832345243)) (lf 104465886920854) (lf 15906480325) (lf 68727060930667))) (node (node (node (lf 581639) (lf 6577340466) (lf 581639) (lf 581639)) (node (lf 1368103) (lf 117657945423896) (lf 1368103) (lf 1368103)) (lf 69823350956087) (lf 122060287959190)) (node (node (lf 1812127763) (lf 3227927) (lf 1812127763) (lf 1812127763)) (node (lf 837765199746654370) (lf 109964048269376) (lf 837765199746654370) (lf 837765199746654370)) (lf 5570601027) (lf 1008927827197264028)) (node (node (lf 88520954929289) (lf 3342701) (lf 88520954929289) (lf 88520954929289)) (node (lf 132504104607919) (lf 17046683768) (lf 132504104607919) (lf 132504104607919)) (lf 128107668971721) (lf 9445746397715736690848)) (node (node (lf 6375596055) (lf 12885426183) (lf 6375596055) (lf 6375596055)) (lf 66524279119897) (lf 14027448519) (lf 132507057873101))) (node (node (node (lf 630801) (lf 140203773386943) (lf 630801) (lf 630801)) (node (lf 783718705347707014) (lf 119858042454056) (lf 783718705347707014) (lf 783718705347707014)) (lf 140200686117051) (lf 14564384969)) (node (node (lf 10268876947) (lf 3227943) (lf 10268876947) (lf 10268876947)) (node (lf 11611234469) (lf 128656283091016) (lf 11611234469) (lf 11611234469)) (lf 11953940561512599404548) (lf 69825364418639)) (node (node (lf 50031738724379) (lf 10200743941) (lf 50031738724379) (lf 50031738724379)) (lf 3959840803) (lf 12175328513094859710530) (lf 486444291670442020)) (node (node (lf 53330676293663) (lf 16107044871) (lf 53330676293663) (lf 53330676293663)) (lf 33539064487963) (lf 62128917192777) (lf 61030076833839))) (node (node (node (lf 253969) (lf 3162371) (lf 253969) (lf 253969)) (node (lf 97318121824393) (lf 819252) (lf 97318121824393) (lf 97318121824393)) (lf 9371806279240076607646) (lf 52232909905947)) (node (node (lf 84023517546408279781031942) (lf 3277119) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4228243499) (lf 14630568026) (lf 4228243499) (lf 4228243499)) (lf 98531217785703672605851654) (lf 140202699612367)) (node (node (lf 837756402579759250) (lf 14630469637) (lf 837756402579759250) (lf 837756402579759250)) (lf 34638307680295) (lf 6241755211) (lf 61030076801099)) (node (node (lf 123708011454617) (lf 12482723857) (lf 123708011454617) (lf 123708011454617)) (lf 104466155389082) (lf 8855446076609772716176) (lf 1080995317913600174))))))
set_option maxRecDepth 524288 in
private def p2307236 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1eb43ac4d1381ce18ca688c6011979343634e884699e327e46788d21140a344c34e8a2d1a4a280422f80b1015e1c9c6884cf19a422814689869d145a27e46928a0108be33c46868a25016202bc049808f0e0e1a2c42188470f361e7c2008a21096621643c84d258816211a691c0e70c5d3486516869d1a33315c4fc4d0d945a344c678869d0126023c68c872710ba21bc3838a050d1a343268fccc507f13466689869d145a347c3f88d191441347e05980b1106634763cd88429a3334644214d1b94421fc44194d198f46286268bc7f1143a1d2c5104d15943a1d0c50c4d1399e2024c047870b0d621c32688ccc50965343e3a18c8e9a1b211c20084051999342e2188d09880212b2683c3a913f133c66828a2519e228b451886c10d3a02cc0588093011e214442a884710861f2c21884010f3620cc39387090d1a27e42058ccc9a0b28b434e8a191a071eb44214d0188b2280267fc7cd0e961d9a67ec4b3140933ee2ef86550e3933e61a8837099ef13ac65c4cf58f96218a679c0af015a0e841d783c513fa27c4084866102ad33c6035806f0de21bec35f4cef821230f2676c659198d33ae304883e99d308bc5ce4ce7845e1d72672ccdd1065338e3e5885099c31b0466fccd310a133763cd875899b709243b44cd98bbe1c7266bc109079a055a668c0af015a0e841df8cd08eff1a0441f88510aa21dfc3e58cd58f222882669c7d1143933464f88ccf8212055a666c3f91401332e20183e6999302bc05683a1078a055c4f84cc783ce1c7a662c401108d330e20a8cc1845e0de265fc4eb0a8d32f6078862e99770cac4074cb98f961d9a65bc7cf10a132d63e5886099671f3450e4cb183ba1c8a657c7450eb532b62bb869a995710e45e74ca98fb61d9a653c6cd10a132962ef8812994713d43b54ca18fb61da264fc3cb051d32763e587689937136c3ac4c9989ae13b428f4c978c062dc264ac7a31091324e0788c9188660e22647c2490ed509be1378136991b13d450e4c8b8f462112644c359107d321e3a28c858f3a1d62641c1e101b204c2441c94f110532060f28b7996f2023263fc0f10c6131f616b82d1091d31ee2ef880c98f30d441c44c778f121e0c2c0855c98eb1f6c6184c7383be10f42464c5b816202bc1dc83a918b62812638c0d906e531be0f3872298db100c2454c6b877231a61a9840306e1319e44d806898cb117c2594881910208a41b4887f107e18140074b7191022dc2631c431080212ca630ca1d18bf13d43164c5d8f46210a62dc9fd18b3119425a4c57882a211a62ac79f1085314e04687e9115e24dc4a34915853e0a8c341868102be058c2ad855516dd10ae4a68914885310ac03b842898a30f2c1cb4c4f90c221942348b8e989b0eec625c04b026d312631f852b0c89311e23388698ff221a2622c7f70bd620d2621c46510c931061e881ff02ad30fe337873e987b19843204c238752308a61dc5050c8130e612c839a986f1bbc2828642986b11245fc4c33931e1e8c4c34bad805a009c5d64c31887e214a617c23f073530b620a8bba985710fc42a4c29811a114c456894511fd309e3a58c2589ea1d9a611c02b0052304a5f6c5ab17d930460168027182122c649c888f811a223c458480b891a202c3914c2188622fe260fc40b07cd30762ef8722983718043618682983310c41cc4c1782fa1a6a60ac71b0a45304e1a883749823177c2914c0f899a1422606c17d07fd302e4c58bbf130d30263f28850980f1f44602c7430ecd300e27a8c018e861daa5ffc7430fa21da25fec45907312fee23783f897f31b3442a4bf787420e625fac029004e04da5f9c23f073d2fc618b80a097df1b443918bed8b5a21425f5c6c110a12fa6373863e97cf1bc44324be58d8221525f1c8eb118725344614be190aa16e442948c5929e23125efc7ad17392f7631685b710a12f6e3eb885097b30d1c25a4bd7880a211a5eac6f917a715c434d4bd18df61a5a5e7c6c710a92f3632e86f10c7d2f2e32e863e979315cc34d4bc78d621a5a5e2c4eb0c892f0e3e88852977f1d0c5df4bc18ede264c3d68986977f00b4015875c977b1bec3224bbb8d42211a5dcc4f30ecd2ede3a1875c91bf252c46f4bb5805600a41ba4bb389f618b42dc876697631bcc39f4911929624425d7c74b107d2eb627a851e9757180436a84fb0c592ea62758766974f197c3204ba590e2198c378873e97470d4c205837097431d34301883e973f0d441d28374973b1d0c3ad4b9b85ea0a925ccc915129a24125c7c5cd171d2e5e15e8798972b1d143ce878297271d143d1878097231e8c5b04b8f863602825c6c7450f112e2e07c80f716b92e26239870510d52e1e0be8696970b13ac2e84b8381e20e225c0c249070d2dfe3c9879905de165403e4b7d862e08825bdc22304412de64548b7780d22216442889c96eb1f345864b738f9a1da25b8c87f001d2dbe007806910fe253444d4b6b96d6229a5b6c91516d725344904b698ae22d9e37f869296cb11244294b638f5a2d8620a884496bf14042b684d296bb09341278b5b801e0234441894f11512d66454808c96af034c0684b55899e1e425a9c3cf02ad2d460848640969f0ee45474b4d969a2bac32a8ad4969b192c3278ad896972a443278a9296932d1c54783b914e12d1e1d483af14e92d16576864b16152d0e0bf801100f9) (ReplayFast.packedGroup 6 0xec07f40fb807603ea129c03d04a5094601e825084ab00f412a44fd807e13f227fc03f09fd137601684dc89bf00b426f45e181561782027c027009d0136013804c8bcb02ac2f245e38156178a028c02700a1138601684e09af30b7c6e34c0f816635e25cdc047181d17f605985fc8a1f011c287450b808e142a286c0470a191426023850880b3010402c45ff816617fa2fbc0b30bed17ee05985fa8bf302cc2fc40e5806203921a5c0b106950d260588348869f02c41a74201815e0802103c0af040d01560208054841302bc10440578082015a164c2c91735080e0578202971f011c5c741138086044a08ac043022904660218118822f010c08b4263808a098a08dc04302350d36058834c847b00cc11e4205815e0812130c04504c10996022826484bf011412f44e9806a13a211dc033047508e601982389b4f02bc6d34d678b22359a43fc7430e9a1d3c007823510fe25344694e1f8ca632f270ec83b06b608cc3ad4e1b83ce0edc2454e1980f610ba70bc05302ad38562b886929c2715c43c84e118b9e170441a4e0f905e170c41b4dd78ae2375a706c0530a9917462b885d09be70e9c5c148a980a6056244ecdf70fc20234454894f113a37cc3d587a900d1382e0e783f89c1303540984e078f7e1f0403e4e05832a211a453c8a70119380e2b287909c030b8c1604dff89ea36726fec6f710c937ee16c83709bf3148429184bb09bd37de3558df5883a211a6f9c8451086107420d86a900d137c61838305070d37be2288ded8da621526f5c0d9083a0dca6f4c3510752379e20e88471bcb06541b948a380d224dc4514de38dae3786300862c9bbf1e7c4224ddd905e166c41a4ddb8f5a20326ecc4c50ecd220e441800e9baf1a743494885865a01a444288ec9bab1d0c3b3883f098a13f26e9c6a9097e374603484dd113e24264a589089b9f0be417b83869b9b0aec1fb4dcb88020fda6e4c7d1194d241e4a789069b8f087411d4dc580a6053a6e1c21f07ed370635088429b7f1f2c4354dbd849a1d3c3b44dbb8bde1ce26dcc6c71a612dae5b5808c9b6f13ac5f586449b6b0af41fb4db3863e10042574db189aa1d726d7c6fb10d536b611f828e9b571a846814da990a21b0431e84eb180d369e0e18199040536766ce87669b4b174c2a34da3880221126d0c7ad1089367e2b784d29b3b20e43184b7f90e617d441a47c587fe0fdc0ce8b7e8f871f0c03d87c49b370cb46ccc08d114e23aa486c94d1219365e3ad87610e8e13726cac35908920f9a6c9c439151d364627a86329b1f03c43194d8d8d56211c0c7871e9b1711446c4c6e110a9361e07886510c61361636587230b5218b26c1c49f09260e5a6c0c5df0f9a1e7c4064d7f88c635f608283989af72ad42028aca9af3166c2fb4bf1808a2fc26bbc7f908e2218a6bac33d0ff220d26b9c47710c935c61a98351151935be23b8d6d8e0a21926b5c9e5014135a63a187451649229e4a688a69acf133c2bb4d6590d6218422f887c928325344a04d63811a03ec456894511813586218886a9aa70d4c1b84d2b88de0e7a68cc23f0ed5345e19588129a0f02cc05684eb09ea34aa682c7431a4132e65148cb9141933f63588a14997328b434e8d17108e1004421879b1a0e33f41f08cf11a0a21e450e89f91a4a280422c83f90d1e183c50c87a30c7a1d0c51084eb1971341634e8d05144a21cc68c4d079a2e28c45168d05144a02cc05880af0d3a210c423879b080220cc3e58853086212cc68c4cfd9a2e28c45168d05144a1a744fe8d07016602c40578843108e1e6c20088330f96214c218843f19f9349e2188d269a0f27f468b8a31145a34145128cf10d3a2874683843f140a21cc50a8843108e286416d840113fa1124500843f140a113c2288431134a028c4ac87430f6e354c3f2884f011a22a4453894f129a22744908069031e1c8438f86550bc5354e05880af095a27f43b48767049213ac4fa864507a2354a6afc74b0fb6336a683cd0701ce33c4307863e9a0f341c4fe4d199a322812683cd0707120d444fc4d5b8d620f8268bcd05144a33c46ad87cb1a2e28743b384eb0c1e18f26aec01f019e32b26adccf11a0a2894516869d10d62184218886f140a2f5c6798a0108de183c4fe863f13f2039c63c4d5993e204244fe4c6398c6214a65cccb90f21355e11f8c509aab1f2c3c94d53811e26a408980cf07f13546218848c9a9f13ac31e4d4d816602b44d480930a9a153c271850e99b328743ed8a2091371d0c41f477f8c9233621f0ccf10166183c057806b00de1afc39f8a11145a286434e877f141a340c512886d1462210c423879b08020f823bfccf10c1e01ac03786bf143228b434e80b3015e1cfc50889a5014625646818a2510e621b45028a311086211c3dc87b708021064034889b129a1dfc453885310aa16e436e808d0fce2872668cd0719a227f26a5c7cb10a5352621f8cd399a6214a666c431087233326a3c60118bd0f8636b860107c11dfe218808f00d610e450083f90302033c31f43e18efe1a0c42a815b08620f846664d458c92350e27a85df0a35350636388509a7f10e44294d3d89ea301269dc79d195d34e63e888509a6f0e143b64d3587122e2c1c348ab91560232699c4f50c6134c63ed88509a5f112442a4d2d803e05f46564d2b8a8e2822694c4e30ee1349e07383889a43)) (q (ReplayFast.packedGroup 6 0x122470d848b0172061419080db116e22aa790c5c71acd3c7e3a78b5a9e3b1d2c5864f1b8b061c9278cc3bd1dd70d4c7754f178b4e157a78ac5df0cae1c72789c10902a53c4630488869e1f10e442a4f0d845e1d0c6748c091e171d745ac858b16ed3c263de8069127d3c1e50d89d716f13c1619882769e071984780c1090c7d3bfe3a88efd8c0e20fa77dc1e90e493be6123824316b53bde2e988329deb1a7c779c5d90e393bc619584889ddf0f34776c10907313bae2038ee984560dc2773c27704ea083412a4ee586562722771c6090c0e05845ad4ee18656204276fcb2f0bbe2b7a76ec55f0856319a48ac91507c93b6e2ea8b789db30c845bc4ed786560ed42444ed588920e22769c601107d3b167628b009da32c6c3a58b189d9f2c6c3ed8b189d9b1d6c5ac87a516ed3b2e226844b16f13b263ed8b289d8f036c44488b89d8b1f6c57f4ec38e862cb2760c79b19d13afe07383989d7b1f6c5404ebb82c62dba75cc8b7113d3ade05580a70e453ad63a18ab29423284400d8017003224b2759c74315013ac61a9883e9d3f3a7c0b24eaf836202fc0c281649d5b1e9c4de4eab917e22aa754c1e91d4f22344684ea5910e2462751ca7b0d8629e2750c74315fd3a7e4628b589d3b18043174e9b9d360f0c1dc8a529d3729641de8a749d333a641d883bd14e13a6652983a914a9276620189d89d2f3a5c74c8afb0dae2baa74cc6c70d9a2ba274bcb1715f21b0c5844e9586b20e1a749c2af0f293a4658986a116093a3e381870500353a362e085cb0a993a2e219840509113a2615e87c49d0f2984742c64b14b93a0e2ee85d716f13a0655a8acb1cff10cc1f34e7d95e22bcc57787cd0f0539ee49d8c8b12a139e654e87a3153139de1e3804b04ed39d658b86a1161139ce0e482029ce30c5418c82209cdf381c3c84e6d813e171c3cc89cd057d39ae2e585c709a539a602380430c81399e0e981189ccb28e46978a368bfb17042fe4e638b96143a650c74b1941395658786a11601364e72a88551a5e364a72dce5b1cc32cd43d18b229cbf1f343c04e5d839e05fa72dcb351ca22c8a72ccd691caf1e8c3ac4e55954e30ac5464e5392a224ec728c7450eb138f671e8b2f0f462c72727cb2314de2cb46878aa49c9b173c4008e4b81361c2a724c81910421e42723c1d3022939167228e470caa196c5214e4795b2196451e4e459626293432b8ae29c87139c2a34e3189c6151a712ce311c4939060e9811a96eb2dd45874e3f815a01621e0c3c114aa0eb451943c187820eac51b4e3d8f3e1eb458d4e3b96161a8457e4e39803a0c4415f806d002d38de54c89e114e138ce52080f1152938c67188aeb0ca6290a4e0c9c11c66210a4eeccf10d6e277271ac10f073138ce422840b14fa1a8453d4e318c96196451f4e2f9352192c4da4e2d925a1a844d44e2b899e13944f44e299a4a210c713c7ad14fd38965898af50c9a2932711c031006a187a710ca7d14f2192c5434e1d8e8635e612489ed907e1dac314c629071527a63c889cd0f91279610f839693c308bc5d149dd8d161ae44e6807c9383270442149d986a60ed44eac22f06e127462b984d2939b1e4417187989393079c1e0848e938b0d6421983ab1701270655786a1155926f61168b9c93730d4470e4023932a008a4dac97d137926c64ba89b8935b25b44da499d933a26c24d4c9851359269e4cc89a8930326844d34951932225424a7c979129d25364b4894c929725844a54945931a251249dc989127524de4b28936926325c4498492d930224b2050c95d014124ae4ae892a9253256c4944041805e010201bc953006d240e012890292ab00cc6bc4059805e016202ac02f00a9015e0178056809f0294027404d814a0132028c0a500a1013e01c804e809b00e4026405180720142050c9550141006e00d80a0803300640504017802e0282011c9e1004526f64e480229373270401149b59372008a4d8c9e9004526b64e880229353279401149a793da008a4a8c9dd0045253e4e28022929b26d4011494b935a008a4a2c9d9004524ee4ea8022926f26c40114931937a008a496c9cd004524ae4d480229253269c0114097812e008a04ac0950045011e0238022808b011401140418082008a01bc0370045240e4a880228133026401140438086008a034c90300d1003e481800e9133240c44c408d926e0232445c9371115247649b891c91432514450488d928a2232444c9451111246e4a2891a912f251444b48a592962292443c94b110d235e4a588d6917f252c45f48b7929622da44ac94b1129249e4a7893a922f253c49848fb929e245a472c94f11c923564a788d4916b253c45a48af929a22ba479c94d11f5238e4a688e291b7253446d48bb929a22ea305c92b0c1522be493860a915b24b430548a59252182a1b1c8f306c50236457808c914322b40464069914a01a244fc89f00d122364508068801f2234007488b9116003a444c889001d221e443800e9b23193c6c84b8b80762e2a5aec03d16b9313e0238c4e90ff00ac43f4c83876e320a6e3c7cd184d35fe1e68d7e988f21bc6234c5b8742316a608c65518212eb63278bac81fb00ec07e433181520cc2197c0a9065d0cce054833283d3029c0f441ed814e07b20f5c0a703d5036e01480da81bb00a406e432d81520cb2119c02b046508d6015823481ff) (ReplayFast.packedGroup 6 0x29f47ac86591e9a21546c6844d08963e4c3548f8f1e962a2a7cac0e103553e4e42a844b089a211c421871d1e7210347c6c58716f13d3633989f71366259c36986d11f1a1aa43558f9310a63d345ac88c516ee103442282cf07ca0fa41b081669f2727dc4d9896708963e3e7c98b589f1b1b4436989f71366259c4238843081a103c7c788531e9a3e327c7c6d10da627dc4d9896708963e365ac8b770f6e29fa7acca35150e27dc4d9896714fa3e3c35486ab1f1a34bc42a8a7108621134225843914ea0f347768e211eb23e4e5bb840d108a1ee453f4f8f946a2a1c4fb89b312ce29f4423884317ae10342078a751f1e34bc42a8a71086211342258f91879a26dc7768e209f1f28d47c6ca530d821b3453c8f0314e23a641ac84491f172e045404f898b1e17da77dc40503ce122a73ac9f9002e006c00c894c936f3ce44538f431196161c77d40ff830a03fc4db8e751a49272e3258af8936f03fc0c289cb136e0ef40c280ff1d2234924dbc0ff030a26dc4e5ca611e7e297a4dbc0ff030a26dc4e58afb1ec3102c1a98d251c130f9c33c88549397102c6a9822506a60dcc7758f2715f6112c2268a131306273c1ec89c11a4a16343538b7711462d64474893d0db638247b28eff17b61eea4dbc0ff030a272c79f897f141e26da4e5cf3f141e272c4bf8f609e7f1a8469240ff81fe29bc79f8f87877a2cfa0dbc1b7017e059a79fc0ff030a3cfc5374f8585f209d27c1c5d509e214827c0c1bd036604d27bfc1c10d962d627b1c1b91ec53cfe2058f271645382605c80bd07d620fc17f8e0881ff19cc0c280ff1e7e29827becd25108a16347758f6903160f9a79fcf3f077a2c4a7bcc35308163494422858d1dd637ac7b4c6ad111a24ca79fc40b1426260c1a98d25108a3794388c58d0d5a24d4775806881ff061407f87111e7e3da442a4f77803224da7b4ca6b1d320efc7bb8a329e7f215436886d31bee26bc4b189f30816349442286a906a6354c1f2885305b23cfa388c711074a0ef41dd8f6910a93dbe00c89a69ed32a847b78a4c8e231c443398f69136e265c5facc2312d51c463398f6910aa349436086cd0e221c544db8bf512f63c0c4af4eb99d72036a4dbc353081634946fb83e710aa1aa43698f6281ff06144db80ff14d53bce3548ef29cb31ddc72c40ff88922954218867301fe0e841df8a331ef2112421c844b089a102c69288450d5237dc52a8a331eee26bc4b189f31eb22ddc3dc8a629ef718cc31680c301f53dde36086cd1e06297207fc44914aa26bc4b189f30872112c226843106a6102c7bb86591a4a37dc4228d5306e61aa416c80d501fe2ddc4468c67114621445ac88c911c624f444e87d702ce1eec1f58229054d3dde52c89af12c627cc51983cd1eee3de63258eed14b93dde2058d251bee21146a986a905b23d0a7b6c0b70c0a18ba7a1cb771eda2d624dbc185136e0eec1de8f429eeb002406d4ec99d922cc27a1c449154229347b78a2713c6265c225844d081634946fb88450d523d0a7b9c8cd16b207a47b8c5d50e453dbe36086cd1e062bd27b6c6d11e722fb43548ea90e4538263be82a681ff112c224844d06a61b44366871511422d645fa88c911822ddc16783eb02ce03fc7044f6b821205524dbc9b71ed3102c7938a169ecf148c50349b786a62ed44db8d250d52102c4228df70896113433983531ece00ec003803913c619647758f63026a228c1f5871511d221443bc82a69ecf19cc7b0cd250d5237dc225844d06a6102c6a98eeb1ec608945bb88a307d62d6447486d1054e227442849b788163d844db8f2714893d861a986cd1ece2ed47b04f67807e00ec4f1864b0c653d863668d250d52102c4228df7089611347b0864b1e872c7c3dc8b771e862d627b2cd531dd608945b74f618d9a10e4225844d1ec13d7e30280bf0c5d26de20589b71e4e2bb24dbc439089210c47b28f5f137e3bbc4db4f6592e63bbc4b54f5f9a4a1aa420588451bee112c226867306a63d7c3888851113a3d941f582cf16ee228c5ac893d0fae27843dd4f65889a102c7b1c3531dd60dcc44680b91192059a7afc44908163d7c226844b087237dc69286a91eb63d867ac8eeb16ed3d7e7938a989ebb0024006860a9eb323347ac8b589eb71b047814f5997da07a43914f5783661c7a5eec6df17b93d562db862c9ea71b7c6044f51854e0faa79cc6d11e7106160c28a889e9f1d145414f4d8fce2a027a5cc0915013d263a48747110506160c28b1481ff02fc07f4f47843e0afa7a2c0a5015209da7a1cc0916513d0617d830504e13cfe1808b788983130441f4f3d82b60f9a755c3891be23aac07e4f3b8bb2146a79ccbed0e393cde15987929e6b100c6eac1df091506161a989e71456266c5368b41167a0ef40c28b21045e3c9c20484071e6a1b0436986d10d9a375279acb3d077a2c84793840708122d044cd8a2b13ce2154226844b1e1a2caa799c01b002e0112798c04b04e937566ea8f0b1655375657b899b1456279c4298b6508962a8c5ac88a7111e2ddc47589131e063ca41988a4f1cee37545954f2f847e09c2796c04b0a453cae3ed8b2a830b0ef451589e70872214c42a85b90da60612794c7af0bba2032785c22f0e8633a43f38f0a9d9b1d143f18ecc830b0d4c21c840303093c9e1178d529e4b08bc3b04f238fa22caa0c2c37307ce))) (q (q (ReplayFast.packedGroup 6 0x2b221eecb3d0bb603fc1ee83bd1f721b041de8439089210c41a984010812101c4f38ecd164208bc1ba8f4501a62b447d4887301aa413c7b186db1f2e3b2c7a4875b0b161d72827c7370c3e174c2fa84d515ca196c79643dd9456176c07f83dd077a3ee67938b209f532a8c5688a4f10e640d2789c34510650f761a989e707ba3b361de8bb487bb3ea442883dd080e10241de83531d9a3c4c7cb8ecb116a3ee4304860701b63d2c4414f13877a16cc344868510721a74590822f06ea034c8274ecd9f523c4c7664f0d83fe12c2766c4070896113420488511d9a223c4a48851100a1fa47868b209e2721441de8439089611241a987e50b6e4144590822f06ea034c5518ad115ee3c4c5275051880e0d4c1de8f63164208bc1ba80d320aa414405b86349f5321441ed83dd080e1024225844d100a0d4c7d490571f2e3b2c44789491f7220e430486071106089410c8ef90fd215543c3858d0d09415e42887e516553ea62038409077a10e42258449089a0d4c7d480d301aa0dbc5908f0d20a93ea61de83531f520dd282ac8051ec62c84828883f1e921d2446e88ed20a709541988270a0a320e46d8861e9d9b3b34590504f8c3e1354826c75d16413d8e3588b068bb7176c7a88f62a08b0f94821c20f05960a9a7efc21304693d8e534840b108a1eb45314f518bb6410c822904908160d4c1de8d25108a40347f38371207a37943d9879f044a3d441f288530fa23f7a7a8cde506a6102c7f3884f1fc2319c7b188e30cf23d42825c3e50ef2214a388cd25081621142c683bd1bca3b2c36d8710a087176c822885520860ef4824c40b1b422c7a823c6b10c3d3c4e0ff8f12a08727844288a17208541162058b37077a3c9c58e50438fae1f447758353176a112c224840b1a4a21146f287b31012227c76588df00723b9a263c4c716e1410635286a71d9540fe46181b682c7058c0af80da9e270f3478950078c02193c692862d10a2065435284f509e2401a458c1ff0e751b8e45886e2a04308bc69d4ef190a232dc3e88b248bb729b477890211c7e176c07f4fe181563f8281ec44b20771f6442950399e8a08bc50b503583fe0f342584cf1a06a02bc0598cf10e8140de0ff866519ad40868108ef1a04a2ce47788ad0a0433f5459c8b3d204203fa81ac0af01661cfa819c03f007618c2818c7cf10a540be448804ea05b160c765502b809e40a613b827305ee0cc2813c5e1204701a44924f918cca3c02791c64f1ef53bc621c8ef08bb70d4c4f38a2b167a2ce457283bd1dd63f542ed8a4f03fe3c8c57b866519ae2a8c22483891d2a2d941208be1037e0c143e7808d1d5623a405f8f909e47293c0ff86c1077a2ce436b8b071e46214c3e78b330cd61ac434987390ae215ac2fc4f238dae2c1c52781ff0d820d4c2188449109e2a8c1e6866b0d62056439c80d30ba6408c1b945db877a3bac4cd8a2b13ce012c32d8c71204e176c791502797da16d429045db909e3b2c2ed880d0b163cb2812c3bd076a2b3a778c4031de1408679186c108922a8c8108a4f0cde40947808af6a04b11245518a4f079a19bc0ff884f08620ef436086d7160e1ac439c8b210ba63c9c811c81108020c7c25650219e320ef44cd8a2b13ce0d4c6388b2b20463e5c76590211641408e2da8c071641408611787af06ea1d6c06a8f48a03f192480ec4f520371d9c41c862ca033403480a8c67202f1aa43d98842a02b1aac809c40f108d4046484889ea01f36347798c66a01b1034805c7b51089402616c8844a00f112c226888f1d96252420687e90f562112802c74f04861da2801c4cf200316442744fff83b21c827fec4f50a353fee44a889e9ff3079c06d4ff78e3a06d43924ff58bba162c4064ff389da3fa27f8c1e5032a1c7a7f7cf6d1d8d3fb605b80fc9ec7228c474840b06a63d8a7f5c32d10253f76478832d10213d8e5d18f631fb93fa6301862c9fcf00a401583769fcb1ecc4064fe39e06282a7f0c0a910213f7e3ec82a711d2286c4514e8381563a0a7eec3eb044a0a9a7edceb71f6a1c8a783c98b1e0d3f662058d251bee211435487b918cd3f5e0aa815703420812791cf2310a53f567e88b389fa7177c4084fd19e46214276bc4031dad3f3e2df85fa9f9b2edc5904fb79f6e1a4a7e5c8b701b53f262eb855e9f8f238c1534fc589d633ba7ddc6a31f753f0e5988745163d3a9e38f871d036207a42ee8ea69f83100c70d4fbf8c92177c3bf81910e451e862ed87a110193ef61248b0c9f77057c3414fb98d0615fc3444ecd8fc23b327dbc1cf0d313ed60f488a111a13ece39185850e3d3ec60258f589f5f15443c84fad833603340724fab8cbe18fa7d4c22f16413e9e2ef880d10220b541964fa58fa22bfa7d1c2491d293e8606d83749bcb0d4c6f24ecd845e3b327cfcf971f3e16145bb49c1938221426f2c4091bc93e7e4278f97101a3e762c68b769f3713442e285089f230a9c1f64f4b844a0dd2638c353081231c24e0c7d114c9061614d879281ff061407f8a8b1e9629f453d86c710aa10e4225844d086234bc5388a870d4227dc4d9896707b2270442382db081e3e4432c8f929f2329d44fb89b312ce29f47c88a349f33103442282cf07c93e5e226844b16b13e3e38f871d03d2161c7534f5997da16dc2904f4d8f7226f276ac3591da93d2e07f8a87030a2a2c4fb89b312ce) (ReplayFast.packedGroup 6 0x1b3c7ab50e181f218ba86fc013002200544ae807300e201d4435886108be11a4438886f1686267401189891a061a7434b8e2c898f131c4b44c4f911a23e420f44c7802a004c0088c4f08d2027426389b520b21c14432886f133a008c86f90e121cf38b4872cd031311438600a801300224384692893111ff05ec47f869aa1c3027400a869d0d2e072c71186450cbe142286fc01500ea26442bb90e4a1bb1c043494f8f82f61a5a47fc78f07fd131e4b68c4f21ba188400a80130022269c23481ad0902437c4b084c710ca1b0437b87011c5e26740088015002626144ad80251c5a3634423884305b63e3a263c1f30c420ea41a88469109a00c4017801500260044438886f10b22614717899d004623fc317862d01ce03dc0a781d707a2056c49b84c7126205ec4968e2d0d05131e4ad8953004a102c6a9883f2032089426348ff83e60ea41a881ad090200c401780150026004436186cb125a23fc073814f03ae0f440bd893712e227844c448ff92b6254c0128fe711fe0e2286fc015002600444d383a906a211a40d6884d0902256c4a980250ca603c47f3838921be2194438886f130a26740118cbd0d9623fe45088a711fe406422a50df8d82387a86ec96d0f96313c0d690df08d20054009801110ca21bc01190dd1311437e00a801300221c0438290e0a1bb20f44a98015002600940088871130a26744d387ad129a0ea4681880d0d5641a44078dcf1d05313e4b68c4f0ff2119c1878319002a1ff403a809f0aee26440088013128a1d2c01189890f3a262400a80110026008c3e590dd10b2008c4a28989005e00cc4ce8cdb12ca0a4c147877107a2340c34e8e230cd201c41018da30965313e4b680a10fee173c2e685c90ff6313c00a8013002225144c890df175d313e4c88015002600440118c4f10e22674872d0db18a9313e0388011189d438e22f8864a1c324b4300897c989f2194627845f02fd437e1a88968a1bb0054009801110ca21c44ce8d0321b7005400980110d3a1a4c7164c4f92ba005400980110d3624b430089b5189e191486cc66102253cd621b8f349bdb11346f650d78cce18fa86ac7d70da22142869c45116b1434619d831ca19f102c42250cd8bbe1c92865c25b08c20e72864c23108220dc2863cb77218b2d64861c44f1be2214a85dcf3910a221544ad8953004a213c1838d8d21761c7a860c95b002a004c01280110f96214c4288945089e417c60250bf85761e4a85ec43f070d42ee0d98b78a17307fc25a50b784922632857c02f006642ba85ac5f50a9d42ce117875aa1631bdc05050af868e0a62856c7470e922dc2855c073005e00cc14a829906160d32854c32b04e1429e018802f1ed5428e8518022a14b08bc5db898ca14741744a250a182b205540e282049f9f152c7e7854ea13f1dac0778ef8a13b1eb4011509b8046426682e898ca12f171c34c5095806200bc0f98105029d424e0e68478a1231424322508f83920812846c7b9082e212a657c231195d422e124874d071603dc443508980f201dc3e3508789f213ec5ad508588620fe2841c1750d3142062fa854c899b1334287464d8c9a1b2c6c7507f87fe0b84217507d87f20b841ff507b83861ce283cc2fd042a0a9283bc41903c2123a813c8451086106420b8585204d41d63ad907390760dc2838c1c9040141be23783f6a0db15f426e4edd942a006400b89a8899320fc341868709921dec36d85811db941ae34b869b0352164c03e50698836419e3dc8844a0cb1d241aa883ea0bb1d0c3e8905d0ecd418e48384dca0bf00fc831505d8fa221442da905f007e214c82e81c10e861eb47f0880d114e223c49089130eb216d425d858309fa1b342f0506396ee4152830c65d0c79417e3e887430f5a20342898758a0bb0c0c5ff4c4f989e18f282dc0ed16b941664388be6a0af072c08950558b6a40b60e08b589fcf0e24181838a89db180c27686309ef303541ab837296e7014c2a547118e962dca1eec69d0d821cda02cc3dd0816176c07f80591fce20143884ecd8032006c02140598bb603fc1ec83dd1d9a10a4439840b089210c46788f791e4e01645504f798bb603fc1ec83dd1d9a10a44398cf1081611242188a9900b340b402c8f78a05b0f641ee8ecd0852176c81680fea0a307fc0ac50078db63022766c3dd0816176c40280ff1d9a1c447f3c66b1ef329345228f27877a3c9a388c40b06a61c3c1dd86690cba27847f38eeb06e62c7c4e98a1715b62bb438890071ef1413e30188829d9b0f7420584391d9a40947938ac69d9b0f742058439089210c42ed80ff10e63b34816c87319e2102c1a9870f023a0eec02a904113c23f9c7758b1f13a6285c8168adaa08304744398cf1081617d469288450d3a1e6c39b87411c461b040fe81f710a21f2c419833f068a01f42738e430c3e172c00b80e49d9b3b3479383a1077a12c40ff8a4ca06b196c3288af4a05b196c38888511a4a3de47d890409f531d0c4c643dd8bb6201407f83dd167a3c641de866b1f52293a7b3c0ab014a3d9a7dcc6db10a13ea6638899b1456279c32384390896112422686690cba2b9457b804b1f5213d427888ab011a237c47883311dcd3ea6290851f17da40b202cc1ff079a12d4173842d0352069c3a081590bea01627b1c5f30e813d160ff83cd02b13b365638a99206a2912203c83f0e96)) (q (ReplayFast.packedGroup 6 0x5a44ba83a312b6254c2198403084e191c3368979091607940ef8d5306e63a541c48489016e09a444bcdcf01b622cc45c88a7112e44ee0268f82884f05a4039807107b2109c4ba840312da10cc899897d099225841d18031005e122c0ec911302a144e63f8887ca22305a44ba896d074600540098011091631b42009110a26f01c4018802f0cc244d60a8908f0c7d44ce264896102d225d401a8031002a004c00886610c3e44c6881899ca25f2f84755512d85760ffa895cffb009944a646b8234a24f16d43b3512586221e4a891c8df04a5448615d8798a23f0aec23883fea23b1a7439d511b882a122288cc351074610f407c8388a22f21b443051158dbe13c43164c6d874610cc636511392da18841a8816912ea0e8c00a80130022039c08d81cb07120744219911187f224c285ac035005e1dbc85a510f899225840b48975002a004c008910d8cd6442e4ce8e2322071a7462b44c9802a004c00889a709922614881869d221225f4329896d09922614881869d00220054009816912ea0e8c1a8899d221225f407884151ef20dc46f583891fce0e2c21e820d0d3a44244be895b12a600d401880250c3e19a44c48979046213b4441888716b2227c27890c6a21300d4018865d0c3d441e42a8be10dc5441620a899ca2070054009801102d225d486fcc57133913260088013002a13244ce4f8d8d86387a264c015002600444d3896d02d225d40f3870f06a20e8c4ad895300e601c401284151bd610bc1b88e1b18fa10c4219843b087a24c41fb83f909921aa47168b7702f62d648838e7a8993079c32c895b12a60094676884b0e4a16ac7c644c78d963dc20b4c99912d225b426389a121be0054009801102d224dc2648988a1f3100468650f78fc2229a264c4c921cd4306674898ca13316cc34444c9845e0ea41a883d90902256c012906906ea0dc420e8f2516ee319c44f88ed1186242482384c901aa0594881883921661d743d684bf09ba39dc6e78330a08f11441c481bf10a93c963db8f250a3b162442144c9875208bc1a88371083a0dd41ec88c30a3a1324457c0b902c913261d49069004a0d441b8841d12b6210c3db889f116e005400980110f462544860879b08020dd42408953006a00c4457898501b602f405b84c907123f9c4968431136e1e441fc86470d1e187a457c96112b600d401880150026009400880db0cd602f42649047125914764b083a9045e0d441b8841d08020dd4834848112b6254c018802f002a004c012801121f221048598f250e8a1d243a3858912a22dc45bb80b707123f9c2188f4316b20fdc1fc89850b4a0aec0ff866b0142072c0a8416992da0ea486f83d9098e2684240895b12a600d4018802504ce439c28e869d213225e487b89850d521aac35086550c3e26248348def18ce230c0b488af12c23d0c330844f17f225f2457c95b130a1aac01286a9131241a4034889f18ce2ddc34e80350062187c3508979023a19c43109103115e002400688ac915f0d444ad8953004a22bc05e8887097e131428d851f0baa048488248af90722374350835112b6254c1b988410eb2135c45780e907163f9c0988b5904a61c54604510386a2254c012883f20ca1d1c5b880e901aa032287bc51d098e2684873896d21ee440c4c451078b4a43a2882cfe716b1440e84c897907520d4400a801300221974335897d129603c41c489450e8613d46c8884f0ecd43ce20d900a9fd716147f550e588a203b41c450c789b6161428d5099802a004c00890c72132008a869c3d120a1426684c8988a18f1a741d48351006a00c401780150026004401983470ede42bc14983d1047e252c1c580f1136a197c30f451da1ce437c1ec84c7134225b401780150026004401990d3068e431c4c288730a3a253c3b7829316fe0c6413250c7a1a600540098011218e195432c894f12c21dbc87950c787520d444ad8953004a211c4218df71bde3ce420d89890f6e431a869c0150026004487280228a3b262413383a906a2256c00a8013004a0044423884320d210743cd87b70f46319c44f8b77112a430441985d3128a1d0c41f910306ea08a43ab90d30a36147432d804ca1a7256c4a9802509e613bc5b880c307123f9c86951038e86238c1a88953004a02f41b7875d09ae2dc4880c24d04320e1c17f82a8a1ff04dc28c85e2a1fb1b1c42a86830862056c1fc50fb8842223447c50df802a004c00890df133943ce1e890aea1cf005400980111339437e4b890df12da131c4b4870f1342439c87950f98c8e43de01a803121eb1a7430f50f3881611241ac895b004a21146928f991c1237942c68f68a0a300c40179050a1cf0ea44cc50df898e26844b8896d002a004c008894d002200540098449130a102c1ac895b004a269c4c483a919163f64471837107ca214c6f89042898f131c86f90e708be119c23480a1002639b44c88011002600544ce8971002a004c008894d131243b62058c8aa1cf00440098015133a437c263886310e221bc4c2802321ce19cc38086ff014243b44ad801500260094008894d13121eb468188450d521aac200841b07ee319c14d82bb0856264472987450f0e2e54878c5b321df12f42ae50ed8022004c00a899d12e200540098011129a2624875c40b1b41439e0088013002a439c4ce50e98576028286fc4c721bd125624a873a9eaf) (ReplayFast.packedGroup 6 0x3ba449686970d3a347a852c86510de1dc27d4c013002200544a684271a322624039807112e2267421689e1095a0a044b24ee98c023ea275fc015002600444a68d191312109c0b4895b004a2ff41cc89710862119463889a122b62fe44ce90690816211c75f90ce9b4b05a400883970736118c08a499190c644fc1cb427392f2109c4c48169005e00540098011006609cc4b2829504b642bc11f894500462ffc60087432156268427a8769073226d43e5811101421c0c435427392d2430468c8989084e08bc8528ee9131208bc4bc879b1b4a26444c6898902d209cc11f8397086211944d091698fb6214a6d2c011002a004c4c4897904ce05a44a28da5072e08fc139cc010a2a09ca6d2c16908b21184231846512e2028407f87f310e63692853c661214d42968528988a2cf0c7c41850c1931200540098011004643043d6899ca2cb135c3a3875ca18300540098011131243044a6516382d201cc009809f0b8216f4435879508de0afa8b0c16908da11ac050515f89d630027d4c6d70c5d36962f6882c97db2fb42f24c839122013260cc46f10c5109e0098011002a25344ba8c19084e44c4884442798321c3c00a80110026269c6d2894b131225344ba8d1912b600944be899d082a322c4a88c830862122c0f084271342315c5b0915b20d23afe3db8f68884f26240b4847708ea028421387fb10c22d8c4368994990700540098011131225f44a58169190626841cc83971c8e08fc43587cb1f521da44a24c838e1e004c0088015129a26240b4895b004a315c5b090690d3a1edc711866912f2457c7b48ebf1905457e4ad8953004a18048ad86a7222a11048aec44316f1456e36b8854983300540088013134e36944a5894d12ea26140f3915b133a34640b484151832122a8adc985002a00440098da5129625344ba915b0862267420a8e1aa2b705a40088015002636944c29159136a04444a5899d17a3004c0088015129a25d40398071085e2f447168c5697a310544c28989002a004c0088c8b1c3625445e8893107ee0aec05085710df2436c62b4bd180e200441ec843917ae05fc4d0869d17a145660738013002200544a6807300e2188408a8e4703a2072c869892d133a10bc34b83f90d3a34944b84da59b4a2632869c6010d8618ba6d2c013002200544a68975221626243a18013002200544a689751a32256c4a98031005e0094335866d0cc226144bc897d09ea30043b3823f060a36940a780e709da364431886cf0d9618144558887133a10548664da582d201c40a18205038e0e7268cc015002600444d3894d1a320ee44ba4d19802a004c00889a7074225341df8961077a25944c4802f006625143a18d1922b20a3c11f876b1b4a19b4330897909ea25f26d2c989002a004c00889a7128a0e844a683bd12ca1d0c0178033077e258468c9159051e08fc3b584eb21a626140b48035006205648538e2303b225f434e84f50e4a36944a75159806200bc1a384ab22b2056268cc015002600444d383a1129a0efc4b083bd12ca262401780330e86456c336866122b225e44be834709ea3464147515b8022005400989a7074225341de8965077e2584869898502d200c40178159214e388c0ec897d0d3a1c7c36086cd188626828acc9890e8600bc019866d0cc225e43b8897d09ea346414a50d38cd6434a84ad0951309455e4319155802644fa887c5710fe61e42855c02f00660a5411f898902d200540098011004642ac5ff910ea12b05a484a8071002a004c008843108ca116423089a102fe028442a8bf910a61b1c4da892d17aa26443ed8944a2a704243328640a2a31a4c2e78790a29f06cc0da8854a29b0c341a6514b8fa225128a4c86b103221928a3c3cd228b04245fe5143821219945f451418f362d8289fc31904bd44ee0738bfca267097c1cf511190de4442891c69d1085444e0fb8738a2231194431510f88ca2682882c647002a004c008897d1c5e194c8698960a16f0c0c85b50cd842e08341b850b785ee1222858c58d0e393ba65ce898c92db13d42f144c980e201d435f868d0e021bfc88f80a0890b1a443ca44278dea42c20b4c9690022005400984271262443c264896102d201cc0388031005e12144b684311dd244fc0a84ee982d244cc4be807300e210bc889496d92da443c264896106a205a44ba83a300e200c4017838901ce44440a84d9988223ba244bc41106e2131e1688488890b25b40b48975226625f48878985002a004c00889a70c960e8c88c84c912c20d444ad89530cda25e444b843b216e1214004860501ee0e2c31786310d9613d489188aa890b192c4ad8953090a224c89d8b58890b256c4a988b5090a131c6cc90cc890b079424280db06e5433645a80150026004486680db220a0dca866c06308260dcc2478195219a0cba85bc16904ce0f4c00880150026109c49888970862443c264896100e601c4018802f216e039c0a7913f840a070c21783f8a16f25b40b4897507460d4485b838a912f25b48878985002a004c00889a702d225d41d184c912c20d440388031005e0e24073913d112e099c1e9814f2223076410281c70386444289ec41303ca122a44bc16912ea00540098011220a44cc4be896d06a205a44ba83a3221e2614325838901ee4464264895b12a60dcc44b8488884f25b4899897d221e2614264896106a2)))) (q (q (q (ReplayFast.packedGroup 6 0x4c0088169006631244a683cf129601c44ba899d082a386c218895317a225f48ac80150022004c019816918920f3c4a5807112ea079c4c48743006a00bc1cf823f050630043b484eb0f9615242e987230d821b3443589a097a325d40098011002a25344c2899d082a386c218816917a2197c08886fd0c7d254e03889750026004400a8169006631244a68025130a0f3c4a5899d082a386c218895317a20274088895b8dfa42424a9c97900e225d40098011002a05a40198c49129a00944c283cf129626244ce84151c3610c44be915909ea2fcc600402593120054009801102d200cc624894d079e252c133807112ea1d0c68c837b12b6254c0128fa92212388c4be866912f213d46008767060a267420a8f79219a094446e88e11106180c2768bb318be06fc0464fa9802a004c00891309893004400a80131892261449b807112ea34644c4895b004a26747d4811d129a08bc67484150f6e1ee41bc83711bee40461ab8eb89f530f5c0194c4980e225d40198015002600444a6910d07ad2646193822d04e112166df876681431064039c6a7108d01c64c48743006634640b48071002a004c00883cd079625344a58937216626444da8fa9014224b4039893108b20e540c083f9133a1004423869d221238b21cac1690026026c088913280e7268480380150026004449b894d00b201cc1c9c6dd10a902868738011002a004c4c889b51a3200cc0b4894d079624dc4c4874321663ea44d0879b20ba27843d189951262254422c839501420aec3fa8393090a0ffa050c169002200540098033129a0f2c49b89891a3227844988459132226d412f80a1084f04441cf439382d211641e582bb0fea0cfc18e882f10660e4c6248774814305a40088015002600cc4a683cb126e26243a190b30f4625447d489a120ba26543cd910f01410e560b48011002a004c019894d079624dc4c48d1913c224c422c874321661e8c4a88991136a3ea44d0905d132a0f344a5822f0902109c5db858b10e6127c4c283f707f20aec0bd80a10b4a1be42b8839521b61b4c85d4fa982d211944c48015002600444ce87ad0f4626544a8886f1f431fc44314991931200540098011006605a43a1894d1a320f2c49b90b3045e0f344a58621132226847d48fa112593ea60b484651312005400980111f521c04432899d10de42727d4c16908ca00540098011126e26243a18115073e08fc8aa876904e2218c404886f13293e860b4846513121d0c3009065107e0d5c7d4862f01de3e827d4c16908ca1b04361886510e226127d0c16912b6254c00980250c5e18b40739087073e0bcc12f4991931200540098011006605a44d38481129a0f344a583cb126e08bc3a18d1921663d4c4c88bb70b16256c0128395084e03bc8a78d910c6604c427c84dd01b240424c8c0150026004401981691a320f2c1e6894b09021b7c37083959312005400980110e86253449b90b302d20dec4ad895300e6109c1ca876910a6091c61443958fa20e52213c989002a004c008906913390e564ad89530fce2d6449387db131208bc5db858b004a3c2c3de8203883a03641bc4073909a00540098011134e262449b894d12b6254c012805918e23c6478588528067109c0b4820300662684232839700e60e548ab823f131200d40178015002601d4008886f10e2251412f8c01013e13ac2fd8548872b109c01989a100e60e544378772872b109c0b4803313421194009899100e7262400a80110026109c0b48033134211944a28203072a008c3a18397047e0e6460084eb00e61da21cac76f215d01ce3e5816904b601cc01a802f002a004c03a8011100a1f343e4895110d6074c05091630e06151c3368e46806726248738203084e00540098011072a00cc3b790a29a3f41740114395a1ce262400a80130022426c00a8013002224dc8738203084e120468c898902d220144a28743129a278485989310f3611641cb823f04be0e5418c830b130a21cc2fa883284e709cc12f43959312256c012822f1e4a41a46fb8271114623c419882fb05f2214a019c989005e0054009801100660a54857823f00462ffc4a2427386324492101c273002a004c008842702d201c41ca8d1f0cba2614101843108b2118c232817f1342215436086c7125a257630786968407347c32e80150022004c5a1816900e20e641cb81110c72080c852899d002a004c0088ebf0802211c34e8e2d12ba1a5a75fc4b1095a20ac43a4d1f8026004400a894d02d2388c34e899d1a4a24c422c8bfd072e04440088013002a2674711869d131201c4423884308021e6c3d183f907ee25440c0868d0d1e0c4431e87910b9a02825a1d0a702d10e562138169072a36945a180e7212a0e625a1c427072a0054009801112fa253413989791686347c4d04da58cd6414268fc015002600444d389791a3e1b046c8898c9a3f05a423290a4968713b408e8d191312256c4a98015002600940088ee9125a26748348b431c4619ac4c286cd1bee18bc8078ef3111a20f43028b71117208a47d04b438022004c00a899d13121a743588843130a1edc36690ba92bb2574038807300ea2d0c0088013002a26744c4840107e6322c423884512a21a743cd86930ae2028418c8792872b0054009801112fa09cc21381691296369475f80e7022a391c1ca81cb038a3ea44ce90a51342) (ReplayFast.packedGroup 6 0x3bc370862e9eab16e47aa5199934a028c220844316b142564d280a312b2101421c9094a32f11048cac7e710a5464e3cd8790927301a449c4d598ae635628c8c79b108a28b28c7c4051089463620b8488a31716ac2dc880ca31315cc3494cdf99be28928c3c92b057a46164008792a30728844298d3f086228041fb829b0f061d2c50e5181816602bc39c86e710f628326acc2bd125533261d78cc9078a35628bfc1dd0e3d45f616a8488a2f70e7c141839899fb05f41fe43e187c232e43258cfca2f31e8c3ad517788160dca8bac7b7108545ce3528842a2e32564051889f134a45c412188869c0b10747028378a2e326940518959113e319c44388e306aa45be1548218a047408c2f1516d9246178a8b1c64f18bd3236646851aa2b305f434c5001a0ba287268dc0b301621e6c3d18d1a9e971fc45104dad816202bc6324d4d896a117c2164d0186a20d4c68089fc9a0f0d547a54ccd82b2055c065811a90f728746838a1910f6333434e8a1522b228b2683c64b142a333450c4ce58fce1db4181885290f728646668a150d9a28646668a150c961884049808f0e8602bc05680a30122256480089f110f636b40698e7519ca039c0ab83a1005e45b427c84f509f6341c50484d51a9a1d7411789f5079e44dc5c589fc99cb333450a864b0e8602cc058863310a2341c3e587d109aa33945124dad934a02bc05680a30122023c4ac809302a2187c07384d50c5e39d451687590eba18143018d8d0f721edc1148b6e90f71d0c8b1875d13f2088c50a8743109a188405880ad045208bc4fa916d09ea28246a6876f144a21ec5ff83d11b5945b64d280a312b218b4319876b2036181430183050fca2fe4443916b837a22aa8b1c84d015e02b4051895909aa388c68386330ed6406c07387e510f2055c5c583cd13f933366668cf0a003047450c884d0c4202440478093142a1c2c800916309aa341c31686011f5a1a5c50851638e86269405189590eb21d7416c8a2d194e41746c687b71ea62fe43f3806916ee24945ac81bd229e36448b0c5e30e45400650c8743016602c4048808f0126187c26a8e75145a1d643ae8ca720ba1e6c3d1822f0f9628944198831144227d4724876f2001456636689a5014625646c68843194e3d4c5fc87b90f6e1f9c7ab8b78a2af1d7441d8374999b33344fc51558a9a13342a7513f8a1e13443c84ccda27e18845168a05109a02cc057808f00da01ac049841516c2315c645842f0f361a7451087390d821c3442888550f9633343488790a27f21cc516905d144944de60084f514122ffc3b78a24a26310145465125868e20ba886c79d0f0118a641e8628a0032d54800510b857a1e5a5bec78b05da2df43e2510988e21ff4435503b85f240ea882c843108e1ecc2078c66a13f406c31686330fca20e43018605213d43a63288c5e8c6f1a6434980cd0c6e187a873c5a1035201f2788c6071e213a7e34486810372062c74f50df9192059286dc5f50cd21cda860c7b7193542ee205841b08a623cc63350b59de61c7438f85d5031e2de2857c46910c942ae2338862a14f27f400c8017003626b2852c84721371c54245509790a62f848a782fb16b142564238f99108a0f941f38be1091612242c68b7705ea06bc5ac506b8bea21cc3a05051805a00ac3b0504180d224fc3dd502d8eaa41ca7f4d0970d2d246e2af891b1191252e4f880190036005c4a54fa986a2226a7b5c35107460e1a799c1a701c93b363e68a829d132194723839e9cdf2bbc7d18aaa9cd30ca45bc4e2389763fa2008c01120d5381e0088ecc9ba700447994da580223a2204bc011012d34660088e6e93bb00444ee409580220252021c011008502660088098808b00440224b43802239a2023c011008d1f1600887c493430044703407d802201f24ccc83f108637dc6e9459f8b3e13a24cac5950aed26363368150931302dc5b849858b2215d24bec19d02fd25e616282f092eb0b7c15f49718dae21424b4c3a919f125962d5902c92c31b842218856872b105442540758e8601d401a822d0729132631885b50c5d00d65ce89bd00690e5677c8b5904e20b545bb422d848e3d043b4416981de18bc0da813080eb08b401ac22716dd00c6008804500860d441a989ad1a5624c2017c22906aa0dd2012c465002b0f2c1ce401381e204c2008c969004a00d44cc83a10c8e05a4018802f002a004c00883b9077a0efc4d8896512c23dac88240358022004c00a8025133a191c711869d108600940088015002625c44ce8647131205a43d68995006a08bc4b290b512f2269c327865b136a25841e78b42806b009401a897d00ea26144ba407592e205a400a80130022269c3298961079a369201ac011002a004c01286471c4626344a8899d099226844c487ad132a1e6c4b886b102d200d40178075134e26144d890371296196c4a790b50bea151c8208505126245842ba839521d21e5a4c2c011002a004c0128647221525c60b48015002600444c289a71c5e19644b08b4302120f3489b44c993121eb44ca84c9174625c2264c7f102d211bc431886b10da13224c6c989002a004c00887a313390096012898c9893072c08a4bd1902e1cf24a9c41104620de2038c4f500671804361862c804b004400a8013006624b40388975004a26144a690df002a004c00886a1133900ce0128985002a)) (q (ReplayFast.packedGroup 6 0x2644391896d023a19c428885e312423324453496d80de28541378a0d0d9a28a450e896106f624ac3f287e70fa2289442684810f96323443d8b6b13221c8c4b68cc988862fe24b6c9a5014622ac44788bf124a25b47bd499180de28544d280a312b207940f381df1156229c45f8c671ef61d9427a8a090ede27d41e1899096d701bc50a89a501463ecc0f381df13e222ac45f8f7b09ea19b4504426f80de285450e8743199227c40f391810eb209bc2c48f1a84df01bc50a8a29143a33244f883c503ce46045ce8c7d12561f9c3f287d1134a028c4ac8b6b0da6213c04688a7091a122c4788c67065e064c1374b6b80de28545148a1d199227c41e281e723022e7463e892b0fce1f944d280a312b22dac8638c6696d728743a1806f142a28a48c08759199227c41e2892b0fce1f943e889a50146356c5b581e70e463fc487f518180de287449587d1144a1f2c240884d016602c43cd8cd2a18f356c453509585aa0b6c24750018b1a161c3924cc9925628743ed87d114522584084866119923dc63a180af015a028c048808f12b2024c0a8815701a60f3c73a895313ea08bc8598bb706f2162c20984151e113b66169832e9c631b447b84d5b80de28546acc6d31a97110c42a492b80de2854653885100de28544298439140210c465c84810122023c04986c10d8e284434b86930aa2352c1fb829b171a28842b9892a9a9701b4035842e9a931d0c3b44d158d423172670c7b118cd32ce3a18cda92c327f421f806f0902213405980b1145a258465987ad144a352c669c879106532ce8c28a2c92c328b44fe896113ea0eac21f806f142a269405189590f36210c4228def18562f840cb86a90e2a105c76c848c92c325845144c3185320a5c10d823a92c301bc50a89fd186228944b087cb075e10fc240884d134a028c4ac8a1d0e861f943f38c8d0ede282451690c11bde30ac45390a5082e1064633492b811e01ac495801d057a05fa495c09100da24ac0be82be991b01bc05980b110f220d2618cd4913f9258661889fc8c77198431f406f9452258450486691ab602bc05987391966024c0478a3123021c3450c86c1191a334c5128873140a01bc275863b143a300411f8c2b10aa27f466ac431073d01be6468cd3144a258450486691ab602cc65980931462460450c8a2d015a01bc2a38e310a9a13542ba8d15104220643ac87a319a9334e6598a31143240045164cb3945a3234048808f012621b44388a2519c228124b0c961140232cc1a989f8996728b45148cd319662584500840517ae35645188439212a41de0c8848a9f3f034c1b989f892c325845188d59991a21b47cf4cb3877227e24b0ca291966356c05980af12c2283432e8beb0e71336620a835106e52586646884d19a6120443b8805145a32cc6ad870f134a028c048808f012621ec327866b0e5627c41e2885110a6258436f86d7086211048cc88a71422245c4758693170e33646ac88470b1a1ab40319077032a0644625832e9ab3028c4ac84010832105c1fb8b770f5235645104cd99ab632343958b870d2628b44298431108a10048c18d5907ed32ce8638a21191a3364518886d1966289266cccd9218f28b466990c70f3646165b089f8a18f32347cf8a290f9621b45188cd309021e448c2865d218e28328c2cd5b016602bc047806d00d6024c037873923021b042ba8855003e10bc218818107f1431e7cf87cb143a3234514864f10da28c443d872b1ab602440478093220a28443498b870ae6431c49551058c021b5c62f50c789ea28a4516864f19a61c3c0518959012601bc15e8b970f2615d43cd91910ce6210c20c84171432431c7b44f9f944a28b46698091011e024c670ce7516c6286266fc1951ed1334e6468d5b145a269405980af015a028c048808f12b2024c502887110e628c45148a2519a6191c32d864f0e7246044f88a0d0d82284481b89fd10a221548ce87d708a22d6473a8a1921e6340c35386a516ed334e6468a0510e228c44398a25015e356c0598cd3141a1974670873899a732345028873144a21c45188cd3011e02440498c8d140a21c45188cdf0dae284437086df145221ec33589f10e5621cc5128a2d1ab61c3c4d280a30862213c7cf8a010d261a5c0be910501e20ecc8ce84ed16b2245c8c28a2118aa1e7c3d08845032e1ab28c2c17d134a02440478959012615cc495820b057a220c1fb84011ef239d2882ca01191a28144388a31145a21cc51280910126441481d880f0f361e7c5108573230d44164d280a318513e7e5168a31144a356c4d280a30122023c036806b12b2024c1ec844b201a229c8828f9f032e21143cd879f14421a5c0bf801d057e461266fca05191a21c4518887319bd32366ad8a2d016602c4057873d0d8246ac3758a31235a28946468a0510a221543e58431106612cc678c79b1b4532368d68a25145a02cc0578d5b0e7a46ac3758a310ce633c432e8a0d0cd2282436086470e1e02c4051895910a21f2c419879b1086211420c84171ed216142c48c8ca35b02cc0578d5b0e7a46ac3758ce1146146ae678865d141a023c04880931422180405980af1ab61cf43348a090d82191c63051a990aa469e0de862ea34b0ebc1c64e69864a39a28d1c7b50652203a8c9c681108615448c951a18862352a8cfc21f07fd46763ec844f10a5402e20b900aa337) (ReplayFast.packedGroup 6 0x21bc5028a29077210543d1896d141a08bc4fa876f14121d5c3db87b904de01bc50a80a312b2211c6fb88a316ee23c44498d0b009a3052506c7b70f7209bc05189591c0a0dc4808837893fb22e406d496d815a28c40358a2510de281451483b904de27c40378a150c8e192c32a8a0d14121dbc4fa8a1d045e25a44b689fc94430af43c940b3816601b24fccb611ce902ce0568a31016602c43cd87a31e9620c2036c845015a28c4035886f140a10544fc406b945228b45108091011e024c73a806b16c22812035c0ad1462024c048808f1cea316c516826f13e201ac1e88d0113e901ae05880af00da01ac6a684b69a0328840568a3113c234044224cc984b20e5a510c0ad14621eb468d8a24934b1eb4674426f943a1d0c0568a31134a28945168cc91ab621bc514875b0f361e8c51087f10f2227e450283c500de28545168091011e01b40358093085e10544b489fd18ae2e8c13786a1140221ac5088d9b8d220fe26adca2d015a28c468d875a9a4f229c326c4fb0c99332651689a5144a02b4518806f142a028c048808f12b2024c5148e75077e08bc1188df719921edc68d8b7710de23b450281e7082a342e245848f05f20cba664ccc914493426245848f16ee0be4476832e99e71fc44378cd188be218a664d0cf108a2d845008401140a21bc6d649a5943a1d0c51687ad0eb22f7c0378a15100a26940518091011e024c5148e750cb23324674823110fa12046fb8cd119e63fd42ee85890faa1f4c392881303ba366a664ca1d00de285451687430f5a1d645ef8091011e024c73a9069045234241ca86a919e6135c6644d0980de28540498091011e39d45168a1d1bee1eb467490690e861d640568a31140a334467985891c52212c680ca01080236b2679c06f142a28b450e8df720d21d0c3d6875901462564034890b19e61d9c25d84dc99e728b43d68a1d19d201bc50a8659077e37dc4ac80a320d22ddc449805100d2242c63388db17be08a43a18759134a1f543e988a703ba137409a84bb01da09443b54cd18f5a01bc50a87430146256486085df194a2ddc40688ed0faa0cb2664c06f142a26940518959076e10547bc8df716dd31861a8838a936f105c422487b8e9208343ad43e188ca3142137c06f142a10c42378fc1140102b650e8a2d07c2024c048808f1cea09bc4fa8ce9045e28a45db858b0e8602b44f8806f142a19644d280a312b237dc834905d20ca20fc633806906ae2dc449284bb22ca1d9c3f28f0b0bc60774369872287c3024c048808f1cea09bc4fa8ce9045e28a45db858b015a27c41df8743045a01bc42680ff107a12fc1b8837505b6036406a91710f4628b2137c0930122023c73a806f142a2694051895904de37b41f08a1d145a3f6464688a687c301bc1f08a1484df01bc50a8a0104de0f863688c09143909be51480930122023c73a806f142a02b44f88659077e28b48348df704ce09bc50289a50146256443d8c610f6e01a44518b77124a23844db89fd07c2100450e902d191a2d640ee86d30e4621542f18cb99f02146428b875d0ed608a41284c8d8fce214c1818d48936f0efc4d280a3136d31860378a151bee0efc4d280a312b2211442184010d520f845bb89fd136f0d4487290c490f728a40498091011e39d40378a15077e28b48348df704de281442689a5016202bc0518959100a1eb46818875108a1aa42008b7707c212cc4fe8d0121ca46745ac43e1816202bc1e58459095902b61f080930122023c73a8a2900de285405880ad00da21ec330866d141a282436689b707420ef44fa8c61191a082c3a4823b051e287411f8ca298c318146304c8d80de285443d8661141a1b341f0866d14123fcc4d2895916e228b40498091011e39d40378a1501462564834900e936f01bc50a80930122023c73a83e110f6198450686cd0cda28247f98cc9023a26dc6468cb913f933260378a150d9a26940518959107a0d5c1aa8bf910a22f743178887060e45aa65cc06f142a1b340498091011e39d41378a05109a02c40578cc9197227d407f822f14020dc422c8d089993024c048808f1cea26940368959044608ec1b883750416064c7f74cb9816202b414c828f143a08fc89b4c8d936e024c048808f1cea28a41378a05016202bc0568351191a088c11789f5051e08fc1c3838b0862039c256814f08023e7a646c351016202bc056896906ea100406984ad1a4e053a4dbc06f142a21ec3308a0d0d9a28a41f0866d14123fcc08e80930122023c73a826f140a2694051895907a20f344fa89fd045e0d444b4837503263db406d88b3116a2dc41208387089e11447b9487b87c204740498091011e39d4514806f142a09bc50289a5015e02b4051895910f6283465c8cd719a227f41a88c8d07a227d4117896906ea034c0c9861f02a213540738a2d0ec23f9c1c49069108211444db43e1812602440478e75145209bc502806f142a02bc05686470c960f845068cd719a227f41a88c8d07a227d4117837501a6187c26a8bb71439323605880af015a055c0ac80e71f3e342c1c44b6b881a419a4c8c7430eb125861a88df29257007c072426f925625840378a15145228743e887db04de191c3258659141a27c4679896d82123dc2137c06f142a28a450e884d090224ac3e587d1144a32343f387e512c20dec4d280a304de2834366887b16d6))) (q (q (ReplayFast.packedGroup 6 0x30864dc8c21151546d615a8792a18b197c8da8e7503aa43128dac9b9151610c44fb896713660bcc18d8313150245a48da8a8314fa1e4c3cd8a7f173a2a24422884317c221540cb82d70d521b4c5bc51b586260c6c4dc8a8b086245a4541879300d61e6c4dc8a8b086245a45418a7f15121d0c3ac905d1086135442a8a850d3a187c36085f51342068439c50c583a218fa61dc109187539b63b78e6c9d4b0ecc5384e27839a1a5a4dcca7f065226e437f8a7b0dea29f47528a831c4e1e8c5444d239a460e6a752c3291372171c42f87910dfe29ec37a8a7d0f36389e6e08a8893730ca442f81d5238e39d453a831308e229cc4dc8a830f261e6c8c78a8893732a2419481d51cea11c453991c714ea10146458a7e8af70a8c75243298652119453a846f14e626e45448a851c4e463a194c9b9150a2a2421889f712ce26cc5388a8123a215ec539845f14ea0ca453f87430f5a2f7c3ac91b5218a162444f88d723860e1c3b5835b06ba12ec44351c384920934119457ba3a229c42bd886113722a14544843113ee259c7e38a7510e211a42338a7d238639d28e8ca710af6218454389b915122d1c438846908be119c53e8e7514e6470e4b389f7150a406421585a5150229fc71487430f5a1aa435091d10eb243bc5418ecd19010ca620b8329091146d620c9077109515ee4dc8a8515121f2c18d857b08d2117c73a8a730ff617241ac8a8315021d2c3cf8baf18aa1e0433d869d236940fe0ff873e8af72a1c4dc8a89168e29d418d87cb150a10c44fb89671f8e29cc2398e750ff62a0c540879f18aa1d2c3b491a3108a20343c18781032e15ec83c88e318cd3f1e202835917ae463c8068e9507ce0f942c6818b0f3e319c85b82151f8d26e65448431150e27dc4b389b906361fc43fb8a83150239d4234847308ee29d45398a71080a0d645a38baf17ae463c7cc83e7071216340c58c670cfa40fa4dcca8908622184436886f14fa29d44dc847308ee470a4dcca8910c221b443791d3137239d28e9ca7514fa10c423a8471238729c45398359080a2f5c1f3869d0d42056c8e149b9937229fa457c6870d0206ec45749b990c221bc53a886d14fa2a244dc8a7108de29cc2028bd719162a0c8e8c69d0d422da453d49b9813e2184437837b08f22a1c430886f168e29d44368a7d086227dc4b389b3150226e441e83870712093407380c323a22a0c72c8c5d1916162425f86ab082e2dba8e8c06b1bae1e6c3c9879107ea0ad415e85650ade01f44a690df81c203424dcca810e8621844378a7510da29f44fb8967136626e4541883f00d60f644fb896706ba375c3cd87b70f721e4c3c882b50aa215c42b2807d14f6060c3508687111a1a040dd90de9baf37044218dd714f526e63a187a31cb22ebc62e8c8b0b120d6c1ae86ab082e228c63388d916e226e425d8c8ea39f1fdc43051cd8ede20da8e5c29b05e1472611f8d48a38f11a42338e74a38b0744068428b80d60a2c02a51c38d2e29ea8e0d05d150946fe0e981d5073146f6035872d03fa268441951bb84b63142062c0c502c946e6086817901a146de2e58a04a36b1a4c53d50d18436434411e51b380d605f40ba817b0ae215ac2b98e7500fa253415c8b7d0f260c6c73882eb07ed46c663388e3054946be75e8a8a8c6b1b8442a81bd0c6946b627a87db18092df603585730ad605d40be807d16fa025a75ecebd150546ae42a88510d020c1c2d98c52a33329cc1ac8a70a323164c2bb5187874632428c2cab71562295c4d28ab2a3072ac41178a569c6f38dc52a518183a211e28b8c69b0d26067c0bf516b8a8a134428751379c4e2a12886cab70f5a2ac287fc0cf02fd3be603588651df2218277dca7514e228d453983ad08663bea862c843218a432e3d690c794fe315c56350c5950a315c56650bb80d6005c7034ecd950a3b3454050878a5214bc2d1506d856e0fda833c5bd0b1e17ea82bc25b072d415610282070342014c0aa501180d60aec3e24fef856a3f660d3842e9f6b11d47b94f9f8e063e0e3fd88609ee71ff44314f7186361ffa7a8c7031e97141431e4f4780d6006400d801713393c6e18682969df307445c74ea780a60a62736c053052d37ce18c8a009ba7044431f4a0180d628026adc4151ab535361338d4c8bb721342ed4caf8f4e32ba6d6c06b033601f26ccceb71d4d356e20e90ba80b3099c02c4d4d909a3d4268dc03f210d340642680fe99f300f477c4ca9814e3ed2640c7452219316e1da8d98989319247c14c158b9e39b25f8c74b195128c601f9054945b0f2c8654a29897a41b24bac3111e8d087610e8974944b033c82b4a1d8a9616fc2a74a1980d6006400b801b128928560358019002e006c4d84a0d819e3122504c0df01a128160358bf0940300646e9406b80d628624fac4491d2927c620a896d874633e24b2c1df1901256680a8eca84df453c85a40b18d8e1a8438e40af86ae036a056c0d506e9028e237839681271f34406409196ee2592047c6d1181101be073806d8c96434a035c06b04de27c40378091011e024c516806d100a1eb443e8e7501460f444fa8ce91439028e035806f00da201443e8a2d0f5a02b451880b1015e028c22f8da3095902ce1d4838b06e602dc06d40a3812602440478e7500da28b43d690cf140101b65168091011e024c73a8a25016601b40568a3100d6) (ReplayFast.packedGroup 6 0x2ccc6428b209ad335a476852b595ea1b3458952b38e8a42ca958cfe907e205d41fa877109ce01f43b9823705e20a041104b45968a2c7a4e5cb1713962cfa957c6cd16154ab63a2875ca5572bb45798c8715e14aa65408a79150a2a0c6e38a76a54f0ee4952c35117014a8e59c8b33190e2c82950ca85253f2a0c6438a7ea53b0e841d4839b214d4a6e2c28f68a5332d741c34d1f9a3e24ea94bc07d0ad6346294ac1d103960ffa949c1cb019e046a948c07900f610b2947c873207d4a36222844716b14a2e12392898fbe1da2924c01924913d8e4398f62a50f1eb43ad528586764a0e23084b4a5033fa46b38698a4ff1fcc3fa90baa4fb026c04e87fe987f17d461f527b8c021b0c325862ca25707940f3912aa4f307048c5808d1202115a75dc15f1d7549de3828703140149d64378862a4e704041eb5271839e0ffc70582e1058149be08486650c862f9c4308477171d49b64618164a4d704241e6839ca4d3102c6ef52678cbe3d2a932c8f11a15498e0f3841516c6342a930c25b073d497e1148b70a4bb096c1ce5259879e4962747c01b0a0e3a3a92dc47702160e7a92cc47724af04141ce52558ae61e42213c477084d494e20a848aa4a30f3c71f8150a49f0444231839ea49b11641fc524b861a20ca924c01700362602923c5cf03aa0c6c00c524591ae227a921c57323ad490600d8017003226d291fc6a119d948f63fb8df29c0f1fe43fb8e06869b0a5c14a82e5069948ee3fd886aa4732b6c5728c8b15bd48de23a8396a46b21f443052339c7e055a747ce8f0c891cd60aa814f0332081439a8860a46311bc43550c58dda4312917c7f5067a20c2916c3d103fe054a1a5c30b069543de3f190f6a4570f345fe52299aee218c3fb90baa23720ac41082f0a12f1a5c34981750ad601f27cec4152236122c5b08c5705aa425c0c88f9ca23b10542458c5703b24472913d22714760ebc51b5227878a0ecc547522594920f1456550718e8241c439b52238d7a2682737ca931cde2972910c40508722f5c8c7848b09121a94353917d16ee425a90fcaf910a62d942188a9318a2297402c8a78a43b1f5c7dc521b8d4e2de2744ce89072d3f1e2198fc685730ae400c521990521cea90bc7ff10d54856212842300f9484e23780a310d60e7c1e78e469d130f3471288711d11484622c839698a7214c5f08c52a2fb0b6c8be44c785ae131a907c3ab06b6090485e520d85620fda905c86310ca0c542e78016a1cf1fcc3fa801680d701ac873401180d60042703c06b1c0d36960358da49a3301ac68c401980d6006200bc06b002d006e035801a9d1f01ac74747c580d61f124d0c06b13410156035805480af01ac02b4b8f80d62e3a03ec06b00f9482616d8c4ea40f01ac1fb83f9056a05d403e520586e20dd43ae81930b16227a901c231173a0b6c1b84ccf879e333a900c06b0d721adc03e4d338c9e34ca8ffc39702820e7a8bcc74522f147f6175823aa3f72f34378865d021e0444435863d0b9a42ec8f2831507fe06740c051f9879e3bb28fbc3b71ef147d64368be69edf01ac00d8f6e9ad701ac37f87011ad547ce4318df3073d47c6647883b07153ef67de8a969f8f0ebc7e351ef8e761cfc2cc85f8a3db01ac3788be710c211cc5c7863ca3d722d44664bd1902a2f427bbc06b00363dda8f4c69b177a1a4c8f3c19f1bad479623883f7062a21aa705c1d51c15478e27985d50a4147863a18ce6a3bf01ac35d86bd00f947763248c5ea3b71adc34c51d78f2e1e4418a82bea3ab01ac00c8017003624c28e9c43323a30ebc69a51b38b8a13442ba50ff804215bc16050c580d615ac03e86b502de1a5a6ebc1cb21fd167e39d88250e7104e64dc8a8b0862474c54489b9151643143cd88430d3a10c442a86c10ebe375c53e81391c2a29ea09cca8913722a2c862879b10861a7421888550d821d7c04e915b14f2197431f863d1e96141c2df859f0e6e1ce430f849d0272068410050c593722a2c21888550d82214c3e5875f218a2a0c3c885710b8a29ec8ad86c714f2418453e50c593722a2c21891d097971e7c5414b7d83aa389a3afc75f14ee26e4545843113ee259c4d98a7f1512214c5f088550f961b046108a83179639d418987930f321e6c2ca88451086431453e8b7d0ce6456c2ba8a7909a241825bec9b9151610c45f088551366259c4fb885318422a0c18987cb0f261e643cd88451086431434e81970d8229ec34b8b7d14e610347b48eb32181431634e819705e61b044fb896713661b1c36986a914f62d6434b8b7d16ee10345394bcb93722a2c21888550d8207440e68bcb14fa1b343638a7914f6257431f4bcb839a07444dc8a8b086221543608bc714f6456c5e58a7898431d1464587a318ba1f8c3ad90c1032e0b5c4468b7712662d6436986dd0d591d7e4dc8a8b0862431453c915b14f6308453e91d50d62476c0e68e75062647744dc8a8b0862431453c915b14f6308453e86b123b6073473a82f315122f844d989f710aa1b845ac891711ca1b04349815b14fe475c3cd88451086065c35680670b12477c3bb91b314e6101453a846114e20d641f682a720861d243af51df8b2a1f0c6b385770bea436c26888210a8947763c991d2a3b71a5c4dc8a8b23b310c45f251d7a18a29e4610866914f947564dc91a11515474e54191d1a2d22a028e1c17507f9)) (q (ReplayFast.packedGroup 6 0x400c34c83f50f2d3cf65be847b182a4d0499c873504c6135442f86ff16aa1e448018a1912761d0c7a393431275305623d873504c646245c3909712760ad460a87932342260260ac2630e6a11ec5c39189012e02645be8f47212e0ad48c4809716fa026450c874309aa1e4c3f88d210045125670a801688f74d04131873516fa3cf4309847b268e305400b447b88fe11ec3498571140a475485d924907360f2c24a8d00a68f1b04131873516fa3cf4218934509c621544c05345a0061a640bf807723ad3cf69a082630e6a2df42188b6923aa006c00b8f47027200c42058f3d10be1e4c14d83e49e7b3cf434b53438036005c3ae87590f5a008c3b78937045e39d29a0d2470e694cfe1a98372a61f2c7c59f8b3d261e2ca299dcbe513014b765c392dd0d254ce600b85c722b149a655c8b3124d22cf224ac497092949a659b9269150d4cde5888b0d161e2a5c9728a60a6572ae4543835307cd4ca655a879f156d4c8e5608abf1592371c5664ccb86a6332a1c8c15107220562983c0ff15794ba6565916915914b2604f84788e6b098c2188735250205f496e86932592117c98b52c98e6a098c940817d25ba1a4c1f8817507ea2df421884d525d24c1c23e830d012e139403e82f104464b2298cc87910661dc2983c47116ce006c99152e988de4c1a96ecd67099e026239acb7d04c61cd499592dd26522df426a846125d24cdc3749318a66f4ba45be93370862135499d5327a30629ca974d339264e1a4c6b385bd25d14cf632e932ca67311845be843109aa4ce499dd2f9259d4ce6993932ca5bb2df439a92dd265146b658f8b3115c62bd48d68b28a6632a941d48a8aa5bb4b74995873516fa10c423093310d821ba442a9248a6634cac96e887321b6400c3495329a65211fa876d0ed15454b7639a843109aa4b74998533788c21be400d801723aa3d1c73a893b21da254299ac6f92667006c00b8b42a66313549678d6902721a4c97b876f20054cbe5588a7323064ab2996c63f0c7a42ec0878507008d4cae5be873508f64ca699493078d824c1a394c7290e5620ca994c09f1ace1a4a993c53b0ee14c960678114a6273cac599473584c6135494081cd0e6a1bfc42f885d0dd64c04989801b002e4c8e7a3932192a2396449d5313861a20cc950c4d525424c4c9518e3d219d4c4e55a8ab1190e2ada980c5370b2e17da39ad281039a098c26a86931ace16442e484cf0b7a027c2748099058a14ec29e80cf02e601f4430931f0e6a11e424d849305e2088c6b4930119091cd60e692f508ca4b8439c820126261cd298fc82b0ede21bc11c842905e14c7611c82f0a637005c01150a3933a2604851893aa633006c00b89511276321c0114b4f969e2a841d18ace969f2d1c5a7531789aa4b7298ac223051d4bd606692f4a6270f3c3b953119c7a2112987d05d166d4c3655d8a8915a2276453643298b2e20ca131c26316fa00649238328a6172114984cac7082a29fa194c32904c6359c34986c116fa006423893078862135496d432984c62df400c924706514c161958ac68653026c18b83130442088c00e82631ace45c4194843109aa4b2636092c8a60707f403e52c99ad24b2297dce3d25f62c82980ce3d0ec2307e4228ab1081629fa194d24704c60ca41868313062e0c6c04d8021003a10c426a8d6725021a4c0ad817f10ba01e4274853710661d7c6b482211ae2088c3ae8c1f16414bfe15b8220a5fb11c42398018a5f72ccc3ce8b38a5f3215442992bb0fa24af2923c31b06261e4a673c87310650ca623b84750031098e26a82630652339c29d85270a6e4be42b88791248e1a4a97cc09d013e11fc23d801d1fd205fc97a8199027235a497d86f90dd24be297dcd69003a18f439c92f9a59e4bdc12c83cb115204541cd52f79a022aec52b8ab125a62ad297ac19b02fd4bce5548aab15662ad46e38ab6a5e303fc55d52eb969a2b8c57a86491625339e04e826300420074274807902fe3fa2651caf9165a328c573432984c6027400e843109aa1bfc5b486931fd2158c2e485bd02b605fc0cc92eb0a761ce41948d6919ce4b846b892a3183f38f460f87591561339e6b484310ede4bbc5908ce714d94bbe96c8ab125db0d4c60f52eb804213a2974c737093a1ce2973c74b0ed14b963e692e38e96336a7decfbd14c14b862329234a5bf14ec293863ca5bb1b0496dc855259d4b666b492b0a5af2c6c5768b1915b64b2e27a8bf0a5631d7472c8a83045e299a131d2cb0b8e442c26a92b104c6476496752d588622152965d2b11fd20fc4131817507ea008434985630ae213a43b792caa5a71e8c85952cb80fa10c426a92cf25a60d14178822325954b4e967843125a34b4474d92d3166645a459552d390a64b2c767802b1cb2287c4ed8acb1f3a2a0a968cb3122d22ca2967ce5b16814b2e6b488530eba3b3a131cfe9013e008423786ff16ce2da42b184e90ede35a413192caa59b21b439b52cb88de0fd421884d50652088411192c70eba2c7c5318a991d324a92962d2c516814b2642a875d16454b1e5328ce71631334e1a48cd2a58b29bc5918e6121662a2a95bcae5256e2ce2961cb2116564b0653691e115114afe5a08af70d9a2c52957d2af15d94af658686cd15dd4aee59d8af30d9a2c4295ccadf09ea2bc295bcaf71666371c5954ed1964e13d45704c859672) (ReplayFast.packedGroup 6 0x4f664358e570d254f5e373863ca7ab2a6482e8a9ea7a72b249d18ad127a3417456653cf867612ba981d0cf14f9395e2e48d6699671dcc636c617196631b472b84d526063edc2b5900326e614ec99d934583ee41aa99dc0ff278d4c0e6368e5704c64c0c3fa881921ce1fcc6f9927f003249248ea839f268a26b43b780ff08924cec9d55303996631b472b84d50f2215ac80193730c2614dc9e3930301fd4f2e20583eaa60721cc8358f1326054f262248b80a4e70ae43c94cb38c2e32ca8ebc2b30f2d32ce72b8cb326e61dbc03c807b0b22167434c8e5d003a475a659cc6d1cae098c3ba8537196618748ff87cb103249cc36086ed279549ce293853b0c7a4eac9e451ff9f6e15ac04d8e490d2e074c37680d123fe334a724c16f02f247fc03e4cb39c921f2c3fa90e70fe637cc93f80191eee286449d839f1966429a724c7910f2615c42b582b90c3a09cc21492731f46392404b8309055e20cc03e887902e61a5c39781aaa4e70e7c1cb927300854f3619c831ca79703fc4288abca79303fc5558aaf194e2af29e2cad31582329c56253c39c923d1a9e0c07d057e038404b53478d264d1c34c4c6d8c2e31b2724c0171eee47547b78e7512764d2c7934c6d9cae1fc413192751c92098c72b93c10a76149c9b38537265e1dbc29e87f109aa3e8c3c891490e021a4430e842907a631b466681ab1cce4a5c0688f37129a4f0c4d84c6d87a60764103815501ce4f1455c8aa1159e31b454353c59ae23a649e293c795624c9c5db8ab2a78b38dc1c48433158e29644f08a74a3ff3cdc04a4e4984c6395c9e0853b0a6e4cbc3b78b690fe244448a488630e0239243c986910c3a10a48ff92971e6e0abc1399392a3ff01dc0d5897523fe081a9e1c937127624c42028f27134d4f0672b87f1277f400c3c853b995ee2cac62f8ae4a74f10cc551539f849a46665b8900e9ae335c48cc5347839e4bd272bce57273e4d1c9d3853b0a6e4ee29dec6290ed54eee58f8b311cb22cf29dcc4d50d624b3c36084e7277221cc83581fd00fa338c78953b989aa4ed29dbcce310654ed696d938f27463964795cf2b10a14e9e72b939f268e1ac4360826309aa13a403c93a727514ece51f864f14794ec619f8ce6a74f1ba46b386ed0eea1a646eb9261272d4d1e9cf8e5704c64e9c3b79346a74f1b0426a900309d24b3c03c857923b6375c0e7877527621be49cb9261274d4ea696793a7a7524e9c42a53b1a5d635a47b3885510a23b3c3ae875900560b649898e5913b62ad45788b25161e3d4c6c68ecaa75f2aa432a8aaea75b2aec2248aa2a74f4e9422493a6a73f395c9cf859d0ede4d1c43986b1275714ec29b8736a7532aec5958b3315461f6c5b253a7a74e2ac29d2d3a515314e9e72c8ab4a74b2a7473c8e50a73f4e7c35886930d2e16746b385910b7a14ec3b7809d013e436c39c8199085201f40bf801d04720b1488d4be98cba2fa29d1cab108722b1a9d0c179002d4e7e2ce876f1cae4d1a2ced00309d21674349539d957610e4568538f956a10e4565531f845e2a2272bd38f0a7614dc997931f0a4e4d9c3b7853d04c6135472b886f22924e643fc939b867e20ca9ccc6ff0e024d0a9cbc01702fd4cbe375886d0d621cda72bd1490e023e8c6b4861709aa4a040ad92f525260f4c0aa932f1cad3e8e55d8b3d14da2a8c56883b108663e8a98fc26322921c0437f931f22221fe46f99392a72b28049c9d0bb073d4c7e9c7876f1ad2135498f8b21268329b4544822f20994c7e13191490dfe1c0426a934104c64e3c3b784d50c2e4a040ad84e70ff2218c4159393012e033c0b9839f00fa0c4498f539384ba0c7414d92d9156229fc1a9934b07d54e465588ac7199629fa9c7c2631ad2135480184e90eea01e403d85970b3a476c5b390dd0d26056c97a817f1bae1bac37d801d002e0b0c3fc833d063a20cc11f8283050a096c437908f270f053c9c68e571df635c49c7934b270e3a0454e538f95622aa45558c0315654e365908ae51656300c57b4e579df64bb45588e5715694e2e11792aca65f3bec6b8932f27132a746bd8e80a65f4cbc9c3d34b219e322c73c8433158d4e169a4884718ba35ea9c1cabb162a2b445448fc1149d3bee77d8a7ca7034e043e887cf16494e0659387db165d098e30b8262a6ff0c4c18682f0a6fb11c437f801aa6f72a641d48a7ea6f30ad43cb5377941201029bacb23167634845a053738ede13a279ec1d51e794dc65928a67254a2a729b7c7970f2615c43e5885324914cd600c9334a6db1bec9b38b8f10c14dae57b8a891546258452753698dfe1fec2e853678df618f29b2c3f50d354d8e0e890baa6c31f3465d535f994e2aaa9aecab91a4a2a1a9adc3b1170111ee00f857308f54d6635a807ca6af4adc994d3572652210a9abcd25150a31545415355955603c451c5353863621829a8cad91ffa2c329a7c221012d40fe438903e990b2c7c594874319094d366818022a697102c2028a7487833a6c1e08ace9f472aec5518b2b1f4629b29a4cab117ae2b1a925c31b24954d1e07f8ab515622aec9939178a6873d1c9a0c01b0032005c99051a1962a192c57b4f3d813a07346b3869a990b2c7c59e8d21166d11ee23d869a982b4bec4214735a5f6210c642447b833e07340bf42639e7a2df423d8c1526824ce439a826308624684271933aa343))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5d4273807d046e51ba96ec2e125ba1b047909159128a2544a3b82e125ba3c848ac809709aa4e62a3ec6930d2e1644a3dc17500f951a65a494692702214ca3392e728f32a7421f8acaa8d328bc4cf89eb165a2a2c59a8b4128d24b9aa3bcd31130151d6021804507420ea41ce89aca297452c428547396b2413e302904ea55b4ab472887a3263d51c65988b1b1506299c54e822f12d151be1588220a717253449d893727162542a36c27b063951ae3ae896915314c7e98f8a6ca8d351a459d946515a551a63e7884f1f3a2b32a33cac9087e2a6aa32c4151bbd5176a2e8022a41b01f4211920ca8c70af41ff546190a22602a2fcac70f462b2a965cb4116562bdc59992cb15c951766e38950a5ff095c97f545b9d9e2142a2cc01904ba4bfaa2bc097013202549f65455991a2de297fd2ff0031514e56e864f15dd4b3637592cca8a31fc494b53c5a78a0452725c09f1c95513e82e8ab0a89b294c66d8a70a8974d1c9408d67013a4bd28c2d18514e5512658c8a65159227645404f579eae42d2a23cb2b15ee2b946138b32a88b315c5534d4396562bdc59c8b151a862b92a21c84728134d2ca048a72a8834adc42388431af61e7c55b8bd7159950fe3738692a87b33e43b5543b9a7e29d29d9c397027a0e7a81ad3b3206a194c56a54398322123a9c7c855271e1f6ca1754379566433c54054358f3e203aa0fcc0b283d50ce55b85db150950c6067804297972f2c542542f956610e456453c583a64f12a16c43f154d4ad695a8b3ea78b072c34a535fa78a34fc9af8aaea8571bb434b8e490386206440d873c9d7f34bc538428d9d7e0a3425951518ae2454219bc33705e14f261ac83b1279150a615c8220a84f010c0228014a84b2abc3668aaaa8472a2c1dc8ad2a8430b9c216541f9bca3da29a7c5710dd21a4a400c7931be64d3c40051138dda444aa0ec6970d321bfc6b3541b87d650661f294178372059aa0ac0b709e613bc5ae541380ae0f54147541190220b54406540f87d60f9c17f82a6a81b05bc03e540b802e05cc1875409882a2a9aa02ca91153e2a6c54e8dc71525500e5da89669ffb2a4454b8a930bbe3ff2a00c3d3029d4ffe27a8c8e9cdf2aac5498ac1086639ba7feca911ffa2a6a9efc25d073d32ce3c98cb3057f01dc0b98097057d4f4e75b8a12a60b2ae45358b29159e2714550507b895e12cc1e88da69c9b49141194c6da60a298a254c3591541032e065804285c30b8435884a90dda167434b853b0a6e41ea254cc6d27be0b84726826309521b0437487731a3e1354a01831128023144761885527a63c3ca028abaa7c31e4418a8796895331b49ef82e11c9a1ac413184d50b3a4eac34986970a7614dc43b85710ad61ce40cc84a9094a12ac03e8dd7272e0e64157879305e21f2c11193e0a7d30ea41df8a36a7c33b0c42993ad27c22ac45b28a989c9b1ac43758b690b3a1a4c34b853b0a6e15ac39c81c3033232ce9cb830fa7e601f2170d3df18da098c26a830f1966393404e809b0dfa074c0e4880128164ffc9f488750d821e4c17082dd096650229ffc09b27fd502e36084d51e6e1e4c4ba839f28015026761885527a63c3ca02ca73221a2d82726cc6d27be0c3c65994051c9a384c3855403a8061e4aa02cc6d0ee2149c29d830f1966190436084d5280a043ca00d4011d86501c3e88a9f1a5e2adaa03cab31a5e2a6aa02cc6d27be0c3c65986f91a3e1b0426a809724e6500e3e5940190a23b0a9bac237051d347e00b8d1e9d872c8c76193749a3f3d1c50c80191a3e49229fdc2af27f6025a9ffc2bf0f2532ce1878c6d27be32cc3b885370a4e14f429d826309aa4da49b387010c3a4fb49f987010ffa49cc3c8879310c6025c11d869112ea0c2443e80d1051e31441e88e66a7fb1ff474953fb84ae08829fbca9927ee29fa9fcca9f150a4fde1d48372a7db005c682521fa4e6025a682cf471432006449d8bc19a0a008a187cc6d27be32cc3b885270a7a14ec13184d509ce4fb498786170c3a18f434986970ae2487c187807d1bae2f049c88e24a7d32ce457b8b2b162a37245a053e5846e08825e0c263272a2f0455d8af7162a2a8c61a8b40a72326340aa83d104092f060bf801d04c631b49ef93e5066a056c43a87710a7a13545e0822323fa0a1c257939097834f94157879306320cd45e082f1051e0f44214521f813620047244bc1858e056c3b882670eee4e549f2817f1ae20bcc19a82af016a1e4c17887cb0632100421493e9108a00f48868bc1243e0fac1f38215054e23a4473888b11be0944129838509f23672187c15b10ea05bc0ce817303324e549f28097057249cc12b8221061e088c259939116722cac5a093ad17854e469f08b2327464e429f6c61727d94fd655b8d2515094fce3fe93f1855e1e4a9f7c17901294f863ae87610e864f829f6d3df196631b43b885270a6e4da4273853d04ce098c34986970c3a21ac43287cb0ffa1e3c43e93e50386072c0b78179131a01f404a82c7068208dc1788221080208fc12c93e927d72c7c6a48b28a7d34fac6a493e916554fae4e98a99163229fc52289690ed20ea47bc887ea7d335245598b2727cf43ac54053e5892a3d1c9f1ce750032475449d90eb00454f863d68b26a7bf31b49505395a64a4e529eecab5219e2a0a9edd2fb25461d6460f532584b60e5c1cf83cf2649) (ReplayFast.packedGroup 6 0x51aa90cc45b243152be20d884684df215442883070d3a4804423871f058e09baa56c7e7114d52ae45388eb066152a6112835504860862a53c56d013152962b6801aa5d33a6c97454a38cca52860ff8d28a93f3c4c03e549d97ba3c1a974d2e910a63af4a4e91691436275c4c58f9d1655527650f89db131e3e74599549b9b863d5a953cb2b14da2cf45688aa3254e2a22a4cc2eb085d525e4a689ad128a269c49b92a587624a92a4ac01b02f61a6aa49cacf082a2a1a7abcf5704bd500671f9400a923315c567548f9506315c565548d85ce0c729d3d3a71575522e3f88b54a9132b7c32a8b0ea8af1e8c56343298652515aa43c0470086190aa42d215056a36d411c947f868a4854178547da42a0fea7abc3111ead51ae0d990b4a7772a6c6f78f06a76b317454153a999da293a059c61701654e3e3469387a0fa48029a0c2b107fd4cee37c86fd00354c8e37486ed00354c5e9918acaa60351945635219867e12ca170ca1f1ed102ce17084cf01661a4a8a5c347079612b2694d2190e7125f61eb839884c7163442240b385c234a44be86eb0dfe4c0417084cf1f6e006c37d802126e602cc00f86991cba01dc1618199268e098c9cd84e30ff2056c26a8775067a35a418e823f05060a1412d9293270d25f61708d2909aa098c17080b3099e3edc9b98699003e25f472e819922961b0426a93b5259d452e360931722961dbc99d531790e61ba4259833f0035452e3ba8347095a0f2c9d44f67a71e2142194c85110aa1f6ca3340b385c234a417084cf0d3205d49b983290df61bac7db86ff00364c0413186731ad24e6c3fc84b909aa138c27292eb0eea01f419a82c7055a46b418e8401047e096c9dd931728d62d24015938d274a3d9c1a8837318c202dc1a88845108e20fc2c68195113e22dc45280f101653d5e18582f0866f108c156833686530ca417084cf26e61b0426a914a86530b8426793731f6e1a647ab8328a5b72a8421f8ace9eaf05d47ab83f309aa20ac40c826325b6139490a52dba59e1b0443c934125b61ba400d931984b60c727abc82b103220a413194850ede3d5c00d91ad28fd4c5e53f8a891cb22a0a8d6c2ad28da0bc27abcd690d82135437c86e9259e46b498b931925d64b2c7ab947d25ae21443ae82291d795216271877486530b842718328a76f0b741fb432986520b8426786991f6e4dcc0ba86c109aa1dd4967948500364c0419e93b6a90b5184272834300f951fe272807ca8df0ab41fb54618b82173c419432985c2133c7db86c10dd2006c27182e1099e4dcc34c817504c613543ba833d06520fdc967946125b651bc2cb9214a8c30cf412d947ea5b74b3c96d885128ce1f6ca2bcacb18562a72194c2ad062a0ca403e53739f6e45449f0801aa3ff0cec2ce514ba65e4b3a6cdc7cb180920066988a668a4f1dac41c91dc85c3149c1708263100247fc6cd84d5290e1644a41914b2212515a6cdd1ff04c60b842938801290613546cd915928ad366e13182e11b3620028ffc26305c2149c40094830d8252148ff93730b22456434c83f30f2a1f2c3f89460a3ff521413182e10a4e2004a4187750a6e47faa41d10b0d22518a8ffc4d5290e16448ff9109290547fea43869107fe0ad415d878f00fa10940d3948323fe4ce2a42c52705c2098c6da88010a4e0b8413194850fe2366c3c854858d8252242c89206a297521c34894630d820ffc15a82bb00fa069c8a594852671452e011914b130152268ac879119c62602a43c69907e61e5aa42c1d301a14426380817d223e4ce2400c52705c2098c26a86930d2e425c2c88571056a52149b983f7056a05ec5c382eb100205ec88493eca90b149c1709097056a1a5c0bd86930ae2098c26a83f7170e0baca418da51ce20062a41c94d127625148f08936a8ef1fc443552dd93ae2c3456483b90886229c78388eb258f0794685459d84ae0c7229dcb311a622ca2293c2e10b3a3c847db86c10a76149c96e820b04c61354963876f29060fdc15b80190df21ba496792eb25b64b2c8d694771eaf35a47b392d710a21d643ae8e59060e1ee4420802b13b62bc456f8f57161d520e29d92c726e6165c03d876f0a4e0b842ce8f210d3205d47db86c125ba082c13184d508020fcc2178347259e4eeca3e86f90032095ca3fcce3063951f6967946f25d64b2ca3bc8451ece4b5c3d187b913b62c944c78af115be2c3c6c88ff318be403c0618b70a8df338c67352c78a4e16746b492c50d8213549a0459d8a76149c17092dd1ad2098c26a859d28fa1dbc15883f705d6108c9629341258e08fca3753419ad2516c9589340a83b2a1c5988b3d159e2e4458f52d196564b6458c52c79ad24b14968884f0ed24b1c540453b8ee2149c17092dd04c614ec790869902ea5072a34c259072e0a1c110541d89aa4a8c988840107ee0ac4273807ca65f4e04428453ba8fa0ac41fb8423261e1dcc26a92cf27024f9411f825928d22142293d2dd05c2098ca0e817b28ee149c3b7900316ce00643fc82b704ae0cf418e4527a8ee0b8496e82630eea14ec29e85270a6e4d9ca3f932f283a05d40bd84d527321fe415b83f708024e6c102842f06720c7411f825d25264b0ca38861d02a239641e08a7f15322bb4522948181e231829cdc7f910de4e6aa3fc26327b151de17092dd04c61dcc3b8941d02f64f6437f801904ae)) (q (ReplayFast.packedGroup 6 0x2e343608d291e1629b4530935f0da61b444f989af191a02344558901122255ac07f8a56aad712043a1851107b24ba43e58d4910a61d9c2299515aa560dfc41f535f93e626bc4b18a5920c714744db8c8d2a893c2e3a18775171a1b0469485110ce62efca9c954120c612049af8f0b109e40143b38cdb09d655947a6851d2a2a284c3669517141554562da81c1011a22ac480891108a654ac4ac883f0dc60d8468d4f0b8e8654e45df885301fe4bc4a9b8a73155e3d346fb86d31e154d7e90a92e90f96559c42952e9a42a1b049749097068a0ad479b931ca5d34854a8a5063aa821d0ca9c8bbf0eea2e343608d2920c62b445628a031e9a147436886d316b22ddc6fb8a74a0c71d0c3ba8b8d0d8234a4831956b109e4ba49af556b87861d0ca9c8bbf2ad203fc9788f9d14e555a605380a90919418ea9b9062aacf10c49035063878655043a19539177e1dd45c686c11a521444ab1884f0ece13acab28f4d0a3a418caa28bb7045e29f2ab2c6c12a2e4afaab1cb8d0d82214c3e5955b23122e1c84b8f37129a55867ce899caab746d49005515a4020ad4aad87949a5319a43588bc721b634a49a79189104220644398199038602cca8a820124e6187c06f8046aabf005c7bb555d8e8642cc1e1837118b62edc209858b1e1116a62d48766aab71a3c1fe555990661e4c18482e70691555e28e8f4d202a30247658854aaab48546e655539342527aaa8c7f5067e116c8de84b2aa9f079c32c90010e4a160c4c8554d8f9646d27a0cf4110a60be41818270a1f343e439e554b8f7e02cca9e49b78f7226daaa4c5e30e49551e31e863f0a0a140c0879273290d551636886d316b22ddcaa1c6ab0832211aaa0c2470fce3522a9fc58d0eb154f63df856b0d66168aa9dc41920ee211a28ec7b70a3a2642a9cc03f007a1daaa9bc9f7077a40e2a9ac56b0b454636193918ca2eb1aa48ba553380d22ddc4928b590bc6453c3914cdd89aa3374059553196ee178c35581e50e41107e44688f918ce214442a87e121ee3b2c221841eaa5f16c4877552da2f2396462e8c8b17e232348b482d70b12065c82f552b8b6a189426284fcaa4f21cca92c1ff187d547e0e18199040154762fa86630e6d4b4e1a8883e971b2e3424092d313ce28ac5958b21166629b49898a8910a2352412382492a3e2fc2969cb8d090235a43ba851125a6287c4c78b1b164a2a0c53390b3045e0ef43cd87b90f6e02cc95889e1045a2ad4a8e8af120c61f2ca929527161e37dc32580691c4654a648584dcaa4f21cc2fa86690d624d148358ce721b6187c0fe81ff067e4ce407255258d821b3458788732a431ac486d506390a21d9c4298a310976418aa8ec22f077a08b485987b70f721e6c4c789db143e1204288880525d21f2c3f2951d161e37dc78588a300d2227c8a786d311e2249444a83310bc609dc3918659009d4ba642895250ecd4b4e6b492d325d20dec6b485110ce61f6ca9092b122f22efc62e8c8b1726162416b819714522414485842b00d2020c877552589d61b04a8b55238f4632bc958917918ba322c2c4819706d226647b455218fb6285c4e98a6314fe21445f8928b2a3f45a42da81c100b230a2a8ec8730bea198c3738f1326b21cda785c7e51e154b4e5328a8125a62c62a8dc45907ed4ba69748a6515022c64a8cc22f22f14ba66b487db10a21b04a648f2b94c6336c54c4b8d9ad219cc974951914562cac5908b33273a2b445368f2b26262a246508bf1263e0f642208caf216616d4518875d0f4a239447d84bb20f215745c65519a5d23a6c6b487752a32287c4ed898f16362c945658a8314ce523c9588c8d088641a47928415045e1a7426a837901a6065430f8b770cbe2d647a98af0aa331dd4a8987db17e2214427586c12a2e1b04a8a94c9255d545e32f863ca9933174a648b92aa2b2f1c2fa86690d62436c69488210386066405982010a8e051c30f551395022b245c88b18aa23039c09a550fa19e4aa2a86cab30fb62ad276fcb2f161e3b7c406543ba87629caa85c78115055426a828692aa0f1bb434b55058aa21e02a81c101008554063a687668a631914298863ea9ff1b9ca7f4dff833e1a6a69bc64f09ea34dc6ff54ff8c8e18f4780863f1f363914349869b0d6a375aa7eca7707522a42a79c88f124a53caa7ac1bf29e953ee205835307c953e6455908b8e9e422aa7bc3bd078e28d27c2c2471f0953d60da8134a9e7147c29085830bc953c60ad932aa9df485492654eda42a1a643c683fca78b0e7c1cb83cd278953ae21194e985c60fda96dd2db167d539e90086969edf11cc2378471002e3dbaa72c175085d538e34894e189a6025aa53d339170d4a961a88a7727fe294a7b7c43108e211cc7b74b67a94e2d9a7b7d0a714323dbc7bb92a51ce9537e37f91cea9bb2b9427a8af6a9b71fdc41954d98fee219aa6bc3ff063a05ec00c54d5a6e22a0aa69d24703aa5302a68c50309a5533e34b869302ea159c03e54cda2461a4aa65cb3319fe2ce2a64c69d298f1544349538782fa4e1c5c34011a0fa00441fc54c58e7a14fc39d4b5f96be0262a61c7cb17d5530600b8f6ea97f006400d80172482193c4a754bda6b2425aa5dc39f135952e69238dcca6b31acc9ac54b78cca4a3aa5ad247296152ce7cd8644a9631fd48085091803642ec848546b8d3a4804423871f058e) (ReplayFast.packedGroup 6 0x439c585901514fe349486786a9208118de03b82c7016614fc36080af0ede439c9f88b2b15ca2c5495f87430d9a1b443698cf7151251a44ce80b50eca043c31f86451f3614243f986370c2253b4068476595760d4c32a8a2b13ce266c55193ad16ca0ea41c38eab0fce31c43b28b5d16b2135c79d8b76a9db1a3c68c546985663cdc3e58853086251a49d64cf78ae6134c67b8d18a7e31b0429f80af2a8e1a5c9f882838d2e46241a1807700f605fca768e49039a070c11b82b3290a206421484b505060882aa3c6c10a7e439c163869d108e210c3db953d0da21b4ca158d25081e2a044fb896713665152a15c96f285554f65578d2514f950ae53989bb13fe4d9455950e780ee01ec3588bc7231250ac873817ea7e305e4873d0e727e21252a76c09529a305fc34b5485846e0acc1785483a1ce4fc2a3fc04d0a454f1e1e881ff096d4dbe2b989cc9e0b2aa45eb8abe8a7f1b0429f8cd38f8226ba29fc6c1015e44cc29f8b21135e29fc782869d170e1a5c3498cd3127544fe2b5910a9e0b01ec15a8c57108e2b1c200947f19fa08dc49d453f8d8244cc057876f0a7e26bc15a8f0516562a0489f869d170e1a5c349894519a705ec2b88cd2a27f01ec62b884715921004a3f8cfd046e2512782c6c1135e0ad478286c1135e0d0c15a807b058e44cc9b7817d270e33f434d842305d615c443c85f71066492c873913f08da037c1329412a6df26a44a68037120624a44ce86d10da614749b2cdf728a914fe36091330ede19cc38786b1178e4d3c5c3909702f60b1c6698945006e240c4a6894f1252267429f92e9136114fe358934f19a6025c1a182b5016614fc439842328fe0a1c257843126dd4ba63a18b610772315c3db8f692a76213c0e084410ece30942da86e2a38b10c41ff513fa70e471400b51338ae6443ca5a94949e0b3cdc9f287cb2391334ea5a80188a7f17cca9e40af815e14fc3cd85d194d62c7c5948ce9150d14fe0578b1f167a14fc29d86c116622ca43ed94c88a7f02bc5358b1f0eea2a1c117853f0ba2334c55c92e901fd334e2e88775015e29ac58f8a87045e14fc89f45d18eea02bc5358b1f150e08bc59e8acf292627647828ab9278e174493f8e4b19a61c2c0ea81d3290644ca669c8790ae21fcc2f594610f2a0b74669527fa4fe4e1c92a87f30fea53040bd8010a4ab369492a89a6a4ff11b423594c10ae21fcc9b287948ba3197c93f86fd0df217429e3c6b11a524d3c37685d1a96a530229fd35f167a02cc3608d2901fe4ad455c865f0a7e49fca4292150ba236d49e35485950e524c782527f8a62044493f9546a78f23fc4d38bd582fa4e1c5ea83ff0dfa0aec00b52e990aa4ba402c8ab8a5d317d4aa592152ace2152782cacf12da2a825c6c06916ee24945c64cb18fca13ec3b34b8d96b2178c65847159c4613722e8c45b08ba530229fc7f30bd614142e8413ba21605f44d340af8eea2e349af853f015e1e6c3e089a11642480453f8b61219e2b1c9e38ab0815f14fc5318b1913a6285c5c687770eea2014590813b161629fc07f83bd156237dc38a8851227e302442a87e7158e110c5ac8b61082a315c45a89270d521eec115832718b60de44e480ae8e2b14fc5c6813b01fe2ac43ba935f0d821c5497487cb10a610c4a4289afa402425a38ac53f14c629fc1de8b8d027603fc5588b0b1642274c50b8987158e558c5b08c5708821c5435490952a8923fe2b994d08a7f1dd45c6935f100a23fc29f879b0f82208441189a124023c1407f89af16562a045598b61278e2b224d7c77501fe48043cd874328924f1c4d7544994e642cc52b53c782ea53b2782c79b0cd21d040fe81990342068c34c861f0f1a13548e193c71322512229fc8ff0eea2e349af80b302763c145328b2b01fe2a04559822f077a21443e58855227e10c456488791e1610541bc920701a6187c29f95589e0b20143ba8b8d26be23fc09d89af1e0a03fc89f8a56aaaf1164903513f90aa10c4aae4f058eea2e3447f813b01fe20149af89af09021444a9b88550862555caae932714e64bc41de95410e8654e45df851d1e9a44fc6fb811d11463c1444f555da6be54c2aabcaaf2a634854903513f9e9a14746049557147219646c69532935f44fc4b189af13e629b45308a591d36214452987e50fce3e7428e8443136e4dde6fb8b78a27f1d0c28880ff1d3621443f287e7177e54dca9c913f158a29d4568822f1bee3c9483495331146227c32c8f0591e222540278f04a27f215421887430eee110c5ac88a7116a249c490913f162a2aec544931f21662edcaae858b06ae481c3de840100c60c9c4a989c901b544fe28e8f4d16ee54c420c8a7d108e08bc0ca83789e171a749008847056a372a09dc0b30eea17d433486b11a524d3c30f86e70dda530c89f92730f22151c2b9869100aa04ec9bb48ff8eea2e349af86c11a523c2c95e865f11fe1f0490094e71b5a4b7c30f48ff8eea2e349af8f0b0d8234a4ab588ff01fe2aca47fc6c126be4ba43e587f30fea214c50c843111fd55ae3ba8b8d26be3c2c59586c11a522c345328ac9078655ac559942f080a4292ab5c775171a4d7c7858b2b14ca2b244db83c30d8234a4586898b13ae286cab184412a8a3c94540535f8f7e15ac2f884e70d6e168a785c775171a1b046948f0b0f361f049009097173a03fc9934f0b8eea))) (q (q (ReplayFast.packedGroup 6 0x1f2c3b7864f0cb639945558f0f1a5e2b04a568b4a9ccb53fc3738e652946364a5eecbdd051a02bc7858b2b0e8633748ed885110aa1f2c2188da5133a05f49c38bd520fa0fe47259201294e41ec0e990df085d476e2b98cf702ea1ae434c4f0b97ba270c14680af0ede099c402885110aa1f2c21883072a8e4f4c7858a3d23b641eca35898b15022bbc5869467159241a47798d8d201e0dec20a83b908862ddc45d92dd11da16dc9318f22a8d721443e5885508623c2c9e98da5060e20143398743177e54e4604851d28d641a4aa5d54b201e229c22181bd1b222b02aa5d265158951ae218946b14f205f48ac8d9120fa15ac07390df00f9476e42887cb10aa10c47858da517aa476c4a291218ae64624890933aa3b721542188bd510a21f2c78593d31b4a0c1c4028743177e54e4604851d28d641a4aae954b20f70d1ca9887bf0ad6476c2d1879507e620a483d555d97aa36943e2807919ee2d0aaa5c43104ce19cc330954b201e229c2288443151e26c48bd86392311552e5218ac5077e3082a35d53927a629f44a6946b0ae6420c67b55479b4a19549758bd5135215cc3cc89cd05764cec4d74bdd93860a34057876f0d6228f43d38bdd2a8e2caa60fc6b10dce197460f5547951228ac4f3899b0d621c3c402885110aa30243e587e708621f14323865d0cd61ccc57b8a4f15a213d46c883bf088618b4a7980c311563fcc090802f110d2f763b786b1147a1e9c3878267100a19cc42888550f9610c418387c50c8e197433587332a8e286c4eb898b15022bbc5238ac920d20efc62b8b610b1a3da46108deb107a2f72aa3c85110aa0c1c3e587a70e1e2014604851d177e5564aa390692a95556605580a5141613d4290554b88621e9c3878673240e100442288470f363da40c191b500f9551e3a195390862099c4fb8a79146a13d46c88c011b1e039c0de823f14e20234a79801511e2049c0928a75240e26dc2008d0a947b02cc80190831341270e14680af0ede2b9451e8a7715522b7450389c312ee1ddc6049376947b02bc3b78ae515ba0a344028a77147a2b6428e90691bee25dc5038c6715b2270c604885110aa1f9c21888a708a2110c5488abf079654cca76d2eb1dda391251ec76f14ee2b9456e87430f4e147466e906914793fbe22c9530947b1ac43878a7715ca281c4e1897704ce20143398c0910a221543e587e708621f143358a3d077e308455f8733868e21cc90a84b30e6607f4aa94c21882a30823e2c61f240e1f1490a8feea95b0f2c1a3876f0f4e21cc25a84af03fa07dc0ff807d2aa6015c17585ed051e096c500537786a6102c28e8d2516d621547cb8ecb11ca06540c583770452503a932c4150772308662b84431ed22566046819124c9208e5b589588f4f17ccaa5428d815e1dbc1468b1f167a1e9c6108b308f4f0a3459e86c1015e2a1c3d38ab910464804a7391890d2615ac03e816f02e6269c3b292438f36433a411cb290d820b1c3e090e716262ae451389e3132e4d7435488228f4f2a1c59e8a2713c6265c36089af0f820d0c93f91330f4e108c56792db169e3e7231dc63b2825208e36886d3202a256463394ad10a51e9e15a8cfd290a269a09dc13b0d350a36057876f04ce19cc1468d690f4e285c4e98b191d9e2b6c58d8b2119422fc48b483030b6a28c427781c11156239447d88df18ee0854128844920f21eac16688448f4f0a346b480af0ede099c339882313ce28ac5958b3315ca4c4c6508bf122d20c0c2da8a3109de070445588e511f6237c63b821504a2112483c87a705961d6a411c28d015e35a4360876f19ba208c3cd88430d3a490c3e385950d25490e3cd88451842490c974ca8308162ad2411ccdd0ede19cc9bb88230f4650dc3d1905119161f6ca9691690f060f6c4ff48238ede287c4ed898f164a2b7c55a8a8316d6208c1a38acb20c64ba2411ca1f13b6263c5928adf156a2a0c28e8c8d1046349434e8353081614744c789db143e1c3ca7692e91ed220a45658de503160e841df83e7149210c485c53778d8219cc6108a1f13b6263c5928adf0a3a32349bb920129ce2e1c34994cf02ea05ec4a8807d0b1e158c00c833d150641a441194ed931e276c50f86c10e1e4ba4565887319ce1cdc3e5865d184a2bc29bbd24318431b043d194c920a21f6c3f08a1b13ae308456e5243858e287c4ed898f164a2b7c541851d191a490c411c8230da21b4c9bb52439506263c4ed8a1f068601dc16386c104ce19cc38786b125d22e1c565842310e64f1c0728a490c3e0efc32e8af10dbe1b8469e84f51156229c4278c0111be319c4b0841d219a094260fd43f16f73e6c31e4823961a2c3c4c18a132a5918dea6789508a7f02642bb428d8a7e18dc3cd828d0ebf307c590428d8c6e26843e0882310421e6c29f86c1015e4804a738693231206740b78173033215c43c6873d051a2cac4ce8f47173a095c5bd428d908a210c92190cf26961d7c1465243955e29cc36886d30d5241a4a1546378a7e1b0431b924329da4804a7386930ad601f40b781730eca24eaa76c6370a7e1b04057876f057f490c90094e70d2615ac2b8807d02de05cc3b28945129e025c15f874321221e4c4da94698f9630929f8d06918cd1d9688787650031490e01092429e7726c450a87658fea49ca31bc53f0eee1b0440282c70c6e261c50b8b211562) (ReplayFast.packedGroup 6 0x305c5918b3f10e61ac4a908ae715163afc5ee8a509d7f0d4c20586b1165a1d0c4f5899f145e0efc41f8cdd2182480c7bc8c7117460dcc633822901a62dc430f86030cba2be2669c0af1682305c5918b2d0e862a2c6698ebf1cc22cd4962876f0d2615447ba8ae716462d0459a8caf1cc20f643a1899f145e2c5c96784db0eb608a4a648df70f0e3e3e3ef91b09eeb2b9c5918caf165a1d0c4cf8a2f0ce61c3c422841d21823da462e4ebf970e3afc8c4921513021efc89f4cd3815e2d0460b869d2402334c21187c1056a44cc7ba83fc9a53319c5bb88a71246077caa44c17815e2c8c60b8429168210046458b35135e1f048998d291a1a2d027bac68f02fa475c4c04d29970e26047c78764982f02bc5a08ad316462cfc4cf8a2f182e41ec55e8405231e322c3cd8e610f6e1ee434b815b1a522c5c80a8c67113e2ddc47188b711da2a2ca118f2706a60dcc9318f75281d34a669490e7057d420e004835f041e0f941f5843702cd41ee0578c171d7e02bc5a08e6115a62d845455079841e46c27bdc2a50f061e1c3ee855c9d7f2e1c8c48981057a36d41fe81cd02ea26843b24c1796822b4c34e8e9317ae305c55e4e939682334e7308842982f334c8998e930eca39944c08571182d3a4e0bd94e7056a0ff2732c7652492260415d8cfc9c97470c0ba8e4586260fe26fdc33f0fea46f265cc6b1163e2ca43a1950897bb19aca504b8580363b72460c9a10fea3a4a440d21508b612ca3d3c8e320f114ee47288fb20f231da20fc3cb199238d4a13428d88060ee4244426f8156029c392412f8eba162c3de40af851a04bc29d812f051a516c146812f04de2014057876f051a04bc44087a71ad2230450d89d713162b745928ab30f4643043998c8b219e103c20f48c1900a02bc3b7828d025e22043d38d6918122efca9c88510fb6543450f93771505220696592d71ad2230450d89d713162b745928aef28a61e8c3ad90c10e6631746458ff3032e107c4408c669387181441f48c19ad2099c4608c091386193c27a8d9101ce00ec28e901b177e1cccaac8c8d17e2300442a8ff3171608fc21881bd153a0e7400a808d16b20e8456588f116ee3af4a478415147b064468549c39a622bc2460cd3115bd1e9e097828d015e1dbca2d8c1f04de0f646b486730f4e286c4eb898b15ba2c9458687a30caa1d6c6c690c11cb21ccc6458851083e135c80787e30fc208a4471842b054a15743c347a7983e09bc6b4885110aa30243e587db0fce10c450f89db131e2b7c58794890e66403c45381ad08a2453c2218a9d0e462b2c1e58e350ba63144664823f04b601146008a01294a4cec5c247338f721d6c16b884484df4c4c428412f825e1ccc55c826f015e0a3459e8b1f16261dbc5718b290e86302451389e3132e215486088228e6709bc097828d015e1dbc42888550f9610c4394817d270e2f5483e8e4b2402529c51e915903a615ac50486710f891ca66d29255134e1f044d085732402420a137c0af025e0a341378ab910a221547878d2f0f9610c456794ad154109be057876f025e2b8c59486b10f4e0a3458f8a3d150e1ac43a18c09144e278c42888550f961f9c21887c50e662b3c96d8443114224cc3878b3d0ce6430462b8b610d5a1e6c0c1927f0e5201f2097c28d015e1dbc4028673025e261c50b89d316322b6c59088c1161619546c6885518123bcc218826f15624e8c6978f971d962a64462840d108a0b6416789c315da47746c88a7f107a06dc9e549c387962ac47768a4514fe0efc5d1426f825e2c8414680af0ede2b6c40288c11616195442a8431163221443f387cb13a6285c4c3826f1de630241338673147a29fc4e18aed20f64774563954b107a10541dc8dfb16c1270e6d28bd5224224ea460cadb1632274c50b89870e1e307c576864f09ea364480d88551812317c7f987e7037a53cc41c883d0c0a2284455876b110e23045c5820d1ef60484093837514fd04be5ee89c30eee0a34057876f10a221541838e65025e4bac9e98cb913ae262c5958ab315de2c347878ded202a2dac7798f071e8616dc6248bef024a18ca65cd2eb27a621542188e4519724e72722cc090e8654e45df88550a3a437c4118a73155641a46c881bd285532e69d68af709ea364460080e7047e0052097ce6517ba0a344288855060e10c44e180af0ede201472293d31d7e12041a38cb913ae262c5958ab3280e2c346f6901516d60f2c7798f071e862fbc7ac81d9025e04ac2568401267e2a0265cc8051d7e4f4c42a84310eee1d0c5df9539181232e45448abb162a4eb41a983cb1dda293c1df8c7124063b2c26d85d921621d6265ccc090e8654e45df93d310a22154183843104ce147486f882314e641a4807942b11b611448a78a8d0e460f2c7768a39077e32e286fcaaf26ee29f275fd3d310aa1ddc1338673285e4e743a18bbf2a72302428e90df1e164ddc8348aa7088650aa722c655275e39147878d2f158a2a5c1e894ec9ccb2f741468855086221443e589c3015e1dbc3588e65183e499475f939d295a4eb2932c431280e52b4a174ebf8e1e215421888510f961ddc13388050ce61d0c5df95392ab2302486f94ad1d7e4ddc5558a8d09ea36441c28c009d7f3afc53950df8a3a30244288855060e3c2c9bb906924ca2a9a785ca731e1e29d2394c3430e51399642a843110a2)) (q (ReplayFast.packedGroup 6 0x2c7458c87d110a2066c05787730ee205245908b19163a1f444e98a17130e1b044c086b10cd21a5c7d6861f01661e6c4218091108926063e8885308620f44337805303fe05640ab86c10d6231e4071807d068212b434b921503964bd215fce351992428a0cdc149015e4c3c3b9819b057e2a045958b270f5a262c50d870f0ce6210c4229069219e3bc442a8401032e2acc2188f690f8b15e4903438596562c9c42190cf10a23bc442a869d15661f2c8c4843117a90afe5958b270e1e12041338673057e2bbc37086df0f5a262c4eb8a1b108621140cb80910fb2229c475892f0d5a019c7f542bf8c422cac59387ad1316275c50d870f0ce6210c422918b0d3a100404893810fb2213c3718a81287e06fc86785430ad62accaab8a9a8123065c407880d10a60b4c81d85850121066e05787c503360afa00ac431047e039c1c280151545066e05787c5167205243b887730d8231e433486b10e8633746038bff0c3e13ac11f8bc70c7a066c6d68fad06820f440ff8053051e055c4aa82eb2526546c6eb47c5829202bc3b88773130219a4358905d13be264c511874319ba2144698932f10aa30243e5934f08622a149bb8ab70f8a40442f78c7922264c8c68f4c798cd21ac427385ef0c3e1ce45e381ff1f59260636086690d6241744c98a230e8654b45978cdd269e462430f8bc70d26066c0668fad0ad6428c1e881ff00a601f40ab8237039626025eacda517aa428a610c85306fa352243bd2df11fd150e1d48c7883430af41104149815e4c3c3b8814903422c7458c8ac70fa221443e88b0b1642274c50b89872346214c22090172a8906860d08b2716562b2458685430f5a26dc421885121aa215435486ab0fb2110c7834543961a2cac4c589d714361eb44db88430e261aa440687d92a8906860d08b390fa2301c275956510a1068682e8a231326277c5668b11150a0ee4831851d1f3a30244db8df7191a45720a4c0af10ee4c3c3b8877302921b0474981a11a722c720d0c70f04ce19cc0d082bf9a722ce20d0d05d1446264c4ef8acd150a0ee442887e50fce14747ce89b71841052633486b12756531415f87370c3e174c29685e90a862f1c06981a1019a039431e81c31b5a05fc0a48e9320f6261c50b89d3163a2c845638a7f15da1f441dc841510a20dcc3708f9d10760d541ab87670882346a83dd07b16723d1c3e883351a92203411f879b25f60a3c17594b8a0f741745668a85077210541b98351223a2a7c21893949d272c9c58c8b2b15022d8c5644cd3877228d2651ca3914762f5c5274981a3124fec68f42bf8d6617bc39b428395e6417457b40af85061b040578b23165a1d0c59f89eb133e28bc3398b41057e1dbc5738cd3162e195466e8e9313022af46c68a8b08160d4c8348c8b107e403c46188e320f62be46518d911fe618140db8b71042a4f2a83dca8b0ce61be437e924905e63dec1d09331077e11847768a509ef70d4c2058ba306e608a482180bd281e505ca7d4981967e2c8c596874316822b9c58b86550d8227ac4cf8a2f1516260457c8ca323ba36447f98605047e039c834900f16e2093455283cb08b20e724c0c3d915ce2c8c5a08743167e2c5c32a90c10d82267c51786730df21bf492482f308b626047308b35259e41a43ad84d7201e08a4471842b1ef526068ed87f517aa36944c04e93815e0afc3b78ae716462d045968743167e334c58b86552182099c14186c1133e28bc5698e93157a3634202918f0f72227c5bb88b711da2a2ca11835324c63dd641f83731d7f02f406d4e93815e2c8c14186c1057e1dbc5738cd3167e2c5c32a8b41165a1d0c569887913d6267c5178a8b284610548348e9315f2328c8ee8ff3219a18148cc4e93882a322c59a86f90dfa492419e87f5057645044198f890f29334e05782bf16820a0c5918b3f19a62af474986e90dda49243b78ae7165a1b9c57c84f50c9e1b0462f8633107a039c5168a8b2662102c75f837314a2034c335922c9d2702bc6698abd16822cb459f8b2305061b0415f876f15ce1b9c57c864f0e1e267c517867315a6101442388450f6e1ee47b48c5f032a20f4545942306e5334e15f80af05061ba43769249067a1dbc5738b3f0dce2be432786c116462cb43a18cd308b62b9c5968af909ea267c517901b19463fcc31987cb047e039c18e801505762a9459a8e658fba2e2a669c0af05061ba4376924916822b4c5458b610f3652d473042bf815e2d04141877514de399455e82bf19a603fa732c7750a2202bc5378b4105061b045918b2d0e862cfc4cf8a2f057e3a4c54592c5045e0ef4859935f0f361edc3dc921501661d748ed8e6515f2272c7118dd19c0a3742732c6f90dfa3992749c2bf015e29bc3ba8b410506334e5918b2d0dd21bb42fa924919a633a45454cd3867e1e6c73087f519cd0afe3ba8511015e29bc5a082830d822c8c5968743167e267c517880515a60f0c66e8f4d057e2c5c60b8a510cda2a2c20a822f06f2034c661d0f518ad305e32c8ced03ce1aa4355872316ee248c2f18bdd8b5a16a215fcb3f164629bc56983c316820afc334861f01a6330c54542bf8dd21bb4924869d0d161ad49ac88c11d250a0e0578b231682334c55e8bdd0ede2a2c8678d250f36398434e82bf05061a4c34b857102f2520c9244bdd815e2f74669930697bb02bc6698abd1682) (ReplayFast.packedGroup 6 0x2aec54489a91995444e34b815b229210c44dc90f5a5da2ac455a8b91154d439e29894b2a0f710a434e938515a22aec544840318d60d4c111920105e20a6c1f289a9886245221f1c0150fe20f8c41089a919e641ea851c1fd0e7941ee00a8feb0f36218437f90ab1e773cec7a3506390c6005280bc3d109693cee8ea90cf1ce926a61f189a1135205d400a87f10f821e6c35c89af16d21a6438091090ae627e44d8c9b11e8d27e62388da5012d26c64fc8a14935326c41f189a1030600543f888211fee1e6c5b488610d821c043758edd0ede3cec6e789a91f453cee5588ab30e86512276ed2eb27a633dc4cd89e716562c845688abb15ca2a249dc8af70e861d6c4c883b906a6480c30186050452136c5b74cf799ee373e9a5884499ef29cc5b08aa693630f8c35c89a093533ed47a343e387c6428c00a87f107c621bc7f5876521ce26a48588b6910c21bac4d8876f196631a47a34cb390de42aa634c01723aa39d47bb893b13ab102c79349b1802a21bc3f8877521ea0d1c41949a9802a21bc87387f11fd61d9435886b92aa643d43b785eb13ba3fac62188670862119c23d901687c700543f883e31fee26c44ea876f18d242c45b488610d821c0437591090eca4bac4a78f3b125226a2634c7f10d62480435b90f5068620ca4d8c01507c626c465990b10e021d9437586ff0d82439c3f88ff7016631a43b793c30eca08e421490b1012e33dc88e945099ef10a43f8937f10c531a63ba92eb0bee20cc19e8f4727a631a2659c7f113b926c600a90df07c702cc00a87f110da20a4831842920f61dd41f186c10dfe1c0437d885d0eca4bac9e989b1216254d40a18c691e8d050e04b8cb300fa05cc070861f035619c40a180d0996720ac88982af28d931a676e801723aa285473a8a192482253c01b893b12060ee45d18ff318be41a48078be3845218145b849b18e021bfc34e92010d164ff489043e3a0c620a405980150fe20f8c8c48b690d2e54d465943e3a0c641ec00a886d0eea099c21480b30fe22014339869d0d7248041638f3718d244fc8ae8b2b16422b4455d8a89162a1d0c20183b906a631ac67b82231362446c05a829b229206b421884770912122c1f18aa31b9e07940b38be3065d4576831869d288544fe8879121802e006c4d84c69a4021a7483180150852444c111947708ea2d24a218ad1157631a4544507b802a418c214886d01661fc43b7907b0dfe1c043b2823913ba42c49e1935f012e444c03e911d82e6038430f81ab0cda081a889c2af223541ee9af9063002a1fc483d918916d21a5c659ce490eca32ca83dc0152292480400a906308521dbc3f88f370472446c157869d08f626c4887801708ee41ea831c01510da1fc44ea876f20c61b0437f87010df61d9497593d32ab64424858894f1e7626a64a689a9128a00dc49d8903136a267427a91dd0772105401890690e863fcc3b5860506e208348cc50638fe246d44d749d5802a3a6c8319201212e44248588b690e023cec3b2894d127624dc4ce841513a943d686f86ff0bed439e03c807b28a1437e3f88860a16315cc9b950a399e6005283dd4431f45275601889d4a0c700543f891b4a02f005ca4b49b1936226727fbc6fb10c13fae234870110cd26c64988bd713613c167828ae48207040c0214fdd8faa352417b880e9fa31f544038ff716b13bc648e88f09d8718944284e9394fa196451a4e8394e60efc51c4d1f8622087c1324c7985d60b9c1474bd59716150a43bcac907722a021c2d4c7190102be2b185670a1d02462fd8546802b00540578b2316762d04596874301222c5c3b88a8b0f5a267c51785111d862f7c1188148857f27344d74149908a0da44cc4091802a2c8c5968b41015e2cec5ef8ec30e1e1eb44cf8a2f0ce62a2c1188845108610742c48f68802b02bc0488015163a2c643e88149255e21420a4c091002a2c2c0a480af0ee21dcc53f8b21163a2c643e889d3142e261c240826721e637dc42890d510a61b04369843105a6467481d8a99286a0f2c15f887716350b4e0468e831fb9005604880af261e1dc42888015070a0b4a4c0cb0d0c962bba1c2c38520ba1eb450d898b161a2a0495e8aef10a2215486a88431bee41a432587d90d52319c783890d037a18bc319860309fd0e1659592bf1a710b4e511899313be2ce45938b1125762bcc3a1864b0a3a36343998cb1191a54ca00ac0af012221d40a4930f0ee21dcc5ea801482672c5432c8a4e802b18844c080151fa241743d68b0d1502214486a8385108637dc83487d907961aa49dd40158a220b4c3a187d120ba2c545278a890da21b4c1df86591a92301c51589e704ce214c181801511562254488805109fa54ac09984bb107e0dac3ae4bd5815e1dcc3b88149012221d44c08bd51fa20f4482e87ad15020e161c286f90dfa211442a8a19080210c49e74bd58cce14443608f0117aa279c5158b2b162a2a2455187430fa21b4436983511a92093c4558911180e54ac41f4bd5a0ba2c345408a9b0da21b4c68186a90d5641a48ce8f0693032c445428b271672260459387431672277c4c98a230a3a33748348df710a24cbc42a8c091d961f2c47f843117aa2ada4c0c9df1326288c36886d30a3a41a49b242d396562c343d686d10da6340c38986a90d56204c406884505f60b4c783419ba0ba2c42048c0af0336)))) (q (q (q (ReplayFast.packedGroup 6 0x1e8c6bb89b092cb2c9456f8af11b22039c909846f23e5206600a85531fee4bac5f183d907c635a440c83011336279c5158b2b16422b4458a8ae515122bdc69e8caf07721f2c3ef87dd10ce48c421892dd209e4b2c89e86cf0afe2de2180c0150aa63fdc5f183e31ad2544c1808adb15da20ae65a8c248603005462e8e5929922efc2c487cb060248c45a4481996362c945998a8315962c3c56f8af11a7a0ee43e5906910ce48c421892130d9625923d3cc5d1cb2322c3d19179005a1624200819705ae0fdc633829b08561e0c87887868aa700542a9885d0df61c0437f86c1104202cc4158819105221b45f183e31ad2201433987a70a221dbc74d8dd1182e35e46e890c71d36387438acd692a264ac46459179177e16240cb87151c42548c11789f28e2b322c8bc82d725624f4ca91889f14f2242438a4c179d36144437d86c1235a261c50b89d31632298c5908ac716162bb45a28a7f082a2d8462b8d8d0f561ea434e889f182e2914336861f01a64ecc6838373047e0d5c3b584f9110d46b674d86fb0d8246b44cd8a2b15a22c545448af714da4c7c657864b216641343d28e2309ba242c03484131fe20de28d6c7010dfe322c8bc8c5d0802088c34e83f920de1a440ba85a300fa526c15693929ba33a6c6b48b1b164a2ccc5418a1f131e2b2c5878a6715e24ac47a68b61045e192c71187b71ba11e9e6b480150eea4bac9e990e724264b74a8987a7130e2b6c5768a99184a13d47f98d910fba2e2c3b547a7a5d64f4c96e8b4901660f6496587a70d3a15442d18699235a51ea96ec99b16562b4458a8ae515122bdc55193b9203e13d488c8ff30c0a1f7496dcb5d0ed546b63ba8c8b0f4610048d689b0a4274f4c6b48b1b164a2ccc54189db131e2c3c56f8a9d15e213d48348ff318be1dac302939ea1cf4e548bd907d07f20ffc85d9201085e0c4434c80792426007c2bb430198ba1a74645917905ae065c20087a307b2532434985510f0e0a6c1078301054a0fdc474843111464366ab48a028aa7154c3b7801517c620641f19079a4624b6c74d83d91ad2436483c8d799632298c5768a7f15320d446bc5079a18e3a6c70e869d0d2615446b492b12a26322c3d191792992439c0168589032e1e1c16b87df13ee41e2863ce9b218e317470ecb2b15122bdc5518a6d06a2387296dcb33150646c6565841528e143666d792671edd3a3e3b58383107d154e00a8be3103248c45a48e8f170e21b41ec83e31ad21a5c349817b0aa23e6c86c85530f4e261c50b89d316322b6c5908ac716162bb453f8a99184a446462b8b611bee1f7c3ee88a70d521eac63347a7a596413c5408a77151227dc4b38a7514fa29e48608c8b0f461aac27a84170f0e319c3d3876aa09f4b2c873899b13ce28ac5958ad115ca2bdc5518d3d09ea0d4488c8df10fba1dac41f8b59049a413a873ccaf2a26396464587a3172645e45df8589083a10543c387df0452280c8d845538eea099c4368d69100a213458d8b2516662a0c50f898f15962c3ca448adf082a0ee486090690aa62bc43558d3d09ea319c5bb876b128223b41828d0b0fd644ac8f150d9a1ce18f491890d89d1f1a744158819002a21b45f183e324020b1c7478552a59f2b4458a8aa315ee4574527519da33a2bc2965cc5d133628ac5958ad115ca2a8c5448af71a7a13d41a891190fba1dac962c83f0c0618145ae455390da20646b4923122922d24218847108e64b142a990c7a18e2c822a9cc5d1336279c5158b2b15a22c545728f4715462a2457b84f5227a16941a891191ed6093c69a88a709ae180c265855318cd4b16a478b329d1f480434e8015171236bc918843108e242442d282c70eea2d244b28e8f24ff31748634e8f802a2b445518a8906a20e247b580e7047e439c31f86451d1e1a6c330817d282608dc02349659ad22c6c5928b331506287c4ed898f15962c3c56f8a9d24a643047b5824f12c949963e587f91432006400b801b2482253c69e893aa4ab2c6456d8c2515d932b69cb801b1959447665a8d3c97c700545f186eb07c61ac488e52398ff248b623a88629dbb3be431f4be397c62c845688abb1dba1dbc8edca6d13b22a228dac4771e8d3b761f18d6917c62c5400a8edd1fee2bdc5998abb15a22cac51589e713362b9427a8c250ed61f743ef8a8922270d4c1dc84031e6a20fc866947297c7444c36080151dba3fdc1f18be2a22700541f193850d3a444a7fbc6fb1fee537c8a487f920f64db432f9090a0f71bec0e881cd21ce1a6a76ec01520f61bec36083e310da35a48da8b33162a2bdc3258abb15a22c8451589e713362a241a983b9080627646358caf107e0dcc53682290c0618147f8876f110e3b743d2889ea36b005483d86fb0d820f8c4368be38ce64e146b48be30a221dbc74d91b5130e285c4e98a63158e2ac45858aed168a29fc78c840318d637dc354835323870dcc1128c67107e3db464b51b5a56246d46e7934b0f461d5c6a98a82a36b4ac40168a7313fe548c55a4be3a70a4bac67b88410b1a4f4c91c8be3130e274c58c8ac715622c2c5768a7f16360ee479a8df7203e1eac5bb87dd0fbe2d625f1c7a30f722c9454189db131e2b2c55a8b0f15e2317c635900f1fe62f8a8cecacb161e292454e915d83ce004a89fd4f500960cba83dc015104220ac1f1907b223b1a5c0ad911315a2) (ReplayFast.packedGroup 6 0x197c29892df26ce23fc29a8d7b1b5e1f2c3fe90bb021a072ca4386970d36539c15982370d3a1e2c1a082f10802127c63c823f108e2cac6a48b209af7119c83d90ba997f21146bd87810f9a2adc8c78acc9373014c65f485b8f9a532224ecb39164234ec5994493827638743e180b325f635a42d2809f013a1dc43b980151e5621f4249886b0f96170c2e685c90d261a6c34e86b92402056c6eb817f0e6a0d048bd801d016a00b430782c51ae2151c14482f1080220fc42184bf14562cac55d8b3315464b9c1f3844716b9124e04e8f2b10fa4bec6b485a510b6126c24992e1092e127493389b91a6b50dc59549b99e5610c497d85112a723cec34b89b925ea4a4c6b893db1b8a20fc01693e9097e26645158af71a6a2a8a4ccc02d108a433c20d89ff13322aba79dd2fb0f861a74900884316722c845998d3b0f9a088c8e587829e571ac45e3866925ea187a70ec13b002a1fec2b88e1d13d216843494e1d8ae200543fd87909bff11cc9c380949af31a5c39e8cd1838606649cb49d98b261a6a180ce75081647520a1cd25288904ee0a18301002a04ec6b589d910de35da4ecc301002a050c09d8d6b283a52d44d08175223d1ca66b587f908e21ca49c79108827700548a48301002a050c2388473298204eca6f49b18ae227646ff8b68857f15c415f413b802a0c040a18b3d163e2ca423884732982208409d8b310f4626c45c386970d262d9c0ba83f107ea158c03e911b046e2a1c65ccce914d526c634e8c5c827715c4899813a82870c0400a814310de26c400a814310de0c04270c46908ce138265ac6050d9e2d724ecc9a1221d050e00a814310da1bac1808b3d163e437c59887a3196a32e20a1c30115722cf45678405163e322c0a149b1a29235ac4d4c7f910c520a623b847509c3537ca60414386022ae400a8b310fe2050c86f84e110c51c56202918f07ca1e6c0c244e186022b3c18080150dfe2cf48c7879b29a5050e00a830116622c7c41087f115722cf4567840517ae1a7485884e10e2a1c0442e8d6b0eca050c53589d9150d050e4148821016654d43b7842902851c5634b815b13524caa270c6fb1b5e1a5c21894f087c71fe485d4301802a0c044378ff707c635a44d884e116322bb459087150dd6548456d864f19a211a460b88608e2b2bb450b898710de2c2c5a28d791562117c6688adb0ede298c70e86c10dfe1c0438a881915311c5694583b104921c5270ecc4310ce1f2c7954cd1942e261c4378c2709ea1f2c3ee876b10ce44443608cd1153135e64e98a17130e21bc80a8d7915b61dbc5318e1d0d823cec53f49ed876209241ac89ec9e770ef4867840b06a63c645d187a9238538765318c4315323cac1d882490f963a546e8c43110cd35e650b8987184e13d43e587dd0ed62f8c8888a9897c70d6441f86030c0a2e2c5ae86cf1b2113864d88015060221bc27086eb2a422f8a60bc7f724c92f8e00a886f1fee2f8c5958ae515ee32d461344e1860200546e8845f182e26c443783e31ad235e45958a6d1c3a1bfc38084e09c3b310c4338aa30f96336a6bcc01508be0f6443784810f4645e472c8c5d1916414434e8589032e0b5c70e86ff0e0235e499c801b00323ddc494822f189d3876a6487cb10cd37461f18015060221bc60b87750a2226c47fb8d691ba22cac55d8af714da3ab45368a2b13364ab4544931f077a42cc1a992050f4a20fc484860309b9374600a830110de26c43d18be30dfe1c0479d8d79802a21bc683c7f92155305e4d88015060221bc7fb83e31ad219cc3b792eb12ca305c22f87a716562b9457b8cf5184d33466c88ff31715305e1f18015060221bc7fb876f25d625944d88d69182e266c5958abb15ca2a2457b8c2709ea0d4c3e587dd0ed620fc7f5860317aa1b0437f8d911e8e039c5c58a2d15452f564cd8c4310ce2a8c2188bd4982f0054180886f1fee1dbc4d887a317c61bfc3808f3b24ca119c8314be3996a53224d8c015060221bc7fb83e316362c9457889b10dd6548488e8ade93630f8c00a830110de2ccc7fb8af1163635a4402884d161e192c4d887750a222c945338f4d131e287c54192b1077a08bc8598e05045a1edc5bb80691286242c26e84bf09762ecc3f5876693630054180886f07c635a458d8ff715e22c3c5998b25100a1dbc56f84f51a7a43043b587cb15063344599898f13b6287c55a8df7060a1f2c27a884d0ce60d4c834883f16ee22344518c670c06181443088bd128623244748b710d821fac7bd824d01160efc79149659436556450347158ed618a45d7862f06b60d7438a481988de48a48f9471581f2346a2a9c019003624ea180c01510321bac00a88190e021bfc2a98be3060213866bb8f4686030f8c00a855306021dbc7fb851110321b046e88be30ce61c544c38a17158e2c2c53f8c570d521aac5b087ab113e24242708d7727311c5638a8c5c90330c043b7801517c60f8c83c87f71ede4522180c0150aa63fdc5f183d907c635a440c86eb0d621a4c2a8896506022cac5908ad115ca2a2457b8d3d07721f2c918904e92cb2c6c5928adf223a2bc240cc775002a154c7fb8be307c635a497588190d821bfc38093d324ca25944d892dd08de439a4d8d2eb0d824f4ca8995391362261c56d8ac716162bb453f8ff309ea317c20a83b916c21dac30287ab219a46624d8c7010dfe)) (q (ReplayFast.packedGroup 6 0x2460208090a54b20ec9524e139c26502a94eca01253943464aa90d097b71b7c5ed4059909a0162992c0a9295549c604d9324a257009c89551bd813649c2397c72f237947c612491f0a67f1d3c99f428180360a026fdc72f1bf526c637f89b0a7271864a25528b8e964a2a928d25102a547a637d91e8a3f711bc8fd538186a645da8c3c351230d44f61dc913c918301dc46049f98ffa27e2778c6f71de144268848b86a6ff1d3ca54537d86a64f2a9bbc65d27ad11ee23d9188a6e707549be528587964a12937c6f124dd01c632480709877199c61d50ff8afa54ba877c09f21fd26162be90ee899f133c4c2406b85de01aa9b3cb7718ce2d6499f8b709d4f0f447534dd5886e37529b2c0a70152123a9a4c6cf03be1c7a99fc7d504961da299dc7d5216e1da299cc7d316b14c8e265862d0d96158242bc4410fce215a98dc7df049e4b9a98ac6cd1a614b1e3028c6b08060d4c1dc8f27240608a464b88b311d64b1c06d52e18172503a96fcd69107d4b762e2854ca59720dc70785f6a59314245de4c978c0a325a956c17301a1485e2a6854f099a1734827886a973f2a8c536931f173d42ae1ac83ad1925164e00b801b22e242ac03c859329a1066e58a8b0b161a066c58b49c5956e2714593521394fe1e7454151e7803e42ac34d51d38862258275ac8610ff63ad28e5c8ed0659470e00b893a874b0e944f051b5a8662cea8d6c31704c9466659c87d11681457658e87d11645452604a8099012e32b2048c04701320242899c0192635448e88e8abc8aa7005c2a9511da89e2ada88dc63f0c7a3e6c4d3510f9d9e2c8a878cb19164a2e4c59550e7874a2a1a863c6b10d25269e34991e70d35216e3a6888681af035c594813b10b6439c00a80d7218e1fec3fe94c1163e04ec3b98b37167a1eb487891890d2e1a4c0bc816f0ad61e2c4d3807d0682368ca4250f181ae2c7c59e869d0276340c59b50e781ae2b3c58f813b15722cdc59e87ad231d431e06b813b218e4376594885b967a2c7c59b885b1661431e06b8b1f02762cdc59e87ad1572005443590c716d21a5c0e6918f2982119c56750c7963e2cdc59e87ad224543162338469298142ae2e48576938b2b3454f89c514d142765788b83149141ee7b88864a0f32ac469d8ab6a0c72abc5538a8d1556457451c504f813a4b22826c47510d53fde27d8cfe9fd7027400f856d02fe1a6a7bdce75142a31ac8ea4f778b1254fa759ceb314fd3cee50a8433214d3cae4388c429de321c48574e138ff6384a72fd359218a1a4a6aec1fb0e711e3e0678d5d0d36164c34b4735a8861e3c432457ba4e6502c04b45358e96397a249c57113990436970886a81af04ec3b8810d01ae1ac45e393ab298a070c79540d789262cac5908743157604ec59c810d0ee6099c3b880150a6a1f2c2bd8eb515462cac5908743162a28ac4f3899b0a223ca46a4876709d61cd457b84fb09f2389c5c5824f01ae111c2a18a8881af2c8451589e701ae229c3d8890509ba264275ac865063646d239ac65f26cd15ee3e58b1515762c844f3899b167219cc04e85a50ff6172497d8b330d361a4c0cf817f0d3a02d439a87810f063ca487784bd0af514d608688610029124e00a813b021a2194430831b1d6a14d423481cd09261a5a75ac7fb0b924beca664e2786b2474a4ccc987142e2c745588ac71f8e2a624c4c1c703a2055a3c7c69d1c4d14de8ea8a150502463a249c69d2692210c423910d0f5a101456643859de20cb2140c0170032427449d410d892604ec3b88015021a1f0c0598281178e3cac04d81cd242d0a0609d810d1ad21dc41408b3916562c8459987cd070a2c545998b2116724bec28886730d3a1cd43c0880d1e52169c5148b9921dd0a0609d887d021a4bec6b484930ee214443b982810f963dc43ff83190a6e1a4c2a88c511ae24f6c4cc950a8a6f4bec891449788d221aa140c13b09261dcc00a849710d50576233886a821b124c09d87710ee6005408688710d622f1c349856b050205745958b2105a61d0c66e8f2a85031ac43499189178e1e2c3c780b31e5643140bc8095085208dc1108281290905765e3815d05a70734435415d8cd21ac479580b30a6e14f443581390f361f2439c8431140a0ba417681d9051e0e848679253154d0436249813b0ee214443b98267002a21f4240810d13122ce45958b21157638740ae86970d2615ac43587cb0ffa35247a3823f035a05bc628807d15460b1c06b415d9c3a2cac590810d15762ce4240851104ce48041638eb50f961ff46a48f47047e06b406b8c511545035e57b8b1516421d0c3b384f909f63ca46a48a2b13ce266c1ac8dbd049e2e2c5ae82d3114e18140ae88d3120a032426e80d70466413275ac86b1c3b119c2348f469313005409d8773092621f424b89891b8b2c9c58c93e7156535ee1a084ac931321ac3e587fd0a6a35ec8c4869721ba05e40b7856b0f161e3c04a807d041608dc1a082f10802127c66493e5047e35c46a48769130e285c4e98b1d15622c2c54c8a7f26f64fdc3a69019131231826bdc86b0ffa14d434e8d1d0d3a211c2009201068202cca428d7b0f1e0bc411193f517be38a45584d7b8f961a6c0bc809527ea134c71484eb15623ad43b345358036005c9f1449790fa119c234849b092e006c00b8a191402006449d804100461d0c98a9286821b) (ReplayFast.packedGroup 6 0x51e43d38b2515e22b7c9ff8a66a5fb006415b92fd07ed51764c58a1b15923f1c5955421a5e6501495b92a9262e10cc97652ab9502102c595506d8962508425a4dcb92a2008c4da894f1b8e25123bfc77f0df64bec979950f256d1dfe37d86eb0d82372c34e877e9b974aac83686ff0ffe0c5437d92fb256e372c42252ab8e021bfc37d937308e24bf450c9241002e51749e1506d9ad21bec431906d09aa4bec955875916322c7456d8dc7163541b637d86eb25d61c0437f86c120da55b450c9241002e4f0c00c84f512a2008c3e6901aa0db1bac43e87c325f61bec3b88d690bfa1bfc286959f20da39141ff84010946127c1888955052256864229598a0db1a440be85a3012e4854836559f89a61a442b3959da42a0fe2acdcca328863f0658a8abb1f822b42acccb21151242cc536559782f24642acacaf715a242ac55142c5803a10a4162559396722ccc6408b209dbf4bec76f87810e8a2c7456d8c7b16153b6e782938527a6266c4f38b1515ee2b4438f871d269207942ec8edaa61b4e149868b20ab2302cc940908902fd0e9658f8b3d14d62ae455083a5150d41e68678ab5230641e2981d303155d1dfe97d959115c62bd4589877f166d5646421958f96722c5467d8ae4ab1b1e74406558bab122d848678aa6ab132aec6658ad0848b561c12291b1a61244f68d893b4848b266c51589e7162a2a8c57b8ae516422b445448a6d1ed64c7c3ae913d2232091426d8b78ab0f211c5518b2115124c7c4b4558588e24e3aab3cc97201d51f66c69566855b480435b868d055a51f443e51b198ba46c2ac1c55317263d1aac0c5f7106155fe5988b1f0f462cf29fbcb2126124fdaabec41506e555ee5508b3d150e0e8ca498372aa8f480435b868d055a0ce42fb954707f555e690a83f6aaef3d1cabace751cf7105473d52b3963a2cbc54292b314d155ce53e90b314c138de71b8a8caae3269c2bb919100f2375a6ffc1e7148914662c1851909b9184600f817d1bfe04645c3861101a1045e239817b022d0b16162931c899b13342cb556f941a0e7aab6c6ff0e02006aab5cbaf1bee559e64b8c66a8972d746304bd397a627e473a82bf8dfe1fec15f542b802e006c0204bd3813a50aa4a6c9f92896253473a817d17a5559663395638452325a79dcf3b23a955766b88aab151a2e0c51c4f1ba09e11e45028f1a866b0abc19a831c96df388c5b74fc19f822a22aadd0030f31555e5228a99156242ac5765553948e2bbc55990ab15352f4e37f8bd29fd71a6c349819f1fd5552e2cc85faaa8f01ac418553f95a210fc5515449a8920ffaa99ca7f1c332bb454c8961148934b615a87c10f25075e0be81d7170d276603c8e1884132b1454b8f6b14f9075e4ec8d2c822f045c10481d6aa63006c00c94b8aa5f29fc1a88a98aa5b16fc39f552382f607440085097a12e54c2a8dd215096153962e28544a12f01ec3599096a9af535c1fb83ff05ce5392a88d4f5149d54363a58782aa17006c00c8017142a008ca328950a8f32bb456d8b1915324ffc53154579cf251e421f9456aa130bb411d546fa8de01f2a67d359299d5406171946b07f953fe5588ab3157a2adc82e8abaa7a34f4457754f5948e292c82e8a44935326a456454f1a29e122aa76caa529a7431454d5407a80e05ec9c394630129501e04d809d280d4d8697d9361163950be04e8b8908e650bc93e54d19c524fd28e0ca8115162a248e08a7ea99b0c643cc54c7931e276c50f8b78a98b261c4e98a1716f152e602380430c8952ce11e8e70a95b116ca5854ab867a52a612d8296a94f2b2c62e8ac69c8b39141fe54a388d652c2a50c7a31505526e08890baa92b5224563548f84764f5aa44c84318ae523c3d18a7ea8f718f431f947b0a0a52222cbc54d0a96165c2fd542d87123b54a165489944a464634d91910d2d4cd6a888644a0af1be437e9334875711ac82b43a387460eac5295483a4262a12a3dc63d0c7e1344a3bca250d3551ce31e8f9b0d2551b61fb946b85de10ba61cc10918714d8658c8ac714c64d8458d546788de332231bcb870c6d516e1ae8886a89f27e400c92fd285d512e3808dfe9a57280485d8d2b214d512683e82c0a88b13e4a80543f8876346aa1bc1e30e3d50d67a3943388e650ba8e1d1c3285e154c4fcc9f902fa447aa17c17b28c650aa8e1c47125fa11cc00d91c2a857026c38094071bfd502e23884731429501e2b9949493f31ff415d89f90ae61e629fecb2514324fb623887fd20214f9e42a885108621f2c6d253e3887e0e8c7ce53d5840a068c72553d185062bb2862d3d5154526a69e88ac689c321bc27094df1ad643144d444e190de138443253d785320a541858264997b291465e8a98a4bb0f3c92e53cf80aa45529e5cab51ee64752607c835181e20ba7b9c4671ee54f0e00b801b0032253a4b6c3a312da0dcc1148ec68b37166c2fd53bb918e239c0db940e9c1b19bc2fa8e0ca1bf21b486f48299052219244ec7b104622e720a4c02b02911f8e3f1889c9d131194744539180a64e4297cc84d25f1384e0bc8e12a53b42ec94e50d1a1a208ea895c0a722554eae3878d00a37b07548de5299871203e407b9298a22700f48894f939d6e3e4a5c6ceb7171942d675b90b4a4c70edc9314035a0a200d2813c0ab204d3ec632d8fb0a73f006c9f653918cda4e426cbd0511b2d))) (q (q (ReplayFast.packedGroup 6 0x35c35b92010d3a372c703886f068a310c6b88bd51a3a4b2a5eac86f165628ac57b8ae516662a2427a874b28d2303c41f85a50c062f543b54e07a8862cac4cd8a2b162a2bdc5728b3315a22a2455d874b09ea309c3b587df1cf5372e12286710d3a4d5a338c4e9048a372c601869d0ce133f60be81d723ce1a6c2de883105ba0b9c67e4dcb848a1a747c7846f1b96381c906d489294d3e3e2748f8ea2270dec918907d0ff21fdc0bd8d2a9f1f21ac3e58dca9c0f35a4595899b14562bdc5728b3315a22a8c5448b210fba446427a8351258a30026e5d44727fe49fc5788adf1a7a2c6a338d2fb10864ada122c4e90d261a5c7cd86711b9604ec12294730c8a198406781cb2176289470385630b7a44446d792311bae01dc218869702b604e43e38831063e56249c292ed1d0643c2122cdcb0ce209147c7886f09d21a5c87a81cd10c21fdc2c950f590de21927c7c4e90d26400c7c750f1ab164bb44208489154d41eeac48a88a03b2b445518a89157610ccac44f8f848a13a434b815b1f1e10c409c90f52b113e3e6e582451ad219c427486930aa21a5c43587cb0fee164c87881cb1f1e0e7c11f87689f1f1a4c2a890f11ad235c441f8edb26161d9c3128aed29922bc276dcaf715ca34f45904c179ae23e8c9868cf710824992122cdcb09d20914601c86f21c509166e584e90d2619c434b817b294a05d45c383d925d6154460b92311db610c41f883f51dbe16942b18b6700fa082c1638245068608dc178879b0272088411f8209271a4ffc6b489650ed64ae4421884516c21aa498489731f1d2efe57b8ae518062c82122d2eb169235a4a3c92a7048a25947bb93ff177e53547c7cc8b0f462e4c3c381971f1d3b7e00c957714293b6e274886a9b9719c427486931f361a5c6e594730c8a19840e590bb144a17240864dcb89d21a4c34b86711db6372c2a892f325f63b7c76690cf256d372e22f8b8702ea05eca528dcb0032158c9064edb89d2407434b815b0d261544a108edb0219407633884e90d261a5c5c3817b294a372c00c85c91ac919c6274867108ce311c349855110d63b6e3e58ede8ce319c43fc813b09d21a4c04f8f890d2e056c40c886b08620c3409c8e6590622f8e3cd958a90331fe4238886a8eff0ce4ac04671813e13a443e907b10c113a63bf813b0dd61bfc27492010df64bac38086c10ce221bc1a288591032303a338c77f02761bac2749201058e1a7437d92eb0d822f8c17986711db52f8e37587010dfe1bec360956d1432490400b93c300322e147a38a1509ea254448180371252406c80787dd0fbe4d2445346718dd61bfc3fc84712a8d13a63bf86eb0e021bfc09d8e650efe04ec27486fb0dd64bac38086ff0d8219c442c956d1432490400b93c3003247545c284f512a2240c494874b20361dac3e587dd17c64444853467189d21dfc40286fb0dd61c0437f86c10ce20bccab68017003247547a38a150aa625442028c8a8ce34bac33884d52502056c6b4901d26e600a49638b25143e2bc456f8ab5161e2c6c5418acb09ea300480d91130b5a146a963d32116322bb456d8a7f156213d4867901b0ef24df2338cd6925d64074985837b26e600a4069861f0ce204749c58b2513b62bc455a8b0f16362a0c56592c71d614e2e01493211632285c5768adb16162b1c53f8ab1261236441dc80b7219e375407d87ab1176403a9b9d38b26422ad4541937315954e2e5638a7f15624dce1a983b92af94c863d18cf6a61735a49758d71169233dc41f944328064f4c2c6884124ca034c0ca80bd0c3e19c408e80db117222343dc87ab163549965a493f706e6528280ecd691656266c5158b1515ee2b945998b2115762a2456884f51802406c73dc7dd222513a63bf86eb0e021bfc09d84e91ccb5304a0e88598ff221bc19f8c0e89d31dfc37d86eb25d61c0437f86c109d221bc22f8d7710c6206650c924127861f2c80e44e99cf63c84940915902ea1dfc09d86fb0dd61c0437f84e906f611bc40c93951a56216473285f726e601f2732c4d509ca276497e938a89d313543bf813b0df61bac97587010dfe1b0493293d31cca4c842fb807d09d255b419c88310f364ffc4c8930aa7ff544c592532189aa13944ec92fd264139ee37586fb0efe04ec37f850d0e0239ec1bd88191a5621649ff85f7281601dc9b9c33926e54ffe03d89d91edd39ee37586fb0efe04ec97586ff0a1a1c0436093d31cca499473d861f0ce24ffc2fb940b00ee4dcc8478339068642eca00540b8dfe01f43e38175106220b434c885d0aee0ffc184956ca7ff1c0437f807b13b24bf47b7956d002e55d450a4f6f8dfe1c0497e84711c8a05f4a704e7b8df61bfc380877f0dd6499409d86731cf617dc9ff807d1ede4dcc1a183d2a7ff1bfc0ba81a70d323914ab685769edf17dc36092eb27a6399403e8f6f1c7e0d0c9b987f9003250aa9b9cc0f10622174a3594e89cf71b0437d86eb25d61dfc9e98e6502761bfc28687010ce601e403d89d925fa4ffc7b783d501be53849b9940b1cf604e2a70c3f907ee1a44a7082c0a7ff015ca1580df29c63912732cd691656266c57b8ae516662c8455184f51b2230947f98e6518013dbe7b78a8f153a2a645c88a709edf4ffc03e93ff0bee4bac9e98d6924ca3dbca87c34305320bb441853ffa5d64f4c6b4807b13b24bf4a478f6f9ede) (ReplayFast.packedGroup 6 0xb647b688a3111a23a4464904302ce4df228fc7f10ce6259428f8973158213d46c88c5f09c2039c41c8a8f0ed611d45f9451f92ca33dc179851f1de6381c4bd89c7155629e480a8c6b07720b6479a8b7716b21754279851a9c0f1e6c27a851b0ba6510c418922f10821c6c18f8e9b091d147e4b2898315d62abc53e953d26a231ac1dc85851bca0b647b44121933628ac4f38b1515ca2b4457b8f4715762a2427084f51b220bcc1dc840306a60dcc6ea80b70a36147c2ea81211ac5372e339898b13ae286c5648add15de2c345408b2b15664aac50c8cbf0f3636343b2809718d63fcc77980b505b2319c461908316e13606858879b197e33dc4c88b20997f33dc59546378dd61c0437f86fb0d8227e4ab68636905704f437f86eb09d21fc437d92eb0a1a1c0436089d10c6e20aa2fbc6b924021adc34589a10bee22c63ca82dd106120ae09d882b15ca4f0c67b879b127120ae975813b1056259428689d10eee19cc4588cf70f361d9449c8b8523aa005c9208e750aa63dec80a8ef3120600dc62f90692ac924e69f087931f120c2441848b19336279c58a8ad115ee4ee455d8b21151236447f9883d0c0a31ac1dc8403046208a41b988871fe24eea415ca8116562acc9558a191632433c793879b14ca1e447c4922e8c6f27e4a278b85002e4f0c50c9241142a39d47a380311252240c01b84f5077210541b88c5f107221143b582d9041a559a274c6fb0dd64bac09e84e915c635ac5898b2915ea2cdc4fc84f50bbe2ae4290887d1f6a4c141338aa106b22b3c2198b3d144e265c5438d25169e1aa4355900d16ee224c1c480f1009913a645886fb0dd64bac09e86ff0e0221f431b882b12721b0426a84e91a863ed4ab6853691631bec37592eb027a1bfc380887d0c6e20ac49c850d0d8227444348863086222c249cc97715c22b945038abf15524f0c7e38fb5152122c609c88b119ee14dc3cd9246916325944cd89e7162a2b4457b8b392b1e2aec6a18edb1f7e0ee414685891e6a1f4c73448698f961ff429b8eda90572c9c5598a1928ba3ed454d46378dd61c0437f86fb0d8227e4a27956d170a005c9e18a192482285473a8f471252240c01b802309ea36441dc80312afa177c67d80b7032a1aa480d862d1fe61f4c391883903be21a2274c965169235c4a01824509c22bac5608af3155629e48c385df1e6a10cc201851b1ed650541b944e189ea36447f98c5f0a36406c06180f9107216b496d42459ffa2a7a09ec4e9048a1ac43498f9b26ee04f431b8ae316622ca457a8dc709c22cda31bc245027a13a431b8c470bb220ac3fb859308d243d2415c87110c120a633588b08c6f0914274813d1e561c3c33985d91272191c95b92f3280a18dc50f8b2f15060ea42058969219e0b643d9941f265118de95b92f32652259495483a9081625a48678c231bca0b643d48f688bb321c4871413d89d209145e3815b027a2b8c5988b29167a2bd45678dc7166e21b431b882915722a8420283591cfd04f627482450d621a4c5e3813d10da17642f985ed0aee21843fc94a5039a219209ec4e9048a04f435886930aa21c3c33989390c8e19ac41592f3256e287c5978a831596489480590cf28821ecca0f482ba5e64adc415874b288232fc5e587a90f56259498b83b9283d24e627486b10d262f1c49c8cdfa5ea26d693e82d2928b10f45ae4869a0164d9a09ec4e9048a04f431bcbc702f61ac4349886d0bb217cc2f68577294a11c443445d990da2f1c35892cd0e7a19aca8f413d89d209143588bc70d2605ec09e8b490bb2501431b8b25131e287c5788adf165e2a0c565864f082a0d441b980d3223224e4335909d149234dc07891f70fa613b4a2549398d62400c30f46378bb218dc5708abf28ca29da31bc4e9048a1ac45e3869302f604f42ec817502fa1c3c3398637058e24e209ed23108de172472b8df3072e4e541cf83d7027a19ac30f49399692501498b92a916c2315c20a946506a21ea49b293f91326337a415cac9164e51945404637a99e10bc03e856325fa18dc4a280231b8e26d22ecc4e9048a2cac5728b3315ee4adc3a5886d105509161228ae316622c4c5948b3d0bb213846c08b368f431a749ae46e5967a55fc8674671959e2cf431dcc57150d1766122941c8b5713ac28b9334848b19c41229201058e1a7427485ab0bb2446c32386610c764ca4623886f10ca537c23490908c772cac4cd8a2b13ce2c545728b3315122aec52783bf18e218ec59c886f10ca537c70e463b8bbe1f3467d87a11fa633fc388872516ee0bdc27981b516b117662d582450ce21a74274845f180636bc3e58c15162a2b945998b390bbe563459045ab848a19c43109201058e1a74274884d0ce618ec88d86470cc2510c4cd8a2b162a2b945688a891576293c20183530772079c676837301b21c9479a85ab0bb224e4372463b848a1a74906863a971f3174a4a463b89d209149008671171e2f54599863b16412f5623791128c772b4454483b915ca2cac3a58a2b13361884163867315460d4431d822306ea45943ad9205107e02f4452463b95462a24568813b17aa10c49538f6b0a860d0c11f80e70c752f565518b2b0e9636bc43287cb103e1d9c9738cdb09d608fc53686450c7a504c0a28290971f21f46b2942f10ca11bc7b88b8f26da1724322866128ed19c6122867109d2)) (q (ReplayFast.packedGroup 6 0x6bc60f813d02421ac48c48b69135e27e426f9109289e25348e18d2b056a280450c93c32856490414089291206008c0188743075226943ad955f04460a4c9cf8d3d05ce135c3e983f708624a620d7c1af0bfa04ec09e87f102420b4c6d7847b0e6a142438d81d117791cd63f88b690ae21ae490091e9134216fc458471b827a04843f88daf08f6446c330850921222ef423a8a2512b90b4e09e81af0fe20484169886a8bff462434986970ad605bc4d08e4885a704f40d787f1027617f4169809d024210c423d8469038e073423b81d10d2e539c38d869d0f823cdc71f949707a6566c06f814e85a704f40d789b1027a04840d782d30bfa1fc44358861086211ec09c886f0bfe005c00c91d5142a00c438a45ffa48e1e6c67b42d3a5d62cac5728af709ea17fc09e8121035e2cac09d87f116423004169823f013a04f40908b2b0fe21a6ca73871b0ae61f0479b8a6d012a092492d8aa28e371a6ca738f890f820d0c41845ff827a04840d78b2b0bfa2aec58a813b16422b9427a8c01047e17fc4d88f468bff2b944f38a2b13362a246238ad118d6088c98f833d05260a440248057079e32646248e27154517f609e812109e31fc4274cd2d135d137e09e89f9057e50d224bcdaf10c211a443e426d81e20ecc7f38d26835f06bc090813d09d209b488d84970ff6424430791890d2e14240e58bbc892f09b427481212236137c0d7813d1b5e11a4848860f16d109b627492eb092e1f2c2788edb04da2b8453b8aa9219e1eb456d426d92ca1f2c2fe85ff04da2bcc69e8b1c84db40542ef8c111c52203435487ad04d917fe5758d3d161509b65768a7f09ea511413645fd8f96142e5558d3d156113c624b87cb15ba2c345938b2b0bbe13c4406449789d2142c26f8121035e125c28f45f7992e20fa28fd1d51e8e39d414090ce8a17048409e8b690ae23fac35b850b0bfe4da2278c7ad1631137e2748121027a21f428f87fb0bee137c432847b03a2256a26fc12109d204f428f87cb0eee19cc975896509be25dc5708ae5157e2b6453b8aa91e0a40648d1840318d640541a9869d1186238c34b908302b6503a26fc12109d221f42fb8735024206bc274887d027a147c3fd84f10f962b44544899b162a2bdc55d8eb515460d4c80f843309bd17de09081af09d221f409e851f0ff613c485d801b0a122ef443444f1943235cc278451f90fa048443044f1964e2acca2e8a9a89d3048409e89af00f613a422f8423240d13a609e81af09e213a43e587fb289e50cc5e990bb003634ac00b8a15006200dc96493c3170a4bac4b292411846407ca228d370d964742278c13d09d21feca198a1889d304846b244e1914e406226fd2eb12ca2b444f38b1515ee350c55186cb23a2135c59041af824204f43fe815d027a04843fe92348243048437586ff035e35ac26f8b370276216226fc1af15c61bac5898b29027a35ac4fc8ab90df62bd459e8a27132e4bac54383531742177c69286ab0d5213d4136c51b201a433c44f87ad1212137a0d7c13d02421bec37587010dfe06bc3f8813b10de444442c8c0f214e4f0c50c9241068e13d4aaf82491802154a0d7c6fb0dd64bac27481210e021bfc360813d09e206bcab68b8523aa005c9e18019248239d47a38ef3202a24a448180370046364462f8ff30e36407a0d7c13d0ffa0bcc09086fb0dd64bac27484f109021c0437f86c10ce625942fb81af12ee2b8456c8a771552406480a840b06a6349486788c30d3a1e6c8589273129e02d43c9829b28350916a0b83ea835f1b0437d86eb25d6048424084e9027a13c417985f712ca119c41581af04da1a74a6841af92ca17dc41584d5048a25ec4e38aeb15e629e477990150bbe4034391851b16ee13cc5ac81b3035e4bb2122c965175a13d46c88c5f09c2039c41c851f048909b636086fb0dd64bac274813d024213c44b2848105e617dc415826d15e629e486787ad15d909b609e86fb0dfe14344e886c10dd64bac274812109e2259424082f30bee20ac3fe85fd0e022eb427a8d9118be039c41c876b04da1e6c9399535012e4fcc3c9857b27820342136d303219e21147799015150a10342ef8ca50a4209b4442482b955e25bc4dd8aab156e29cc77984f51b22406c62f8ff31f7e1c6e2ef87d31072181439190f303624d9a2fbc9e7162a2b9457b8b39203e13d46c88fbf0bbe1f4c29087230362049465444f189021bac38086ff0df61b044fc956d170a005c9e18019248234ac01b802309ea364407885df01f2406c3e987d51f7e3f6a274c6fb0dd64bac38086ff0d8204f456e8aef161a2c9c50c8cfb0bbe0bcc4fc87fd15662cac6c686a9201a3fcc391898b1436227c4848b2b15024aac1a990cf0f361eb426f851b0f2613c414d8f0703660f92090c13d0dfe1bac27487f1024235ac3948b3d0df604ec5948ab90bee2a1a31bc3090f2517de1a98ae315ea289c4f18997163e1d0c41f893921821e6c4d081830eb608c4ab2451f97e61daa090c82b09aa04f437f86eb09d21fc409d85f7100a1bec97587010d8218dc6c08dcb0242147c5c291d5002e4f0c00c9241142a39d41808929120600dc27a8d9107720d4c4228373016e36348908c6b0a363fcc77982d90e363d94684451f8eee19cc179851f12ee281c55f8ad515b229dc55483b908060d4c67b8dd51b1a3c1463583730d52) (ReplayFast.packedGroup 6 0x39c411188450939216654489691545004e0f383ad002520ae7a3950b1ce916be6b887cd0a6a1e243cf8af71512293c5518abb27d20f6c5c140af98ba2cf2049c09324d2024c5988b3d163e35ac2388745144e19cc3d340938e021bfc09085110ce602bc3e580932ada2e1400b80190aa6008c4a8958d2b064e642eb8a2917322612049c0af1ad2048497d87c30dfe217c3e586fb0d82144433980930d6e17ec41584d50c1a02cc2669585127216ba415c69d1ad24bec36085110ce64e3c2d786471c4a2d144c0886909d61d6c994854700a64c7a049c0af062a048442f87cb0e021bec36085110ce6024c60685af1c4a037c0d784d5250205cc06793911055024e0578d6902421f0c3e587010dfe1bec36085110ce6024c26a84e309ce4a04059809710b216bc72e86471c4a01dc26680532965216697e8401242a4bec3ac92a308ae2c6c9808b1c812702bc09087cb0df61b042888673012616bc3238e250c3e4d1c83385830a1516be6b4811927b616242fc876709761374482842b094a16bc4c244a5a5f61e049ee9592812702bc6b4831502421c0437f8df310be1f2c37d83ff07ee1a4420084a50c8e389471089810c3e4ecc04980971752134a049d2fb004239c429682230ba625a454e8093153d129618a885f07ee10041ff81750d2235a497d87010dfe37cc3e586fb0d8219cc9e98457055a1d9c27584d3012e39c4111949912d21d6c9e28a98855b2c649fe87a7165502be05792fb0f861bfc35b85fb0d1a1a7438086fb0d82048428882ad002e56144a785110232191c71280df094a040406842ad815e1a7438086ff055a55b400c8553269a3d1a156c0af25f61f0c37f86b70bf61a7437d86c1024214441568859129f135430680b31ad204648aa89399c4a2d1402992b31a42566242cd2fb0d3a1b04288860f10b211d4431887d1ad204645a28e211d1242cc12d8e8690b314442528e2502334bec4218abb15120d4c08c44a5a5f621645a284a500a6151c275898110d3210ca6544a5a5f64acc68184a490b335c497d8511108604623bfc843094b1c6cacc42ad88e20ab443140af8e021bfc37d86c10242144405784a52ada2e1400b8019248247542a9802312a2240c01b8e2f0f3a1d1469d87591c4614dc26e89051cea1d14ab18eb08b07134473145378b12160c38e44a5815e1c0437d86c10242144429b80b50efe13549c9928102e6033c4159391094a11d493844a59c4a35c46b484a490574bec95992fb254641e494f477f8a6e02d400f92fb015e1bec36081210a2206bc7128d691cc6129441e8d7108ea17e4431887d0efe1e8411f825b0ed241e476647a182420e7c1f08a0d027a419c34c477f95761cd67588a888e372ccc3a28b20894b4f6c25285890b064ca4388c71d162914de05792a10a6d17f68598e852ae514de97d80af0df614dc72385fd08ea0e7c11f825b1ad24accacc85f920f21c4454145fd8df614dc71280af25f61b0409085111ae235a49ed802d107e12fc9e9811926524c4498186a9094a1374302890b15e229e45768caf083a01a208ccd69107e2ccc59c8b1515ee046430285dd094917e66e28b2a8a6f02bc37f86fb024219b430f934720ce19b429b857709a2142a29bd0670cda159c296ce630a1715142a380530ee5129697d93db005a20fc25f93d309ba241448482d326524c4498186ab113e103420d8a7285a712744f38b2124be2a2209ec77300aa1522057c7010dfe02bcab68b85002e00642a9802312a21e7469d8e530e021bfc00c80172ada25443a289290242144473a8caf02923d1a08ccb3916562c843e6958c815f04f423880af242a0396725946e815f11c4431813d0e021bec090807b09ce039434c8567015e3dbc1ff8401093e0adc1888097035e115c1cb811916ae0b4a22bca83150a377c54442d3a7d20dcc1a89311154506be06f866d0c3d0396238813d00f6434409084e710c635a497d87c30e021bfc37d86c10d2205f407284d31ede025c20083f328b247fc95995991bbe51c2072c4e70b46174c2bc80791ad24bec275852d210e14ac30f80e505a62d1471089812166115c1fb849f035e0eac959809314cd115e97d831106120a4c9598cff14cd0b4e6b482d324564ecc073823f0c661dac57742d3a7a604742408d6925f606bc1fb829b06220c2414992b32b324cdc4068e7d0e461c7476686330322302c0d890f31d5106be24f84a5199904f6238887d10c504860d7813d08ae1fc40909116835f06bc09e812108ae2cf43f882d30a161e842ff450b835e04f409084570fe20b4c06b850b0d72480435b89a113621dfca60450b835e04f40908457167a1fc41698ab901ae2da4a60893924862a1a23dc4670ffa219a22bc1af166e0b4c55c8b1f167a43ac543415d8ffa057491a42d3835e04f44fc82bf286653020d7c121027a06bc86f8121035e04f43588b690d2615ac2fc8bc705a6070c39c8647183e25948c48179012a082ca19809b1af221c472f82c7039a06b40ad870f0eee2134339886b0f9611ec6e284df08ae44dc6e74457a6960d4c69290cf26fa4bb4a07858d05fe2394a0f88fd168e0ee422b44df8a162aa223dcedb16550b4e0d786b1027a2da4169847b0ffa147a23dc121035e1ac43498bc705a604f48c4856b02b62da4430886b10e210c409c8be30af614dc7a342d38ee2)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ff4309861d13d21a44068811902020b143b993ce82331354642861309ce17ec3608d711cce047408c8b21163a261c50b8b0b14fe2ac45a2937b0816433c6c683730f6a1ecc75c411989aa17e43a18cdd02320c26029915485e335c41c58e37154504664c8875d02324c7c11782bf8f5a2a1208cca6d0f5a29a2070c1210122139c27184d50126038415f86170c2618740ae86930d2e34140d69433012a124c5be81c30396035c64282b310d6219431f87cb0f1621f426682f100aa4f9411f825902310bc60a98d7f0bae0e8424f84a705e2088c2fc8fcd230a2e8c759944c857f0afc1844493a81a539a1f8cd53019a39bc1178a55146642ac52c4281819a264413640e18242024427184d501261bec37f87010c2e184c1f8849305021ff414280e10ee6015426644938126024426a812109c60fc430e86130e021bfc37d8493099a010400c82b90ffa1e4c3cd85f913221d7a249c4e709c602cc3b987c905da01dc9fd90bb27210b4e38086ff05a600621f8c7010dfe27e4a2791c314322f047a3426daaa62b2209ed5951575032e5908c051655024604980cb01221adc9008121027a183c30d826d003e125406b83f10ff617ec00b85452372143a1f8c093246a21ac2498469002d09b604980cb0122183c09e86b70d3a048413680d7061217ec2a284eb0a1623fca43801907e2125a285c0910c1e024c06586b7027a09b406b8121061217ec2a284eb24021a74287936f07e31f2c1f84495857e50cc00b43f18bf21d9c3a18b1d156238a4590433595ee293c5448aa3077e5202184c09d0ae245c2136c09302420afca2794330a1504f60ae8092821b026c4fc817e8123032c34b809302ba02440bc849481230484065869701223eb430f865f0126057434990670ad646245b4810d01ae143c2a4813d008200640d6816f039a01f4435823705661f2c110823f04b24fac08ccd710bf21db46a4803f16422c744c38a1716162ac45228a9915da09b480c410d81961a5c049815d23122da40bd944f0219024609086970d26419c049856b23122da433681af0c3e0244071944f1bae18fc06b850f0a89032e065811901260a04169c7fd13b90a265a78b49150d0a0638086ff0a3d032e08c87010dfe147c09080930df6046416987010dfe1ff40658289003a007c731828108ea3ed4162887d027a1e842cd827285031bec73392ad05010b1612d8fb507c221f2140ce73016a024c3fe86fb1c4a1c0436081210a22399c0688691139a4f844f48799085a1e6c2bc83130612482c43e84ad07420a045438ab9219e2cf2140cd711a6a500c9e9833505020b1406c83f12606433c55b8ab1094b1d0c8348bdf029226421f8cb3913ce2c8457b889d13222e741148b6e866b35c454289b314fa28d45398a8914f229c480c8b83088e09b2162c37305020b141ba82d7066a433c20e89bb15562ac46338e1f005e325a19ac9e716422aec57b8991005e10245b74289850a397407086990ee6015483385830a910a1603c807713d21f242b9921e81c3397434c85730ad6025c03e823704ae50a2065c0930ffa1bec090811905a61c0437f80d30c2a4d1c2b9856b20ce160c2a38545027a0a2414294290196025c10080e100fa0cd4218813908ce4e0c5a7834fa7025572169c66d0c3e4d1c2b990670a590b1655190cf15190a0652790cf1471080623a9260828f4fa47528a34802735c45a4801320c645dc96741198e021bfc04989f9289e55b400b810d970a008c4948093289e2f4c04989f91e8e2864090851123860a049cf874317be41a40a4401394fa28d45388a79002629d2049c12101261ac43758669178e1a4c3e1810d09ce359c059809d013e17a42e287370e7215344388199040201f4029834f27b20464162817e823335a497d87c307ea0fc4178936104461d6a086c0930dd61ac40908bc70cd2187c66f812101261ac437586690d26187c5e38fad021a05ec2ec92fb10be20ac6d191e4821b17a42e28739028e151a066d557158d024e16992a105a649a42d7869d05a6024c09085110ce6035c06690670d1e05a42a286470cbe1dfc08c87cb021905a62e284d1232103366b485af25f61ae434e82d30126048428886730d36269c4348179019a05a408687cb0c1e18fc08c8e25168a38849c885fc823335a408c93db094a43fc5cc8a2882d31444308939102d121a616980930d3626d48b8477f8a2219b40b4d32902d1184697d877e8b5f0b4c934812101261a5c349855105a614446b489b525ea187c336865f094a1f2c6b484a51d9a17e497d810d02d2433c9888ab50b5e2ada2ebc3d11c2d14fe5af85d700fa14fc0b7801a8baf01e42b3809502fd142e00d8090893b048432f866d003a1842169c09321ba024c090849d24021adc30b8d6505a611bc9c3886510fa4854072906f0ffe0ac45af42d38242127497d869d0a220b4c421816885a70484049849d0c1e185c6b2850b10d21ffa0b4d2fb16662ce44cd8a2b13ce2c545908a89149e2cac55187cd27d219646a4880d190e093c2eb85dd299612ec26e8905121a0b4c45384fd0c0a03540b4450b8b9a170c285485f96722cac59987cd25f6217c2e9880c90d3048424e869d0d6e19b404f85fb25f6210c42fcd6925f6566459589b9299512760498693170e359497d85c90ffe3dc48f28865080221f490a8567012e) (ReplayFast.packedGroup 6 0x185c05740e580a60a4a022c0910dfe1c0402280170ff232cc04886ff0e02011400b8121015e4a040b980e5019e056c790934709aa1fe437d908f055a0aac0ae42ad89ce01f419c898d272214f429c88311ad21e6c086ccf72b3102be04886ff0e02011400b87f91966024437f8701008a005c086801f2b0a1a7437d86c10242183c1568e250276398c2a285d3015d0ab6022810d0c1e1bfc3808017003e5614048869d0df6048409d8e630a9606be029930c821b024437f8701008a005c3fc8cb30dfe0114380801701ca04840d780910ff2007c00e86fb021a11d41558a0d0d3215dc03d85f10276398c161854901ae0152155c4750559043637f80450e02005c0728121035e1bec6b8810d050b2a1c55c8af5159e2a845268b4f1925043637f80450e02005c08680e5803e0244090817d22b211c41fc85770be216549cd89d8815f4e1438840458e021bfc02284d52686048402284e301221bec3fc8097015e1a7435c92010d1a186419c82ab01c20a14072886f08ce47fc09d8d69105e1e6c421959881cb423c07283d5261a0ce43b78257046e0a42142c4712681038623a825d063902be04887f919660114940815b0242138c04b84d50df602bc72380e102ba098623a93de82bb35c480e93ff270a03344c88e59274a210474040e1a5021bec10580910ff2135438086ff0ce611c497e8175056e100421794d7058e08fc12e8257258603845988c8b163d038696183c11ad20a14a3880e100523964ad0803f25a22e3c0ae8b0b14fe2bb4a97858d2ad502be022928102b6048427180970122135438086fb015e4e4cac88e5d00ee066407283a504ba08f4110829b25a2098496c8a7f26fa2ac2130d2c1164103963368e410167054c4c6805307a502be090866d01221fe438086ff0df611c497e8175056e51ac217908f29ae02cc19c825d04ae20c41e985391999011638086ff0df61b040488121008a35acab68b851e8e00644a88e2f0aa60064a1580471cea1d143d190b3126e1dbc2a485d3108a100418084150e4628540ec886f068e3192022c0910ff232cc0908091008a04ec37d92010d721a74380867301ca098459880af163d098619c869d0ff220149868261074a391c10042618d3a4c3417986c10a220b1471283d504c208fc0a68497a70a10c49c143a5879e014ca5542c58cda423c720861b05674e441e9815281cb5614022c0910ff232cc048813b01ca01140868a870dca2ae2022c09108521fe437d812108ea218c0228e47055b08044be40458cda187c9a380e32766160c12e804504b6151411c8567104a3d5c03e410d812204ec37d82f30d82201409085110ce635c45a4810d1c4a0f54066801301a6187c130823f055a3e8c98692d919ee3bec3ab884106e10ab63fc833d052e05342a0885d1ae909866b48d71107e004c05e93d3019a2d24a018335270a4ffc77d953918021da47bb85b7240606547b4888d171a27f20a6c29112aa0c7208cc33d00ee42244188541291e095c14b410d8cda187c06993470b06152c0298c1681cb50740488121021a187c09d86fb0cda391c32384710ff21b040728e4520fa0ffc20089d9056e2554188940b073e174c2a083d527ae51c408c8b0b148a31bc563411999160462072c6fb0242043430f866d1c8e11c438086ff01ca4e544be40e582ea048404886ff0e02043430f8d690df619b432384710ff20bcc360867327a6039404b92fd056e100421794d7058e08fc12b8335050a4ffcac394710ed20654ad087dd0f4e1ea473c94c514fe2bb488c8ac681cb048433683d50d2235a4048813b08e21fe438086ff0a2219cc01084b909a613ac2958533055a09840708fbd01ca168c0a6879b16424c24ad040e582ea039403e83f327990ab6a87948e821b04347d68f331c89043623880e3021a41fc722410d81c6185406984710e021bfc37d8091024219cc09d941d021a025c73192fd0a961004a4c805328b20a166b48b4928e2070c0ae87a702334c7c42c410da83a1a4401084b909a613ac6b484710e021bfc3398119021a4eca08cc4eb1ad21bec34880e30c2a034c38093d508e202443fc86ff02421444339811904c20f4c0708ccd1f7a14bc0e1814d01ca01f41f9948c829b2d240ae8d690af2168c3cd814d2b31070ea9793f6829b35a495890510eb644f426e86ab121205320aec9f7207227ca0a6c7a7113e2a0c1158a66823335a4048813b0df6038c30a84710e021bfc0908673067a014c8aa85f101ca5264149810d847e03863b58a1b0559035e19e9318812755ec56740918126024437586b10d2615ac5e3815b16d2035c0b9910902f24e5c3fe82c510d610c42338be30271035e04980910dd62f1c09086b116d24624070866901ae135468294331cbe02545be81c303960acc39c873b179a32142e9853910e21874435898d0f9604341eb839902323e8a086d3e5047e09642fc8d490199035e04980910dd62f1c09086b116d2462407086690c3e034c7d6810d286607d477881cd03961ce44358bcd0ba6035c3e5850f0a96014c0a683991f460e9408cc9c51bb62662086ce75217653047a38019253a00c402080470a9655f43b98c411429038604d87fd050a0432048c0910126038408c861702ba2da49d08696858b384c9f994e68233038405a81210122139c04986fb0dfe1c042fd801713f2)) (q (ReplayFast.packedGroup 6 0x1fc408c8fb5040e3e84218830d06264e0c41789a102721e645a786910356034c1a74013815e024438086ff008a1fc442e80132ada39d4500801721763d1c00c91d5142a00c438a839f1e75004e0488121008a4d7c009814d93420c3a009c701008a046410380910fe2044c42e80af08521bec09d813d022a0aac6b8828507aa3894214801301a606ac348879927c20c443cd814d02bb33dc7d1413d82e63e5208cc091024219b430f80e313424fcca284113904e18da057c7010dfe1bec3608121012204ec022872913f2513c24a956d170a2854a158e2f008e15242a585d30cda31bc4a54093826a27ba022c0450242024409d80af09ce024c08986170d25044e4378e571ace17ac622882d068a1f1a049c121015e139c27180450122024c9c981131cae1fe43fb86930d36269c668869d0d724e5c98681191e7a452408b813d04b20e7a08bc0531319044e0498121015e139c0488045100a1444089869d0d7248041638117027a41344358f3d041232b49338e250515045e05781130c1a1ae434e809327260484271804510d63cf41028117035e0e4208bd04f2ae205fa089c0af0126024409084e309aa011409d86930d2e359c2e2815b013e17ac9338113141a045c9ec843120f605e40ae8077211205cc4188099063e0d2412c839b074243c45418e5914fd0576218815b09ce01f4309813904fe153208bc121008a02bc3498d6724ce1a5c0ad809309aa0572089c121008a02bc3498d67012217ac34b815b0b8a024c26a813b0cda153402993d9086204e4977907a8127048405784e3008a02440498e570ff21fdc34d81d702f63b7a049c121015e139c26a8091008a04ec91880930d3a1ae4900861907a6045c0bf82b31c4a21ac21881130ce1045e91880910242045c23890bb24ce4a4c08d950119f9045e91893871b5e046a049c0452462048405784d5012204ec34986971ace17140bd81750bd6499c94980931c4a4f642188113150e2bd45268aa1169e0cd2089cd69169254cc9b593a51cb21d74541919d06d64272049c66d02fe153406980532586044c5438aa106a2024a089d2d9038502be0228091015e045c089886f04f21fdc15886b90d6e42bc65642b181221fdc34b90f5039a164a13cc09110de218208cd5971959044e08c811324020b1c35b86b90d3a045c0578045012220140908511027a09e443587f7195a0ac432f8dd285633894104828b82f2328c9c2899b1456279c58a8b2115762bdc5448ad1165633b41df84352a9e1b2c6388d2884f3045c089869d0232125a104d35d167905e665193851f8104f6022813c8233048433681130d6e1ae434e8117015e0114048813b02323c0c0bc8cad08ee21ac432881d06124c320bcc5eb035e153a08cc1210cda044c35b86b90d3a045c0578045012204ec08c87f7261a32b416280530a9e20744328ef9038e186c4c641198242044c34e8117015e0114048813b02324c341628179039a05a60b4869a82f30114435411988f221aa089c117012210a40578045024204ec349869702263eb430f865f141a046410487f70b2605e40e68865073e0e6440a881f07ae096413c89790a7d082608c80450d2e0484048813b022e1a4c0898fad0c3e197c506815b015e21ac21884770272529410493970bd6158c2e2807d0a9209fe02a83431cc9082603c8077211215dc2f585c510621524145834904fe0e6a08cc121008a1a5c048813b022e1a4c0898fad0c3e197c0ad80af212621ac3e58d71203a0334a649388822719b430f811301c64bd46eb81cd0c7e2194435881d22d5045e0228091180602bc02280910276046410486b924022f5415982c305621fdc08b83c085630484048813b008a08249008bd50586046415980af07a60ac2161c091024212741f842b187aa480435c869d02760f042f582b1068620c43cd946b05da0b8c1fb8291027208fc1ca42b180aa1524280804705620ab4ac3840123620fdc21892a6841302bc02286930d2e2e1c0bd82090b920f02104c121012204ec02280af0586197c34b817502f62e1c34981190a2248c443583c1086204e41fa85eb0ac62d9c2e28b4f00fa1524163805506864f94418823f0f360e541048af5149a2a8419ac3511705082670c8209066a302c35586a927fe30044c884bb09ba242c86c8068872b0e54a488b3c872b0cd41ca94a6823301140908091027619b41f8811902f611cc1e9869b10ca05a440e854487e3075c0be81130d3504660228091024204ec057866d058648045ea86b90d3a04621e9c47310d504663368205078217ac2a780530232499c1e980d30236054a08cc119038644f45cf8a888783006c76f42c38d261a5c5c3817b294a044c00c8577008e50ac2f88e42822717aca7240af81220114090809f01361fe462380af0d3a1ae4161904d0226007c3c7919125ea05fc09ec13d0567048432f947a82ff081433682b282270484048813b0ff202bc04d8045058645c435c817f02d2413434e8c47261a0b140898bbd027b328c9c2813c858b19b45b942c38122011440c4119950e2cf4abf8395159d02be0228091188e1fe404d809f024204ec349869710d610c4186813908ea11c497a861f0cda197c9c183d5015e046478d817f0a82007c4ca8830815f2d3c057930c855b55fc2e840af9ad204349b888410f460fc45584045808a) (ReplayFast.packedGroup 6 0x135400d8019002e39d430a94bf0ede24ec8f0955e8c2b006400d8017008e42ec61e460da982006400d8017008e42ec30693c3297e196c308cc3d12951836a6086470032006c00b8047008242ec2a685f5174e38ba2fec7db143117ee00d8019002e21545fc86c10bf352e492045d99de636348078f431f62229a2e8c7d1143116be07b8b8b0eda1dac3ea8f1e8b3b1aec6dd45598ab21f743c0459386a220fc2a183870c12181c82d458380262a545618b03160215ee3f891108acf283c0098a2e8ac71b343618aa500262a522a0c0770d7d14fe5628a97148642ac557453995a214e4551453d95d62bdc3508ae88a732d0495f8c2a8a672a3c8988aa28a5f39e4551452d9d2a4d541c6452b9cc22d0228fcafd160e1e8c580450b952a10fc56144f18de21cda264c25b07c1127683e8fd907f1125e3d78ce0892b1e6c4c8447989de13cc5ad44758d4650da1fac4bb09f909a65ce880f10f60b441348e4c87e33c041cd83990de61bbc50243d58ea620fa1e9c97529990f060e98394875b267449d80231c5a340a0a6c3d100a6053414b43958e0e004c385439183f222a21a7c01300290ce619d94a8866b2c0c58890d315e50c5e9e88af8815b0efc1ab80ac861f45e41148caf0e8a31746458f7706d2107441f889f1e223da2178c5c30b9e1cfa0a1c48102850b8e55690cf14f50b4e3008f8c85872614152878685730eb452642b3803644ca158c167281d0aae3fe904c85171ea43d5889e850b11bc43242818036005c00c895084ff409c68b4279a6a62f9a136c80d1fee409a10ec1f3202d081e1a38ea683af05ec8c841c3820e435a0d7c0172a6105fe0b3820f07d505e6435913910c904663ea811882bb0d6444d414d9d4e086c132413d95260ea453c4121953e0ea45424113913e319c443811301ee3f9a066cacb0e96033208cc24f1a91044e4538b7101ee1322086c6cf21c100ee01d8d62819f12bc25a921505de068c21640cd954e3ac453a40b388063c9a057c605107a0ebc4a2929881231d147584045961e2c2c53e902114c1004e090809100261bac43695208027024402287f10276033c35c92011342004c43780e08027033c9008091008a1fc435c89a11e6e4dbc34e80af00260484066810d012a21ac21881c708ee4604acd866d01be02ca086c0450242024409d8013015e033c06687f124021ae44d0810d1e6e1a74890410d8bd615c445840cf808a2da4057801301221fc42ff8e751e8e1a5c0ad80cf23aa358497640cf808a004c066c4f1012102be0908091008a4d7c05786b9029902be02289f90136004c34b918901221fc482681210276311c04f8d71015e13540868b49019a197c31e8daf0c7e14942188317061a04e407380cf1062025c3cd9429197e088c7e690cf07122a32086c0130d2e01148c480910fe227e404d809f02424d7c5438ab9167a433c3cd857a819b048405784d50122004c34b804523121fc4826813b188e27e404d809f26be184c0a6857b10c221ac03b81730f36209418b8097242e50a411e8053050102be02289f90136004c34b92f5231202443f8904d188e027c090935f0232187c32f857b10d61e6c21881392706433c5a7955c8027011437d86ff0e02004c057956d2482398c06640e1868a20ba066c091015e1fc473a80912222429c09d8a1910de033426a85530e8626443ae879b045e4494aaf40cd803250ac090854b0cda252c8e98862815f02444378f72802701140488013015e480434588c08027048400984e309aa1c0437f86fb0d8235ac73a8017170a3d1c00c92411432154c0188e2f120600dc494874313221d743db87b9045251f441f40af812202bc21481210026135437d86c1027601149af87f101c23ed46b88113019a038c4318431061a0c4c92388350f321e6c2e98691035607640868ab9167a1c54567410d821a2d144c88980821b34d44c887231615033604880450fe204849af813b01c2044c7da80af0852004c27187010df6081c1ea813d012e1d943cd80cd04da1d0c0868d75067a095c29c82968227268403e8339105d038604880af0852048400984e30e021bfc022935f0fe218740a680e1040e04f40d580970d220ae43cc40e181220114090935f002602bc27187010dfe1fc40708a8715722cf4567835302261d942bd80971412039c0808b4f19222a82089c79b231d0386048804502424d7c0a680770fe2044c009861d015e10a427187010dfe1bec360813b01c21d94418857b0f26025c11d85d30a7206ac5048e3903b2039c080829316920bc47de8e6f027f192c39140e181220114090935f029a01dc3f881130026187442e80af085204ec3cd80e1003a05cc09e80d104761a64073813f028204043c6829916920c7411f82f081c3048427180910e021bfc3f8809705721674070815c815f048400984e309aa1c0437f86fb0d82024402287770ce61ca44fc944f092a470c4a68e2f1a562e147a3924114322854481803712521d0c0188b47082a26441b989690f6e1ee47f88f6d0452319c2158b71192e13e499140138e021bfc048813b008a1fc405780130d724804169868b13424dbc46087951ad628047a3942b043a0b741498c68802702bc04887010dfe01143f8801302f255b473a80171e8e00648ea8a150062218c218871482f3004c04880af08521c0437d813b008a))) (q (q (ReplayFast.packedGroup 6 0x227c11280d510b5128600d8017003224c46928e74888b004c5088b8506022eea206c01b002e006449894c10c1a004c50880232abe011c4948903006e42ec1d882491d2a111c22284a124822f345d39091170a38b49e186c11776103485a44a18762092474a8445088e0d645d594f913d906be12483b10ed220ec1c58387037a1d343b690051a6e03c407b8d1b16e240bc7c2414f87420ec433889ac8047154c0d7814f2492004c5088023142a530400d8019002e3d1c73a8929120600dc1dc8031112e315c20a8b612a761a941b8902d113e10f61148f11107d06bea608f47029e492421e92410026008c50a80190036005c02390bb179a30f45c28e2d035e252c3608cec887b006c00c8017133a053c9248013142218042188023142a099ca60801b0032005c01b90bb140210f44988f3b080a463c1ce8e7507420f3c7bd803112960b6441f8f7910fe286221ec023142a053c9248d2b087610f40118a152982053c9248d2b075e18340098a110032006c00b8929006e28645d588a7094112ae34385811085128600b80190036008c50a814f2492004c5088e7505bf24a44818c57006210545b086a70d4a0dc416c8c66829f008c50a801b0032005c85d8a01029e0b7a1bfc6010dae3a7c31684c30abd0b7e00d8019002e00dc48189292982008c50a8f471cea0b4e1dc8f9c829f10c421f94ba804b008c2558a150036006400b90bb140230ac42a8cd51359008ea60801b0032005c73a802307520b7c4d640239cea0dfc5c280232492006c00c80171252240c01b8025125a0b7c8538351029e439416989310942108c90a84011e8e15e41b888451bee1e6c16c8c670ba20a043f1885310a2113c36888a68ba348042b589af0d321b041f988510f961e52250ce75029e12841bf8b850046492442884ab8d821b340d792408943008c92484a10bfa0a02250c37f170a008c92482df214e0d446f8801b002e006401282d3126224b487289290082240c01b8a01094210c425582b3068e286400a8f470fca0a4c6fb88a704460dc420d87c518cd12ae01185d1249112865c1924110aa1b040d742d386a2439400d8019002e24a401b8b651daa11246388e951be22f845ac88c511ca28640db9169049a0fb46ca82cd054d053e73a82df214e0d4400b80190036010485d8a0112960b4c1e8840106e20dcc11180d3051e12840a742df86fe2e1401192490036006400b82df284d0b4e00c801b002e26741bf8b850046492416982df886217ea169c02324920dfc5c28e750036006400b8929006e509c8538351208e0b4c498830109562d942248c3506e602e489742d392960f4400d8019002e010450083f705a60b041a082df051d0b4e1fb8e750032006c00b837f004a24b415a82d3135d12ae00d8019002e24c41808d9485a7252c00c801b002e011c85d8c3d072900961bf8b850046492430684810036006400b80370ce61b1c5e7870910a210c41839427214e0d448238025133a1b1c3508df702973ce4654871e804b530400c801b002e0b4c2fc40239432052c01193c32176280401290a7002628441bf8b852982006400d8017008e1bec85d866d0bad052e01193c32176280401290a7002628441bf8b8504ce5304306801b0032005c4948041120600dc375894b07a239d401883a90c6e034c0a5837506e62d0c11182d724820e54147927b21a62eac24c84ab09f203dc5c5886710fe327231bc0230c6e4f0a375d0a7002628445c294c10032006c00b804721761baa37dc94b0dd70b4c5d392408c6f42ec1bf81f92721008e0098a1106fe2e1400c801b002e011c85d8071248218440098a1106fe2e1403892410036006400b81af0d8218dc0118f150dcb38b44ce4637802628441bf8b8500e249040d786c12176280401290a70c1a006c00c8017120600dc1a3863705024c6c7a386a11b82211c38f82db0d1f077485a463790de004c5088b850c1a1fc47a386a11b821c743cd8ef686ff0dfc920865d06fe18dc920468d8bea1dbc2a645af9756180462f84f51a661b642d7437f9cea286400d8019002e24ec3a1837f2492004c5088601006220fa1bfd4c10c1a006c00c80170082280434793c314320dfc27a83470d1a0a5c1e583d11cea429c4a580f10a86367442786328d1b1a3c9e18a190c1a0d3c346468f8032006c00b804700820dfc2fa876f0cd215321bfca190036006400b802306fe0a043e8801b0032005c69c88530d821b5c218892d284e429c5b2868e86ff006c00c80170e9632dc6508bf122d21894218883f284e0dfc8534691868e1dbc5bf468fa12e24c2346d10514211a2e1c5838d06ba0d6ca1f467188ca0e7231bc0192665186607181fb02a118562f78e428c1b006400b801b0c8e2d0ca6086150032005c00d8647008242ec92094bf1c5e194c4a58e750c1a18640ff955f02ae26341e680d3214e0d441ba822f0aa5183650a80190036005c306802312762d8c7a346158c2a28541dc8e748c2b191c00c801b002e011c85d8615126e190430cc6470036006400b80412176490471786531882252a30ac3a10c8e006400d8017008e010485d83c71296055c32081ff1c5d183630694c10c8e006c00c80170c2a2d0c71746158c8e006400d8017008e010430a8617168652fa30bc5f50a8d185632380190036005c30a894b0ca62d0c92046159432) (ReplayFast.packedGroup 6 0xe722edc2e714c2004c5378e991d36294c07f8a5708b20e841df8a331dda297436686730bb6240c385924d02ea1e9c4628a67002629bc6988a648f4f11644f989a114da299c53187450f4d1c2e48182e700263a6474d8a5301fe295c22c83a1077e28cc7768401242a29b43858844894720c4251882c8e171c2c2b5891a8e171e6c00986930d323edc38585cf07e61e5448dca670f46298a481c2e700263a6c07f8a5712061adc90a49038d6e3a6c74c82e714a6004c07f8a5708b249340ba85db0d3a298453783a1077e28cc7768a5d0d9a192c03e8345095a076438f419f8b4201ac0cf48c59b6a42c4a3a45db85ce29841d08e991d36294c1df8a330bb6004c53788c51dda297436689c114d1176e52988c51dda298452f8a5d0d86192c52988c50bb629b247fc81f10c5176e350871f108e34940ec84010696295a173ca531d360e8474c83bf05ce29b44398a6910e229bc2ed8a57118a28cc0ff834b0802108c2128d7f24560e5c08088ff0302240c6ef8a6692074d649a78397002e37cc80848ff87fe087c458c31104bd0d2e25693b706960e5a173ca3303fe294c45888c5096a12c4173834b072e2316232845914de176c52b48b1946607fc43f88b10cd6477c1a284b7096a01ac23180170bda518439f48b183fe21fc4588017020a19ac0ff906b246522c60ff85ed0cd61d0243fc33f2505217e6218ef110bd21a63a7883f042e1daa42fc6f5002d216e7cf8fb51ade005a42cca791d461b34415c01315150d261a488308def1bd437b481f8b9e0e5237bc6f7002d20662e581d3002d20561e792568f9323ac68540dd826a04dc05b80dc8f8b1fcc3fa80168b531f4c2d4880c89b3220c26c8b768f431e4c2e487968f1f1e4c3cc85950ae91e3631686310d8638ca3c5c3cb17f911f6235912c84d322743d8826887fb2b845728adb20ba2b720e6c3fd07ee073423e477faa9645523bdc7d112e1169e9a4871d02ca169c48d475f88e611c400b47058e0a005a0cfc3f929d6067c03e44e18da61382394d189170e025238ac51d108a211c64687b924351c4615e83fc8e0f1f9c22588528e0321cc85146ff8e9a3bf200ac46908ce005237dc4e30a891bae525865315e51b9681a8af5149a1944571409988ba005a04bcb3f15ea3ba45824095812a026404b801682df05bc34c468d8f7e17cc416467192aa0a4a32bd21508ba12ca31bc1ff0cde175a315ca711a1e294a308cb59111e2ddc4a487b70a3a1fa442185851a2d17f697b93068bf7004c57445f990a22cfa2ecc6531a21174655583591525154e43686f110cd128633780530d1911161148009005e0dc40c98eb8881b2b4c0098ac2875b014c7808109199e072482a43018ef61a02159c851060e2152140c3d117b109e6325871e808f005c37a8f82806f32f4576402383ce195c392401b8de209e200bc017143100661ba837103260b6c87d40178036006400b90bb1402011c4d68cd500624924a6080232abe005450a83c30036006400b80371252240cab08e74829f012ca794047a982008caaf8015142a0f0c01892490032006c00b80471252240c01b90bb049210fc907838d217a20ec1ae8c2b05be214c3b586c10c5606fc3f3924116b2190c44184ef0cbe4f0a00ac017003600644ce814f002a0d4473a4015a982008caaf80312492053c12482df0762005400d8019002e24a44818037107e4d6c823874f0e9a113c14088ab0566221a16fcc090fca16d43b642b3a482008caaf94c10036005c00c824907620e2c02390bb01d21842140d04721163d4c455422590760d541ab888719f222ac3f38768829f006c00b8019135a0054a6080232abe00c49248929120642ec5008e75077a089441d814f12620c049d580591ec23df2112ceb11262053e22c839e808320f441c8cdb109e4d6a00ac8390046557c01892490036006400b8929120608949208f530c0a180c00a86e10c4a50f200ac031002e006400d82252482180449680150c061814a6092490046557c7a9814f050220e402389290082240c69c885505660b7c9e1935f075a2e142068ded1bde24c47f789ac881b006c00c80170082011c01882252482180449680152982492469c82b3120624a4011955f10723d4c302860310aa0b7c9e183ad10a21f9c2408037011a22ac67c8901110e1034336894b078e4ef407f8452881b011c020854b09aa24ec1138bb6875b19a484042df89ea36443b581bd19f10896a60803124921834011955f0902006400d8017008e24a4481803721762d0c5d38c3d297219749e1894b0d822e1402583c710a221543f38f810bb23d342a9414f8062492400c801b002e011c85d8d3117e21b043129241174e4242018d0bb0036006400b8013142224ec018860124822f345c282251e8e0eb468a814f19e60a02112d0bb00262844a60801b0032005c018860124822f345c28047174e42443608c3d129628543728cec8063006c00c801712761d0c41f80311ce9053e0098a110036006400b90bb081a26b42228bcd2482180425086a5029e006c00b80191262285420294c10046557c1e18013142224a448180371cea3dec01882df1dd608945d7883f11c61d3475d940e829f004c50884a10d4e1a9400d8017003224c4a6080232abe24a44818037217628040a786711cea0c041e680311dd62e8c1b9894b107e)) (q (ReplayFast.packedGroup 6 0x2af47a5863d0c7e13ac2818111021e475412e8bf1156a50a43e2822324e61e6c5ce8ab089ff13fc55342738cbe2dcc378863d0c7e3be44368ab7157621c41398aa696e7197c7a88013155a2abc55d86a11562340c4238ab7281221bc00a8d151ada4f2a5b7cab9075229ca5b4c6c10e7d2d9e0de885496bf26dc366900f121e229a3b1c83b0ec60e2a5adc1ff079a12d25abc01510c92d4e3b78d74969316e417d88a6968b11941e584ae9687197439d4a3384ce29cc4ff89bb15624c9c3a1954119d21d74453858b125e25bc4ff89bb1576105462b871506f20654356495992b228623e4c1910f91286628e945494231ec4208823120e9243e2218d888bfb1f6428cc44110a513fe55d827394e62d8c558423d82762a3491c86f710ca218423b87f723a904ee09d8ab8828736ac55b413b95762abc546896f13fe26ec5398ab102761a7435086a90d562ab40098abd028619641df906916ee319c44f890f121209cc11e8aab0d9a2fe415985fd011607740778f8123361c8c3198603192e145c28c8229176e13fa2fec8fd0cb22d64229857b83ce2fba139c013157a25bc4ff89bb08623e744298855154e1b04369846108c61a4c3f191d50ae22ad211ec9ff12de2ac45398013155e19648348b7711da0efc55e89bb15664174646857b0d2608f413991d5035a023c5ac427380262af44ff89bb0b4a15c45ac8ab50da634c211ecab115661d0c5398013155e41a404f809b04e60e5c1cf823d04ce0f2c9318aa6847b1a5c6eb8077002617f411e91892852043a139cab115661d0c539825d04b6295c2fe90b30f3609ca2bdc9ff12de2ddc0098abd13761b0437c86fd10aa30245c6801716b2110c7c08aa7009646ec52b414395762abc09d86a1155a004c5588a73151a28e40a186470c964ebc55581091e0633bc559834f20ae13ac3a19123074a295c2fe90b318021e6c11f9247073d050e5468aaf157604ec3508aad00262af451c8a190d561aa45588a7312de27fc4dd8143082a21143dc82d316ee0acc2218b5918122aca0a1ca8d155e2aec09d86a1155a004c55e8a3914321aac3548ab114e625bc4ff89bb154e0f3483488550566319c2188f43072e06f411f81431dda2aaa0a1c8e3056641a43178839107a325c114821922f20aa209dcab114e62aec5578a8d12de27fc4dd8143147215ec55e813b14222aca50cc6c10d9a3c0c5554a15a29e07a2508cc570a3a37dc8348c8d1e862836369914f0e3d04ee2bd8aaf0c962aac7818cef09d604ec6bf944282774ebc557864b15562acc8918ab10e8630ec53987090c1a04ec1d28a570bfa42cc60088470f3608fca04924724d515ee5588a7318ae340c5538ab71afe0f342329111247a0e5a0a1cab114e62aec5578a8d12de27fc62e884302862ad488687b7154e211c5068a110af62af2508c659179e1b1c50482b31ab5283655d8aaf14e619644218ab118ba1eb40a189ff20d21edc4b78df716ee26ec2c18abd1e7228245ac8c8d15652826369917e875b0f3c33383ac93fb011c7da89f98dee21922c9cf490eb61d6411484d882d706ec0e0932a8087010c0b580d084d30ea42c9406780ce09a22d7c64f0b5d02be30180ae93db20ec84545a98e8616a24dac1cf136915663a5855893cf195460e49dd802647ea0c0c1d32a4505c60098ea0812b05c404a416b82d602520bbc1770129043e087809481bf037c04a417d82fa025205ac0b50129007e00f8180803b00740c04115803a045208dc01d023527463fe87fb0c192716073863e938346643e58dbf10c61bc443e49b9813e026c1ca82aa936321c47da885e935f014c5a949ad960e2c543618af6934f2c0c5848aff1b922ba24d2c1a303321c424ced53f168126664a68a70932b2c5456881e7149d26360b69462808f3ed423b804692fb466459544e19a721b4481e84e092f338d4664809482e705cc04a45a18c7e1914331850885d3168425884af034a0ba403e40f9876206bc8f88c8f01f220e441d908b1eaa37c44554977831e065c13c497595c23b4459b8b270e1e188408e8a2313be264c0388b0300262cec95d864b0e1e188462f8ff30c6620e43028c090ed64be41598b8b037a358a1f8c10907e125960b08b7892bb022404587e892b70e640ab81551312038c10242c9920a242c47188a716e201a416486c90c123eea4a8c1e50e45253e8018d670b7a014c96e494d94ea10fc5454563952e158c549447388e6005a4a5c6f110c125164d48ad09277544452849398e06473a49bc7fb0ffa005a498c23f194124b65498601152924a604e809b10052476561843915590346068809492073d3c53f48c588d212ca085cabd06a62a2a021c10b00850c2e18c830b105d22c64ff89bb01191e9e2d882a511d2247404686dd21fd1c2e4328469002d176e0ff8873096d0b9e91c885e82030b9c529810114be176c52b8a611e7e29b22edc10114be0b9c5308a53077e28cc74d8e99074211647768a5d0d8618042ed8a6d0d42211c341840102b60fea2edc3a11d32294c1df8a331d3611641738a611dda2974325810114be1e9c385821f0bb51c2e74d8e9908b204041738a53077e28cc1d0870a8f4f0c442ed470b94c2297c7768a5d0c96097c2edc39d0146039c7748a6e82030b9c52983bf14663a6c74c83a1002603fc52b84590bb600740808c0d1162) (ReplayFast.packedGroup 6 0x10745cc42699c7a0d1c4398269096612d420083a1079626ec29782e11a1a1cf2170c40106a214ac3878c33178238f42f99215156a11247b0884712d20dcc82582d9032a0b82134c4311c7a0d1c295861912b221cc6b48c330f36214c5f087cb1d9e449467387a3069e17b450f8b250a3e28cc29782691375186671e887303fe1864a928c0310520d1434e8bed181a33149e34c0d9c7a1e6c3ba8847105e200c200831b09652fb671e88730c3220a4335928f0bda1a746018345188e005c66285b48c3307fc71e88730f36186437b833f08ce0a045f646198f3638f443981ff0d8219ac2958c0d10a21f2c30c8741181f3c4c8ef46198cd621cc2f985f50bda1dd471f882f068a0cfc03e801703a61862606c52b1c7a21cc0ff86c125aa0a02601d1df10512fb69cd87f90bea1dd44174be3802e2f662f68ba897ab21b46bb8bd38dee21825d8cbc11bde2ec255acab50f462ac206cc41d01b2211c0c88c4c97831edc3d48b1a977b172c2e286928c9319246f04bb185662e62411c7a30f6e276c50f898f10462ad2383cbb10f46276c50f8b250e0e2ad25d8c9d3142e2c6455887078e0e1b8a5d6c51f1a8219745c34ba990de536a5d3c6fd0df2005a401c82f1c1e200a5d0cb190f462c925cfc34523bd0f561ad83d4970f2e1c5854b9997322c6c3dc94c697331eac3d194c4971f188436692af170f1e8c5874b858cde41aa5c1c7a30f72287c50c8b2497031b848d44b7395e21e8c5764b6996e6246c5b489ba95bf2b7c3d18ada96e729b45448b69877a55fa519c46108c6005a4ddd4a114fd256652487a31489231637b8866916322c40e5801c916350c40e5801e8bff21c462c45b583ee231227fd39b0ded137e1a191cc86df30243f2912684bb32344ac423da00e1c520f6d14f03d904ee12e896f13fe26ec55d8a7315622acc09d870f047a448c1878ab506de060c20e89a1108e1a743538aad21624544284937709be1f2c3c99297055e475437685fe86df2ae412e8aa915622acc3a1823d157a2aec2418a7320d2147409d896f13fe26ec44f8a19229e1214546836f09d613bc27a8aab0cba33bc3208a391d06039c32d8131026a035428a888707e308a43ae436f957229cc11e8abd157626ec4ff896f15662ac4834825d15521d0c2418a19090a147444f88df191a30041f8836f06aa0d5c1288887045e135c5db43f1957229cc11e8abd157626ec4ff896f15662ac4834825d15521d0c2418a19090a2a3428e905d02761c3c034892517da227c44a83a1077a0efc741804d0cd60fc4290864f15550dbe5588ab30e862ae455d823d157a20fc12e8aa9180208fc53989bb13fe25bc834848314321214546912302761c3c1878ab5035a1f1428e905d00d224945f688a311e2227c46f88b7191a13fc05e80db0cb6146c29084d70096221c19790cd10f650243cd836f12aa1e4a27fc375005e08bc128436f95522ae41b780bd01b6047473b805714ae0d1c64f448587520d4482344838fca2ee211ec13b15662ac45398abb09062a3411e8ab716c62f7c553885f264d120e0098aad02762ac45598743157229cc1a8883f0c022aac5e6865d0de2039c31e854309d610c4242413b95622acc3a18ab904ba2aa45398abb12de27fc4dd8aaf02760ea41a890c1240637dc63384ff157a004c55686a11a2a36ac6e09443156a2adc3cd848289ff3234823808f114d120e43787f110c621843c885c7002909ce21f82d284bb2acc539825d0906295c3b78ab715620d3c55684ff157a09cc5558abb0c022e0a27fc25d0ede447455d448384ba0d3c5568ab9077a120c1bd813b0e1e16d411e8abd200e13fc51987738dba352a27fcaa715762ae412e83bd0b6a2ac43a18267264e1d7426a8ce90f360d3c556848306f604ec11e8abd200e08b42fa896f13fe26ec7a69519156a19a43b98aab09fe28e402a82030c2e286428281ad23aa1f149d847738c0225c436b915b107e1f2c1ab87910aa23a7a2dac25d04ce1dca241c25d04ce1dcc55c83bd151a35c45c0824918c206f413389bb100a2ac49938743240635246008371045a09c42db8483264909765398abb15662ae4558825d0b6a1c3c5c29123100a2af4555896f13fe26ec7a98c8d16d22a9ca0483b9121e211c38a88b1111e28cc47889350a3a1ab48348a3c96d316d43348ab315621c3c5c291230bea2af44b789ff137621cc1878b73156a1f2c3e2885103ee2da25c2cab104ba2aac0098aad0c0216d4559874314e64b4c55d823d156e2e0e8868b7e90bf21c4264885e96ff1d0c41f8bdf16df0da4422423d90da08f22dac25d15562acc09d837b0b6a2af40098aad0c022ac43a18d71107d09765598273157a09742dacab1155e04ec4b789ff13762aec28e8c8d1bde023c5ac85b516ee37dc53945b5957641a4539425d956609cc55e866304ba0dec5b785b51b261b0431f80e71ae250b25bec1ff10e60a022dacabb156609cc5398ab10cc61c3c4b789ff1376448c43985f5061e2dcc55a87c503ee2ec212ecabb15662a34558874304ba12043878273157a25bc4ff89bb22463234539830f156a2dcc3e587c510a2214c3b381ad0b6a30a25b9c5f510e61a444168ec114ad13fe1e683f084bb13fc55b8ab304e62af4553896f13fe26ec12e86c10dce302442a8aad08862ac455d94090e2909763318ab304e6)))) (q (q (q (ReplayFast.packedGroup 6 0x4dc3e585b9002621bc28f8867047a005449c8b728b73078c09b85b9174203645c38bc10a561a3c887413783c61b0409b8d691742186456f8c250ece2dcc27585d48d1f32343698b991bee26ea2eac95909ff198431e41e3826e25645d086191ad238f40f184ff0baa1e8c3e587f924aa1d9c17086611a9d078e5d0861915be35a429584831742186406c8b8715be19546c6852b0a7635a4a9c8c3303c62e0a2eac61901b22e1c56f86551c7a1e6c009886f0a3e1a8438e85d3094f20b441983470ee9078e09b89591742186406c8b8715be21546f78431037a14bc6c883cd1dda2dca09bcd691742186406c8b8715be1954a9c8c331c7a1e6c34787a30baa1c14295813710a2363442a87cb17062ec42188823229e282429787231caa174c1a784a3105a20c41fb8345067e129c4f282c0826f2e8430c80d9170e2b7c32a868f0e0a14ac64687a30baa287c6b49539090230cc71e879b0d8e1b4c28f8b83069e1aac0f19015108e1c940c985d3026e1f2c418834712362da46254137aa721d9c429851718520ecc09b470581b2186456f8ba1170e195434787a30baa1ee45e08e3d002621bc28f84ff0d821b248718ab5202a1c14a6387f710ce10c4232852f0766093c74a44ff81b22e1c009861915be195472a88471c7a21bc38e85d309fe438c97445d5970e2e846b4848309e617542958767002616e472a871c8d1f35a45d0861901b22e1c56f86552a7230cc58d87ab0a7614ac009851f0d42211c5ab868f01161b1485a4b5796362e8430c80d9170e2b7c29d852b0026147c3508847080238f4437928b2636246c297834716891a3e58d8ba10c3203645c38adf0caa14ec29580130a3e1a8442387ab1ad254e46198b570d1e1c7a5abc0d9170e186456f853b0a562f04009851f1c7a21bc36086c921c62e6480a8ab48a772c6c3d58a17174235a46198bc109063b3c6508bf11a6245a46a0830309de417c51890150a752d0e06f815492ef140c27182c48e5b199c02983a519ae07cc7808e8d002d186630c852b0a2203645c38481174235a46198bc12a72023c3968b1b142e1eac6988ca122d22fc4369830320be223c80a89132a2a30a2396c0d9170e18642958ba1011e14446198bc11c7a20143d187b9143e25dc396914f14321aac0c7884692ef03645c386190a562e84047897716e630cc32c8959137637dc5c18ded1bde2ad48a3852e8e5b3234047872d0da6286445386ab12425522396cd8d0e5925de30c852b0a2203645c38ba11ad230cc5e08e3d100a192c5c78d8d19620acc6538eb717323b3c8a787b90e5b408c391461981b22e1c6b48c331782004c28f861916e608f636186a10479186671e886f0c3224e4382ce3d10de2d5c5d0461981b22e1c009851f0d4238f44378ba10d8213fc2e985c1002a18645b982e1067e211c2008fff09651866360864b0e3913fe36080d9170e004c28f86a11c7a35a46198bc10f364e6c1708b73047b211c16d823c85c31c0c382423d8c961804317897704f209bc41f86830362030463383df24d9036671e879b047a03642fa84ff0f3638f443980d90bea1c5430c8055047a1b0429588510f96339c789833f23be19a43a0934503fa005c03e85cb1c85036611e861912b238f456f865b106e03641a3823d0d822b7c30c89590cb620dc2958855086221443e580d91c7a21cc3cd8ce70e5a12cc25a89bb07420f2c170852e906f1b045d080130de2147c6a38b72847b38f44398ba11ad21e6c11e8c47106e2b7c5d68bd9002e00540fb85b510ce10043e58847184a1a745a18b72975b2e8441b861912b22b7c71e823d10e60c7c1a3891b16d2012c13a824905ce14ba41bc23d1c7a21cc3cd85f5106e0d141344837988e21cc5ec801703ee43e42da471590e60d1c38a423d9c7a21cc2408ba11ad21e6c295823d123654e41b780d915be17d460683451e2620dc3e5834f10a2214c3b48cdb0a3e2eb412382c700b61a9c8098c28981b38f411e80d915be21cc1344bad8f36070436e88530a3e1f2c1a7882c90071eac698916920be2fc2163cd69174254e46198bc117322e0c9458b1a84d3477c86d40d996d235a42958ba106de54e448d861912b238f4439870f090230cc5e0879b0a22196c025877501b20c7c1a2833f1cee09d41068249048e09a441687cb10a2214c612876703822e6402d84790dc630a41b08cea84d30b642e985f30bda3cb403e80170eae060c0d694c481b318644ac865b1ad214ac5d0836f1c7a21cc5e0879b105e200c3e582f310a2214c0e08b9901b226ea11ec26903ee08f416347158bea473211ec4311c7a0d1c2958873174235a4619879b2a72214c42a91690f963b3c50f912519ce0d3c2f6851f002e1b7422d92e904790b1e13481fd03ee38f41a3852b0c3221cc3878ba11ad230cc5e08bad0be617d42f6807d15be015c00b82c713760bcca9c836f181a287c58d8715080210742578b830796121429747159ad214ac5d0836f2a7230cc71e8c1d069e147c38a8c17072530761a3879b06160a4c14b8223079625a42974c178a562e84619871508a211342978ab518230f2c1d54c0d8f4634c43ed916917e2285c61281c120be1b8c5f6c6a71be92eb671e83470a5621cc5e0879b19ce20dc3e5834f10a2147c36d89710dba214c5b98bad0e6e1a744238401095e0f2c29789bb089e) (ReplayFast.packedGroup 6 0x39c620804910a20acc42a8f59037a3b44a79487995c22cdc6c88b26869720dc581801315c22cdc32783cd14d238fc4ba8b1103fe19ac0ab8159236a2a1407380d308b20d2c1de862f080220f41b94837966e2b843009163164d200e3358af30f9304240118f03145a1bbc00b47078ee6229c87b8fb88e0b3eb424e42d1901a204c16882fb11091bee36186cd08191a3e0098ad28d171eb4563461981b6002497045bb89ea19446c743a389ea2afa1c6c6a1295d03b60768a8885bf2184431847105c103b65298a8114e2092451a8a75074627dc4b389b30c3229ec0098a8b133216ec6af82df232e54ec8c6838d01da184453f461994ea2a1c12489f712ce186453c865301e2180431880ef0d15186653a8a870d1e1b0430c8c2b15151a3e543868f01da03a407382490df60e1c41d8bc50ed51bee53a89f712ce26cc218894d087621ac3e5876d1b7a4b9c27584791506190c53b866302f11a3e53a8249071a0e2c218894d107618646df8cda8c331b04378923f14f9175637b830a8b7721344cc88528b731a9c44f45ab8de218f4a9691ee8a8b1f5499c431b86364d8a29dc86310c211c437b452f90c248b437b44df83ee005a239cc8915210ca66f787e2861711cc43240d9aafe006e06c82c70a5638f400d86470cb2194c5c3870716e504de33d8bcc8037036418582c70a56004c28f801b15be2e845e08e3d09be2e1c2fa886d0cd21a3c34e873709e21bdc5b982f317562e64077c6010db203bc31740d980362b7c4ac866d01b2517c1948b69058e14ac00d8adf1c7a1e6c09b8b870bea21b44dd841518ae1a7439b87410dee07643fc848f063e20ca09bc0d928be0b1c2958013026e147a0e1c2e124ce070c00b432981b2517c163852b0026147c1948137170d137e163852b0026147c35080d928be33b436482c70a56004c28f86a106160364a2f801b18662f0471e8805078a079c67686c517320204392909520450ca671e801b15be1dbc163852b0f3617d44368d7509be1bdc134430b81b2517c163852b00261064039851e858f0364a2f801b15be2e846b48e3d06160d3c3b7836f0a3e246c3b980a1058d0c2e00d8adf1c7a0ca45c385f501b2517c5d08d690f360c2c48d8b690a5e0dbc1638443229e214c24687cb22cd14be1858b6900362b7c71e8329170e17d406c945f174235a43cd8419108e1a7435381910cd2147c247831f10621f2c42887670d8213ac3498e570a890c2e2dc830a86532e8406c945f232e2f040478d592a862e62185c26713760364a2f8d6917420dbca9c919718662f0471e8805082a315c9b282d308862e6445380630f910976a81815483c7140c37d41e18dde499a011c6f31ba5006eabf801b0a560364a2f8c33004601fc042844305a626ea011cba101b2517c00d852b232e35a42419539004618845e08b9900b6106442386a70d56147c5c386e30dce19741948f010c321c144ac4023803614ac01185112afe0364a2f8ba11ad230cc5e08b730c9e13d4819883f1ea65564434830525ae2fc44878d331bc62d6406088fb1106158426b84ca8037008cabf80d928be2e846b48bc11c7a004c28f81e3170e21b400d8b730c9e13d441f9559184a2ecc1828d3318be20dc3e58e8f01821b644338b99007610c420c81e1078a122a00dce3d03c62e1c436957f01b2517c5d08d6917821bc412e83c523ea218400d893908621f2c00b953b0ece1da40d6847709e62e64127852e84bb078c5c386f11c7a21b44ac85d50cca3b720f1c0130a3e0364a2f81378d4204da011d57f01b2517c5d08d6917820974185864703c614ac009851f0cba19845c389590d42008c67686c5078a079c42386c10d9210642d58b99060b1dac182876683c735a45d080d928be0974a9c8c331782120c2dd91970a76211c16d8419173201fc221880310aa078c360954512b23e445c3453b84ba0c2c43c853b0d561e8c3dc866103c6256243cd57f174235a406c945f04ba120c4f2851f1082465c2dd95390c422e1c8a18959078a1c149b286e31047110ca78425daafe0364a2f8ba11ad230cc71e880516e6193c27a86010c06181428f80132ab254e4612876b0a560c148878483121e1ee45af8cf9143222aca798419112a211c02683c504b90c2e71e868f061616ec29580130a3e1a845c38707979a1bc4436867b9df218f22ddc0d928be55fc29783af107a2e846b48bc128ae120c63a9047218654ec8be94c686171a3c420869d0c4220f406c945f178238f430c830b156a1c1c29580130a3e1a9c33a86a10cf619f45c383e70de221b42188435086e18f439b8553173213ac2e987cb0b751c1e55a80d928be4d946b48ba12a7230cc24192211ece10e485294f10e0d0c2e28880d90c321a3c34e8ba11ad238f43cd88230a56120c4f2851f069e51cc36086e720ae1c1443c830b08d62564084839e93cb0364a2f8bc10d4e19d4159885508862e62411c01313ba147c3508b868e0b55fc32d80d928be21049b28d69174254e46198e3d100a120c42887db1d9e21543dc844303c609740f0819518951a3e06c945f026f04dc4234619aafe16e606c945f077226ea0f1cba12afe35a406c945f078a120ca9c865b18662f0471e8805143e2c6c5bb8a19191a23b422181db10aa44fc2464137882a26ea06cd57f174235a46198bc11c7a03645c381e30d82)) (q (ReplayFast.packedGroup 6 0x211c867858d21e604fc82485c300561a2c13383bd01fe37944d1c70f1ed11a2e82485c3219e1eb4205884721e6377c345818b26fa1d4c107912911cd1a2e01590cf0f5a102c423858d21e6377c09f8353111a228c49788c911b223a441f82350ea6031c10794188b87102c42390cf0b1a43cc6ef813f06a6354c1bb83bf00520654278c88d114622e44748618887b102c42386a7219e163409f83531346170a21ad04329f506161a985f7030a0a2c278868b176a102c4238de5027e433c2c68ba305b201a449f889f0e1e3da421a89df159a084c21e87ba886b102c0c2828b108e13c43458de5027e0d4c5da90cf0b1a2e8c16c88a311d2377c21a875388160d4c1f3937d05fe410a21ac1850516433c2fb84f10d162e8c16c840b108e37941a98bb50b1a04fc44688b9114623a41b98ddf0c321c3c7b488d90cfa20fc5c38b830816061414584f10d16433c5d182d9108e37941a98bb50b1a04fc44688b9114623a41b98ddf0c3223645c387ad16ee23743a68ac71f8e0cac76b848f086a04ac773468ba19e0ee43458acc8b8724bc41f44f1830a433c59b87ad163d11ee4388f730b850f8e378887108f613c2145c5f705160f8c2e1c871131e3bc43fd801689e321c47cf8ef1002d0f8e205818526210a2e2058185262217dc4388f72850306a42e1873c842704fc20590cf108e1a9c109828a830b433c0c283e30501101e86783e38eee0362109c58d027e102c1a98753134620fa0c2d0cf01b2084c20390cf0f3617dc43687f10309084e20383e30816211c867858d100a04fc1a983b918d620fc5da83731bca21e48168213113e41045d787510efa0fac05c89d7110d101e1f1840b108e433c2c6879b0bee21b4009813f06a625cc4df8ac3107e101c3a98acb0f260a6c2788dd107c913c61a985f710da433c1f18407107e1bdc27888628ea71d4c3d58bac89e31e6c21894fb248e1df456544078fe2101c56543e38816211c34e85f710da004c1a989c71586180433e8ac107ce1bc432e8bcd086213c439d85530bda07141f149c78bee21b44e381378de2197409b49c78bee1c3c0098bb10816211c867858d027e0d4c1dc8c6b176a379416c8f69113e18044e389a297632c143008af4974312bc94880ce93b71d0c576498f90c6218423386f6830b14bc550843303090a062fb8013027e102c1a98ba101b22c044ed898f16360a044248ba30d4a1a9c118889f13464b7a5d0c5f712cb21b45d0428190da2cc414083bf03fe2922140cb31077a0ea41df8101153a292423282808543265c4f1813f29f64bb4150815f12c92eb677f877d1759268e33e8f11041e4df22fbc0130816211c71d8013027e102c1a985f713462c144bf8afb13aa37dc867884720d2322c2c68b771146227c47688e9116e2ec443789bb07720dcc93186189763004c2fb90cf01b21fc43cd8863086206160c294fa975b3aec1f549a3802617dc09f840b06a6433c4239069177603642c68e910d4e273c4c187f1113e10f44d18ac4887b102c1a983b9087a31aa4d1c983139e444454b83a912d210f6816843c8bef102c86787ad0bed255e83487b5163924be16c9245170d17de5888bbb1605149662b843925da062c5b0858d06a6340441f870f0cfa1ab2249c235170e1eb44ef85f715e504fe51380a9014e102c09f8a030772123a09fc05f00b60204041805d00fe53141a990cf0f5a288c20588470d3a006c3cd89d513e6149450986a1141e159c8a8813f004a1f14923879305360c441f28c51089227ea09fca13014e02ac2058fb70ad6124c50586cd027d124e04d83d9174e124c34b807702b6375c6ca87f513f5149634e89a30106020403f805f12ae016c02e83d90e1e21cc5d08a2f175a1f140fb8f070e8620fc5d88a0f0d5a42c43768525125e2f1c50593ef0416325a5d8ced30cfa282c6ca865d004627ea5d6c083010201fc02f805b00ba44943c9834f0536283c78383eb0e8619f441f4ba19de21f147b98bd297331eb44094b8f877a0ea41df89f313f627bc1a3846516b52e1e3aa8fde97070eec2058f7913c231c44e98f64898312fc2604b5f8b16162442442a385464dfa4f2c6b100260b42440c881002d212e9988b3e8fdf3e1c53744a58812503a168cb3b16be2c8c5a087ad167e120458b8a2f133e27ac2528ae70bbe2794545884b0fde4a1c85990c105a11fbe3d68ca505f61d0c3a28d0321e61aa4633888d110a250485688d1045e1fbc056808b231607a44f344a59646129458b484b883a1aac42544a596822cec3d68a8b0a2228bc2528b2c96e73edc1ca869296bf2cec5a08b2315a62d8c5454b578e920d7c41f416f8352069c0b7857301a12b7e358817b2a0d172601085c8956b0bac0d3807c82e705cca7347f5879628b41cc8ba714662ef432242af8fea1e4c15792968f2f07dc32b45c98f261e5c2e48574944b0fdc236846b002d279659d8c7b162d076e22181db24a526ee56186a115a125d65958b390f9a2cca292c6e70cba1ac439c89750dce2f1c358865d26ee2fa4a398a251bae14944d9c0e30c3d25d63738bc70d621974011863d28e64bd4292861e92b31fd43c9494d813e4bfa48dc7cf190121e620d900920e50d2e1e6834b15e620de6778f030b9628cc776434b869625d4588434b869620dc581801316762b8459b864f1446277c387866b10f2) (ReplayFast.packedGroup 6 0x21e014802b219e102c423858d05b204fc0128005010a223447b88b9023a12041a9844900b224bc1e48f74810b170c59b840b06a60f640c186ab0316379458983e7074221cc0ff843120d9001601284810052102c1a990cf108e021c00286ab031637941bb83e726fa0e840808431041e0d1c1678123139e3bb4575815b16150016867840b108e163401482d9005604fc1a9888d113e228c46488d711d205ac6808267125e20fc002844b000e002410783e507d611340b340078052433c16c840b108e163409f802b114623a444f88d7111a23241a982351916503c0638167011206e421a4005800a021400389cf046a2eec64582b082d71c3c1bb8406810f00942e189df1a9a112c04385c31622277c1ec8185236a433c20588470b1a00a416c802b027e0d4c7b4819503164fe49be8803041e2c740adc2d90056322c3aa940f107e23a430286031115021e2e18d4d13be112c58183d9030a46d4867840b108e163434e802905b2009408e802b027e0d4c6fb888d113e228c63388b911ae23a458e82291916124c30c93f902121fd2012c0290056170c09f840b06a6009459b89df14963534867884708960efc6f58f7905b21634446889f02b63da2012c40b010e0094680826702d60a4c5dd89cf08950a4e20588471a02099c867858d00520b64015813f06a6290457d83bf1bd63de4446889f02b7056c46488d7191608d46f6817e82d7021c86780d90eee19cc0128d0104ce102c423858d00520b64015813f06a605ac9f483731bca2234451892f117223a441f8619017a056a0b5c087219e1e6c20588470d3a03648588777004a34041a78673068e163401482d90056088c09f835307960a4412c80b502b626ac5218a451bee08a43aa889f110e20fc3018a3f021e1fd20add0cf0816211c2c6802905b200ac2e1813f06a60efc6f5888d11463da482088c911d208a4a078ded02cd009604390cf0816211c2c6869d00520b643cd802b0446061409f83531d222c4c339834f1bee228c474815b14d624bc1a3883f02d62a841e5829104b22c7cabf8229191642c4a0780b5004905ae014802b219e102c423858d05b204fc44688c907b23654063816702d634ba0adc26701fd021e01485b911b216e4526808705420f64535829315420e9c0ad429390e60f2c345415b8b72293420583531ef237ac4f1808705421c3c014802b027e2a846ca844929f6083c16582931092056c44f8f6911ae221c33e82350e8e20fa0adc40b06a604fc01482a1010e16e45268deb1ef22a846ca844929f6083c16582931092056c3528b0512ae231c872816692af278c01588d7110e08d43a3883f178e180c3738af4852729ac1a389e310e6088c3cd91250e2a015c1498df3035a255c3db8b1e92af00ac446889f125e2324443883f0c0e059a2dcc08705421c3c20583d9108e0ddc2dc87539bca101a2dcc87307424fa43458100880f0d4c09f80290056102c42390cf0b1a24bc41f82d9114623a43878f69089619f40038407281d0dde01490cf05b2102c423858d0056170c09f89d500b20ef49768de520821d4c1bb40878e1e00a401585c3027e102c1a98957219e211c2c682d9010e275402c83bd1bca412c8204087810e26ac225834f1481112e01490cf05b2102c423858d005604fc21e85b8810f00a486782d90816211c2c6802b027e0d4c1df8deb08963da444f80870879255e014802b027e102c1a989e3069e2c144ab8a6b0ede2c7c5718b29046208a437f8743107e43047888ebb11ce227ca0786a71929255e46c8028854321cc2f689570e1e271c4f185a5013a00a401585c3027e102c86788470f36163416c834f160a1a9c76582a1166241043e2822f10660d1c53549c78b4a00a401585c3027e102c86788470b1a0b641a7844b1356290410986a72082227c117843c889700a486782d90816211c2c6802b027e0d4c1df8deb1ed2382422680591d96112c49795391e0d255e2f68873219e1e6c41687f301b123661178b1e906b07fc27885da8ea719f47b4468b868e28cc25a8ba103ee1c5400b8057295513c62f68e0f106a38440358bd086ef433c1a9883f00b21df4a7d42cf877a04041d48a97151e2df49f4412d868e048e4398b5a812f043c068402986a6102c1bb8847032a433c2c6879b0d1600a46a98185027e036427880bd059e036c1df83a7025a0edc09183bb13c62cfc58f8aa1159e29ac8348b29004a0f9c9be8ecb05361d4c3398e91012e197401187c50f251d4e0478f68804b2234464869d02b619f47b48167160a1c3c0d690b10d2e3fa43b28395004a043c51642cf8816211c867858d030a04fc1a988b31172230c4469069059e3e6459183eb089a19f40b344f186a6102c1bb8847032a433c2c680291aa604fc41f84f1077e03544f18b1f215a4fc2278c353107e433c06c877708160ddc42381950b1a00a42e1813f09e2274c82082cf07d62c6405c874f0e9a3b1a278c40b108e0654867858d005204fc1a9906909e11a2e1a9840b06ee00a46a985c3027e2cdc8678847077e16340ca80d912ae1ddc27845c3827e102c1a990cf108e377c879858d0f5a170c353868b1aa60ddc014888d114622e44748619077e2c7a345c5c3081606144028ddf21e6211c867858d027e1a9c01588a311d21d4c33e88d90f5a0d4c41f8b871a9a2c8a2e1c40b030a))) (q (q (ReplayFast.packedGroup 6 0x5a137c3eb13e60f440ff8a2f0562288c1a385db014e48541658a2a814f1aec7b140a5838a281c049865b13de191c03f808100ba020c02d805f1e0e048c505813f142600144fd80a90156029451180a7140607fc1228407145d091643885aa814f00144fd80a5144610c4041808100fe017c02d80ab00ba10fc51786f1179a21ac0838a2b0f9627442dd880c814b10c41f589f316fa280c21f8433145e0ddc4ff409380fe020402e808300b6017c78382451446071450380ab014a10d429084eb0246282c09f8a13000a27ec1f589f3014e024c36086f10cba28bc32080e71856215409a8a0308622df44f74245886a048c505813f142602a40538fe105621f2c3e68a2f143e1bc41f1886b1aa2280a091c1c50246281a09fc13f038a281c32a8eb70d82024e50581c5140e10d405280a701561484275863d0cc2024c32241c5838a286a09fc64b027d078e3b785f51aea1bdc3488715068e1fdc00b81f70b6a01ac39e41c5838a280c1228a1307ba159c51783eb13e6078c3b784350152029c246843104de196432589ef1416014c0e1833d0ff219c418e426f942609bc51543dd800a27ec21f8492848b280c0f1824514550dde4368bd51aee1fdc2ea4245800a27ec21a80a9014e12347458431087e27fc517886d1aee27e20f1c0a90156288c51588130f5a285a0e2c0a9014e02ac1bb89ff038a288c40887cb0fa228bc2b3845f10c621ac43886c11456284c3508720838b28ac1f589f3054227bc1bb89ff086a029405381e301ce04d4323844b142621cc34887150bea07143e5879b145e210c1ee885083c70fac4f982a113de029c05581e31426112c39182450d823eac50541e393de0fac4f9876f10e61a442fa87cb0b42191c32981c5141628bc0f18c370a4916864f782451416198c61b91ed145e078c292c8510d821682150c34705410dde1bb8a2a824701fc040805d0106016c02f8f070c9e048a276c05307a207fc31b8ccd03a6074460183410439133e5018493886a55a2225c3eb13e60d1c32a8659140e27bc150c3d11cd9025604a807c848b00144fd8435014a029c122429387a23c32002c0051406084e21a89f7054228aa09fc44b1d6d048e27a82128127039c049400580ba017c03f80810106016ca6284cf145e04fc509800513ee1164249400580ba017c03f80810106016ca6283eb13e60f2c4fb8a2b052600144398a22800b017402f807f0102020c02d94c507d627cc1498005144627fc1a384af096a100490a81f7108a17cc3cd8123058d133e09f8a1307d627cc4fb887109921bdc871849393fe001c515413f94560fac4f983cb13ee10d405280a70526288c24989ef0cb204fc4ff913b0269124e05380ab0a4a124c51784ed0e45112e36186cd0acd10d62678a2b0b72288c2258a1307420fac4f989f7077e0ea44f789fb086a191c32586551416281c0848c3916a2014c2818b42886b09bc21a85668b771e7ca6345b9945627dc1d489fb077e27bc2258a13092628bc276844b142627dc1df89ef075227ec75b852587d627cc32a85250ede281a292c3eb13e6192c32a8a0b0e5a281a276c6c10d9a3f8a249c3eb13e60d1c426886f168a159c2008bba84df1a84137444b892613b422589ee89db0fac4f989f70772280c0ff84ed14463f843e58525145e21c42329285118914963e88a1a89db0e844fb83b914060fac4f98083010201fc02f805b00ba0d1c4398b7d0bb62e3c21884591466100451789ff106a0d4c1a794c51e0e283c3a18eb107ce19fc42a44cf94060ee44fb449393f60ea44fb444b877e27da21ec34104b24dd221ac07f01020174041805b00be0ac478344078fa220421f5d537144d0dde00389f6859727dc00389fe85631f447f041c5944e196c3298a07141617d45e686f124ce2e9462381c50c190a8620a9364852702a40558b98848b03c409a4213814a02ac290418ba0760cb20c2cb412626032a0bfd50301a105ae8028243180216dc27e416783ee1cc4091c7c519cd021e04386a70d4a228a043c847108610643db88a2805313d407883a718c2361c27685bb0c9a32d2012c5bd099d001e0c28025167e001c20583530fde0dcc0148a6f1e3227544f5802b0b8604fc86788470b1a06540b3400784ce021c203808704ce06140128029005604fc2058353162e2eec867884705b21634446892f119220fc09180070012083c122415b89aa187a096c66920d5021e0c285c3004a2cec59f840b06a6211c80a818b1bca2c5c1f383bf28464cc4218812d14a100960ad80870816009442393ab1d3634041bb875282b7021c2058025108e433c014835307b2099c0b5818b1bca0f9c9be83a1077e2d3c1dc8431041e28ec4df8eed1582056c9d1416b804a433c20588470b1a00a416c802b027e0d4c446892f119220fc091844d087226fc2258007001205fa091c40b108e00a4a7d92ed041e19f40034087804a433c20588470b1a00a416c802b0b8604fc1a98acf087253ec976820f0316228c446893d1266021c41f867d000e099c292408785b21d543be87ba810b1bcc00b40258b8600144f18025005200ac09f840b219e211c16c858d010a021ca7d820f0246099c1178167a08200a401590cf0816211c2c682d9027e061410989a301fd048e867840b108e163401482d9005604fc44f89e306a624bc21e8007107d) (ReplayFast.packedGroup 6 0x138c17282591447540c5a142e5852a0b9414b433989ce179c2a7420584b60a5c186839680232d341a786471c4a07bc02983cf0022005c19c8204802338940098af912f600440f98aab158210e471082d315ed072674683c1072a07240ab41ef8d72038c50f819903de1a5c7f48394943f0f3c4544a1b84922bfa50cc19d08f91e5e67385ed0be61e5c00b45c980f60d1415a85c92639285e35580a88faf1f5c2d04a13813e026c1ca4a0f8ace237c1284a0b907a27b2503c09d013614240108264925307548db47038856101a30dc70324cd183e04f87f70691150603d85408b1311bcab78bfa8a733c2c54544a381c606aa17bc1df11ed03d629280f50b550b3657b865d1629000e00187d123162142001ccb705ee2f0c0e084cf123e16843e885352a1a21144218197059a15fc33b84330006157217bc7d1101e0bdc65042eb948e194c5774221948a194c57641d78b1205ba0c0c2d702df065c345416996622a0c1d48a9c802301fc010817b013606040b4845d0022128ca24416980262b7c0c0807f004205ec0b781d508da1a5c5e481690d3a183c31e853903a70364421416f82f6026c83e83f9289205bc217407f82f6004c0eb81d30d2e539c83e82b50862074422e807f00d60bac30d879301a21f2c110823f10a616565918d491659074e0eb81d503a6128e9c78a071f6d075e04e81d703aa4e3c7db8e0b15be02742bb89d90026163c2ca86c1069e24a4251932f05a1281e0bd83f920fa15aca31816f00f9280e137883e93ff1eac3d4840693f72c4c57a92b50d86004c58249f98d121a143f786a3086927de74c8a6b21ce2a824f9c351151127be41d83b1035e1cc46f8856693db3a3c31849eb8b6a159a4f1caff18be2b5a4efca790c0229ea4edc9db15dd275e2d58406815314942034087a42a12ba01ec03d01510016002808680530014014492f800a24ba4eac0052081274e0028ea884e700f4002827293a3001494d49cf807a00148834707807a00143834545807a00142a24329807a001419442c9807a001416444e1807a00142704593800a00f42c949c7800a00f45a449bf807a001461449ab800a00f450c47a7807a00143d34067800a019a24bc005092d1366002803d09b11116002844488f300f400284788c2300f40028610835f00f400281ae8b5f001401e85ae844b001401e822485a7001401e82d286ff001401e837e861f001401e830e8033001400c414f807a00140a749a3800a3932057c005015d044e01e8005022525b600292988077001401d4957807a325a49ec03d12d922160028884926700147844915800a00f49f148f7807a001473448d9807a00147e848d7800a313a0a4c005029122ae01e9324914f00f45c646e3800a00f437148a3800a00f4aa248a1800a00f4a79489f807a001493c488f800a00f4629488d800a00f4946488b807a001475d4889800a00f47ce4887807a42b2441c03d000a43da41ac0052411200e01e800523551fd601e80051d3d1fbe01e8f108fc700146ad477d800a00f484f4753807a42d203ac005007a01d201ac005007a00d2398c03d13d91cb60028a308e1b001468d46fb807a00147cb46ef800a00f4765468b800a3da2338c03d000a3d0a326c03d1951190601e8f928c3300f40028eaa8c1b00f40028f7e801f00f400745d5807a22222e1c03d110516ee002803d122916e601e80051dc516d601e88868b5700f45b845a1807a00145ac4567807a00144554525800a00f445344cf807a001444744a9807a0014450408d807a00140464493800a2232225c005114501a60028068886b001444f4433800a2dda203c00518cd0fae0028cf887bb001401e87e2867b00145c5431d800a2d72165cac50df62b0215ec5cf0e19011e3f88fb5008e231207cc005007a193c27a80f884df12a455c401b8036210a0a9c1f3020e054a0e6c86f127207320a5c03d056636340a541b787ca0fb40c481b6810b1bbc042421383fe2e120e6cc47002d071600d8dc0807b00f44eb413f879a119477640ab8e06536201fc0050d42370442386810d060b6c2c08189208100f601e803f1802274a054c35b28b5024e5768a4518fe2a62041c85914f9020615e82b502ee05b42b4807c80ff026c04e8a250399017e865884280bb2554a84879280b71eb457e4027800a009c7fd805080730014013803916f100165138093047e017402f807f0102020c02d80ab298e00146508a1a800b02a451180ab027e071450184930862024c21a93650802001468f83f6838b28bc02e805f00fe0204041805b298a024c11f886f08be3c1c67a8d48827f017402f807f0102020c02d94c5298e1d14049823f000a27ec21a89ff06b227d41c5883f145e159c073860114162f345098d15145502ae0548a23086a017402f807f0102020c02d94c5012608fc00289fb1e0e35243e58213140602ac4ff89f51d2a28bc2189274815710d4049823f000a27ec0558431070e0d444fb40ab80ba017c03f80810106016ca628093047e3c1c6a487cb000a369480882648153017402f807f0102020c02d94c5015202ac409879b0f3a287c7f087cb0126001468f87928247318c42240a58bda384439b4093814a133c0e28a070126196c4f7864700fe020402e808300b6017c7838123141604fc50981ff04de1bc45e68245207e311c08382b18bda)) (q (ReplayFast.packedGroup 6 0x14441df898b061e41a4792843d040602b4592843300d2101c564888711ba23b4485875d09ba003426083511536414c4d88f411659187619c83a5002d17ee1a393c68be312b441384b0898f45f42638b9c8bcf2004532459b8c0a0c722ccc773200e14922bbd165044915a605b83888a9f0aec8e2415783ea04140ab454b917a1b1436485a101fa3f9a185cd7712720b84185454190ca46fc47f42bf9b82211c62b82bf2611139e36388550566023c34181b9137d0a7e41f87810f060d7c2ad8555053e275a271c17707f113367b6888688531dcc15985a0834309640d043918bc201a4492434383aa2812157c9f3107d0a562378da484cb23942d0425d833a22c210ec469043908ee37f896c81eb26447ee853709ba03d448241efa29e19320d5c1bd137d05062838d9e804b038c01240118022192c58580110c960504588807f1c42191c11781ab23421eb4681811b0ec21a74069815a835700443258141162201fc710822f10761d6c3d691a082a320ec1aa83570eba003ca94414180fe3884008864b0c8e2d347128b0b045e20141de8983023a14448d0843d20d23c94702844b086623c4449902a82370ef40f7407f8022192c5858021161e38844c1830f234101763b785f10a9d008601091a0804b0f441c84021804a00443258647169a298402e8e251c4201fc30f80e300fa046c58580530042179c2b285a31c861e6c2e68b972605008601080530a1e0b14721876f20ce166c588910b0f5a4c0a08dc61f01c601f4585823b01be15a426984eb0a022c345b98afb0c02046c11f8c008237034c5858b0d0236014c14a876f02aa2c4208dc3a107a20f3c5628cd9152d01fe01280110c96191c5a68a6100ba388471284e709c601f4071807f0282014c08d81ab02a1046e08d81ab934a05ce0038aae8237287c454929302360f440d581d1131a10a20a0c0e303062c2c0298983023a08ec05a8b0d0e8605cc54b835104ba50c40a088a903560f442008ac5107e180c49e414180a607e40a08ac5052a2d8c3b78b1084bb05440cc80d082e70f3ca81839a80ff38940128b4d09ce01f407184e30022192c3238a611616014c710807f02e60f3c12e417384ca347c04f8a13063205cc3c7423784ca347c4ac407f847e192c12c8b0d152e0d441d4838b0c463002012c0110c9629848d08e21004a01fc585420789aa1d6203fcb0f13060c3a012c0110c9601fc57d860123422d345858e21004a1dbc5888b0d02ab1eb45bf402580fe01ec7128b4d00a6191c0aa91b3058a00942a641558022192c03f8afb0c0201ec3238b4d161638940298e2102aa138c7e787c1161a4de43a18eb1027505563238b4d1c4a014c008864b040e08dc06f8154846f01dc03d91d7134213347e741558c8e2d3471280110c960174103807f00ee014c0aa861f139a2a5c71280530c8e13341a188c10fe205342a08ac4840f27343f987fb033501fe03d805d1c4a2d340298647069e081c03f8e8d1c2901fe3238b4d1c4a017403d834f040e004c4e591a11c4200443258b730ae6066c1a187c1055e037c11b94850eca3a9c03f8428855f1f041a1834f00ee014c4c18155152e0abc0a682731589081e1038b730aee359c26882c4840f014c50e8e8d129e1a4a02ece2500ba0f44103454193963a5c615405d8d3a38945a680530022192c323805d0a8201f48d084e70b32153c3b78b0b1a062c422a0c2070c8e2d34712805d0682152c2a080530efe027c19c814c8a9700443258207169a38943b78b0b00a6152c11182a1047e2c343a18db1161a2c2c8af82c48a830d3c2a0454b8ede0d0c14c42079c4200443258ac50d3a315c8d0405d81c6069445440119c4a2d3432380111c42047454983510752017452e8aed0a962bb457789db049221d208bc44b11e101765758a9306a20ea408b805d01a62bdcabe8ac106ea088c072876f040d039657b8aed15e60c5c6d585fa80bb2bdc5758aed0c3e017457993d11b562794574405d95da187c34e8af715de317457880530ede0b1450e84eb0a1e30046028021047e1f2c02e80e4822f2bb426a861d022e2bcc57b87ad13222bba08bc4d515da2bbc4ed89910eba088c08b487587520d443b58d49070e31846f885b7037a3fb440ac8bf0acd045e3cd8a9315da2bbc57b80d901ca08fc68f8d551a91039657b876f00a60ea44bd82a101ca2b0418f841504e6123c2448af903b210c40bc81171d1a0f023e6c5eb0a991c5e21a87ef107d152e52e81ef845e0dd2008ce250c8e004471081ef14ba0ef45768af7045e001c555951915e210f456083cd1afe116490887c52962369412f443d882a0de483980d30eba135466141ef9c422bcc0f78ac115da2d8c57b41ef9c422bb471283cd15d62bcc0088a5d077a07bc38b8af315ee14f44f087ad00262aac422881310ea11646d941ef9a062bda008cb4d03de1dbc0088aed15d62bcc5748dab15ed0b263e685352a1a3ca440782c9145105561e78155214210f4a8141ef8a9638945a6864703de08122a5c0111c4a2d3432380e3143e07e47108ac115ee14f462b420580a60f3c19c801704b60a5c19d830d276642820f7ce25169a014c1e786471312041440a815515de08fc12c8aed01be138c8af854a802338945a68053079e191c0f7834f040a0ce40088017144f04144d7433980a60f3c19c807d143a) (ReplayFast.packedGroup 6 0x10c41348855161109a65ac8471155a06064c68a7a82e31f2c04a8ac30e1e25fca618b090de21bdc57487f90ffa2c0c57f8b01160e1e7c6e3826c812b06045818aff04d22c2404a87cb14f612044bf8afd02e2352460282e316020f8c4d8893715d22a540d6944509f60d444e1831c85c72274810879d190e1e0440785a91fba0e144c24269960e09a40c0805b16050af64e2813084d306045818a7b0e1e43cc24d4181812a29ec387897f03021e6c40b8b0704d21a7415e870113422c0457e884515fe1474657816e857b025436082bd16121fe437b42bd99c60252134cd1d030309a434e8b0703022b5c38a8a7b000e2ab48ef84231086172406c426983022b5c4398b07012a29ec0038aad05c609a409690db03ee0af2171c18115ae17d443980950f96198c5158beb0e6d06065838afd012a1f2c38781811612214457f885303821d0c69e8c8d06de1b8a0c0c0950fe22c040c08afe85170d4486141818e9602543e58a7b0e1e001c5568c2725ce1d9c57484f31456214442981c106061b8a0b6c85305fe126204acb070e1e2bf429d8ad7012a2c043a28180812b29ec58382e305162c0c57e853b000e2ab404a81ab10e615941fb84a705760ad42f685f30f2e005c03e831f068e05b452f924d045e09c450d8a948acb29ec171828b16062c1c04a906910e61c3c4bf879b1342211442181fd09660d1c52f8f2502dd14ee04a828b16062c1c0d5887305c629ec387897f0bea1a4452f822f000e54645568b011e4a41a429d856509660c7c13885850f3641d40b788428b0b36d41fb8aff04922a54926857f81021e422b2c28b160617d443981fd03ee268400b8f1300fa159468c453b90e60cfc90c8b4519cd0256583828b160629ec04a85f3242a16b204ac401012a1e6c4228b06812b10041458b03160e06ac4398a7b0e1e25fc419834714be211c0038aad242a15e457e822f20d23814345408185760ad404080170aca43bc04a449b908a279457f44998f061e143a8857f0b621c0c2ae428b960e0a2c5848aff20ba2bf2145cb0714f621c4145853b15590b8e17181ab160d0b8e53d8b0705c6161458185ed013216b2171c98f09362c2421882e30931263e24d8b09086221cc24ccb5d16050b8e582849b16122c1c24c843114f61c3c673879b10861a74171885310aa11643608a950e7a0d4482385431be207fc71989ce8b0b126c5b8409988b6026224dc871131d126624d898f161212642e9830d14f616142f6801708ba2c1c2d6c0071559161618f8b031f4a204224cc31f160a29ec4bf849916062bf458387ad05c6203c409845908be16b454a8b091a0643cc24283511bd2430c2c280a896e310c45848b5d97862bfa24cc499061a2d6637b91d9161112661a284990936477c39e418195fa43044bf8b0103a6322c0c09178969b1edc2194b498f2e2d160fe89a09687065c56fc2d71eee1a2a54ecda7229527263a1836f135506ae1d08b0514f60ee41de83a9077e297c5208a9d15f62a545618a7b0356144433680250992269c5818aff15fa27243d68991250e289e1188148840b19b401284c90409269e336876f0c3913260f98a2683572bfc57d8b0515ae2a545618007155a451457484c91606269c5848e9717f2023c6c882b30355269e22c886f17fa35fc91444c9a28a2ba422c8ad7100a35146e389a709aa2c04264946717fa35fc00b95031cd648ea54ecb0507722b0c1d48a95077a297c1df8a41000e2ab422c8aff16fa2c0c4e48afd0f5a0db63ad836d10891f2633587c8946302147c84a2f868e176a515cb0910da0c2a50ec6f710f927ce3d68b6114f527964bf87d1108620342c2816e910b22144f0c41514f5221653d87430eb61d0c57d841b083a25fc7ee8885194a0522442d0b3110a43040a449cd901e3fd444249c98e862bf24d2c25d07ed26360038b06917f23ac197481f88de1fdc40f83c1039e22fa3c6cafd22ca2b5c3a3875d09761d6c57486030c8e19a43368afb0f1a388c3608e970a3e263458187ad160d26363bb837b160a20143f88583246231ac5564989976613e42b0c561099526063a785b492db004c0038a7a92b3283479c89be929f0aec00b4939941a052a3f6cf55011a251c3f684f50ed620fc10b814f141d049e09388a0853f20fc1b0829e920b504421943018d423704180823c91ff1a8467d48e58e8630041828a0e89571a94255453589ae1d62164c5350ab2156c16446419b1a1c7442188470c82161c41a48c19072464a45fd1bd233e0e7a21dc24f08760e1a454c96906e241cc1aa933b04a21da2404c8090a8a21d624481b3091d209e8d18769086a08348944801849246923fdc4192871188e0f5848e878f0f1c79840b7875e0d441b988970a86386c21a80b71f9518361d7843f213630aa1dacb0d0cb2260432a8a47075a2b72190cb2910021fec4028b19165616341da822f0d3a262c20a87b906e241cc1bc883d06aa0d5c3ae80d3032a135426c84350c3e22dc2da864701b6135c25d8add0c46197c5868aef1c36272431683210c19200658c8801045e0ed483990b29003105459547fb96322c9c5b18b2a8d5f01a449a86ae8f1f1fbc344477f8ffa0b82248c6c304f111a62338469002e12440358ba88ecb0d447f3464b811a23c2134c5f50cd24e6c37b82690e7e0d140fb8be28c4719a43878b19045e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x248449189250a4a16ac45a88990e9e092c14e821900a20d5406e40318026002c4268b3d06f62014527870f10da011c5958b330c3217d426f852f16a61fdc01844df90da11dc6fe40ab8de20f2c1a384650bfe311c05584de834b014c1e785f50cde1bdc0ab873f0e6e06944d3452f8a5e2a8a30ccaf70c02194c3a58ae529ba309c18280ef0fd91506232854110ca18641cb831905c1111e223831c8c33218491682e08b9321a447245b18026002a2d6cdff158d0bde0f282f68b4f27e434f868486530ca4653426584ca0a922d1c4bd0afa169a15fcdab057e2b1a217c1a9085d097610f825d1b8516169f3932e8b0737044228a7d082a2b122b4ce0300f9159680384288aab156c2aa89d68a770ee4864451f845e42cc08d83710326125a0bcc71d12a23ddc203405b886645b2005c51f160a016c5618a7b07722c1c57e817900162bec4bf86ab0d5222244db8d590882101c451852510a21f9457f451f94f62c1c02d8c571585142e20a83b918ae211435586a90f5622242198d5908820ec2272c70d06ae270a253c58b1265126e06186188933328410ac251042a003463b4483817615a2213c43921363c3a0dbc2a7036d0f8e282801682f305e453d400f801e22b20e1c53709b905e6583805b15862c140058afb07722c244bf841507c6070c62b88450d561aa457f817921e62d8c2ef84350866237c4048ee1115224bc413417980162bec02d8ac303861054422879b18ae1aa43558b01131a2ab458187f102f242fc213417996022c0c3f88b0500162bec02d8ac318ae1aa43558415131a2ab44bf9231152a02dc2188178884f2c140058afb0caa144402d8ac3077225fc36082e115d2278c7f984f5107220f4302876b06e2433416c89d683872bfc0058afb160a016c5618b0115ae37dc4bf8c570d522bf48348069123e112c47884351212101c1dc8b6316c210544c68aad0e86109c9318d0b14821c64336843d04521d5c2418ae927da070a241c957131220fc238c3570b69109e57e8ad7160a016c56183b9045e2edc21e84dd0cbe1e321f1c05b158610546458afc80b7016c57f43b185f21b442d0433d8da6257442842f987ba21420d5c7690eda1d3427e405b960e29ec2d6800b03562c1453d8afb12fe016c17c8b091bee023c57e917520d226ac21986d31bde453c4918855152a10c40de833d0e46178c6c88ae9228e290409a8517009630046ab8a5e870b0c0c4df43638566256219ec00b15f62c1432c8011228e290217cc05b1606002c0d58a7b15f625fc0e68ae905f20d8c19e86050c061b2c3678627063a318219ec3631072016c17c800b160a2c0c0e6801115d229ec4bf838516020ec419e8d9087632c040058afb15fa147c8bc8a2713210e1602d8cf316050d8e53d805b05f20d445818baf19e62c0217ccb03039a21bc240800b152a160c88882850eee207a134c7d311b1016e134805b108909a602d8afd001609a2171c5dd1fc90b1e227919484d322144c84263821a210c42286ab05ae044a0e6c86f039a341c17041cd90de42bc0e641d7a0de48c415d82e08303092464783b109de16ac1ae80f3071505c60ce801c812b08fc213400b82e20254561870f160a25fc0c0800b161229ec5838415131a2ab41348b0310da0a1454a896906a2315c42283e306e5060604a8ac3160a0ee453d41778fa22f6c27a8c250eda1d3c507400b80162bf2040c52519062282005cb07012a2b0c0d5800b15ae26dc387897f15fe1d0c28e8483191a41740408401108e098c3458443032a1684292891711d612646608a7a81032c1c57f905d160606ac0058ad7191a1d0c241851d012a2b0c4db8181155a075c387897f13c2211c422869d04c61a2c3cd84310886060c3fd8db507f20fdc2d08525063e0ad4040891711d601f424c85f304ce168c3ba84e5106205dc3e2426384c645f44224263aa76098c345400b812a2b0c582897f001609a45818b07058e2c2428582d314f50b1e0b88b0710da436c34e8095158627844234269812a0b8c561400b95fe1c3c0058afd0e860b1c1348b06858f2bf457f8b03012a2b0c1bd8171160e1eb482e8fdd161216a44b68aad24621f2c49b8cbb1a9206b443d8a0e80172bf40b88b0703560254402837b15fe19a42888ac30e1e25fc3a182c7108a211c3dc87b70d3a1a2c86d953b03221fec43682f916120dbc22184390ace023448488f11a16002c1178a7a801710f43ae84dd001600341b184c0858f025458389e1158509a64bf8b0103a645e45a18c8a83af2bf404a8ac30e1e26dc5828afd12fe2c0416381d31916075c728417195fe2bf43608b07012a2b0c0b88b0904d23024574890f05660e1423881ab0cd229ec117843c870b133c49a808d11e229ec1c28b070356025456188050e1e105457e8499908e14744db86ad065e1fea238cb0703562c1404a8ac302e22c241348ae90d8225fc56b864f1856243c1598ff314f6105457f89e309ea302441c86050ed60fac8668a0e82e32c1453d8095158605c454a83af0e1e25fc58389f119b2315c5b083e3832a163416c868a867b13d43a58ff3184e1dac3ee833c82e30e1443686f702e248b21c2c09515862c0c171cb0713e62bf2134c6c10de22c241348b031f4a2142136ca2504bb09741ff426984d202143788b09012a1b044288855123a52c476242698d82) (ReplayFast.packedGroup 6 0x67401b81cd00221fc488880130016071c4b78abb15562a345598ab10c021b0c3a1883f1b8236341a88bbb0f6e20d20e3c1cd0fe24444009800b109a1ddc40281c7107a18043048607125a25ec57b8aef15da370480a8bbb0f6e0b6c2038433117625042d5824d1b7a30042db888d0fd60e3c74a8089076603f20e3c037039a1fc48888013001605740e385630d860d644ed883e82bb2cac551815d1641071e3f891110026002c35080130016071c5958aa316421d0c15741c78d0623045dd83df107d067601b819c838b0c143f5419d80262b144dd944315a1011e7698ac0806f1fc4436886306ee00dc4b28ac90026002c01b87f110da252c4b28047209e2bbc3008ab315360d645948b191656262c2188405075e067437b8017035a071c0e288452a761ee43db883f0e8e1d2408941c596520bac61f9452833b00dc5598b2b080a00dc59592470f36211201bc7f110da252c0238013001607143af803704de2bd41038b1e806f1fc4023886d12ca10c40e2875f006e17d44a58013001608044b78abb15562a345538ab10c020ebc3a1953b107e0d6c1ae819d108642343cd87b7080e20b42d5876f09f2295c7478800833b10c40e2875f12ca08043f8886d12962aac023819d006d08063f8804710da259421881c50ebe00dc2fa894b04c22a4c2e8820126b61a7452e90db16a61bda130c7f1008e21b44b28431038a1d7c01b894b0026002c3008261033b1a7413e801300161804218819c84fb17d4436866f0e821cdc0fd86f71342492a130c26106b209f444d8ac6850b1dbc184427d86b22f5c136c89b164109865518533108d09763b780530cde455201bc94b006d080657b8bd7158100de009800b051200dc1008af51572087c58f4201806e0974100860115ee2aac00389de84bb20ec4ed8743130e2b6c3278bab0475080610081b508e62aa2100c5d1107d06d632784f513d900de01b811d15322a845478533125a2d2c5468a9115261d0c24584f51da608046998c01036a0d8436a90b70075087e1ac82078e863b4a01bc037244e2a8415c8ace806f087c3728207006e2a64550896b151e14cc5468a3715221d0c24584f504023b4c69981b5024a30045ab86d506c2239464c83ea840f2a4c1038aec843f20f43008af715562b0420288470cfa0f9a01bc6e5040e261c01b8ab115da1b541ac823a840f1d0c41f8a030a5a17441ac83831a662aa2100c83f08e6317c2e841c58fe221b437a8860833b35c444d953282e3004c005853d0c024ee43508b0d18be2b620adc01300162bd430089fb167a3a44340404790da011a03bc013000e2ae41bb8e91108d01160b8846f0026067497d815b00ee097419a829b008a2ccc38d959918a211ac3e58782808b004c237817102b601dc12e819d25f607141f0804525650716009846f02e2056c03b833505360974051819d25f611ac0e283cf24fa1ffc08a85cf13ba21f414241c58f960b02022c01300160f840e288430d4201120e2c6f71e55056e297801302e211bc04f826d062a48c40e28a130e561c9c18888710396187c26a819d25f6056c59089911655072e9d9870482b714bc009817108de027c13683152462071450988710e561c9c188819d25f635a44228401261216243ac93b302b50716009817108de027c1368311062a48c414d852f033a4bec00586f11ad221f41f0959925660b0442186a116e906760b8837708de004c0ce81c500ee0cd414d82010fee005c08281111c4a072a100c013033a0ddc00591110b8107161bb8013001614bc43785c0833b05c41bb80e708de004c005899b167a2ccc590871b15122c540ce809f0a5e1fe4136886f24620c4415b8ad10d82284c1dc810f021218e425c8705149e265431386590d3a1a8c34f861f195e04c426a840701aa1d7411485aa833b05c41bb80e708de004c03b825d0146067491882850fee21bc00b8105022200c41eb419d967a004c00586c105c2004474e8af682e311bc1cf823f0026002c0ce821f04b20ffc0b881cf136a48c41bb87cb038a0ab20cec19d1ad211bc1cf823f04be1e2c13e92fb08d61f2c2bf931108024c248378d4905361e0c592419d9ad211bc1cc839f0026027c04d852f04c2080418c831124620fdc1ff849f033a0f5c4ec801f01be14a450983770e4e1cac97d9361040e187a294c01319de19843788509226a1afc294861e8c4f293c58a8ced15a221bc1f092fb2b3114be04d809f08de004c60c91f3062a09b2160cd690f06299c58d90b3150501dea248077134909f623783990f160e7c12c862704fa45ec1bb852f237a0b8440f82c10729189e8448e0128d914be3c5837708de004c00592310a5e170606c85828a5f2c842978b2a838b35a43b48b2b038a2c32160c5c1106101dea2482c100ee22c219ad29502e1072e009833515e214f40e543358f96039c009800b1d3a434c58781cb0cee3c743c441cb81ce004c4238c5508020cd45fd87f70396005a30cce910c762b3a0b8c3f702e20ffa2bfc46f073e08fc59987cb25ce2caa297c7cb23920e7a26fc57f0f2511ae4318a1d10d50a76267894881d721b439e40d7967a2bdc00892bf0c59014615d846b01ad00c659e8267100a293c56883c515ee194c4cd8013001618040188b15132a26b467686a30d3e03bc3178d8524f61c8c0758b2b18be13e402d85e318fa)) (q (ReplayFast.packedGroup 6 0x2c8457b89ad263e09e43a186010d021a0c3ae81e50b4504362408583108e315c9848a7914fa3acc100408989020044009800b0eee14f40e28bab040e00ca02ec013001600dc023803d00ee056c24087f1109a201402e8e25021a0984044853d038a2eac10340899c4a315c044426180622bda086ce2516262cf44fd8a4d1d22331a02ec013006e011c240805d0c322cf202ec013001600dc023803d00ee056c24087f1100a004402e853d0c022eac0e28207162a26b40ce90d3021a014c33680e7079e256a103c0130016180442687770d421a9c3528e3b02ba41a44c1874320ca288421a8407016a16d44a08074838b2a243508a7c80bb004c0058037008e00f403b815b0fe20714029866d0f221dbc103859100b9081e2ba91b30f9907160ce8c5714f229f40388a76833b537413041639306004c005860106f648c44358aaf086210145ab836107d2122447282f50e1900c6009800b0c0226b40188a4f1c3e2a8a044c089162a26b49d440898eee02244c18b0b15d6290c3a18601108e2f5c4218419082e2abc3db8407176603bc51088c30856250405a816500ea157c3434089811225ec57689db147e0f140f38ced108e553c36486c50832105c21a84070e4a22dc292805b01ba145c18240898d8633b44af8a450e86081a03dc1e50e3d01d627c81c5288900d62da8075200a02243f540339756180458a8b2114da1a8c34f803321a61d0c1e184f9107e030403a8035037a45f44994077961a0adc595403d8fe2058c13e830b07b201dc03d82670c4200dc023801300161ddc40282af09020a24009800b033a00f458682b7985a2a020ceca71185a2a5a01ec4810026002c2c1884d0eee00f442386a10d4e1a9471d898314fa1ee48168351000a10d44a382b6807b1204009800b109a1ddc20084152612106420b89671d661edc0028435128e0adc1ad803d033a268c43591650ebe186c53b42b7907e10ec3f7824d1b7a30042db87ea855f1204144899b162a2c845958aa315121d0c1a8883f0dfe480c304843b055e104c14d89330d3e553c2c0858b0eba08a43f785c3118e23bc2a5832f0b4e31cc0b242af8c120d444b482290fde23bc68581e503ce24f20b1c805006e011c03d80770eee099c009800b055e266c55d8b1516422cac544835308061d0c1dc8373107e1bfc9018c6b0c1208a43f785ab11ce23bc459940f1a16079c0b142af8902057203bc04709022cf4a498077150d09f603d87f124620144170407b8fe201ec13e9011056d02ce59e8abb164202cc536427d80f6056c923407b8fe20b84435827d055e005c0e8807b0a621dd203dc7f104fa056c023848100260ae48d9807b0b1e0d2215cc7f102b61e42157c15b008e12043f885050b8a16fc3ba879510620b74307427d8fe20b84435827d056e1d7c0ad804709021fc43c88d2d055d0ade01b826f008d0abe2de860e84fb1dd4170951684df12040ae8abb23b62c820aec013001650245dd8aaf0bee29f20adc013001600dc023879b02b605741378abb16422bdc59586010e861cd20aec15b13421f043df879b006e011c13e811d0306004c00582af04de266c55d8b2115460574304860706b22a24201893c855f042442d80131e0630f4170885d23660f4c1cf427d82b61e6c01b80470026002c15b82af057209f455d42b98026002c01b80470f36056c13742b784de2c52157c7f1086221ac360815b008e004c00582af15762ae491f8a38855f1fc4218886b05c20bcc3608037008e1e6c4d081830902004c0058437055a266c59e8b211656265452781330e860f146768b9d0d3e1c8c63e840717ba1492156c0131b82002a13ec481231e4e0a137d18f1b822aba0adc79b008e00dc009800b04fa056a10fd011002d056e13787f11342056c10f81830f3600dc0238805162a2c845518b2b133618841ec801300162a2414dc3af13221d0c3ad8351216608a4118883f0dfe10ec30487ef0b86231c4778435065e1a7caa7857d18e6152c14ac1650d0909be10f8037002226840c1879b008e004c005826f04fa266c58a8b2115ee26b45518b2b132218041d7874313da2e7441f84f904220d742d590d30a6e0e04263840684fb12042c1426f843e00dc3cd804709021fc4009800b24621b0413e8583008e120401b879b0fe248c414a89b904de3064412882116422cac4c8874329ba1354acc854900a600c213ec261002237046f08aea84df11bc40c85cb073e0e6400b825f079e382c6d1803084c32c5493d8af6843f1e6c01b81c78026002c5898dc116790676170885d1b99056e91881d714320b82023c0370026011c59e815b0f363a44421415b808e2b3c0e687f1006e044e7d7815a808f004c0058777100a06740e3811312e62b1c56889bb043e2b243a1826104de2b04023884706d208045ce426f8fe233140eb42618e8625cc009800b109a2a3c5a78351108e210c20e841b0f6e101c21a883f12821fbc1268dbd180216dc6f887ea843f29d4089ccf3033904360088bf5043e2cac58c8a9b15de0ea41a8883f20ca37046c6838d0e8e1edc0868112843f00445fa821f16422bb471d8dc11b1a0e34340858118be2eac02d871c843f2fd43a1883f06a22a8c54982079b8208063db823c838f067401b8cf31589067601b87f10026002c0ce9111039a071c5868a9715d62c2c10f8aae838f) (ReplayFast.packedGroup 6 0xae68288592856f19b419c41db876e076a157c3b914210a5e1dc82ce805b00b426c402b8056268a13ec085267909e623091ba804b19b4012426f805624ba0f1c86f03c5098604d894c844301ac174420790de0b9a100c6690b3907263348614826704cc59e41bb84422c7a0d9c2d9170d04f609e8af4836321dc59441a59d062ae20cece93150d0646a7e8ae282bb4dec58f410da8a62ca2080c10114d502761448e9b04b60e8491b403d85123a6c53a83bf1476004c0628ac104b6014c1d0923728460e5c218830d052e0d3c8ad800a804321dc67f8aca802700841dc8ac900420ee40868013007a2b02009c15d00420ee4562809d157e01c480f801300161f94347403d80420ee41df8a3b158a3a6c14491f9007a10c40ce401382ba00841dc8ac5013a2afc1df828906f613d46c8807123ba002c41c860500260c14a118b67007505c68fc83430079043601083b9013a0efc51d8e9b05120e8408685cb0a1a05c41d591f9034a00f20b8caa7000e2b42086c02107722b440ae810d00420ee4562809d157e19541df8289000e2a9c0239423127234c434e89bb15964f9c3944047808e01120aec02107720efc51d82890d823c0c165410d80420ee404e8abf077e28ec1448acd021a3d6c0ae41638d26002a0aec28900420ee41df8a3b013a2afc566810d158a177c32a8e9b13ce07640ae84eb0a4201243308cce82bb00841dc809d157e2b14566865513ce3a6c13383bf12e633ec0c8815d0366043451d8289033a00f20aec5df03d223344678895009a478c291864d0a6e1f54482410d958a2b041658d91203e3efc4f387d50fa606c4326409d80420ee41df8a3b1d360a241d083ad00a6004456082cb013a0d3c00586010c5e039c336895a813b3a6c144802107720efc51d83ad0742058c12d809d01ce041485d82cb15820044562810d0376434c206409d80420ee474d83bf1476014c1d08171013a05720b8c1631d360a2412d8171140106ee69c8acc82e30a2401083b900ba001c0b8846d154d05c65fb828882c700841dc83bf14760e841448e9b0736058c1d283ad0022041485d810d8bd60b2c560866d0219058e02982e5052e0eb41658ac100220d348a6809f24ba039c31984eb0cda165a010ca75078a28d40dd808302e229dc0b1942310ee008469c8a8482c706ec00989df051229e40b1808300220e846914171837629e40b1817083773a6c1448a75078a28d409c91f8834b07542e58a00833b3a6c144825b0212191493b8ba728462f3c005417194fa0a241d0862101062a043108d9101ce0e748ee843113be2fe4415416394fa1884041823f10ee058c53b84f50a4d058e43b8a75078a28d4310808300422a140b18d392845058e310801300160a2474d8a75078a28d40298a7d00220e8486980e7073211dc0aec66d1fad056e34d800a822713d480d8f230fca1f9c40a410d80a61dbc142854d013a13ac6898fd6811311b41cc40218cda01dc018942314ea0a240108a73022614e421c800b0d82456c6558a791f2229f2010c0770062508c53a8e9b00a61dbc13382890742022453e83ad004229e40e48859194e2fe43e584870e3e0714274800a811301dc018942305123a6c3b783a500a60e8406281570bea38340448a791cea543c28085cb021a10c48ad94bd0015044e00982891d361dbc1d28053074214e43608f010106055c7068e750b8a431a086c289074236945114089811201dc53a83c5146a0a241d0893708ee35f2044c7cb05123a6c53a83c5146a01dc0628a792846214c4288d3f12e210c43608a730016501c3e291c080ef29d41e28a351d360a2403b8089018b3e44042825b007901de03b800b14fa2a0c02e8877051203146dc9422818b01140ae408980ee277c53c800b10ee2a0c3a58a75078a28d474d826705120dec08691af1d9a1f7c3ee804514e6031453b864f09ea20fc1af876b18be1b6450740779506017443b801300ee0224a11410d94f229d402e88771d360a24005897115160114a0483c5146a25c45458a83184e29dc22b80c58ede0e9443681a481132a145e5800280ef2a0c53a83c5146a21dc74d82890742004ca1191af00ee29e404480c5184e29da062c34f00a638342fa866f22aa055c37485c50b9a543c9ac86950e72066430e408994f24c5453e4077821236dc5f8405d95122cf41dc8ad0807b04241e7839a806f0aec96a83fe806b28b407f40338d021a1c0dd80c4806300f40ad8037008e1fc4009800b109a1ddc402805d0972522c3c8855109a2044c00880770a7a180401886a10d4e1a9471d8983161a1d0c41f8bab006629841e18f4d000a10d44a3803506ae0712019c7f1006e011c0ad803d00ba044c00884810972522c3c8855100ee004c3bb84d1006238ec00586a1161a14f43008743107e260c35286a70ade099c019808914860f1408686891ebe160c53e87b906aa275a086c0130a7a002c3508a4301de099c5d584810d8219e40b1853f0ebe21aa019c01300162c3429e8bab0e8618040b88ad90db213d450585c88063004c29e80110902002c402899b16560674019803101131dbc16240778026002c03b8af7135a180434040778026002c605810c80bb00f40ad8037008e1fc4009800b100a01dc02e8089167a2a1c7488c568113004c0058777002209bc60583d9144202d4044810d162a))) (q (q (ReplayFast.packedGroup 6 0x6fc2588341034e4854216435f909a2a841a694ec86b3051c1a6866f06b2534c4254359828e0a2419d86f7207d0d3e33783a113ee014c14481ff188207446668a9b06b22e941a74359851217a400a834fa18a212a1a6c14713ee0a2411d9527094224a4150434982ea002a184c3bd02010c060418d3885ff2bd41df8a3e85fb2a8c0228aba81a3127406842f787ee2ae2173c17b05ea0c6213fc5ed05d61cf2132c3a71499092e7698af4842b1d2c6508dbd1962092c10a421185fe0992106c6c70c81079e2a8816283870c24167801683032cc498a8b2882f31fbc21a416183ca077c05440f3948601b451f40c98faa1f4c2a28525120e070c4c887b1100e05e2060c6550bbe279c33a872480ef29fc03b8031150a2a243d68a8701e229d45408eb312ce16c4681875b0d421a9435381c51fba1d6442285a92812105c2198407086a168406484d701e61fbc01585ab107e06040608a711a66277453c40f3950229fc03b8031150a2a243d68eb30eb616c468181c510f608446008ed309d629e43789060819310d4484827f09ba0034015407794fe03c453a85b100ee032454482e701b2079a064ca83150229fc7598967150a3b34a418d490eb608347ee806119022e542ac8cbb0466156c46988db11c614942d58251054a058421b860906ba120c07980c880ef2a1c078807685cf2a0c9908a88853f1d2c85b9288848b1d2c3ee8bb883cf210c1bb81c4835f2d540a0419f8bbe1954770880d10220c940d784f3033e1b242b38895048a0bdc0f38ff528fd091639290010d4623da0d7c5df10220c94a088ee10caa148428d8ff52256279c39286c90d8a1a8c01c419f8bbe1c8c77a82f681f703dc2e140f18b6203c41a48a8500622a0c54481cd14fa2a1c4b38a79010603ea078c0f110e206bc37b852f14e6067c3788a790b6218044d88a8315021d2c7668a8512ce2a24909829f0d4e30520d7cf2b01e1067e10380f1950e067c0d780f10477051c5be89f6835f067c43882e71509067e543819f028e03c20cfc4670dee471c43881ff033e17b439e84690bf627dc078419fa38e119c37b819f03fe2a140d78665048906be11d81af150108ee0788a8706761bdc4fb814710e206fc1a08c02835f16c453c860101e22a1c19d86f7028e29c44b3845f238e35c40cf8a77107e1d342d7419f8bd219bc81f40f181e20d3411d40f194e221c454389670b6203c452982fd1ae2117c0e68a8114f206bc95287cb0bea2314433939b0d82067c2ec821314690bf62d880311506294c7c5843105fa29e4300830085fb00c454185530f964b8c540423b8b6229e45388967150a0bf4218845f238e35c42d2823b15010d3654282fd0de221c48718d7114e210c41c480e7179903c607881cd14f103c60f18a7714e22a1c2d88601069a2df451a80f11a662a021a6c5b10062117c6b889031da50cee4fb887108ce0cec0df434994fa29fc2d88dab15110c065d78a8085fb21c4173c2e717ce29e2173c87105fa0b9c43242fd94a629c454092e508f62a0a173ca710dee16c430086c1150e0cec17e83d105cd0bf637b846710e216c430086c1150e12d40ff82e79c3e28d20dfc3a12172051a07dc60106021ea46e0409d877e06940038a4e807b203c2c38810804329d400982891d360efc51d809d00260a2474d8a75077e28ec01083a10c4200f455f876f00a6128433785f522aa17342808e632a1e0adc8ef8d5c819b07ec1738738807b004c1448e9b159229d41df8a3b004200f4812864f100a1c3c0668ad301f620e41b78305010205de3708b671b2103ee3278c5f1a6644540df8ce5010103362d880310c020ddc066403d89d6454c25083a31581008653a83bf14762b241448013007a2afc01084eb09ea454c560402194ea0efc51d8e9b0512004c010809d818a2b02010c3a114ea004c1448b471d3640941df8ac9007a2afc07d82f3159a008404e91631a661b040df82ab02ee2b4a07dcacd147628c4560864f013a458c6998349002e03ec36f8bab081903ee0df8a3b01f62244026852105fa30943b6874f047e283c92c830310a62b4a1a4c0e7037e169407d8891009a148417e8c2f0ed90bf60df86c10f961f443ea880715a6227c01d9231017e562a07dc0e71176149407d87d506ae02fc3b6823f05fa0c0c1ce83ed10a62a9c2378ad2813b20e430087670b621f44569403d94ea0efc51d82890026027401e834914622b021a4c349069e0d34569434f95922b1c37b8d9b069d0d2656486010b620d24569434f95922b1c3a1834d15a648c47588aa6869b2b241a4cac7180e2b32199c2dd02c50276144801314ea0efc51d866f07423a6c029815709d60d242a385e9002e0274199434995922b1c26a8991159a1eb402e4333928a2b4a0c5c18b0665018603180608053194401443438d861922000c355000100ce41e803280f71aac03d43399442137a001c79f00050cd63398708803b19cc00e401f8ce6007a005c69900150c6634b800a82fb05f400543158ada002a188c6b700150c3635c800a82eb05d4005417b82f6002a184c6fd00150bd6376800a85d71ba400542e98dce002a173c6b500150b96359800a85bb1ac400542db8ae2002a167c6f900150b2e2b9800a80cf15ac005406180c2019a0b5c00d02d50006000844485170ea414542c58cda13b2049c1bb0125) (ReplayFast.packedGroup 6 0x2bd436b8b1325d61a846f7814a849701e400a8153150e08ee1a8824a83e701e40a98af5002a2a1c1a88159038e212c36b8d2e838f00c47e1824a82a70a240ac81cd038e27dc1448159068e01e4543802b04ca0e840f98b3d047628bc0a98ce70be60a5e90a812082a719945be8a2f068e1f143f9831b0de611740a98643296e4a4455a8a0710360a4211dc07916522cf44258a87132e0054589815d011e45d46fb82c71bde16848348432843b0b2c3c8421b980a36f427584ef0b5602d41658b5509a502a659e899717da1b1c8ba808f071a37bc15980a883f31ee4118875a83e701e459e8079165255fc0b48a87163e1d2c1b641c793ee0a240ac834700f22a1c132876f054205347538d1f04ae46b459e91fd000e0bda083c1f3020d06fe16d80988323019c0054159869a01e459e8b37051205743d6815908f6071a0acc079167a2cdc0ae87ad037e2a1a09ecdbd027a1d342da413d9b7a1da43b3824f08f104e659e8a870243001c55c4103a7c2005c17a816280ff1f643eb4079802a0ea403b91c1002a0ea403b8a8b150201e40b491af02724b9a03cc15d13ee00541d48077151601fc20083a104ca0a241a385db14fa259c015811d090201e4544813d0a3a32340478def0a4a048408187cb184104e61be88528243210c5ce86ab05ae19c2081c9670f72101c0c1840f14e6038e3c88d2d00ce01f203fc0150752259c03b8a8b01c6057403f8a7d15021f9c3f28a890a3a21144238def0f72285a03fc01507520a5c03f828881c70994071866b051207fc00a83a900ee2a2c544885110a6343436084310e7208ec2e981211bb60572071c01507522a2400a83a913ee01dc5458a7d16ca29cc4b3802b04ce0a242408845108e214c4288def0d3a0714355844f0d821b44389852502b227fc18c8a8502d2026e0bd87c5067101fe09c823a80f327dc1448347002a0ea4132826714fa01fc32a81910ede0a8401289771d4e053410d809b0206037c9c8402b84ca00544fb828907420cec1a3829900f20ea40158a7d047621cc071402b80f227dc00a83a900ee2a2c144826506762a244b3815d07420d1c14c81910f36047413384810caa04f4421884522ea1aac200821d09ae07e44d0816922f20b5c01588d7086a00241ea8c35114907e60fc81390be108763ac87610e920b5c01540798f362cf410e8078855b113c2288670843b0a244fb826506760e841a3829910e62df4071c5db043a01ac0ff88730cd6029c601874100fa1f1c90a81d5102e038c4b2847f0c3e0c4caad407996260ab41d0828913ee099419d8015150e0d1c0ae8b3d0f36212c1768079134206fe7e1836c80f301e40fc81bf10a90bb61d089f704ca0cec144834705320bb44258b130d821b1c27f8f9b069e2684186816285db2bd4425828904ca0cec00a8a8716262cf44cb82ed03f22684194816885db0a2419d83a1109627ec17692d50be10bb66788b3c8533014c3b78c3105da0a621a7cb3d1f862a1c0ae879b06d9099600a814704ca2a1a1a6c297261d0cee14b833b261d0cb63ec832c86770a5c0ae82890f860cec23d8b1286772cf42d882ef9b562cda15ad3ed05c10a5e00a83a900ee4702083c1070cce175a10ec34105de4f1a0dfc431089212b490a8ab8834f0b6c075c2eb02c50056075801529d9056636986d1109e2044a08903b0c96062a00acaa30b622a840758121002a05740a38a7105120e846d58a9703fe21c4258845f037e102c54640eb802a057453889f705120e841a380eb154a00c44378169095e117c8768a8c81d705640c88aa1028e0e8400a828913ee0d1c2ed8a970caa29c41df8481034e2a8c0038a8d027a08740758175094508761448481154229c41df8147074200544fb83470bb62a5c0ac81910caa2a8c09e81f901d504f636386a1127103ae0ae8aa102b206440a383a1002a0a244fb83470bb62a5c5388aa30caa0efc6fb848122ea25ac8348433119a2854718813d01d64b5209ec15d154205640c881470742005414489f7068e176c54b8a71034e2a8c0038a8d0caa0efc6fb848122ea25ac8348433119a2854718840711e603ac42a82b308a606f454d8d311b2205a409e83f7056a0aec03e81c300ce058a075c96b0da603aa0d3c15d154205640c881470742005414489f7068e176c54b865514e225ac34e821d03b238c438f86d3034e2a8a10ec15d154205640c881470742005414489f7068e176c54b865514e225ac256843115462f8450681a7a0d237dc075c9ab15350056550815d14e2051c1448401034e2a7c54d821d152e0a5c00a884b1546343443992d50d8220a200ac147051207fc19d86f7002a17b423480ea834f069c0ac88050ee1069e2008aa102ba069c0df8120834f05744fb8289068e2a8453881471546087454b829703fe21cc2788099034d0876551840114e20a246458169000e211c4228a8d0d3a1a843cd921500ce002c0bd83f30f8a1e520dfcda1154505660df815929d906fe14489f71542051c1d0876f0542014c1a38299043629c48fe89550542014c1a3876f0532086c8d68aa307ee069e0038a8c82b32a840a389f705120e840ac83470ede0a84437821d188a37cc6ee8a05019e44920accaa1028e056454b85b115461a840908d0302b905664fb805315420a241d081ff0cde0d341ac8159069e17bc1af8aa510e2)) (q (ReplayFast.packedGroup 6 0x1ecc8b942fb8856414411790b31e82459441c883b110e117429240fb8dae193c7f980fa829b021431e40fb8c021b5c327897122b641940a682b31dd201fc07d89be85f343cc5f6921d16c61eb468190510d4a112c219843511e2248c48485e11b2e376c409822f06590a365688abb273a0d4c2018d3f1e1e0a3441182fb138e23ac44b832e816702cc568416d9642211420d88430d561aa44c383df05f20f740b694c485ab266c240835105ee2a8c4779147149e012c73b82d52051098e4228843032e41a40b78407086a1b347f982f704c61d6c266837484c7329c5fc83070452255c1318b810fc511a61b48957107d119e0ca868a8457018c115832718b60de4247835703d647ac06d427f9e4a41a45f68493119210d4003822f22ca012c17b800102360dc43f78841115d09c643995510109095e42186a720a21a9483484351212112c47888e1080e10cc5b0822f216600347a08839110e121460985a101721b6c84c885084ab01942c5858d0b021d748ab88390e921d1c4578687118e02e42da40bb8ee6266c12a8271082640b466083710eba02ec0c3818d107a0d5412b848b0d0612f422086db13d509c63b9899b1266101c44185190e0d09564cd81950d5d09063dc8bed0f6e112c4788331086a242447084330f4608bc006827112d2121412088410b421fbc36d8802801b08bc7a0833104e2095400680010e9239dc26e875c832b06540cb837881bb196c02580dc82af21cc1e681ff0cd621fc13f8157002d118e0cb8adf0eb5118619f801681bb10cc21a88cd116e07b406e429d8c9e18048ad897117024454183829c83573f4c0d5445d8236157c05c86dd0d110a0614087fe88af2a74926444f9486451c557444590e607fc43f8a30887721cc22c87150d220d1c1e58c5104420f4c0528df2886f116455c441788362112206c83f20ca0d5c1f543af83062fb420e89a105d2211c04d83ae87d701a420389250b56179426b84ef0a350136646836f20d213d401d86030c0a300441e81771356149445083eb1bce22441df804c880b194c000895687e7419464690690a3a001c36b8bed22b6101c4d587f50b56130c31a43f18c0618141dec069080e242c2d584dd07e100ee646836f20d220fc8328b8106a20d5c38689ab0c62239401d822f077a080a1f7c0772a5e0d4c0228ab087d30c640bac1751342026a1f3c6630bea54743a08dfb01090ac67a98b81135507c6439834707960f4c01587c504b60ac467340cd94e2005433185f50c422a2c38782e92a4e03344cc89a110a6273c3e5904701c635c2091c8730e2a0d1c348879b13421f2c3e281f102450f965638b2101b22d821f1cb41164629bca8c8b3487c3059c25943df8da21f8442843d58c0e18242e185b90aaa052c2d340618e8601844e6875887a707dc23184b4879f3e7c7b982e10e150f167ae8a0e877304245168d4103863c0a083c1090772041c51683e28773199c5a843b383860eb21d7c69d06310eb603c831902f6005a1d4cf9b02c50e9e525865916210406a7b8100874b09e453443a3953e2a147d48b2683cf32dc48d86c103cd08463ce8210873709348b743978dfe260441f414b8d8a052a1c8cb6d0bc5010e0218394871f0d4c201904518d50e26576910f12e10e1653c91af12e10e0e53c8a81235e309453b401d803a518a1c0cacf076e409452680c514d50df614780c51d350dde0e08384864b0ba431e431b891a3b64245403d864a42dc209803d0635085e10b82508627149428f8a0f10f60c4c86642ed8c4a0bb21afc2eb002d0d661aa8a0e842341946578210869f08bc797434d82ea01f219dc47d002d0ca647b8497101d0c6e1c88810853b0a743f44211996e40c43e7918b03820842074c0d501d204c217bc35508e1083e008910515d5057e20183530dfe20fc635837319960f94304867f02be19f41078ced0baa22e475f419f86a61fbc44588e7094a10d20b0c7430caa067c3ea85df05ee054c0b04091956e0244597416182c21c9439186a30866052a164c9370c7a140c27141df84520b22064c62d09f203240a681df10150c4e209849685ef1ebc64d42f583ca1a8c24842eda0ca1392172c19306e10ab611487ee8543019c04d800a8533180436b9162852f29e436b8538852329dc32d8a34851f00841e28cd285130ee4010426586a23b4a108c2111729095e41e868681d70c54075424b8cf618fa11bc931165107ce7648d3d1651071e7d6861e814f07fc33580a682d311640ff8b5b0cd63d1405383451b5a53ba0aec213173e2d6a0acc52b16c22d02085c37306f233040858351044629bc0d08aa482a71d0c3e98bb8829b07048d3414b8d92168203cc2db02c5015e3c387830fc21572015c28f05221dbc02b4015851227dc132802b00f205641a3815315ea052c2d8884b038e2c4c00a92eb0ede0a840a68b2904ae08dc98a8168802b071c0a585b100f20a2459e815313f62c4c4258af5150e265c132811d002a12040ae91751b1a41a41568bf8838f01e41448159074227dc1328a2f03fe052c5be8b3d150e0a5c43982e5252209fc04c414b80f22cf40a989f7051205641a3801500f22a1c1a8802b04ca047424081c7109607cc55c824b0532052c3b782a1029a2ca412b874b046e2cc214cc15900f200ac13289f705120e845178b7d07de02643d08fc28297) (ReplayFast.packedGroup 6 0x26c5f6807908662be4476865d044a40a43ba8ae7021a14540118e4e81370b740ab82e70eea043203cc22f176e2f7c3a1822d1e4a41a43008bed107e101c219843500f20bdc4a0889311da135c3f59029009e194c5d5403780b203348348c0b04861ddc387809b01ba4174646851d14d208bc01b89a918ae028423340378e1e01641218777019a302c04d80dd20ba29a400394ff01c20c5c01b82dd038f0ba41d981630576116c0339578806f197482e8a69045e2edc26a874321661e6c00394ff20d2302c5f689c9035a121436e94ed0b0a451c11c827d006e0cdc8ef81c681c308bc28e874306de417400394ff20d2302c38780f905ba03843238e05009903861178bb709aa1d0c859879b1816187c069811b18260de403c94ed08021f2c19c924c81bb41a45938a650f5a340c1178f25032a1a2c203921d05f60be204dd0691816001c06e80e10136076c52b8a59075e105441189c883b719748348007045e33a421e879b154e0ebc4e481ad090a1f14547816b944252d413e409b8a3a1d0c1b78c8d100a41a4387816b045e026c323866b1c0a27240268ac103b628fa026c743009a0fc401d416ba0d2297452c890f18ae26ac29288bf0ff5026e003822f19d210f43cd8aa7158203e416e82e701360c64a5a835e81c32b24532832118ad03768348c0b0e1e21cc07080dd0e860dbc28e816b0f8a089c3ba810d0f3626844218b9d108a060c345822906d21c5a0b5c65d20d206b40fb86f313561cec5f682dc821b21cc3e2882d105e17b423040dd81c212044028c0b000e2994559822f1e82037416e94ad076503864028c0b000e1c3c070874306de043452b8a5d01f2055c52d81698c9e0132086cc0b01c214743a1836f10e6120440280070eee08bc674879b03c22aac086877515aa45940b582dd02d105ae117906917da101c219842b11da157c13f9028821b08bc5db851d20d2001c288810d17da272420384350dba2434484885502d628a40dc878e83c333a43cd88731816001c07c82dd021a1dd409d816985ce026c3e28319105e0bac230410d82ae04ea07cc7430c0220fc1ab83f281c312044029069000e29945598aef045e3c947a080dd05ba0b9c0ab87c515ba04348b28e0504c610cc21a879b11da22dc17b8a21043a0cc408d80b51cee036a06ec24104ad033612180592382259c5458eb31502294c28e8f4d191a038453980f914f2197406e8a75019a0284076c2dd05d22dec0b140a18b32028420340cd94ea2a2c1b78c8d14a63d344b38777029e29c44cc80ed289a30aca9d80cd0dba18420a7c65d00460784a51801681bb19745408eb310e6089406e87750c56513427587cb0d1a4854138863c81f329cc545836f191a294c7a6896701f229d448789ab03061064a9d89a1108e10c434e86a701360a8483e807c81f329cc1b7880514a6259c3878873045638fc53b80f909ea193c538817702d2053c51a422b94e6259c0ab915b0c0220fc1158a710c56362c1ae835b0e1908ae218887309020dec0ae89bf146a194c077415790e60b7417390db025a0bac6fd801681c301645458eb315020dbc6468a531e9a14744b391c104861ddc1ec93c914e2055c06e8a75281250ec21c88232a76184206ec65d00461f1452989670e1e120443982270eea38fc53b868d206e28d406e81831342038403e422790e608aa0abc3d900b22a045298a8b1e9a147475989672382090c3bb870f14f2055c53a944328120a5c21c90770d15055e52993c914e20dbc64688050e1e089c5db84d504d638fc53b84f50c9e44140bb82dd029e055c51a426b90e6294c9e48a7112ce19a416a8a3500aa194c30b84eb1bc61df416e82478d82436a113d3c914e20dbc6468f4d100a1c3c113824714ee13d43278c0102ee09ac450424790e6323428e8967058220fc16a8a350ca6466c12389ab0eae103c42242d590e6549c8ec815c85831804301860505ba170c86d86fb17c9091e41e836117021c3426785a11bc6247c2b085c2848701643878247048509de3f788ee848f03646b490b312c60c3c533424381b22a2c5408a8314a63af46a488510582091c1218991137a21145c9885307b61e9a112c3e723be1aec3e08345044a059e0b386570f8908ae1f39223044b17d460783e68257549c109815d23be28cc3e0834528c102ee5998b2b19d21e945db899b030a12ec16a815080f31d0c612944502a10166595874316824c7c5368a8913361c3cacc8bb7191a0dbc02c8079167235344be8c0517862ffc66d8851097607041128313137d01e63bb8b2b14da4c7c5db858b0e860dbc646879b15121c3c40280bb157601e4568812b121e1dcc57b82dd05d2026c18c412b899e24fc3de8411064e42544a9822b025609da03cca8914da2cac98f8bb70b161ddc40280bb15761e6c4cd848100320d44551845900f2197401187c5144252c413e4079907a2cac3a1836f14da2edc4cd8af700f2537457286350aed01e657b8351154621cc26a899b0a2219a40ae815100aa293c25c84bb0c2e194c6f1850f1cc60b7403c40bb93360e3c78c893280b32cac5db858b0e862d041b78c8d13364c4c0c28b3310a2214c66d90051d5a1e740e08059137e139405d86e284ab2aec240899b05aa095400c42e586a20b9460942fd907e3ac41a882fc871f1024793432d95a22aec9ce838e860f)))) (q (q (q (ReplayFast.packedGroup 6 0x1614a768c1104f9012601980370e1e0124066874318161ccc06e8a8b15a6001c0ac8b6118ae2af43db869d01de05d434582e7063237a43e282eb154a014400b40ef96c21edc0038abd082a1d0c399826717da001421a88e101d22be432e843d04521fbc41f835106d62a94085802304fa03b63e2805081d31d0c3009065107e0d4417b84f918020c1412840dd900a099c38780dd05ba038c53a8007061e2a9c56582e702ea0c6436082eb10aa153c00b40e3991a14743a1873301c6453c221953b022e0c6a071c74306de32344e4808d083223c451e884681bb1d0c1b78c8d0a3a1ccc3878073014229d4553830f01f22fb45658ac1135606b436e84850f8a4f9c547805104f903360248033165a2a04564841513161c3c0038c8b20d22d8462b8ab3164a1e6c3db869d019a1a2c17381830f8a038a066ca811592262c40280dd15de1974834898b16c21edc5f68493119200144a38435086610548168c8b000e10f411482d30fde208c220883f1e0e0d5c17b86db019903768348b610f6e2fb424988c9000a251c21a8433082a40b464580070dae180441f835705ee0336428895d02ca10a42ab8688809300cc01b8873068e03b407480491516033416e809b15ce037457c8007157a34f417381750f96076a066c049151603a407680370066267c3a18347000e2af40978a5101de2be432e80cd03c22b9c860865b02d207e40b3416994a237ac1018351044607c455241678e862014387843502ce419441f835705ee0fac26b84ef0aae132a0b3c87302cd03be3a1834710e6099c3008653107e41945d980ef06a22a9447283cb09ea0f4c57387c50d21012607480ed006e0d1c439880500661c3c0918c0b03260b7406e8049000e07b43a18aab02d22aa2024c7430e660dbc646851d02460d1c43988050e1e29dc53c84f50c9e34f460081770f9608fc29289c9114224840c180490bca268428d8ce709ae17cc2f6807d03ee29c42cd81b483ef0f2c5198c79095d064e3a1873306de0d1c439807303262fb407c89ab035a1b7424287c510aa10c40fb813b03c2085667387970be655520fbc34710e62aac54983cb00a22d2425a419380e61d0c1b7812314ee29cc14c812f14f20a4451a81e1032607dc4d541938cba1a9c42384010326063c13882bc83ef0d1c43981ad0dba1f1442a879708a20144538407383ee103c03941f796d61d0c1b7851d13561bbc1c940e981da00dc1a3887300662a0400380e915660b740f6c2e702ea1f140edc31900161cbc1758067110103a60198b2d150203b401b8007156604bc5238bed20d2262c3bb8481100a1c3c0918add053a196c577865d03c2076c0fb88430d4a124c20388d1110e07b405680e9044607c454d41f78f6e1d5420380ad110d076e0038ab3131643040ed843483c319744d086bd03fa1094138859e83b704bc4c5834710e6076c41f81678fde08a4017875d01a61354a5a861f0f2e1aec0b341db93160d4417b8a9b22ca088c0f84157973a08a42ac8caf2182196c0ab835706d20fac3538848825f21cc0974157975e37ac0bc414d8cba09e40a6412f8bf6029c90a40ed806603646b48873006e1c3c097865d01da210c34e8c0b13222e747bb884509aa0b5c0b78401032e187c2fd8fad02ae10044e486dd1a62215484292e8825f00cc06c8d690e1e03b44218c0b173a3ddc42282d702de04bc0abca8b061e2cd2097c36f070a03e41878af081db00cc4c58a8101c32c94387830e81bb0b7417483a900b103163a1899b099e159c49f82f7107e480c3f78229025e2e7202cc65d064900ce595874316822a244cd803704ce1c3c646836f00b200cc56880c5167225f45e18bff10a2070421f83590625031656887771512266c40280af018a2bdc06e82dd05d20fa414640dd95a21ddc3a1836f191a2a244cd87730ace02343f788e9107e0cb41a883571546239423c814f15c903163a1836f191a243c03c40af8e86266c1aa8229005e14ec1b88b9d0eba064c25340798e86139460088e506a202bc41f40338e1e099c59587431682323402c80790cba00cc59c897d1b5100ce32e80cd15ca03b4402877716561d0c1b78c8d00662e743ae91650f36162c06781ad090a1b74062810d15462154143827b089a484455d40cf9336133c2b3893f05ee0372019c8050eee2cac3a1899b044608a406284a90ace038446487ef00ca136c7bb883f1d6200cc2c08758818b0d1c43984850dba2a8c42a80c5079607c421887bf019d0386118822916561d0c4cd84cf0ace24fc3f787bd107e14d417b40cd90e60f9c911871480f31c3c1338b2b0e862d04646805913362bdc03c8b3912fa301c5e1885103820bb203ccaf70eee2cac3a1836f191a099c387880500f20b7404d8bbf29ba2b94065864f02ee133c2b38081127e237c0668a0f042e08a443d875d0b16037690187bc819b363c4278960813719a434893450f8901e657b915b0dae25c430084310f962df434886e5277101665958b4113364c4c599818510a2214c27586c103821cb447d805915ee0b3431e405986de159c46f8971042a139201bc0cd048601643878c0b20d200dc5968a6f0e8608bc7928bdf00f22b4c20a8c57087a0dc40ca86470cba19a441e868b15f22b9c5d5840c80f32cb4537822f17be2cec674879b176e3c940038abd20d2302c3bb848110e6) (ReplayFast.packedGroup 6 0x16cc4ae8294801b20f441c822f2a32003481490b3023625a47a0833d0072210475f86591e7100de00288051502009c586898b0902201400391751bee41a45598433080e10d44a1803714ca013c03c883f1ad21d144438175067a023436086d102b63c1c033828b29de2a6a046c85127ce1f2c05a82cb0f32056c15d81c280f3262c1a882f7153612e41e5845912f1013e3638d150d420cf44014037a2ea41a46fb8435121210cc4a188ed11ba224c203822f2a3200348148f4118260cf41a8883f110e03543388655009d009e4c58b0d257a00445778d8d22ea41a41598019107a36348349175080e255c11483710c0220e4225894705660fc41319179067a21043a9401997025272007c481100a00145448b2b162a2d043a1836f191a006401b8621009220f4901807907b2009c0558aa3208e12a4267808d1eba247c47482a501661ddc0ba800f132212fc30580bd01860dcc2a1840108621c441fd80b505760b2c0e1815a801f1d0c1b78c8d107a411c267893f09523d7447c88b92406266c3de80651eee161c2108373017a3afc0078659098a400438e8c050177047c427854281672d045999313030a131463b40ab96560f2c22c83ab24222ff44bc8cc9038608fc088932d1a92005c98986130281009e41e920304ce32343a1836f162a36e43638bcf0156453c6f781bd15460f2c8a39211149e04cc11f813508ea3ecc3918c010a2e009a03ccb2b009220f49018c8d0e860dbc58a8abb1bda12a404688c911d201e455193ad13ea3b548b48bcf049a06da03ccb2b0e860dbc6468b151bda023447484a9009220f4901862104ce20141bd80790eee02ac7ae88e5054e13ac2628cef0c16293c09980bd018e030c7bc813107da10040ec8431229502ae30380c480f32cac1b7856711be133c48f8b33262636e424c404996561d0c758883f15760d4455183cb08b225e41d5921117fa08fc0888d49002e1f2c98980478282135424a8b54806f2d04646874306de2c544cd880515ee004498a8bf9166600cc30086030c0a00dc55d8175007a2a8c6c5831d0c52300201ec48106f6256434e819129dd00de646874306de266c6f686fb0b8608a45ce875d0b16033a019c743107e41941ab803280332d045958005191a1d0c1b78b151512266c240880514da4c7cacc80ff25e23f343cd858b003220f41a8835506ae2a8c01980bb006e05d4a778311054100de4cd84810b1600641ab883d0d8e2f3c3fa84bd04aa0542019cb4113362bdc00880d717021c32002c70f006616c403b8037008e0124605803d17da03bc06e9069159a00145b088e10f6e10d403c80e915e619744ee843d055a01fa03cc415045e2edc21e83710cd20bdc26b8ae0807b00cc03b8037008e012460587430b622ce4055803d0de219745e6863d01ce13aca658c05060a27043e9843103a2150c55189dd05564cb455d9589041616e4758403d84ce2b4459c82af18161d0c2d8870f15ee1804758883f05fa419455d8351154611bc05986f708d636fc49b8d3d0ed2032c0d684fb007a01e2059c46f24e2447a055cb3915a21d0c03b8a6d263e566405990a91f9a4bec11f824909aa2a8c4fe846f0146072c1cf83d7028a041430f89370e4e21aa024c047006601dc01b870f10e2012405586f121c603760038c0b01de2ada055c049006621c40238077006e16c43878c0b01de2bcc300807f13fa1d0c97d875b00ee20fc1b4931080ff05541d14049806601dc01b807710e201242d8807f113501261a9835115762a8c4fe8044808f00cc03b8037006221b4023804901b202ac1858cf6815700c403b85b10e862e745b7883f0c022b045c88af0809300cc03b803710da16c4024807f8c0204dc57b404980621d0c17e8076808f00cc03b8049039a01fc0f1803101b2120440280370e8616c4387800718162e744c88047107e18045788ad51556055c0978a3e808f08a4118803101b216c41a8835706d221245af86a7080e16ac29a8aa9008e2a4203fc03101b200dc24087430b62001c6748a57039a011c52e826514a901260198077006e1d0c02481e315ca00c4599899b10da16c417e883d0c021824303824515ee2f3418580ab01ce2aec5518543088e0e2a024c03300ee4c7c53680311666120401b874319d232bc3d28b33133616c417e883d06e2006420482a302f100de3878b2b131600dc5938b6315920c3c23d8b24806f2cac01880d9006e2d845644037890200c46b48b2b0b62001c55981cd008e2bbc1328a9a80671c3c01b8267006601248e08c0b00fe03bc59d80e301ba26a2077c74320d21eb46818b7f17be21147bb8229032e05e40b740dd80fe1c3c605830f000e53fc82e8b2f019a0b740e3800729fe1c3c605830f20ba2cbc3a18317009a10746f48de7108e2114a76883d032a1e6c01d82230c8e1bac32781a103fe0ff44d79503059603ac081404da0ba14743a190691392101c21a804d080a20fc31a84f905ed03363a1836f000e53fc8348c0b01f22fb414180cd139101fe3878c0b061e001ca7f906904ce2c9c5968b2516c61eb468189a9108a065c03f868b08c627442bc8ddb10261f2c0c589e911d60b2c16d88870132369405a407f964e340c3d68845032e2cb45b189a9000e53fc8348c0b04ce1c3c90e82f9060e03ec225843315de23c40c5880f00fe03360d686dd090a)) (q (ReplayFast.packedGroup 6 0x99c0248449078900361688c8d0e860dbc605819b0a3a001c8348df720ba53fc4e4848529da00340728011007605dc1f8400d8da64cbc42a8c0b228e53d41d38a09114e3e0434e86a100960e941d94009800a2014006800916562a04596802716562b2420a898b161a45d442383210d5618341698a65153641a46ac843108820ed48fc8f070af6291a004c00d000a302c0048b4115162c5c56980071bee45d462b8159157a1a74350817500160c6416582db001e070c00b83c103aa518c068400f9682001c55e841508fa0aec55283ff086202da004c74300122a2453e8a750e663564aa189c8801332343a1836f100a003c58a8ad11ab21684014800915ee00cc98a86030c0a02bc2e14029991a1d0c1b78d590a4a23ac2d089270ace018c032841303ca342c1178ce9176e0dc43de82f709762fc2004cc8d0e860dbc6ac85a1116a002420882312406254c83a83571ff24252004cc8d0e860dbc6ac85a1116a10cc7bb954f0052002406d802e8053293c3108c8d0e860dbc2d088b50ace00a441e8ebf023600b421f88530936150a016caa31f8a2392014c433107e0d441ab82f715460ae40168cef0b0213ac265400f8e860dbc40287330a3a00a44e4914f001e004402686d31ab21c8c560817700b5003e402800f005337dc20e8ac5108e038c1178194801f1d0c39989c9001e2b1422182d2801f1d0c399851d00d2247c22588e9086a22dc4e48485080e001c646836f0da6356442888551a622b2c5538a8f0f9610c40dc82a927ce003c04180dd14b205d402883f920fa10bc1d9400f800e2a9c547883f018e0bdc0ba84b9093a025a006c005001e00343a18c0b0e6600dc003804f162e2af46fb9175080e011c4e58af9005214ac3ad8845045211a2014c44b128e101c21a8743100a1ddc03a860107e2255c0ba80d5000253bc0148aa480eb20fc5d9807505ed011e8ba8df7000e2af43a18733181602ac04580c314de033c5528459008e314459a823f0fbe3522067cdf1049e1652061c743045e08b2045c743107e1ccc6fb917500d2247c2258947120223a421a8909080e001c045852b166a396c3ad8dc1097e137411482450585022e3a1883f0c4222dc55e88050eee0aa40418a6f008e2a94045843101320e1c2a185a5049a030c3f58dd90b69022e240808b08aa0e1c12687ef01ad022e3bb89110e8620140d6808b0f8a1fac6d287671b7a131427e87ef0b56086c05a89a105960c341a4404788b21e2c08887c5008d03168a38a5081570d44552845918161d0c21a844b08660bdc4a384b9083e29bc1f1822f045a12e405585a109ee3004602823f0f960e7c6d2810e81571ddc40281ad01161f143f58da50b2a043c5f9404f800e1d0c3998c0b000a14741b78c8d009e37dc4e48435089601a424984070da6453c6f788b711be2444474891f10aa34c415481bd037202ac31080c5010604ec06e8f5d019e094406c8c011322131427e85130caa1c8a06ec6070d42157c34240cf90aa10c406b4083907a046c0418ebe818b001460587430e66001c28e836f191a013c6fb89c90da6453c6f78855037a02ac3108431086a244446f8481107e0bdc06380c504ce085c60084ef07ea264406c80d70275031642a84311816201406280cf01af05d4ace80d586221efc15040cf81b242cc2f340c78d42139a062c43505ee35c48c18eef22ca28e432c88a6815734c442a8481100a00444ac87230d42016c6c88af115262aac0ba803c809f323428e80070e861ccc1878aaf161e01340278de7107e27242258407035a121447487c5152e0aa4227845901062984023c3cb00a225e40238016810708bc9bf8bb7015a12fc2d5404f800e2abc3a1873306a22a5c027841d17da211c0ba869d08fa0eca027c351152e001c5578459191a14742408805139210d422581ad05ee23c43e284b906623694087878b073e0d3c530404d8e860044575804d007620f46f34037801e00343a180050e66302c2408805151629f428e836f191a00dc41e80790c42013c80a86ab14e631740e98847080206240c7808302ea49343888a71208e168425480ab11aa241c7ae826704661d7425f84dd0c16195405a864101670b2c360815a815729c441e8a530c5609241c584c50186182a041c6ab0d8e181c3428d8d0e42157c32a839080f31d0c1b7851d14fa1ccc0418e2114f236344e48069229e05dc4929160806f001453e8a8b001a302c0078481006e013c80a86ab14e6074c423840121fa05d41fc8e450132070c02bc2db02b5013e53e8a8b0e861ccc4e486d31bda214453991af0a3a29f44e488d71bde211c538869d038a00e61d9817508f900de53e87430e66020c7108a791b1a0ac2006c00f165a00dc00288051502009c586898b22ea41a46fb8435121222dc20388c30866250c47688dd0926001c5598621090220140068a650072013c1458a9b079611648a38979148e1e2c25c865901ce182c05e8f79026210040ec914a809f41a44c591751bee124c00384331286101c46180391eba10ac4718839054a013c19e87a31cb245e402b85350291013e834898b22ea37dc24980070866250c20388c300723d7446e88ed086a22dc484800d04a623f445e883d10720ec44478f0708a60e2c06180fd0c1619642608f3917de1d6408f884106e500e63638d411a2a182435082b30fd2) (ReplayFast.packedGroup 6 0x2c6c2188007156243cc32e802f060e2fb490e94c50606353c3b6402f85ba0ccc1d680672aa900665e18b2110a207048798987011e329c6fb82e3298a10d481d8303122206aa002c00114fe2c84002803101b200645b08ac68033000400280311ad20fbc00c85b11da62bb2016cb211b822c2a00cc1cd000b000453f801907ca1ddc000802d15da006456380050e1e2c845918805163229fc4c38c5716c2163400382d31ea6243c8cb85a10a4a23ec48b892711961eec031909505b21ab40f580ad0ca60dfa016c001003229fc1f28001164229fc0038ab100322b1c62b8b2316c216343cd869d0eee001432e9309100a261c1d789d504e60b6454c83790046053c06987c5277e187a00cc00116460064016802f071100ce38a9223013500be0008b2114fe001c00c802d15da180459186d7000a2c644c388510fca1f9c8ad829915b6048c531802f153254bc6c589ef107d00be2188aed10e612041bd815d137e06ec5c0402d803200045908b23005a443c6b48b1b01b2214442186770f0100b600c800510e600045908b23163229fc4c3800717da2ac4803822515b600b436e801b153254bc16386ff0b42159c46a802f0c1220fc43c94c50d4a12ac42180b9017e0dd43b191f1036500be18e813d109e0e1a00dc1e10cba008c3e28a21003500b6439822515b6078458c885127ce21543e5843100362a64014831f067e0d1c1a2808514c6477c4148249078e2912014c8730429006e439822503c21974011827d021a01443ba4019800a000453f800d05ba21cc5908b23000e2ac4007910f25ae091c428400f82ea035c0df800a801b0b74439865d00b20ba439d87371052436c0fe85ed17361424495861e800b00045908b0b000a4c245dd8001164200149848ac716162c8c4028a7f130e003c00892af15da142c62b884500f6329c00686a9084e18343cd89d505b21f2c5588a99212a0de4510821d02ea16b4069817e801f2b1c5858b211646211c006869d084e18345588039153100160008b0b16422c8c4028b1914fe261c00292af15da329c76787db000e2ac442a843101ae180401f400580022c2c240800116422c8c4028b1914fe261c6fb808f000a350436386a11b820e346dc87e713aa161c05887210cb207ba002c00116462c8458c808f14fe001c5588621090220144c3800d01aa05d400492150e222a64a978005058e411c3a6874f0b42170c05a80b3011900365908b23221e2c6c06c88510da605b2004c0d502ea53ba002c00116422c6453f8a992a5e001420d884505b225a2002cb21107e023c163904709523d7429288cb0b42235445a8df7298a22ac35488430b0e001411a8c13017a036c3058659098a1c7480080bb0ecd0016020824904ea1c8438e838b025207a2000c005001216c40008b2b161a1a846818b270062006a000c00900ee16c40028743001e302c0068b1516722274016800110fa2b440b08ae50032039400882f524f6180436184f9107e03241ab8f29077900662d8885b0cbe092c3bf82df15764e9c0af4001801e003459c8005162a302c3a1800900ee16c400080e5002201b493d80710c022eac36180e709f220fc83280f506a60d443d78abb154605443c5931e800316c401687771672227460587430052019400c8abb06a631c441f86ff0002067a016cb39113a302c3a192fb12ea4a8c5998fdd0eb631ec0ef40198b621a8c032889d0e861ddc00c8aa306a20464172883f0dfe08a430487ef0b8624640a5802d06e606240c785a71e2e1c82016c6a300ca06340c387211f92169a014c4811672227460587430b6200bc3bb802d06a620fc30480330bba1ebc7ee802880670d4c37f8743107e227421a8433033e2424114933f00021d7426e8153018207742d0402f9672302c3a192fb12ea3f7485980610ed100b655d8481113a1d0c2d8877700322a8c1a88119107e182401385dd0f5e00a685982b92396204a013c3510e8610d422587ef11d208a41cd4019879e117c3a180191b0608fc3b482b51b7d0036002800f1816002403b85b1001a009c0778b10804f1ddc03b85b117da1d0c39980070d4245d46e08dab27ea211c21a844b047a10044748af3003201fc54f883d0fde08a4880401983ae1f2c49b80951a91003e0048031100a1d0c03b85b1000a302c0068b1516660bf4657883d001e2b4400c841303ca0a7c1b8848f045e08a413b832e803316c43a1803105fa180441e8b33195e201400c8abb008a2a8c14d87a5086a1fbc114824d1b7a1de410c4019880631ac14f822907aa1fbc2ac87a50869003e00280090b6201dc0188c0b001a1d0c17e8601039a2bda006c0d91b820c3c5874009800a0024168819b2382302c0068b2b164e45d400390691bee1eb46818dab21aa53fc422869d0802079c592800f07664af407280110566098c00c883907e1003e04f82f305763c1c5128485153500360048005181647040cd82d10e860dbc646800d128a3564292856711be003c8cc8b3910a23ca4429876906521b0495f899d087e0c4c2098f03042e3b9449d400fa0d237dc4d5400d800a00241688c8d0e860dbc8e0819b090200348cc8b3910a2214c06586d30a4a133c4758913001e0f644df835119b620fc7d3952a801f001400482d10e860dbc646819b238200348cc88510da612a436692bf1a821da442992f129fe))) (q (q (ReplayFast.packedGroup 6 0x172c0e18035204a05c453540358212451c01a8ab8800b000c009848100c20014032896715162a2453e81c5033a0832032c00300c20404009801507420efc5288a47013a017c22c80392422107c11f8ca11492018e3e2856f1a32109402740058006004c240801506f6018c4b38a8b14fe2a247598a7d15021ccc047806514e6012c0028a8280cb40546f689c880c701840018013077e29145278a470e860db404e800501b101860018013002a0e8441b405f8222022202ac5f504b9013e22c914708ad013636386a106c62f3a025d1691a620ddc65040038002000c018804a804737cc00d400f8cd210ea001c001261e00040078acf167e2a1c59e8997009a000459f800f132e2cf458f8a87159e524c003805500462bd45948ab90032013c36b8b61108e1a9c001405b9a1a2cf2001c0030ac901668a0805908da04140fa9251093a073c19c881d0e7101663e280ed002e1e4402c900313650166696856880a717d43b78053050a0adc7468d5c80af2bd40278601167e1b5c594805b00ae19ac334805880b7477c2fc87c12a99015e57a804f0c021b5c594805b149a015c2fa90710e8206640d192d507f1016e02d806101da017a030c46d020a07d4928873b039e127202fc7c5002e17b43a0873703f6171c68c405b8bea128486d85cb0509013e16e804e80ab0004a0e404f85ce05d40d3833a8047000459e8a87001e2b3c0038ab900321974027802316c21e6cabf87c502d5013e5678b3f167a265c026c9151541010e22c81ff014e0f34a8d402b829a116401c8507083d009e173825b04b2005ca2480eb02f9006e1a383cb14662d6c015839d095e0f4c08a91fc801f000400c870f150e2c7c59e89970086000400d8b3f261e00640008a87167a013401d8ab9001e45cc0008b1f150e2ca40268cb900022bd400c8b1f150e1ddc4398b29009a00ec55c800f0dae2cf420b8997068e016c4d0818303fa109401384b707962a82007c2dd001d01360008b1f16521d0c57a8019150e2cf43cd87b90f6e013436b8601009e016c41f8a6b045e2cf44cb83511542116402f805505ee2fb421a405f90e6477c1a2842307c1016e0008af50c020064097871500b3293402bd0e915c5015625c805522ca2b8a02ac8730cd2436c2fa812d268a084c73181fd0f8a01540e4949e809f18043a18a871d622ae2026c001167a006454382dd001e048200dc01b0002012e00c8b1f150e265c3878b3d00870c3c598401b80022cfc987804300320004543800d163e00ec55c8b3d082e2ca400d8aa110861ddc59e89970d4a1a9c01340438032000459e8b1f0f5a2cdc00687b70f722a1c021820900362a841ec8b290eee2c7c59e899717da009e16383510e86009a021cb1f16521d0c59e87ad166e1edc3dc8777132e1a9c0038ab900362a841a882c7004f009c41f401980022c4c58f80190b622cf4177800116262cf400c85b10d4200c40e9401980020064987400b81aa05d424e907d07f201f40d483ad00160b2c16d8042803300640008b1300022cf45678a87163e2ca409c804b2afe2d82025ca87159e2cfc59e899700921b04363817522060c62024cd59011e215c2d08041a0d245d46fb84328033000400c930e807f38ac73540198002006457a8b3f16262c7c5438b3d165204e401f8041008f4c5459840419086370434e800e807f2cf43db87b92afe265c6fb8407007e2a84163808f1b16149201fcdf708b200b63d183d9090200b406b401980020064987403b800e2cf201cc78b04f2526a016c6c7011e0acc016401980022c7c5948b3f16262cf400c957f16623b246e0874318ba1a7469886c12a0a058a00ccb13150e2cf409c800500323702016c6c710aa1edc3dc86a100d2000c48f85a11bde06e406e84e680332cf43cd8b130d422cfc423840101522a8422c9147249a36d41fb8da70576452c12f839f249e043c3e281af002d001606b817501320b3c02b40038f722d32000c001130e2c8453f8b19000a2c7487980030b620c1c5f68435092610cc46880190e1e00b4563930916c2202401c8aed0c02511417b883f06e20e5c13791f7065621d4311403980022c645908005163a29fc8798987000616c41838bed086600b45638b612612202400c8007156219745e686f113ba18f40738a992a5e13ac1c589f10ece0924137402d8032000c0008b2114fe001c558802d006f26c4022402d800616c40008b2114fe2c640028b1d000e2ac422f801920b22bb43008871130e43cc1838bed086a2a64a97883f0dfe0e5c39885af01ee298c56d8763058a024a00cc0011642001458e80030b620c1c4c38a7f163243cc5f684931192001c5588b0b005a1a8406c82bf108e117c200803715b60064072806d09223abc60d403796421a84423840118ae261c879830717da10d4484843311fe177c32a86c9029609a46fc87251fa607644e98125063e0c8c256876514c60f2c54c40199b6a197c30d80190efe0b2200ccb89129e0fda001c001164229fc58c8005163a001c55890f3130e2c8c8ae800310a22c6c3608019161600dc563805f0bfa2d8434e87b301420ccc34583ad06320b2c3fd819502fa31b41118260806f2c6458e8b2322ba00645858b2110a21b040018b1b178610c40038ab1006e2bb43bd802e806f2c6458e8b2322ba00645858bc3164221440e086c10006) (ReplayFast.packedGroup 6 0xc3c0038b2f156e26c422c8b3b019a0034264802f0d82004a00dc6f7180500365708ab709020dec8a3845906962bcc36086df220a012c0178b2e800b000c542800f00062a140048001002a0efc5258b1d006a2bcc00285b1136218040228090800b000c0048001002a2a141df8a4b006a2bcc3278ae1004a191c2648637164e2c743a1899316760014300800d223a116441f836706ca000c28e931102a212e400e9502801b18043a18eb0800b000c59d8009150a00041df8a4b03fe005401a8af30c9e2b841d0800d08b2006c3608201242a35ec002401b8002005422c864700062a141df8a4b001200d4579864f15c21324009c2dd265e21440d387cb043d00360018a85000e53fa004c00d15120024008ca4f077e0002006c009001a051c000400d8012004400680f10b620024001848100020efc5258a4312be1a840098e2505fe1b0c6c68dc10f6a3664079401381e2002404e83cb07560114232803905c248ea006c003001a4702008c1010001003600182d1001200041df94f4801300345448009001f0c24000400d801200344fb8000801b002400680f10022003c0b9401188ca0f340229147014626e46bf825f126e3692007c00d01e211942d883cd027e001c555806f07310036004800301fe0b44000830915022a14539914706010026004800b802a0002004c3d1000600242d880f108ca3324005800d008a0eac9158d7f2a0624dc00b803f10d500360068b2b15762bdc1a9860104d9003600180071562050c557400b88ca0f44776400980060b44005800914fa2a04542830100062a144b3914709c229ca004c00305a20dec08e8481033600240058007009a53fc8a3831725f21b34653932f0b0a0acc49c87cb007a1a740bd817d059638ac26981630b960e52005c00305a2066c4be8fd507724afa004c0110caa041c1fe4005869a53ba001c003002a00142d8803100ee0114004886d00160a240d88acf16622ae41db874b149a49bc57a86011d61002e00480050006081c00a4009800a00c42d880030012170402e400980060054002886f07421502002c00900162a1c001800d149a0edc56783bb14d6001457a8b3f163e003c57181f300060e844398015068e0f4c5438b3d0f8a001c55c845900261efc014400f950e000c52683b7159e21cc1dd8a6b068e2bd44cb8b3d002a0e8401986910e2a19a43b7800f166206941a9840b0036029434e82dd0442180436b84310b75006e00183a110e600541a383d3004500360058a87000600348128a6b000a2bd459f8009002a2c7c0208ae303e6002c0028003002a0024543800d204a29ac020866b167a524c56780071572015c02d8058801b0024439800b150e2cf4001801500860482005c00307420024006828f10e60054080834707a600140058a79146a2a2c5448a8112ce29fc7598733191a32c401086c10dae1b8416e89ab21b6060c1c189a1034e04340f8827b00350086329870f000620146988a83006629dc27a8177024e3642006c003001a00841e18e9b023a002c545800514f22a04004870f002a0dec4028a7f008229dc27a864f02ee00b436f8c8d0101010633580550ede0adc35e8052801b00244398005001629e4545800d0d821b5c16e8828801b002c53f8a810006002408e8a8b1512001453c801506f600b453b8213001a1a749da402d8c9e013a006c8730255002e0048003077e0c24144800b001a291a009c459010d003600183bf06120a240058015148a1d0c1df895f149e0e844398309068e0f4c387809d061e0db422c8a490f361f14014400b90e60d1c001801516fa17ec0ff8a330bda19ac178874100d6339a004c00500262cfc5898af5001229345438003165200541db8acf167a001c55c802d008d002608e8005002627ec57a8b1316522cfc5438997167a000c00a8b1f0e86003457184f5030230943e58041001240945358343000e2ae40288003002a21549f38431001500265898003002a0dec24083c904ce03fc55c80710011010602088f4801b2c7c4fd8af516262cfc5438997167a00340248ace801b2c7c3a18b13167e2a1c59e8003002a003407f8ab9005a2da41b6402d89020dec0048601018d004e0028013150220145458a7f1512259c03c401380060c241df80050022004c00a805f001a28fc5218a51149e291c4af8a450d9a1d0c42a836d086202746c6802d01b1017e02f8b2316822cb458b8ae715f21d0c003807106da2af4004852a80bf0efc1bd806100be4b5c06c8d6906d9018600892bf15ee2cac0278ae480bf1ddc402800700be2acc5778add053a002202fc01109020dec02f8009009a083c56c405f80222aaca128aa9009f05dc089400d8ede0812002c003002a00140068a870702000c00a83a1088a2a1c52683bb14d62cf400183a1002a11140158007034900360028003009e017c5408a8b1512259c00183a1002a1114080800d14fe00ac03981a480bf000c002804f002a0e84222810100560272027c37d002900d600a83090f920a22002c00516262cfc5438003002a0e8401a8a4d07760edc5358acf009e018403280392422017c11b80631661019659e86a126b9018620f803b086d013e5438003149a0edc56783bb14d62cf400a80071572116401c804f083e0b3c18a92150622058a01ac3a11e0633bc2e58035237e0cd201acf0319de)) (q (ReplayFast.packedGroup 4 0x2ae401b801304762a82004c005000f000c9874005800a2a2400880051512003c0028003167200245448001006a2bdc0038015006e25f45a0800b16420f44595803716820f641088b330ef60082003c005157600140038af707a200240ff8001002a003443885ff250a0d0400d400d96562c845448353000625f45a0889b00173b0c065400780121f2400540058012000c00083a1002a005c5408309077e291c0ff8005165a21c44d884650bfe00dc149928506821bdc46282810859001600b8009000200545408309077e291c3e48aef13160e84002848116321eb400383d9001a007456e8bdb01f5007622c866b03fe2a044c5870f143e0094264830f108a2c942008db5249a007c06f400d85ba00344c580e0800f005c54080071565005e00b80770006470200bc0050002005400483bf003a005c0118027006e2be43008b230e861eb44228365107d009e00980c4804700140008309003a005c01187d1000625c49e84023800200540158008802f00240028001002a005c184885f157a43ac5914017909a005a00ec0090002005400e830908b20e8416e8021004e4842010c2dd001b0eac006401d8b62005e00180072245004e22f9058801b0b9c0d38016800b000c542800f00062a1400083bf149600540028993164e00243878b1d0cd6) (ReplayFast.packedGroup 2 0x700ee00040018b37167a00145678b63163d00060028007000201da003c00700064704002800185120002002c00b002a0014001930f167a2a1c0048037024100260028b13167a00242d88003166e36ac58f400b800a2ca400485b1150e006458f87430076)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2307236 : (runProg 6 (evenMask 217) (s2307236,get4 s2307236 0) p2307236).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1719 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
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
  intro h42 h52 h58 h59 h61 h64 h106 h115 h122 h188
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2307236 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z2857 u115 115),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z786,Z3988,Z786,Z786⟩,Z1481,(R u57 Z2076 57)⟩,⟨⟨(R u7 Z286 7),Z3318,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z984,(R (R Z4057 u90 90) u115 115),Z984,Z984⟩,Z1587,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨Z503,Z3611,Z503,Z503⟩,⟨(R u7 Z1126 7),Z4135,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1773,Z2424⟩,⟨⟨(R Z628 u69 69),Z3922,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1334,(R u6 Z1915 6),(R (R Z2721 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2896,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z840 u89 89) u113 113),Z4006,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1505,Z2170⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3376,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1019,(R Z4074 u124 124),Z1019,Z1019⟩,Z1627,Z2332⟩,⟨⟨Z529,Z3689,Z529,Z529⟩,⟨Z1168,(R (R Z4151 u114 114) u126 126),Z1168,Z1168⟩,(R (R Z1824 u52 52) u164 164),(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u70 Z670 70),Z3938,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1375,(R u70 Z1951 70),Z2756⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3178,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z900,Z4023,Z900,Z900⟩,Z1543,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨(R u1 Z382 1),Z3427,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1053 u69 69),Z4092,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1650 1),Z2382⟩,⟨⟨Z559,Z3818,Z559,Z559⟩,⟨Z1200,(R Z4167 u126 126),Z1200,Z1200⟩,Z1843,Z2487⟩,⟨⟨(R u7 Z706 7),Z3954,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1392,(R u71 Z1993 71),Z2783⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R Z3258 u123 123) u125 125),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z948 u115 115),Z4040,(R Z948 u115 115),(R Z948 u115 115)⟩,Z1565,(R u106 Z2253 106)⟩,⟨⟨(R u106 Z454 106),Z3505,(R u106 Z454 106),(R u106 Z454 106)⟩,⟨(R u70 Z1091 70),Z4109,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1719 u42 42),Z2401⟩,⟨⟨Z596,Z3904,Z596,Z596⟩,(R u57 Z1235 57),(R Z1876 u5 5),(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z751,Z3972,Z751,Z751⟩,Z1440,Z2033,Z2820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2863,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z791,Z3992,Z791,Z791⟩,Z1487,(R u57 Z2083 57)⟩,⟨⟨(R u7 Z295 7),Z3323,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z993,(R (R Z4061 u90 90) u126 126),Z993,Z993⟩,(R (R Z1609 u64 64) u160 160),(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z510,Z3635,Z510,Z510⟩,⟨(R u71 Z1139 71),Z4139,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1795 u115 115),Z2432⟩,⟨⟨(R u6 Z641 6),(R Z3926 u114 114),(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1345 u59 59) u155 155),(R u6 Z1923 6),(R (R Z2726 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2902,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z854,(R Z4010 u124 124),Z854,Z854⟩,(R (R Z1529 u90 90) u126 126),Z2185⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3384,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1028 u5 5),Z4078,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1632,Z2343⟩,⟨⟨Z536,Z3701,Z536,Z536⟩,⟨Z1178,(R (R Z4155 u115 115) u124 124),Z1178,Z1178⟩,Z1829,Z2466⟩,⟨⟨(R u70 Z679 70),Z3942,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1379,(R u7 Z1965 7),Z2761⟩⟩,⟨⟨⟨Z141,(R (R (R Z3183 u58 58) u61 61) u190 190),Z141,Z141⟩,⟨Z907,Z4027,Z907,Z907⟩,Z1547,Z2228⟩,⟨⟨(R Z391 u137 137),Z3446,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u6 Z1060 6),(R Z4096 u115 115),(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1659 1),Z2386⟩,⟨⟨Z565,Z3825,Z565,Z565⟩,Z1210,Z1848,(R u57 Z2497 57)⟩,⟨⟨(R u71 Z721 71),Z3960,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1400,(R u71 Z2000 71),(R (R Z2805 u114 114) u126 126)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3262 u123 123),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z952,Z4044,Z952,Z952⟩,Z1570,(R u106 Z2260 106)⟩,⟨⟨Z477,Z3524,Z477,Z477⟩,⟨(R u70 Z1099 70),Z4123,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1742 u114 114),Z2410⟩,⟨⟨(R Z604 u5 5),(R Z3908 u90 90),(R Z604 u5 5),(R Z604 u5 5)⟩,Z1274,Z1884,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨Z760,(R Z3976 u126 126),Z760,Z760⟩,(R (R Z1452 u61 61) u157 157),Z2042,Z2829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z2884 u52 52) u64 64) u184 184),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z800 1),Z3998,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1492,(R u106 Z2156 106)⟩,⟨⟨(R u71 Z302 71),Z3351,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z999,Z4065,Z999,Z999⟩,Z1615,Z2317⟩,⟨⟨Z519,Z3645,Z519,Z519⟩,⟨(R u71 Z1148 71),Z4143,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1799,Z2436⟩,⟨⟨(R u6 Z648 6),Z3930,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1354,(R u70 Z1938 70),(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2908,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z863,Z4014,Z863,Z863⟩,Z1534,(R (R Z2194 u59 59) u171 171)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3390,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1035,(R Z4083 u114 114),Z1035,Z1035⟩,Z1636,(R u106 Z2356 106)⟩,⟨⟨(R Z550 u140 140),Z3743,(R Z550 u140 140),(R Z550 u140 140)⟩,⟨Z1187,(R Z4159 u124 124),Z1187,Z1187⟩,Z1833,Z2476⟩,⟨⟨(R u7 Z691 7),Z3946,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1384,(R u7 Z1973 7),Z2766⟩⟩,⟨⟨⟨Z164,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z164,Z164⟩,⟨Z919,Z4031,Z919,Z919⟩,Z1553,Z2232⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3472,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1069 6),(R Z4100 u126 126),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1679 65),Z2390⟩,⟨⟨Z575,Z3896,Z575,Z575⟩,(R u57 Z1220 57),Z1852,(R u57 Z2505 57)⟩,⟨⟨(R u71 Z729 71),Z3964,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1418,Z2005,Z2811⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3300,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R (R Z973 u52 52) u148 148),(R Z4048 u90 90),(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,Z1575,(R Z2274 u124 124)⟩,⟨⟨Z484,Z3550,Z484,Z484⟩,⟨Z1105,Z4127,Z1105,Z1105⟩,Z1751,Z2414⟩,⟨⟨Z612,Z3912,Z612,Z612⟩,(R (R Z1291 u58 58) u154 154),Z1892,(R (R (R Z2694 u114 114) u115 115) u124 124)⟩,⟨⟨Z768,Z3980,Z768,Z768⟩,Z1457,Z2049,Z2834⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2890,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z814 u145 145),(R Z4002 u114 114),(R Z814 u145 145),(R Z814 u145 145)⟩,Z1497,(R u106 Z2161 106)⟩,⟨⟨(R u71 Z310 71),Z3359,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1003,(R Z4070 u114 114),Z1003,Z1003⟩,Z1621,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z525,Z3665,Z525,Z525⟩,⟨(R u71 Z1155 71),(R (R Z4147 u114 114) u115 115),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1812,Z2448⟩,⟨⟨(R u70 Z661 70),(R Z3934 u124 124),(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1371 u89 89) u123 123),(R u70 Z1946 70),(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z2926 57),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z895 u90 90) u114 114),Z4018,(R (R Z895 u90 90) u114 114),(R (R Z895 u90 90) u114 114)⟩,Z1538,Z2203⟩,⟨⟨(R u1 Z373 1),Z3417,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1043,(R Z4087 u124 124),Z1043,Z1043⟩,Z1640,(R u106 Z2362 106)⟩,⟨⟨Z554,Z3757,Z554,Z554⟩,⟨Z1193,(R Z4163 u126 126),Z1193,Z1193⟩,Z1838,Z2483⟩,⟨⟨(R u7 Z700 7),Z3950,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1388,(R u7 Z1978 7),Z2771⟩⟩,⟨⟨⟨Z190,Z3245,Z190,Z190⟩,⟨Z926,Z4035,Z926,Z926⟩,Z1561,Z2242⟩,⟨⟨Z433,Z3495,Z433,Z433⟩,⟨(R u6 Z1076 6),Z4105,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1699,Z2395⟩,⟨⟨Z579,Z3900,Z579,Z579⟩,(R u57 Z1229 57),Z1866,(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨Z739,(R Z3968 u115 115),Z739,Z739⟩,Z1428,Z2022,Z2815⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3313 u124 124) u126 126),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z979,(R Z4053 u90 90),Z979,Z979⟩,Z1581,Z2280⟩,⟨⟨Z493,Z3602,Z493,Z493⟩,⟨(R u7 Z1118 7),Z4131,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1760,Z2419⟩,⟨⟨Z619,Z3916,Z619,Z619⟩,(R (R Z1295 u58 58) u154 154),Z1905,Z2704⟩,⟨⟨Z777,(R Z3984 u90 90),Z777,Z777⟩,(R (R Z1477 u89 89) u125 125),Z2060,Z2841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z2858 u115 115),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z787,Z3989,Z787,Z787⟩,Z1482,(R u57 Z2078 57)⟩,⟨⟨(R u7 Z287 7),Z3319,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z986,(R Z4058 u90 90),Z986,Z986⟩,Z1589,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z504,Z3613,Z504,Z504⟩,⟨(R u7 Z1127 7),Z4136,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1774,Z2425⟩,⟨⟨Z633,Z3923,Z633,Z633⟩,Z1336,(R u6 Z1918 6),(R (R Z2722 u61 61) u181 181)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2897,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z845,Z4007,Z845,Z845⟩,Z1509,Z2179⟩,⟨⟨Z315,Z3378,Z315,Z315⟩,⟨Z1022,(R Z4075 u126 126),Z1022,Z1022⟩,Z1628,Z2333⟩,⟨⟨Z530,Z3690,Z530,Z530⟩,⟨Z1170,(R Z4152 u114 114),Z1170,Z1170⟩,(R (R Z1825 u52 52) u164 164),(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R u70 Z673 70),Z3939,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1376,Z1952,Z2758⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z902,Z4024,Z902,Z902⟩,Z1544,(R Z2221 u123 123)⟩,⟨⟨(R u1 Z383 1),Z3441,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1055 u69 69),Z4093,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u1 Z1653 1),Z2383⟩,⟨⟨Z560,Z3820,Z560,Z560⟩,Z1202,Z1844,(R u57 Z2490 57)⟩,⟨⟨(R u71 Z714 71),Z3955,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1393,(R u71 Z1994 71),(R (R Z2800 u114 114) u126 126)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3259 u123 123) u125 125),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z949 u115 115),(R Z4041 u114 114),(R Z949 u115 115),(R Z949 u115 115)⟩,Z1566,Z2254⟩,⟨⟨(R u106 Z460 106),Z3517,(R u106 Z460 106),(R u106 Z460 106)⟩,⟨(R u70 Z1093 70),(R Z4110 u124 124),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u106 Z1721 106),Z2404⟩,⟨⟨Z599,Z3905,Z599,Z599⟩,Z1237,Z1880,Z2610⟩,⟨⟨Z752,(R Z3973 u124 124),Z752,Z752⟩,(R Z1449 u157 157),Z2034,Z2821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2869,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z792,Z3995,Z792,Z792⟩,Z1488,(R Z2086 u42 42)⟩,⟨⟨(R u7 Z296 7),Z3325,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z994,(R Z4062 u90 90),Z994,Z994⟩,(R (R Z1610 u64 64) u160 160),Z2304⟩,⟨⟨Z512,Z3641,Z512,Z512⟩,⟨(R u71 Z1142 71),(R Z4140 u114 114),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1796 u115 115),Z2433⟩,⟨⟨(R u6 Z642 6),(R Z3927 u115 115),(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1346 u59 59) u155 155),(R u6 Z1924 6),Z2729⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2903,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z856,(R Z4011 u126 126),Z856,Z856⟩,(R (R Z1530 u90 90) u126 126),Z2188⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3385,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1031,Z4080,Z1031,Z1031⟩,Z1633,Z2345⟩,⟨⟨Z538,Z3703,Z538,Z538⟩,⟨Z1181,(R (R Z4156 u115 115) u126 126),Z1181,Z1181⟩,Z1830,Z2467⟩,⟨⟨Z682,Z3943,Z682,Z682⟩,Z1380,(R u7 Z1967 7),Z2762⟩⟩,⟨⟨⟨Z161,(R (R (R Z3184 u58 58) u64 64) u190 190),Z161,Z161⟩,⟨Z911,Z4028,Z911,Z911⟩,Z1549,Z2229⟩,⟨⟨(R u65 Z396 65),Z3469,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1063 6),Z4097,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1661 u161 161),Z2387⟩,⟨⟨Z566,Z3854,Z566,Z566⟩,Z1212,Z1849,(R u57 Z2499 57)⟩,⟨⟨(R u71 Z723 71),Z3961,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1406,(R u71 Z2002 71),Z2806⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z3263 u123 123) u125 125),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z954,(R Z4045 u124 124),Z954,Z954⟩,Z1571,(R u106 Z2262 106)⟩,⟨⟨Z478,Z3545,Z478,Z478⟩,⟨(R u70 Z1100 70),Z4124,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1746,Z2411⟩,⟨⟨Z607,Z3909,Z607,Z607⟩,Z1277,Z1886,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨Z761,Z3977,Z761,Z761⟩,(R (R Z1453 u61 61) u157 157),Z2043,Z2830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z2885 u52 52) u64 64) u184 184),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z802 1),Z3999,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1493,(R u122 (R u106 Z2157 106) 122)⟩,⟨⟨(R u71 Z303 71),Z3352,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1000,Z4067,Z1000,Z1000⟩,Z1617,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z521,Z3651,Z521,Z521⟩,⟨(R u71 Z1150 71),(R Z4144 u124 124),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1800,Z2437⟩,⟨⟨(R u6 Z650 6),Z3931,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1356,(R u70 Z1940 70),(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2909,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z866,Z4015,Z866,Z866⟩,Z1535,(R (R Z2195 u59 59) u171 171)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3412,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1037,(R Z4084 u115 115),Z1037,Z1037⟩,Z1637,Z2357⟩,⟨⟨(R Z551 u140 140),Z3746,(R Z551 u140 140),(R Z551 u140 140)⟩,⟨Z1189,(R Z4160 u126 126),Z1189,Z1189⟩,Z1834,Z2479⟩,⟨⟨(R u7 Z694 7),(R Z3947 u90 90),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1385,(R u7 Z1974 7),Z2767⟩⟩,⟨⟨⟨Z187,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z187,Z187⟩,⟨Z921,(R Z4032 u90 90),Z921,Z921⟩,Z1555,Z2233⟩,⟨⟨Z421,Z3488,Z421,Z421⟩,⟨(R u6 Z1071 6),Z4101,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R (R Z1687 u105 105) u113 113),Z2392⟩,⟨⟨Z576,Z3897,Z576,Z576⟩,(R u57 Z1223 57),Z1858,(R u57 Z2506 57)⟩,⟨⟨(R u71 Z730 71),(R Z3965 u114 114),(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1423 u90 90) u124 124),Z2011,Z2812⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3310,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R (R Z975 u52 52) u148 148),(R Z4049 u90 90),(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,Z1576,Z2276⟩,⟨⟨Z486,Z3560,Z486,Z486⟩,⟨Z1110,Z4128,Z1110,Z1110⟩,Z1752,Z2415⟩,⟨⟨Z613,Z3913,Z613,Z613⟩,(R (R Z1292 u58 58) u154 154),Z1895,(R (R (R Z2695 u114 114) u115 115) u124 124)⟩,⟨⟨Z771,Z3981,Z771,Z771⟩,Z1462,Z2051,Z2835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2891,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z821 65),(R Z4003 u115 115),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1499,(R u122 (R u106 Z2162 106) 122)⟩,⟨⟨(R u71 Z311 71),Z3372,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1004,(R Z4071 u115 115),Z1004,Z1004⟩,Z1622,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z526,Z3666,Z526,Z526⟩,⟨(R u71 Z1156 71),(R Z4148 u114 114),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R (R Z1820 u52 52) u164 164),Z2450⟩,⟨⟨(R u70 Z664 70),(R Z3935 u126 126),(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1372 u89 89) u123 123),(R u70 Z1947 70),Z2753⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z2927 57),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z896 u90 90) u114 114),Z4019,(R (R Z896 u90 90) u114 114),(R (R Z896 u90 90) u114 114)⟩,Z1539,Z2214⟩,⟨⟨(R u1 Z376 1),Z3422,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1045,(R Z4088 u126 126),Z1045,Z1045⟩,(R u1 Z1644 1),(R u106 Z2366 106)⟩,⟨⟨Z555,Z3811,Z555,Z555⟩,⟨Z1194,Z4164,Z1194,Z1194⟩,Z1839,Z2484⟩,⟨⟨(R u7 Z701 7),Z3951,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1389,(R Z1979 u167 167),Z2776⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3246,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z929,Z4036,Z929,Z929⟩,Z1562,Z2243⟩,⟨⟨(R Z443 u42 42),Z3498,(R Z443 u42 42),(R Z443 u42 42)⟩,⟨(R u6 Z1077 6),(R Z4106 u114 114),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1705,Z2396⟩,⟨⟨Z580,Z3901,Z580,Z580⟩,(R u57 Z1231 57),Z1869,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨Z745,Z3969,Z745,Z745⟩,Z1430,Z2023,Z2817⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3315 u124 124),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z981,(R Z4054 u90 90),Z981,Z981⟩,Z1584,Z2281⟩,⟨⟨Z495,Z3606,Z495,Z495⟩,⟨(R u7 Z1120 7),Z4132,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1763,Z2420⟩,⟨⟨Z622,Z3919,Z622,Z622⟩,Z1322,(R u6 Z1909 6),Z2706⟩,⟨⟨Z778,Z3985,Z778,Z778⟩,(R Z1478 u125 125),Z2061,Z2846⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2859,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z789,Z3990,Z789,Z789⟩,Z1485,(R u57 Z2080 57)⟩,⟨⟨(R u7 Z292 7),Z3320,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z987,(R Z4059 u90 90),Z987,Z987⟩,Z1590,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨Z506,Z3632,Z506,Z506⟩,⟨(R u7 Z1129 7),(R Z4137 u124 124),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1777,Z2427⟩,⟨⟨(R u6 Z635 6),Z3924,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1339,(R u6 Z1920 6),(R (R Z2724 u61 61) u181 181)⟩⟩,⟨⟨⟨Z35,Z2899,Z35,Z35⟩,⟨Z847,Z4008,Z847,Z847⟩,Z1510,Z2181⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3380,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1025 u5 5),Z4076,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1629,Z2337⟩,⟨⟨Z532,Z3696,Z532,Z532⟩,⟨Z1172,(R Z4153 u115 115),Z1172,Z1172⟩,Z1826,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R u70 Z674 70),Z3940,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1377,Z1958,Z2759⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z903,(R Z4025 u114 114),Z903,Z903⟩,Z1545,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R u1 Z385 1),Z3443,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R Z1056 u69 69),Z4094,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u1 Z1655 1),Z2384⟩,⟨⟨Z563,Z3823,Z563,Z563⟩,Z1204,Z1846,(R u57 Z2493 57)⟩,⟨⟨(R u71 Z717 71),Z3956,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1394,(R u71 Z1997 71),(R (R Z2801 u114 114) u126 126)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z3260 u123 123) u125 125),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z950 u115 115),(R Z4042 u115 115),(R Z950 u115 115),(R Z950 u115 115)⟩,Z1567,Z2256⟩,⟨⟨(R Z468 u90 90),Z3519,(R Z468 u90 90),(R Z468 u90 90)⟩,⟨(R u70 Z1095 70),(R Z4111 u126 126),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u106 Z1724 106),Z2408⟩,⟨⟨(R Z601 u5 5),Z3906,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1270,Z1881,Z2613⟩,⟨⟨Z755,(R Z3974 u124 124),Z755,Z755⟩,(R (R Z1450 u61 61) u157 157),Z2035,Z2823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z2880 u52 52) u64 64) u184 184),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z795 1),Z3996,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1490,(R u106 Z2154 106)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3327,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z995,Z4063,Z995,Z995⟩,(R (R Z1612 u64 64) u160 160),Z2306⟩,⟨⟨Z513,Z3642,Z513,Z513⟩,⟨(R u71 Z1144 71),(R Z4141 u115 115),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1797 u115 115),Z2434⟩,⟨⟨(R u6 Z644 6),(R Z3928 u115 115),(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1347 u59 59) u155 155),(R u6 Z1925 6),Z2736⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2906,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z858,(R Z4012 u126 126),Z858,Z858⟩,(R (R Z1532 u90 90) u126 126),(R (R Z2191 u59 59) u171 171)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3386,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1032,Z4081,Z1032,Z1032⟩,Z1634,(R Z2351 u42 42)⟩,⟨⟨Z543,Z3706,Z543,Z543⟩,⟨Z1184,(R Z4157 u115 115),Z1184,Z1184⟩,Z1831,Z2470⟩,⟨⟨Z686,Z3944,Z686,Z686⟩,Z1381,(R u7 Z1968 7),Z2764⟩⟩,⟨⟨⟨Z162,Z3211,Z162,Z162⟩,⟨Z913,(R Z4029 u124 124),Z913,Z913⟩,Z1550,Z2230⟩,⟨⟨(R u65 Z399 65),Z3470,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1065 6),Z4098,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u65 Z1670 65),Z2388⟩,⟨⟨Z567,Z3866,Z567,Z567⟩,Z1213,Z1850,(R u57 Z2502 57)⟩,⟨⟨(R u71 Z726 71),Z3962,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1407,(R u71 Z2003 71),Z2807⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3298,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z957,(R Z4046 u126 126),Z957,Z957⟩,Z1572,(R u106 Z2264 106)⟩,⟨⟨Z480,Z3546,Z480,Z480⟩,⟨(R u70 Z1102 70),(R Z4125 u114 114),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1748,Z2412⟩,⟨⟨Z609,Z3910,Z609,Z609⟩,Z1280,Z1889,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨Z763,Z3978,Z763,Z763⟩,(R (R Z1454 u61 61) u157 157),Z2045,Z2831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2887,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z804 1),Z4000,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1494,(R u122 (R u106 Z2159 106) 122)⟩,⟨⟨(R u71 Z308 71),Z3353,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1001,Z4068,Z1001,Z1001⟩,Z1619,(R Z2324 u105 105)⟩,⟨⟨Z522,Z3661,Z522,Z522⟩,⟨(R u71 Z1152 71),(R Z4145 u126 126),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1803,Z2439⟩,⟨⟨(R u6 Z651 6),Z3932,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1365,(R u70 Z1941 70),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2910,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z868,(R Z4016 u90 90),Z868,Z868⟩,Z1536,(R (R Z2196 u59 59) u171 171)⟩,⟨⟨Z368,Z3413,Z368,Z368⟩,⟨Z1039,Z4085,Z1039,Z1039⟩,Z1638,Z2359⟩,⟨⟨(R Z552 u140 140),Z3749,(R Z552 u140 140),(R Z552 u140 140)⟩,⟨Z1190,Z4161,Z1190,Z1190⟩,Z1835,Z2480⟩,⟨⟨(R u7 Z695 7),(R Z3948 u90 90),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1386,(R u7 Z1976 7),Z2768⟩⟩,⟨⟨⟨Z188,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z188,Z188⟩,⟨Z924,Z4033,Z924,Z924⟩,Z1558,Z2240⟩,⟨⟨Z424,Z3489,Z424,Z424⟩,⟨(R u6 Z1073 6),Z4103,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1693,Z2393⟩,⟨⟨Z577,Z3898,Z577,Z577⟩,(R u57 Z1225 57),Z1860,Z2548⟩,⟨⟨(R u71 Z732 71),(R Z3966 u114 114),(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1424 u90 90) u124 124),Z2016,Z2813⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R Z3311 u124 124) u126 126),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R (R Z976 u52 52) u148 148),(R Z4050 u90 90),(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,Z1578,Z2277⟩,⟨⟨Z487,Z3582,Z487,Z487⟩,⟨(R u7 Z1113 7),(R Z4129 u124 124),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1754,Z2416⟩,⟨⟨Z616,Z3914,Z616,Z616⟩,(R (R Z1293 u58 58) u154 154),(R Z1900 u69 69),(R (R (R Z2697 u114 114) u115 115) u124 124)⟩,⟨⟨Z772,Z3982,Z772,Z772⟩,Z1468,Z2054,Z2836⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2893,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z824 65),(R Z4004 u115 115),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1500,(R u122 (R u106 Z2163 106) 122)⟩,⟨⟨(R u71 Z312 71),Z3373,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1005,Z4072,Z1005,Z1005⟩,Z1623,Z2329⟩,⟨⟨Z527,Z3668,Z527,Z527⟩,⟨Z1158,(R Z4149 u114 114),Z1158,Z1158⟩,(R (R Z1822 u52 52) u164 164),(R (R Z2456 u64 64) u176 176)⟩,⟨⟨(R u70 Z667 70),(R Z3936 u126 126),(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1373 u123 123),(R u70 Z1949 70),Z2754⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z2928 57),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z897 u90 90) u114 114),Z4020,(R (R Z897 u90 90) u114 114),(R (R Z897 u90 90) u114 114)⟩,Z1540,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨(R u1 Z377 1),Z3424,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1048,Z4089,Z1048,Z1048⟩,(R u1 Z1647 1),(R u106 Z2368 106)⟩,⟨⟨Z556,Z3816,Z556,Z556⟩,⟨Z1196,(R (R Z4165 u124 124) u126 126),Z1196,Z1196⟩,Z1841,Z2485⟩,⟨⟨(R u7 Z703 7),Z3952,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1390,(R u71 Z1988 71),Z2777⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3247,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z935,Z4038,Z935,Z935⟩,Z1563,(R u106 Z2250 106)⟩,⟨⟨(R Z446 u42 42),Z3500,(R Z446 u42 42),(R Z446 u42 42)⟩,⟨(R u70 Z1086 70),(R Z4107 u115 115),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1715 u42 42),Z2398⟩,⟨⟨Z586,Z3902,Z586,Z586⟩,(R u57 Z1232 57),(R Z1874 u5 5),(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨Z746,Z3970,Z746,Z746⟩,Z1431,Z2025,Z2818⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z3316 u124 124) u126 126),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z982,(R Z4055 u90 90),Z982,Z982⟩,Z1585,Z2283⟩,⟨⟨Z496,Z3608,Z496,Z496⟩,⟨(R u7 Z1122 7),(R Z4133 u114 114),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1768,Z2421⟩,⟨⟨Z625,Z3920,Z625,Z625⟩,Z1327,(R u6 Z1912 6),Z2707⟩,⟨⟨Z781,Z3986,Z781,Z781⟩,(R (R Z1479 u89 89) u125 125),Z2062,Z2847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2862,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z790,Z3991,Z790,Z790⟩,Z1486,(R u57 Z2081 57)⟩,⟨⟨(R u7 Z294 7),Z3321,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z992,(R (R Z4060 u90 90) u124 124),Z992,Z992⟩,Z1593,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z507,Z3633,Z507,Z507⟩,⟨(R u7 Z1130 7),(R Z4138 u126 126),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1783,Z2430⟩,⟨⟨(R u6 Z638 6),(R Z3925 u114 114),(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1344 u59 59) u155 155),(R u6 Z1921 6),(R (R Z2725 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2900,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z849,(R Z4009 u124 124),Z849,Z849⟩,(R Z1528 u90 90),Z2183⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3382,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1027 u5 5),Z4077,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1631,Z2339⟩,⟨⟨Z535,Z3697,Z535,Z535⟩,⟨Z1174,(R Z4154 u115 115),Z1174,Z1174⟩,Z1828,Z2464⟩,⟨⟨(R u70 Z676 70),Z3941,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1378,(R u7 Z1962 7),Z2760⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z905,(R Z4026 u115 115),Z905,Z905⟩,Z1546,Z2223⟩,⟨⟨(R u1 Z386 1),Z3445,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1057,(R Z4095 u114 114),Z1057,Z1057⟩,(R u1 Z1656 1),Z2385⟩,⟨⟨Z564,Z3824,Z564,Z564⟩,Z1207,Z1847,(R u57 Z2496 57)⟩,⟨⟨(R u71 Z720 71),Z3959,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1395,(R u71 Z1999 71),(R (R Z2804 u114 114) u126 126)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z3261 u125 125),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z951,Z4043,Z951,Z951⟩,Z1569,Z2258⟩,⟨⟨Z474,Z3521,Z474,Z474⟩,⟨(R u70 Z1097 70),Z4112,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u106 Z1730 106),Z2409⟩,⟨⟨(R Z602 u5 5),(R Z3907 u90 90),(R Z602 u5 5),(R Z602 u5 5)⟩,Z1271,Z1883,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨Z758,(R Z3975 u126 126),Z758,Z758⟩,(R (R Z1451 u61 61) u157 157),Z2038,Z2824⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R Z2881 u52 52) u64 64) u184 184),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u1 Z798 1),Z3997,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1491,(R u122 (R u106 Z2155 106) 122)⟩,⟨⟨(R u71 Z301 71),Z3328,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z998,Z4064,Z998,Z998⟩,(R (R Z1613 u64 64) u160 160),Z2311⟩,⟨⟨Z516,Z3644,Z516,Z516⟩,⟨(R u71 Z1146 71),Z4142,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1798 u115 115),Z2435⟩,⟨⟨(R u6 Z647 6),Z3929,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1348 u59 59) u155 155),(R u70 Z1935 70),Z2742⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2907,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z860,Z4013,Z860,Z860⟩,(R (R Z1533 u90 90) u126 126),(R (R Z2193 u59 59) u171 171)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3388,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1034,Z4082,Z1034,Z1034⟩,Z1635,(R Z2355 u42 42)⟩,⟨⟨Z544,Z3742,Z544,Z544⟩,⟨Z1186,Z4158,Z1186,Z1186⟩,Z1832,Z2471⟩,⟨⟨(R u7 Z688 7),Z3945,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1382,(R u7 Z1971 7),Z2765⟩⟩,⟨⟨⟨Z163,Z3231,Z163,Z163⟩,⟨Z916,(R Z4030 u126 126),Z916,Z916⟩,Z1552,Z2231⟩,⟨⟨(R u65 Z405 65),Z3471,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1067 6),(R Z4099 u124 124),(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u65 Z1673 65),Z2389⟩,⟨⟨Z574,Z3868,Z574,Z574⟩,Z1214,Z1851,(R u57 Z2503 57)⟩,⟨⟨(R u71 Z727 71),Z3963,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1409,(R u71 Z2004 71),Z2808⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3299,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z963,Z4047,Z963,Z963⟩,Z1573,Z2267⟩,⟨⟨Z481,Z3547,Z481,Z481⟩,⟨(R u70 Z1103 70),(R Z4126 u115 115),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1749,Z2413⟩,⟨⟨Z610,Z3911,Z610,Z610⟩,Z1286,Z1890,Z2692⟩,⟨⟨Z766,Z3979,Z766,Z766⟩,Z1456,Z2048,Z2832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2888,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z806 1),(R Z4001 u114 114),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1496,(R u122 (R u106 Z2160 106) 122)⟩,⟨⟨(R u71 Z309 71),Z3355,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1002,Z4069,Z1002,Z1002⟩,Z1620,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z524,Z3663,Z524,Z524⟩,⟨(R u71 Z1153 71),Z4146,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1806,Z2446⟩,⟨⟨(R u6 Z653 6),(R Z3933 u124 124),(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1370 u89 89) u123 123),(R u70 Z1944 70),(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨Z88,Z2911,Z88,Z88⟩,⟨Z872,Z4017,Z872,Z872⟩,Z1537,Z2201⟩,⟨⟨(R u1 Z370 1),Z3415,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1041,Z4086,Z1041,Z1041⟩,Z1639,(R u106 Z2360 106)⟩,⟨⟨(R Z553 u140 140),Z3756,(R Z553 u140 140),(R Z553 u140 140)⟩,⟨Z1191,(R Z4162 u124 124),Z1191,Z1191⟩,Z1837,Z2482⟩,⟨⟨(R u7 Z697 7),Z3949,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1387,(R u7 Z1977 7),Z2770⟩⟩,⟨⟨⟨Z189,(R (R (R Z3236 u59 59) u64 64) u191 191),Z189,Z189⟩,⟨Z925,Z4034,Z925,Z925⟩,Z1559,Z2241⟩,⟨⟨Z427,Z3491,Z427,Z427⟩,⟨(R u6 Z1074 6),Z4104,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1696,Z2394⟩,⟨⟨Z578,Z3899,Z578,Z578⟩,(R u57 Z1226 57),Z1863,Z2560⟩,⟨⟨Z735,(R Z3967 u115 115),Z735,Z735⟩,(R (R Z1427 u90 90) u124 124),Z2019,Z2814⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3312 u124 124) u126 126),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R (R Z977 u52 52) u148 148),(R Z4051 u90 90),(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,Z1579,Z2278⟩,⟨⟨Z490,Z3585,Z490,Z490⟩,⟨(R u7 Z1116 7),(R Z4130 u126 126),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1758,Z2418⟩,⟨⟨Z618,Z3915,Z618,Z618⟩,(R (R Z1294 u58 58) u154 154),(R Z1901 u69 69),Z2700⟩,⟨⟨Z775,(R Z3983 u90 90),Z775,Z775⟩,(R (R Z1476 u89 89) u125 125),Z2059,Z2840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2894,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z830 65),Z4005,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1502,(R u106 (R Z2165 u105 105) 106)⟩,⟨⟨(R u71 Z313 71),Z3375,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1013,Z4073,Z1013,Z1013⟩,Z1626,Z2331⟩,⟨⟨Z528,Z3670,Z528,Z528⟩,⟨Z1163,(R (R Z4150 u114 114) u124 124),Z1163,Z1163⟩,(R (R Z1823 u52 52) u164 164),(R (R Z2458 u64 64) u176 176)⟩,⟨⟨(R u70 Z668 70),Z3937,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1374 u89 89) u123 123),(R u70 Z1950 70),Z2755⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z898,Z4022,Z898,Z898⟩,Z1541,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨(R u1 Z379 1),Z3425,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1051 u69 69),Z4090,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1649 1),(R Z2379 u126 126)⟩,⟨⟨Z558,Z3817,Z558,Z558⟩,⟨Z1198,(R Z4166 u124 124),Z1198,Z1198⟩,Z1842,Z2486⟩,⟨⟨(R u7 Z704 7),Z3953,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1391,(R u71 Z1991 71),Z2782⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3257,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z947 u115 115),Z4039,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1564,(R u106 Z2251 106)⟩,⟨⟨(R u106 Z451 106),Z3501,(R u106 Z451 106),(R u106 Z451 106)⟩,⟨(R u70 Z1089 70),Z4108,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1718 u42 42),Z2399⟩,⟨⟨Z590,Z3903,Z590,Z590⟩,(R u57 Z1234 57),(R Z1875 u5 5),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z749,Z3971,Z749,Z749⟩,Z1434,Z2028,Z2819⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3317,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z983,(R (R Z4056 u90 90) u114 114),Z983,Z983⟩,Z1586,Z2289⟩,⟨⟨Z500,Z3610,Z500,Z500⟩,⟨(R u7 Z1124 7),(R Z4134 u115 115),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1769,Z2422⟩,⟨⟨(R Z627 u69 69),Z3921,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1333,(R u6 Z1914 6),Z2712⟩,⟨⟨Z784,Z3987,Z784,Z784⟩,(R (R Z1480 u89 89) u125 125),Z2063,(R Z2855 u115 115)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2307236 ok2307236)
